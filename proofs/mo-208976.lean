import OMAStatements.S_mo_208976
import Mathlib

namespace OMA.S_mo_208976.Proof

open OMA.S_mo_208976

/-! Own proof of mo-208976 (lane D160). -/

section Gen

/-- `Cpx` as a Mathlib complex number. -/
def toC (z : Cpx) : ℂ := ⟨z.re, z.im⟩

theorem toC_inj {z w : Cpx} (h : toC z = toC w) : z = w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [toC, Complex.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem absSq_toC (z : Cpx) : Cpx.absSq z = ‖toC z‖ * ‖toC z‖ := by
  rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rfl

theorem norm_le_of_absSq {z : Cpx} {a : ℝ} (ha : 0 ≤ a) (h : Cpx.absSq z ≤ a * a) :
    ‖toC z‖ ≤ a := by
  rw [absSq_toC] at h
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self ha hc
  linarith

theorem absSq_le_of_norm {z : Cpx} {a : ℝ} (h : ‖toC z‖ ≤ a) : Cpx.absSq z ≤ a * a := by
  rw [absSq_toC]
  exact mul_self_le_mul_self (norm_nonneg _) h

theorem toC_sub (z w : Cpx) : toC (Cpx.add z (Cpx.neg w)) = toC z - toC w := by
  apply Complex.ext <;> simp [toC, Cpx.add, Cpx.neg] <;> ring

theorem toC_add (a b : Cpx) : toC (Cpx.add a b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC, Cpx.add]

theorem toC_mul (a b : Cpx) : toC (Cpx.mul a b) = toC a * toC b := by
  apply Complex.ext <;> simp [toC, Cpx.mul]

theorem toC_one : toC Cpx.one = 1 := by
  apply Complex.ext <;> simp [toC, Cpx.one]

theorem toC_conj (a : Cpx) : toC (Cpx.conj a) = star (toC a) := by
  apply Complex.ext <;> simp [toC, Cpx.conj]

theorem tri {z w : Cpx} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : Cpx.absSq z ≤ a * a)
    (hw : Cpx.absSq w ≤ b * b) : Cpx.absSq (Cpx.add z (Cpx.neg w)) ≤ (a + b) * (a + b) := by
  apply absSq_le_of_norm
  rw [toC_sub]
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_of_absSq ha hz) (norm_le_of_absSq hb hw))

variable {A : OMA.S_mo_208976.CStarAlgebra}

theorem sub_uniq {B : A.Carrier → Prop} {f : A.Carrier → Cpx} {N₁ N₂ : ℝ}
    (h₁ : HasSubNorm A B f N₁) (h₂ : HasSubNorm A B f N₂) : N₁ = N₂ :=
  le_antisymm (h₁.2.2 N₂ h₂.1 h₂.2.1) (h₂.2.2 N₁ h₁.1 h₁.2.1)

theorem sub_mono {B B' : A.Carrier → Prop} (hBB : ∀ x, B x → B' x) {f : A.Carrier → Cpx}
    {N N' : ℝ} (h : HasSubNorm A B f N) (h' : HasSubNorm A B' f N') : N ≤ N' :=
  h.2.2 N' h'.1 (fun x hx hn => h'.2.1 x (hBB x hx) hn)

theorem hasNorm_iff {f : A.Carrier → Cpx} {N : ℝ} :
    HasNorm A f N ↔ HasSubNorm A (fun _ => True) f N := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun x _ hx => h1 x hx, fun M hM hb => h2 M hM (fun x hx => hb x trivial hx)⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, fun x hx => h1 x trivial hx, fun M hM hb => h2 M hM (fun x _ hx => hb x hx)⟩

theorem exists_sub {B : A.Carrier → Prop} (hz : B A.zero) {f : A.Carrier → Cpx} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, B x → A.norm x ≤ 1 → Cpx.absSq (f x) ≤ K * K) :
    ∃ N, HasSubNorm A B f N ∧ N ≤ K := by
  let g : {x // B x ∧ A.norm x ≤ 1} → ℝ := fun x => ‖toC (f x.1)‖
  have h0 : A.norm A.zero ≤ 1 := by rw [A.norm_zero]; norm_num
  have hne : (Set.range g).Nonempty := ⟨_, Set.mem_range_self ⟨A.zero, hz, h0⟩⟩
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨K, ?_⟩
    rintro r ⟨⟨x, hx, hn⟩, rfl⟩
    exact norm_le_of_absSq hK (hb x hx hn)
  refine ⟨sSup (Set.range g), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (norm_nonneg _).trans (le_csSup hbdd (Set.mem_range_self ⟨A.zero, hz, h0⟩))
  · intro x hx hn
    exact absSq_le_of_norm (le_csSup hbdd (Set.mem_range_self (f := g) ⟨x, hx, hn⟩))
  · intro M hM hbM
    refine csSup_le hne ?_
    rintro r ⟨⟨x, hx, hn⟩, rfl⟩
    exact norm_le_of_absSq hM (hbM x hx hn)
  · refine csSup_le hne ?_
    rintro r ⟨⟨x, hx, hn⟩, rfl⟩
    exact norm_le_of_absSq hK (hb x hx hn)

theorem restrict {B B' : A.Carrier → Prop} (hBB : ∀ x, B x → B' x) (hz : B A.zero)
    {φ p m : A.Carrier → Cpx} {N Np' Nm' : ℝ}
    (hd : IsJordanDecompOn A B' φ p m N Np' Nm') (hB : HasSubNorm A B φ N) :
    ∃ Np Nm, IsJordanDecompOn A B φ p m N Np Nm := by
  obtain ⟨hlp, hlm, hpp, hpm, hsum, _, hnp, hnm, hN⟩ := hd
  obtain ⟨Np, hNp, hNp'⟩ := exists_sub hz hnp.1 (fun x hx hn => hnp.2.1 x (hBB x hx) hn)
  obtain ⟨Nm, hNm, hNm'⟩ := exists_sub hz hnm.1 (fun x hx hn => hnm.2.1 x (hBB x hx) hn)
  refine ⟨Np, Nm, ⟨fun x y hx hy => hlp.1 x y (hBB x hx) (hBB y hy),
      fun c x hx => hlp.2 c x (hBB x hx)⟩,
    ⟨fun x y hx hy => hlm.1 x y (hBB x hx) (hBB y hy), fun c x hx => hlm.2 c x (hBB x hx)⟩,
    fun x hx => hpp x (hBB x hx), fun x hx => hpm x (hBB x hx),
    fun x hx => hsum x (hBB x hx), hB, hNp, hNm, ?_⟩
  apply le_antisymm
  · apply hB.2.2 (Np + Nm) (add_nonneg hNp.1 hNm.1)
    intro x hx hn
    rw [hsum x (hBB x hx)]
    exact tri hNp.1 hNm.1 (hNp.2.1 x hx hn) (hNm.2.1 x hx hn)
  · linarith

theorem decomp_univ {φ p m : A.Carrier → Cpx} {N Np Nm : ℝ}
    (h : IsJordanDecomp A φ p m N Np Nm) :
    IsJordanDecompOn A (fun _ => True) φ p m N Np Nm := by
  obtain ⟨hlp, hlm, hpp, hpm, hsum, hn, hnp, hnm, hN⟩ := h
  exact ⟨⟨fun x y _ _ => hlp.1 x y, fun c x _ => hlp.2 c x⟩,
    ⟨fun x y _ _ => hlm.1 x y, fun c x _ => hlm.2 c x⟩,
    fun x _ => hpp x, fun x _ => hpm x, fun x _ => hsum x,
    hasNorm_iff.1 hn, hasNorm_iff.1 hnp, hasNorm_iff.1 hnm, hN⟩

end Gen

section Part1

theorem part1 (S : SeparableJordanSystem) :
    ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
      IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
      (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
        IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
        (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
      (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
        ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
          IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
          ∀ x, B x → ψp x = φp x ∧ ψm x = φm x) := by
  choose Bx hBxF hBxx hBxN using S.family_cover_norm
  choose dp dm dNB dNp dNm hdec using S.sep_exists
  have hz : ∀ B, S.InFamily B → B S.A.zero := fun B hF => (S.family_subalg B hF).1
  have hnp : ∀ B B', S.InFamily B' → (∀ x, B x → B' x) → HasSubNorm S.A B S.φ S.N →
      HasSubNorm S.A B' S.φ S.N := by
    intro B B' hF' hBB hB
    obtain ⟨-, -, -, -, -, h1, -⟩ := hdec B' hF'
    have e : dNB B' hF' = S.N := le_antisymm
      (h1.2.2 S.N S.φ_norm.1 (fun x _ hx => S.φ_norm.2.1 x hx)) (sub_mono hBB hB h1)
    rw [e] at h1
    exact h1
  have huniq : ∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
      ∀ (p₁ m₁ p₂ m₂ : S.A.Carrier → Cpx) (N₁ Np₁ Nm₁ N₂ Np₂ Nm₂ : ℝ),
      IsJordanDecompOn S.A B S.φ p₁ m₁ N₁ Np₁ Nm₁ →
      IsJordanDecompOn S.A B S.φ p₂ m₂ N₂ Np₂ Nm₂ →
      ∀ x, B x → p₁ x = p₂ x ∧ m₁ x = m₂ x := by
    intro B hF hB p₁ m₁ p₂ m₂ N₁ Np₁ Nm₁ N₂ Np₂ Nm₂ h₁ h₂
    have e₁ : N₁ = S.N := by
      obtain ⟨-, -, -, -, -, h, -⟩ := h₁
      exact sub_uniq h hB
    have e₂ : N₂ = S.N := by
      obtain ⟨-, -, -, -, -, h, -⟩ := h₂
      exact sub_uniq h hB
    subst e₁ e₂
    exact S.sep_unique B hF p₁ m₁ p₂ m₂ _ Np₁ Nm₁ Np₂ Nm₂ h₁ h₂
  have hcoh : ∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
      ∀ (p m : S.A.Carrier → Cpx) (NB Np Nm : ℝ), IsJordanDecompOn S.A B S.φ p m NB Np Nm →
      ∀ x, B x → p x = dp (Bx x) (hBxF x) x ∧ m x = dm (Bx x) (hBxF x) x := by
    intro B hF hB p m NB Np Nm hd x hx
    obtain ⟨B₃, hF₃, h13, h23⟩ := S.family_directed B (Bx x) hF (hBxF x)
    have hB₃ := hnp B B₃ hF₃ h13 hB
    have hd₃ := hdec B₃ hF₃
    have eN : dNB B₃ hF₃ = S.N := by
      obtain ⟨-, -, -, -, -, h, -⟩ := hd₃
      exact sub_uniq h hB₃
    rw [eN] at hd₃
    obtain ⟨Np₁, Nm₁, hr₁⟩ := restrict h13 (hz B hF) hd₃ hB
    obtain ⟨Np₂, Nm₂, hr₂⟩ := restrict h23 (hz _ (hBxF x)) hd₃ (hBxN x)
    have u₁ := huniq B hF hB _ _ _ _ _ _ _ _ _ _ hd hr₁ x hx
    have u₂ := huniq (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ _ _ _ _ _ hr₂
      (hdec (Bx x) (hBxF x)) x (hBxx x)
    exact ⟨u₁.1.trans u₂.1, u₁.2.trans u₂.2⟩
  -- the chosen local decompositions on `Bx x`
  have hpN : ∀ x, HasSubNorm S.A (Bx x) S.φ (dNB (Bx x) (hBxF x)) := fun x => by
    obtain ⟨-, -, -, -, -, h, -⟩ := hdec (Bx x) (hBxF x)
    exact h
  have eBx : ∀ x, dNB (Bx x) (hBxF x) = S.N := fun x => sub_uniq (hpN x) (hBxN x)
  -- pairs of points lie in a common norm-preserving member
  have hpair : ∀ x y, ∃ B₃, S.InFamily B₃ ∧ HasSubNorm S.A B₃ S.φ S.N ∧ B₃ x ∧ B₃ y := by
    intro x y
    obtain ⟨B₃, hF₃, h1, h2⟩ := S.family_directed (Bx x) (Bx y) (hBxF x) (hBxF y)
    exact ⟨B₃, hF₃, hnp _ B₃ hF₃ h1 (hBxN x), h1 x (hBxx x), h2 y (hBxx y)⟩
  have hlinp : ∀ x y, dp (Bx (S.A.add x y)) (hBxF _) (S.A.add x y) =
      Cpx.add (dp (Bx x) (hBxF x) x) (dp (Bx y) (hBxF y) y) ∧
      dm (Bx (S.A.add x y)) (hBxF _) (S.A.add x y) =
      Cpx.add (dm (Bx x) (hBxF x) x) (dm (Bx y) (hBxF y) y) := by
    intro x y
    obtain ⟨B₃, hF₃, hB₃, hx, hy⟩ := hpair x y
    have hxy : B₃ (S.A.add x y) := (S.family_subalg B₃ hF₃).2.1 x y hx hy
    have hc := hcoh B₃ hF₃ hB₃ _ _ _ _ _ (hdec B₃ hF₃)
    obtain ⟨hl, hl', -⟩ := hdec B₃ hF₃
    rw [← (hc _ hxy).1, ← (hc _ hxy).2, hl.1 x y hx hy, hl'.1 x y hx hy, (hc x hx).1,
      (hc x hx).2, (hc y hy).1, (hc y hy).2]
    exact ⟨rfl, rfl⟩
  have hsmp : ∀ c x, dp (Bx (S.A.smul c x)) (hBxF _) (S.A.smul c x) =
      Cpx.mul c (dp (Bx x) (hBxF x) x) ∧
      dm (Bx (S.A.smul c x)) (hBxF _) (S.A.smul c x) = Cpx.mul c (dm (Bx x) (hBxF x) x) := by
    intro c x
    have hcx : Bx x (S.A.smul c x) := (S.family_subalg _ (hBxF x)).2.2.1 c x (hBxx x)
    have hc := hcoh (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hdec (Bx x) (hBxF x))
    obtain ⟨hl, hl', -⟩ := hdec (Bx x) (hBxF x)
    rw [← (hc _ hcx).1, ← (hc _ hcx).2, hl.2 c x (hBxx x), hl'.2 c x (hBxx x)]
    exact ⟨rfl, rfl⟩
  have hposp : ∀ x, (0 ≤ (dp (Bx (S.A.mul (S.A.star x) x)) (hBxF _)
      (S.A.mul (S.A.star x) x)).re ∧
      (dp (Bx (S.A.mul (S.A.star x) x)) (hBxF _) (S.A.mul (S.A.star x) x)).im = 0) ∧
      (0 ≤ (dm (Bx (S.A.mul (S.A.star x) x)) (hBxF _) (S.A.mul (S.A.star x) x)).re ∧
      (dm (Bx (S.A.mul (S.A.star x) x)) (hBxF _) (S.A.mul (S.A.star x) x)).im = 0) := by
    intro x
    have hsub := S.family_subalg _ (hBxF x)
    have hm : Bx x (S.A.mul (S.A.star x) x) :=
      hsub.2.2.2.1 _ _ (hsub.2.2.2.2 x (hBxx x)) (hBxx x)
    have hc := hcoh (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ (hdec (Bx x) (hBxF x))
    obtain ⟨-, -, hp, hp', -⟩ := hdec (Bx x) (hBxF x)
    rw [← (hc _ hm).1, ← (hc _ hm).2]
    exact ⟨hp _ (hBxx x), hp' _ (hBxx x)⟩
  have hsum : ∀ x, S.φ x = Cpx.add (dp (Bx x) (hBxF x) x) (Cpx.neg (dm (Bx x) (hBxF x) x)) := by
    intro x
    obtain ⟨-, -, -, -, h, -⟩ := hdec (Bx x) (hBxF x)
    exact h x (hBxx x)
  -- local norm bounds
  have hloc : ∀ x, ∃ Np Nm : ℝ, HasSubNorm S.A (Bx x) (dp (Bx x) (hBxF x)) Np ∧
      HasSubNorm S.A (Bx x) (dm (Bx x) (hBxF x)) Nm ∧ S.N = Np + Nm := by
    intro x
    obtain ⟨-, -, -, -, -, -, h1, h2, h3⟩ := hdec (Bx x) (hBxF x)
    exact ⟨_, _, h1, h2, (eBx x).symm.trans h3⟩
  have hN0 := S.φ_norm.1
  have hbp : ∀ x, True → S.A.norm x ≤ 1 →
      Cpx.absSq (dp (Bx x) (hBxF x) x) ≤ S.N * S.N := by
    intro x _ hn
    obtain ⟨Np, Nm, h1, h2, h3⟩ := hloc x
    exact absSq_le_of_norm ((norm_le_of_absSq h1.1 (h1.2.1 x (hBxx x) hn)).trans
      (by linarith [h2.1]))
  have hbm : ∀ x, True → S.A.norm x ≤ 1 →
      Cpx.absSq (dm (Bx x) (hBxF x) x) ≤ S.N * S.N := by
    intro x _ hn
    obtain ⟨Np, Nm, h1, h2, h3⟩ := hloc x
    exact absSq_le_of_norm ((norm_le_of_absSq h2.1 (h2.2.1 x (hBxx x) hn)).trans
      (by linarith [h1.1]))
  obtain ⟨Np, hNp, -⟩ := exists_sub (B := fun _ => True) trivial hN0 hbp
  obtain ⟨Nm, hNm, -⟩ := exists_sub (B := fun _ => True) trivial hN0 hbm
  -- pair bound
  have hpb : ∀ x y, S.A.norm x ≤ 1 → S.A.norm y ≤ 1 →
      ‖toC (dp (Bx x) (hBxF x) x)‖ + ‖toC (dm (Bx y) (hBxF y) y)‖ ≤ S.N := by
    intro x y hx hy
    obtain ⟨B₃, hF₃, hB₃, hx₃, hy₃⟩ := hpair x y
    have hc := hcoh B₃ hF₃ hB₃ _ _ _ _ _ (hdec B₃ hF₃)
    obtain ⟨-, -, -, -, -, h0, h1, h2, h3⟩ := hdec B₃ hF₃
    have e := sub_uniq h0 hB₃
    rw [← (hc x hx₃).1, ← (hc y hy₃).2]
    have a1 := norm_le_of_absSq h1.1 (h1.2.1 x hx₃ hx)
    have a2 := norm_le_of_absSq h2.1 (h2.2.1 y hy₃ hy)
    linarith
  have h0n : S.A.norm S.A.zero ≤ 1 := by rw [S.A.norm_zero]; norm_num
  have hNm_le : ∀ x, S.A.norm x ≤ 1 → Nm ≤ S.N - ‖toC (dp (Bx x) (hBxF x) x)‖ := by
    intro x hx
    have hM : 0 ≤ S.N - ‖toC (dp (Bx x) (hBxF x) x)‖ := by
      have := hpb x S.A.zero hx h0n
      linarith [norm_nonneg (toC (dm (Bx S.A.zero) (hBxF S.A.zero) S.A.zero))]
    exact hNm.2.2 _ hM (fun y _ hy => absSq_le_of_norm (by linarith [hpb x y hx hy]))
  have hNsum : S.N = Np + Nm := by
    apply le_antisymm
    · apply S.φ_norm.2.2 (Np + Nm) (add_nonneg hNp.1 hNm.1)
      intro x hx
      rw [hsum x]
      exact tri hNp.1 hNm.1 (hNp.2.1 x trivial hx) (hNm.2.1 x trivial hx)
    · have hM : 0 ≤ S.N - Nm := by
        have := hNm_le S.A.zero h0n
        linarith [norm_nonneg (toC (dp (Bx S.A.zero) (hBxF S.A.zero) S.A.zero))]
      have := hNp.2.2 _ hM (fun x _ hx => absSq_le_of_norm (by linarith [hNm_le x hx]))
      linarith
  have hglob : IsJordanDecomp S.A S.φ (fun x => dp (Bx x) (hBxF x) x)
      (fun x => dm (Bx x) (hBxF x) x) S.N Np Nm :=
    ⟨⟨fun x y => (hlinp x y).1, fun c x => (hsmp c x).1⟩,
      ⟨fun x y => (hlinp x y).2, fun c x => (hsmp c x).2⟩,
      fun x => (hposp x).1, fun x => (hposp x).2, hsum, S.φ_norm,
      hasNorm_iff.2 hNp, hasNorm_iff.2 hNm, hNsum⟩
  refine ⟨fun x => dp (Bx x) (hBxF x) x, fun x => dm (Bx x) (hBxF x) x, Np, Nm, hglob, ?_, ?_⟩
  · intro ψp ψm Mp Mm hψ
    have hU := decomp_univ hψ
    have hpt : ∀ x, ψp x = dp (Bx x) (hBxF x) x ∧ ψm x = dm (Bx x) (hBxF x) x := by
      intro x
      obtain ⟨Np₂, Nm₂, hr⟩ := restrict (B := Bx x) (fun _ _ => trivial) (hz _ (hBxF x)) hU
        (hBxN x)
      exact huniq (Bx x) (hBxF x) (hBxN x) _ _ _ _ _ _ _ _ _ _ hr
        (hdec (Bx x) (hBxF x)) x (hBxx x)
    have e1 : ψp = fun x => dp (Bx x) (hBxF x) x := funext fun x => (hpt x).1
    have e2 : ψm = fun x => dm (Bx x) (hBxF x) x := funext fun x => (hpt x).2
    obtain ⟨-, -, -, -, -, -, hMp, hMm, -⟩ := hψ
    rw [e1] at hMp
    rw [e2] at hMm
    exact ⟨hpt, sub_uniq (hasNorm_iff.1 hMp) hNp, sub_uniq (hasNorm_iff.1 hMm) hNm⟩
  · intro B hF hB ψp ψm NB NpB NmB hd x hx
    exact hcoh B hF hB ψp ψm NB NpB NmB hd x hx

end Part1

section Part2

theorem part2 (A : OMA.S_mo_208976.CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ)
    (hN : HasNorm A φ N) :
    (∃ a : Nat → A.Carrier, IsNormAttainingSeq A φ N a) ∧
      (∀ (a : Nat → A.Carrier) (B : A.Carrier → Prop),
        IsNormAttainingSeq A φ N a → (∀ n, B (a n)) → HasSubNorm A B φ N) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ n : ℕ, ∃ x, A.norm x ≤ 1 ∧
        (0 ≤ N - 1 / ((n : ℝ) + 1) →
          (N - 1 / ((n : ℝ) + 1)) * (N - 1 / ((n : ℝ) + 1)) < Cpx.absSq (φ x)) := by
      intro n
      by_cases hc : 0 ≤ N - 1 / ((n : ℝ) + 1)
      · by_contra H
        push_neg at H
        have hle := hN.2.2 _ hc (fun x hx => (H x hx).2)
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · exact ⟨A.zero, by rw [A.norm_zero]; norm_num, fun h => absurd h hc⟩
    choose a ha using h
    refine ⟨a, fun n => (ha n).1, fun M hM hMN => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hMN)
    have h1 : M < N - 1 / ((n : ℝ) + 1) := by linarith
    have h2 := (ha n).2 (by linarith)
    exact ⟨n, lt_trans (mul_self_lt_mul_self hM h1) h2⟩
  · intro a B hseq hB
    refine ⟨hN.1, fun x _ hx => hN.2.1 x hx, fun M hM hb => ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := hseq.2 M hM hlt
    have := hb (a n) (hB n) (hseq.1 n)
    linarith

end Part2

section M2

open scoped Matrix.Norms.L2Operator

/-- 2×2 complex matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- A Mathlib complex number as a `Cpx`. -/
def ofC (z : ℂ) : Cpx := ⟨z.re, z.im⟩

theorem toC_ofC (z : ℂ) : toC (ofC z) = z := Complex.ext rfl rfl

theorem absSq_ofC (z : ℂ) : Cpx.absSq (ofC z) = ‖z‖ * ‖z‖ := by
  rw [absSq_toC, toC_ofC]

/-- `M₂(ℂ)` with the operator norm as an abstract `C*`-algebra. -/
noncomputable def M2 : OMA.S_mo_208976.CStarAlgebra where
  Carrier := Mat
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => toC c • x
  mul := fun x y => x * y
  star := fun x => x.conjTranspose
  norm := fun x => ‖x‖
  add_assoc := fun x y z => add_assoc x y z
  add_comm := fun x y => add_comm x y
  zero_add := fun x => zero_add x
  neg_add_cancel := fun x => neg_add_cancel x
  one_smul := fun x => by
    show toC Cpx.one • x = x
    rw [toC_one, one_smul]
  mul_smul := fun a b x => by
    show toC (Cpx.mul a b) • x = toC a • toC b • x
    rw [toC_mul, mul_smul]
  smul_add := fun a x y => smul_add (toC a) x y
  add_smul := fun a b x => by
    show toC (Cpx.add a b) • x = toC a • x + toC b • x
    rw [toC_add, add_smul]
  mul_assoc := fun x y z => mul_assoc x y z
  left_distrib := fun x y z => mul_add x y z
  right_distrib := fun x y z => add_mul x y z
  smul_mul := fun c x y => Matrix.smul_mul (toC c) x y
  mul_smul_right := fun c x y => Matrix.mul_smul x (toC c) y
  star_invol := fun x => Matrix.conjTranspose_conjTranspose x
  star_add := fun x y => Matrix.conjTranspose_add x y
  star_smul := fun c x => by
    show (toC c • x).conjTranspose = toC (Cpx.conj c) • x.conjTranspose
    rw [Matrix.conjTranspose_smul, toC_conj]
  star_mul := fun x y => Matrix.conjTranspose_mul x y
  norm_nonneg := fun x => norm_nonneg x
  norm_zero := norm_zero
  norm_eq_zero_iff := fun x => norm_eq_zero
  norm_add_le := fun x y => norm_add_le x y
  norm_smul := fun c x => by
    show ‖toC c • x‖ * ‖toC c • x‖ = Cpx.absSq c * (‖x‖ * ‖x‖)
    rw [norm_smul, absSq_toC]
    ring
  norm_submult := fun x y => norm_mul_le x y
  norm_star := fun x => Matrix.l2_opNorm_conjTranspose x
  norm_cstar := fun x => Matrix.l2_opNorm_conjTranspose_mul_self x

noncomputable def E00 : Mat := Matrix.diagonal ![1, 0]
noncomputable def E11 : Mat := Matrix.diagonal ![0, 1]
noncomputable def Id2 : Mat := Matrix.diagonal ![1, 1]
noncomputable def Dg : Mat := Matrix.diagonal ![1, -1]
noncomputable def E01 : Mat := !![0, 1; 0, 0]
noncomputable def E10 : Mat := !![0, 0; 1, 0]

theorem diag_norm_le (v : Fin 2 → ℂ) (h0 : ‖v 0‖ ≤ 1) (h1 : ‖v 1‖ ≤ 1) :
    ‖(Matrix.diagonal v : Mat)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

theorem nE00 : ‖E00‖ = 1 := by
  refine le_antisymm (diag_norm_le ![1, 0] (by simp) (by simp)) ?_
  rw [E00, Matrix.l2_opNorm_diagonal]
  have := norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0
  simpa using this

theorem nE11 : ‖E11‖ = 1 := by
  refine le_antisymm (diag_norm_le ![0, 1] (by simp) (by simp)) ?_
  rw [E11, Matrix.l2_opNorm_diagonal]
  have := norm_le_pi_norm (![0, 1] : Fin 2 → ℂ) 1
  simpa using this

theorem nId : ‖Id2‖ ≤ 1 := diag_norm_le ![1, 1] (by simp) (by simp)

theorem nDg : ‖Dg‖ ≤ 1 := diag_norm_le ![1, -1] (by simp) (by simp)

theorem entry00 (X : Mat) : ‖X 0 0‖ ≤ ‖X‖ := by
  have e : E00 * X * E00 = X 0 0 • E00 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have h2 : ‖X 0 0 • E00‖ ≤ ‖X‖ := by
    rw [← e]
    calc ‖E00 * X * E00‖ ≤ ‖E00 * X‖ * ‖E00‖ := norm_mul_le _ _
      _ ≤ ‖E00‖ * ‖X‖ * ‖E00‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖X‖ := by rw [nE00]; ring
  rwa [norm_smul, nE00, mul_one] at h2

theorem entry11 (X : Mat) : ‖X 1 1‖ ≤ ‖X‖ := by
  have e : E11 * X * E11 = X 1 1 • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have h2 : ‖X 1 1 • E11‖ ≤ ‖X‖ := by
    rw [← e]
    calc ‖E11 * X * E11‖ ≤ ‖E11 * X‖ * ‖E11‖ := norm_mul_le _ _
      _ ≤ ‖E11‖ * ‖X‖ * ‖E11‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖X‖ := by rw [nE11]; ring
  rwa [norm_smul, nE11, mul_one] at h2

noncomputable def f0 (X : Mat) : Cpx := ofC (X 0 0 - X 1 1)
noncomputable def fp (X : Mat) : Cpx := ofC (X 0 0)
noncomputable def fm (X : Mat) : Cpx := ofC (X 1 1)

/-- The diagonal subalgebra. -/
def isDiag (X : Mat) : Prop := X 0 1 = 0 ∧ X 1 0 = 0

theorem lin_of (g : Mat → ℂ) (hadd : ∀ X Y, g (X + Y) = g X + g Y)
    (hsm : ∀ (c : ℂ) X, g (c • X) = c * g X) :
    IsLinear M2 (fun X => ofC (g X)) := by
  refine ⟨fun (x y : Mat) => toC_inj ?_, fun c (x : Mat) => toC_inj ?_⟩
  · show toC (ofC (g (x + y))) = toC (Cpx.add (ofC (g x)) (ofC (g y)))
    rw [toC_add, toC_ofC, toC_ofC, toC_ofC, hadd]
  · show toC (ofC (g (toC c • x))) = toC (Cpx.mul c (ofC (g x)))
    rw [toC_mul, toC_ofC, toC_ofC, hsm]

theorem linOn {B : Mat → Prop} {f : Mat → Cpx} (h : IsLinear M2 f) : IsLinearOn M2 B f :=
  ⟨fun x y _ _ => h.1 x y, fun c x _ => h.2 c x⟩

theorem lin_f0 : IsLinear M2 f0 :=
  lin_of (fun X => X 0 0 - X 1 1) (fun X Y => by simp only [Matrix.add_apply]; ring)
    (fun c X => by simp only [Matrix.smul_apply, smul_eq_mul]; ring)

theorem lin_fp : IsLinear M2 fp :=
  lin_of (fun X => X 0 0) (fun X Y => by simp only [Matrix.add_apply])
    (fun c X => by simp only [Matrix.smul_apply, smul_eq_mul])

theorem lin_fm : IsLinear M2 fm :=
  lin_of (fun X => X 1 1) (fun X Y => by simp only [Matrix.add_apply])
    (fun c X => by simp only [Matrix.smul_apply, smul_eq_mul])

theorem gram00 (x : Mat) : (x.conjTranspose * x) 0 0 =
    ((Complex.normSq (x 0 0) : ℝ) : ℂ) + ((Complex.normSq (x 1 0) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  rfl

theorem gram11 (x : Mat) : (x.conjTranspose * x) 1 1 =
    ((Complex.normSq (x 0 1) : ℝ) : ℂ) + ((Complex.normSq (x 1 1) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  rfl

theorem pos_fp : IsPositive M2 fp := by
  intro (x : Mat)
  show 0 ≤ (ofC ((x.conjTranspose * x) 0 0)).re ∧ (ofC ((x.conjTranspose * x) 0 0)).im = 0
  rw [gram00]
  refine ⟨?_, ?_⟩
  · show 0 ≤ (((Complex.normSq (x 0 0) : ℝ) : ℂ) + ((Complex.normSq (x 1 0) : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  · show (((Complex.normSq (x 0 0) : ℝ) : ℂ) + ((Complex.normSq (x 1 0) : ℝ) : ℂ)).im = 0
    rw [Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]

theorem pos_fm : IsPositive M2 fm := by
  intro (x : Mat)
  show 0 ≤ (ofC ((x.conjTranspose * x) 1 1)).re ∧ (ofC ((x.conjTranspose * x) 1 1)).im = 0
  rw [gram11]
  refine ⟨?_, ?_⟩
  · show 0 ≤ (((Complex.normSq (x 0 1) : ℝ) : ℂ) + ((Complex.normSq (x 1 1) : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
    exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  · show (((Complex.normSq (x 0 1) : ℝ) : ℂ) + ((Complex.normSq (x 1 1) : ℝ) : ℂ)).im = 0
    rw [Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]

theorem sub_of (B : Mat → Prop) (f : Mat → Cpx) (N : ℝ) (hN0 : 0 ≤ N)
    (hb : ∀ x : Mat, ‖x‖ ≤ 1 → Cpx.absSq (f x) ≤ N * N) (x0 : Mat) (hx0B : B x0)
    (hx0 : ‖x0‖ ≤ 1) (hv : Cpx.absSq (f x0) = N * N) : HasSubNorm M2 B f N := by
  refine ⟨hN0, fun x _ hx => hb x hx, fun M hM hbM => ?_⟩
  have h := hbM x0 hx0B hx0
  rw [hv] at h
  by_contra hlt
  push_neg at hlt
  have := mul_self_lt_mul_self hM hlt
  linarith

theorem bnd_f0 (x : Mat) (hx : ‖x‖ ≤ 1) : Cpx.absSq (f0 x) ≤ 2 * 2 := by
  rw [f0, absSq_ofC]
  have h : ‖x 0 0 - x 1 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [entry00 x, entry11 x])
  exact mul_self_le_mul_self (norm_nonneg _) h

theorem bnd_fp (x : Mat) (hx : ‖x‖ ≤ 1) : Cpx.absSq (fp x) ≤ 1 * 1 := by
  rw [fp, absSq_ofC]
  exact mul_self_le_mul_self (norm_nonneg _) ((entry00 x).trans hx)

theorem bnd_fm (x : Mat) (hx : ‖x‖ ≤ 1) : Cpx.absSq (fm x) ≤ 1 * 1 := by
  rw [fm, absSq_ofC]
  exact mul_self_le_mul_self (norm_nonneg _) ((entry11 x).trans hx)

theorem v_f0 : Cpx.absSq (f0 Dg) = 2 * 2 := by
  rw [f0, absSq_ofC]
  have : Dg 0 0 - Dg 1 1 = 2 := by
    simp [Dg, Matrix.diagonal_apply]
    norm_num
  rw [this]
  norm_num

theorem v_fp : Cpx.absSq (fp E00) = 1 * 1 := by
  rw [fp, absSq_ofC]
  simp [E00, Matrix.diagonal_apply]

theorem v_fm : Cpx.absSq (fm E11) = 1 * 1 := by
  rw [fm, absSq_ofC]
  simp [E11, Matrix.diagonal_apply]

theorem dDg : isDiag Dg := by constructor <;> simp [Dg, Matrix.diagonal_apply]
theorem dE00 : isDiag E00 := by constructor <;> simp [E00, Matrix.diagonal_apply]
theorem dE11 : isDiag E11 := by constructor <;> simp [E11, Matrix.diagonal_apply]
theorem dId : isDiag Id2 := by constructor <;> simp [Id2, Matrix.diagonal_apply]

theorem dec_on (B : Mat → Prop) (h1 : B Dg) (h2 : B E00) (h3 : B E11) :
    IsJordanDecompOn M2 B f0 fp fm 2 1 1 := by
  refine ⟨linOn lin_fp, linOn lin_fm, fun x _ => pos_fp x, fun x _ => pos_fm x, ?_,
    sub_of B f0 2 (by norm_num) bnd_f0 Dg h1 nDg v_f0,
    sub_of B fp 1 (by norm_num) bnd_fp E00 h2 (le_of_eq nE00) v_fp,
    sub_of B fm 1 (by norm_num) bnd_fm E11 h3 (le_of_eq nE11) v_fm, by norm_num⟩
  intro x _
  apply toC_inj
  rw [toC_sub]
  simp only [f0, fp, fm, toC_ofC]

/-- Values of an arbitrary Jordan decomposition on `I`, `E₀₀`, `E₁₁`. -/
theorem vals (B : Mat → Prop) (hDg : B Dg) (hE0 : B E00) (hE1 : B E11) (hI : B Id2)
    {p m : Mat → Cpx} {N Np Nm : ℝ} (hd : IsJordanDecompOn M2 B f0 p m N Np Nm) :
    p E00 = ofC 1 ∧ p E11 = ofC 0 ∧ m E00 = ofC 0 ∧ m E11 = ofC 1 := by
  obtain ⟨hlp, hlm, hpp, hpm, hsum, hN, hNp, hNm, hNs⟩ := hd
  have eN : N = 2 := sub_uniq hN (sub_of B f0 2 (by norm_num) bnd_f0 Dg hDg nDg v_f0)
  have sq0 : M2.mul (M2.star E00) E00 = E00 := by
    show E00.conjTranspose * E00 = E00
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have sq1 : M2.mul (M2.star E11) E11 = E11 := by
    show E11.conjTranspose * E11 = E11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  have hI2 : M2.add E00 E11 = Id2 := by
    show E00 + E11 = Id2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00, E11, Id2, Matrix.diagonal_apply]
  have pa := hpp E00 hE0
  have pb := hpp E11 hE1
  have pc := hpm E00 hE0
  have pe := hpm E11 hE1
  rw [sq0] at pa pc
  rw [sq1] at pb pe
  have s0 := hsum E00 hE0
  have s1 := hsum E11 hE1
  have v0 : f0 E00 = ofC 1 := by
    simp [f0, E00, Matrix.diagonal_apply]
  have v1 : f0 E11 = ofC (-1) := by
    simp [f0, E11, Matrix.diagonal_apply]
  rw [v0] at s0
  rw [v1] at s1
  have r0 := congrArg Cpx.re s0
  have r1 := congrArg Cpx.re s1
  simp only [ofC, Cpx.add, Cpx.neg, Complex.one_re, Complex.neg_re] at r0 r1
  have hpI : p Id2 = Cpx.add (p E00) (p E11) := by rw [← hI2]; exact hlp.1 _ _ hE0 hE1
  have hmI : m Id2 = Cpx.add (m E00) (m E11) := by rw [← hI2]; exact hlm.1 _ _ hE0 hE1
  have bp := norm_le_of_absSq hNp.1 (hNp.2.1 Id2 hI nId)
  have bm := norm_le_of_absSq hNm.1 (hNm.2.1 Id2 hI nId)
  have rp : (toC (p Id2)).re ≤ Np := (Complex.re_le_norm _).trans bp
  have rm : (toC (m Id2)).re ≤ Nm := (Complex.re_le_norm _).trans bm
  rw [hpI] at rp
  rw [hmI] at rm
  simp only [toC, Cpx.add] at rp rm
  have hb : (p E11).re = 0 := by linarith [pa.1, pb.1, pc.1, pe.1]
  have hc : (m E00).re = 0 := by linarith [pa.1, pb.1, pc.1, pe.1]
  refine ⟨toC_inj ?_, toC_inj ?_, toC_inj ?_, toC_inj ?_⟩ <;>
    apply Complex.ext <;> simp only [toC, ofC, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im] <;> linarith [pa.1, pa.2, pb.1, pb.2, pc.1, pc.2, pe.1, pe.2]

/-- Off-diagonal values of a positive functional vanish. -/
theorem offdiag (P : Mat → ℂ) (hadd : ∀ X Y, P (X + Y) = P X + P Y)
    (hsm : ∀ (c : ℂ) X, P (c • X) = c * P X)
    (hpos : ∀ x : Mat, 0 ≤ (P (x.conjTranspose * x)).re ∧ (P (x.conjTranspose * x)).im = 0)
    (Ea Eb Ec Ed : Mat) (h1 : P Ea = 1) (h0 : P Ed = 0)
    (hid : ∀ c : ℂ, (Ea + c • Eb).conjTranspose * (Ea + c • Eb) =
      Ea + c • Eb + (star c) • Ec + (c * star c) • Ed) :
    P Eb = 0 ∧ P Ec = 0 := by
  have hv : ∀ c : ℂ, P ((Ea + c • Eb).conjTranspose * (Ea + c • Eb)) =
      1 + c * P Eb + star c * P Ec := by
    intro c
    rw [hid, hadd, hadd, hadd, hsm, hsm, hsm, h1, h0]
    ring
  have lin0 : ∀ r : ℝ, (∀ t : ℝ, 0 ≤ 1 + t * r) → r = 0 := by
    intro r h
    by_contra hr
    have := h (-2 / r)
    have e : -2 / r * r = -2 := div_mul_cancel₀ _ hr
    linarith
  set w1 := P Eb
  set w2 := P Ec
  have A1 : ∀ t : ℝ, 0 ≤ 1 + t * (w1.re + w2.re) := by
    intro t
    have := (hpos (Ea + (t : ℂ) • Eb)).1
    rw [hv] at this
    simp [Complex.add_re, Complex.mul_re] at this
    linarith
  have A2 : w1.im + w2.im = 0 := by
    have := (hpos (Ea + ((1 : ℝ) : ℂ) • Eb)).2
    rw [hv] at this
    simp [Complex.add_im, Complex.mul_im] at this
    linarith
  have A3 : ∀ t : ℝ, 0 ≤ 1 + t * (w2.im - w1.im) := by
    intro t
    have := (hpos (Ea + (Complex.I * (t : ℂ)) • Eb)).1
    rw [hv] at this
    simp [Complex.add_re, Complex.mul_re] at this
    linarith
  have A4 : w1.re - w2.re = 0 := by
    have := (hpos (Ea + (Complex.I * ((1 : ℝ) : ℂ)) • Eb)).2
    rw [hv] at this
    simp [Complex.add_im, Complex.mul_im] at this
    linarith
  have B1 := lin0 _ A1
  have B3 := lin0 _ A3
  constructor
  · apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; linarith
  · apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; linarith

theorem decomp4 (X : Mat) : X = X 0 0 • E00 + X 0 1 • E01 + X 1 0 • E10 + X 1 1 • E11 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E00, E01, E10, E11, Matrix.diagonal_apply]

theorem decomp2 (X : Mat) (h : isDiag X) : X = X 0 0 • E00 + X 1 1 • E11 := by
  obtain ⟨h1, h2⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E00, E11, Matrix.diagonal_apply, h1, h2]

/-- Linear structure of a decomposition part, transported to `ℂ`. -/
theorem toC_lin {B : Mat → Prop} {p : Mat → Cpx} (hl : IsLinearOn M2 B p) {X Y : Mat}
    (hX : B X) (hY : B Y) : toC (p (X + Y)) = toC (p X) + toC (p Y) := by
  rw [← toC_add]
  exact congrArg toC (hl.1 X Y hX hY)

theorem toC_sm {B : Mat → Prop} {p : Mat → Cpx} (hl : IsLinearOn M2 B p) (c : ℂ) {X : Mat}
    (hX : B X) : toC (p (c • X)) = c * toC (p X) := by
  have h := congrArg toC (hl.2 (ofC c) X hX)
  rw [toC_mul, toC_ofC] at h
  have e : (c • X : Mat) = M2.smul (ofC c) X := by
    show c • X = toC (ofC c) • X
    rw [toC_ofC]
  rw [e]
  exact h

theorem uniq_diag {p m : Mat → Cpx} {N Np Nm : ℝ}
    (hd : IsJordanDecompOn M2 isDiag f0 p m N Np Nm) :
    ∀ x, isDiag x → p x = fp x ∧ m x = fm x := by
  obtain ⟨v1, v2, v3, v4⟩ := vals isDiag dDg dE00 dE11 dId hd
  obtain ⟨hlp, hlm, -⟩ := hd
  have hsm0 : ∀ c : ℂ, isDiag (c • E00) := fun c => by
    constructor <;> simp [E00, Matrix.diagonal_apply]
  have hsm1 : ∀ c : ℂ, isDiag (c • E11) := fun c => by
    constructor <;> simp [E11, Matrix.diagonal_apply]
  intro x hx
  rw [decomp2 x hx]
  constructor
  · apply toC_inj
    rw [toC_lin hlp (hsm0 _) (hsm1 _), toC_sm hlp _ dE00, toC_sm hlp _ dE11, v1, v2]
    simp [fp, toC_ofC, E00, E11, Matrix.diagonal_apply]
  · apply toC_inj
    rw [toC_lin hlm (hsm0 _) (hsm1 _), toC_sm hlm _ dE00, toC_sm hlm _ dE11, v3, v4]
    simp [fm, toC_ofC, E00, E11, Matrix.diagonal_apply]

theorem uniq_univ {p m : Mat → Cpx} {N Np Nm : ℝ}
    (hd : IsJordanDecompOn M2 (fun _ => True) f0 p m N Np Nm) :
    ∀ x, p x = fp x ∧ m x = fm x := by
  obtain ⟨v1, v2, v3, v4⟩ := vals (fun _ => True) trivial trivial trivial trivial hd
  obtain ⟨hlp, hlm, hpp, hpm, -⟩ := hd
  have id1 : ∀ c : ℂ, (E00 + c • E01).conjTranspose * (E00 + c • E01) =
      E00 + c • E01 + (star c) • E10 + (c * star c) • E11 := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, E01, E10, E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
      ring
  have id2 : ∀ c : ℂ, (E11 + c • E10).conjTranspose * (E11 + c • E10) =
      E11 + c • E10 + (star c) • E01 + (c * star c) • E00 := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, E01, E10, E11, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
      ring
  have hP1 : ∀ X Y, toC (p (X + Y)) = toC (p X) + toC (p Y) :=
    fun X Y => toC_lin hlp trivial trivial
  have hP2 : ∀ (c : ℂ) X, toC (p (c • X)) = c * toC (p X) := fun c X => toC_sm hlp c trivial
  have hM1 : ∀ X Y, toC (m (X + Y)) = toC (m X) + toC (m Y) :=
    fun X Y => toC_lin hlm trivial trivial
  have hM2 : ∀ (c : ℂ) X, toC (m (c • X)) = c * toC (m X) := fun c X => toC_sm hlm c trivial
  have pp : ∀ x : Mat, 0 ≤ (toC (p (x.conjTranspose * x))).re ∧
      (toC (p (x.conjTranspose * x))).im = 0 := fun x => hpp x trivial
  have pm : ∀ x : Mat, 0 ≤ (toC (m (x.conjTranspose * x))).re ∧
      (toC (m (x.conjTranspose * x))).im = 0 := fun x => hpm x trivial
  have o1 : toC (p E01) = 0 ∧ toC (p E10) = 0 :=
    offdiag (fun X => toC (p X)) hP1 hP2 pp E00 E01 E10 E11
      (by show toC (p E00) = 1; rw [v1, toC_ofC]) (by show toC (p E11) = 0; rw [v2, toC_ofC]) id1
  have o2 : toC (m E10) = 0 ∧ toC (m E01) = 0 :=
    offdiag (fun X => toC (m X)) hM1 hM2 pm E11 E10 E01 E00
      (by show toC (m E11) = 1; rw [v4, toC_ofC]) (by show toC (m E00) = 0; rw [v3, toC_ofC]) id2
  intro x
  rw [decomp4 x]
  constructor
  · apply toC_inj
    rw [hP1, hP1, hP1, hP2, hP2, hP2, hP2, o1.1, o1.2, v1, v2]
    simp [fp, toC_ofC, E00, E01, E10, E11, Matrix.diagonal_apply]
  · apply toC_inj
    rw [hM1, hM1, hM1, hM2, hM2, hM2, hM2, o2.1, o2.2, v3, v4]
    simp [fm, toC_ofC, E00, E01, E10, E11, Matrix.diagonal_apply]

theorem diag_sub : IsCStarSubalgebra M2 isDiag := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro (x : Mat) (y : Mat) ⟨h1, h2⟩ ⟨h3, h4⟩
    show (x + y) 0 1 = 0 ∧ (x + y) 1 0 = 0
    simp [h1, h2, h3, h4]
  · rintro c (x : Mat) ⟨h1, h2⟩
    show (toC c • x) 0 1 = 0 ∧ (toC c • x) 1 0 = 0
    simp [h1, h2]
  · rintro (x : Mat) (y : Mat) ⟨h1, h2⟩ ⟨h3, h4⟩
    show (x * y) 0 1 = 0 ∧ (x * y) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · rintro (x : Mat) ⟨h1, h2⟩
    show x.conjTranspose 0 1 = 0 ∧ x.conjTranspose 1 0 = 0
    simp [Matrix.conjTranspose_apply, h1, h2]

noncomputable def SJ : SeparableJordanSystem where
  A := M2
  φ := f0
  N := 2
  φ_linear := lin_f0
  φ_selfAdj := fun (x : Mat) => by
    apply toC_inj
    show toC (ofC (x.conjTranspose 0 0 - x.conjTranspose 1 1)) = toC (Cpx.conj (ofC (x 0 0 - x 1 1)))
    rw [toC_conj, toC_ofC, toC_ofC]
    simp [Matrix.conjTranspose_apply]
  φ_norm := hasNorm_iff.2 (sub_of _ f0 2 (by norm_num) bnd_f0 Dg trivial nDg v_f0)
  InFamily := fun B => B = (fun _ => True) ∨ B = isDiag
  family_subalg := by
    rintro B (rfl | rfl)
    · exact ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial,
        fun _ _ => trivial⟩
    · exact diag_sub
  family_directed := fun _ _ _ _ =>
    ⟨fun _ => True, Or.inl rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  family_cover_norm := fun _ =>
    ⟨fun _ => True, Or.inl rfl, trivial, sub_of _ f0 2 (by norm_num) bnd_f0 Dg trivial nDg v_f0⟩
  sep_exists := by
    rintro B (rfl | rfl)
    · exact ⟨fp, fm, 2, 1, 1, dec_on _ trivial trivial trivial⟩
    · exact ⟨fp, fm, 2, 1, 1, dec_on _ dDg dE00 dE11⟩
  sep_unique := by
    rintro B (rfl | rfl) p₁ m₁ p₂ m₂ NB Np₁ Nm₁ Np₂ Nm₂ h₁ h₂ x hx
    · have u₁ := uniq_univ h₁ x
      have u₂ := uniq_univ h₂ x
      exact ⟨u₁.1.trans u₂.1.symm, u₁.2.trans u₂.2.symm⟩
    · have u₁ := uniq_diag h₁ x hx
      have u₂ := uniq_diag h₂ x hx
      exact ⟨u₁.1.trans u₂.1.symm, u₁.2.trans u₂.2.symm⟩

theorem part3 : ∃ S : SeparableJordanSystem,
      (∃ x y : S.A.Carrier, S.A.mul x y ≠ S.A.mul y x) ∧
      0 < S.N ∧
      (∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∃ x, φp x ≠ Cpx.zero) ∧ (∃ y, φm y ≠ Cpx.zero)) ∧
      (∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z) := by
  refine ⟨SJ, ⟨E01, E10, ?_⟩, by show (0 : ℝ) < 2; norm_num, ⟨fp, fm, 1, 1, ?_, ⟨E00, ?_⟩,
    ⟨E11, ?_⟩⟩, ⟨isDiag, Or.inr rfl, sub_of _ f0 2 (by norm_num) bnd_f0 Dg dDg nDg v_f0,
    ⟨E01, ?_⟩⟩⟩
  · intro h
    have h' : E01 * E10 = E10 * E01 := h
    have := congrFun (congrFun h' 0) 0
    simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two] at this
  · have hd := dec_on (fun _ => True) trivial trivial trivial
    obtain ⟨hlp, hlm, hpp, hpm, hsum, hn, hnp, hnm, hN⟩ := hd
    exact ⟨lin_fp, lin_fm, pos_fp, pos_fm, fun x => hsum x trivial, hasNorm_iff.2 hn,
      hasNorm_iff.2 hnp, hasNorm_iff.2 hnm, hN⟩
  · intro h
    have := congrArg Cpx.re h
    simp [fp, ofC, Cpx.zero, E00, Matrix.diagonal_apply] at this
  · intro h
    have := congrArg Cpx.re h
    simp [fm, ofC, Cpx.zero, E11, Matrix.diagonal_apply] at this
  · rintro ⟨h, -⟩
    simp [E01] at h

end M2

end OMA.S_mo_208976.Proof

theorem OMA.solution : type_of% @OMA.S_mo_208976.main := by
  refine ⟨fun S => OMA.S_mo_208976.Proof.part1 S, fun A φ N hN => OMA.S_mo_208976.Proof.part2 A φ N hN,
    OMA.S_mo_208976.Proof.part3⟩
