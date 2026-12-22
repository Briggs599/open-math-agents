import OMAStatements.S_mo_373659
import Mathlib

/-!
Plan. The three entries of a rectangle class modulo the two degeneracies are classified by
`a - b - c`, so the diagonal `(3a, a, a)` gives an isomorphism. An arbitrary abelian group `G`
embeds into `G →₀ T²`: take a maximal independent subset `S`, send `s ∈ S` to a point of the
circle with the same order in the coordinate `s`, extend by divisibility, and use maximality
to see that the extension is injective.
-/

open Function Set

namespace Zc373659

open OMA.S_mo_373659

universe u

theorem circle_ex (N : ℕ) : ∃ c : AddCircle (1 : ℝ), ∀ n : ℤ, n • c = 0 ↔ (N : ℤ) ∣ n := by
  have e : ∀ (n : ℤ) (x : ℝ),
      n • (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ m : ℤ, (m : ℝ) = (n : ℝ) * x := by
    intro n x
    have h : n • (x : AddCircle (1 : ℝ)) = ((n • x : ℝ) : AddCircle (1 : ℝ)) := rfl
    rw [h, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    refine ⟨((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)), fun n => Iff.trans (e n _) ?_⟩
    constructor
    · rintro ⟨m, hm⟩
      have hn0 : n = 0 := by
        by_contra hn
        have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
        have h3 : (((m : ℚ) / (n : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
          rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, hm]
          exact mul_div_cancel_left₀ _ hn'
        exact irrational_sqrt_two ⟨_, h3⟩
      rw [hn0]
      exact dvd_zero _
    · intro hd
      have hn0 : n = 0 := by
        have h1 : (0 : ℤ) ∣ n := by simpa using hd
        exact zero_dvd_iff.1 h1
      exact ⟨0, by rw [hn0, Int.cast_zero, zero_mul]⟩
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    refine ⟨(((N : ℝ)⁻¹ : ℝ) : AddCircle (1 : ℝ)), fun n => Iff.trans (e n _) ?_⟩
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h2 : (n : ℝ) = (N : ℝ) * (m : ℝ) := by
        rw [hm]
        field_simp
      exact_mod_cast h2
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      push_cast
      field_simp

/-- every element of `G` has a point of `T` with the same annihilator in `ℤ` -/
def Good (T G : Type*) [AddCommGroup T] [AddCommGroup G] : Prop :=
  ∀ g : G, ∃ t : T, ∀ n : ℤ, n • t = 0 ↔ n • g = 0

theorem good_torus (G : Type*) [AddCommGroup G] : Good Torus G := by
  intro g
  obtain ⟨c, hc⟩ := circle_ex (addOrderOf g)
  have h2 : ∀ n : ℤ, ((addOrderOf g : ℕ) : ℤ) ∣ n ↔ n • g = 0 :=
    fun n => addOrderOf_dvd_iff_zsmul_eq_zero
  refine ⟨(c, 0), fun n => Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ((hc n).trans (h2 n))⟩
  · exact congrArg Prod.fst h
  · exact Prod.ext h (zsmul_zero n)

theorem div_circle (n : ℤ) (hn : n ≠ 0) (t : AddCircle (1 : ℝ)) :
    ∃ s : AddCircle (1 : ℝ), n • s = t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨(((n : ℝ)⁻¹ * x : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  have h : n • (((n : ℝ)⁻¹ * x : ℝ) : AddCircle (1 : ℝ)) =
      ((n • ((n : ℝ)⁻¹ * x) : ℝ) : AddCircle (1 : ℝ)) := rfl
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h2 : n • ((n : ℝ)⁻¹ * x) = x := by
    rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  rw [h, h2]

def Dvb (T : Type*) [AddCommGroup T] : Prop := ∀ n : ℤ, n ≠ 0 → ∀ t : T, ∃ s : T, n • s = t

theorem dvb_torus : Dvb Torus := by
  intro n hn t
  obtain ⟨a, ha⟩ := div_circle n hn t.1
  obtain ⟨b, hb⟩ := div_circle n hn t.2
  exact ⟨(a, b), Prod.ext ha hb⟩

theorem dvb_finsupp (I : Type*) (T : Type*) [AddCommGroup T] (h : Dvb T) : Dvb (I →₀ T) := by
  classical
  intro n hn f
  choose s hs using h n hn
  refine ⟨Finsupp.onFinset f.support (fun i => if f i = 0 then 0 else s (f i)) ?_, ?_⟩
  · intro i hi
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hi (if_pos h0)
  · refine Finsupp.ext fun i => ?_
    show n • (if f i = 0 then (0 : T) else s (f i)) = f i
    by_cases h0 : f i = 0
    · rw [if_pos h0, h0, smul_zero]
    · rw [if_neg h0, hs]

section
variable {G : Type u} [AddCommGroup G]

/-- integral relations -/
noncomputable def phi (G : Type u) [AddCommGroup G] : (G →₀ ℤ) →ₗ[ℤ] G :=
  Finsupp.linearCombination ℤ (fun g : G => g)

theorem phi_single (g : G) (n : ℤ) : phi G (Finsupp.single g n) = n • g :=
  Finsupp.linearCombination_single ℤ n g

theorem phi_zero {b : G →₀ ℤ} (h : ∀ x, b x • x = 0) : phi G b = 0 := by
  have h1 : phi G b = b.sum fun x c => c • x := Finsupp.linearCombination_apply ℤ b
  rw [h1]
  exact Finset.sum_eq_zero fun x _ => h x

def Indep (S : Set G) : Prop :=
  ∀ a : G →₀ ℤ, (∀ g, a g ≠ 0 → g ∈ S) → phi G a = 0 → ∀ g, a g • g = 0

theorem ex_max (G : Type u) [AddCommGroup G] :
    ∃ S : Set G, Indep S ∧ ∀ T : Set G, Indep T → S ⊆ T → T ⊆ S := by
  classical
  obtain ⟨m, hm⟩ := zorn_subset {S : Set G | Indep S} (by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro a ha h0
    have key : ∀ F : Finset G, (∀ g ∈ F, g ∈ ⋃₀ c) → F = ∅ ∨ ∃ s ∈ c, ∀ g ∈ F, g ∈ s := by
      intro F
      refine Finset.induction_on F ?_ ?_
      · intro _
        exact Or.inl rfl
      · intro x F' _ ih h
        right
        obtain ⟨t, htc, hxt⟩ := h x (Finset.mem_insert_self x F')
        rcases ih (fun g hg => h g (Finset.mem_insert_of_mem hg)) with h1 | ⟨s, hsc, hs⟩
        · refine ⟨t, htc, fun g hg => ?_⟩
          rcases Finset.mem_insert.1 hg with h2 | h2
          · rw [h2]
            exact hxt
          · rw [h1] at h2
            exact absurd h2 (Finset.notMem_empty g)
        · rcases hch.total htc hsc with hts | hst
          · refine ⟨s, hsc, fun g hg => ?_⟩
            rcases Finset.mem_insert.1 hg with h2 | h2
            · rw [h2]
              exact hts hxt
            · exact hs g h2
          · refine ⟨t, htc, fun g hg => ?_⟩
            rcases Finset.mem_insert.1 hg with h2 | h2
            · rw [h2]
              exact hxt
            · exact hst (hs g h2)
    rcases key a.support (fun g hg => ha g (Finsupp.mem_support_iff.1 hg)) with h1 | ⟨s, hsc, hs⟩
    · intro g
      have h2 : a = 0 := Finsupp.support_eq_empty.1 h1
      rw [h2, Finsupp.zero_apply, zero_smul]
    · exact hc hsc a (fun g hg => hs g (Finsupp.mem_support_iff.2 hg)) h0)
  exact ⟨m, hm.1, fun T hT hle => hm.2 hT hle⟩

/-- relations supported in `S` -/
def supp (S : Set G) : AddSubgroup (G →₀ ℤ) where
  carrier := {a | ∀ g, a g ≠ 0 → g ∈ S}
  zero_mem' := fun g hg => absurd rfl hg
  add_mem' := by
    intro a b ha hb g hg
    by_contra hS
    have h1 : a g = 0 := by
      by_contra h
      exact hS (ha g h)
    have h2 : b g = 0 := by
      by_contra h
      exact hS (hb g h)
    apply hg
    rw [Finsupp.add_apply, h1, h2, add_zero]
  neg_mem' := by
    intro a ha g hg
    refine ha g fun h => hg ?_
    rw [Finsupp.neg_apply, h, neg_zero]

/-- the coordinatewise map -/
noncomputable def psi {T : Type*} [AddCommGroup T] (τ : G → T) : (G →₀ ℤ) →+ (G →₀ T) where
  toFun a := Finsupp.onFinset a.support (fun g => a g • τ g) (by
    intro g h
    rw [Finsupp.mem_support_iff]
    intro h0
    exact h (by rw [h0, zero_smul]))
  map_zero' := by
    refine Finsupp.ext fun g => ?_
    exact zero_smul ℤ (τ g)
  map_add' := by
    intro a b
    refine Finsupp.ext fun g => ?_
    exact add_smul (a g) (b g) (τ g)

theorem psi_apply {T : Type*} [AddCommGroup T] (τ : G → T) (a : G →₀ ℤ) (g : G) :
    psi τ a g = a g • τ g := rfl

theorem embed (G : Type u) [AddCommGroup G] (T : Type) [AddCommGroup T] (hT : Good T G)
    (hD : Dvb T) : ∃ e : G →+ (G →₀ T), Injective e := by
  classical
  choose τ hτ using hT
  obtain ⟨S, hS, hmax⟩ := ex_max G
  let f : supp S →+ G := (phi G).toAddMonoidHom.comp (supp S).subtype
  let p : supp S →+ (G →₀ T) := (psi τ).comp (supp S).subtype
  have hf : ∀ (a : G →₀ ℤ) (ha : a ∈ supp S), f ⟨a, ha⟩ = phi G a := fun _ _ => rfl
  have hp : ∀ (a : G →₀ ℤ) (ha : a ∈ supp S), p ⟨a, ha⟩ = psi τ a := fun _ _ => rfl
  have hk : f.ker ≤ p.ker := by
    rintro ⟨a, ha⟩ h0
    have h1 : phi G a = 0 := h0
    have h2 := hS a ha h1
    have h3 : psi τ a = 0 := by
      refine Finsupp.ext fun g => ?_
      rw [psi_apply]
      exact (hτ g (a g)).2 (h2 g)
    exact h3
  letI : DivisibleBy (G →₀ T) ℤ :=
    divisibleByOfSMulRightSurj (G →₀ T) ℤ
      (fun {n} hn => fun t => dvb_finsupp G T hD n hn t)
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible (G →₀ T)).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift f) (QuotientAddGroup.kerLift_injective f)
    (QuotientAddGroup.lift f.ker p hk)
  have he' : ∀ a : G →₀ ℤ, a ∈ supp S → e (phi G a) = psi τ a := by
    intro a ha
    exact DFunLike.congr_fun he (QuotientAddGroup.mk (⟨a, ha⟩ : supp S))
  refine ⟨e, (injective_iff_map_eq_zero e).2 fun g hg => ?_⟩
  by_cases hI : Indep (insert g S)
  · have hgS : g ∈ S := hmax _ hI (Set.subset_insert g S) (Set.mem_insert g S)
    have hm : Finsupp.single g (1 : ℤ) ∈ supp S := by
      intro x hx
      by_cases hxg : g = x
      · rw [← hxg]
        exact hgS
      · exact absurd (Finsupp.single_eq_of_ne' hxg) hx
    have h1 := he' _ hm
    rw [phi_single, one_smul, hg] at h1
    have h2 : psi τ (Finsupp.single g (1 : ℤ)) g = 0 := by
      rw [← h1]
      rfl
    rw [psi_apply, Finsupp.single_eq_same] at h2
    have h3 := (hτ g 1).1 h2
    rwa [one_smul] at h3
  · exfalso
    apply hI
    intro a ha h0
    have hb : a - Finsupp.single g (a g) ∈ supp S := by
      intro x hx
      by_cases hxg : g = x
      · exfalso
        apply hx
        rw [← hxg, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self]
      · have h1 : a x ≠ 0 := by
          intro h
          apply hx
          rw [Finsupp.sub_apply, h, Finsupp.single_eq_of_ne' hxg, sub_zero]
        rcases Set.mem_insert_iff.1 (ha x h1) with h2 | h2
        · exact absurd h2.symm hxg
        · exact h2
    have h1 : phi G (a - Finsupp.single g (a g)) = -(a g • g) := by
      rw [map_sub, h0, phi_single, zero_sub]
    have h2 := he' _ hb
    rw [h1, map_neg, map_zsmul, hg, smul_zero, neg_zero] at h2
    have h3 : ∀ x, (a - Finsupp.single g (a g)) x • x = 0 := by
      intro x
      apply (hτ x _).1
      rw [← psi_apply, ← h2]
      rfl
    have h4 : a g • g = 0 := by
      have h5 := phi_zero h3
      rw [h1] at h5
      exact neg_eq_zero.1 h5
    intro x
    by_cases hxg : g = x
    · rw [← hxg]
      exact h4
    · have h6 := h3 x
      rwa [Finsupp.sub_apply, Finsupp.single_eq_of_ne' hxg, sub_zero] at h6

end

section
variable {M : Type*} [AddCommGroup M]

theorem aux1 (a1 a2 a3 b1 b2 b3 s t : M) (h1 : s + t = -a1 + b1) (h2 : s = -a2 + b2)
    (h3 : t = -a3 + b3) : a1 - a2 - a3 = b1 - b2 - b3 := by
  subst h2
  subst h3
  have h : b1 = a1 + ((-a2 + b2) + (-a3 + b3)) := by
    rw [h1]
    abel
  rw [h]
  abel

theorem aux2 (a1 a2 a3 b1 b2 b3 : M) (h : a1 - a2 - a3 = b1 - b2 - b3) :
    (-a2 + b2) + (-a3 + b3) = -a1 + b1 := by
  have h' : a1 = b1 - b2 - b3 + a2 + a3 := by
    rw [← h]
    abel
  rw [h']
  abel

theorem aux3 (n : ℤ) (hn : n = 3) (a : M) : n • a - a - a = a := by
  subst hn
  abel

end

theorem five (I : Type u) (a b : Triple I) :
    QuotientAddGroup.mk' (degeneracy I).range a = QuotientAddGroup.mk' (degeneracy I).range b ↔
      a.1 - a.2.1 - a.2.2 = b.1 - b.2.1 - b.2.2 := by
  constructor
  · intro h
    have h' : -a + b ∈ (degeneracy I).range := QuotientAddGroup.eq.1 h
    obtain ⟨t, ht⟩ := h'
    have c1 : t.1 + t.2 = -a.1 + b.1 := congrArg (fun z : Triple I => z.1) ht
    have c2 : t.1 = -a.2.1 + b.2.1 := congrArg (fun z : Triple I => z.2.1) ht
    have c3 : t.2 = -a.2.2 + b.2.2 := congrArg (fun z : Triple I => z.2.2) ht
    exact aux1 _ _ _ _ _ _ _ _ c1 c2 c3
  · intro h
    have h' : -a + b ∈ (degeneracy I).range :=
      ⟨(-a.2.1 + b.2.1, -a.2.2 + b.2.2),
        Prod.ext (aux2 _ _ _ _ _ _ h) (Prod.ext rfl rfl)⟩
    exact QuotientAddGroup.eq.2 h'

theorem deg3 : fixedDegree = 3 := by
  first
    | rfl
    | decide
    | norm_num [fixedDegree, turn]

theorem diag_red (I : Type u) (a : Coeff I) :
    (diagonal I a).1 - (diagonal I a).2.1 - (diagonal I a).2.2 = a :=
  aux3 fixedDegree deg3 a

theorem classes_bij (I : Type u) : Bijective (classes I) := by
  constructor
  · intro a b h
    have h1 := (five I (diagonal I a) (diagonal I b)).1 h
    rw [diag_red, diag_red] at h1
    exact h1
  · intro z
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    exact ⟨t.1 - t.2.1 - t.2.2, (five I _ _).2 (diag_red I _)⟩

theorem gauss_ell (L : Type*) [Field L] [CharZero L] : (gaussian L).IsElliptic := by
  refine ⟨?_⟩
  have h : (gaussian L).Δ = 64 := by
    simp only [gaussian, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h, isUnit_iff_ne_zero]
  norm_num

theorem eis_ell (L : Type*) [Field L] [CharZero L] : (eisenstein L).IsElliptic := by
  refine ⟨?_⟩
  have h : (eisenstein L).Δ = -432 := by
    simp only [eisenstein, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h, isUnit_iff_ne_zero]
  norm_num

theorem surf_aux (I K : Type u) [Field K] [CharZero K] [Algebra ℂ K] (x y : I → K)
    (h1 : AlgebraicIndependent ℂ x) (h2 : ∀ i, y i ^ 2 = x i ^ 3 + 1) : surfaceField I := by
  haveI : CharZero (ground x y) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (ground x y)).injective
  exact ⟨K, inferInstance, inferInstance, inferInstance, x, y, h1, h2,
    PerfectField.ofCharZero, gauss_ell _, eis_ell _⟩

theorem surf (I : Type u) : surfaceField I := by
  let F := FractionRing (MvPolynomial I ℂ)
  let K := AlgebraicClosure F
  let f : MvPolynomial I ℂ →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ F K).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial I ℂ) F)
  have hf : Injective f := by
    have h1 : Injective (algebraMap (MvPolynomial I ℂ) F) := IsFractionRing.injective _ _
    have h2 : Injective (algebraMap F K) := (algebraMap F K).injective
    exact h2.comp h1
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hx := (MvPolynomial.algebraicIndependent_X I ℂ).map' hf
  have hy : ∀ i, ∃ z : K, z ^ 2 = (f ∘ MvPolynomial.X) i ^ 3 + 1 :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose y hy' using hy
  exact surf_aux I K (f ∘ MvPolynomial.X) y hx hy'

theorem noroot : ¬∃ a b : ℚ, a ^ 2 - b ^ 2 + a + 1 = 0 ∧ 2 * a * b + b = 0 := by
  rintro ⟨a, b, h1, h2⟩
  have h3 : b * (2 * a + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with hb | ha
  · rw [hb] at h1
    nlinarith [sq_nonneg (2 * a + 1)]
  · have ha' : a = -1 / 2 := by linarith
    rw [ha'] at h1
    have h4 : (3 : ℚ) = (2 * b) ^ 2 := by linarith
    have h5 : ((3 : ℕ) : ℝ) = (2 * (b : ℝ)) ^ 2 := by exact_mod_cast h4
    have h6 : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) :=
      Nat.Prime.irrational_sqrt (by norm_num)
    rw [h5, Real.sqrt_sq_eq_abs] at h6
    apply h6
    refine ⟨|2 * b|, ?_⟩
    rw [Rat.cast_abs, Rat.cast_mul, Rat.cast_ofNat]

theorem turn3 (v : ℤ × ℤ) : turn (turn (turn v)) = v := by
  apply Prod.ext
  · simp only [turn]
    ring
  · simp only [turn]
    ring

end Zc373659

theorem OMA.solution : type_of% @OMA.S_mo_373659.main := by
  refine ⟨Zc373659.noroot, Zc373659.turn3, Zc373659.deg3, fun G _ =>
    ⟨Zc373659.surf G, fun a b => Zc373659.five G a b, Zc373659.classes_bij G, ?_⟩⟩
  obtain ⟨e, he⟩ := Zc373659.embed G OMA.S_mo_373659.Torus (Zc373659.good_torus G)
    Zc373659.dvb_torus
  exact ⟨e, (Zc373659.classes_bij G).1.comp he⟩
