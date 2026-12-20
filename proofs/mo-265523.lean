import OMAStatements.S_mo_265523


namespace D248CW

open OMA.S_mo_265523

section General

variable {R E : Type} [CommRing R] [Ring E] [Algebra R E] (D : S1DGA R E)

theorem lie_apply (x : E) : lieDeriv D x = D.d (D.ι x) + D.ι (D.d x) := rfl

theorem cd_apply (N : ℕ) (f : Fin (N + 1) → E) (k : Fin (N + 1)) :
    cartanDiff D N f k = if h : k.val = 0 then D.d (f k)
      else D.d (f k) - D.ι (f ⟨k.val - 1, by omega⟩) := rfl

theorem cw_apply (C : S1Connection D) (N : ℕ) (f : Fin (N + 1) → E) :
    chernWeilMap D C N f = ∑ k : Fin (N + 1),
      ((D.d C.θ) ^ k.val * f k - (D.d C.θ) ^ k.val * C.θ * D.ι (f k)) := rfl

variable (C : S1Connection D)

theorem eps_curv : D.ε (D.d C.θ) = D.d C.θ := by
  rw [D.ε_d, C.ε_θ, map_neg, neg_neg]

theorem d_pow_mul : ∀ (k : ℕ) (y : E), D.d ((D.d C.θ) ^ k * y) = (D.d C.θ) ^ k * D.d y
  | 0, y => by rw [pow_zero, one_mul, one_mul]
  | k + 1, y => by
    rw [pow_succ, mul_assoc, d_pow_mul k, D.d_leibniz, D.d_sq, zero_mul, zero_add, eps_curv,
      ← mul_assoc]

theorem i_pow_mul : ∀ (k : ℕ) (y : E), D.ι ((D.d C.θ) ^ k * y) = (D.d C.θ) ^ k * D.ι y
  | 0, y => by rw [pow_zero, one_mul, one_mul]
  | k + 1, y => by
    rw [pow_succ, mul_assoc, i_pow_mul k, D.ι_leibniz, C.ι_curv, zero_mul, zero_add, eps_curv,
      ← mul_assoc]

theorem d_theta_mul (z : E) : D.d (C.θ * z) = D.d C.θ * z - C.θ * D.d z := by
  rw [D.d_leibniz, C.ε_θ, neg_mul, sub_eq_add_neg]

theorem i_theta_mul (z : E) : D.ι (C.θ * z) = z - C.θ * D.ι z := by
  rw [D.ι_leibniz, C.ι_θ, C.ε_θ, one_mul, neg_mul, sub_eq_add_neg]

theorem i_term (k : ℕ) (x : E) :
    D.ι ((D.d C.θ) ^ k * x - (D.d C.θ) ^ k * C.θ * D.ι x) = 0 := by
  rw [map_sub, mul_assoc, i_pow_mul D C, i_pow_mul D C, i_theta_mul D C, D.ι_sq, mul_zero,
    sub_zero, sub_self]

theorem i_cw (N : ℕ) (g : Fin (N + 1) → E) : D.ι (chernWeilMap D C N g) = 0 := by
  rw [cw_apply, map_sum]
  exact Finset.sum_eq_zero (fun k _ => i_term D C k.val (g k))

theorem d_term (k : ℕ) (x : E) (hx : lieDeriv D x = 0) :
    D.d ((D.d C.θ) ^ k * x - (D.d C.θ) ^ k * C.θ * D.ι x) =
      ((D.d C.θ) ^ k * D.d x - (D.d C.θ) ^ k * C.θ * D.ι (D.d x)) -
        (D.d C.θ) ^ k * (D.d C.θ * D.ι x) := by
  have hdi : D.d (D.ι x) = -D.ι (D.d x) := by
    rw [lie_apply] at hx
    exact eq_neg_of_add_eq_zero_left hx
  rw [map_sub, mul_assoc, d_pow_mul D C, d_pow_mul D C, d_theta_mul D C, hdi, mul_sub, mul_neg,
    mul_neg, mul_assoc]
  grind

/-- Successor rotation of `Fin (N + 1)`, forward map. -/
def rotF (N : ℕ) (k : Fin (N + 1)) : Fin (N + 1) :=
  if h : k.val < N then ⟨k.val + 1, by omega⟩ else ⟨0, Nat.succ_pos N⟩

/-- Successor rotation of `Fin (N + 1)`, backward map. -/
def rotB (N : ℕ) (k : Fin (N + 1)) : Fin (N + 1) :=
  if h : k.val = 0 then ⟨N, Nat.lt_succ_self N⟩
  else ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩

theorem rotF_lt (N : ℕ) (k : Fin (N + 1)) (h : k.val < N) : (rotF N k).val = k.val + 1 := by
  unfold rotF
  rw [dif_pos h]

theorem rotF_ge (N : ℕ) (k : Fin (N + 1)) (h : ¬ k.val < N) : (rotF N k).val = 0 := by
  unfold rotF
  rw [dif_neg h]

theorem rotB_zero (N : ℕ) (k : Fin (N + 1)) (h : k.val = 0) : (rotB N k).val = N := by
  unfold rotB
  rw [dif_pos h]

theorem rotB_pos (N : ℕ) (k : Fin (N + 1)) (h : ¬ k.val = 0) : (rotB N k).val = k.val - 1 := by
  unfold rotB
  rw [dif_neg h]

/-- Successor rotation of `Fin (N + 1)`. -/
def rot (N : ℕ) : Fin (N + 1) ≃ Fin (N + 1) where
  toFun := rotF N
  invFun := rotB N
  left_inv k := by
    apply Fin.ext
    have hk := k.isLt
    by_cases h1 : k.val < N
    · have e := rotF_lt N k h1
      have hne : ¬ (rotF N k).val = 0 := by omega
      rw [rotB_pos N _ hne, e]
      omega
    · have e := rotF_ge N k h1
      rw [rotB_zero N _ e]
      omega
  right_inv k := by
    apply Fin.ext
    have hk := k.isLt
    by_cases h1 : k.val = 0
    · have e := rotB_zero N k h1
      have hge : ¬ (rotB N k).val < N := by omega
      rw [rotF_ge N _ hge]
      omega
    · have e := rotB_pos N k h1
      have hlt : (rotB N k).val < N := by omega
      rw [rotF_lt N _ hlt, e]
      omega

theorem sub_sum_key {n : ℕ} (F G H : Fin n → E) (h : ∑ k, G k = ∑ k, H k) :
    ∑ k, (F k - G k) = ∑ k, (F k - H k) := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h]

theorem d_cw (N : ℕ) (hnil : (D.d C.θ) ^ (N + 1) = 0) (f : Fin (N + 1) → E)
    (hf : ∀ k, lieDeriv D (f k) = 0) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  have hsplit : ∀ k : Fin (N + 1),
      ((D.d C.θ) ^ k.val * cartanDiff D N f k -
          (D.d C.θ) ^ k.val * C.θ * D.ι (cartanDiff D N f k)) =
        ((D.d C.θ) ^ k.val * D.d (f k) - (D.d C.θ) ^ k.val * C.θ * D.ι (D.d (f k))) -
          (if h : k.val = 0 then 0 else (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) := by
    intro k
    rw [cd_apply]
    by_cases h : k.val = 0
    · rw [dif_pos h, dif_pos h, sub_zero]
    · rw [dif_neg h, dif_neg h, map_sub, D.ι_sq, sub_zero, mul_sub, sub_right_comm]
  have hrot : ∑ k : Fin (N + 1), (D.d C.θ) ^ k.val * (D.d C.θ * D.ι (f k)) =
      ∑ k : Fin (N + 1),
        (if h : k.val = 0 then 0 else (D.d C.θ) ^ k.val * D.ι (f ⟨k.val - 1, by omega⟩)) := by
    refine Fintype.sum_equiv (rot N) _ _ (fun k => ?_)
    have hk := k.isLt
    by_cases h : k.val < N
    · have e1 : rot N k = ⟨k.val + 1, by omega⟩ := Fin.ext (rotF_lt N k h)
      rw [e1]
      have hne : ¬ ((⟨k.val + 1, by omega⟩ : Fin (N + 1)).val = 0) := by simp
      rw [dif_neg hne, ← mul_assoc, ← pow_succ]
      show (D.d C.θ) ^ (k.val + 1) * D.ι (f k) =
        (D.d C.θ) ^ (k.val + 1) * D.ι (f ⟨k.val + 1 - 1, by omega⟩)
      rw [show (⟨k.val + 1 - 1, by omega⟩ : Fin (N + 1)) = k from Fin.ext (by simp)]
    · have e1 : rot N k = ⟨0, by omega⟩ := Fin.ext (rotF_ge N k h)
      have hkN : k.val = N := by omega
      rw [e1]
      have he : (⟨0, by omega⟩ : Fin (N + 1)).val = 0 := rfl
      rw [dif_pos he, ← mul_assoc, ← pow_succ, hkN, hnil, zero_mul]
  rw [cw_apply, cw_apply, map_sum]
  rw [Finset.sum_congr rfl (fun k _ => d_term D C k.val (f k) (hf k)),
    Finset.sum_congr rfl (fun k _ => hsplit k)]
  exact sub_sum_key _ _ _ hrot

theorem cw_basic (N : ℕ) (hnil : (D.d C.θ) ^ (N + 1) = 0) (A : Submodule R E)
    (hA : A ≤ invSubmodule D) (hdA : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A)
    (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    chernWeilMap D C N f ∈ basicSubmodule D := by
  have hL : ∀ k, lieDeriv D (f k) = 0 := fun k => hA (hf k)
  refine Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr (i_cw D C N f), ?_⟩
  show lieDeriv D (chernWeilMap D C N f) = 0
  rw [lie_apply, i_cw, map_zero, zero_add, d_cw D C N hnil f hL, i_cw]

theorem cd_sq (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (f : Fin (N + 1) → E) (hf : ∀ k, f k ∈ A) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  funext k
  have hL : ∀ j, lieDeriv D (f j) = 0 := fun j => hA (hf j)
  rw [cd_apply, Pi.zero_apply]
  by_cases h : k.val = 0
  · rw [dif_pos h, cd_apply, dif_pos h, D.d_sq]
  · rw [dif_neg h, cd_apply, dif_neg h, cd_apply]
    have hl := hL ⟨k.val - 1, by omega⟩
    rw [lie_apply] at hl
    by_cases h2 : (⟨k.val - 1, by omega⟩ : Fin (N + 1)).val = 0
    · rw [dif_pos h2, map_sub, D.d_sq, zero_sub, ← neg_add', hl, neg_zero]
    · rw [dif_neg h2, map_sub, map_sub, D.d_sq, D.ι_sq, sub_zero, zero_sub, ← neg_add', hl,
        neg_zero]

end General

end D248CW

namespace D248CW

open OMA.S_mo_265523

theorem descent {R E : Type} [CommRing R] [Ring E] [Algebra R E] (D : S1DGA R E)
    (C : S1Connection D) (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (hdA : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) (hnil : (D.d C.θ) ^ (N + 1) = 0) :
    ∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
      ∀ (f : Fin (N + 1) → E)
        (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
        (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
        HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
          Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩ := by
  let subA : Submodule R (Fin (N + 1) → E) := Submodule.pi Set.univ (fun _ => A)
  let Z : Submodule R (Fin (N + 1) → E) := subA ⊓ LinearMap.ker (cartanDiff D N)
  let B : Submodule R Z := (LinearMap.range ((cartanDiff D N).domRestrict subA)).comap Z.subtype
  let Zb : Submodule R E := basicSubmodule D ⊓ LinearMap.ker D.d
  let Bb : Submodule R Zb := (LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap Zb.subtype
  have hmemA : ∀ g ∈ subA, ∀ k, g k ∈ A :=
    fun g hg k => (Submodule.mem_pi.mp hg) k (Set.mem_univ k)
  have hZ : ∀ z : Z, chernWeilMap D C N z.1 ∈ Zb := by
    intro z
    have h1 := hmemA z.1 (Submodule.mem_inf.mp z.2).1
    have h2 : cartanDiff D N z.1 = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp z.2).2
    refine Submodule.mem_inf.mpr ⟨cw_basic D C N hnil A hA hdA _ h1, LinearMap.mem_ker.mpr ?_⟩
    rw [d_cw D C N hnil _ (fun k => hA (h1 k)), h2, map_zero]
  let Ψ0 : Z →ₗ[R] Zb :=
    LinearMap.codRestrict Zb ((chernWeilMap D C N).comp Z.subtype) (fun z => hZ z)
  have hker : B ≤ LinearMap.ker (Bb.mkQ.comp Ψ0) := by
    intro z hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    obtain ⟨g, hg⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hz)
    have hg' : cartanDiff D N g.1 = z.1 := hg
    have h1 := hmemA g.1 g.2
    refine Submodule.mem_comap.mpr (LinearMap.mem_range.mpr
      ⟨⟨chernWeilMap D C N g.1, cw_basic D C N hnil A hA hdA _ h1⟩, ?_⟩)
    show D.d (chernWeilMap D C N g.1) = chernWeilMap D C N z.1
    rw [d_cw D C N hnil _ (fun k => hA (h1 k)), hg']
  refine ⟨B.liftQ (Bb.mkQ.comp Ψ0) hker, ?_⟩
  intro f hf hΦ
  rfl

theorem part1 {R E : Type} [CommRing R] [Ring E] [Algebra R E] (D : S1DGA R E)
    (C : S1Connection D) (N : ℕ) (A : Submodule R E) (hA : A ≤ invSubmodule D)
    (hdA : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) (hnil : (D.d C.θ) ^ (N + 1) = 0) :
    (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
        cartanDiff D N (cartanDiff D N f) = 0 ∧
        chernWeilMap D C N f ∈ basicSubmodule D ∧
        D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
      (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
        ∀ (f : Fin (N + 1) → E)
          (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
          (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
          HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
            Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩) :=
  ⟨fun f hf => ⟨cd_sq D N A hA f hf, cw_basic D C N hnil A hA hdA f hf,
    d_cw D C N hnil f (fun k => hA (hf k))⟩, descent D C N A hA hdA hnil⟩

end D248CW

namespace D248CW

open OMA.S_mo_265523

section Example

variable (K : Type) [Field K]

/-- The sign involution `(a, b) ↦ (a, -b)`. -/
def Jm : Module.End K (K × K) := LinearMap.prod (LinearMap.fst K K K) (-LinearMap.snd K K K)

/-- The nilpotent map `(a, b) ↦ (0, a)`. -/
def Pm : Module.End K (K × K) := LinearMap.prod 0 (LinearMap.fst K K K)

/-- The map `(a, b) ↦ (b, 0)`. -/
def Tm : Module.End K (K × K) := LinearMap.prod (LinearMap.snd K K K) 0

theorem JJ : Jm K * Jm K = 1 := LinearMap.ext fun x => Prod.ext rfl (neg_neg x.2)

theorem JPs : Jm K * Pm K + Pm K * Jm K = 0 :=
  LinearMap.ext fun x => Prod.ext (add_zero 0) (neg_add_cancel x.1)

theorem PP : Pm K * Pm K = 0 := LinearMap.ext fun _ => Prod.ext rfl rfl

theorem JTJs : Jm K * Tm K * Jm K + Tm K = 0 :=
  LinearMap.ext fun x => Prod.ext (neg_add_cancel x.2) ((add_zero _).trans neg_zero)

theorem PTTP : Pm K * Tm K + Tm K * Pm K = 1 :=
  LinearMap.ext fun x => Prod.ext (zero_add x.1) (add_zero x.2)

end Example

section Gen

variable {F : Type} [Ring F] (j p t : F)

theorem g_jj (hjj : j * j = 1) (X : F) : j * (j * X) = X := by
  rw [← mul_assoc, hjj, one_mul]

theorem g_jp (hjp : j * p + p * j = 0) (X : F) : j * (p * X) = -(p * (j * X)) := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left hjp, neg_mul, mul_assoc]

theorem g_pp (hpp : p * p = 0) (X : F) : p * (p * X) = 0 := by
  rw [← mul_assoc, hpp, zero_mul]

theorem g_jpj (hjj : j * j = 1) (hjp : j * p + p * j = 0) : j * (p * j) = -p := by
  rw [g_jp j p hjp, hjj, mul_one]

theorem gen_ι_sq (hjj : j * j = 1) (hjp : j * p + p * j = 0) (hpp : p * p = 0) (X : F) :
    p * (p * X - j * X * j * p) - j * (p * X - j * X * j * p) * j * p = 0 := by
  have e1 : p * (p * X - j * X * j * p) = -(p * (j * (X * (j * p)))) := by
    rw [mul_sub, g_pp p hpp, zero_sub]
    simp only [mul_assoc]
  have e3 : j * (p * X - j * X * j * p) * j * p =
      j * (p * (X * (j * p))) - j * (j * (X * (j * (p * (j * p))))) := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have e2 : j * (p * X - j * X * j * p) * j * p = -(p * (j * (X * (j * p)))) := by
    rw [e3, g_jj j hjj (X * (j * (p * (j * p)))), g_jp j p hjp (j * p), g_jj j hjj p, hpp,
      neg_zero, mul_zero, sub_zero, g_jp j p hjp (X * (j * p))]
  rw [e1, e2, sub_self]

theorem gen_ε_ι (hjj : j * j = 1) (hjp : j * p + p * j = 0) (X : F) :
    j * (p * X - j * X * j * p) * j = -(p * (j * X * j) - j * (j * X * j) * j * p) := by
  simp only [mul_sub, sub_mul, mul_assoc, g_jj j hjj, g_jp j p hjp, hjj, mul_one, mul_neg,
    neg_mul, neg_neg, neg_sub] <;> grind

theorem gen_ι_leib (hjj : j * j = 1) (hjp : j * p + p * j = 0) (X Y : F) :
    p * (X * Y) - j * (X * Y) * j * p =
      (p * X - j * X * j * p) * Y + (j * X * j) * (p * Y - j * Y * j * p) := by
  simp only [mul_sub, sub_mul, mul_assoc, g_jj j hjj, g_jp j p hjp, mul_neg, neg_mul,
    neg_neg] <;> grind

theorem gen_ε_invol (hjj : j * j = 1) (X : F) : j * (j * X * j) * j = X := by
  simp only [mul_assoc, g_jj j hjj, hjj, mul_one]

theorem gen_ε_mul (hjj : j * j = 1) (X Y : F) : j * (X * Y) * j = (j * X * j) * (j * Y * j) := by
  simp only [mul_assoc, g_jj j hjj]

theorem gen_ιθ (hjt : j * t * j + t = 0) (hpt : p * t + t * p = 1) :
    p * t - j * t * j * p = 1 := by
  rw [eq_neg_of_add_eq_zero_left hjt, neg_mul, sub_neg_eq_add, hpt]

theorem gen_ι1 (hjj : j * j = 1) : p * 1 - j * 1 * j * p = 0 := by
  rw [mul_one, mul_one, hjj, one_mul, sub_self]

theorem gen_ιp (hjj : j * j = 1) (hjp : j * p + p * j = 0) (hpp : p * p = 0) :
    p * p - j * p * j * p = 0 := by
  rw [hpp, mul_assoc j p j, g_jpj j p hjj hjp, neg_mul, hpp, neg_zero, sub_zero]

theorem gen_εθ (hjt : j * t * j + t = 0) : j * t * j = -t := eq_neg_of_add_eq_zero_left hjt

end Gen

section Example

variable (K : Type) [Field K]

theorem one_ne_E : (1 : Module.End K (K × K)) ≠ 0 := by
  intro h
  have h' : (1 : K) = 0 := congrArg (fun F : Module.End K (K × K) => (F (1, 0)).1) h
  exact one_ne_zero h'

/-- Conjugation by `Jm`. -/
def εm : Module.End K (K × K) →ₗ[K] Module.End K (K × K) where
  toFun X := Jm K * X * Jm K
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The contraction `X ↦ P X - (J X J) P`. -/
def ιm : Module.End K (K × K) →ₗ[K] Module.End K (K × K) where
  toFun X := Pm K * X - Jm K * X * Jm K * Pm K
  map_add' X Y := by
    rw [mul_add, mul_add, add_mul, add_mul]
    exact add_sub_add_comm _ _ _ _
  map_smul' c X := by
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_sub, RingHom.id_apply]

/-- The example `S^1`-DGA. -/
def Dm : S1DGA K (Module.End K (K × K)) where
  d := 0
  ι := ιm K
  ε := εm K
  d_sq _ := rfl
  ι_sq X := gen_ι_sq (Jm K) (Pm K) (JJ K) (JPs K) (PP K) X
  ε_invol X := gen_ε_invol (Jm K) (JJ K) X
  ε_mul X Y := gen_ε_mul (Jm K) (JJ K) X Y
  ε_one := by
    show Jm K * 1 * Jm K = 1
    rw [mul_one, JJ]
  ε_d X := by
    show εm K 0 = -0
    rw [map_zero, neg_zero]
  ε_ι X := gen_ε_ι (Jm K) (Pm K) (JJ K) (JPs K) X
  d_leibniz X Y := by
    show (0 : Module.End K (K × K)) = 0 * Y + εm K X * 0
    rw [zero_mul, mul_zero, add_zero]
  ι_leibniz X Y := gen_ι_leib (Jm K) (Pm K) (JJ K) (JPs K) X Y

/-- The example flat connection. -/
def Cm : S1Connection (Dm K) where
  θ := Tm K
  ε_θ := gen_εθ (Jm K) (Tm K) (JTJs K)
  ι_θ := gen_ιθ (Jm K) (Pm K) (Tm K) (JTJs K) (PTTP K)
  ι_curv := map_zero (ιm K)

theorem ι_one : (Dm K).ι 1 = 0 := gen_ι1 (Jm K) (Pm K) (JJ K)

theorem ex_lie (X : Module.End K (K × K)) : lieDeriv (Dm K) X = 0 := by
  rw [lie_apply]
  show (0 : Module.End K (K × K)) + ιm K 0 = 0
  rw [map_zero, add_zero]

theorem ex_cd (g : Fin 3 → Module.End K (K × K)) (h : ∀ k, (Dm K).ι (g k) = 0) :
    cartanDiff (Dm K) 2 g = 0 := by
  funext k
  rw [cd_apply, Pi.zero_apply]
  by_cases hk : k.val = 0
  · rw [dif_pos hk]
    rfl
  · rw [dif_neg hk, h]
    show (0 : Module.End K (K × K)) - 0 = 0
    exact sub_zero 0

theorem ex_cw (f : Fin 3 → Module.End K (K × K)) (h : ∀ k, (Dm K).ι (f k) = 0) :
    chernWeilMap (Dm K) (Cm K) 2 f = f 0 := by
  rw [cw_apply, Finset.sum_eq_single (0 : Fin 3)]
  · rw [h 0, mul_zero, sub_zero, Fin.val_zero, pow_zero, one_mul]
  · intro k _ hk
    have hk' : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
    rw [h k, mul_zero, sub_zero, show (Dm K).d (Cm K).θ = 0 from rfl, zero_pow hk', zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

theorem ex_nil : ((Dm K).d (Cm K).θ) ^ 3 = 0 := by
  rw [show (Dm K).d (Cm K).θ = 0 from rfl]
  exact zero_pow (by decide)

variable (A : Submodule K (Module.End K (K × K)))

theorem ex_le : A ≤ invSubmodule (Dm K) := fun x _ => LinearMap.mem_ker.mpr (ex_lie K x)

theorem ex_cl (hAι : ∀ a ∈ A, (Dm K).ι a = 0) : ∀ a ∈ A, (Dm K).d a ∈ A ∧ (Dm K).ι a ∈ A :=
  fun a ha => ⟨A.zero_mem, by rw [hAι a ha]; exact A.zero_mem⟩

theorem ex_hf (hAι : ∀ a ∈ A, (Dm K).ι a = 0) (f : Fin 3 → Module.End K (K × K))
    (hfA : ∀ k, f k ∈ A) :
    f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff (Dm K) 2) :=
  Submodule.mem_inf.mpr ⟨Submodule.mem_pi.mpr (fun k _ => hfA k),
    LinearMap.mem_ker.mpr (ex_cd K f (fun k => hAι _ (hfA k)))⟩

theorem ex_hΦ (hAι : ∀ a ∈ A, (Dm K).ι a = 0) (f : Fin 3 → Module.End K (K × K))
    (hfA : ∀ k, f k ∈ A) :
    chernWeilMap (Dm K) (Cm K) 2 f ∈ basicSubmodule (Dm K) ⊓ LinearMap.ker (Dm K).d := by
  rw [ex_cw K f (fun k => hAι _ (hfA k))]
  exact Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr
    ⟨LinearMap.mem_ker.mpr (hAι _ (hfA 0)), LinearMap.mem_ker.mpr (ex_lie K _)⟩,
    LinearMap.mem_ker.mpr rfl⟩

/-- The class `u`. -/
def fu : Fin 3 → Module.End K (K × K) := fun k => if k.val = 1 then 1 else 0

theorem ex_ninj (hAι : ∀ a ∈ A, (Dm K).ι a = 0) (h1 : (1 : Module.End K (K × K)) ∈ A)
    (HΦ : CartanCohomology (Dm K) 2 A →ₗ[K] BasicCohomology (Dm K))
    (hHΦ : ∀ (f : Fin 3 → Module.End K (K × K))
      (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff (Dm K) 2))
      (hΦ : chernWeilMap (Dm K) (Cm K) 2 f ∈ basicSubmodule (Dm K) ⊓ LinearMap.ker (Dm K).d),
      HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
        Submodule.Quotient.mk ⟨chernWeilMap (Dm K) (Cm K) 2 f, hΦ⟩) :
    ¬ Function.Injective HΦ := by
  have hval : ∀ k, fu K k ∈ A := by
    intro k
    show (if k.val = 1 then (1 : Module.End K (K × K)) else 0) ∈ A
    split_ifs
    · exact h1
    · exact A.zero_mem
  have hf := ex_hf K A hAι (fu K) hval
  have hΦ := ex_hΦ K A hAι (fu K) hval
  have hcw0 : chernWeilMap (Dm K) (Cm K) 2 (fu K) = 0 := by
    rw [ex_cw K (fu K) (fun k => hAι _ (hval k))]
    show (if (0 : Fin 3).val = 1 then (1 : Module.End K (K × K)) else 0) = 0
    exact if_neg (by decide)
  have hne : (Submodule.Quotient.mk ⟨fu K, hf⟩ : CartanCohomology (Dm K) 2 A) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨g, hg⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp h)
    have hg1 : cartanDiff (Dm K) 2 g.1 = fu K := hg
    have hgA : ∀ k, g.1 k ∈ A := fun k => (Submodule.mem_pi.mp g.2) k (Set.mem_univ k)
    have h10 : ¬ ((1 : Fin 3).val = 0) := by decide
    have := congrFun hg1 1
    rw [cd_apply, dif_neg h10, hAι _ (hgA _), sub_zero] at this
    have h0 : (1 : Module.End K (K × K)) = 0 := this.symm
    exact one_ne_E K h0
  intro hinj
  apply hne
  apply hinj
  rw [map_zero, hHΦ (fu K) hf hΦ, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_comap.mpr (LinearMap.mem_range.mpr ⟨0, (map_zero _).trans hcw0.symm⟩)

end Example

end D248CW

open OMA.S_mo_265523

theorem OMA.solution : type_of% @OMA.S_mo_265523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R E _ _ _ D C N A hA hdA hnil
    exact D248CW.part1 D C N A hA hdA hnil
  · intro K _
    have hAι : ∀ a ∈ Submodule.span K {(1 : Module.End K (K × K))},
        (D248CW.Dm K).ι a = 0 := by
      intro a ha
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
      rw [map_smul, D248CW.ι_one, smul_zero]
    obtain ⟨-, HΦ, hHΦ⟩ := D248CW.part1 (D248CW.Dm K) (D248CW.Cm K) 2
      (Submodule.span K {(1 : Module.End K (K × K))}) (D248CW.ex_le K _)
      (D248CW.ex_cl K _ hAι) (D248CW.ex_nil K)
    refine ⟨Module.End K (K × K), inferInstance, inferInstance, D248CW.Dm K, D248CW.Cm K,
      Submodule.span K {(1 : Module.End K (K × K))}, D248CW.ex_le K _, D248CW.ex_cl K _ hAι,
      D248CW.ex_nil K, HΦ, hHΦ, ?_,
      D248CW.ex_ninj K _ hAι (Submodule.mem_span_singleton_self _) HΦ hHΦ⟩
    intro hs
    have hP : D248CW.Pm K ∈ basicSubmodule (D248CW.Dm K) ⊓ LinearMap.ker (D248CW.Dm K).d := by
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr ?_,
        LinearMap.mem_ker.mpr (D248CW.ex_lie K _)⟩, LinearMap.mem_ker.mpr rfl⟩
      exact D248CW.gen_ιp (D248CW.Jm K) (D248CW.Pm K) (D248CW.JJ K) (D248CW.JPs K) (D248CW.PP K)
    obtain ⟨x, hx⟩ := hs (Submodule.Quotient.mk ⟨D248CW.Pm K, hP⟩)
    obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hfA : ∀ k, f k ∈ Submodule.span K {(1 : Module.End K (K × K))} :=
      fun k => (Submodule.mem_pi.mp (Submodule.mem_inf.mp hf).1) k (Set.mem_univ k)
    rw [hHΦ f hf (D248CW.ex_hΦ K _ hAι f hfA), Submodule.Quotient.eq] at hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
    have h0 : (0 : Module.End K (K × K)) =
        chernWeilMap (D248CW.Dm K) (D248CW.Cm K) 2 f - D248CW.Pm K := hy
    rw [D248CW.ex_cw K f (fun k => hAι _ (hfA k))] at h0
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hfA 0)
    rw [← hc] at h0
    have h2 : (0 : K) = c * 0 - 1 :=
      congrArg (fun F : Module.End K (K × K) => (F (1, 0)).2) h0
    rw [mul_zero, zero_sub] at h2
    exact one_ne_zero (neg_eq_zero.mp h2.symm)
  · intro K _
    have hAι : ∀ a ∈ LinearMap.ker (D248CW.Dm K).ι, (D248CW.Dm K).ι a = 0 :=
      fun a ha => LinearMap.mem_ker.mp ha
    obtain ⟨-, HΦ, hHΦ⟩ := D248CW.part1 (D248CW.Dm K) (D248CW.Cm K) 2
      (LinearMap.ker (D248CW.Dm K).ι) (D248CW.ex_le K _)
      (D248CW.ex_cl K _ hAι) (D248CW.ex_nil K)
    refine ⟨Module.End K (K × K), inferInstance, inferInstance, D248CW.Dm K, D248CW.Cm K,
      LinearMap.ker (D248CW.Dm K).ι, D248CW.ex_le K _, D248CW.ex_cl K _ hAι,
      D248CW.ex_nil K, HΦ, hHΦ, ?_,
      D248CW.ex_ninj K _ hAι (LinearMap.mem_ker.mpr (D248CW.ι_one K)) HΦ hHΦ⟩
    intro x
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hzι : (D248CW.Dm K).ι z = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_inf.mp (Submodule.mem_inf.mp hz).1).1
    let f : Fin 3 → Module.End K (K × K) := fun k => if k.val = 0 then z else 0
    have hfA : ∀ k, f k ∈ LinearMap.ker (D248CW.Dm K).ι := by
      intro k
      show (if k.val = 0 then z else 0) ∈ LinearMap.ker (D248CW.Dm K).ι
      split_ifs
      · exact LinearMap.mem_ker.mpr hzι
      · exact Submodule.zero_mem _
    have hf := D248CW.ex_hf K _ hAι f hfA
    refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
    rw [hHΦ f hf (D248CW.ex_hΦ K _ hAι f hfA)]
    congr 1
    exact Subtype.ext (D248CW.ex_cw K f (fun k => hAι _ (hfA k)))
