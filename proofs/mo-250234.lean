import OMAStatements.S_mo_250234
import Mathlib

/-! Own proof of mo-250234 (lane D261): induced characters, Frobenius reciprocity, a three-way
equality of induced characters in `D_{4m+4}`, and abelian rigidity. -/

namespace D261M250

open OMA.S_mo_250234

section Gen

variable {K : Type*} [Field K]

noncomputable def gsum {α : Type*} [Finite α] (f : α → K) : K :=
  @Finset.sum α K _ (@Finset.univ α (Fintype.ofFinite α)) f

theorem gsum_congr {α : Type*} [Finite α] {f g : α → K} (h : ∀ x, f x = g x) :
    gsum f = gsum g := by
  unfold gsum
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem gsum_equiv {α : Type*} [Finite α] (e : α ≃ α) (f : α → K) :
    gsum (fun x => f (e x)) = gsum f := by
  unfold gsum
  letI : Fintype α := Fintype.ofFinite α
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

theorem gsum_mul_left {α : Type*} [Finite α] (c : K) (f : α → K) :
    gsum (fun x => c * f x) = c * gsum f := by
  unfold gsum
  exact (Finset.mul_sum _ _ _).symm

theorem gsum_mul_right {α : Type*} [Finite α] (c : K) (f : α → K) :
    gsum (fun x => f x * c) = gsum f * c := by
  unfold gsum
  exact (Finset.sum_mul _ _ _).symm

theorem gsum_const {α : Type*} [Finite α] (c : K) :
    gsum (fun _ : α => c) = (Nat.card α : K) * c := by
  unfold gsum
  letI : Fintype α := Fintype.ofFinite α
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem gsum_comm {α β : Type*} [Finite α] [Finite β] (f : α → β → K) :
    gsum (fun x => gsum (fun y => f x y)) = gsum (fun y => gsum (fun x => f x y)) := by
  unfold gsum
  exact Finset.sum_comm

theorem gsum_single {α : Type*} [Finite α] (f : α → K) (c : α) (h : ∀ x, x ≠ c → f x = 0) :
    gsum f = f c := by
  unfold gsum
  letI : Fintype α := Fintype.ofFinite α
  exact Finset.sum_eq_single c (fun x _ hx => h x hx) (fun hc => absurd (Finset.mem_univ c) hc)

variable {G : Type*} [Group G] [Finite G]

noncomputable def Fd (H : Subgroup G) (χ : H →* Kˣ) (y : G) : K :=
  @dite K (y ∈ H) (Classical.propDecidable _) (fun h => ((χ ⟨y, h⟩ : Kˣ) : K)) (fun _ => 0)

theorem Fd_mem (H : Subgroup G) (χ : H →* Kˣ) {y : G} (h : y ∈ H) :
    Fd H χ y = ((χ ⟨y, h⟩ : Kˣ) : K) := dif_pos h

theorem Fd_not (H : Subgroup G) (χ : H →* Kˣ) {y : G} (h : y ∉ H) : Fd H χ y = 0 := dif_neg h

theorem Fd_mul (H : Subgroup G) (χ : H →* Kˣ) {h0 : G} (hh0 : h0 ∈ H) (y : G) :
    Fd H χ (y * h0) = Fd H χ y * ((χ ⟨h0, hh0⟩ : Kˣ) : K) := by
  by_cases hy : y ∈ H
  · rw [Fd_mem H χ (H.mul_mem hy hh0), Fd_mem H χ hy, ← Units.val_mul, ← map_mul]
    rfl
  · have hn : y * h0 ∉ H := fun h => hy (by simpa using H.mul_mem h (H.inv_mem hh0))
    rw [Fd_not H χ hn, Fd_not H χ hy, zero_mul]

theorem ind_rep (H : Subgroup G) (χ : H →* Kˣ) (g : G) :
    indChar H χ g = (Nat.card H : K)⁻¹ * gsum (fun x => Fd H χ (x * g * x⁻¹)) := by
  first
  | rfl
  | (unfold indChar Fd gsum
     congr 1)

theorem inner_rep {α : Type*} [Group α] [Finite α] (φ ψ : α → K) :
    charInner φ ψ = (Nat.card α : K)⁻¹ * gsum (fun g => φ g * ψ g⁻¹) := rfl

theorem ind_class (H : Subgroup G) (χ : H →* Kˣ) : IsClassFunction (indChar H χ) := by
  intro t g
  rw [ind_rep, ind_rep]
  congr 1
  rw [← gsum_equiv (Equiv.mulRight t) (fun x => Fd H χ (x * g * x⁻¹))]
  refine gsum_congr (fun x => ?_)
  show Fd H χ (x * (t * g * t⁻¹) * x⁻¹) = Fd H χ (x * t * g * (x * t)⁻¹)
  congr 1
  group

theorem card_ne [CharZero K] (α : Type*) [Finite α] [Nonempty α] : (Nat.card α : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem ind_one [CharZero K] (H : Subgroup G) (χ : H →* Kˣ) :
    indChar H χ 1 = (H.index : K) := by
  rw [ind_rep]
  have h1 : ∀ x : G, Fd H χ (x * 1 * x⁻¹) = 1 := by
    intro x
    have hm : x * 1 * x⁻¹ ∈ H := by
      rw [mul_one, mul_inv_cancel]
      exact H.one_mem
    rw [Fd_mem H χ hm]
    have e : (⟨x * 1 * x⁻¹, hm⟩ : H) = 1 := Subtype.ext (by simp)
    rw [e, map_one, Units.val_one]
  rw [gsum_congr h1, gsum_const, mul_one]
  have hc := Subgroup.card_mul_index H
  rw [← hc, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ (card_ne (K := K) H), one_mul]

theorem gsum_Fd (H : Subgroup G) (χ : H →* Kˣ) (φ : G → K) :
    gsum (fun g => Fd H χ g * φ g) = gsum (fun h : H => ((χ h : Kˣ) : K) * φ h) := by
  classical
  unfold gsum
  have hz : ∀ g ∈ (@Finset.univ G (Fintype.ofFinite G)), Fd H χ g * φ g ≠ 0 → g ∈ H := by
    intro g _ hne
    by_contra hg
    rw [Fd_not H χ hg, zero_mul] at hne
    exact hne rfl
  rw [← Finset.sum_filter_of_ne hz,
    Finset.sum_subtype (p := fun g => g ∈ H) (F := Fintype.ofFinite H) _ (fun x => by simp)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Fd_mem H χ h.2]

theorem frob [CharZero K] (H : Subgroup G) (χ : H →* Kˣ) (ψ : G → K)
    (hψ : IsClassFunction ψ) :
    charInner (indChar H χ) ψ = charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h) := by
  rw [inner_rep, inner_rep]
  have e1 : ∀ g : G, indChar H χ g * ψ g⁻¹ =
      (Nat.card H : K)⁻¹ * gsum (fun x => Fd H χ (x * g * x⁻¹) * ψ g⁻¹) := by
    intro g
    rw [ind_rep, mul_assoc, gsum_mul_right]
  rw [gsum_congr e1, gsum_mul_left, gsum_comm]
  have e2 : ∀ x : G, gsum (fun g => Fd H χ (x * g * x⁻¹) * ψ g⁻¹) =
      gsum (fun g => Fd H χ g * ψ g⁻¹) := by
    intro x
    let e : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun g => x * g * x⁻¹,
      fun g => by group, fun g => by group⟩
    rw [← gsum_equiv e (fun g => Fd H χ (x * g * x⁻¹) * ψ g⁻¹)]
    refine gsum_congr (fun g => ?_)
    show Fd H χ (x * (x⁻¹ * g * x) * x⁻¹) * ψ (x⁻¹ * g * x)⁻¹ = Fd H χ g * ψ g⁻¹
    have a1 : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
    have a2 : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x⁻¹⁻¹ := by group
    rw [a1, a2, hψ]
  have e3 : gsum (fun g => Fd H χ g * ψ g⁻¹) =
      gsum (fun h : H => ((χ h : Kˣ) : K) * ψ ((h⁻¹ : H) : G)) :=
    gsum_Fd H χ (fun g => ψ g⁻¹)
  have hG := card_ne (K := K) G
  rw [gsum_congr e2, gsum_const, e3, mul_left_comm, ← mul_assoc ((Nat.card G : K)⁻¹),
    inv_mul_cancel₀ hG, one_mul]
  try rfl

/-- test function picking out the value at `g` for class functions -/
noncomputable def pick (g : G) (y : G) : K :=
  gsum (fun t : G => @ite K (t * y * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0)

theorem pick_class (g : G) : IsClassFunction (pick (K := K) g) := by
  intro s y
  unfold pick
  rw [← gsum_equiv (Equiv.mulRight s⁻¹)
    (fun t : G => @ite K (t * (s * y * s⁻¹) * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0)]
  refine gsum_congr (fun t => ?_)
  show @ite K (t * s⁻¹ * (s * y * s⁻¹) * (t * s⁻¹)⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0 =
    @ite K (t * y * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0
  have a : t * s⁻¹ * (s * y * s⁻¹) * (t * s⁻¹)⁻¹ = t * y * t⁻¹ := by group
  rw [a]

theorem pick_eval [CharZero K] (φ : G → K) (hφ : IsClassFunction φ) (g : G) :
    charInner φ (pick (K := K) g) = φ g := by
  rw [inner_rep]
  unfold pick
  have e1 : ∀ y : G, φ y * gsum (fun t : G =>
      @ite K (t * y⁻¹ * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0) =
      gsum (fun t : G => φ y * @ite K (t * y⁻¹ * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0) :=
    fun y => (gsum_mul_left _ _).symm
  rw [gsum_congr e1, gsum_comm]
  have e2 : ∀ t : G, gsum (fun y : G =>
      φ y * @ite K (t * y⁻¹ * t⁻¹ = g⁻¹) (Classical.propDecidable _) 1 0) = φ g := by
    intro t
    rw [gsum_single _ (t⁻¹ * g * t)]
    · have c : t * (t⁻¹ * g * t)⁻¹ * t⁻¹ = g⁻¹ := by group
      rw [if_pos c, mul_one]
      have h := hφ t⁻¹ g
      rwa [inv_inv] at h
    · intro y hy
      have c : ¬ (t * y⁻¹ * t⁻¹ = g⁻¹) := by
        intro h
        apply hy
        have h' : y⁻¹ = t⁻¹ * g⁻¹ * t := by
          rw [← h]
          group
        rw [← inv_inv y, h']
        group
      rw [if_neg c, mul_zero]
  rw [gsum_congr e2, gsum_const, ← mul_assoc, inv_mul_cancel₀ (card_ne (K := K) G), one_mul]

theorem part1 [CharZero K] :
    (∀ (H : Subgroup G) (χ : H →* Kˣ),
        IsClassFunction (indChar H χ) ∧
        indChar H χ 1 = (H.index : K) ∧
        ∀ ψ : G → K, IsClassFunction ψ →
          charInner (indChar H χ) ψ =
            charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h)) ∧
      (∀ (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ),
        (indChar H₁ χ₁ = indChar H₂ χ₂ ↔
          ∀ ψ : G → K, IsClassFunction ψ →
            charInner (fun h : H₁ => ((χ₁ h : Kˣ) : K)) (fun h : H₁ => ψ h) =
              charInner (fun h : H₂ => ((χ₂ h : Kˣ) : K)) (fun h : H₂ => ψ h)) ∧
        (indChar H₁ χ₁ = indChar H₂ χ₂ →
          H₁.index = H₂.index ∧
          ∀ (g : G) (k : ℕ), indChar H₁ χ₁ (g ^ k) = indChar H₂ χ₂ (g ^ k))) := by
  refine ⟨fun H χ => ⟨ind_class H χ, ind_one H χ, fun ψ hψ => frob H χ ψ hψ⟩,
    fun H₁ H₂ χ₁ χ₂ => ⟨⟨fun h ψ hψ => ?_, fun h => ?_⟩, fun h => ⟨?_, fun g k => by rw [h]⟩⟩⟩
  · rw [← frob H₁ χ₁ ψ hψ, ← frob H₂ χ₂ ψ hψ, h]
  · funext g
    have a := h (pick (K := K) g) (pick_class g)
    rw [← frob H₁ χ₁ _ (pick_class g), ← frob H₂ χ₂ _ (pick_class g),
      pick_eval _ (ind_class H₁ χ₁), pick_eval _ (ind_class H₂ χ₂)] at a
    exact a
  · have a := congrFun h 1
    rw [ind_one, ind_one] at a
    exact_mod_cast a

end Gen

theorem part3 {G : Type*} [CommGroup G] [Finite G] {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ)
    (h : indChar H₁ χ₁ = indChar H₂ χ₂) :
    H₁ = H₂ ∧ ∀ (g : G) (h₁ : g ∈ H₁) (h₂ : g ∈ H₂), χ₁ ⟨g, h₁⟩ = χ₂ ⟨g, h₂⟩ := by
  have key : ∀ (H : Subgroup G) (χ : H →* Kˣ) (g : G),
      indChar H χ g = (H.index : K) * Fd H χ g := by
    intro H χ g
    rw [ind_rep]
    have e : ∀ x : G, Fd H χ (x * g * x⁻¹) = Fd H χ g := fun x => by
      rw [mul_comm x g, mul_assoc, mul_inv_cancel, mul_one]
    rw [gsum_congr e, gsum_const, ← Subgroup.card_mul_index H, Nat.cast_mul, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ (card_ne (K := K) H), one_mul]
  have hi := congrFun h 1
  rw [ind_one, ind_one] at hi
  have hne : (H₂.index : K) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hF : ∀ g, Fd H₁ χ₁ g = Fd H₂ χ₂ g := by
    intro g
    have a := congrFun h g
    rw [key, key, hi] at a
    exact mul_left_cancel₀ hne a
  have mem : ∀ g, g ∈ H₁ ↔ g ∈ H₂ := by
    intro g
    constructor
    · intro hg
      by_contra hg2
      have a := hF g
      rw [Fd_mem H₁ χ₁ hg, Fd_not H₂ χ₂ hg2] at a
      exact (Units.ne_zero _) a
    · intro hg
      by_contra hg1
      have a := hF g
      rw [Fd_not H₁ χ₁ hg1, Fd_mem H₂ χ₂ hg] at a
      exact (Units.ne_zero _) a.symm
  refine ⟨SetLike.ext mem, fun g h₁ h₂ => Units.ext ?_⟩
  have a := hF g
  rwa [Fd_mem H₁ χ₁ h₁, Fd_mem H₂ χ₂ h₂] at a

section Dih

open DihedralGroup

variable {K : Type*} [Field K]

theorem neg1ne [CharZero K] : (-1 : Kˣ) ≠ 1 := by
  intro h
  have h2 : ((-1 : Kˣ) : K) = ((1 : Kˣ) : K) := congrArg Units.val h
  rw [Units.val_neg, Units.val_one] at h2
  norm_num at h2

theorem inv_of_sq {x : Kˣ} (h : x ^ 2 = 1) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, h])

theorem inv_of_sqneg {x : Kˣ} (h : x ^ 2 = -1) : x⁻¹ = -x :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, h, neg_neg])

theorem U4 {U : Kˣ} (hU : U ^ 2 = -1) : U ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hU, neg_one_sq]

theorem UN {U : Kˣ} (hU : U ^ 2 = -1) (m : ℕ) : U ^ (4 * m + 4) = 1 := by
  rw [show 4 * m + 4 = 4 * (m + 1) by ring, pow_mul, U4 hU, one_pow]

theorem Upow_mod {U : Kˣ} (hU : U ^ 2 = -1) (m k : ℕ) : U ^ (k % (4 * m + 4)) = U ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (4 * m + 4)]
  rw [pow_add, pow_mul, UN hU m, one_pow, mul_one]

def phi (m : ℕ) (U : Kˣ) (a : ZMod (4 * m + 4)) : Kˣ := U ^ a.val

theorem phi_add {U : Kˣ} (hU : U ^ 2 = -1) {m : ℕ} (a b : ZMod (4 * m + 4)) :
    phi m U (a + b) = phi m U a * phi m U b := by
  haveI : NeZero (4 * m + 4) := ⟨by omega⟩
  unfold phi
  rw [ZMod.val_add, Upow_mod hU, pow_add]

theorem phi_zero (U : Kˣ) (m : ℕ) : phi m U 0 = 1 := by
  unfold phi
  rw [ZMod.val_zero, pow_zero]

theorem phi_neg {U : Kˣ} (hU : U ^ 2 = -1) {m : ℕ} (a : ZMod (4 * m + 4)) :
    phi m U (-a) = (phi m U a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← phi_add hU, neg_add_cancel, phi_zero]

theorem phi_sub {U : Kˣ} (hU : U ^ 2 = -1) {m : ℕ} (a b : ZMod (4 * m + 4)) :
    phi m U (b - a) = phi m U b * (phi m U a)⁻¹ := by
  rw [sub_eq_add_neg, phi_add hU, phi_neg hU]

theorem phi_one {U : Kˣ} (hU : U ^ 2 = -1) (m : ℕ) : phi m U 1 = U := by
  haveI : Fact (1 < 4 * m + 4) := ⟨by omega⟩
  unfold phi
  rw [ZMod.val_one, pow_one]

theorem phi_two {U : Kˣ} (hU : U ^ 2 = -1) (m : ℕ) : phi m U 2 = -1 := by
  rw [← one_add_one_eq_two, phi_add hU, phi_one hU, ← sq, hU]

theorem phi_negtwo {U : Kˣ} (hU : U ^ 2 = -1) (m : ℕ) : phi m U (-2) = -1 := by
  rw [phi_neg hU, phi_two hU]
  simp

theorem phi_sq {U : Kˣ} (hU : U ^ 2 = -1) {m : ℕ} (a : ZMod (4 * m + 4)) :
    phi m U a ^ 2 = 1 ∨ phi m U a ^ 2 = -1 := by
  have h4 : (phi m U a ^ 2) ^ 2 = 1 := by
    unfold phi
    rw [← pow_mul, ← pow_mul, show a.val * (2 * 2) = 4 * a.val by ring, pow_mul, U4 hU, one_pow]
  have hK : ((phi m U a ^ 2 : Kˣ) : K) * ((phi m U a ^ 2 : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← sq, h4, Units.val_one]
  rcases mul_self_eq_one_iff.mp hK with h | h
  · left
    exact Units.ext (by rw [h, Units.val_one])
  · right
    exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

def memR {n : ℕ} : DihedralGroup n → Prop
  | r _ => True
  | sr _ => False

def mem2 (m : ℕ) (U : Kˣ) : DihedralGroup (4 * m + 4) → Prop
  | r a => phi m U a ^ 2 = 1
  | sr a => phi m U a ^ 2 = 1

def mem3 (m : ℕ) (U : Kˣ) : DihedralGroup (4 * m + 4) → Prop
  | r a => phi m U a ^ 2 = 1
  | sr a => phi m U a ^ 2 = -1

def H1 (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {g | memR g}
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    all_goals first | exact False.elim ha | exact False.elim hb | trivial
  one_mem' := trivial
  inv_mem' := by
    rintro (a | a) ha
    all_goals first | exact False.elim ha | trivial

def H2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : Subgroup (DihedralGroup (4 * m + 4)) where
  carrier := {g | mem2 m U g}
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    all_goals
      simp only [Set.mem_setOf_eq, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, mem2] at ha hb ⊢
      simp [phi_add hU, phi_sub hU, mul_pow, inv_pow, ha, hb]
  one_mem' := by
    show phi m U 0 ^ 2 = 1
    rw [phi_zero, one_pow]
  inv_mem' := by
    rintro (a | a) ha
    all_goals simp only [Set.mem_setOf_eq, inv_r, inv_sr, mem2] at ha ⊢
    · rw [phi_neg hU, inv_pow, ha, inv_one]
    · exact ha

def H3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : Subgroup (DihedralGroup (4 * m + 4)) where
  carrier := {g | mem3 m U g}
  mul_mem' := by
    rintro (a | a) (b | b) ha hb
    all_goals
      simp only [Set.mem_setOf_eq, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, mem3] at ha hb ⊢
      simp [phi_add hU, phi_sub hU, mul_pow, inv_pow, ha, hb]
  one_mem' := by
    show phi m U 0 ^ 2 = 1
    rw [phi_zero, one_pow]
  inv_mem' := by
    rintro (a | a) ha
    all_goals simp only [Set.mem_setOf_eq, inv_r, inv_sr, mem3] at ha ⊢
    · rw [phi_neg hU, inv_pow, ha, inv_one]
    · exact ha

def chi1F (m : ℕ) (U : Kˣ) : DihedralGroup (4 * m + 4) → Kˣ
  | r a => phi m U a
  | sr _ => 1

def chi2F (m : ℕ) (U : Kˣ) : DihedralGroup (4 * m + 4) → Kˣ
  | r a => phi m U a
  | sr a => phi m U a

def chi3F (m : ℕ) (U : Kˣ) : DihedralGroup (4 * m + 4) → Kˣ
  | r a => phi m U a
  | sr a => phi m U a * U

def chi1 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : H1 (4 * m + 4) →* Kˣ where
  toFun h := chi1F m U h.1
  map_one' := phi_zero U m
  map_mul' := by
    rintro ⟨(a | a), ha⟩ ⟨(b | b), hb⟩
    · show chi1F m U (r a * r b) = chi1F m U (r a) * chi1F m U (r b)
      rw [r_mul_r]
      exact phi_add hU a b
    all_goals first | exact False.elim ha | exact False.elim hb

def chi2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : H2 m hU →* Kˣ where
  toFun h := chi2F m U h.1
  map_one' := phi_zero U m
  map_mul' := by
    rintro ⟨(a | a), ha⟩ ⟨(b | b), hb⟩
    · show chi2F m U (r a * r b) = chi2F m U (r a) * chi2F m U (r b)
      rw [r_mul_r]
      exact phi_add hU a b
    · show chi2F m U (r a * sr b) = chi2F m U (r a) * chi2F m U (sr b)
      have ha' : phi m U a ^ 2 = 1 := ha
      rw [r_mul_sr]
      show phi m U (b - a) = phi m U a * phi m U b
      rw [phi_sub hU, inv_of_sq ha', mul_comm]
    · show chi2F m U (sr a * r b) = chi2F m U (sr a) * chi2F m U (r b)
      rw [sr_mul_r]
      exact phi_add hU a b
    · show chi2F m U (sr a * sr b) = chi2F m U (sr a) * chi2F m U (sr b)
      have ha' : phi m U a ^ 2 = 1 := ha
      rw [sr_mul_sr]
      show phi m U (b - a) = phi m U a * phi m U b
      rw [phi_sub hU, inv_of_sq ha', mul_comm]

def chi3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : H3 m hU →* Kˣ where
  toFun h := chi3F m U h.1
  map_one' := phi_zero U m
  map_mul' := by
    rintro ⟨(a | a), ha⟩ ⟨(b | b), hb⟩
    · show chi3F m U (r a * r b) = chi3F m U (r a) * chi3F m U (r b)
      rw [r_mul_r]
      exact phi_add hU a b
    · show chi3F m U (r a * sr b) = chi3F m U (r a) * chi3F m U (sr b)
      have ha' : phi m U a ^ 2 = 1 := ha
      rw [r_mul_sr]
      show phi m U (b - a) * U = phi m U a * (phi m U b * U)
      rw [phi_sub hU, inv_of_sq ha', mul_comm (phi m U b) (phi m U a), mul_assoc]
    · show chi3F m U (sr a * r b) = chi3F m U (sr a) * chi3F m U (r b)
      rw [sr_mul_r]
      show phi m U (a + b) * U = phi m U a * U * phi m U b
      rw [phi_add hU, mul_right_comm]
    · show chi3F m U (sr a * sr b) = chi3F m U (sr a) * chi3F m U (sr b)
      have ha' : phi m U a ^ 2 = -1 := ha
      rw [sr_mul_sr]
      show phi m U (b - a) = phi m U a * U * (phi m U b * U)
      have e : phi m U a * U * (phi m U b * U) = phi m U a * phi m U b * U ^ 2 := by
        rw [sq]
        first
        | ac_rfl
        | simp only [mul_comm, mul_assoc, mul_left_comm]
      rw [phi_sub hU, inv_of_sqneg ha', e, hU, mul_neg_one, mul_neg, mul_comm (phi m U b)]

theorem dsum {n : ℕ} [NeZero n] (f : DihedralGroup n → K) :
    gsum f = ∑ i : ZMod n, f (r i) + ∑ i : ZMod n, f (sr i) := by
  unfold gsum
  letI : Fintype (DihedralGroup n) := Fintype.ofFinite _
  rw [Fintype.sum_equiv DihedralGroup.equivSum f
    (Sum.elim (fun i => f (r i)) (fun i => f (sr i))) (fun x => by cases x <;> rfl),
    Fintype.sum_sum_type]
  try rfl

theorem c1 {n : ℕ} (i a : ZMod n) : r i * r a * (r i)⁻¹ = r a := by
  rw [inv_r, r_mul_r, r_mul_r]
  congr 1
  ring

theorem c2 {n : ℕ} (i a : ZMod n) : sr i * r a * (sr i)⁻¹ = r (-a) := by
  rw [inv_sr, sr_mul_r, sr_mul_sr]
  congr 1
  ring

theorem c3 {n : ℕ} (i b : ZMod n) : r i * sr b * (r i)⁻¹ = sr (b - 2 * i) := by
  rw [inv_r, r_mul_sr, sr_mul_r]
  congr 1
  ring

theorem c4 {n : ℕ} (i b : ZMod n) : sr i * sr b * (sr i)⁻¹ = sr (2 * i - b) := by
  rw [inv_sr, sr_mul_sr, r_mul_sr]
  congr 1
  ring

theorem S_r {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (χ : H →* Kˣ) (a : ZMod n) :
    gsum (fun x => Fd H χ (x * r a * x⁻¹)) =
      ∑ i : ZMod n, (Fd H χ (r a) + Fd H χ (r (-a))) := by
  rw [dsum, Finset.sum_add_distrib]
  simp only [c1, c2]

theorem S_sr {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (χ : H →* Kˣ) (b : ZMod n) :
    gsum (fun x => Fd H χ (x * sr b * x⁻¹)) =
      ∑ i : ZMod n, Fd H χ (sr (b - 2 * i)) + ∑ i : ZMod n, Fd H χ (sr (2 * i - b)) := by
  rw [dsum]
  simp only [c3, c4]

theorem shift_zero [CharZero K] {n : ℕ} [NeZero n] (T : ZMod n → K)
    (hT : ∀ i, T (i + 1) = -T i) : ∑ i, T i = 0 := by
  have h1 : ∑ i, T (i + 1) = ∑ i, T i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  simp only [hT, Finset.sum_neg_distrib] at h1
  have h2 : (2 : K) * ∑ i, T i = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem refl_zero [CharZero K] {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n))
    (χ : H →* Kˣ) (h2 : r 2 ∈ H) (hm2 : r (-2) ∈ H)
    (v2 : ((χ ⟨r 2, h2⟩ : Kˣ) : K) = -1) (vm2 : ((χ ⟨r (-2), hm2⟩ : Kˣ) : K) = -1)
    (b : ZMod n) :
    ∑ i : ZMod n, Fd H χ (sr (b - 2 * i)) = 0 ∧ ∑ i : ZMod n, Fd H χ (sr (2 * i - b)) = 0 := by
  constructor
  · refine shift_zero (fun i => Fd H χ (sr (b - 2 * i))) (fun i => ?_)
    show Fd H χ (sr (b - 2 * (i + 1))) = -Fd H χ (sr (b - 2 * i))
    have e : sr (b - 2 * (i + 1)) = sr (b - 2 * i) * r (-2) := by
      rw [sr_mul_r]
      congr 1
      ring
    rw [e, Fd_mul H χ hm2, vm2, mul_neg_one]
  · refine shift_zero (fun i => Fd H χ (sr (2 * i - b))) (fun i => ?_)
    show Fd H χ (sr (2 * (i + 1) - b)) = -Fd H χ (sr (2 * i - b))
    have e : sr (2 * (i + 1) - b) = sr (2 * i - b) * r 2 := by
      rw [sr_mul_r]
      congr 1
      ring
    rw [e, Fd_mul H χ h2, v2, mul_neg_one]

end Dih

section Part2

open DihedralGroup

variable {K : Type*} [Field K] [CharZero K]

theorem idx1 (m : ℕ) : (H1 (4 * m + 4)).index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨sr 0, fun h => h, ?_⟩
  rintro (i | i)
  · right
    trivial
  · left
    trivial

theorem r1_not2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r 1 ∉ H2 m hU := by
  intro h
  have h' : phi m U 1 ^ 2 = 1 := h
  rw [phi_one hU, hU] at h'
  exact neg1ne h'

theorem r1_not3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r 1 ∉ H3 m hU := by
  intro h
  have h' : phi m U 1 ^ 2 = 1 := h
  rw [phi_one hU, hU] at h'
  exact neg1ne h'

theorem step_sq (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) (i : ZMod (4 * m + 4)) :
    phi m U (i + 1) ^ 2 = -(phi m U i ^ 2) := by
  rw [phi_add hU, mul_pow, phi_one hU, hU, mul_neg_one]

theorem idx2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : (H2 m hU).index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨r 1, r1_not2 m hU, ?_⟩
  rintro (i | i)
  all_goals
    rcases phi_sq hU i with h | h
    · right
      exact h
    · left
      show phi m U (i + 1) ^ 2 = 1
      rw [step_sq m hU, h, neg_neg]

theorem idx3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : (H3 m hU).index = 2 := by
  rw [Subgroup.index_eq_two_iff_exists_notMem_and]
  refine ⟨r 1, r1_not3 m hU, ?_⟩
  rintro (i | i)
  · rcases phi_sq hU i with h | h
    · right
      exact h
    · left
      show phi m U (i + 1) ^ 2 = 1
      rw [step_sq m hU, h, neg_neg]
  · rcases phi_sq hU i with h | h
    · left
      show phi m U (i + 1) ^ 2 = -1
      rw [step_sq m hU, h]
    · right
      exact h

theorem card_of_idx {n : ℕ} [NeZero n] (H : Subgroup (DihedralGroup n)) (h : H.index = 2) :
    Nat.card H = n := by
  have a := Subgroup.card_mul_index H
  rw [h, DihedralGroup.nat_card] at a
  omega

theorem V1 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) (a : ZMod (4 * m + 4)) :
    Fd (H1 (4 * m + 4)) (chi1 m hU) (r a) + Fd (H1 (4 * m + 4)) (chi1 m hU) (r (-a)) =
      ((phi m U a : Kˣ) : K) + ((phi m U (-a) : Kˣ) : K) := by
  rw [Fd_mem _ _ (show r a ∈ H1 (4 * m + 4) by trivial),
    Fd_mem _ _ (show r (-a) ∈ H1 (4 * m + 4) by trivial)]
  rfl

theorem V2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) (a : ZMod (4 * m + 4)) :
    Fd (H2 m hU) (chi2 m hU) (r a) + Fd (H2 m hU) (chi2 m hU) (r (-a)) =
      ((phi m U a : Kˣ) : K) + ((phi m U (-a) : Kˣ) : K) := by
  rcases phi_sq hU a with h | h
  · have hm : r a ∈ H2 m hU := h
    have hm' : r (-a) ∈ H2 m hU := by
      show phi m U (-a) ^ 2 = 1
      rw [phi_neg hU, inv_pow, h, inv_one]
    rw [Fd_mem _ _ hm, Fd_mem _ _ hm']
    rfl
  · have hm : r a ∉ H2 m hU := fun h' => neg1ne (h.symm.trans (h' : phi m U a ^ 2 = 1))
    have hm' : r (-a) ∉ H2 m hU := fun h' => by
      have h'' : phi m U (-a) ^ 2 = 1 := h'
      rw [phi_neg hU, inv_pow, h] at h''
      rw [inv_neg, inv_one] at h''
      exact neg1ne h''
    rw [Fd_not _ _ hm, Fd_not _ _ hm', phi_neg hU, inv_of_sqneg h, Units.val_neg]
    ring

theorem V3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) (a : ZMod (4 * m + 4)) :
    Fd (H3 m hU) (chi3 m hU) (r a) + Fd (H3 m hU) (chi3 m hU) (r (-a)) =
      ((phi m U a : Kˣ) : K) + ((phi m U (-a) : Kˣ) : K) := by
  rcases phi_sq hU a with h | h
  · have hm : r a ∈ H3 m hU := h
    have hm' : r (-a) ∈ H3 m hU := by
      show phi m U (-a) ^ 2 = 1
      rw [phi_neg hU, inv_pow, h, inv_one]
    rw [Fd_mem _ _ hm, Fd_mem _ _ hm']
    rfl
  · have hm : r a ∉ H3 m hU := fun h' => neg1ne (h.symm.trans (h' : phi m U a ^ 2 = 1))
    have hm' : r (-a) ∉ H3 m hU := fun h' => by
      have h'' : phi m U (-a) ^ 2 = 1 := h'
      rw [phi_neg hU, inv_pow, h] at h''
      rw [inv_neg, inv_one] at h''
      exact neg1ne h''
    rw [Fd_not _ _ hm, Fd_not _ _ hm', phi_neg hU, inv_of_sqneg h, Units.val_neg]
    ring

theorem m2_1 (m : ℕ) : r (2 : ZMod (4 * m + 4)) ∈ H1 (4 * m + 4) := by trivial
theorem mm2_1 (m : ℕ) : r (-2 : ZMod (4 * m + 4)) ∈ H1 (4 * m + 4) := by trivial

theorem m2_2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r (2 : ZMod (4 * m + 4)) ∈ H2 m hU := by
  show phi m U 2 ^ 2 = 1
  rw [phi_two hU, neg_one_sq]

theorem mm2_2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r (-2 : ZMod (4 * m + 4)) ∈ H2 m hU := by
  show phi m U (-2) ^ 2 = 1
  rw [phi_negtwo hU, neg_one_sq]

theorem m2_3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r (2 : ZMod (4 * m + 4)) ∈ H3 m hU := by
  show phi m U 2 ^ 2 = 1
  rw [phi_two hU, neg_one_sq]

theorem mm2_3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : r (-2 : ZMod (4 * m + 4)) ∈ H3 m hU := by
  show phi m U (-2) ^ 2 = 1
  rw [phi_negtwo hU, neg_one_sq]

theorem val2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : ((phi m U 2 : Kˣ) : K) = -1 := by
  rw [phi_two hU, Units.val_neg, Units.val_one]

theorem valm2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) : ((phi m U (-2) : Kˣ) : K) = -1 := by
  rw [phi_negtwo hU, Units.val_neg, Units.val_one]

theorem R1 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] (b : ZMod (4 * m + 4)) :
    ∑ i : ZMod (4 * m + 4), Fd (H1 (4 * m + 4)) (chi1 m hU) (sr (b - 2 * i)) = 0 ∧
    ∑ i : ZMod (4 * m + 4), Fd (H1 (4 * m + 4)) (chi1 m hU) (sr (2 * i - b)) = 0 :=
  refl_zero _ _ (m2_1 m) (mm2_1 m) (val2 m hU) (valm2 m hU) b

theorem R2 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] (b : ZMod (4 * m + 4)) :
    ∑ i : ZMod (4 * m + 4), Fd (H2 m hU) (chi2 m hU) (sr (b - 2 * i)) = 0 ∧
    ∑ i : ZMod (4 * m + 4), Fd (H2 m hU) (chi2 m hU) (sr (2 * i - b)) = 0 :=
  refl_zero _ _ (m2_2 m hU) (mm2_2 m hU) (val2 m hU) (valm2 m hU) b

theorem R3 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] (b : ZMod (4 * m + 4)) :
    ∑ i : ZMod (4 * m + 4), Fd (H3 m hU) (chi3 m hU) (sr (b - 2 * i)) = 0 ∧
    ∑ i : ZMod (4 * m + 4), Fd (H3 m hU) (chi3 m hU) (sr (2 * i - b)) = 0 :=
  refl_zero _ _ (m2_3 m hU) (mm2_3 m hU) (val2 m hU) (valm2 m hU) b

theorem ind12 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] :
    indChar (H1 (4 * m + 4)) (chi1 m hU) = indChar (H2 m hU) (chi2 m hU) := by
  funext g
  rw [ind_rep, ind_rep, card_of_idx _ (idx1 m), card_of_idx _ (idx2 m hU)]
  congr 1
  cases g with
  | r a =>
    rw [S_r, S_r]
    exact Finset.sum_congr rfl (fun i _ => by rw [V1 m hU, V2 m hU])
  | sr b =>
    rw [S_sr, S_sr, (R1 m hU b).1, (R1 m hU b).2, (R2 m hU b).1, (R2 m hU b).2]

theorem ind23 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] :
    indChar (H2 m hU) (chi2 m hU) = indChar (H3 m hU) (chi3 m hU) := by
  funext g
  rw [ind_rep, ind_rep, card_of_idx _ (idx2 m hU), card_of_idx _ (idx3 m hU)]
  congr 1
  cases g with
  | r a =>
    rw [S_r, S_r]
    exact Finset.sum_congr rfl (fun i _ => by rw [V2 m hU, V3 m hU])
  | sr b =>
    rw [S_sr, S_sr, (R2 m hU b).1, (R2 m hU b).2, (R3 m hU b).1, (R3 m hU b).2]

theorem iv_r (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] (a : ZMod (4 * m + 4)) :
    indChar (H1 (4 * m + 4)) (chi1 m hU) (r a) =
      ((phi m U a : Kˣ) : K) + ((phi m U (-a) : Kˣ) : K) := by
  have hN : ((4 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ind_rep, card_of_idx _ (idx1 m), S_r, V1 m hU, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

theorem iv_sr (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] (b : ZMod (4 * m + 4)) :
    indChar (H1 (4 * m + 4)) (chi1 m hU) (sr b) = 0 := by
  rw [ind_rep, S_sr, (R1 m hU b).1, (R1 m hU b).2, add_zero, mul_zero]

theorem inner11 (m : ℕ) {U : Kˣ} (hU : U ^ 2 = -1) [NeZero (4 * m + 4)] :
    charInner (indChar (H1 (4 * m + 4)) (chi1 m hU)) (indChar (H1 (4 * m + 4)) (chi1 m hU)) = 1 := by
  rw [inner_rep, dsum]
  simp only [inv_r, inv_sr, iv_r m hU, iv_sr m hU, mul_zero, Finset.sum_const_zero, add_zero,
    neg_neg]
  have pinv : ∀ a : ZMod (4 * m + 4),
      ((phi m U (-a) : Kˣ) : K) * ((phi m U a : Kˣ) : K) = 1 := by
    intro a
    rw [phi_neg hU, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hU2 : ((U : Kˣ) : K) ^ 2 = -1 := by
    rw [← Units.val_pow_eq_pow_val, hU, Units.val_neg, Units.val_one]
  have s1 : ∑ a : ZMod (4 * m + 4), ((phi m U a : Kˣ) : K) ^ 2 = 0 := by
    refine shift_zero (fun a => ((phi m U a : Kˣ) : K) ^ 2) (fun a => ?_)
    show ((phi m U (a + 1) : Kˣ) : K) ^ 2 = -(((phi m U a : Kˣ) : K) ^ 2)
    rw [phi_add hU, phi_one hU, Units.val_mul, mul_pow, hU2]
    ring
  have hV2 : ((phi m U (-1) : Kˣ) : K) ^ 2 = -1 := by
    rw [phi_neg hU, phi_one hU, ← Units.val_pow_eq_pow_val, inv_pow, hU]
    simp
  have s2 : ∑ a : ZMod (4 * m + 4), ((phi m U (-a) : Kˣ) : K) ^ 2 = 0 := by
    refine shift_zero (fun a => ((phi m U (-a) : Kˣ) : K) ^ 2) (fun a => ?_)
    show ((phi m U (-(a + 1)) : Kˣ) : K) ^ 2 = -(((phi m U (-a) : Kˣ) : K) ^ 2)
    rw [neg_add, phi_add hU, Units.val_mul, mul_pow, hV2]
    ring
  have hsum : ∑ a : ZMod (4 * m + 4), (((phi m U a : Kˣ) : K) + ((phi m U (-a) : Kˣ) : K)) *
      (((phi m U (-a) : Kˣ) : K) + ((phi m U a : Kˣ) : K)) =
      ∑ a : ZMod (4 * m + 4), ((phi m U a : Kˣ) : K) ^ 2 +
      ∑ a : ZMod (4 * m + 4), ((phi m U (-a) : Kˣ) : K) ^ 2 +
      ∑ _a : ZMod (4 * m + 4), (2 : K) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    linear_combination 2 * pinv a
  rw [hsum, s1, s2, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    DihedralGroup.nat_card]
  have hN : ((4 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zero_add, zero_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm ((4 * m + 4 : ℕ) : K) 2]
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero hN)

end Part2

open DihedralGroup in
theorem part2 (m : ℕ) {K : Type*} [Field K] [CharZero K] (ι : K) (hι : ι ^ 2 = -1) :
    ∃ (H₁ H₂ H₃ : Subgroup (DihedralGroup (4 * m + 4)))
      (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) (χ₃ : H₃ →* Kˣ),
      H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ ∧
      H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 ∧
      (∃ h : H₁, ((χ₁ h : Kˣ) : K) ^ 2 = -1) ∧
      ((∀ h : H₂, χ₂ h ^ 2 = 1) ∧ ∃ h : H₂, χ₂ h ≠ 1) ∧
      ((∀ h : H₃, χ₃ h ^ 2 = 1) ∧ ∃ h : H₃, χ₃ h ≠ 1) ∧
      indChar H₁ χ₁ = indChar H₂ χ₂ ∧
      indChar H₂ χ₂ = indChar H₃ χ₃ ∧
      charInner (indChar H₁ χ₁) (indChar H₁ χ₁) = 1 := by
  haveI : NeZero (4 * m + 4) := ⟨by omega⟩
  have hι0 : ι ≠ 0 := by
    intro h
    rw [h] at hι
    norm_num at hι
  obtain ⟨U, hUd⟩ : ∃ U : Kˣ, (U : K) = ι := ⟨Units.mk0 ι hι0, rfl⟩
  have hU : U ^ 2 = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hUd, hι, Units.val_neg, Units.val_one])
  refine ⟨H1 (4 * m + 4), H2 m hU, H3 m hU, chi1 m hU, chi2 m hU, chi3 m hU,
    ?_, ?_, ?_, idx1 m, idx2 m hU, idx3 m hU, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ind12 m hU, ind23 m hU,
    inner11 m hU⟩
  · intro h
    have a : r 1 ∈ H1 (4 * m + 4) := by trivial
    rw [h] at a
    exact r1_not2 m hU a
  · intro h
    have a : r 1 ∈ H1 (4 * m + 4) := by trivial
    rw [h] at a
    exact r1_not3 m hU a
  · intro h
    have a : sr 0 ∈ H2 m hU := by
      show phi m U 0 ^ 2 = 1
      rw [phi_zero, one_pow]
    rw [h] at a
    have a' : phi m U 0 ^ 2 = -1 := a
    rw [phi_zero, one_pow] at a'
    exact neg1ne a'.symm
  · refine ⟨⟨r 1, by trivial⟩, ?_⟩
    show ((phi m U 1 : Kˣ) : K) ^ 2 = -1
    rw [phi_one hU, ← Units.val_pow_eq_pow_val, hU, Units.val_neg, Units.val_one]
  · rintro ⟨(a | a), ha⟩
    · exact ha
    · exact ha
  · refine ⟨⟨r 2, m2_2 m hU⟩, ?_⟩
    show phi m U 2 ≠ 1
    rw [phi_two hU]
    exact neg1ne
  · rintro ⟨(a | a), ha⟩
    · exact ha
    · have ha' : phi m U a ^ 2 = -1 := ha
      show (phi m U a * U) ^ 2 = 1
      rw [mul_pow, ha', hU, neg_one_mul, neg_neg]
  · refine ⟨⟨r 2, m2_3 m hU⟩, ?_⟩
    show phi m U 2 ≠ 1
    rw [phi_two hU]
    exact neg1ne

end D261M250

theorem OMA.solution : type_of% @OMA.S_mo_250234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ _
    exact D261M250.part1
  · intro m K _ _ ι hι
    exact D261M250.part2 m ι hι
  · intro G _ _ K _ _ H₁ H₂ χ₁ χ₂ h
    exact D261M250.part3 H₁ H₂ χ₁ χ₂ h
