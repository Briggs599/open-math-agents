import OMAStatements.S_oeis_a191790_c3
import Mathlib

/-! Split a path at its first step. Four weights indexed by the height `h` (all left factors, those
beginning with `h` down steps, those completing a pyramid, and the number of base pyramids) then
satisfy linear equations between neighbouring heights, which have one solution. With
`F = 1 + X ^ 2 * F ^ 2` the solutions are powers of `X * F`, and this gives the generating function.
The square root satisfies a first order differential equation. Hence so does the counting series, and
its coefficients give the first recurrence. One more derivative gives the second. -/

namespace BasePyr

open PowerSeries OMA.S_oeis_a191790_c3
noncomputable section

def th (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.mk fun n => (n : ℚ) * coeff n F

theorem coeff_th (n : ℕ) (F : ℚ⟦X⟧) : coeff n (th F) = n * coeff n F := coeff_mk _ _

theorem th_add (F H : ℚ⟦X⟧) : th (F + H) = th F + th H := by
  ext n
  rw [map_add, coeff_th, coeff_th, coeff_th, map_add, mul_add]

theorem th_mul (F H : ℚ⟦X⟧) : th (F * H) = th F * H + F * th H := by
  ext n
  rw [map_add, coeff_th, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_th, coeff_th, ← hp, Nat.cast_add]
  ring

theorem th_X : th X = X := by
  ext n
  rw [coeff_th, coeff_X]
  by_cases h : n = 1
  · subst h
    simp
  · simp [h]

theorem th_int (c : ℤ) : th (c : ℚ⟦X⟧) = 0 := by
  ext n
  rw [coeff_th, ← map_intCast (PowerSeries.C (R := ℚ)) c, coeff_C, map_zero]
  by_cases h : n = 0
  · subst h
    simp
  · simp [h]

theorem th_zero : th 0 = 0 := by
  have h := th_int 0
  rwa [Int.cast_zero] at h

theorem th_one : th 1 = 0 := by
  have h := th_int 1
  rwa [Int.cast_one] at h

theorem th_pow (F : ℚ⟦X⟧) (k : ℕ) : th (F ^ (k + 1)) = ((k + 1 : ℕ) : ℚ⟦X⟧) * F ^ k * th F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, th_mul, ih]
    push_cast
    ring

theorem cint (k : ℤ) (n : ℕ) (F : ℚ⟦X⟧) : coeff n ((k : ℚ⟦X⟧) * F) = k * coeff n F := by
  rw [← map_intCast (PowerSeries.C (R := ℚ)) k, coeff_C_mul]

theorem cx (n j : ℕ) (h : j ≤ n) (F : ℚ⟦X⟧) : coeff n (X ^ j * F) = coeff (n - j) F := by
  rw [coeff_X_pow_mul', if_pos h]

theorem cz (n j : ℕ) (h : j < n) : coeff n (X ^ j : ℚ⟦X⟧) = 0 := by
  rw [coeff_X_pow, if_neg (by omega)]

theorem th_sub (F H : ℚ⟦X⟧) : th (F - H) = th F - th H := by
  ext n
  rw [map_sub, coeff_th, coeff_th, coeff_th, map_sub, mul_sub]

/-- The sum of `f` over all lists of length `n`. -/
def smL {α : Type} [Fintype α] : ℕ → (List α → ℚ) → ℚ
  | 0, f => f []
  | n + 1, f => ∑ s : α, smL n (fun p => f (s :: p))

theorem sm_zero' {α : Type} [Fintype α] (f : List α → ℚ) : smL 0 f = f [] := rfl

/-- First-step split. -/
theorem sm_succ {α : Type} [Fintype α] (n : ℕ) (f : List α → ℚ) :
    smL (n + 1) f = ∑ s : α, smL n (fun p => f (s :: p)) := rfl

theorem sm_congr {α : Type} [Fintype α] (n : ℕ) {f g : List α → ℚ} (h : ∀ p, f p = g p) :
    smL n f = smL n g := by
  have e : f = g := funext h
  rw [e]

theorem sm_lin {α : Type} [Fintype α] (c : ℚ) : ∀ (n : ℕ) (f g : List α → ℚ),
    smL n (fun p => c * f p + g p) = c * smL n f + smL n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    rw [sm_succ, sm_succ, sm_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ =>
      sm_lin c n (fun p => f (s :: p)) (fun p => g (s :: p))

theorem sm_null {α : Type} [Fintype α] : ∀ n : ℕ, smL n (fun _ : List α => 0) = 0
  | 0 => rfl
  | n + 1 => by
    rw [sm_succ]
    exact Finset.sum_eq_zero fun s _ => sm_null n

/-- `smL` is the sum over any finset that holds exactly the lists of length `n`. -/
theorem sum_len {α : Type} [Fintype α] : ∀ (n : ℕ) (A : Finset (List α)) (f : List α → ℚ),
    (∀ p, p ∈ A ↔ p.length = n) → ∑ p ∈ A, f p = smL n f
  | 0, A, f, hA => by
    have e : A = {[]} := by
      ext p
      rw [hA, Finset.mem_singleton]
      exact List.length_eq_zero_iff
    rw [e, Finset.sum_singleton]
    rfl
  | n + 1, A, f, hA => by
    have hB : ∀ p, p ∈ (List.finite_length_eq α n).toFinset ↔ p.length = n := by
      intro p
      rw [Set.Finite.mem_toFinset]
      exact Iff.rfl
    have e : ∑ s : α, smL n (fun p => f (s :: p)) =
        ∑ s : α, ∑ p ∈ (List.finite_length_eq α n).toFinset, f (s :: p) :=
      Finset.sum_congr rfl fun s _ => (sum_len n _ (fun p => f (s :: p)) hB).symm
    rw [sm_succ, e, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
    · rintro ⟨s, p⟩ hx
      have h1 := (hB p).1 (Finset.mem_product.1 hx).2
      refine (hA _).2 ?_
      show (s :: p).length = n + 1
      rw [List.length_cons, h1]
    · rintro ⟨s, p⟩ _ ⟨s', p'⟩ _ h
      have h1 : s :: p = s' :: p' := h
      injection h1 with h2 h3
      rw [h2, h3]
    · intro t ht
      have h1 := (hA t).1 ht
      cases t with
      | nil =>
        rw [List.length_nil] at h1
        omega
      | cons s p =>
        rw [List.length_cons] at h1
        exact ⟨(s, p), Finset.mem_product.2 ⟨Finset.mem_univ s, (hB p).2 (by omega)⟩, rfl⟩
    · intro x _
      rfl

/-- One if `P` holds, else zero. -/
def ind (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

theorem ind_t {P : Prop} (h : P) : ind P = 1 := by
  unfold ind
  exact if_pos h

theorem ind_f {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind
  exact if_neg h

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  rw [propext h]

theorem ne0 {F : ℚ⟦X⟧} (h : constantCoeff F ≠ 0) : F ≠ 0 := by
  intro h0
  rw [h0, map_zero] at h
  exact h rfl

/-- Root of a polynomial equation: give the cofactor `V` of `F - H` (sympy) and its constant term. -/
theorem cancel_unique {F H V : ℚ⟦X⟧} (hV : constantCoeff V ≠ 0) (h : (F - H) * V = 0) : F = H := by
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (ne0 hV)

/-- Linear equation for a series. -/
theorem solve_series {F P V : ℚ⟦X⟧} (hV : constantCoeff V ≠ 0) (h : F * V = P) : F = P * V⁻¹ := by
  rw [← h, mul_assoc, PowerSeries.mul_inv_cancel V hV, mul_one]

/-- The approximations of the fixed point. -/
def fit (Φ : ℚ⟦X⟧ → ℚ⟦X⟧) : ℕ → ℚ⟦X⟧
  | 0 => 0
  | n + 1 => Φ (fit Φ n)

theorem fit_dvd {Φ : ℚ⟦X⟧ → ℚ⟦X⟧}
    (h : ∀ n F H, (X : ℚ⟦X⟧) ^ n ∣ F - H → (X : ℚ⟦X⟧) ^ (n + 1) ∣ Φ F - Φ H) :
    ∀ n, (X : ℚ⟦X⟧) ^ n ∣ fit Φ (n + 1) - fit Φ n
  | 0 => by rw [pow_zero]; exact one_dvd _
  | n + 1 => h n _ _ (fit_dvd h n)

theorem fit_far {Φ : ℚ⟦X⟧ → ℚ⟦X⟧}
    (h : ∀ n F H, (X : ℚ⟦X⟧) ^ n ∣ F - H → (X : ℚ⟦X⟧) ^ (n + 1) ∣ Φ F - Φ H) (n k : ℕ) :
    (X : ℚ⟦X⟧) ^ n ∣ fit Φ (n + k) - fit Φ n := by
  induction k with
  | zero => rw [Nat.add_zero, sub_self]; exact dvd_zero _
  | succ k ih =>
    have h1 := (pow_dvd_pow (X : ℚ⟦X⟧) (Nat.le_add_right n k)).trans (fit_dvd h (n + k))
    have e : fit Φ (n + (k + 1)) - fit Φ n =
        (fit Φ (n + k + 1) - fit Φ (n + k)) + (fit Φ (n + k) - fit Φ n) := by
      rw [← Nat.add_assoc]
      ring
    rw [e]
    exact dvd_add h1 ih

theorem exists_fix {Φ : ℚ⟦X⟧ → ℚ⟦X⟧}
    (h : ∀ n F H, (X : ℚ⟦X⟧) ^ n ∣ F - H → (X : ℚ⟦X⟧) ^ (n + 1) ∣ Φ F - Φ H) :
    ∃ F, F = Φ F := by
  have h0 : ∀ n, (X : ℚ⟦X⟧) ^ n ∣
      (PowerSeries.mk fun n => coeff n (fit Φ (n + 1)) : ℚ⟦X⟧) - fit Φ n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, n = (m + 1) + k := ⟨n - (m + 1), by omega⟩
    have h1 := (X_pow_dvd_iff.1 (fit_far h (m + 1) k)) m (by omega)
    rw [map_sub] at h1 ⊢
    rw [coeff_mk]
    linear_combination -h1
  refine ⟨PowerSeries.mk fun n => coeff n (fit Φ (n + 1)), ?_⟩
  generalize (PowerSeries.mk fun n => coeff n (fit Φ (n + 1)) : ℚ⟦X⟧) = v at h0 ⊢
  refine sub_eq_zero.1 ?_
  ext n
  rw [map_zero]
  have h1 := h0 (n + 1)
  have h2 : (X : ℚ⟦X⟧) ^ (n + 1) ∣ Φ v - fit Φ (n + 1) := h n v (fit Φ n) (h0 n)
  have h3 : (X : ℚ⟦X⟧) ^ (n + 1) ∣ v - Φ v := by
    have e : v - Φ v = (v - fit Φ (n + 1)) - (Φ v - fit Φ (n + 1)) := by ring
    rw [e]
    exact dvd_sub h1 h2
  exact X_pow_dvd_iff.1 h3 n (Nat.lt_succ_self n)

/-! ### The square root -/

theorem hs : HasSubst (R - 1 : ℚ⟦X⟧) := by
  refine HasSubst.of_constantCoeff_zero' ?_
  simp [R]

theorem subst1 : PowerSeries.subst (R - 1 : ℚ⟦X⟧) (1 : ℚ⟦X⟧) = (1 : ℚ⟦X⟧) := by
  rw [← coe_substAlgHom hs]
  exact map_one _

theorem S_sq : S * S = R := by
  have e : S * S = PowerSeries.subst (R - 1 : ℚ⟦X⟧)
      (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) := (subst_mul hs _ _).symm
  have e2 : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) * PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) = 1 + X := by
    have h := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
    rw [← PowerSeries.binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, h, pow_one]
  have e3 : (1 : ℚ⟦X⟧) + (R - 1) = R := by ring
  rw [e, e2]
  exact (subst_add hs _ _).trans ((congrArg₂ (· + ·) subst1 (subst_X hs)).trans e3)

theorem cc_S : constantCoeff S = 1 := by
  have h0 : constantCoeff (R - 1 : ℚ⟦X⟧) = 0 := by simp [R]
  have h1 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    rw [map_sub, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self]
  have h2 : constantCoeff (PowerSeries.subst (R - 1 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) : ℚ⟦X⟧) = 0 :=
    constantCoeff_subst_eq_zero h0 _ h1
  have h3 : (PowerSeries.subst (R - 1 : ℚ⟦X⟧) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) : ℚ⟦X⟧) = S - 1 :=
    (subst_sub hs _ _).trans (congrArg (fun z : ℚ⟦X⟧ => S - z) subst1)
  rw [h3, map_sub, map_one] at h2
  exact sub_eq_zero.1 h2


/-! ### Lists of steps -/

instance stepFin : Fintype Step := ⟨{Step.U, Step.D}, by intro x; cases x <;> simp⟩

theorem sm2 (n : ℕ) (f : List Step → ℚ) :
    smL (n + 1) f = smL n (fun p => f (Step.U :: p)) + smL n (fun p => f (Step.D :: p)) := by
  rw [sm_succ]
  show ∑ s ∈ ({Step.U, Step.D} : Finset Step), smL n (fun p => f (s :: p)) = _
  rw [Finset.sum_pair (by simp)]

/-- The pairs of a list `p` of length `n` and a number below `g p`. -/
theorem card_w (n : ℕ) (g : List Step → ℕ) :
    (Nat.card {q : List Step × ℕ // q.1.length = n ∧ q.2 < g q.1} : ℚ)
      = smL n (fun p => (g p : ℚ)) := by
  classical
  have hB : ∀ p, p ∈ (List.finite_length_eq Step n).toFinset ↔ p.length = n := by
    intro p
    rw [Set.Finite.mem_toFinset]
    exact Iff.rfl
  have h1 : Nat.card {q : List Step × ℕ // q.1.length = n ∧ q.2 < g q.1} =
      ((List.finite_length_eq Step n).toFinset.biUnion
        fun p => (Finset.range (g p)).image (fun i => (p, i))).card := by
    refine Nat.subtype_card _ fun q => ?_
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p, hp, hq⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨(hB p).1 hp, Finset.mem_range.1 hi⟩
    · rintro ⟨h2, h3⟩
      exact ⟨q.1, (hB _).2 h2, Finset.mem_image.2 ⟨q.2, Finset.mem_range.2 h3, rfl⟩⟩
  have h2 : ((List.finite_length_eq Step n).toFinset.biUnion
        fun p => (Finset.range (g p)).image (fun i => (p, i))).card
      = ∑ p ∈ (List.finite_length_eq Step n).toFinset, g p := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.1 h).2), Finset.card_range]
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun q h3 h4 => hxy ?_
      obtain ⟨i, _, h5⟩ := Finset.mem_image.1 h3
      obtain ⟨j, _, h6⟩ := Finset.mem_image.1 h4
      exact (Prod.ext_iff.1 (h5.trans h6.symm)).1
  rw [h1, h2, Nat.cast_sum]
  exact sum_len n _ (fun p => (g p : ℚ)) hB

/-! ### The first step of a path -/

theorem LF_nil (h : ℕ) : IsLeftFactor h [] := by simp [IsLeftFactor]

theorem LF_U (h : ℕ) (p : List Step) :
    IsLeftFactor h (Step.U :: p) ↔ IsLeftFactor (h + 1) p := by simp [IsLeftFactor]

theorem LF_D0 (p : List Step) : ¬ IsLeftFactor 0 (Step.D :: p) := by simp [IsLeftFactor]

theorem LF_D (h : ℕ) (p : List Step) :
    IsLeftFactor (h + 1) (Step.D :: p) ↔ IsLeftFactor h p := by simp [IsLeftFactor]

/-- `p` begins with `k` down steps. -/
def Pd (k : ℕ) (p : List Step) : Prop := ∃ r, p = List.replicate k Step.D ++ r

/-- `k` up steps followed by `p` begin with a pyramid. -/
def Pu (k : ℕ) (p : List Step) : Prop :=
  ∃ j, 1 ≤ j ∧ ∃ r, List.replicate k Step.U ++ p =
    List.replicate j Step.U ++ (List.replicate j Step.D ++ r)

theorem Pd_0 (p : List Step) : Pd 0 p := ⟨p, rfl⟩

theorem Pd_nil (k : ℕ) : ¬ Pd (k + 1) [] := by
  rintro ⟨r, h⟩
  simp [List.replicate_succ] at h

theorem Pd_U (k : ℕ) (p : List Step) : ¬ Pd (k + 1) (Step.U :: p) := by
  rintro ⟨r, h⟩
  simp [List.replicate_succ] at h

theorem Pd_D (k : ℕ) (p : List Step) : Pd (k + 1) (Step.D :: p) ↔ Pd k p := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨r, ?_⟩
    rw [List.replicate_succ, List.cons_append] at h
    exact (List.cons.inj h).2
  · rintro ⟨r, h⟩
    refine ⟨r, ?_⟩
    rw [h, List.replicate_succ, List.cons_append]

theorem Pu_nil (k : ℕ) : ¬ Pu k [] := by
  rintro ⟨j, hj, r, h⟩
  have h1 : Step.D ∈ List.replicate j Step.U ++ (List.replicate j Step.D ++ r) := by
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    exact List.mem_replicate.2 ⟨by omega, rfl⟩
  rw [← h, List.append_nil] at h1
  have h2 := List.eq_of_mem_replicate h1
  cases h2

theorem Pu_U (k : ℕ) (p : List Step) : Pu k (Step.U :: p) ↔ Pu (k + 1) p := by
  have e : List.replicate k Step.U ++ Step.U :: p = List.replicate (k + 1) Step.U ++ p := by
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
  unfold Pu
  rw [e]

theorem split_eq : ∀ (j k m : ℕ) (r p : List Step), 1 ≤ m →
    List.replicate j Step.U ++ (List.replicate m Step.D ++ r)
      = List.replicate k Step.U ++ Step.D :: p →
    j = k ∧ List.replicate m Step.D ++ r = Step.D :: p
  | 0, 0, _, _, _, _, h => ⟨rfl, h⟩
  | 0, k + 1, m, r, p, hm, h => by
    obtain ⟨m, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    simp [List.replicate_succ] at h
  | j + 1, 0, m, r, p, hm, h => by
    simp [List.replicate_succ] at h
  | j + 1, k + 1, m, r, p, hm, h => by
    have h1 : List.replicate j Step.U ++ (List.replicate m Step.D ++ r)
        = List.replicate k Step.U ++ Step.D :: p := by
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append] at h
      exact (List.cons.inj h).2
    obtain ⟨h2, h3⟩ := split_eq j k m r p hm h1
    exact ⟨by rw [h2], h3⟩

theorem Pu_D (k : ℕ) (p : List Step) (hk : 1 ≤ k) : Pu k (Step.D :: p) ↔ Pd k (Step.D :: p) := by
  constructor
  · rintro ⟨j, hj, r, h⟩
    obtain ⟨h1, h2⟩ := split_eq j k j r p hj h.symm
    subst h1
    exact ⟨r, h2.symm⟩
  · rintro ⟨r, h⟩
    exact ⟨k, hk, r, by rw [h]⟩

theorem pyr_iff (p : List Step) : IsPyr (Step.U :: p) ↔ Pu 1 p := by
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨j, hj, (Step.U :: p).drop (2 * j), ?_⟩
    have h1 := List.take_append_drop (2 * j) (Step.U :: p)
    rw [h, List.append_assoc] at h1
    exact h1.symm
  · rintro ⟨j, hj, r, h⟩
    refine ⟨j, hj, ?_⟩
    have h1 : Step.U :: p = (List.replicate j Step.U ++ List.replicate j Step.D) ++ r := by
      rw [List.append_assoc]
      exact h
    rw [h1]
    refine List.take_left' ?_
    rw [List.length_append, List.length_replicate, List.length_replicate]
    omega

theorem bp_nil (h : ℕ) : basePyramids h [] = 0 := by simp [basePyramids]

theorem bp_U0 (p : List Step) :
    (basePyramids 0 (Step.U :: p) : ℚ) = ind (Pu 1 p) + (basePyramids 1 p : ℚ) := by
  by_cases h : IsPyr (Step.U :: p)
  · rw [ind_t ((pyr_iff p).1 h)]
    simp [basePyramids, h]
  · rw [ind_f fun h1 => h ((pyr_iff p).2 h1)]
    simp [basePyramids, h]

theorem bp_U (h : ℕ) (p : List Step) :
    basePyramids (h + 1) (Step.U :: p) = basePyramids (h + 2) p := by simp [basePyramids]

theorem bp_D (h : ℕ) (p : List Step) :
    basePyramids (h + 1) (Step.D :: p) = basePyramids h p := by simp [basePyramids]

/-! ### Four families of series, indexed by the height -/

/-- The series of a weight on lists of steps, by length. -/
def Ser (f : List Step → ℚ) : ℚ⟦X⟧ := PowerSeries.mk fun n => smL n f

theorem coeff_Ser (n : ℕ) (f : List Step → ℚ) : coeff n (Ser f) = smL n f := coeff_mk _ _

theorem Ser_step (f g h : List Step → ℚ) (c : ℚ) (h0 : f [] = c)
    (hU : ∀ p, f (Step.U :: p) = g p) (hD : ∀ p, f (Step.D :: p) = h p) :
    Ser f = PowerSeries.C c + X * Ser g + X * Ser h := by
  ext n
  rw [map_add, map_add, coeff_C]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_zero_X_mul, if_pos rfl, add_zero, add_zero, coeff_Ser]
    exact h0
  | succ n =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, if_neg (Nat.succ_ne_zero n), zero_add, coeff_Ser,
      coeff_Ser, coeff_Ser, sm2, sm_congr n hU, sm_congr n hD]

theorem Ser_zero : Ser (fun _ => 0) = 0 := by
  ext n
  rw [coeff_Ser, sm_null, map_zero]

theorem Ser_add (f g : List Step → ℚ) : Ser (fun p => f p + g p) = Ser f + Ser g := by
  ext n
  rw [map_add, coeff_Ser, coeff_Ser, coeff_Ser]
  have h := sm_lin 1 n f g
  rw [one_mul] at h
  rw [← h]
  exact sm_congr n fun p => by rw [one_mul]

def nn (h : ℕ) (p : List Step) : ℚ := ind (IsLeftFactor h p)
def zz (k : ℕ) (p : List Step) : ℚ := ind (IsLeftFactor k p) * ind (Pd k p)
def vv (k : ℕ) (p : List Step) : ℚ := ind (IsLeftFactor k p) * ind (Pu k p)
def tt (h : ℕ) (p : List Step) : ℚ := ind (IsLeftFactor h p) * (basePyramids h p : ℚ)

theorem nn_0 : Ser (nn 0) = 1 + X * Ser (nn 1) := by
  rw [Ser_step (nn 0) (nn 1) (fun _ => 0) 1 (ind_t (LF_nil 0)) (fun p => ind_congr (LF_U 0 p))
    (fun p => ind_f (LF_D0 p)), Ser_zero, map_one, mul_zero, add_zero]

theorem nn_s (h : ℕ) : Ser (nn (h + 1)) = 1 + X * (Ser (nn (h + 2)) + Ser (nn h)) := by
  rw [Ser_step (nn (h + 1)) (nn (h + 2)) (nn h) 1 (ind_t (LF_nil _))
    (fun p => ind_congr (LF_U (h + 1) p)) (fun p => ind_congr (LF_D h p)), map_one]
  ring

theorem zz_0 : Ser (zz 0) = Ser (nn 0) := by
  have e : zz 0 = nn 0 := by
    funext p
    unfold zz nn
    rw [ind_t (Pd_0 p), mul_one]
  rw [e]

theorem zz_s (k : ℕ) : Ser (zz (k + 1)) = X * Ser (zz k) := by
  rw [Ser_step (zz (k + 1)) (fun _ => 0) (zz k) 0 ?_ ?_ ?_, Ser_zero, map_zero, mul_zero, zero_add,
    zero_add]
  · unfold zz
    rw [ind_f (Pd_nil k), mul_zero]
  · intro p
    show ind (IsLeftFactor (k + 1) (Step.U :: p)) * ind (Pd (k + 1) (Step.U :: p)) = 0
    rw [ind_f (Pd_U k p), mul_zero]
  · intro p
    unfold zz
    rw [ind_congr (LF_D k p), ind_congr (Pd_D k p)]

theorem zz_eq (k : ℕ) : Ser (zz k) = X ^ k * Ser (nn 0) := by
  induction k with
  | zero => rw [zz_0, pow_zero, one_mul]
  | succ k ih => rw [zz_s, ih, pow_succ]; ring

theorem vv_s (k : ℕ) : Ser (vv (k + 1)) = X * Ser (vv (k + 2)) + X ^ (k + 1) * Ser (nn 0) := by
  rw [Ser_step (vv (k + 1)) (vv (k + 2)) (zz k) 0 ?_ ?_ ?_, map_zero, zero_add, zz_eq, pow_succ]
  · ring
  · unfold vv
    rw [ind_f (Pu_nil _), mul_zero]
  · intro p
    have h1 : ind (IsLeftFactor (k + 1) (Step.U :: p)) = ind (IsLeftFactor (k + 2) p) :=
      ind_congr (LF_U (k + 1) p)
    have h2 : ind (Pu (k + 1) (Step.U :: p)) = ind (Pu (k + 2) p) := ind_congr (Pu_U (k + 1) p)
    unfold vv
    rw [h1, h2]
  · intro p
    unfold vv zz
    rw [ind_congr (Pu_D (k + 1) p (Nat.succ_le_succ (Nat.zero_le k))), ind_congr (LF_D k p),
      ind_congr (Pd_D k p)]

theorem tt_0 : Ser (tt 0) = X * Ser (vv 1) + X * Ser (tt 1) := by
  rw [Ser_step (tt 0) (fun p => vv 1 p + tt 1 p) (fun _ => 0) 0 ?_ ?_ ?_, Ser_zero, Ser_add,
    map_zero, mul_zero, zero_add, add_zero, mul_add]
  · unfold tt
    rw [bp_nil, Nat.cast_zero, mul_zero]
  · intro p
    have h1 : ind (IsLeftFactor 0 (Step.U :: p)) = ind (IsLeftFactor 1 p) := ind_congr (LF_U 0 p)
    show ind (IsLeftFactor 0 (Step.U :: p)) * (basePyramids 0 (Step.U :: p) : ℚ)
      = ind (IsLeftFactor 1 p) * ind (Pu 1 p) + ind (IsLeftFactor 1 p) * (basePyramids 1 p : ℚ)
    rw [h1, bp_U0, mul_add]
  · intro p
    show ind (IsLeftFactor 0 (Step.D :: p)) * (basePyramids 0 (Step.D :: p) : ℚ) = 0
    rw [ind_f (LF_D0 p), zero_mul]

theorem tt_s (h : ℕ) : Ser (tt (h + 1)) = X * (Ser (tt (h + 2)) + Ser (tt h)) := by
  rw [Ser_step (tt (h + 1)) (tt (h + 2)) (tt h) 0 ?_ ?_ ?_, map_zero, zero_add, mul_add]
  · unfold tt
    rw [bp_nil, Nat.cast_zero, mul_zero]
  · intro p
    have h1 : ind (IsLeftFactor (h + 1) (Step.U :: p)) = ind (IsLeftFactor (h + 2) p) :=
      ind_congr (LF_U (h + 1) p)
    unfold tt
    rw [h1, bp_U]
  · intro p
    unfold tt
    rw [ind_congr (LF_D h p), bp_D]

/-! ### Uniqueness of the solutions -/

theorem uniq2 (D : ℕ → ℚ⟦X⟧) (h0 : D 0 = X * D 1)
    (h1 : ∀ h, D (h + 1) = X * (D (h + 2) + D h)) : ∀ h, D h = 0 := by
  have key : ∀ n h, coeff n (D h) = 0 := by
    intro n
    induction n with
    | zero =>
      intro h
      cases h with
      | zero => rw [h0, coeff_zero_X_mul]
      | succ h => rw [h1 h, coeff_zero_X_mul]
    | succ n ih =>
      intro h
      cases h with
      | zero => rw [h0, coeff_succ_X_mul, ih]
      | succ h => rw [h1 h, coeff_succ_X_mul, map_add, ih, ih, add_zero]
  intro h
  ext n
  rw [key, map_zero]

theorem uniq1 (D : ℕ → ℚ⟦X⟧) (h1 : ∀ h, D h = X * D (h + 1)) : ∀ h, D h = 0 := by
  have key : ∀ n h, coeff n (D h) = 0 := by
    intro n
    induction n with
    | zero => intro h; rw [h1 h, coeff_zero_X_mul]
    | succ n ih => intro h; rw [h1 h, coeff_succ_X_mul, ih]
  intro h
  ext n
  rw [key, map_zero]

/-! ### The Catalan series in `X ^ 2` and the closed forms -/

theorem exists_cat : ∃ F : ℚ⟦X⟧, F = 1 + X ^ 2 * F ^ 2 := by
  refine exists_fix (Φ := fun F : ℚ⟦X⟧ => 1 + X ^ 2 * F ^ 2) ?_
  rintro n F H ⟨k, hk⟩
  refine ⟨X * k * (F + H), ?_⟩
  show (1 + X ^ 2 * F ^ 2) - (1 + X ^ 2 * H ^ 2) = X ^ (n + 1) * (X * k * (F + H))
  rw [pow_succ]
  linear_combination X ^ 2 * (F + H) * hk

theorem sq' : S * S = 1 - 4 * X ^ 2 := S_sq

theorem S_cat {F : ℚ⟦X⟧} (hF : F = 1 + X ^ 2 * F ^ 2) : S = 1 - 2 * X ^ 2 * F := by
  refine cancel_unique (V := S + (1 - 2 * X ^ 2 * F)) ?_ ?_
  · rw [map_add, cc_S, map_sub, map_one, map_mul, map_mul, map_pow, constantCoeff_X]
    norm_num
  · linear_combination sq' + 4 * X ^ 2 * hF

theorem nn_closed {F : ℚ⟦X⟧} (hF : F = 1 + X ^ 2 * F ^ 2) :
    Ser (nn 0) * (1 - 2 * X) = 1 - X * F := by
  have h := uniq2 (fun h => Ser (nn h) * (1 - 2 * X) - (1 - (X * F) ^ (h + 1)))
    (by
      show Ser (nn 0) * (1 - 2 * X) - (1 - (X * F) ^ (0 + 1))
        = X * (Ser (nn 1) * (1 - 2 * X) - (1 - (X * F) ^ (1 + 1)))
      linear_combination (1 - 2 * X) * nn_0 + X * hF)
    (by
      intro h
      show Ser (nn (h + 1)) * (1 - 2 * X) - (1 - (X * F) ^ (h + 1 + 1))
        = X * ((Ser (nn (h + 2)) * (1 - 2 * X) - (1 - (X * F) ^ (h + 2 + 1)))
          + (Ser (nn h) * (1 - 2 * X) - (1 - (X * F) ^ (h + 1))))
      have e1 : (X * F) ^ (h + 1 + 1) = (X * F) ^ h * (X * F) ^ 2 := by ring
      have e2 : (X * F) ^ (h + 2 + 1) = (X * F) ^ h * (X * F) ^ 3 := by ring
      have e3 : (X * F) ^ (h + 1) = (X * F) ^ h * (X * F) := by ring
      rw [e1, e2, e3]
      linear_combination (1 - 2 * X) * nn_s h + (X * F) ^ h * (X * F) * X * hF) 0
  have h1 : Ser (nn 0) * (1 - 2 * X) - (1 - (X * F) ^ (0 + 1)) = 0 := h
  linear_combination h1

theorem vv_closed : Ser (vv 1) * (1 - X ^ 2) = X * Ser (nn 0) := by
  have h := uniq1 (fun k => Ser (vv (k + 1)) * (1 - X ^ 2) - X ^ (k + 1) * Ser (nn 0))
    (by
      intro k
      show Ser (vv (k + 1)) * (1 - X ^ 2) - X ^ (k + 1) * Ser (nn 0)
        = X * (Ser (vv (k + 2)) * (1 - X ^ 2) - X ^ (k + 1 + 1) * Ser (nn 0))
      have e1 : (X : ℚ⟦X⟧) ^ (k + 1 + 1) = X ^ (k + 1) * X := pow_succ _ _
      rw [e1]
      linear_combination (1 - X ^ 2) * vv_s k) 0
  have h1 : Ser (vv 1) * (1 - X ^ 2) - X ^ (0 + 1) * Ser (nn 0) = 0 := h
  linear_combination h1

theorem tt_closed {F : ℚ⟦X⟧} (hF : F = 1 + X ^ 2 * F ^ 2) :
    Ser (tt 0) = F * X * Ser (vv 1) := by
  have h := uniq2 (fun h => Ser (tt h) - (X * F) ^ h * (F * X * Ser (vv 1)))
    (by
      show Ser (tt 0) - (X * F) ^ 0 * (F * X * Ser (vv 1))
        = X * (Ser (tt 1) - (X * F) ^ 1 * (F * X * Ser (vv 1)))
      linear_combination tt_0 - X * Ser (vv 1) * hF)
    (by
      intro h
      show Ser (tt (h + 1)) - (X * F) ^ (h + 1) * (F * X * Ser (vv 1))
        = X * ((Ser (tt (h + 2)) - (X * F) ^ (h + 2) * (F * X * Ser (vv 1)))
          + (Ser (tt h) - (X * F) ^ h * (F * X * Ser (vv 1))))
      have e2 : (X * F) ^ (h + 2) = (X * F) ^ h * (X * F) ^ 2 := by ring
      have e3 : (X * F) ^ (h + 1) = (X * F) ^ h * (X * F) := by ring
      rw [e2, e3]
      linear_combination tt_s h - (X * F) ^ h * (F * X * Ser (vv 1)) * X * hF) 0
  have h1 : Ser (tt 0) - (X * F) ^ 0 * (F * X * Ser (vv 1)) = 0 := h
  linear_combination h1

/-- The series of the counting sequence. -/
def T : ℚ⟦X⟧ := Ser (tt 0)

theorem T_eq : T * (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) = -1 + X + 2 * X ^ 2 + (1 - X) * S := by
  obtain ⟨F, hF⟩ := exists_cat
  have h1 : T = F * X * Ser (vv 1) := tt_closed hF
  linear_combination (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) * h1 + 2 * X ^ 2 * F * (1 - 2 * X) * vv_closed
    + 2 * X ^ 3 * F * nn_closed hF + 2 * X ^ 2 * hF - (1 - X) * S_cat hF

theorem a_eq (n : ℕ) : (a n : ℚ) = coeff n T := by
  classical
  have e : a n = Nat.card {q : List Step × ℕ //
      q.1.length = n ∧ q.2 < (if IsLeftFactor 0 q.1 then basePyramids 0 q.1 else 0)} := by
    unfold a
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
    by_cases h : IsLeftFactor 0 q.1
    · rw [if_pos h]
      exact ⟨fun h1 => ⟨h1.1, h1.2.2⟩, fun h1 => ⟨h1.1, h, h1.2⟩⟩
    · rw [if_neg h]
      exact ⟨fun h1 => absurd h1.2.1 h, fun h1 => absurd h1.2 (Nat.not_lt_zero _)⟩
  have h2 := card_w n (fun p => if IsLeftFactor 0 p then basePyramids 0 p else 0)
  have h3 : coeff n T = smL n (tt 0) := coeff_Ser n (tt 0)
  rw [e, h3]
  refine h2.trans (sm_congr n fun p => ?_)
  show ((if IsLeftFactor 0 p then basePyramids 0 p else 0 : ℕ) : ℚ)
    = ind (IsLeftFactor 0 p) * (basePyramids 0 p : ℚ)
  by_cases h : IsLeftFactor 0 p
  · rw [if_pos h, ind_t h, one_mul]
  · rw [if_neg h, ind_f h, zero_mul, Nat.cast_zero]

theorem cc2 : constantCoeff (2 : ℚ⟦X⟧) = (2 : ℚ) := by
  have h : (2 : ℚ⟦X⟧) = 1 + 1 := one_add_one_eq_two.symm
  rw [h, map_add, map_one]
  norm_num

theorem G_eq : X * T = G := by
  unfold G
  refine solve_series ?_ ?_
  · simp [cc2]
  · linear_combination T_eq

/-! ### The differential equations -/

theorem thm (c : ℤ) (k : ℕ) :
    th ((c : ℚ⟦X⟧) * X ^ k) = ((c * (k : ℤ) : ℤ) : ℚ⟦X⟧) * X ^ k := by
  rw [th_mul, th_int, zero_mul, zero_add]
  cases k with
  | zero => rw [pow_zero, th_one]; simp
  | succ k =>
    rw [th_pow, th_X]
    push_cast <;> ring

theorem th_M : th (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) = 2 * X - 8 * X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4 := by
  have e : (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) = ((2 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((-4 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((-2 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((4 : ℤ) : ℚ⟦X⟧) * X ^ 4 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_P : th (-1 + X + 2 * X ^ 2 : ℚ⟦X⟧) = X + 4 * X ^ 2 := by
  have e : (-1 + X + 2 * X ^ 2 : ℚ⟦X⟧) = ((-1 : ℤ) : ℚ⟦X⟧) * X ^ 0 + ((1 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((2 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_L : th (1 - X : ℚ⟦X⟧) = -X := by
  have e : (1 - X : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 + ((-1 : ℤ) : ℚ⟦X⟧) * X ^ 1 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_R : th (1 - 4 * X ^ 2 : ℚ⟦X⟧) = -8 * X ^ 2 := by
  have e : (1 - 4 * X ^ 2 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 + ((-4 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_al : th (1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5 : ℚ⟦X⟧) = -X - 10 * X ^ 2 + 15 * X ^ 3 + 16 * X ^ 4 - 20 * X ^ 5 := by
  have e : (1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 + ((-1 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((5 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((4 : ℤ) : ℚ⟦X⟧) * X ^ 4 + ((-4 : ℤ) : ℚ⟦X⟧) * X ^ 5 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_ga : th (1 - 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 5 : ℚ⟦X⟧) = -2 * X - 10 * X ^ 2 + 12 * X ^ 3 + 40 * X ^ 4 - 40 * X ^ 5 := by
  have e : (1 - 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 5 : ℚ⟦X⟧) = ((1 : ℤ) : ℚ⟦X⟧) * X ^ 0 + ((-2 : ℤ) : ℚ⟦X⟧) * X ^ 1 + ((-5 : ℤ) : ℚ⟦X⟧) * X ^ 2 + ((4 : ℤ) : ℚ⟦X⟧) * X ^ 3 + ((10 : ℤ) : ℚ⟦X⟧) * X ^ 4 + ((-8 : ℤ) : ℚ⟦X⟧) * X ^ 5 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring

theorem th_3 : th (3 * X ^ 2 : ℚ⟦X⟧) = 6 * X ^ 2 := by
  have e : (3 * X ^ 2 : ℚ⟦X⟧) = ((3 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by
    push_cast <;> ring
  rw [e]
  simp only [th_add, thm]
  push_cast <;> ring


theorem two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  refine ne0 ?_
  rw [cc2]
  norm_num

theorem th_S : th S * (1 - 4 * X ^ 2) = -(4 * X ^ 2 * S) := by
  have h := congrArg th sq'
  rw [th_mul, th_R] at h
  refine mul_left_cancel₀ two_ne ?_
  linear_combination S * h - 2 * th S * sq'

theorem M_ne : (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) ≠ 0 := by
  have e : (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 : ℚ⟦X⟧) = X * (2 - 4 * X - 2 * X ^ 2 + 4 * X ^ 3) := by ring
  rw [e]
  exact mul_ne_zero X_ne_zero (ne0 (by simp [cc2]))

theorem ode1 : (1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * th T + (1 - 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 5) * T = 3 * X ^ 2 := by
  have h := congrArg th T_eq
  rw [th_mul, th_M, th_add, th_P, th_mul, th_L] at h
  refine sub_eq_zero.1 ?_
  have h1 : (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) ^ 2 * ((1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * th T + (1 - 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 5) * T - 3 * X ^ 2) = 0 := by
    linear_combination (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) * (1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * h
      + ((1 - 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 5) * (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) - (1 - X - 5 * X ^ 2 + 5 * X ^ 3 + 4 * X ^ 4 - 4 * X ^ 5) * (2 * X - 8 * X ^ 2 - 6 * X ^ 3 + 16 * X ^ 4)) * T_eq
      + (2 * X - 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4) * (1 - X) ^ 2 * (1 - X ^ 2) * th_S
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (pow_ne_zero 2 M_ne)
  · exact h2

theorem ode2 : (-1 + 5 * X ^ 2 - 4 * X ^ 4) * th (th T) + (1 + 2 * X + 7 * X ^ 2 - 2 * X ^ 3 - 20 * X ^ 4) * th T + (2 - 4 * X ^ 3 - 24 * X ^ 4) * T = 0 := by
  have h := congrArg th ode1
  rw [th_add, th_mul, th_mul, th_al, th_ga, th_3] at h
  have h1 : (1 - X) * ((-1 + 5 * X ^ 2 - 4 * X ^ 4) * th (th T) + (1 + 2 * X + 7 * X ^ 2 - 2 * X ^ 3 - 20 * X ^ 4) * th T + (2 - 4 * X ^ 3 - 24 * X ^ 4) * T) = 0 := by
    linear_combination 2 * ode1 - h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (ne0 (by simp))
  · exact h2

theorem rec1 (m : ℕ) : (((m + 5 : ℕ) : ℚ) + 1) * (a (m + 5) : ℚ) + (-((m + 5 : ℕ) : ℚ) - 1) * (a (m + 4) : ℚ) + (-5 * ((m + 5 : ℕ) : ℚ) + 5) * (a (m + 3) : ℚ) + (5 * ((m + 5 : ℕ) : ℚ) - 11) * (a (m + 2) : ℚ) + (4 * ((m + 5 : ℕ) : ℚ) - 6) * (a (m + 1) : ℚ) + (-4 * ((m + 5 : ℕ) : ℚ) + 12) * (a (m) : ℚ) = 0 := by
  have e : ((1 : ℤ) : ℚ⟦X⟧) * (X ^ 0 * th T) + ((-1 : ℤ) : ℚ⟦X⟧) * (X ^ 1 * th T) + ((-5 : ℤ) : ℚ⟦X⟧) * (X ^ 2 * th T) + ((5 : ℤ) : ℚ⟦X⟧) * (X ^ 3 * th T) + ((4 : ℤ) : ℚ⟦X⟧) * (X ^ 4 * th T) + ((-4 : ℤ) : ℚ⟦X⟧) * (X ^ 5 * th T) + ((1 : ℤ) : ℚ⟦X⟧) * (X ^ 0 * T) + ((-2 : ℤ) : ℚ⟦X⟧) * (X ^ 1 * T) + ((-5 : ℤ) : ℚ⟦X⟧) * (X ^ 2 * T) + ((4 : ℤ) : ℚ⟦X⟧) * (X ^ 3 * T) + ((10 : ℤ) : ℚ⟦X⟧) * (X ^ 4 * T) + ((-8 : ℤ) : ℚ⟦X⟧) * (X ^ 5 * T) = ((3 : ℤ) : ℚ⟦X⟧) * X ^ 2 := by
    push_cast <;> linear_combination ode1
  have h := congrArg (coeff (m + 5)) e
  have c0 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 0 * F) = coeff (m + 5) F := fun F => cx (m + 5) 0 (by omega) F
  have c1 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 1 * F) = coeff (m + 4) F := fun F => cx (m + 5) 1 (by omega) F
  have c2 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 2 * F) = coeff (m + 3) F := fun F => cx (m + 5) 2 (by omega) F
  have c3 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 3 * F) = coeff (m + 2) F := fun F => cx (m + 5) 3 (by omega) F
  have c4 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 4 * F) = coeff (m + 1) F := fun F => cx (m + 5) 4 (by omega) F
  have c5 : ∀ F : ℚ⟦X⟧, coeff (m + 5) (X ^ 5 * F) = coeff m F := fun F => cx (m + 5) 5 (by omega) F
  have cc : coeff (m + 5) (X ^ 2 : ℚ⟦X⟧) = 0 := cz (m + 5) 2 (by omega)
  simp only [map_add, cint, c0, c1, c2, c3, c4, c5, cc, coeff_th, ← a_eq] at h
  push_cast at h ⊢
  linear_combination h

theorem rec2 (m : ℕ) : (-(((m + 4 : ℕ) : ℚ) + 1) * (((m + 4 : ℕ) : ℚ) - 2)) * (a (m + 4) : ℚ) + (2 * (((m + 4 : ℕ) : ℚ) - 1)) * (a (m + 3) : ℚ) + ((5 * ((m + 4 : ℕ) : ℚ) - 3) * (((m + 4 : ℕ) : ℚ) - 2)) * (a (m + 2) : ℚ) + (2 * (-((m + 4 : ℕ) : ℚ) + 1)) * (a (m + 1) : ℚ) + (-4 * (((m + 4 : ℕ) : ℚ) - 1) * (((m + 4 : ℕ) : ℚ) - 2)) * (a (m) : ℚ) = 0 := by
  have e : ((-1 : ℤ) : ℚ⟦X⟧) * (X ^ 0 * th (th T)) + ((5 : ℤ) : ℚ⟦X⟧) * (X ^ 2 * th (th T)) + ((-4 : ℤ) : ℚ⟦X⟧) * (X ^ 4 * th (th T)) + ((1 : ℤ) : ℚ⟦X⟧) * (X ^ 0 * th T) + ((2 : ℤ) : ℚ⟦X⟧) * (X ^ 1 * th T) + ((7 : ℤ) : ℚ⟦X⟧) * (X ^ 2 * th T) + ((-2 : ℤ) : ℚ⟦X⟧) * (X ^ 3 * th T) + ((-20 : ℤ) : ℚ⟦X⟧) * (X ^ 4 * th T) + ((2 : ℤ) : ℚ⟦X⟧) * (X ^ 0 * T) + ((-4 : ℤ) : ℚ⟦X⟧) * (X ^ 3 * T) + ((-24 : ℤ) : ℚ⟦X⟧) * (X ^ 4 * T) = 0 := by
    push_cast <;> linear_combination ode2
  have h := congrArg (coeff (m + 4)) e
  have c0 : ∀ F : ℚ⟦X⟧, coeff (m + 4) (X ^ 0 * F) = coeff (m + 4) F := fun F => cx (m + 4) 0 (by omega) F
  have c1 : ∀ F : ℚ⟦X⟧, coeff (m + 4) (X ^ 1 * F) = coeff (m + 3) F := fun F => cx (m + 4) 1 (by omega) F
  have c2 : ∀ F : ℚ⟦X⟧, coeff (m + 4) (X ^ 2 * F) = coeff (m + 2) F := fun F => cx (m + 4) 2 (by omega) F
  have c3 : ∀ F : ℚ⟦X⟧, coeff (m + 4) (X ^ 3 * F) = coeff (m + 1) F := fun F => cx (m + 4) 3 (by omega) F
  have c4 : ∀ F : ℚ⟦X⟧, coeff (m + 4) (X ^ 4 * F) = coeff m F := fun F => cx (m + 4) 4 (by omega) F
  simp only [map_add, map_zero, cint, c0, c1, c2, c3, c4, coeff_th, ← a_eq] at h
  push_cast at h ⊢
  linear_combination h

end

end BasePyr

theorem OMA.solution : type_of% @OMA.S_oeis_a191790_c3.main := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · rw [← BasePyr.G_eq, PowerSeries.coeff_succ_X_mul]
    exact BasePyr.a_eq n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := BasePyr.rec1 m
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e2 : m + 5 - 2 = m + 3 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    have e5 : m + 5 - 5 = m := by omega
    rw [e1, e2, e3, e4, e5]
    linear_combination h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h := BasePyr.rec2 m
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 2 = m + 2 := by omega
    have e3 : m + 4 - 3 = m + 1 := by omega
    have e4 : m + 4 - 4 = m := by omega
    rw [e1, e2, e3, e4]
    linear_combination h
