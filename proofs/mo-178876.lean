import OMAStatements.S_mo_178876
import Mathlib

namespace OMA.S_mo_178876.Proof

open OMA.S_mo_178876 Finset Filter Topology

/-! Own proof of mo-178876 (lane D160). -/

section Tuples

theorem psum_cons {β : Type*} [Fintype β] {n : ℕ} (F : (Fin (n + 1) → β) → ℝ) :
    ∑ ω, F ω = ∑ a : β, ∑ ω' : Fin n → β, F (Fin.cons (α := fun _ => β) a ω') := by
  calc ∑ ω, F ω = ∑ x : β × (Fin n → β), F (Fin.cons (α := fun _ => β) x.1 x.2) :=
        (Fintype.sum_equiv (Fin.consEquiv (fun _ => β))
          (fun x => F (Fin.cons (α := fun _ => β) x.1 x.2)) F (fun x => rfl)).symm
    _ = ∑ a : β, ∑ ω' : Fin n → β, F (Fin.cons (α := fun _ => β) a ω') :=
        Fintype.sum_prod_type' (fun a (ω' : Fin n → β) => F (Fin.cons (α := fun _ => β) a ω'))

theorem psum_snoc {β : Type*} [Fintype β] {n : ℕ} (F : (Fin (n + 1) → β) → ℝ) :
    ∑ ω, F ω = ∑ ω' : Fin n → β, ∑ a : β, F (Fin.snoc (α := fun _ => β) ω' a) := by
  calc ∑ ω, F ω = ∑ x : β × (Fin n → β), F (Fin.snoc (α := fun _ => β) x.2 x.1) :=
        (Fintype.sum_equiv (Fin.snocEquiv (fun _ => β))
          (fun x => F (Fin.snoc (α := fun _ => β) x.2 x.1)) F (fun x => rfl)).symm
    _ = ∑ a : β, ∑ ω' : Fin n → β, F (Fin.snoc (α := fun _ => β) ω' a) :=
        Fintype.sum_prod_type' (fun a (ω' : Fin n → β) => F (Fin.snoc (α := fun _ => β) ω' a))
    _ = ∑ ω' : Fin n → β, ∑ a : β, F (Fin.snoc (α := fun _ => β) ω' a) := Finset.sum_comm

end Tuples

section Markov

variable {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {π : ι → ℝ}

theorem mp_nonneg (hS : IsStationaryMarkov P π) {n : ℕ} (ω : Fin n → ι) :
    0 ≤ markovProb P π ω := by
  cases n with
  | zero => simp [markovProb]
  | succ n =>
    simp only [markovProb]
    exact mul_nonneg (hS.2.2.1 _) (Finset.prod_nonneg fun j _ => hS.1 _ _)

theorem mp_cons_sum (hS : IsStationaryMarkov P π) {n : ℕ} (ω' : Fin n → ι) :
    ∑ a, markovProb P π (Fin.cons (α := fun _ => ι) a ω') = markovProb P π ω' := by
  cases n with
  | zero =>
    simp only [markovProb, Fin.cons_zero, Fin.prod_univ_zero, mul_one]
    exact hS.2.2.2.1
  | succ n =>
    have key : ∀ a, markovProb P π (Fin.cons (α := fun _ => ι) a ω') =
        π a * P a (ω' 0) * ∏ j : Fin n, P (ω' j.castSucc) (ω' j.succ) := by
      intro a
      simp only [markovProb]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
      ring
    simp only [key]
    rw [← Finset.sum_mul, hS.2.2.2.2]
    simp only [markovProb]

theorem mp_snoc {n : ℕ} (ω' : Fin (n + 1) → ι) (a : ι) :
    markovProb P π (Fin.snoc (α := fun _ => ι) ω' a) =
      markovProb P π ω' * P (ω' (Fin.last n)) a := by
  simp only [markovProb]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]
  rw [show (0 : Fin (n + 1 + 1)) = Fin.castSucc (0 : Fin (n + 1)) from rfl, Fin.snoc_castSucc]
  ring

theorem mp_snoc_sum (hS : IsStationaryMarkov P π) {n : ℕ} (ω' : Fin n → ι) :
    ∑ a, markovProb P π (Fin.snoc (α := fun _ => ι) ω' a) = markovProb P π ω' := by
  cases n with
  | zero =>
    simp only [markovProb, Fin.prod_univ_zero, mul_one]
    rw [show (0 : Fin (0 + 1)) = Fin.last 0 from rfl]
    simp only [Fin.snoc_last]
    exact hS.2.2.2.1
  | succ n =>
    simp only [mp_snoc]
    rw [← Finset.mul_sum, hS.2.1, mul_one]

theorem mp_total (hS : IsStationaryMarkov P π) (n : ℕ) :
    ∑ ω : Fin n → ι, markovProb P π ω = 1 := by
  induction n with
  | zero => simp [markovProb]
  | succ n ih =>
    rw [psum_snoc]
    simp only [mp_snoc_sum hS]
    exact ih

theorem mp_tail (hS : IsStationaryMarkov P π) {n : ℕ} (F : (Fin n → ι) → ℝ) :
    ∑ ω : Fin (n + 1) → ι, markovProb P π ω * F (Fin.tail ω) =
      ∑ ω' : Fin n → ι, markovProb P π ω' * F ω' := by
  rw [psum_cons]
  simp only [Fin.tail_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  rw [← Finset.sum_mul, mp_cons_sum hS]

theorem mp_init (hS : IsStationaryMarkov P π) {n : ℕ} (F : (Fin n → ι) → ℝ) :
    ∑ ω : Fin (n + 1) → ι, markovProb P π ω * F (Fin.init ω) =
      ∑ ω' : Fin n → ι, markovProb P π ω' * F ω' := by
  rw [psum_snoc]
  simp only [Fin.init_snoc]
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  rw [← Finset.sum_mul, mp_snoc_sum hS]

/-- The last `m` coordinates of a path of length `N = n + m`. -/
def sfx {N : ℕ} (n m : ℕ) (h : n + m = N) (ω : Fin N → ι) : Fin m → ι :=
  fun j => ω ⟨n + j.1, by have := j.2; omega⟩

theorem mp_sfx (hS : IsStationaryMarkov P π) (n : ℕ) :
    ∀ (m N : ℕ) (h : n + m = N) (G : (Fin m → ι) → ℝ),
      ∑ ω : Fin N → ι, markovProb P π ω * G (sfx n m h ω) =
        ∑ ζ : Fin m → ι, markovProb P π ζ * G ζ := by
  induction n with
  | zero =>
    intro m N h G
    obtain rfl : N = m := by omega
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have e : sfx 0 _ h ω = ω := funext fun j => congrArg ω (Fin.ext (Nat.zero_add _))
    rw [e]
  | succ n ih =>
    intro m N h G
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨n + m, by omega⟩
    have e : ∀ ω : Fin (N' + 1) → ι,
        sfx (n + 1) m h ω = sfx n m (by omega) (Fin.tail ω) := by
      intro ω
      funext j
      exact congrArg ω (Fin.ext (show n + 1 + j.1 = n + j.1 + 1 by omega))
    simp only [e]
    exact (mp_tail hS (fun ω' => G (sfx n m (by omega) ω'))).trans (ih m N' (by omega) G)

theorem mp_pfx (hS : IsStationaryMarkov P π) (m : ℕ) :
    ∀ (n : ℕ) (F : (Fin n → ι) → ℝ),
      ∑ ω : Fin (n + m) → ι, markovProb P π ω * F (fun j => ω (Fin.castAdd m j)) =
        ∑ ζ : Fin n → ι, markovProb P π ζ * F ζ := by
  induction m with
  | zero => intro n F; rfl
  | succ m ih =>
    intro n F
    exact (mp_init hS (fun ω' : Fin (n + m) → ι => F (fun j => ω' (Fin.castAdd m j)))).trans
      (ih n F)

theorem mp_first (hS : IsStationaryMarkov P π) (h : ι → ℝ) (k : ℕ) :
    ∑ ω : Fin (k + 1) → ι, markovProb P π ω * h (ω 0) = ∑ i, π i * h i := by
  induction k with
  | zero =>
    rw [psum_cons]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_unique]
    simp only [markovProb, Fin.prod_univ_zero, mul_one, Fin.cons_zero]
  | succ k ih =>
    exact (mp_init hS (fun ω' : Fin (k + 1) → ι => h (ω' 0))).trans ih

theorem mp_pair (hS : IsStationaryMarkov P π) (h : ι → ι → ℝ) (k : ℕ) :
    ∑ ω : Fin (k + 1 + 1) → ι, markovProb P π ω * h (ω 0) (ω 1) =
      ∑ i, ∑ j, π i * P i j * h i j := by
  induction k with
  | zero =>
    rw [psum_cons]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [psum_cons]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Fintype.sum_unique]
    simp only [markovProb, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  | succ k ih =>
    exact (mp_init hS (fun ω' : Fin (k + 1 + 1) → ι => h (ω' 0) (ω' 1))).trans ih

theorem mp_coord (hS : IsStationaryMarkov P π) (h : ι → ℝ) (N t : ℕ) (ht : t < N) :
    ∑ ω : Fin N → ι, markovProb P π ω * h (ω ⟨t, ht⟩) = ∑ i, π i * h i := by
  obtain ⟨k, hk⟩ : ∃ k, N = t + (k + 1) := ⟨N - t - 1, by omega⟩
  calc ∑ ω : Fin N → ι, markovProb P π ω * h (ω ⟨t, ht⟩)
      = ∑ ω : Fin N → ι, markovProb P π ω *
          (fun ζ : Fin (k + 1) → ι => h (ζ 0)) (sfx t (k + 1) hk.symm ω) := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rfl
    _ = ∑ i, π i * h i := (mp_sfx hS t (k + 1) N hk.symm _).trans (mp_first hS h k)

theorem mp_coord2 (hS : IsStationaryMarkov P π) (h : ι → ι → ℝ) (N t : ℕ) (ht : t + 1 < N) :
    ∑ ω : Fin N → ι, markovProb P π ω * h (ω ⟨t, by omega⟩) (ω ⟨t + 1, ht⟩) =
      ∑ i, ∑ j, π i * P i j * h i j := by
  obtain ⟨k, hk⟩ : ∃ k, N = t + (k + 1 + 1) := ⟨N - t - 2, by omega⟩
  calc ∑ ω : Fin N → ι, markovProb P π ω * h (ω ⟨t, by omega⟩) (ω ⟨t + 1, ht⟩)
      = ∑ ω : Fin N → ι, markovProb P π ω *
          (fun ζ : Fin (k + 1 + 1) → ι => h (ζ 0) (ζ 1)) (sfx t (k + 1 + 1) hk.symm ω) := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rfl
    _ = ∑ i, ∑ j, π i * P i j * h i j :=
        (mp_sfx hS t (k + 1 + 1) N hk.symm _).trans (mp_pair hS h k)

end Markov

section Norm

variable {ι : Type*} {d : ℕ}

theorem matProd_split (A : ι → Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ∀ (n : ℕ) (ω : Fin (n + m) → ι), matProd A ω =
      matProd A (fun j : Fin m => ω (Fin.natAdd n j)) *
        matProd A (fun j : Fin n => ω (Fin.castAdd m j)) := by
  induction m with
  | zero =>
    intro n ω
    show matProd A ω = 1 * matProd A (fun j : Fin n => ω (Fin.castAdd 0 j))
    rw [one_mul] <;> rfl
  | succ m ih =>
    intro n ω
    show A (ω (Fin.last (n + m))) * matProd A (fun j : Fin (n + m) => ω j.castSucc) =
      A (ω (Fin.natAdd n (Fin.last m))) * matProd A (fun j : Fin m => ω (Fin.natAdd n j.castSucc)) *
        matProd A (fun j : Fin n => ω (Fin.castAdd (m + 1) j))
    rw [ih n (fun j => ω j.castSucc), mul_assoc] <;> rfl

theorem matProd_two (A : ι → Matrix (Fin d) (Fin d) ℝ) (ζ : Fin 2 → ι) :
    matProd A ζ = A (ζ 1) * A (ζ 0) := by
  show A (ζ (Fin.last 1)) * (A (ζ (Fin.castSucc (Fin.last 0))) * 1) = _
  rw [mul_one] <;> rfl

theorem det_matProd (A : ι → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).det = 1) {n : ℕ} :
    ∀ ω : Fin n → ι, (matProd A ω).det = 1 := by
  induction n with
  | zero => intro ω; exact Matrix.det_one
  | succ n ih =>
    intro ω
    show (A (ω (Fin.last n)) * matProd A (fun j : Fin n => ω j.castSucc)).det = 1
    rw [Matrix.det_mul, hA, ih, one_mul]

theorem col_le (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∑ i, |M i j| ≤ matL1Norm hd M := by
  unfold matL1Norm
  exact Finset.le_sup' (fun j : Fin d => ∑ i : Fin d, |M i j|) (Finset.mem_univ j)

theorem norm_le_of (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (h : ∀ j, ∑ i, |M i j| ≤ c) : matL1Norm hd M ≤ c := by
  unfold matL1Norm
  exact Finset.sup'_le _ _ (fun j _ => h j)

theorem l1_nonneg (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matL1Norm hd M :=
  (Finset.sum_nonneg (fun i _ => abs_nonneg (M i ⟨0, hd⟩))).trans (col_le hd M ⟨0, hd⟩)

theorem mulVec_bound (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ∑ k, |(Matrix.mulVec M v) k| ≤ matL1Norm hd M * ∑ k, |v k| := by
  calc ∑ k, |(Matrix.mulVec M v) k| ≤ ∑ k, ∑ j, |M k j| * |v j| := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    _ = ∑ j, (∑ k, |M k j|) * |v j| := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ ∑ j, matL1Norm hd M * |v j| :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (col_le hd M j) (abs_nonneg _))
    _ = matL1Norm hd M * ∑ k, |v k| := by rw [Finset.mul_sum]

theorem l1_mul_le (hd : 0 < d) (X Y : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm hd (X * Y) ≤ matL1Norm hd X * matL1Norm hd Y := by
  refine norm_le_of hd _ _ (fun j => ?_)
  have h1 := mulVec_bound hd X (fun k => Y k j)
  have h2 : ∑ i, |(X * Y) i j| = ∑ i, |(Matrix.mulVec X (fun k => Y k j)) i| := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h2]
  exact h1.trans (mul_le_mul_of_nonneg_left (col_le hd Y j) (l1_nonneg hd X))

theorem hadamard (M : Matrix (Fin d) (Fin d) ℝ) : |M.det| ≤ ∏ j, ∑ i, |M i j| := by
  have hperm : ∑ σ : Equiv.Perm (Fin d), ∏ i, |M (σ i) i| ≤
      ∑ f : Fin d → Fin d, ∏ i, |M (f i) i| := by
    have := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun g : Fin d → Fin d => ∏ i, |M (g i) i|)
      (Finset.subset_univ ((Finset.univ : Finset (Equiv.Perm (Fin d))).map
        ⟨fun σ : Equiv.Perm (Fin d) => (⇑σ : Fin d → Fin d), DFunLike.coe_injective⟩))
      (fun g _ _ => Finset.prod_nonneg (fun i _ => abs_nonneg (M (g i) i)))
    rwa [Finset.sum_map] at this
  calc |M.det| ≤ ∑ σ : Equiv.Perm (Fin d), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i| := by
        rw [Matrix.det_apply']
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin d), ∏ i, |M (σ i) i| := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ ≤ ∑ f : Fin d → Fin d, ∏ i, |M (f i) i| := hperm
    _ = ∏ j, ∑ i, |M i j| := (Fintype.prod_sum (fun j i => |M i j|)).symm

theorem one_le_l1 (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.det = 1) :
    1 ≤ matL1Norm hd M := by
  have hN := l1_nonneg hd M
  have h1 := hadamard M
  have h2 : ∏ j, ∑ i, |M i j| ≤ matL1Norm hd M ^ d := by
    calc ∏ j, ∑ i, |M i j| ≤ ∏ _j : Fin d, matL1Norm hd M :=
          Finset.prod_le_prod (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
            (fun j _ => col_le hd M j)
      _ = matL1Norm hd M ^ d := by simp
  rw [hM, abs_one] at h1
  by_contra hlt
  push_neg at hlt
  have := pow_lt_one₀ hN hlt hd.ne'
  linarith

theorem log_split (hd : 0 < d) (X Y : Matrix (Fin d) (Fin d) ℝ) (hX : 1 ≤ matL1Norm hd X)
    (hY : 1 ≤ matL1Norm hd Y) (hXY : 1 ≤ matL1Norm hd (X * Y)) :
    Real.log (matL1Norm hd (X * Y)) ≤ Real.log (matL1Norm hd X) + Real.log (matL1Norm hd Y) := by
  rw [← Real.log_mul (lt_of_lt_of_le one_pos hX).ne' (lt_of_lt_of_le one_pos hY).ne']
  exact Real.log_le_log (lt_of_lt_of_le one_pos hXY) (l1_mul_le hd X Y)

theorem l1_pos (v : Fin d → ℝ) (hv : v ≠ 0) : 0 < ∑ k, |v k| := by
  by_contra hc
  push_neg at hc
  apply hv
  funext k
  have h0 : ∑ k, |v k| = 0 := le_antisymm hc (Finset.sum_nonneg (fun k _ => abs_nonneg _))
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (v k))).1 h0 k
    (Finset.mem_univ k)
  simpa using this

theorem key_ineq (p cl S U T : ℝ) (hcl : 0 < cl) (h2 : p * S ≤ U) (h3 : cl * U ≤ T) :
    p * cl * S ≤ T :=
  calc p * cl * S = cl * (p * S) := by ring
    _ ≤ cl * U := mul_le_mul_of_nonneg_left h2 hcl.le
    _ ≤ T := h3

theorem cone1 (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c : ι → ℝ)
    (hC : ∀ i v, v ∈ C → Matrix.mulVec (A i) v ∈ C) (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A i) v) k|)
    (v : Fin d → ℝ) (hv : v ∈ C) (n : ℕ) :
    ∀ ω : Fin n → ι, Matrix.mulVec (matProd A ω) v ∈ C ∧
      (∏ j, c (ω j)) * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (matProd A ω) v) k| := by
  induction n with
  | zero =>
    intro ω
    simp only [matProd, Matrix.one_mulVec, Fin.prod_univ_zero, one_mul]
    exact ⟨hv, le_refl _⟩
  | succ n ih =>
    intro ω
    obtain ⟨h1, h2⟩ := ih (fun j => ω j.castSucc)
    simp only [matProd]
    rw [← Matrix.mulVec_mulVec, Fin.prod_univ_castSucc]
    exact ⟨hC _ _ h1, key_ineq _ _ _ _ _ (hc _) h2 (hexp _ _ h1)⟩

theorem cone2 (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ)
    (hC : ∀ i j v, v ∈ C → Matrix.mulVec (A j * A i) v ∈ C) (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A j * A i) v) k|)
    (v : Fin d → ℝ) (hv : v ∈ C) (m : ℕ) :
    ∀ ω : Fin (2 * m) → ι, Matrix.mulVec (matProd A ω) v ∈ C ∧
      (∏ j : Fin m, c₂ (ω ⟨2 * j.1, by have := j.2; omega⟩)
        (ω ⟨2 * j.1 + 1, by have := j.2; omega⟩)) * (∑ k, |v k|) ≤
        ∑ k, |(Matrix.mulVec (matProd A ω) v) k| := by
  induction m with
  | zero =>
    intro ω
    have e : matProd A ω = 1 := rfl
    rw [e, Matrix.one_mulVec, Fin.prod_univ_zero, one_mul]
    exact ⟨hv, le_refl _⟩
  | succ m ih =>
    intro ω
    obtain ⟨h1, h2⟩ := ih (fun j => ω (Fin.castAdd 2 j))
    have hsplit : matProd A ω = (A (ω ⟨2 * m + 1, by omega⟩) * A (ω ⟨2 * m, by omega⟩)) *
        matProd A (fun j : Fin (2 * m) => ω (Fin.castAdd 2 j)) :=
      (matProd_split A 2 (2 * m) ω).trans (by rw [matProd_two A] <;> rfl)
    rw [hsplit, ← Matrix.mulVec_mulVec, Fin.prod_univ_castSucc]
    exact ⟨hC _ _ _ h1, key_ineq _ _ _ _ _ (hc _ _) h2 (hexp _ _ _ h1)⟩

theorem norm_ge_of_cone (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hv : v ≠ 0) (p : ℝ) (h : p * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec M v) k|) :
    p ≤ matL1Norm hd M :=
  le_of_mul_le_mul_right (h.trans (mulVec_bound hd M v)) (l1_pos v hv)

end Norm

section Parts

theorem fekete {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (hS : IsStationaryMarkov P π)
    (hdet : ∀ i, (A i).det = 1) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ => lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 L) ∧
      ∀ n : ℕ, L ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hpos : ∀ {n : ℕ} (ω : Fin n → ι), 1 ≤ matL1Norm hd (matProd A ω) :=
    fun ω => one_le_l1 hd _ (det_matProd A hdet ω)
  have hu0 : ∀ n, 0 ≤ lyapExpected hd P π A n := fun n =>
    Finset.sum_nonneg (fun ω _ => mul_nonneg (mp_nonneg hS ω) (Real.log_nonneg (hpos ω)))
  have hsub : Subadditive (fun n => lyapExpected hd P π A n) := by
    intro a b
    have key : ∀ ω : Fin (a + b) → ι,
        markovProb P π ω * Real.log (matL1Norm hd (matProd A ω)) ≤
          markovProb P π ω * Real.log (matL1Norm hd
              (matProd A (fun j : Fin a => ω (Fin.castAdd b j)))) +
            markovProb P π ω * Real.log (matL1Norm hd
              (matProd A (fun j : Fin b => ω (Fin.natAdd a j)))) := by
      intro ω
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (mp_nonneg hS ω)
      have h3 := hpos ω
      rw [matProd_split A b a ω] at h3 ⊢
      have := log_split hd _ _ (hpos (fun j : Fin b => ω (Fin.natAdd a j)))
        (hpos (fun j : Fin a => ω (Fin.castAdd b j))) h3
      linarith
    calc lyapExpected hd P π A (a + b)
        ≤ ∑ ω : Fin (a + b) → ι, (markovProb P π ω * Real.log (matL1Norm hd
              (matProd A (fun j : Fin a => ω (Fin.castAdd b j)))) +
            markovProb P π ω * Real.log (matL1Norm hd
              (matProd A (fun j : Fin b => ω (Fin.natAdd a j))))) :=
          Finset.sum_le_sum (fun ω _ => key ω)
      _ = lyapExpected hd P π A a + lyapExpected hd P π A b := by
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·)
            (mp_pfx hS b a (fun ζ => Real.log (matL1Norm hd (matProd A ζ))))
            (mp_sfx hS a b (a + b) rfl (fun ζ => Real.log (matL1Norm hd (matProd A ζ))))
  have hbdd : BddBelow (Set.range fun n : ℕ => lyapExpected hd P π A n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hu0 n) (Nat.cast_nonneg n)⟩
  have hT := hsub.tendsto_lim hbdd
  refine ⟨hsub.lim, ?_, ?_, ?_⟩
  · exact ge_of_tendsto' hT (fun n => div_nonneg (hu0 n) (Nat.cast_nonneg n))
  · exact hT.comp (tendsto_add_atTop_nat 1)
  · intro n
    exact hsub.lim_le_div hbdd (Nat.succ_ne_zero n)

theorem part2a {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c : ι → ℝ)
    (hS : IsStationaryMarkov P π) (hne : ∃ v ∈ C, v ≠ 0)
    (hC : ∀ i v, v ∈ C → Matrix.mulVec (A i) v ∈ C) (hc : ∀ i, 0 < c i)
    (hexp : ∀ i v, v ∈ C → c i * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A i) v) k|) (n : ℕ) :
    (∑ i, π i * Real.log (c i)) ≤ lyapExpected hd P π A (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv0⟩ := hne
  have hpt : ∀ ω : Fin (n + 1) → ι,
      ∑ j, Real.log (c (ω j)) ≤ Real.log (matL1Norm hd (matProd A ω)) := by
    intro ω
    have hcone := (cone1 A C c hC hc hexp v hvC (n + 1) ω).2
    have hp : 0 < ∏ j, c (ω j) := Finset.prod_pos (fun j _ => hc _)
    rw [← Real.log_prod]
    · exact Real.log_le_log hp (norm_ge_of_cone hd _ v hv0 _ hcone)
    · intro j _
      exact (hc _).ne'
  have hE : ∑ ω : Fin (n + 1) → ι, markovProb P π ω * ∑ j, Real.log (c (ω j)) =
      ((n + 1 : ℕ) : ℝ) * ∑ i, π i * Real.log (c i) := by
    calc ∑ ω : Fin (n + 1) → ι, markovProb P π ω * ∑ j, Real.log (c (ω j))
        = ∑ j : Fin (n + 1), ∑ ω : Fin (n + 1) → ι, markovProb P π ω * Real.log (c (ω j)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ _j : Fin (n + 1), ∑ i, π i * Real.log (c i) :=
          Finset.sum_congr rfl (fun j _ =>
            mp_coord hS (fun i => Real.log (c i)) (n + 1) j.1 j.2)
      _ = ((n + 1 : ℕ) : ℝ) * ∑ i, π i * Real.log (c i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : ((n + 1 : ℕ) : ℝ) * ∑ i, π i * Real.log (c i) ≤ lyapExpected hd P π A (n + 1) := by
    rw [← hE]
    exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (mp_nonneg hS ω))
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem part2b {ι : Type*} [Fintype ι] {d : ℕ} (hd : 0 < d) (P : ι → ι → ℝ) (π : ι → ℝ)
    (A : ι → Matrix (Fin d) (Fin d) ℝ) (C : Set (Fin d → ℝ)) (c₂ : ι → ι → ℝ)
    (hS : IsStationaryMarkov P π) (hne : ∃ v ∈ C, v ≠ 0)
    (hC : ∀ i j v, v ∈ C → Matrix.mulVec (A j * A i) v ∈ C) (hc : ∀ i j, 0 < c₂ i j)
    (hexp : ∀ i j v, v ∈ C → c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (A j * A i) v) k|)
    (m : ℕ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, π i * P i j * Real.log (c₂ i j)) ≤
      lyapExpected hd P π A (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) := by
  obtain ⟨v, hvC, hv0⟩ := hne
  have hpt : ∀ ω : Fin (2 * (m + 1)) → ι,
      ∑ j : Fin (m + 1), Real.log (c₂ (ω ⟨2 * j.1, by have := j.2; omega⟩)
        (ω ⟨2 * j.1 + 1, by have := j.2; omega⟩)) ≤
        Real.log (matL1Norm hd (matProd A ω)) := by
    intro ω
    have hcone := (cone2 A C c₂ hC hc hexp v hvC (m + 1) ω).2
    have hp : 0 < ∏ j : Fin (m + 1), c₂ (ω ⟨2 * j.1, by have := j.2; omega⟩)
        (ω ⟨2 * j.1 + 1, by have := j.2; omega⟩) := Finset.prod_pos (fun j _ => hc _ _)
    rw [← Real.log_prod]
    · exact Real.log_le_log hp (norm_ge_of_cone hd _ v hv0 _ hcone)
    · intro j _
      exact (hc _ _).ne'
  have hE : ∑ ω : Fin (2 * (m + 1)) → ι, markovProb P π ω *
      ∑ j : Fin (m + 1), Real.log (c₂ (ω ⟨2 * j.1, by have := j.2; omega⟩)
        (ω ⟨2 * j.1 + 1, by have := j.2; omega⟩)) =
      ((m + 1 : ℕ) : ℝ) * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j) := by
    calc _ = ∑ j : Fin (m + 1), ∑ ω : Fin (2 * (m + 1)) → ι, markovProb P π ω *
          Real.log (c₂ (ω ⟨2 * j.1, by have := j.2; omega⟩)
            (ω ⟨2 * j.1 + 1, by have := j.2; omega⟩)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ _j : Fin (m + 1), ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j) :=
          Finset.sum_congr rfl (fun j _ =>
            mp_coord2 hS (fun a b => Real.log (c₂ a b)) (2 * (m + 1)) (2 * j.1)
              (by have := j.2; omega))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : ((m + 1 : ℕ) : ℝ) * ∑ i, ∑ j, π i * P i j * Real.log (c₂ i j) ≤
      lyapExpected hd P π A (2 * (m + 1)) := by
    rw [← hE]
    exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (mp_nonneg hS ω))
  rw [le_div_iff₀ (by positivity)]
  push_cast at hL ⊢
  linarith

end Parts

section Sanov

theorem exp2 (M : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (v : Fin 2 → ℝ) (hv : ∀ k, 0 ≤ v k)
    (h00 : 0 ≤ M 0 0) (h01 : 0 ≤ M 0 1) (h10 : 0 ≤ M 1 0) (h11 : 0 ≤ M 1 1)
    (hc0 : c ≤ M 0 0 + M 1 0) (hc1 : c ≤ M 0 1 + M 1 1) :
    (∀ k, 0 ≤ (Matrix.mulVec M v) k) ∧
      c * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec M v) k| := by
  have hv0 := hv 0
  have hv1 := hv 1
  have e0 : (Matrix.mulVec M v) 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : (Matrix.mulVec M v) 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have p0 : 0 ≤ (Matrix.mulVec M v) 0 := by
    rw [e0]; exact add_nonneg (mul_nonneg h00 hv0) (mul_nonneg h01 hv1)
  have p1 : 0 ≤ (Matrix.mulVec M v) 1 := by
    rw [e1]; exact add_nonneg (mul_nonneg h10 hv0) (mul_nonneg h11 hv1)
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact p0
    · exact p1
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, abs_of_nonneg hv0, abs_of_nonneg hv1,
      abs_of_nonneg p0, abs_of_nonneg p1, e0, e1]
    nlinarith [mul_le_mul_of_nonneg_right hc0 hv0, mul_le_mul_of_nonneg_right hc1 hv1]

theorem stat_unif (n : ℕ) (hn : 0 < n) :
    IsStationaryMarkov (fun (_ _ : Fin n) => (1 / n : ℝ)) (fun (_ : Fin n) => (1 / n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [IsStationaryMarkov, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  refine ⟨fun _ _ => by positivity, fun _ => ?_, fun _ => by positivity, ?_, fun _ => ?_⟩
  · field_simp
  · field_simp
  · field_simp

theorem sanov_part (L : ℝ)
    (hL : Tendsto (fun n : ℕ => lyapExpected (by decide : 0 < 2)
          (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ))
          sanovMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L)) :
    (1 / 4 : ℝ) * Real.log 3 ≤ L := by
  have hS : IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) := by
    have := stat_unif 2 (by norm_num)
    norm_num at this ⊢
    exact this
  let C : Set (Fin 2 → ℝ) := {v | ∀ k, 0 ≤ v k}
  let c₂ : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 3
  have hc : ∀ i j, 0 < c₂ i j := by
    intro i j
    show 0 < (if i = j then (1 : ℝ) else 3)
    split_ifs <;> norm_num
  have hE : ∀ i j v, v ∈ C → (∀ k, 0 ≤ (Matrix.mulVec (sanovMatrices j * sanovMatrices i) v) k) ∧
      c₂ i j * (∑ k, |v k|) ≤ ∑ k, |(Matrix.mulVec (sanovMatrices j * sanovMatrices i) v) k| := by
    intro i j v hv
    have hv' : ∀ k, 0 ≤ v k := hv
    fin_cases i <;> fin_cases j <;>
      refine exp2 _ _ v hv' ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [c₂, sanovMatrices, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hb := fun m => part2b (by decide : 0 < 2) (fun (_ _ : Fin 2) => (1 / 2 : ℝ))
    (fun (_ : Fin 2) => (1 / 2 : ℝ)) sanovMatrices C c₂ hS
    ⟨fun _ => 1, fun _ => zero_le_one, fun h => by
      have := congrFun h 0
      simp at this⟩
    (fun i j v hv => (hE i j v hv).1) hc (fun i j v hv => (hE i j v hv).2) m
  have hK : (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2,
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * Real.log (c₂ i j)) = (1 / 4 : ℝ) * Real.log 3 := by
    simp [c₂, Fin.sum_univ_two] <;> ring
  have h2 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b, fun m hm => by omega⟩)
  have hsub : Tendsto (fun m : ℕ => lyapExpected (by decide : 0 < 2)
      (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) sanovMatrices
        (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 L) := by
    refine (hL.comp h2).congr (fun m => ?_)
    show lyapExpected (by decide : 0 < 2)
      (fun (_ _ : Fin 2) => (1 / 2 : ℝ)) (fun (_ : Fin 2) => (1 / 2 : ℝ)) sanovMatrices
        (2 * m + 1 + 1) / ((2 * m + 1 + 1 : ℕ) : ℝ) = _
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
  exact ge_of_tendsto' hsub (fun m => le_trans (le_of_eq hK.symm) (hb m))

end Sanov

section Rot

theorem rot_step (k : Fin 4) (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : ∀ j, ∑ i, |M i j| = 1)
    (j : Fin 2) : ∑ i, |(rotMatrices k * M) i j| = 1 := by
  have h := hM j
  rw [Fin.sum_univ_two] at h ⊢
  fin_cases k <;> simp [rotMatrices, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem rot_cols {n : ℕ} : ∀ (ω : Fin n → Fin 4) (j : Fin 2),
    ∑ i, |(matProd rotMatrices ω) i j| = 1 := by
  induction n with
  | zero =>
    intro ω j
    simp only [matProd]
    fin_cases j <;> simp [Fin.sum_univ_two, Matrix.one_apply]
  | succ n ih =>
    intro ω j
    show ∑ i, |(rotMatrices (ω (Fin.last n)) * matProd rotMatrices (fun j => ω j.castSucc)) i j| = 1
    exact rot_step _ _ (ih (fun j => ω j.castSucc)) j

theorem rot_lyap (n : ℕ) : lyapExpected (by decide : 0 < 2)
    (fun (_ _ : Fin 4) => (1 / 4 : ℝ)) (fun (_ : Fin 4) => (1 / 4 : ℝ)) rotMatrices n = 0 := by
  unfold lyapExpected
  apply Finset.sum_eq_zero
  intro ω _
  have h1 : matL1Norm (by decide : 0 < 2) (matProd rotMatrices ω) = 1 :=
    le_antisymm (norm_le_of _ _ _ (fun j => (rot_cols ω j).le))
      (by have := col_le (by decide : 0 < 2) (matProd rotMatrices ω) 0
          rwa [rot_cols ω 0] at this)
  rw [h1, Real.log_one, mul_zero]

end Rot

section DiagRot

/-- Normal forms `diag(x, x⁻¹)` and `R * diag(x, x⁻¹)`. -/
noncomputable def form : Bool → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  | false, x => !![x, 0; 0, x⁻¹]
  | true, x => !![0, -x⁻¹; x, 0]

/-- Effect of one generator on (parity of the rotation, exponent). -/
def stp : Fin 3 → Bool × ℤ → Bool × ℤ
  | 0, (b, s) => (b, if b then s - 1 else s + 1)
  | 1, (b, s) => (b, if b then s + 1 else s - 1)
  | 2, (b, s) => (!b, s)

/-- State of a path. -/
def st : ∀ {n : ℕ}, (Fin n → Fin 3) → Bool × ℤ
  | 0, _ => (false, 0)
  | n + 1, ω => stp (ω (Fin.last n)) (st (fun j => ω j.castSucc))

theorem step_form (a : Fin 3) (p : Bool × ℤ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    diagRotMatrices a * form p.1 ((2 : ℝ) ^ p.2) =
      ε • form (stp a p).1 ((2 : ℝ) ^ (stp a p).2) := by
  obtain ⟨b, s⟩ := p
  have h2 : (2 : ℝ) ^ s ≠ 0 := zpow_ne_zero s two_ne_zero
  fin_cases a <;> cases b <;>
    first
    | (refine ⟨1, Or.inl rfl, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [stp, form, diagRotMatrices, Matrix.mul_apply, Fin.sum_univ_two,
           zpow_add_one₀, zpow_sub_one₀] <;> ring1)
    | (refine ⟨-1, Or.inr rfl, ?_⟩
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [stp, form, diagRotMatrices, Matrix.mul_apply, Fin.sum_univ_two,
           zpow_add_one₀, zpow_sub_one₀] <;> ring1)

theorem inv_form {n : ℕ} : ∀ ω : Fin n → Fin 3, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    matProd diagRotMatrices ω = ε • form (st ω).1 ((2 : ℝ) ^ (st ω).2) := by
  induction n with
  | zero =>
    intro ω
    refine ⟨1, Or.inl rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matProd, st, form]
  | succ n ih =>
    intro ω
    obtain ⟨ε, hε, h⟩ := ih (fun j => ω j.castSucc)
    obtain ⟨ε', hε', h'⟩ := step_form (ω (Fin.last n)) (st (fun j => ω j.castSucc))
    refine ⟨ε * ε', ?_, ?_⟩
    · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
    · show diagRotMatrices (ω (Fin.last n)) * matProd diagRotMatrices (fun j => ω j.castSucc) =
        (ε * ε') • form (stp (ω (Fin.last n)) (st (fun j => ω j.castSucc))).1
          ((2 : ℝ) ^ (stp (ω (Fin.last n)) (st (fun j => ω j.castSucc))).2)
      rw [h, Matrix.mul_smul, h', smul_smul]

theorem l1_two (hd : 0 < 2) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matL1Norm hd M = max (|M 0 0| + |M 1 0|) (|M 0 1| + |M 1 1|) := by
  apply le_antisymm
  · refine norm_le_of hd M _ (fun j => ?_)
    fin_cases j <;> simp [Fin.sum_univ_two]
  · apply max_le
    · have := col_le hd M 0
      rwa [Fin.sum_univ_two] at this
    · have := col_le hd M 1
      rwa [Fin.sum_univ_two] at this

theorem log_norm_form (hd : 0 < 2) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (b : Bool) (x : ℝ)
    (hx : 0 < x) : Real.log (matL1Norm hd (ε • form b x)) = |Real.log x| := by
  have hx' : 0 < x⁻¹ := inv_pos.2 hx
  have hmax : matL1Norm hd (ε • form b x) = max x x⁻¹ := by
    rw [l1_two]
    rcases hε with rfl | rfl <;> cases b <;>
      simp [form, abs_of_pos hx, abs_of_pos hx']
  rw [hmax]
  rcases le_total x x⁻¹ with h | h
  · rw [max_eq_right h, Real.log_inv]
    have h3 := Real.log_le_log hx h
    rw [Real.log_inv] at h3
    rw [abs_of_nonpos (by linarith)]
  · rw [max_eq_left h]
    have h3 := Real.log_le_log hx' h
    rw [Real.log_inv] at h3
    rw [abs_of_nonneg (by linarith)]

theorem log_norm_diag {n : ℕ} (ω : Fin n → Fin 3) :
    Real.log (matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω)) =
      |((st ω).2 : ℝ)| * Real.log 2 := by
  obtain ⟨ε, hε, h⟩ := inv_form ω
  rw [h, log_norm_form _ ε hε _ _ (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Real.log_zpow, abs_mul,
    abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

theorem st_snoc {n : ℕ} (ω' : Fin n → Fin 3) (a : Fin 3) :
    st (Fin.snoc (α := fun _ => Fin 3) ω' a) = stp a (st ω') := by
  simp only [st, Fin.snoc_last, Fin.snoc_castSucc]

theorem stp_sq (p : Bool × ℤ) :
    ∑ a : Fin 3, (((stp a p).2 : ℤ) : ℝ) ^ 2 = 3 * ((p.2 : ℤ) : ℝ) ^ 2 + 2 := by
  obtain ⟨b, s⟩ := p
  rw [Fin.sum_univ_three]
  cases b <;> simp [stp] <;> ring

theorem stat3 : IsStationaryMarkov (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
    (fun (_ : Fin 3) => (1 / 3 : ℝ)) := by
  have := stat_unif 3 (by norm_num)
  norm_num at this ⊢
  exact this

theorem mp3_snoc {n : ℕ} (ω' : Fin n → Fin 3) (a : Fin 3) :
    markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
        (Fin.snoc (α := fun _ => Fin 3) ω' a) =
      markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω' *
        (1 / 3) := by
  cases n with
  | zero => simp [markovProb]
  | succ n => exact mp_snoc ω' a

theorem es2 (n : ℕ) :
    ∑ ω : Fin n → Fin 3, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * (((st ω).2 : ℤ) : ℝ) ^ 2 = 2 * n / 3 := by
  induction n with
  | zero => simp [markovProb, st]
  | succ n ih =>
    rw [psum_snoc]
    have key : ∀ ω' : Fin n → Fin 3,
        ∑ a, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
            (Fin.snoc (α := fun _ => Fin 3) ω' a) *
          (((st (Fin.snoc (α := fun _ => Fin 3) ω' a)).2 : ℤ) : ℝ) ^ 2 =
        markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω' *
            (((st ω').2 : ℤ) : ℝ) ^ 2 +
          2 / 3 * markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
            (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω' := by
      intro ω'
      simp only [mp3_snoc, st_snoc]
      rw [← Finset.mul_sum, stp_sq]
      ring
    rw [Finset.sum_congr rfl (fun ω' _ => key ω'), Finset.sum_add_distrib, ih,
      ← Finset.mul_sum, mp_total stat3]
    push_cast
    ring

theorem diag_lyap (n : ℕ) :
    lyapExpected (by decide : 0 < 2) (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
        (fun (_ : Fin 3) => (1 / 3 : ℝ)) diagRotMatrices n =
      Real.log 2 * ∑ ω : Fin n → Fin 3, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
        (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * |(((st ω).2 : ℤ) : ℝ)| := by
  unfold lyapExpected
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [log_norm_diag ω]
  ring

theorem abs_bound (n : ℕ) (K : ℝ) (hK : 0 < K) :
    2 * K * ∑ ω : Fin n → Fin 3, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
        (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * |(((st ω).2 : ℤ) : ℝ)| ≤ 2 * n / 3 + K ^ 2 := by
  rw [Finset.mul_sum, ← es2 n]
  have htot := mp_total stat3 n
  calc ∑ ω : Fin n → Fin 3, 2 * K * (markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
          (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * |(((st ω).2 : ℤ) : ℝ)|)
      ≤ ∑ ω : Fin n → Fin 3, (markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
          (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * (((st ω).2 : ℤ) : ℝ) ^ 2 +
          K ^ 2 * markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
            (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω) := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        have hp := mp_nonneg stat3 ω
        have hq : 2 * K * |(((st ω).2 : ℤ) : ℝ)| ≤ (((st ω).2 : ℤ) : ℝ) ^ 2 + K ^ 2 := by
          nlinarith [sq_nonneg (|(((st ω).2 : ℤ) : ℝ)| - K), sq_abs (((st ω).2 : ℤ) : ℝ)]
        nlinarith [mul_le_mul_of_nonneg_left hq hp]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, htot, mul_one]

theorem diag_tendsto : Tendsto (fun n : ℕ => lyapExpected (by decide : 0 < 2)
    (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) (fun (_ : Fin 3) => (1 / 3 : ℝ))
    diagRotMatrices (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnn : ∀ n : ℕ, 0 ≤ ∑ ω : Fin n → Fin 3, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * |(((st ω).2 : ℤ) : ℝ)| := fun n =>
    Finset.sum_nonneg (fun ω _ => mul_nonneg (mp_nonneg stat3 ω) (abs_nonneg _))
  refine tendsto_order.2 ⟨fun a ha => Filter.Eventually.of_forall (fun n => ?_), fun ε hε => ?_⟩
  · simp only [diag_lyap]
    exact lt_of_lt_of_le ha (div_nonneg (mul_nonneg hl2.le (hnn _)) (by positivity))
  · set δ := ε / Real.log 2 with hδdef
    have hδ : 0 < δ := div_pos hε hl2
    have hδε : Real.log 2 * δ = ε := by rw [hδdef]; field_simp [hl2.ne']
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (3 * δ ^ 2))
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [diag_lyap]
    set a := ∑ ω : Fin (n + 1) → Fin 3, markovProb (fun (_ _ : Fin 3) => (1 / 3 : ℝ))
      (fun (_ : Fin 3) => (1 / 3 : ℝ)) ω * |(((st ω).2 : ℤ) : ℝ)| with ha_def
    have ht : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 2 < 3 * δ ^ 2 * ((n : ℝ) + 1) := by
      have h4 : 2 / (3 * δ ^ 2) < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h4
      linarith
    have hK := abs_bound (n + 1) (δ * ((n : ℝ) + 1)) (by positivity)
    rw [← ha_def] at hK
    push_cast at hK
    have ha : a < δ * ((n : ℝ) + 1) := by
      by_contra hcon
      push_neg at hcon
      have h5 : 2 * (δ * ((n : ℝ) + 1)) * (δ * ((n : ℝ) + 1)) ≤
          2 * (δ * ((n : ℝ) + 1)) * a := mul_le_mul_of_nonneg_left hcon (by positivity)
      nlinarith [mul_lt_mul_of_pos_right h3 ht]
    push_cast
    rw [div_lt_iff₀ ht]
    calc Real.log 2 * a < Real.log 2 * (δ * ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left ha hl2
      _ = ε * ((n : ℝ) + 1) := by rw [← hδε]; ring

theorem st_const (n : ℕ) : st (fun _ : Fin n => (0 : Fin 3)) = (false, (n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show stp 0 (st (fun _ : Fin n => (0 : Fin 3))) = _
    rw [ih]
    simp [stp]

theorem diag_unbounded (B : ℝ) : ∃ (n : ℕ) (ω : Fin n → Fin 3),
    B < matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices ω) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (B / Real.log 2)
  refine ⟨n, fun _ => 0, ?_⟩
  have hlog : Real.log (matL1Norm (by decide : 0 < 2)
      (matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)))) = (n : ℝ) * Real.log 2 := by
    rw [log_norm_diag, st_const]
    simp
  have hpos : 0 < matL1Norm (by decide : 0 < 2) (matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3))) :=
    lt_of_lt_of_le one_pos (one_le_l1 _ _ (det_matProd diagRotMatrices (fun i => by
      fin_cases i <;> simp [diagRotMatrices, Matrix.det_fin_two_of] <;> norm_num) _))
  have he := Real.add_one_le_exp (Real.log (matL1Norm (by decide : 0 < 2)
    (matProd diagRotMatrices (fun _ : Fin n => (0 : Fin 3)))))
  rw [Real.exp_log hpos, hlog] at he
  rw [div_lt_iff₀ hl2] at hn
  linarith

theorem diag_no_eig : ¬ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
    ∀ i : Fin 3, ∃ c : ℝ, Matrix.mulVec (diagRotMatrices i) v = c • v := by
  rintro ⟨v, hv, h⟩
  obtain ⟨c, hc⟩ := h 2
  have h0 : -v 1 = c * v 0 := by
    have := congrFun hc 0
    simp [diagRotMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  have h1 : v 0 = c * v 1 := by
    have := congrFun hc 1
    simp [diagRotMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  have hz : v 0 * (1 + c ^ 2) = 0 := by linear_combination h1 - c * h0
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact h
    · exfalso
      nlinarith [sq_nonneg c]
  have hv1 : v 1 = 0 := by
    rw [hv0, mul_zero] at h0
    linarith
  apply hv
  funext k
  fin_cases k
  · exact hv0
  · exact hv1

end DiagRot

end OMA.S_mo_178876.Proof

theorem OMA.solution : type_of% @OMA.S_mo_178876.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ d hd P π A hS hdet
    exact OMA.S_mo_178876.Proof.fekete hd P π A hS hdet
  · intro ι _ d hd P π A C c hS _ hne hC hc hexp n
    exact OMA.S_mo_178876.Proof.part2a hd P π A C c hS hne hC hc hexp n
  · intro ι _ d hd P π A C c₂ hS _ hne hC hc hexp m
    exact OMA.S_mo_178876.Proof.part2b hd P π A C c₂ hS hne hC hc hexp m
  · have hdet : ∀ i, (OMA.S_mo_178876.sanovMatrices i).det = 1 := by
      intro i
      fin_cases i <;> simp [OMA.S_mo_178876.sanovMatrices, Matrix.det_fin_two_of]
    have hS : OMA.S_mo_178876.IsStationaryMarkov (fun (_ _ : Fin 2) => (1 / 2 : ℝ))
        (fun (_ : Fin 2) => (1 / 2 : ℝ)) := by
      have := OMA.S_mo_178876.Proof.stat_unif 2 (by norm_num)
      norm_num at this ⊢
      exact this
    obtain ⟨L, _, hT, _⟩ := OMA.S_mo_178876.Proof.fekete (by decide : 0 < 2) _ _ _ hS hdet
    have hL := OMA.S_mo_178876.Proof.sanov_part L hT
    exact ⟨L, hL, lt_of_lt_of_le (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith) hL,
      hdet, hS, hT⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [OMA.S_mo_178876.rotMatrices, Matrix.det_fin_two_of]
    · have := OMA.S_mo_178876.Proof.stat_unif 4 (by norm_num)
      norm_num at this ⊢
      exact this
    · simp only [OMA.S_mo_178876.Proof.rot_lyap, zero_div]
      exact tendsto_const_nhds
  · refine ⟨?_, ?_, ?_, OMA.S_mo_178876.Proof.diag_no_eig, OMA.S_mo_178876.Proof.diag_tendsto⟩
    · intro i
      fin_cases i <;> simp [OMA.S_mo_178876.diagRotMatrices, Matrix.det_fin_two_of] <;> norm_num
    · exact OMA.S_mo_178876.Proof.stat3
    · exact OMA.S_mo_178876.Proof.diag_unbounded
