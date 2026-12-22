import OMAStatements.S_mo_177921
import Mathlib

namespace P177921

open OMA.S_mo_177921

def g (d : ℤ) : ℚ := if 0 ≤ d then (-1 : ℚ) ^ d.toNat * ((d.toNat : ℚ) + 1) else 0

def Ef (n k j : ℕ) : ℚ :=
  if n ≤ k + j then (-1 : ℚ) ^ (k + j - n) * ((k + j - n + 1 : ℕ) : ℚ) else 0

def wf (k : ℕ) : ℚ := (-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ)

def Bf (n i k : ℕ) : ℚ :=
  if i + k + 1 = n then 2 else if i + k + 2 = n ∨ i + k = n then 1 else 0

def Mf (n k j : ℕ) : ℚ :=
  Ef n k j + wf k * wf j / ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))

def Qf (n j : ℕ) : ℚ := wf j / ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))

lemma g_nat (m : ℕ) : g (m : ℤ) = (-1 : ℚ) ^ m * ((m : ℚ) + 1) := by
  unfold g
  rw [if_pos (show (0 : ℤ) ≤ (m : ℤ) by omega), show (m : ℤ).toNat = m by omega]

lemma g_of (d : ℤ) (m : ℕ) (h : d = m) : g d = (-1 : ℚ) ^ m * ((m : ℚ) + 1) := by
  rw [h, g_nat]

lemma g_neg (d : ℤ) (h : d < 0) : g d = 0 := by
  unfold g
  rw [if_neg (show ¬ (0 : ℤ) ≤ d by omega)]

lemma hg (d : ℤ) : 2 * g d + g (d - 1) + g (d + 1) = if d = -1 then 1 else 0 := by
  by_cases h1 : d < -1
  · rw [if_neg (show ¬ d = -1 by omega), g_neg d (by omega), g_neg (d - 1) (by omega),
      g_neg (d + 1) (by omega)]
    ring
  by_cases h2 : d = -1
  · rw [if_pos h2, g_neg d (by omega), g_neg (d - 1) (by omega), g_of (d + 1) 0 (by omega)]
    norm_num
  by_cases h3 : d = 0
  · rw [if_neg h2, g_of d 0 (by omega), g_neg (d - 1) (by omega), g_of (d + 1) 1 (by omega)]
    norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℕ, d = m + 1 := ⟨(d - 1).toNat, by omega⟩
  rw [if_neg h2, g_of d (m + 1) (by omega), g_of (d - 1) m (by omega),
    g_of (d + 1) (m + 2) (by omega)]
  push_cast
  ring

lemma Ef_g (n k j : ℕ) : Ef n k j = g ((k : ℤ) + j - n) := by
  by_cases h : n ≤ k + j
  · unfold Ef
    rw [if_pos h, g_of ((k : ℤ) + j - n) (k + j - n) (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
  · unfold Ef
    rw [if_neg h, g_neg ((k : ℤ) + j - n) (by omega)]

lemma wf_eq (k : ℕ) : wf k = (-1 : ℚ) ^ k * ((k : ℚ) + 1) := by
  unfold wf
  simp only [Nat.cast_add, Nat.cast_one]

lemma wf_g (k : ℕ) : wf k = g k := by
  rw [wf_eq, g_nat]

lemma Mf_eq (n k j : ℕ) : Mf n k j = Ef n k j + wf k * Qf n j := by
  unfold Mf Qf
  ring

lemma Mf_g (n k j : ℕ) (d e : ℤ) (hd : (k : ℤ) + j - n = d) (he : (k : ℤ) = e) :
    Mf n k j = g d + g e * Qf n j := by
  rw [Mf_eq, Ef_g, wf_g, hd, he]

lemma hqf (n j : ℕ) : Qf n j * g n = - g j := by
  rw [← wf_g n, ← wf_g j]
  unfold Qf
  have hs : (-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ) = - wf n := by
    unfold wf
    ring
  have hw : wf n ≠ 0 := by
    rw [wf_eq]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  rw [hs, div_neg, neg_mul, div_mul_cancel₀ (wf j) hw]

lemma sumS (n a b : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range n, (if k + a = b then f k else 0) =
      if a ≤ b ∧ b - a < n then f (b - a) else 0 := by
  by_cases h : a ≤ b ∧ b - a < n
  · rw [if_pos h, Finset.sum_eq_single (b - a)]
    · rw [if_pos (show b - a + a = b by omega)]
    · intro k _ hk
      rw [if_neg (show ¬ (k + a = b) by omega)]
    · intro hk
      exact absurd (Finset.mem_range.2 h.2) hk
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg (show ¬ (k + a = b) by omega)]

lemma Bdec (n i k : ℕ) (X : ℚ) (hi : i < n) (hk : k < n) :
    Bf n i k * X = (if k + (i + 1) = n then 2 * X else 0) +
      (if k + (i + 2) = n then X else 0) + (if k + i = n then X else 0) := by
  unfold Bf
  split_ifs <;> first | (exfalso; omega) | ring

lemma keyN (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (if i + 1 ≤ n ∧ n - (i + 1) < n then 2 * Mf n (n - (i + 1)) j else 0) +
    (if i + 2 ≤ n ∧ n - (i + 2) < n then Mf n (n - (i + 2)) j else 0) +
    (if i ≤ n ∧ n - i < n then Mf n (n - i) j else 0) = if i = j then 1 else 0 := by
  have hq0 := hqf n j
  have T1 : (if i + 1 ≤ n ∧ n - (i + 1) < n then 2 * Mf n (n - (i + 1)) j else 0) =
      2 * (g ((j : ℤ) - i - 1) + g ((n : ℤ) - i - 1) * Qf n j) := by
    rw [if_pos (show i + 1 ≤ n ∧ n - (i + 1) < n by omega),
      Mf_g n (n - (i + 1)) j ((j : ℤ) - i - 1) ((n : ℤ) - i - 1) (by omega) (by omega)]
  have T2 : (if i + 2 ≤ n ∧ n - (i + 2) < n then Mf n (n - (i + 2)) j else 0) =
      g ((j : ℤ) - i - 1 - 1) + g ((n : ℤ) - i - 1 - 1) * Qf n j := by
    by_cases h2 : i + 2 ≤ n ∧ n - (i + 2) < n
    · rw [if_pos h2]
      exact Mf_g _ _ _ _ _ (by omega) (by omega)
    · rw [if_neg h2, g_neg ((j : ℤ) - i - 1 - 1) (by omega),
        g_neg ((n : ℤ) - i - 1 - 1) (by omega)]
      ring
  have T3 : (if i ≤ n ∧ n - i < n then Mf n (n - i) j else 0) =
      g ((j : ℤ) - i - 1 + 1) + g ((n : ℤ) - i - 1 + 1) * Qf n j := by
    by_cases h3 : i ≤ n ∧ n - i < n
    · rw [if_pos h3]
      exact Mf_g _ _ _ _ _ (by omega) (by omega)
    · have e1 : (j : ℤ) - i - 1 + 1 = (j : ℤ) := by omega
      have e2 : (n : ℤ) - i - 1 + 1 = (n : ℤ) := by omega
      rw [if_neg h3, e1, e2]
      linear_combination (-1 : ℚ) * hq0
  rw [T1, T2, T3]
  have hD := hg ((j : ℤ) - i - 1)
  have hA := hg ((n : ℤ) - i - 1)
  rw [if_neg (show ¬ ((n : ℤ) - i - 1 = -1) by omega)] at hA
  by_cases hij : i = j
  · rw [if_pos hij]
    rw [if_pos (show (j : ℤ) - i - 1 = -1 by omega)] at hD
    linear_combination hD + Qf n j * hA
  · rw [if_neg hij]
    rw [if_neg (show ¬ ((j : ℤ) - i - 1 = -1) by omega)] at hD
    linear_combination hD + Qf n j * hA

lemma BM (n : ℕ) (i j : Fin n) :
    (pluckerInvMatrix n * pluckerMatrix n) i j = (1 : Matrix (Fin n) (Fin n) ℚ) i j := by
  rw [Matrix.mul_apply, Matrix.one_apply]
  show ∑ k : Fin n, Bf n i.1 k.1 * Mf n k.1 j.1 = _
  have e : (∑ k : Fin n, Bf n i.1 k.1 * Mf n k.1 j.1) =
      ∑ k ∈ Finset.range n, Bf n i.1 k * Mf n k j.1 :=
    Fin.sum_univ_eq_sum_range (fun k => Bf n i.1 k * Mf n k j.1) n
  have e2 : ∑ k ∈ Finset.range n, Bf n i.1 k * Mf n k j.1 =
      ∑ k ∈ Finset.range n, ((if k + (i.1 + 1) = n then 2 * Mf n k j.1 else 0) +
        (if k + (i.1 + 2) = n then Mf n k j.1 else 0) + (if k + i.1 = n then Mf n k j.1 else 0)) :=
    Finset.sum_congr rfl (fun k hk => Bdec n i.1 k (Mf n k j.1) i.2 (Finset.mem_range.1 hk))
  rw [e, e2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sumS n (i.1 + 1) n (fun k => 2 * Mf n k j.1), sumS n (i.1 + 2) n (fun k => Mf n k j.1),
    sumS n i.1 n (fun k => Mf n k j.1), keyN n i.1 j.1 i.2 j.2]
  by_cases h : i = j
  · rw [if_pos h, if_pos (congrArg Fin.val h)]
  · rw [if_neg h, if_neg (fun h' => h (Fin.ext h'))]

lemma BMone (n : ℕ) : pluckerInvMatrix n * pluckerMatrix n = 1 := by
  ext i j
  exact BM n i j

lemma Mt (n : ℕ) : (pluckerMatrix n).transpose = pluckerMatrix n := by
  ext i j
  rw [Matrix.transpose_apply]
  show Mf n j.1 i.1 = Mf n i.1 j.1
  unfold Mf Ef
  rw [Nat.add_comm j.1 i.1]
  ring

lemma Bt (n : ℕ) : (pluckerInvMatrix n).transpose = pluckerInvMatrix n := by
  ext i j
  rw [Matrix.transpose_apply]
  show Bf n j.1 i.1 = Bf n i.1 j.1
  unfold Bf
  rw [Nat.add_comm j.1 i.1]

lemma MBone (n : ℕ) : pluckerMatrix n * pluckerInvMatrix n = 1 := by
  have h := congrArg Matrix.transpose (BMone n)
  rw [Matrix.transpose_mul, Mt, Bt, Matrix.transpose_one] at h
  exact h

lemma Brev (n : ℕ) :
    (pluckerInvMatrix n).submatrix Fin.revPerm Fin.revPerm = pluckerInvMatrix n := by
  ext i j
  show Bf n (Fin.rev i).1 (Fin.rev j).1 = Bf n i.1 j.1
  rw [Fin.val_rev, Fin.val_rev]
  have := i.2
  have := j.2
  unfold Bf
  split_ifs <;> first | rfl | (exfalso; omega)

lemma Mrev (n : ℕ) :
    (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm = pluckerMatrix n := by
  have h1 : (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm * pluckerInvMatrix n = 1 := by
    conv_lhs => rw [← Brev n]
    rw [Matrix.submatrix_mul_equiv, MBone, Matrix.submatrix_one_equiv]
  calc (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm
      = (pluckerMatrix n).submatrix Fin.revPerm Fin.revPerm *
          (pluckerInvMatrix n * pluckerMatrix n) := by rw [BMone, Matrix.mul_one]
    _ = pluckerMatrix n := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

lemma Mrev_apply (n : ℕ) (i j : Fin n) :
    pluckerMatrix n (Fin.rev i) (Fin.rev j) = pluckerMatrix n i j :=
  congrFun (congrFun (Mrev n) i) j

lemma pp_eq (n : ℕ) (c d : Fin n → ℚ) :
    pluckerPairing n c d = ∑ i, ∑ j, c i * pluckerMatrix n i j * d j := by
  unfold pluckerPairing cotangentPairing zeroSectionPairing
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show _ = c i * (cotangentEntry n i j + zeroSectionWeight n i * zeroSectionWeight n j /
    ((-1 : ℚ) ^ (n + 1) * ((n + 1 : ℕ) : ℚ))) * d j
  ring

lemma gkz_rev (n : ℕ) (c : Fin n → ℚ) : gkzDual n c = fun i => c (Fin.rev i) := by
  funext i
  unfold gkzDual
  congr 1
  apply Fin.ext
  show n - 1 - i.1 = (Fin.rev i).1
  rw [Fin.val_rev]
  omega

lemma sum_rev (n : ℕ) (f : Fin n → ℚ) : ∑ i, f i = ∑ i, f (Fin.rev i) :=
  (Equiv.sum_comp Fin.revPerm f).symm

lemma cot_std (n : ℕ) (c : Fin n → ℚ) (s : Fin n) :
    cotangentPairing n c (stdBasis n s) = ∑ i, c i * cotangentEntry n i s := by
  unfold cotangentPairing
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single s]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ s) h

lemma lin (n : ℕ) (f : Fin n → ℚ) (r : Fin n) : ∑ i, stdBasis n r i * f i = f r := by
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ r) h

lemma lin2 (n : ℕ) (f : Fin n → ℚ) (r : Fin n) : ∑ i, f i * stdBasis n r i = f r := by
  rw [Finset.sum_eq_single r]
  · simp [stdBasis]
  · intro j _ hj
    simp [stdBasis, hj]
  · intro h
    exact absurd (Finset.mem_univ r) h

lemma gkzH (n : ℕ) (h1 : n - 1 < n) (h0 : 0 < n) :
    gkzDual n (stdBasis n ⟨n - 1, h1⟩) = stdBasis n ⟨0, h0⟩ := by
  funext i
  have hi2 := i.2
  show (if (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨n - 1, h1⟩ then (1 : ℚ) else 0) =
    if i = ⟨0, h0⟩ then 1 else 0
  by_cases hi : i.1 = 0
  · rw [if_pos (Fin.ext (show n - 1 - i.1 = n - 1 by omega) :
        (⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨n - 1, h1⟩),
      if_pos (Fin.ext hi : i = ⟨0, h0⟩)]
  · rw [if_neg (show ¬ ((⟨n - 1 - i.1, by omega⟩ : Fin n) = ⟨n - 1, h1⟩) from fun h =>
        hi (by have h' : n - 1 - i.1 = n - 1 := congrArg Fin.val h; omega)),
      if_neg (show ¬ (i = ⟨0, h0⟩) from fun h => hi (congrArg Fin.val h))]

lemma coef (n i : ℕ) (hn : 2 ≤ n) :
    wf i + 2 * Ef n i (n - 1) + Ef n i (n - 2) = if i = 0 then 1 else 0 := by
  rw [wf_g, Ef_g, Ef_g, show (i : ℤ) + ((n - 1 : ℕ) : ℤ) - n = (i : ℤ) - 1 by omega,
    show (i : ℤ) + ((n - 2 : ℕ) : ℤ) - n = (i : ℤ) - 1 - 1 by omega]
  have h := hg ((i : ℤ) - 1)
  rw [show (i : ℤ) - 1 + 1 = (i : ℤ) by ring] at h
  by_cases hi : i = 0
  · rw [if_pos hi]
    rw [if_pos (show (i : ℤ) - 1 = -1 by omega)] at h
    linear_combination h
  · rw [if_neg hi]
    rw [if_neg (show ¬ ((i : ℤ) - 1 = -1) by omega)] at h
    linear_combination h

end P177921

open OMA.S_mo_177921 P177921 in
theorem OMA.solution : type_of% @OMA.S_mo_177921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    dsimp only
    rw [gkzH n (by omega) (by omega)]
    constructor
    · rw [cot_std, cot_std, lin, lin]
      have a1 : Ef n (n - 1) (n - 1) = (-1 : ℚ) ^ (n - 2) * (((n - 2 : ℕ) : ℚ) + 1) := by
        rw [Ef_g]
        exact g_of _ _ (by omega)
      have a0 : Ef n 0 0 = 0 := by
        rw [Ef_g]
        exact g_neg _ (by omega)
      show Ef n (n - 1) (n - 1) ≠ Ef n 0 0
      rw [a1, a0]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
    · unfold zeroSectionPairing
      rw [lin2, lin2]
      show wf (n - 1) ≠ wf 0
      rw [wf_eq, wf_eq, pow_zero]
      have hc : ((n - 1 : ℕ) : ℚ) ≥ 1 := by exact_mod_cast (show 1 ≤ n - 1 by omega)
      have h0 : ((0 : ℕ) : ℚ) = 0 := Nat.cast_zero
      intro heq
      rcases neg_one_pow_eq_or ℚ (n - 1) with h | h
      · rw [h] at heq
        linarith
      · rw [h] at heq
        linarith
  · intro n c d _
    rw [pp_eq, pp_eq, gkz_rev, gkz_rev]
    symm
    calc ∑ i, ∑ j, c (Fin.rev i) * pluckerMatrix n i j * d (Fin.rev j)
        = ∑ i, ∑ j, c (Fin.rev (Fin.rev i)) * pluckerMatrix n (Fin.rev i) j * d (Fin.rev j) :=
          sum_rev n (fun i => ∑ j, c (Fin.rev i) * pluckerMatrix n i j * d (Fin.rev j))
      _ = ∑ i, ∑ j, c (Fin.rev (Fin.rev i)) * pluckerMatrix n (Fin.rev i) (Fin.rev j) *
            d (Fin.rev (Fin.rev j)) :=
          Finset.sum_congr rfl (fun i _ => sum_rev n
            (fun j => c (Fin.rev (Fin.rev i)) * pluckerMatrix n (Fin.rev i) j * d (Fin.rev j)))
      _ = ∑ i, ∑ j, c i * pluckerMatrix n i j * d j := by
          simp only [Fin.rev_rev, Mrev_apply]
  · intro n _
    exact ⟨BMone n, MBone n⟩
  · intro n hn c
    rw [cot_std, cot_std]
    unfold zeroSectionPairing
    have hsum : ∀ i : Fin n, zeroSectionWeight n i * c i +
        2 * (c i * cotangentEntry n i ⟨n - 1, by omega⟩) +
        c i * cotangentEntry n i ⟨n - 2, by omega⟩ = if i = ⟨0, by omega⟩ then c i else 0 := by
      intro i
      have := coef n i.1 hn
      show wf i.1 * c i + 2 * (c i * Ef n i.1 (n - 1)) + c i * Ef n i.1 (n - 2) = _
      by_cases h : i = ⟨0, by omega⟩
      · rw [if_pos h]
        rw [if_pos (congrArg Fin.val h)] at this
        linear_combination c i * this
      · rw [if_neg h]
        rw [if_neg (fun h' => h (Fin.ext h'))] at this
        linear_combination c i * this
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _)]
  · intro c d δ κ h1 h2
    unfold zeroSectionPairing at h2
    rw [Fin.sum_univ_two] at h2
    have hw0 : zeroSectionWeight 2 0 = 1 := by
      unfold zeroSectionWeight
      norm_num
    have hw1 : zeroSectionWeight 2 1 = -2 := by
      unfold zeroSectionWeight
      norm_num
    rw [hw0, hw1] at h2
    have h1' : c 1 = d := h1
    show c 0 = _
    rw [h1'] at h2
    linear_combination h2
