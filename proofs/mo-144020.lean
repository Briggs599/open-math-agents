import OMAStatements.S_mo_144020
import Mathlib

namespace OMA.S_mo_144020.Pf
open OMA.S_mo_144020

section S
variable {c : ℕ}

theorem sg_ins (i j : Fin c) (s : Finset (Fin c)) (hj : j ∉ s) :
    koszulSign i (insert j s) = (if j < i then -1 else 1) * koszulSign i s := by
  unfold koszulSign
  by_cases h : j < i
  · have hn : j ∉ s.filter (· < i) := by simp [hj]
    simp only [Finset.filter_insert, h, if_true]
    rw [Finset.card_insert_of_notMem hn, pow_succ]; ring
  · simp only [Finset.filter_insert, h, if_false]; ring

theorem sg_ers (i j : Fin c) (s : Finset (Fin c)) (hj : j ∈ s) :
    koszulSign i (s.erase j) = (if j < i then -1 else 1) * koszulSign i s := by
  have h := sg_ins i j (s.erase j) (Finset.notMem_erase j s)
  rw [Finset.insert_erase hj] at h
  rw [h]; split_ifs <;> ring

theorem sg_sq (i : Fin c) (s : Finset (Fin c)) : koszulSign i s * koszulSign i s = 1 := by
  unfold koszulSign; rw [← mul_pow]; norm_num

theorem sg_sm {M : Type*} [AddCommGroup M] (i : Fin c) (s : Finset (Fin c)) (m : M) :
    koszulSign i s • koszulSign i s • m = m := by rw [smul_smul, sg_sq, one_smul]

theorem sg_anti (i j : Fin c) (h : i ≠ j) (a b : ℤ) :
    a * ((if i < j then -1 else 1) * b) = -(b * ((if j < i then -1 else 1) * a)) := by
  rcases lt_trichotomy i j with h' | h' | h'
  · rw [if_pos h', if_neg (lt_asymm h')]; ring
  · exact absurd h' h
  · rw [if_neg (lt_asymm h'), if_pos h']; ring

variable {M : Type*} [AddCommGroup M]

theorem cc0 (i : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr i ω) s = 0 := by
  simp only [koszulContr]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
  · rw [if_neg hi, if_pos (Finset.mem_insert_self i s), smul_zero]

theorem cc1 (i j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulContr j ω) s = -koszulContr j (koszulContr i ω) s := by
  by_cases hij : i = j
  · subst hij; rw [cc0, neg_zero]
  simp only [koszulContr]
  by_cases hi : i ∈ s
  · have : i ∈ insert j s := Finset.mem_insert_of_mem hi
    simp [hi, this]
  by_cases hj : j ∈ s
  · have : j ∈ insert i s := Finset.mem_insert_of_mem hj
    simp [hj, this]
  have h1 : i ∉ insert j s := by simp [hi, hij]
  have h2 : j ∉ insert i s := by simp [hj, Ne.symm hij]
  rw [if_neg hi, if_neg hj, if_neg h1, if_neg h2, smul_smul, smul_smul, sg_ins j i s hi,
    sg_ins i j s hj, Finset.insert_comm i j s, ← neg_smul, sg_anti i j hij]

theorem cw (i k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge k ω) s + koszulWedge k (koszulContr i ω) s =
      if i = k then ω s else 0 := by
  simp only [koszulContr, koszulWedge]
  by_cases hik : i = k
  · subst hik
    by_cases hi : i ∈ s
    · rw [if_pos hi, if_pos hi, if_neg (Finset.notMem_erase i s), Finset.insert_erase hi,
        sg_ers i i s hi, if_neg (lt_irrefl i), one_mul, sg_sm, zero_add, if_pos rfl]
    · rw [if_neg hi, if_neg hi, if_pos (Finset.mem_insert_self i s), Finset.erase_insert hi,
        sg_ins i i s hi, if_neg (lt_irrefl i), one_mul, sg_sm, add_zero, if_pos rfl]
  · rw [if_neg hik]
    by_cases hi : i ∈ s
    · have : i ∈ s.erase k := Finset.mem_erase.2 ⟨hik, hi⟩
      simp [hi, this]
    · by_cases hk : k ∈ s
      · have h1 : k ∈ insert i s := Finset.mem_insert_of_mem hk
        have h2 : i ∉ s.erase k := fun h => hi (Finset.mem_of_mem_erase h)
        rw [if_neg hi, if_pos h1, if_pos hk, if_neg h2, Finset.erase_insert_of_ne hik,
          sg_ins k i s hi, sg_ers i k s hk, smul_smul, smul_smul, ← add_smul]
        rw [show koszulSign i s * ((if i < k then -1 else 1) * koszulSign k s) +
          koszulSign k s * ((if k < i then -1 else 1) * koszulSign i s) = 0 by
            rw [sg_anti i k hik]; ring, zero_smul]
      · have h1 : k ∉ insert i s := by simp [hk, Ne.symm hik]
        simp [hi, hk, h1]

theorem cw' (i k : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (koszulWedge k ω) s =
      (if i = k then ω s else 0) - koszulWedge k (koszulContr i ω) s := by
  rw [← cw]; abel

theorem c_sum {ι : Type*} (i : Fin c) (u : Finset ι) (g : ι → KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun t => ∑ j ∈ u, g j t) s = ∑ j ∈ u, koszulContr i (g j) s := by
  simp only [koszulContr]
  by_cases h : i ∈ s <;> simp [h, Finset.smul_sum]

theorem w_sum {ι : Type*} (k : Fin c) (u : Finset ι) (g : ι → KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge k (fun t => ∑ j ∈ u, g j t) s = ∑ j ∈ u, koszulWedge k (g j) s := by
  simp only [koszulWedge]
  by_cases h : k ∈ s <;> simp [h, Finset.smul_sum]

theorem c_add (i : Fin c) (f g : KoszulChain c M) (s : Finset (Fin c)) :
    koszulContr i (fun t => f t + g t) s = koszulContr i f s + koszulContr i g s := by
  simp only [koszulContr]
  by_cases h : i ∈ s <;> simp [h, smul_add]

theorem w_neg (k : Fin c) (f : KoszulChain c M) (s : Finset (Fin c)) :
    koszulWedge k (fun t => -f t) s = -koszulWedge k f s := by
  simp only [koszulWedge]
  by_cases h : k ∈ s <;> simp [h, smul_neg]

theorem c_smul {D : Type*} [Ring D] [Module D M] (i : Fin c) (r : D) (ω : KoszulChain c M)
    (s : Finset (Fin c)) : koszulContr i (fun t => r • ω t) s = r • koszulContr i ω s := by
  simp only [koszulContr]
  by_cases h : i ∈ s
  · rw [if_pos h, if_pos h, smul_zero]
  · rw [if_neg h, if_neg h]; exact smul_comm _ _ _

theorem w_smul {D : Type*} [Ring D] [Module D M] (k : Fin c) (r : D) (ω : KoszulChain c M)
    (s : Finset (Fin c)) : koszulWedge k (fun t => r • ω t) s = r • koszulWedge k ω s := by
  simp only [koszulWedge]
  by_cases h : k ∈ s
  · rw [if_pos h, if_pos h]; exact smul_comm _ _ _
  · rw [if_neg h, if_neg h, smul_zero]

variable {D : Type*} [Ring D] [Module D M]

theorem dU (x : Fin c → D) (ω : KoszulChain c M) :
    koszulDiff x ω = fun t => ∑ i, x i • koszulContr i ω t := rfl
theorem LU (θ : D) (A : Fin c → Fin c → D) (ω : KoszulChain c M) :
    koszulLieLift θ A ω = fun t => θ • ω t + ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j ω) t :=
  rfl
theorem NU (ξ : Fin c → D) (ω : KoszulChain c M) :
    koszulNullHomotopy ξ ω = fun t => ∑ k, koszulWedge k (fun u => ξ k • ω u) t := rfl
theorem MU (f : D) (ω : KoszulChain c M) : koszulMap (fun m => f • m) ω = fun t => f • ω t := rfl

theorem c_d (x : Fin c → D) (i : Fin c) (ω : KoszulChain c M) :
    koszulContr i (koszulDiff x ω) = fun t => ∑ j, x j • koszulContr i (koszulContr j ω) t := by
  funext t; rw [dU, c_sum]; simp only [c_smul]

theorem w_d (x : Fin c → D) (k : Fin c) (ω : KoszulChain c M) :
    koszulWedge k (koszulDiff x ω) = fun t => ∑ j, x j • koszulWedge k (koszulContr j ω) t := by
  funext t; rw [dU, w_sum]; simp only [w_smul]

theorem p1a (x : Fin c → D) (hx : ∀ i j, x i * x j = x j * x i) (ω : KoszulChain c M)
    (s : Finset (Fin c)) : koszulDiff x (koszulDiff x ω) s = 0 := by
  have e : koszulDiff x (koszulDiff x ω) s =
      ∑ i, ∑ j, (x i * x j) • koszulContr i (koszulContr j ω) s := by
    show ∑ i, x i • koszulContr i (koszulDiff x ω) s = _
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c_d, Finset.smul_sum, smul_smul]
  rw [e, ← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p hp heq => hp ?_)
    (fun p => Finset.mem_univ _) (fun p => Prod.swap_swap p)
  · obtain ⟨a, b⟩ := p
    show (x a * x b) • koszulContr a (koszulContr b ω) s +
      (x b * x a) • koszulContr b (koszulContr a ω) s = 0
    rw [cc1 b a, hx b a, smul_neg, add_neg_cancel]
  · obtain ⟨a, b⟩ := p
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rw [heq.2]
    show (x b * x b) • koszulContr b (koszulContr b ω) s = 0
    rw [cc0, smul_zero]

theorem p1h (x : Fin c → D) (q : ℕ) (ω : KoszulChain c M) (h : IsHomog (q + 1) ω) :
    IsHomog q (koszulDiff x ω) := by
  intro s hs
  simp only [koszulDiff]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [koszulContr]
  by_cases hi : i ∈ s
  · rw [if_pos hi, smul_zero]
  · rw [if_neg hi, h _ (by rw [Finset.card_insert_of_notMem hi]; omega), smul_zero, smul_zero]

theorem p1b (x : Fin c → D) (j : Fin c) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulWedge j ω) s + koszulWedge j (koszulDiff x ω) s = x j • ω s := by
  rw [w_d]
  simp only [koszulDiff]
  rw [← Finset.sum_add_distrib]
  simp only [← smul_add, cw]
  simp [smul_ite]

theorem p1c (θ : D) (A : Fin c → Fin c → D) (x : Fin c → D)
    (hθ : ∀ j, θ * x j - x j * θ = ∑ k, x k * A j k)
    (hA : ∀ i j k, x i * A j k = A j k * x i) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulLieLift θ A ω) s = koszulLieLift θ A (koszulDiff x ω) s := by
  have L1 : ∀ i, koszulContr i (koszulLieLift θ A ω) s = θ • koszulContr i ω s +
      ∑ j, ∑ k, A j k • ((if i = k then koszulContr j ω s else 0) -
        koszulWedge k (koszulContr i (koszulContr j ω)) s) := by
    intro i
    rw [LU, c_add, c_smul, c_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [c_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [c_smul, cw']
  have L2 : ∀ j k, koszulWedge k (koszulContr j (koszulDiff x ω)) s =
      -∑ i, x i • koszulWedge k (koszulContr i (koszulContr j ω)) s := by
    intro j k
    rw [c_d]
    have : (fun t => ∑ i, x i • koszulContr j (koszulContr i ω) t) =
        fun t => -∑ i, x i • koszulContr i (koszulContr j ω) t := by
      funext t; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cc1 j i, smul_neg]
    rw [this, w_neg, w_sum]
    simp only [w_smul]
  have hθ' : ∀ i, θ * x i = x i * θ + ∑ k, x k * A i k := fun i => by
    rw [← hθ i]; abel
  show ∑ i, x i • koszulContr i (koszulLieLift θ A ω) s = koszulLieLift θ A (koszulDiff x ω) s
  rw [show koszulLieLift θ A (koszulDiff x ω) s = θ • koszulDiff x ω s +
    ∑ j, ∑ k, A j k • koszulWedge k (koszulContr j (koszulDiff x ω)) s from rfl]
  simp only [L1, L2]
  simp only [koszulDiff]
  simp only [Finset.smul_sum, smul_add, smul_sub, smul_neg, smul_ite, smul_zero, smul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hθ', add_smul,
    Finset.sum_smul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ↓reduceIte]
  have T2 : ∑ i, ∑ j, (x i * A j i) • koszulContr j ω s =
      ∑ i, ∑ k, (x k * A i k) • koszulContr i ω s := Finset.sum_comm
  have T3 : ∑ i, ∑ j, ∑ k, (x i * A j k) • koszulWedge k (koszulContr i (koszulContr j ω)) s =
      ∑ j, ∑ k, ∑ i, (A j k * x i) • koszulWedge k (koszulContr i (koszulContr j ω)) s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hA]
  rw [T2, T3]
  abel

theorem p1L (θ f : D) (A : Fin c → Fin c → D) (hf : ∀ j k, A j k * f = f * A j k)
    (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulLieLift θ A (koszulMap (fun m => f • m) ω) s =
      f • koszulLieLift θ A ω s + (θ * f - f * θ) • ω s := by
  rw [MU]
  simp only [koszulLieLift]
  have : ∀ j k, A j k • koszulWedge k (koszulContr j (fun t => f • ω t)) s =
      f • (A j k • koszulWedge k (koszulContr j ω) s) := fun j k => by
    have e : koszulContr j (fun t => f • ω t) = fun t => f • koszulContr j ω t := by
      funext t; rw [c_smul]
    rw [e, w_smul, smul_smul, smul_smul, hf]
  simp only [this, ← Finset.smul_sum]
  rw [smul_add, sub_smul, smul_smul, smul_smul]
  abel

theorem p1S (θ f : D) (A : Fin c → Fin c → D) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulLieLift (f * θ) (fun j k => f * A j k) ω s = f • koszulLieLift θ A ω s := by
  simp only [koszulLieLift, smul_add, Finset.smul_sum, smul_smul]

theorem p1Lh (θ : D) (A : Fin c → Fin c → D) (q : ℕ) (ω : KoszulChain c M) (h : IsHomog q ω) :
    IsHomog q (koszulLieLift θ A ω) := by
  intro s hs
  simp only [koszulLieLift]
  rw [h s hs, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  simp only [koszulWedge, koszulContr]
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    by_cases hj : j ∈ s.erase k
    · rw [if_pos hj, smul_zero, smul_zero]
    · have hc : (insert j (s.erase k)).card = s.card := by
        rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hk]
        have := Finset.card_pos.2 ⟨k, hk⟩; omega
      rw [if_neg hj, h _ (by rw [hc]; exact hs), smul_zero, smul_zero, smul_zero]
  · rw [if_neg hk, smul_zero]

theorem p1d (x : Fin c → D) (ξ : Fin c → D) (B : Fin c → Fin c → D)
    (hB : ∀ j k, ξ k * x j - x j * ξ k = B j k) (ω : KoszulChain c M) (s : Finset (Fin c)) :
    koszulDiff x (koszulNullHomotopy ξ ω) s + koszulNullHomotopy ξ (koszulDiff x ω) s =
      koszulLieLift (∑ k, x k * ξ k) B ω s := by
  have e1 : ∀ i, koszulContr i (koszulNullHomotopy ξ ω) s =
      ∑ k, ((if i = k then ξ k • ω s else 0) - ξ k • koszulWedge k (koszulContr i ω) s) := by
    intro i
    rw [NU, c_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cw']
    have e : koszulContr i (fun t => ξ k • ω t) = fun t => ξ k • koszulContr i ω t := by
      funext t; rw [c_smul]
    rw [e, w_smul]
  have e2 : koszulNullHomotopy ξ (koszulDiff x ω) s =
      ∑ k, ∑ i, (ξ k * x i) • koszulWedge k (koszulContr i ω) s := by
    show ∑ k, koszulWedge k (fun u => ξ k • koszulDiff x ω u) s = _
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (fun u => ξ k • koszulDiff x ω u) = koszulDiff (fun i => ξ k * x i) ω := by
      funext t
      show ξ k • koszulDiff x ω t = koszulDiff (fun i => ξ k * x i) ω t
      simp only [koszulDiff, Finset.smul_sum, smul_smul]
    rw [e, w_d]
  have hB' : ∀ i k, ξ k * x i = x i * ξ k + B i k := fun i k => by rw [← hB]; abel
  rw [e2]
  show ∑ i, x i • koszulContr i (koszulNullHomotopy ξ ω) s + _ = _
  simp only [e1, koszulLieLift, hB', add_smul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_sub, smul_ite, smul_zero, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ↓reduceIte, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun i k => (x i * ξ k) • koszulWedge k (koszulContr i ω) s),
    Finset.sum_comm (f := fun i k => B i k • koszulWedge k (koszulContr i ω) s)]
  abel
end S

section T
theorem p2d1 {c : ℕ} {DY DX : Type} [Ring DY] [Ring DX] (ι : DY →+* DX) (x : Fin c → DX)
    (hq : ∀ (q : DY) (j : Fin c), ι q * x j = x j * ι q) (q : DY) (r : DX)
    (ω : KoszulChain c DX) (s : Finset (Fin c)) :
    koszulDiff x (koszulMap (fun p => ι q * p * r) ω) s = ι q * koszulDiff x ω s * r := by
  simp only [koszulDiff, koszulContr, koszulMap, smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp [h]
  · rw [if_neg h, if_neg h, zsmul_eq_mul, zsmul_eq_mul]
    have h1 : ((koszulSign i s : ℤ) : DX) * ι q = ι q * (koszulSign i s : DX) :=
      (Int.cast_commute _ _).eq
    have h2 := hq q i
    calc x i * ((koszulSign i s : DX) * (ι q * ω (insert i s) * r))
        = x i * ((koszulSign i s : DX) * ι q) * ω (insert i s) * r := by simp only [mul_assoc]
      _ = x i * (ι q * (koszulSign i s : DX)) * ω (insert i s) * r := by rw [h1]
      _ = (x i * ι q) * (koszulSign i s : DX) * ω (insert i s) * r := by simp only [mul_assoc]
      _ = (ι q * x i) * (koszulSign i s : DX) * ω (insert i s) * r := by rw [h2]
      _ = ι q * (x i * ((koszulSign i s : DX) * ω (insert i s))) * r := by simp only [mul_assoc]

theorem p2d2 {c : ℕ} {DY DX M : Type} [Ring DY] [Ring DX] [AddCommGroup M] [Module DX M]
    (ι : DY →+* DX) (x : Fin c → DX) (q : DY) (r : DX) (ω : KoszulChain c DX) (m : M)
    (s : Finset (Fin c)) :
    koszulMap (fun p => p • m) (koszulMap (fun p => p * r) ω) s =
        koszulMap (fun p => p • (r • m)) ω s ∧
      koszulMap (fun p => p • m) (koszulMap (fun p => ι q * p) ω) s =
        ι q • koszulMap (fun p => p • m) ω s ∧
      koszulDiff x (koszulMap (fun p => p • m) ω) s =
        koszulMap (fun p => p • m) (koszulDiff x ω) s := by
  refine ⟨mul_smul _ _ _, mul_smul _ _ _, ?_⟩
  simp only [koszulDiff, koszulMap, koszulContr]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp [h]
  · rw [if_neg h, if_neg h, smul_eq_mul, mul_smul, smul_assoc]

theorem ks1 (s : Finset (Fin 1)) : koszulSign (0 : Fin 1) s = 1 := by
  unfold koszulSign
  rw [Finset.filter_false_of_mem (fun x _ => Fin.not_lt_zero x)]; simp

theorem f1 (s : Finset (Fin 1)) : s = ∅ ∨ s = {0} := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl h
  · right; ext b; simp only [Finset.mem_singleton]; constructor
    · intro _; exact Subsingleton.elim b 0
    · intro hb; rw [hb, Subsingleton.elim (0 : Fin 1) a]; exact ha

theorem p3a : ∃ ω : KoszulChain 1 (Polynomial ℤ), IsHomog 1 ω ∧
    polyKoszulDiff (koszulMap polyEuler ω) ≠ koszulMap polyEuler (polyKoszulDiff ω) := by
  refine ⟨fun s => if s = {0} then 1 else 0, fun s hs => ?_, fun h => ?_⟩
  · rcases f1 s with rfl | rfl
    · simp
    · exact absurd (by simp) hs
  · have := congrFun h ∅
    simp [polyKoszulDiff, koszulContr, koszulMap, polyEuler, ks1] at this
    all_goals exact Polynomial.X_ne_zero this.symm

theorem p3b (ω : KoszulChain 1 (Polynomial ℤ)) :
    polyKoszulDiff (polyEulerLift ω) = polyEulerLift (polyKoszulDiff ω) := by
  funext s
  rcases f1 s with rfl | rfl <;>
    simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulContr, koszulWedge, ks1,
      Polynomial.derivative_mul] <;> ring

theorem p3c (ω : KoszulChain 1 (Polynomial ℤ)) (s : Finset (Fin 1)) :
    polyKoszulDiff (koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative ω)) s +
      koszulWedge (0 : Fin 1) (koszulMap Polynomial.derivative (polyKoszulDiff ω)) s =
    polyEulerLift ω s := by
  rcases f1 s with rfl | rfl <;>
    simp [polyKoszulDiff, polyEulerLift, polyEuler, koszulContr, koszulWedge, koszulMap, ks1,
      Polynomial.derivative_mul] <;> ring
end T
end OMA.S_mo_144020.Pf

namespace OMA.S_mo_144020.Pf
open OMA.S_mo_144020

section P
variable {c : ℕ} {B : Type*} [AddCommGroup B]

theorem sg_one (i : Fin c) (s : Finset (Fin c)) (h : ∀ j ∈ s, ¬ j < i) : koszulSign i s = 1 := by
  unfold koszulSign; rw [Finset.filter_false_of_mem h]; simp

theorem kc_ap (i : Fin c) (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c))
    (γ : Fin c → ℕ) :
    koszulContr i ω s γ = if i ∈ s then 0 else koszulSign i s • ω (insert i s) γ := by
  unfold koszulContr; split_ifs <;> rfl

theorem dK_ap (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ) :
    pbwKoszulDiff ω s β = ∑ i, if 0 < β i then koszulContr i ω s (Function.update β i (β i - 1))
      else 0 := rfl

theorem H_ap (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (hs : s.Nonempty)
    (γ : Fin c → ℕ) : pbwHomotopy ω s γ =
      if ∀ i : Fin c, i < s.min' hs → γ i = 0 then
        ω (s.erase (s.min' hs)) (Function.update γ (s.min' hs) (γ (s.min' hs) + 1)) else 0 := by
  unfold pbwHomotopy; rw [dif_pos hs]

theorem H_emp (ω : KoszulChain c ((Fin c → ℕ) → B)) (γ : Fin c → ℕ) : pbwHomotopy ω ∅ γ = 0 := by
  unfold pbwHomotopy; rw [dif_neg Finset.not_nonempty_empty]

theorem H_lt (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (i : Fin c)
    (hi : i ∉ s) (hl : ∀ j ∈ s, i < j) (γ : Fin c → ℕ) : pbwHomotopy ω (insert i s) γ =
      if ∀ j : Fin c, j < i → γ j = 0 then ω s (Function.update γ i (γ i + 1)) else 0 := by
  have hm : (insert i s).min' (Finset.insert_nonempty i s) = i :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self i s))
      (Finset.le_min' _ _ _ fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_refl _
        · exact (hl y hy).le)
  rw [H_ap ω _ (Finset.insert_nonempty i s), hm, Finset.erase_insert hi]

theorem H_gt (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (hs : s.Nonempty)
    (i : Fin c) (hi : i ∉ s) (hl : s.min' hs < i) (γ : Fin c → ℕ) : pbwHomotopy ω (insert i s) γ =
      if ∀ j : Fin c, j < s.min' hs → γ j = 0 then
        ω (insert i (s.erase (s.min' hs))) (Function.update γ (s.min' hs) (γ (s.min' hs) + 1))
      else 0 := by
  have hm : (insert i s).min' (Finset.insert_nonempty i s) = s.min' hs := by
    rw [Finset.min'_insert i s hs, min_eq_right hl.le]
  rw [H_ap ω _ (Finset.insert_nonempty i s), hm,
    Finset.erase_insert_of_ne (ne_of_gt hl)]

theorem upd1 (β : Fin c → ℕ) (i : Fin c) (h : 0 < β i) :
    Function.update (Function.update β i (β i - 1)) i (Function.update β i (β i - 1) i + 1) = β := by
  rw [Function.update_idem, Function.update_self, Nat.sub_add_cancel h, Function.update_eq_self]

theorem upd2 (β : Fin c → ℕ) (m : Fin c) :
    Function.update (Function.update β m (β m + 1)) m (Function.update β m (β m + 1) m - 1) = β := by
  rw [Function.update_idem, Function.update_self, Nat.add_sub_cancel, Function.update_eq_self]

theorem upd3 (β : Fin c → ℕ) (i m : Fin c) (h : i ≠ m) :
    Function.update (Function.update β i (β i - 1)) m (Function.update β i (β i - 1) m + 1) =
      Function.update (Function.update β m (β m + 1)) i (β i - 1) := by
  rw [Function.update_of_ne (Ne.symm h), Function.update_comm h]

theorem lead (β : Fin c → ℕ) (h : ∃ i, β i ≠ 0) :
    ∃ l, 0 < β l ∧ ∀ j, j < l → β j = 0 := by
  have hS : (Finset.univ.filter fun i => β i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [hi]⟩
  refine ⟨_, Nat.pos_of_ne_zero (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2, fun j hj => ?_⟩
  by_contra hne
  exact absurd (Finset.min'_le _ j (by simp [hne])) (not_le.2 hj)

theorem lead_uniq (β : Fin c → ℕ) (a b : Fin c) (ha : 0 < β a) (ha' : ∀ j, j < a → β j = 0)
    (hb : 0 < β b) (hb' : ∀ j, j < b → β j = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hb' a h) (Nat.pos_iff_ne_zero.1 ha)
  · exact h
  · exact absurd (ha' b h) (Nat.pos_iff_ne_zero.1 hb)

theorem p2a (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) (β : Fin c → ℕ)
    (h : s.Nonempty ∨ ∃ i, β i ≠ 0) :
    pbwKoszulDiff (pbwHomotopy ω) s β + pbwHomotopy (pbwKoszulDiff ω) s β = ω s β := by
  by_cases hs : s.Nonempty
  · set m := s.min' hs with hm
    have hmS : m ∈ s := Finset.min'_mem s hs
    have hle : ∀ j ∈ s, m ≤ j := fun j hj => Finset.min'_le s j hj
    by_cases hc : ∀ i : Fin c, i < m → β i = 0
    · -- Case B
      rw [H_ap _ s hs, ← hm, if_pos hc, dK_ap, dK_ap, ← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single m]
      · rw [kc_ap, if_pos hmS, Function.update_self, if_pos (by omega : 0 < β m + 1),
          Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self, kc_ap,
          if_neg (Finset.notMem_erase m s), Finset.insert_erase hmS,
          sg_one m _ (fun j hj => not_lt.2 (hle j (Finset.mem_of_mem_erase hj))), one_smul]
        simp
      · intro i _ him
        rw [Function.update_of_ne him]
        by_cases hiS : i ∈ s
        · have : i ∈ s.erase m := Finset.mem_erase.2 ⟨him, hiS⟩
          rw [kc_ap, if_pos hiS, kc_ap, if_pos this]; simp
        · rcases lt_or_gt_of_ne him with hlt | hgt
          · rw [hc i hlt]; simp
          · by_cases hb : 0 < β i
            · rw [if_pos hb, if_pos hb, kc_ap, if_neg hiS, H_gt ω s hs i hiS hgt,
                kc_ap, if_neg (fun h' => hiS (Finset.mem_of_mem_erase h'))]
              have hc' : ∀ j : Fin c, j < s.min' hs → Function.update β i (β i - 1) j = 0 :=
                fun j hj => by rw [Function.update_of_ne (ne_of_lt (lt_trans hj hgt))]; exact hc j hj
              rw [if_pos hc', ← hm, upd3 β i m him, sg_ers i m s hmS, if_pos hgt, neg_one_mul,
                neg_smul, add_neg_cancel]
            · rw [if_neg hb, if_neg hb, add_zero]
      · intro h'; exact absurd (Finset.mem_univ m) h'
    · -- Case C
      rw [H_ap _ s hs, ← hm, if_neg hc, add_zero, dK_ap]
      push_neg at hc
      obtain ⟨l, hl, hlb⟩ := hc
      obtain ⟨l', hl'0, hl'⟩ := lead β ⟨l, hlb⟩
      have hl'm : l' < m := by
        by_contra hge; push_neg at hge
        exact hlb (hl' l (lt_of_lt_of_le hl hge))
      have hl'S : l' ∉ s := fun h' => absurd (hle l' h') (not_le.2 hl'm)
      rw [Finset.sum_eq_single l']
      · rw [if_pos hl'0, kc_ap, if_neg hl'S,
          H_lt ω s l' hl'S (fun j hj => lt_of_lt_of_le hl'm (hle j hj)),
          if_pos (show ∀ j : Fin c, j < l' → Function.update β l' (β l' - 1) j = 0 from
            fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)]; exact hl' j hj),
          upd1 β l' hl'0, sg_one l' s (fun j hj => not_lt.2 (le_of_lt (lt_of_lt_of_le hl'm (hle j hj)))),
          one_smul]
      · intro i _ hil
        by_cases hb : 0 < β i
        · rw [if_pos hb, kc_ap]
          by_cases hiS : i ∈ s
          · rw [if_pos hiS]
          · rw [if_neg hiS]
            rcases lt_or_gt_of_ne (show i ≠ m from fun e => hiS (by rw [e]; exact hmS)) with hlt | hgt
            · rw [H_lt ω s i hiS (fun j hj => lt_of_lt_of_le hlt (hle j hj))]
              have : ¬ ∀ j : Fin c, j < i → Function.update β i (β i - 1) j = 0 := by
                intro hall
                apply hil
                refine lead_uniq β i l' hb (fun j hj => ?_) hl'0 hl'
                have := hall j hj; rwa [Function.update_of_ne (ne_of_lt hj)] at this
              rw [if_neg this, smul_zero]
            · rw [H_gt ω s hs i hiS hgt]
              have : ¬ ∀ j : Fin c, j < s.min' hs → Function.update β i (β i - 1) j = 0 := by
                intro hall
                have := hall l' hl'm
                rw [Function.update_of_ne (ne_of_lt (lt_trans hl'm hgt))] at this
                exact absurd this (Nat.pos_iff_ne_zero.1 hl'0)
              rw [if_neg this, smul_zero]
        · rw [if_neg hb]
      · intro h'; exact absurd (Finset.mem_univ l') h'
  · -- Case A
    have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
    subst hs0
    rw [H_emp, add_zero, dK_ap]
    obtain ⟨l, hl0, hl⟩ := lead β (h.resolve_left hs)
    rw [Finset.sum_eq_single l]
    · rw [if_pos hl0, kc_ap, if_neg (Finset.notMem_empty l), H_lt ω ∅ l (Finset.notMem_empty l)
        (fun j hj => absurd hj (Finset.notMem_empty j)),
        if_pos (show ∀ j : Fin c, j < l → Function.update β l (β l - 1) j = 0 from
          fun j hj => by rw [Function.update_of_ne (ne_of_lt hj)]; exact hl j hj),
        upd1 β l hl0, sg_one l ∅ (fun j hj => absurd hj (Finset.notMem_empty j)), one_smul]
    · intro i _ hil
      by_cases hb : 0 < β i
      · rw [if_pos hb, kc_ap, if_neg (Finset.notMem_empty i), H_lt ω ∅ i (Finset.notMem_empty i)
          (fun j hj => absurd hj (Finset.notMem_empty j))]
        have : ¬ ∀ j : Fin c, j < i → Function.update β i (β i - 1) j = 0 := by
          intro hall
          apply hil
          refine lead_uniq β i l hb (fun j hj => ?_) hl0 hl
          have := hall j hj; rwa [Function.update_of_ne (ne_of_lt hj)] at this
        rw [if_neg this, smul_zero]
      · rw [if_neg hb]
    · intro h'; exact absurd (Finset.mem_univ l) h'

theorem dK0 (ω : KoszulChain c ((Fin c → ℕ) → B)) (s : Finset (Fin c)) :
    pbwKoszulDiff ω s 0 = 0 := by
  rw [dK_ap]
  exact Finset.sum_eq_zero fun i _ => if_neg (lt_irrefl 0)

theorem H0 (s : Finset (Fin c)) (γ : Fin c → ℕ) :
    pbwHomotopy (0 : KoszulChain c ((Fin c → ℕ) → B)) s γ = 0 := by
  unfold pbwHomotopy; split_ifs <;> rfl

theorem p2b (q : ℕ) (ω : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog (q + 1) ω)
    (hd : pbwKoszulDiff ω = 0) :
    IsHomog (q + 2) (pbwHomotopy ω) ∧ pbwKoszulDiff (pbwHomotopy ω) = ω := by
  refine ⟨fun s hs => funext fun γ => ?_, funext fun s => funext fun β => ?_⟩
  · by_cases hn : s.Nonempty
    · rw [H_ap ω s hn]
      have hc : (s.erase (s.min' hn)).card ≠ q + 1 := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem s hn)]
        have := Finset.card_pos.2 hn; omega
      rw [h _ hc]; split_ifs <;> rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hn, H_emp]; rfl
  · by_cases hx : s.Nonempty ∨ ∃ i, β i ≠ 0
    · have e := p2a ω s β hx
      rw [hd, H0, add_zero] at e
      exact e
    · push_neg at hx
      obtain ⟨hn, hb⟩ := hx
      have hs0 : s = ∅ := by first | exact hn | exact Finset.not_nonempty_iff_eq_empty.1 hn
      have hb0 : β = 0 := funext hb
      subst hs0; subst hb0
      rw [dK0, h ∅ (by simp)]
      try rfl

theorem p2c (ω : KoszulChain c ((Fin c → ℕ) → B)) (h : IsHomog 0 ω) :
    (ω ∅ 0 = 0 ↔ ∃ τ : KoszulChain c ((Fin c → ℕ) → B), IsHomog 1 τ ∧ pbwKoszulDiff τ = ω) := by
  constructor
  · intro h0
    have hd : pbwKoszulDiff ω = 0 := by
      funext s β
      rw [dK_ap]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hb : 0 < β i
      · rw [if_pos hb, kc_ap]
        by_cases hi : i ∈ s
        · rw [if_pos hi]
        · rw [if_neg hi, h (insert i s) (by rw [Finset.card_insert_of_notMem hi]; omega)]; simp
      · rw [if_neg hb]
    refine ⟨pbwHomotopy ω, fun s hs => funext fun γ => ?_, funext fun s => funext fun β => ?_⟩
    · by_cases hn : s.Nonempty
      · rw [H_ap ω s hn]
        have hc : (s.erase (s.min' hn)).card ≠ 0 := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem s hn)]
          have := Finset.card_pos.2 hn; omega
        rw [h _ hc]; split_ifs <;> rfl
      · rw [Finset.not_nonempty_iff_eq_empty.1 hn, H_emp]; rfl
    · by_cases hx : s.Nonempty ∨ ∃ i, β i ≠ 0
      · have e := p2a ω s β hx
        rw [hd, H0, add_zero] at e
        exact e
      · push_neg at hx
        obtain ⟨hn, hb⟩ := hx
        have hs0 : s = ∅ := by first | exact hn | exact Finset.not_nonempty_iff_eq_empty.1 hn
        have hb0 : β = 0 := funext hb
        subst hs0; subst hb0
        rw [dK0, h0]
  · rintro ⟨τ, -, rfl⟩
    exact dK0 τ ∅
end P
end OMA.S_mo_144020.Pf

open OMA.S_mo_144020 OMA.S_mo_144020.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_144020.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c D M _ _ _ x hx
    exact ⟨fun ω => funext fun s => p1a x hx ω s, fun q ω h => p1h x q ω h,
      fun j ω s => p1b x j ω s,
      fun θ A hθ hA => ⟨fun q ω h => p1Lh θ A q ω h,
        fun ω => funext fun s => p1c θ A x hθ hA ω s,
        fun f ω s hf => p1L θ f A hf ω s, fun f ω s => p1S θ f A ω s⟩,
      fun ξ B hB ω s => p1d x ξ B hB ω s⟩
  · intro c B _
    refine ⟨fun ω s β hsb => p2a ω s β ?_, fun q ω h hd => p2b q ω h hd, fun ω h => p2c ω h⟩
    rcases hsb with h | h
    · exact Or.inl (Finset.nonempty_iff_ne_empty.2 h)
    · right
      by_contra hc
      push_neg at hc
      exact h (Finsupp.ext fun i => by simp [hc i])
  · intro c DY DX M _ _ _ _ ι x hq
    exact ⟨fun q r ω s => p2d1 ι x hq q r ω s, fun q r ω m s => p2d2 ι x q r ω m s⟩
  · exact ⟨p3a, p3b, p3c⟩
