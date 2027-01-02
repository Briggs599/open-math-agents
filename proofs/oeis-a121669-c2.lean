import OMAStatements.S_oeis_a121669_c2
import Mathlib

namespace PRED24A121669

open OMA.S_oeis_a121669_c2 Filter Topology Finset

/-! ### Powers of 10 modulo 19 are equidistributed on the nonzero residues -/

def Nr (n : ℕ) (r : ZMod 19) : ℕ :=
  ∑ y ∈ range n, if (10 : ZMod 19) ^ y = r then 1 else 0

theorem h18 : (10 : ZMod 19) ^ 18 = 1 := by decide +kernel

theorem h19 : (19 : ZMod 19) = 0 := by decide +kernel

theorem block : ∀ r : ZMod 19,
    (∑ y ∈ range 18, if (10 : ZMod 19) ^ y = r then (1 : ℕ) else 0) =
      if r = 0 then 0 else 1 := by decide +kernel

theorem Nr_mul (q : ℕ) (r : ZMod 19) :
    Nr (18 * q) r = q * (if r = 0 then 0 else 1) := by
  induction q with
  | zero => simp [Nr]
  | succ q ih =>
    unfold Nr at *
    rw [Nat.mul_succ, sum_range_add, ih]
    have e : (∑ x ∈ range 18, if (10 : ZMod 19) ^ (18 * q + x) = r then (1 : ℕ) else 0)
        = ∑ y ∈ range 18, if (10 : ZMod 19) ^ y = r then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [pow_add, pow_mul, h18, one_pow, one_mul]
    rw [e, block r]
    ring

theorem Nr_mono {m n : ℕ} (h : m ≤ n) (r : ZMod 19) : Nr m r ≤ Nr n r := by
  unfold Nr
  exact sum_le_sum_of_subset
    (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) h))

noncomputable def w (r : ZMod 19) : ℝ := if r = 0 then 0 else 1 / 18

theorem Nr_bound (n : ℕ) (r : ZMod 19) : |(Nr n r : ℝ) - w r * n| ≤ 1 := by
  obtain ⟨q, hq1, hq2⟩ : ∃ q, 18 * q ≤ n ∧ n ≤ 18 * (q + 1) :=
    ⟨n / 18, by omega, by omega⟩
  have h1 := Nr_mono hq1 r
  have h2 := Nr_mono hq2 r
  rw [Nr_mul] at h1 h2
  by_cases hr : r = 0
  · rw [if_pos hr, mul_zero] at h2
    have h0 : Nr n r = 0 := by omega
    rw [h0]
    simp [w, hr]
  · rw [if_neg hr, mul_one] at h1 h2
    have h1' : (q : ℝ) ≤ Nr n r := by exact_mod_cast h1
    have h2' : (Nr n r : ℝ) ≤ q + 1 := by exact_mod_cast h2
    have q1 : 18 * (q : ℝ) ≤ n := by exact_mod_cast hq1
    have q2 : (n : ℝ) ≤ 18 * ((q : ℝ) + 1) := by exact_mod_cast hq2
    unfold w
    rw [if_neg hr, abs_le]
    constructor <;> linarith

theorem zlim (f : ℕ → ℝ) (C : ℝ) (k : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → |f n| ≤ C * (n : ℝ) ^ k) :
    Tendsto (fun n : ℕ => f n / (n : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp _),
    div_le_div_iff₀ (pow_pos hp _) hp]
  calc |f n| * (n : ℝ) ≤ (C * (n : ℝ) ^ k) * n :=
        mul_le_mul_of_nonneg_right (h n hn) hp.le
    _ = C * (n : ℝ) ^ (k + 1) := by ring

theorem Nr_lim (r : ZMod 19) :
    Tendsto (fun n : ℕ => (Nr n r : ℝ) / n) atTop (𝓝 (w r)) := by
  have h := zlim (fun n => (Nr n r : ℝ) - w r * n) 1 0 (by
    intro n _
    rw [pow_zero, mul_one]
    exact Nr_bound n r)
  have h2 := h.add_const (w r)
  have hz : 0 + w r = w r := zero_add _
  rw [hz] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  show ((Nr n r : ℝ) - w r * n) / (n : ℝ) ^ (0 + 1) + w r = (Nr n r : ℝ) / n
  rw [zero_add, pow_one, sub_div, mul_div_assoc, div_self hp]
  ring

/-! ### Number of k-tuples with a given sum of powers -/

noncomputable def Z (k n : ℕ) (s : ZMod 19) : ℝ :=
  ∑ x : Fin k → Fin n, if ∑ i, (10 : ZMod 19) ^ (x i).val = s then (1 : ℝ) else 0

def E (k n : ℕ) : Fin n × (Fin k → Fin n) ≃ (Fin (k + 1) → Fin n) :=
  Fin.consEquiv (fun _ => Fin n)

theorem E_key (k n : ℕ) (s : ZMod 19) (p : Fin n × (Fin k → Fin n)) :
    (∑ i, (10 : ZMod 19) ^ (E k n p i).val = s) ↔
      ∑ i, (10 : ZMod 19) ^ (p.2 i).val = s - (10 : ZMod 19) ^ p.1.val := by
  rw [Fin.sum_univ_succ]
  have e0 : E k n p 0 = p.1 := rfl
  have e1 : ∀ i : Fin k, E k n p i.succ = p.2 i := fun _ => rfl
  simp only [e0, e1]
  rw [eq_sub_iff_add_eq, add_comm]

theorem cnt (n : ℕ) (h : ZMod 19 → ℝ) :
    ∑ y : Fin n, h ((10 : ZMod 19) ^ y.val) = ∑ r : ZMod 19, (Nr n r : ℝ) * h r := by
  rw [Fin.sum_univ_eq_sum_range (fun y => h ((10 : ZMod 19) ^ y)) n]
  have e : ∀ r : ZMod 19, (Nr n r : ℝ) * h r =
      ∑ y ∈ range n, if (10 : ZMod 19) ^ y = r then h r else 0 := by
    intro r
    unfold Nr
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [sum_ite_eq, mem_univ, if_true]

theorem Z_succ (k n : ℕ) (s : ZMod 19) :
    Z (k + 1) n s = ∑ r : ZMod 19, (Nr n r : ℝ) * Z k n (s - r) := by
  calc Z (k + 1) n s
      = ∑ p : Fin n × (Fin k → Fin n),
          if ∑ i, (10 : ZMod 19) ^ (E k n p i).val = s then (1 : ℝ) else 0 :=
        ((E k n).sum_comp (fun x : Fin (k + 1) → Fin n =>
          if ∑ i, (10 : ZMod 19) ^ (x i).val = s then (1 : ℝ) else 0)).symm
    _ = ∑ p : Fin n × (Fin k → Fin n),
          if ∑ i, (10 : ZMod 19) ^ (p.2 i).val = s - (10 : ZMod 19) ^ p.1.val
            then (1 : ℝ) else 0 :=
        sum_congr rfl fun p _ => if_congr (E_key k n s p) rfl rfl
    _ = ∑ y : Fin n, Z k n (s - (10 : ZMod 19) ^ y.val) := Fintype.sum_prod_type _
    _ = _ := cnt n (fun r => Z k n (s - r))

noncomputable def A (k : ℕ) (s : ZMod 19) : ℝ :=
  (1 + (if s = 0 then 18 else -1) * (-1 / 18) ^ k) / 19

theorem sumA (k : ℕ) (s : ZMod 19) : ∑ r : ZMod 19, A k (s - r) = 1 := by
  have e0 : ∑ r : ZMod 19, A k (s - r) = ∑ t : ZMod 19, A k t :=
    (Equiv.subLeft s).sum_comp (A k)
  have e1 : ∀ t : ZMod 19, (if t = 0 then (18 : ℝ) else -1)
      = (if t = 0 then (19 : ℝ) else 0) - 1 := by
    intro t
    split_ifs <;> norm_num
  have e2 : ∑ t : ZMod 19, (if t = 0 then (18 : ℝ) else -1) = 0 := by
    simp only [e1]
    rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), sum_const, card_univ, ZMod.card]
    norm_num
  rw [e0]
  unfold A
  rw [← sum_div, sum_add_distrib, ← sum_mul, e2, sum_const, card_univ, ZMod.card]
  norm_num

theorem wsum (k : ℕ) (s : ZMod 19) :
    ∑ r : ZMod 19, w r * A k (s - r) = A (k + 1) s := by
  have e : ∀ r : ZMod 19, w r * A k (s - r)
      = (1 / 18) * A k (s - r) - (if r = 0 then (1 / 18) * A k s else 0) := by
    intro r
    unfold w
    by_cases h : r = 0
    · rw [if_pos h, if_pos h, h, sub_zero]
      ring
    · rw [if_neg h, if_neg h]
      ring
  rw [sum_congr rfl fun r _ => e r]
  rw [sum_sub_distrib, ← mul_sum, sumA, sum_ite_eq', if_pos (mem_univ _)]
  unfold A
  rw [pow_succ]
  ring

theorem Z_lim (k : ℕ) : ∀ s : ZMod 19,
    Tendsto (fun n : ℕ => Z k n s / (n : ℝ) ^ k) atTop (𝓝 (A k s)) := by
  induction k with
  | zero =>
    intro s
    have e : ∀ n : ℕ, A 0 s = Z 0 n s / (n : ℝ) ^ 0 := by
      intro n
      have hz : Z 0 n s = if (0 : ZMod 19) = s then (1 : ℝ) else 0 := by
        unfold Z
        rw [Fintype.sum_unique]
        exact if_congr (by rw [Fin.sum_univ_zero]) rfl rfl
      rw [hz]
      unfold A
      rw [pow_zero, pow_zero, div_one]
      by_cases h : s = 0
      · rw [if_pos h, if_pos h.symm]
        norm_num
      · rw [if_neg h, if_neg (Ne.symm h)]
        norm_num
    exact tendsto_const_nhds.congr e
  | succ k ih =>
    intro s
    have h : Tendsto (fun n : ℕ => ∑ r : ZMod 19,
        ((Nr n r : ℝ) / n) * (Z k n (s - r) / (n : ℝ) ^ k)) atTop
        (𝓝 (∑ r : ZMod 19, w r * A k (s - r))) :=
      tendsto_finset_sum _ (fun r _ => (Nr_lim r).mul (ih (s - r)))
    rw [wsum] at h
    refine h.congr (fun n => ?_)
    rw [Z_succ, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [pow_succ, div_mul_div_comm, mul_comm ((n : ℝ) ^ k) (n : ℝ)]

theorem Z_nonneg (k n : ℕ) (s : ZMod 19) : 0 ≤ Z k n s := by
  unfold Z
  refine sum_nonneg fun x _ => ?_
  split_ifs <;> norm_num

theorem Z_le (n : ℕ) (s : ZMod 19) : Z 9 n s ≤ (n : ℝ) ^ 9 := by
  unfold Z
  calc _ ≤ ∑ _x : Fin 9 → Fin n, (1 : ℝ) := by
        refine sum_le_sum fun x _ => ?_
        split_ifs <;> norm_num
    _ = (n : ℝ) ^ 9 := by simp

/-! ### From monotone encodings to all tuples -/

abbrev T (n : ℕ) := Fin (n - 1) × (Fin 9 → Fin n)

def avoid {n : ℕ} (v : T n) : Prop :=
  ∀ i, (v.2 i).val ≠ v.1.val ∧ (v.2 i).val ≠ v.1.val + 1

def zs {n : ℕ} (v : T n) : Prop := ∑ i, (10 : ZMod 19) ^ (v.2 i).val = 0

open Classical in
noncomputable def M (n : ℕ) : Finset (T n) :=
  univ.filter fun v => Monotone v.2 ∧ avoid v ∧ zs v

open Classical in
noncomputable def M' (n : ℕ) : Finset (T n) :=
  univ.filter fun v => Monotone v.2 ∧ avoid v ∧ zs v ∧ Function.Injective v.2

open Classical in
noncomputable def S (n : ℕ) : Finset (T n) := univ.filter fun v => zs v

open Classical in
noncomputable def S' (n : ℕ) : Finset (T n) :=
  univ.filter fun v => avoid v ∧ zs v ∧ Function.Injective v.2

open Classical in
noncomputable def B (n : ℕ) : Finset (T n) :=
  univ.filter fun v => ¬ (avoid v ∧ Function.Injective v.2)

theorem mem_M {n : ℕ} (v : T n) : v ∈ M n ↔ Monotone v.2 ∧ avoid v ∧ zs v := by
  simp [M]

theorem mem_M' {n : ℕ} (v : T n) :
    v ∈ M' n ↔ Monotone v.2 ∧ avoid v ∧ zs v ∧ Function.Injective v.2 := by
  simp [M']

theorem mem_S {n : ℕ} (v : T n) : v ∈ S n ↔ zs v := by
  simp [S]

theorem mem_S' {n : ℕ} (v : T n) :
    v ∈ S' n ↔ avoid v ∧ zs v ∧ Function.Injective v.2 := by
  simp [S']

theorem mem_B {n : ℕ} (v : T n) :
    v ∈ B n ↔ ¬ (avoid v ∧ Function.Injective v.2) := by
  simp only [B, mem_filter, mem_univ, true_and]

theorem count_eq (n : ℕ) : count n = #(M n) := by
  unfold count
  refine Nat.subtype_card (M n) (fun v => ?_)
  rw [mem_M, h19, zero_mul, zero_add]
  exact Iff.rfl

theorem card_S (n : ℕ) : (#(S n) : ℝ) = ((n - 1 : ℕ) : ℝ) * Z 9 n 0 := by
  classical
  calc (#(S n) : ℝ) = ∑ v : T n, if zs v then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        congr 2
    _ = ∑ p : Fin (n - 1), ∑ x : Fin 9 → Fin n,
          if zs ((p, x) : T n) then (1 : ℝ) else 0 := Fintype.sum_prod_type _
    _ = ∑ _p : Fin (n - 1), Z 9 n 0 := by
        refine sum_congr rfl fun p _ => ?_
        unfold Z
        exact sum_congr rfl fun x _ => if_congr Iff.rfl rfl rfl
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_S' (n : ℕ) : #(S' n) = 362880 * #(M' n) := by
  have e : 362880 * #(M' n) = #((univ : Finset (Equiv.Perm (Fin 9))) ×ˢ M' n) := by
    rw [card_product, card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [e]
  symm
  refine card_bij (fun q _ => ((q.2.1, q.2.2 ∘ q.1) : T n)) ?_ ?_ ?_
  · rintro ⟨σ, p, x⟩ h
    obtain ⟨-, hav, hz, hinj⟩ := (mem_M' _).1 (mem_product.1 h).2
    refine (mem_S' _).2 ⟨fun i => hav (σ i), ?_, hinj.comp σ.injective⟩
    exact (Equiv.sum_comp σ (fun i => (10 : ZMod 19) ^ (x i).val)).trans hz
  · rintro ⟨σ, p, x⟩ h ⟨τ, p', y⟩ h' e
    obtain ⟨hm, -, -, hinj⟩ := (mem_M' _).1 (mem_product.1 h).2
    obtain ⟨hm', -, -, -⟩ := (mem_M' _).1 (mem_product.1 h').2
    have e1 : p = p' := congrArg Prod.fst e
    have e2 : x ∘ σ = y ∘ τ := congrArg Prod.snd e
    have a1 : (x ∘ σ) ∘ (σ⁻¹ : Equiv.Perm (Fin 9)) = x := by
      funext i
      simp
    have a2 : (x ∘ σ) ∘ (τ⁻¹ : Equiv.Perm (Fin 9)) = y := by
      rw [e2]
      funext i
      simp
    have h3 := Tuple.unique_monotone (f := x ∘ σ) (σ := σ⁻¹) (τ := τ⁻¹)
      (by rw [a1]; exact hm) (by rw [a2]; exact hm')
    have hxy : x = y := a1.symm.trans (h3.trans a2)
    subst hxy
    subst e1
    have hs : σ = τ := Equiv.ext fun i => hinj (congrFun e2 i)
    rw [hs]
  · rintro ⟨p, x⟩ h
    obtain ⟨hav, hz, hinj⟩ := (mem_S' _).1 h
    refine ⟨((Tuple.sort x)⁻¹, p, x ∘ Tuple.sort x), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_univ _, (mem_M' _).2 ⟨Tuple.monotone_sort x,
        fun i => hav (Tuple.sort x i), ?_, hinj.comp (Tuple.sort x).injective⟩⟩
      exact (Equiv.sum_comp (Tuple.sort x) (fun i => (10 : ZMod 19) ^ (x i).val)).trans hz
    · refine Prod.ext rfl ?_
      funext i
      simp

theorem one {n : ℕ} (i : Fin 9) (D : T n → Prop) [DecidablePred D]
    (h : ∀ a b : T n, D a → D b → a.1 = b.1 → (∀ j, j ≠ i → a.2 j = b.2 j) →
      a.2 i = b.2 i) : #(univ.filter D) ≤ n ^ 9 := by
  calc #(univ.filter D) ≤ #(univ : Finset (Fin 9 → Fin n)) := by
        refine card_le_card_of_injOn
          (fun v j => if j = i then ⟨v.1.val, by have := v.1.isLt; omega⟩ else v.2 j)
          (fun _ _ => by simp) ?_
        intro a ha b hb e
        have ha' : D a := by simpa using ha
        have hb' : D b := by simpa using hb
        have e0 : a.1 = b.1 := by
          have h0 := congrFun e i
          simp only [if_true] at h0
          exact Fin.ext (by simpa using congrArg Fin.val h0)
        have e1 : ∀ j, j ≠ i → a.2 j = b.2 j := by
          intro j hj
          have h0 := congrFun e j
          simpa only [if_neg hj] using h0
        have e2 := h a b ha' hb' e0 e1
        refine Prod.ext e0 (funext fun j => ?_)
        by_cases hj : j = i
        · rw [hj]
          exact e2
        · exact e1 j hj
    _ = n ^ 9 := by simp

theorem card_B (n : ℕ) : #(B n) ≤ 99 * n ^ 9 := by
  classical
  let D1 : Fin 9 × Fin 9 → Finset (T n) := fun q =>
    univ.filter fun v => q.1 ≠ q.2 ∧ v.2 q.1 = v.2 q.2
  let D2 : Fin 9 → Finset (T n) := fun i =>
    univ.filter fun v => (v.2 i).val = v.1.val
  let D3 : Fin 9 → Finset (T n) := fun i =>
    univ.filter fun v => (v.2 i).val = v.1.val + 1
  have c1 : #(univ.biUnion D1) ≤ 81 * n ^ 9 := by
    refine (card_biUnion_le_card_mul univ D1 (n ^ 9) fun q _ => ?_).trans (le_of_eq ?_)
    · refine one q.1 _ ?_
      rintro a b ⟨hq, ha⟩ ⟨-, hb⟩ - hj
      rw [ha, hb]
      exact hj q.2 (Ne.symm hq)
    · rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  have c2 : #(univ.biUnion D2) ≤ 9 * n ^ 9 := by
    refine (card_biUnion_le_card_mul univ D2 (n ^ 9) fun i _ => ?_).trans (le_of_eq ?_)
    · refine one i _ ?_
      intro a b ha hb h0 _
      exact Fin.ext (by rw [ha, hb, h0])
    · rw [card_univ, Fintype.card_fin]
  have c3 : #(univ.biUnion D3) ≤ 9 * n ^ 9 := by
    refine (card_biUnion_le_card_mul univ D3 (n ^ 9) fun i _ => ?_).trans (le_of_eq ?_)
    · refine one i _ ?_
      intro a b ha hb h0 _
      exact Fin.ext (by rw [ha, hb, h0])
    · rw [card_univ, Fintype.card_fin]
  have hsub : B n ⊆ univ.biUnion D1 ∪ (univ.biUnion D2 ∪ univ.biUnion D3) := by
    intro v hv
    rw [mem_B] at hv
    by_contra hc
    apply hv
    simp only [mem_union, mem_biUnion, mem_univ, true_and, not_or, not_exists] at hc
    obtain ⟨h1, h2, h3⟩ := hc
    refine ⟨fun i => ⟨fun h => h2 i (mem_filter.2 ⟨mem_univ _, h⟩),
      fun h => h3 i (mem_filter.2 ⟨mem_univ _, h⟩)⟩, ?_⟩
    intro i j hij
    by_contra hne
    exact h1 (i, j) (mem_filter.2 ⟨mem_univ _, hne, hij⟩)
  have h4 := card_le_card hsub
  have h5 := card_union_le (univ.biUnion D1) (univ.biUnion D2 ∪ univ.biUnion D3)
  have h6 := card_union_le (univ.biUnion D2) (univ.biUnion D3)
  omega

theorem main_bound (n : ℕ) (hn : 1 ≤ n) :
    |362880 * (count n : ℝ) - n * Z 9 n 0| ≤ 35925121 * (n : ℝ) ^ 9 := by
  classical
  have m1 : #(M' n) ≤ #(M n) := card_le_card fun v hv => by
    rw [mem_M'] at hv
    exact (mem_M v).2 ⟨hv.1, hv.2.1, hv.2.2.1⟩
  have m2 : #(M n) ≤ #(M' n) + #(B n) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro v hv
    rw [mem_M] at hv
    rw [mem_union, mem_M', mem_B]
    by_cases h : Function.Injective v.2
    · exact Or.inl ⟨hv.1, hv.2.1, hv.2.2, h⟩
    · exact Or.inr fun h' => h h'.2
  have s1 : #(S' n) ≤ #(S n) := card_le_card fun v hv => by
    rw [mem_S'] at hv
    exact (mem_S v).2 hv.2.1
  have s2 : #(S n) ≤ #(S' n) + #(B n) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro v hv
    rw [mem_S] at hv
    rw [mem_union, mem_S', mem_B]
    by_cases h : avoid v ∧ Function.Injective v.2
    · exact Or.inl ⟨h.1, hv, h.2⟩
    · exact Or.inr h
  have b := card_B n
  have c := card_S' n
  have m1r : (#(M' n) : ℝ) ≤ #(M n) := by exact_mod_cast m1
  have m2r : (#(M n) : ℝ) ≤ #(M' n) + #(B n) := by exact_mod_cast m2
  have s1r : (#(S' n) : ℝ) ≤ #(S n) := by exact_mod_cast s1
  have s2r : (#(S n) : ℝ) ≤ #(S' n) + #(B n) := by exact_mod_cast s2
  have br : (#(B n) : ℝ) ≤ 99 * (n : ℝ) ^ 9 := by exact_mod_cast b
  have cr : (#(S' n) : ℝ) = 362880 * #(M' n) := by exact_mod_cast c
  have hS := card_S n
  rw [Nat.cast_sub hn, Nat.cast_one] at hS
  have z0 := Z_nonneg 9 n 0
  have z1 := Z_le n 0
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ 9 := by positivity
  have hnZ : (n : ℝ) * Z 9 n 0 = #(S n) + Z 9 n 0 := by
    rw [hS]
    ring
  rw [count_eq, hnZ, abs_le]
  constructor <;> linarith

theorem final :
    Tendsto (fun n : ℕ => (count n : ℝ) / (n : ℝ) ^ 10) atTop
      (𝓝 ((1 - 1 / (18 : ℝ) ^ 8) / (19 * Nat.factorial 9))) := by
  have h1 := zlim (fun n => 362880 * (count n : ℝ) - n * Z 9 n 0) 35925121 9 main_bound
  have h2 := (h1.add (Z_lim 9 0)).div_const 362880
  have hl : (0 + A 9 0) / 362880 = (1 - 1 / (18 : ℝ) ^ 8) / (19 * Nat.factorial 9) := by
    have hf : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
    unfold A
    rw [if_pos rfl, hf]
    norm_num
  rw [hl] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  show ((362880 * (count n : ℝ) - n * Z 9 n 0) / (n : ℝ) ^ (9 + 1)
    + Z 9 n 0 / (n : ℝ) ^ 9) / 362880 = (count n : ℝ) / (n : ℝ) ^ 10
  have e : (n : ℝ) * Z 9 n 0 / (n : ℝ) ^ (9 + 1) = Z 9 n 0 / (n : ℝ) ^ 9 := by
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  rw [sub_div, e]
  ring

end PRED24A121669

theorem OMA.solution : type_of% @OMA.S_oeis_a121669_c2.main :=
  PRED24A121669.final
