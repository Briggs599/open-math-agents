import OMAStatements.S_mo_462348

namespace D248P462348

open OMA.S_mo_462348

/-! ### Part 1: the Weyl word -/

theorem asc_len (n : ℕ) : ∀ (m : ℕ) (h : m ≤ n + 1), (ascPrefix n m h).length = m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [ascPrefix, List.length_append, List.length_singleton, asc_len n m]

theorem aw_append {n : ℕ} (l₁ l₂ : List (Fin (n + 1))) (v : Fin (n + 1) → ℤ) :
    applyWord (l₁ ++ l₂) v = applyWord l₁ (applyWord l₂ v) := by
  induction l₁ with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, applyWord, ih]

theorem sr_lt {n : ℕ} (k : Fin (n + 1)) (hk : k.val < n) (v : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) :
    simpleRefl k v a = if a.val = k.val then v ⟨k.val + 1, by omega⟩
      else if a.val = k.val + 1 then v ⟨k.val, by omega⟩ else v a := by
  unfold simpleRefl
  rw [dif_pos hk]
  try dsimp only
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;>
    first | rfl | omega | (congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega)

theorem sr_last {n : ℕ} (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    simpleRefl (Fin.last n) v a = if a.val = n then -v (Fin.last n) else v a := by
  have hl : ¬ (Fin.last n).val < n := by simp only [Fin.val_last] <;> omega
  unfold simpleRefl
  rw [dif_neg hl]
  try dsimp only
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_last] at *) <;> first | rfl | omega

theorem awP {n : ℕ} : ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
    applyWord (ascPrefix n m (by omega)) v a =
      if a.val = 0 then v ⟨m, by omega⟩
        else if a.val ≤ m then v ⟨a.val - 1, by have := a.isLt; omega⟩ else v a
  | 0, _, v, a => by
    simp only [ascPrefix, applyWord]
    split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega)
  | m + 1, hm, v, a => by
    have ha := a.isLt
    simp only [ascPrefix]
    rw [aw_append, awP m (by omega)]
    simp only [applyWord, sr_lt (n := n) ⟨m, by omega⟩ (show m < n by omega), Fin.val_mk]
    split_ifs <;> first | rfl | omega | (congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega)

theorem awR {n : ℕ} : ∀ (m : ℕ) (hm : m ≤ n) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)),
    applyWord (ascPrefix n m (by omega)).reverse v a =
      if h : a.val < m then v ⟨a.val + 1, by omega⟩ else if a.val = m then v 0 else v a
  | 0, _, v, a => by
    simp only [ascPrefix, List.reverse_nil, applyWord]
    split_ifs <;> first | rfl | omega |
      (congr 1; apply Fin.ext; simp only [Fin.val_mk, Fin.val_zero]; omega)
  | m + 1, hm, v, a => by
    have ha := a.isLt
    simp only [ascPrefix, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, applyWord]
    simp only [sr_lt (n := n) ⟨m, by omega⟩ (show m < n by omega), awR (n := n) m (by omega),
      Fin.val_mk]
    split_ifs <;> first | rfl | omega |
      (congr 1; apply Fin.ext; simp only [Fin.val_mk, Fin.val_zero]; omega)

theorem awW (n : ℕ) (v : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    applyWord (weylWord n) v a = if a.val = 0 then -v 0 else v a := by
  have ha := a.isLt
  unfold weylWord
  rw [aw_append, aw_append, awP n (le_refl n)]
  simp only [applyWord, sr_last, awR n (le_refl n), Fin.val_mk, Fin.val_last]
  split_ifs <;> first | rfl | omega |
    (congr 1; apply Fin.ext; simp only [Fin.val_mk, Fin.val_last, Fin.val_zero]; omega) |
    (congr 2; apply Fin.ext; simp only [Fin.val_mk, Fin.val_last, Fin.val_zero]; omega)

theorem rb0 {n : ℕ} (b : Fin (n + 1)) :
    rootBasis (0 : Fin (n + 1)) b = if b.val = 0 then 1 else 0 := by
  unfold rootBasis
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

theorem rbj {n : ℕ} (j : ℕ) (hj : j < n + 1) (b : Fin (n + 1)) :
    rootBasis (⟨j, hj⟩ : Fin (n + 1)) b = if b.val = j then 1 else 0 := by
  unfold rootBasis
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> omega

theorem cv (n : ℕ) (r : Fin (2 * n + 1)) (a : Fin (n + 1)) :
    convexRoot n r a = (if a.val = 0 then 1 else 0) +
      (if r.val < n ∧ a.val = r.val + 1 then -1 else 0) +
      (if n < r.val ∧ a.val + r.val = 2 * n + 1 then 1 else 0) := by
  have hr := r.isLt
  unfold convexRoot
  by_cases h1 : r.val < n
  · rw [dif_pos h1]
    simp only [rb0, rbj]
    split_ifs <;> omega
  · rw [dif_neg h1]
    by_cases h2 : r.val = n
    · rw [dif_pos h2]
      simp only [rb0]
      split_ifs <;> omega
    · rw [dif_neg h2]
      simp only [rb0, rbj]
      split_ifs <;> omega

theorem cv_cases (n : ℕ) (r : Fin (2 * n + 1)) (a : Fin (n + 1)) :
    (a.val = 0 ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ r.val < n ∧ a.val = r.val + 1 ∧ convexRoot n r a = -1) ∨
    (a.val ≠ 0 ∧ n < r.val ∧ a.val + r.val = 2 * n + 1 ∧ convexRoot n r a = 1) ∨
    (a.val ≠ 0 ∧ ¬ (r.val < n ∧ a.val = r.val + 1) ∧
      ¬ (n < r.val ∧ a.val + r.val = 2 * n + 1) ∧ convexRoot n r a = 0) := by
  rw [cv]
  split_ifs <;> omega

theorem rb0_cases {n : ℕ} (b : Fin (n + 1)) :
    (b.val = 0 ∧ rootBasis (0 : Fin (n + 1)) b = 1) ∨
    (b.val ≠ 0 ∧ rootBasis (0 : Fin (n + 1)) b = 0) := by
  rw [rb0]
  split_ifs <;> omega

theorem wact (n : ℕ) (r s : Fin (2 * n + 1)) (hs : s.val = 2 * n - r.val) :
    applyWord (weylWord n) (convexRoot n r) = negRoot (convexRoot n s) := by
  have hr := r.isLt
  have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := by simp
  funext a
  have ha := a.isLt
  have c1 := cv_cases n r a
  have c2 := cv_cases n r 0
  have c3 := cv_cases n s a
  simp only [negRoot]
  rw [awW]
  by_cases h2 : a.val = 0
  · rw [if_pos h2]
    omega
  · rw [if_neg h2]
    omega

theorem cr_pos (n : ℕ) (r : Fin (2 * n + 1)) : isPosRootB (convexRoot n r) := by
  have hr := r.isLt
  unfold isPosRootB
  by_cases h1 : r.val < n
  · right
    refine ⟨0, ⟨r.val + 1, by omega⟩, ?_, Or.inl ?_⟩
    · rw [Fin.lt_iff_val_lt_val]
      simp only [Fin.val_zero, Fin.val_mk] <;> omega
    · unfold convexRoot
      rw [dif_pos h1]
  · by_cases h2 : r.val = n
    · left
      refine ⟨0, ?_⟩
      unfold convexRoot
      rw [dif_neg h1, dif_pos h2]
    · right
      refine ⟨0, ⟨2 * n + 1 - r.val, by omega⟩, ?_, Or.inr ?_⟩
      · rw [Fin.lt_iff_val_lt_val]
        simp only [Fin.val_zero, Fin.val_mk] <;> omega
      · unfold convexRoot
        rw [dif_neg h1, dif_neg h2]

theorem posroot_neg {n : ℕ} (v : Fin (n + 1) → ℤ) (hv : isPosRootB v) (a : Fin (n + 1))
    (ha : v a < 0) : ∃ b : Fin (n + 1), b.val < a.val ∧ 0 < v b := by
  rcases hv with ⟨c, rfl⟩ | ⟨c, d, hcd, rfl | rfl⟩
  · exfalso
    simp only [rootBasis] at ha
    split_ifs at ha <;> omega
  · refine ⟨c, ?_, ?_⟩
    · simp only [rootBasis] at ha
      split_ifs at ha <;> (try simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at *) <;> omega
    · simp only [rootBasis]
      split_ifs <;> (try simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at *) <;> omega
  · exfalso
    simp only [rootBasis] at ha
    split_ifs at ha <;> omega

theorem part1 : ∀ n : ℕ,
      (weylWord n).length = 2 * n + 1 ∧
      (∀ v : Fin (n + 1) → ℤ,
        applyWord (weylWord n) v 0 = -v 0 ∧
        ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a) ∧
      (∀ r : Fin (2 * n + 1),
        isPosRootB (convexRoot n r) ∧
        applyWord (weylWord n) (convexRoot n r) =
          negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩)) ∧
      (∀ γ : Fin (n + 1) → ℤ,
        isPosRootB γ → isPosRootB (negRoot (applyWord (weylWord n) γ)) →
        ∃ r : Fin (2 * n + 1), γ = convexRoot n r) := by
  intro n
  have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylWord
    simp only [List.length_append, List.length_reverse, List.length_singleton, asc_len] <;> omega
  · intro v
    refine ⟨?_, ?_⟩
    · rw [awW, if_pos h0]
    · intro a ha
      have hne : ¬ (a.val = 0) := fun h => ha (Fin.ext (h.trans h0.symm))
      rw [awW, if_neg hne]
  · intro r
    exact ⟨cr_pos n r, wact n r _ rfl⟩
  · intro γ hγ hneg
    have hwv : ∀ a : Fin (n + 1), negRoot (applyWord (weylWord n) γ) a =
        if a.val = 0 then γ 0 else -γ a := by
      intro a
      simp only [negRoot]
      rw [awW]
      split_ifs <;> simp only [neg_neg]
    rcases hγ with ⟨a, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩
    · have hal := a.isLt
      by_cases ha : a.val = 0
      · refine ⟨⟨n, by omega⟩, ?_⟩
        funext c
        rw [cv]
        simp only [rootBasis, Fin.val_mk]
        split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
      · exfalso
        obtain ⟨c, hc1, hc2⟩ := posroot_neg _ hneg a (by
          rw [hwv]
          simp only [rootBasis]
          split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        rw [hwv] at hc2
        simp only [rootBasis] at hc2
        split_ifs at hc2 <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · have hal := a.isLt
      have hbl := b.isLt
      have hab' : a.val < b.val := hab
      by_cases ha : a.val = 0
      · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
        funext c
        rw [cv]
        simp only [rootBasis, Fin.val_mk]
        split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
      · exfalso
        obtain ⟨c, hc1, hc2⟩ := posroot_neg _ hneg a (by
          rw [hwv]
          simp only [rootBasis]
          split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        rw [hwv] at hc2
        simp only [rootBasis] at hc2
        split_ifs at hc2 <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · have hal := a.isLt
      have hbl := b.isLt
      have hab' : a.val < b.val := hab
      by_cases ha : a.val = 0
      · refine ⟨⟨2 * n + 1 - b.val, by omega⟩, ?_⟩
        funext c
        rw [cv]
        simp only [rootBasis, Fin.val_mk]
        split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
      · exfalso
        obtain ⟨c, hc1, hc2⟩ := posroot_neg _ hneg a (by
          rw [hwv]
          simp only [rootBasis]
          split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        rw [hwv] at hc2
        simp only [rootBasis] at hc2
        split_ifs at hc2 <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

/-! ### Part 2: inner products -/

theorem sum_delta {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 1) → ℤ) :
    ∑ a : Fin (n + 1), rootBasis i a * f a = f i := by
  simp [rootBasis]

theorem ip_sub {n : ℕ} (i j : Fin (n + 1)) (w : Fin (n + 1) → ℤ) :
    rootInner (fun c => rootBasis i c - rootBasis j c) w = w i - w j := by
  unfold rootInner
  simp only [sub_mul, Finset.sum_sub_distrib, sum_delta]

theorem ip_add {n : ℕ} (i j : Fin (n + 1)) (w : Fin (n + 1) → ℤ) :
    rootInner (fun c => rootBasis i c + rootBasis j c) w = w i + w j := by
  unfold rootInner
  simp only [add_mul, Finset.sum_add_distrib, sum_delta]

theorem ip_one {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → ℤ) :
    rootInner (rootBasis i) w = w i := by
  unfold rootInner
  exact sum_delta i w

theorem inner_lt (n : ℕ) (r : Fin (2 * n + 1)) (h : r.val < n) (j : Fin (n + 1))
    (hj : j.val = r.val + 1) (w : Fin (n + 1) → ℤ) :
    rootInner (convexRoot n r) w = w 0 - w j := by
  have hj' : (⟨r.val + 1, by omega⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
  unfold convexRoot
  rw [dif_pos h, hj', ip_sub]

theorem inner_eq (n : ℕ) (r : Fin (2 * n + 1)) (h : r.val = n) (w : Fin (n + 1) → ℤ) :
    rootInner (convexRoot n r) w = w 0 := by
  unfold convexRoot
  rw [dif_neg (show ¬ r.val < n by omega), dif_pos h, ip_one]

theorem inner_gt (n : ℕ) (r : Fin (2 * n + 1)) (h : n < r.val) (j : Fin (n + 1))
    (hj : j.val = 2 * n + 1 - r.val) (w : Fin (n + 1) → ℤ) :
    rootInner (convexRoot n r) w = w 0 + w j := by
  have hr := r.isLt
  have hj' : (⟨2 * n + 1 - r.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
  unfold convexRoot
  rw [dif_neg (show ¬ r.val < n by omega), dif_neg (show ¬ r.val = n by omega), hj', ip_add]

theorem inner_val (n : ℕ) (r s : Fin (2 * n + 1)) (hrs : r.val < s.val) :
    (r.val + s.val = 2 * n → rootInner (convexRoot n r) (convexRoot n s) = 0) ∧
    (r.val + s.val ≠ 2 * n → rootInner (convexRoot n r) (convexRoot n s) = 1) := by
  have hr := r.isLt
  have hsl := s.isLt
  have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := by simp
  have c0 := cv_cases n s 0
  rcases Nat.lt_trichotomy r.val n with h1 | h1 | h1
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = r.val + 1 := ⟨⟨r.val + 1, by omega⟩, rfl⟩
    have c1 := cv_cases n s j
    rw [inner_lt n r h1 j hj]
    constructor <;> intro hh <;> omega
  · rw [inner_eq n r h1]
    constructor <;> intro hh <;> omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = 2 * n + 1 - r.val :=
      ⟨⟨2 * n + 1 - r.val, by omega⟩, rfl⟩
    have c1 := cv_cases n s j
    rw [inner_gt n r h1 j hj]
    constructor <;> intro hh <;> omega

theorem sum2 (n : ℕ) (r s : Fin (2 * n + 1)) (h : r.val + s.val = 2 * n) :
    (fun a => convexRoot n r a + convexRoot n s a) =
      (fun a => 2 * rootBasis (0 : Fin (n + 1)) a) := by
  refine funext (fun a => ?_)
  show convexRoot n r a + convexRoot n s a = 2 * rootBasis (0 : Fin (n + 1)) a
  have c1 := cv_cases n r a
  have c2 := cv_cases n s a
  have c3 := rb0_cases a
  omega

theorem part2 : ∀ (n : ℕ) (r s : Fin (2 * n + 1)), r < s →
      (r.val + s.val = 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
        (fun a => convexRoot n r a + convexRoot n s a) =
          (fun a => 2 * rootBasis (0 : Fin (n + 1)) a)) ∧
      (r.val + s.val ≠ 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 1) ∧
      (∀ u v : Fin (2 * n + 1), r < u → u ≤ v → v < s →
        ((fun a => convexRoot n u a + convexRoot n v a) =
         (fun a => convexRoot n r a + convexRoot n s a) ↔
         r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n)) := by
  intro n r s hrs
  have hrs' : r.val < s.val := hrs
  have hrl := r.isLt
  have hsl := s.isLt
  refine ⟨fun hsum => ⟨(inner_val n r s hrs').1 hsum, sum2 n r s hsum⟩,
    fun hsum => (inner_val n r s hrs').2 hsum, fun u v hru huv hvs => ?_⟩
  have hru' : r.val < u.val := hru
  have huv' : u.val ≤ v.val := huv
  have hvs' : v.val < s.val := hvs
  constructor
  · intro h
    rcases Nat.lt_trichotomy (r.val + s.val) (2 * n) with hlt | heq | hgt
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = r.val + 1 := ⟨⟨r.val + 1, by omega⟩, rfl⟩
      have h1 : convexRoot n u j + convexRoot n v j = convexRoot n r j + convexRoot n s j :=
        congrFun h j
      have c1 := cv_cases n u j
      have c2 := cv_cases n v j
      have c3 := cv_cases n r j
      have c4 := cv_cases n s j
      omega
    · refine ⟨heq, ?_⟩
      rw [sum2 n r s heq] at h
      rcases Nat.lt_trichotomy (u.val + v.val) (2 * n) with hlt2 | heq2 | hgt2
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = u.val + 1 := ⟨⟨u.val + 1, by omega⟩, rfl⟩
        have h1 : convexRoot n u j + convexRoot n v j = 2 * rootBasis (0 : Fin (n + 1)) j :=
          congrFun h j
        have c1 := cv_cases n u j
        have c2 := cv_cases n v j
        have c3 := rb0_cases j
        omega
      · exact heq2
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = 2 * n + 1 - v.val :=
          ⟨⟨2 * n + 1 - v.val, by omega⟩, rfl⟩
        have h1 : convexRoot n u j + convexRoot n v j = 2 * rootBasis (0 : Fin (n + 1)) j :=
          congrFun h j
        have c1 := cv_cases n u j
        have c2 := cv_cases n v j
        have c3 := rb0_cases j
        omega
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = 2 * n + 1 - s.val :=
        ⟨⟨2 * n + 1 - s.val, by omega⟩, rfl⟩
      have h1 : convexRoot n u j + convexRoot n v j = convexRoot n r j + convexRoot n s j :=
        congrFun h j
      have c1 := cv_cases n u j
      have c2 := cv_cases n v j
      have c3 := cv_cases n r j
      have c4 := cv_cases n s j
      omega
  · rintro ⟨h1, h2⟩
    rw [sum2 n u v h2, sum2 n r s h1]

/-! ### Ring helpers -/

section RingLemmas

variable {A : Type*} [Ring A]

theorem cmid {s : A} (hs : ∀ a : A, s * a = a * s) (a b : A) : a * (s * b) = s * (a * b) := by
  rw [← mul_assoc, ← hs a, mul_assoc]

theorem swap_sc {s t : A} (h1 : t * s = 1) {a b : A} (h : a = s * b) : b = t * a := by
  rw [h, ← mul_assoc, h1, one_mul]

theorem cen_one_sub {s : A} (hs : ∀ a : A, s * a = a * s) : ∀ a : A, (1 - s) * a = a * (1 - s) := by
  intro a
  rw [sub_mul, mul_sub, one_mul, mul_one, hs a]

theorem cen_mul {s t : A} (hs : ∀ a : A, s * a = a * s) (ht : ∀ a : A, t * a = a * t) :
    ∀ a : A, (s * t) * a = a * (s * t) := by
  intro a
  rw [mul_assoc, ht a, ← mul_assoc, hs a, mul_assoc]

end RingLemmas

/-! ### Part 3: the presentation isomorphism -/

section Part3

variable {A : Type*} [Ring A] {n : ℕ}

theorem eY (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (j : Fin n)
    (h : r.val + j.val + 1 = n) : eucToSchubert z0 x y r = y j := by
  unfold eucToSchubert
  rw [dif_pos (show r.val < n by omega)]
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem eZ (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (h : r.val = n) :
    eucToSchubert z0 x y r = z0 := by
  unfold eucToSchubert
  rw [dif_neg (show ¬ r.val < n by omega), dif_pos h]

theorem eX (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (i : Fin n)
    (h : r.val = n + 1 + i.val) : eucToSchubert z0 x y r = x i := by
  unfold eucToSchubert
  rw [dif_neg (show ¬ r.val < n by omega), dif_neg (show ¬ r.val = n by omega)]
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

theorem refl_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, f (m - 1 - k) = ∑ k ∈ Finset.range m, f k
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hc : ∀ k ∈ Finset.range m, f (m + 1 - 1 - (k + 1)) = f (m - 1 - k) := by
      intro k _
      congr 1
      omega
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [Finset.sum_congr rfl hc, refl_sum f m, h0]

theorem sumlem (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) (i : Fin n)
    (hri : r.val + i.val + 1 = n) :
    (∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0) =
    ∑ l : Fin n, if l < i then y l * x l else 0 := by
  have hr : r.val < n := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ → A, ∀ k, g k = if h : r.val < k ∧ k < n then
      y ⟨n - 1 - k, by omega⟩ * x ⟨n - 1 - k, by omega⟩ else 0 := ⟨_, fun k => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → A, ∀ k, G k = if h : k < n then
      (if k < n - 1 - r.val then y ⟨k, h⟩ * x ⟨k, h⟩ else 0) else 0 := ⟨_, fun k => rfl⟩
  have e1 : (∑ u : Fin (2 * n + 1),
      if hu : r.val < u.val ∧ u.val < n then
        eucToSchubert z0 x y u * eucToSchubert z0 x y ⟨2 * n - u.val, by omega⟩
      else 0) = ∑ u : Fin (2 * n + 1), g u.val := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [hg]
    by_cases hu : r.val < u.val ∧ u.val < n
    · rw [dif_pos hu, dif_pos hu,
        eY z0 x y u ⟨n - 1 - u.val, by omega⟩ (show u.val + (n - 1 - u.val) + 1 = n by omega),
        eX z0 x y ⟨2 * n - u.val, by omega⟩ ⟨n - 1 - u.val, by omega⟩
          (show 2 * n - u.val = n + 1 + (n - 1 - u.val) by omega)]
    · rw [dif_neg hu, dif_neg hu]
  have e2 : (∑ l : Fin n, if l < i then y l * x l else 0) =
      ∑ l : Fin n, G l.val := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hG, dif_pos l.isLt]
    split_ifs <;> first | rfl |
      (exfalso; simp only [Fin.lt_iff_val_lt_val] at *; omega)
  have hz : ∑ k ∈ Finset.range (n + 1), g (n + k) = 0 :=
    Finset.sum_eq_zero (fun k _ => by
      rw [hg, dif_neg (show ¬ (r.val < n + k ∧ n + k < n) by omega)])
  rw [e1, e2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range G,
    show 2 * n + 1 = n + (n + 1) by omega, Finset.sum_range_add, hz, add_zero, ← refl_sum G n]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k < n := Finset.mem_range.mp hk
  rw [hg, hG, dif_pos (show n - 1 - k < n by omega)]
  by_cases hrk : r.val < k
  · rw [dif_pos (show r.val < k ∧ k < n from ⟨hrk, hk'⟩),
      if_pos (show n - 1 - k < n - 1 - r.val by omega)]
  · rw [dif_neg (show ¬ (r.val < k ∧ k < n) from fun h => hrk h.1),
      if_neg (show ¬ (n - 1 - k < n - 1 - r.val) by omega)]

theorem part3 (q qInv lam : A) (hq : isCentralScalar q) (hq1 : q * qInv = 1) :
    (∀ (z0 : A) (x y : Fin n → A),
      satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
      satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y)) ∧
    (∀ (E : Fin (2 * n + 1) → A),
      eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E) ∧
    (∀ (z0 : A) (x y : Fin n → A),
      schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
      schubertToEucX (eucToSchubert z0 x y) = x ∧
      schubertToEucY (eucToSchubert z0 x y) = y) := by
  have hq2 : qInv * q = 1 := by rw [← hq qInv]; exact hq1
  refine ⟨fun z0 x y => ?_, fun E => ?_, fun z0 x y => ⟨?_, ?_, ?_⟩⟩
  · unfold satisfiesOddQuantumEuclidean satisfiesSchubertCellB
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨fun r s hrs hsum => ?_, fun r hr => ?_⟩
      · have hrs' : r.val < s.val := hrs
        have hsl := s.isLt
        rcases Nat.lt_trichotomy s.val n with hs | hs | hs
        · rw [eY z0 x y s ⟨n - 1 - s.val, by omega⟩ (show s.val + (n - 1 - s.val) + 1 = n by omega),
            eY z0 x y r ⟨n - 1 - r.val, by omega⟩ (show r.val + (n - 1 - r.val) + 1 = n by omega)]
          exact h3 _ _ (Fin.mk_lt_mk.mpr (by omega))
        · rw [eZ z0 x y s hs,
            eY z0 x y r ⟨n - 1 - r.val, by omega⟩ (show r.val + (n - 1 - r.val) + 1 = n by omega)]
          exact h2 _
        · rw [eX z0 x y s ⟨s.val - n - 1, by omega⟩ (show s.val = n + 1 + (s.val - n - 1) by omega)]
          rcases Nat.lt_trichotomy r.val n with hr | hr | hr
          · rw [eY z0 x y r ⟨n - 1 - r.val, by omega⟩
              (show r.val + (n - 1 - r.val) + 1 = n by omega)]
            exact h4 _ _ (by intro h; apply hsum; simp only [Fin.mk.injEq] at h; omega)
          · rw [eZ z0 x y r hr]
            exact swap_sc hq2 (h1 _)
          · rw [eX z0 x y r ⟨r.val - n - 1, by omega⟩ (show r.val = n + 1 + (r.val - n - 1) by omega)]
            exact swap_sc hq2 (h5 _ _ (Fin.mk_lt_mk.mpr (by omega)))
      · have hrl := r.isLt
        rw [eX z0 x y ⟨2 * n - r.val, by omega⟩ ⟨n - 1 - r.val, by omega⟩
            (show 2 * n - r.val = n + 1 + (n - 1 - r.val) by omega),
          eY z0 x y r ⟨n - 1 - r.val, by omega⟩ (show r.val + (n - 1 - r.val) + 1 = n by omega),
          eZ z0 x y ⟨n, by omega⟩ rfl,
          sumlem z0 x y r ⟨n - 1 - r.val, by omega⟩ (show r.val + (n - 1 - r.val) + 1 = n by omega)]
        exact h6 _
    · rintro ⟨s1, s2⟩
      refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_,
        fun i => ?_⟩
      · have hi := i.isLt
        have h := s1 ⟨n, by omega⟩ ⟨n + 1 + i.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (show n + (n + 1 + i.val) ≠ 2 * n by omega)
        rw [eZ z0 x y ⟨n, by omega⟩ rfl, eX z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl] at h
        exact swap_sc hq1 h
      · have hi := i.isLt
        have h := s1 ⟨n - 1 - i.val, by omega⟩ ⟨n, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (show n - 1 - i.val + n ≠ 2 * n by omega)
        rw [eZ z0 x y ⟨n, by omega⟩ rfl,
          eY z0 x y ⟨n - 1 - i.val, by omega⟩ i (show n - 1 - i.val + i.val + 1 = n by omega)] at h
        exact h
      · have hi := i.isLt
        have hj := j.isLt
        have hij' : i.val < j.val := hij
        have h := s1 ⟨n - 1 - j.val, by omega⟩ ⟨n - 1 - i.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (show n - 1 - j.val + (n - 1 - i.val) ≠ 2 * n by omega)
        rw [eY z0 x y ⟨n - 1 - i.val, by omega⟩ i (show n - 1 - i.val + i.val + 1 = n by omega),
          eY z0 x y ⟨n - 1 - j.val, by omega⟩ j (show n - 1 - j.val + j.val + 1 = n by omega)] at h
        exact h
      · have hi := i.isLt
        have hj := j.isLt
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have h := s1 ⟨n - 1 - j.val, by omega⟩ ⟨n + 1 + i.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (show n - 1 - j.val + (n + 1 + i.val) ≠ 2 * n by omega)
        rw [eX z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl,
          eY z0 x y ⟨n - 1 - j.val, by omega⟩ j (show n - 1 - j.val + j.val + 1 = n by omega)] at h
        exact h
      · have hi := i.isLt
        have hj := j.isLt
        have hij' : i.val < j.val := hij
        have h := s1 ⟨n + 1 + i.val, by omega⟩ ⟨n + 1 + j.val, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) (show n + 1 + i.val + (n + 1 + j.val) ≠ 2 * n by omega)
        rw [eX z0 x y ⟨n + 1 + i.val, by omega⟩ i rfl,
          eX z0 x y ⟨n + 1 + j.val, by omega⟩ j rfl] at h
        exact swap_sc hq1 h
      · have hi := i.isLt
        have h := s2 ⟨n - 1 - i.val, by omega⟩ (show n - 1 - i.val < n by omega)
        rw [eX z0 x y ⟨2 * n - (n - 1 - i.val), by omega⟩ i
            (show 2 * n - (n - 1 - i.val) = n + 1 + i.val by omega),
          eY z0 x y ⟨n - 1 - i.val, by omega⟩ i (show n - 1 - i.val + i.val + 1 = n by omega),
          eZ z0 x y ⟨n, by omega⟩ rfl,
          sumlem z0 x y ⟨n - 1 - i.val, by omega⟩ i (show n - 1 - i.val + i.val + 1 = n by omega)] at h
        exact h
  · funext r
    have hrl := r.isLt
    unfold eucToSchubert schubertToEucZ schubertToEucX schubertToEucY
    split_ifs <;> (congr 1; apply Fin.ext; simp only [Fin.val_mk]; omega)
  · unfold schubertToEucZ
    exact eZ z0 x y _ rfl
  · funext i
    unfold schubertToEucX
    exact eX z0 x y _ i rfl
  · funext i
    have hi := i.isLt
    unfold schubertToEucY
    exact eY z0 x y _ i (show n - 1 - i.val + i.val + 1 = n by omega)

end Part3

/-! ### Part 4: the central quadratic element -/

section Part4

variable {A : Type*} [Ring A] {n : ℕ}

theorem part4 (q qInv lam : A) (z0 : A) (x y : Fin n → A)
    (hq : isCentralScalar q) (hqi : isCentralScalar qInv) (hl : isCentralScalar lam)
    (hq1 : q * qInv = 1) (hE : satisfiesOddQuantumEuclidean q qInv lam z0 x y) :
    z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
    (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
    (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i) := by
  unfold satisfiesOddQuantumEuclidean at hE
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE
  have hq2 : qInv * q = 1 := by rw [← hq qInv]; exact hq1
  have hc : ∀ a : A, (1 - qInv * qInv) * a = a * (1 - qInv * qInv) :=
    cen_one_sub (cen_mul hqi hqi)
  have inv2 : ∀ e : A, qInv * qInv * (q * (q * e)) = e := by
    intro e
    rw [mul_assoc, ← mul_assoc qInv q, hq2, one_mul, ← mul_assoc, hq2, one_mul]
  unfold quantumRadius
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · -- z0 commutes with the radius
    have hzS : z0 * (∑ l : Fin n, y l * x l) = (∑ l : Fin n, y l * x l) * z0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      calc z0 * (y l * x l) = (z0 * y l) * x l := (mul_assoc _ _ _).symm
        _ = (qInv * (y l * z0)) * x l := by rw [h2 l]
        _ = qInv * (y l * (z0 * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * z0))) := by rw [h1 l]
        _ = qInv * (q * (y l * (x l * z0))) := by rw [cmid hq (y l)]
        _ = y l * x l * z0 := by rw [← mul_assoc qInv q, hq2, one_mul, mul_assoc]
    rw [mul_add, add_mul, cmid hl, cmid hc, hzS, mul_assoc lam, mul_assoc (1 - qInv * qInv),
      mul_assoc z0 z0 z0]
  · -- y i commutes with the radius
    have hyz : y i * z0 = q * (z0 * y i) := swap_sc hq1 (h2 i)
    have hyZ : y i * (z0 * z0) = q * (q * (z0 * z0 * y i)) := by
      calc y i * (z0 * z0) = (y i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = (q * (z0 * y i)) * z0 := by rw [hyz]
        _ = q * (z0 * (y i * z0)) := by rw [mul_assoc, mul_assoc]
        _ = q * (z0 * (q * (z0 * y i))) := by rw [hyz]
        _ = q * (q * (z0 * (z0 * y i))) := by rw [cmid hq z0]
        _ = q * (q * (z0 * z0 * y i)) := by rw [mul_assoc z0 z0]
    -- termwise: f l - e l
    have hlt : ∀ l : Fin n, l < i → y i * (y l * x l) = q * (q * (y l * x l * y i)) := by
      intro l hli
      have hyy : y i * y l = q * (y l * y i) := swap_sc hq1 (h3 l i hli)
      have hyx : y i * x l = q * (x l * y i) :=
        swap_sc hq1 (h4 l i hli.ne)
      calc y i * (y l * x l) = (y i * y l) * x l := (mul_assoc _ _ _).symm
        _ = (q * (y l * y i)) * x l := by rw [hyy]
        _ = q * (y l * (y i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = q * (y l * (q * (x l * y i))) := by rw [hyx]
        _ = q * (q * (y l * (x l * y i))) := by rw [cmid hq (y l)]
        _ = q * (q * (y l * x l * y i)) := by rw [mul_assoc (y l)]
    have hgt : ∀ l : Fin n, i < l → y i * (y l * x l) = y l * x l * y i := by
      intro l hil
      have hyy : y i * y l = qInv * (y l * y i) := h3 i l hil
      have hyx : y i * x l = q * (x l * y i) :=
        swap_sc hq1 (h4 l i hil.ne')
      calc y i * (y l * x l) = (y i * y l) * x l := (mul_assoc _ _ _).symm
        _ = (qInv * (y l * y i)) * x l := by rw [hyy]
        _ = qInv * (y l * (y i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * y i))) := by rw [hyx]
        _ = qInv * (q * (y l * (x l * y i))) := by rw [cmid hq (y l)]
        _ = y l * x l * y i := by rw [← mul_assoc qInv q, hq2, one_mul, mul_assoc]
    have hterm : ∀ l : Fin n, y i * (y l * x l) - y l * x l * y i =
        (if l < i then (1 - qInv * qInv) * (y i * (y l * x l)) else 0) +
        (if l = i then y i * (y i * x i) - y i * x i * y i else 0) := by
      intro l
      rcases lt_trichotomy l i with hli | hli | hli
      · rw [if_pos hli, if_neg hli.ne, add_zero, hlt l hli, sub_mul, one_mul, inv2]
      · subst hli
        rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
      · rw [if_neg (lt_asymm hli), if_neg hli.ne', add_zero, hgt l hli, sub_self]
    have hFi : y i * (∑ l : Fin n, if l < i then y l * x l else 0) =
        ∑ l : Fin n, if l < i then y i * (y l * x l) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp only [mul_zero, zero_mul, neg_zero]
    have hsumS : y i * (∑ l : Fin n, y l * x l) - (∑ l : Fin n, y l * x l) * y i =
        (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y i * (y l * x l) else 0) +
        (y i * (y i * x i) - y i * x i * y i) := by
      rw [Finset.mul_sum Finset.univ (fun l => y l * x l) (y i),
        Finset.sum_mul Finset.univ (fun l => y l * x l) (y i), ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_add_distrib, Fintype.sum_ite_eq',
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp only [mul_zero, zero_mul, neg_zero]
    have hei : y i * x i * y i = y i * (y i * x i) +
        ((1 - qInv * qInv) * (y i * (∑ l : Fin n, if l < i then y l * x l else 0)) +
          lam * (y i * (z0 * z0))) := by
      rw [mul_assoc (y i) (x i) (y i), h6 i, mul_add, mul_add, cmid hc, cmid hl, add_assoc]
    rw [← sub_eq_zero, mul_add, add_mul, cmid hl, cmid hc, mul_assoc lam,
      mul_assoc (1 - qInv * qInv), add_sub_add_comm, ← mul_sub, ← mul_sub, hsumS, hei, hFi,
      sub_add_cancel_left, ← sub_eq_add_neg, sub_add_cancel_left, mul_neg, cmid hl, hyZ, sub_mul,
      one_mul, inv2, ← sub_eq_add_neg, sub_self]
  · -- x i commutes with the radius
    have hxz : x i * z0 = qInv * (z0 * x i) := swap_sc hq2 (h1 i)
    have hxZ : x i * (z0 * z0) = qInv * (qInv * (z0 * z0 * x i)) := by
      calc x i * (z0 * z0) = (x i * z0) * z0 := (mul_assoc _ _ _).symm
        _ = (qInv * (z0 * x i)) * z0 := by rw [hxz]
        _ = qInv * (z0 * (x i * z0)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (z0 * (qInv * (z0 * x i))) := by rw [hxz]
        _ = qInv * (qInv * (z0 * (z0 * x i))) := by rw [cmid hqi z0]
        _ = qInv * (qInv * (z0 * z0 * x i)) := by rw [mul_assoc z0 z0]
    have hlt : ∀ l : Fin n, l < i → x i * (y l * x l) = qInv * (qInv * (y l * x l * x i)) := by
      intro l hli
      have hxy : x i * y l = qInv * (y l * x i) :=
        h4 i l hli.ne'
      have hxx : x i * x l = qInv * (x l * x i) := swap_sc hq2 (h5 l i hli)
      calc x i * (y l * x l) = (x i * y l) * x l := (mul_assoc _ _ _).symm
        _ = (qInv * (y l * x i)) * x l := by rw [hxy]
        _ = qInv * (y l * (x i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (qInv * (x l * x i))) := by rw [hxx]
        _ = qInv * (qInv * (y l * (x l * x i))) := by rw [cmid hqi (y l)]
        _ = qInv * (qInv * (y l * x l * x i)) := by rw [mul_assoc (y l)]
    have hgt : ∀ l : Fin n, i < l → x i * (y l * x l) = y l * x l * x i := by
      intro l hil
      have hxy : x i * y l = qInv * (y l * x i) :=
        h4 i l hil.ne
      have hxx : x i * x l = q * (x l * x i) := h5 i l hil
      calc x i * (y l * x l) = (x i * y l) * x l := (mul_assoc _ _ _).symm
        _ = (qInv * (y l * x i)) * x l := by rw [hxy]
        _ = qInv * (y l * (x i * x l)) := by rw [mul_assoc, mul_assoc]
        _ = qInv * (y l * (q * (x l * x i))) := by rw [hxx]
        _ = qInv * (q * (y l * (x l * x i))) := by rw [cmid hq (y l)]
        _ = y l * x l * x i := by rw [← mul_assoc qInv q, hq2, one_mul, mul_assoc]
    have hterm : ∀ l : Fin n, x i * (y l * x l) - y l * x l * x i =
        (if l < i then -((1 - qInv * qInv) * (y l * x l * x i)) else 0) +
        (if l = i then x i * (y i * x i) - y i * x i * x i else 0) := by
      intro l
      rcases lt_trichotomy l i with hli | hli | hli
      · rw [if_pos hli, if_neg hli.ne, add_zero, hlt l hli, sub_mul, one_mul, neg_sub,
          mul_assoc qInv qInv]
      · subst hli
        rw [if_neg (lt_irrefl _), if_pos rfl, zero_add]
      · rw [if_neg (lt_asymm hli), if_neg hli.ne', add_zero, hgt l hli, sub_self]
    have hEi : (∑ l : Fin n, if l < i then y l * x l else 0) * x i =
        ∑ l : Fin n, if l < i then y l * x l * x i else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp only [mul_zero, zero_mul, neg_zero]
    have hsumS : x i * (∑ l : Fin n, y l * x l) - (∑ l : Fin n, y l * x l) * x i =
        -((1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l * x i else 0)) +
        (x i * (y i * x i) - y i * x i * x i) := by
      rw [Finset.mul_sum Finset.univ (fun l => y l * x l) (x i),
        Finset.sum_mul Finset.univ (fun l => y l * x l) (x i), ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl (fun l _ => hterm l), Finset.sum_add_distrib, Fintype.sum_ite_eq',
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs <;> simp only [mul_zero, zero_mul, neg_zero]
    have hfi : x i * (y i * x i) = y i * x i * x i +
        ((1 - qInv * qInv) * ((∑ l : Fin n, if l < i then y l * x l else 0) * x i) +
          lam * (z0 * z0 * x i)) := by
      rw [← mul_assoc (x i) (y i) (x i), h6 i, add_mul, add_mul, mul_assoc (1 - qInv * qInv), mul_assoc lam,
        add_assoc]
    rw [← sub_eq_zero, mul_add, add_mul, cmid hl, cmid hc, mul_assoc lam,
      mul_assoc (1 - qInv * qInv), add_sub_add_comm, ← mul_sub, ← mul_sub, hsumS, hfi, hEi,
      add_sub_cancel_left, neg_add_cancel_left, cmid hl, hxZ, ← mul_add, sub_mul, one_mul,
      mul_assoc qInv qInv, sub_add_sub_cancel, sub_self, mul_zero]

end Part4

end D248P462348

theorem OMA.solution : type_of% @OMA.S_mo_462348.main := by
  refine ⟨D248P462348.part1, D248P462348.part2, ?_, ?_⟩
  · intro A _ n q qInv lam hq hq1
    exact D248P462348.part3 q qInv lam hq hq1
  · intro A _ n q qInv lam z0 x y hq hqi hl hq1 hE
    exact D248P462348.part4 q qInv lam z0 x y hq hqi hl hq1 hE
