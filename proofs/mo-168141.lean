import OMAStatements.S_mo_168141

namespace OMA.S_mo_168141

/-! ## D207 proof: finite-sum kit -/

theorem d207_fs_succ {r : Nat} (f : Fin (r + 1) → Nat) :
    finSumNat f = finSumNat (fun i : Fin r => f i.castSucc) + f (Fin.last r) := rfl

theorem d207_fs_le {r : Nat} (f g : Fin r → Nat) (h : ∀ i, f i ≤ g i) :
    finSumNat f ≤ finSumNat g := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [d207_fs_succ, d207_fs_succ]
    have := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _)
    have := h (Fin.last n)
    omega

theorem d207_fs_sub {r : Nat} (f g : Fin r → Nat) (h : ∀ i, g i ≤ f i) :
    finSumNat (fun i => f i - g i) + finSumNat g = finSumNat f := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [d207_fs_succ, d207_fs_succ, d207_fs_succ]
    have := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _)
    have := h (Fin.last n)
    omega

theorem d207_fs_eq_of_le {r : Nat} (f g : Fin r → Nat) (h : ∀ i, f i ≤ g i)
    (hs : finSumNat g ≤ finSumNat f) : ∀ i, f i = g i := by
  induction r with
  | zero => intro i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [d207_fs_succ, d207_fs_succ] at hs
    have h1 := d207_fs_le (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _)
    have h2 := h (Fin.last n)
    have h3 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h _) (by omega)
    intro i
    refine Fin.lastCases ?_ (fun j => h3 j) i
    omega

theorem d207_fs_pos {r : Nat} (f : Fin r → Nat) (i : Fin r) (h : 0 < f i) :
    0 < finSumNat f := by
  induction r with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [d207_fs_succ]
    revert h
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · intro h; omega
    · have := ih (fun i => f i.castSucc) j hj
      omega

theorem d207_fs_pos_iff {r : Nat} (f : Fin r → Nat) :
    0 < finSumNat f ↔ ∃ i, 0 < f i := by
  constructor
  · intro h
    induction r with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ n ih =>
      rw [d207_fs_succ] at h
      by_cases hl : 0 < f (Fin.last n)
      · exact ⟨_, hl⟩
      · obtain ⟨j, hj⟩ := ih (fun i => f i.castSucc) (by omega)
        exact ⟨_, hj⟩
  · intro ⟨i, hi⟩
    exact d207_fs_pos f i hi

theorem d207_fs_update {r : Nat} (f g : Fin r → Nat) (i : Fin r) (hi : g i = f i + 1)
    (ho : ∀ j, j ≠ i → g j = f j) : finSumNat g = finSumNat f + 1 := by
  induction r with
  | zero => exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [d207_fs_succ, d207_fs_succ]
    revert hi ho
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hi ho
      have : finSumNat (fun i : Fin n => g i.castSucc) = finSumNat (fun i : Fin n => f i.castSucc) := by
        congr 1
        funext k
        exact ho _ (fun h => absurd (congrArg Fin.val h) (by simp; omega))
      omega
    · intro hi ho
      have := ih (fun i => f i.castSucc) (fun i => g i.castSucc) j hi
        (fun k hk => ho _ (fun h => hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))))
      have h2 := ho (Fin.last n) (fun h => absurd (congrArg Fin.val h) (by simp; omega))
      omega

/-! ## D207 proof: Pieri chains -/

theorem d207_addBox_self {r : Nat} (μ : Fin r → Nat) (i : Fin r) : addBox r μ i i = μ i + 1 := by
  simp [addBox]

theorem d207_addBox_ne {r : Nat} (μ : Fin r → Nat) (i j : Fin r) (h : j ≠ i) :
    addBox r μ i j = μ j := by
  simp [addBox, h]

theorem d207_addBox_sum {r : Nat} (μ : Fin r → Nat) (i : Fin r) :
    finSumNat (addBox r μ i) = finSumNat μ + 1 :=
  d207_fs_update μ (addBox r μ i) i (d207_addBox_self μ i) (fun j h => d207_addBox_ne μ i j h)

theorem d207_le_addBox {r : Nat} (μ : Fin r → Nat) (i : Fin r) : ∀ j, μ j ≤ addBox r μ i j := by
  intro j
  by_cases h : j = i
  · subst h; rw [d207_addBox_self]; omega
  · rw [d207_addBox_ne μ i j h]; omega

theorem d207_pieri_fwd (r k : Nat) : ∀ (s : Nat) (μ ν : Fin r → Nat),
    0 < pieriMult r k s μ ν → (∀ i, μ i ≤ ν i) ∧ finSumNat ν = finSumNat μ + s := by
  intro s
  induction s with
  | zero =>
    intro μ ν h
    simp only [pieriMult] at h
    by_cases hd : ∀ i : Fin r, μ i = ν i
    · refine ⟨fun i => Nat.le_of_eq (hd i), ?_⟩
      have : μ = ν := funext hd
      subst this; rfl
    · simp [hd] at h
  | succ s ih =>
    intro μ ν h
    simp only [pieriMult] at h
    obtain ⟨i, hi⟩ := (d207_fs_pos_iff _).1 h
    by_cases hc : canAddBox r k μ i = true
    · rw [if_pos hc] at hi
      obtain ⟨h1, h2⟩ := ih _ _ hi
      refine ⟨fun j => Nat.le_trans (d207_le_addBox μ i j) (h1 j), ?_⟩
      rw [h2, d207_addBox_sum]; omega
    · rw [if_neg hc] at hi; exact absurd hi (Nat.lt_irrefl 0)

theorem d207_min_idx {r : Nat} (P : Fin r → Prop) :
    ∀ n, (∃ i : Fin r, i.val ≤ n ∧ P i) → ∃ i, P i ∧ ∀ j : Fin r, j.val < i.val → ¬ P j := by
  intro n
  induction n with
  | zero =>
    intro ⟨i, hi, hp⟩
    exact ⟨i, hp, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro ⟨i, hi, hp⟩
    by_cases h : ∃ j : Fin r, j.val ≤ n ∧ P j
    · exact ih h
    · refine ⟨i, hp, fun j hj hpj => h ⟨j, by omega, hpj⟩⟩

theorem d207_pieri_bwd (r k : Nat) : ∀ (s : Nat) (μ ν : Fin r → Nat),
    (∀ i j : Fin r, i.val ≤ j.val → μ j ≤ μ i) →
    (∀ i j : Fin r, i.val ≤ j.val → ν j ≤ ν i) → (∀ i, ν i ≤ k) →
    (∀ i, μ i ≤ ν i) → finSumNat ν = finSumNat μ + s → 0 < pieriMult r k s μ ν := by
  intro s
  induction s with
  | zero =>
    intro μ ν _ _ _ hle hs
    have he := d207_fs_eq_of_le μ ν hle (by omega)
    simp [pieriMult, he]
  | succ s ih =>
    intro μ ν hμ hν hk hle hs
    have hex : ∃ i : Fin r, i.val ≤ r ∧ μ i < ν i := by
      apply Classical.byContradiction
      intro hn
      have : ∀ i, ν i ≤ μ i := fun i => by
        apply Nat.le_of_not_lt; intro h'; exact hn ⟨i, Nat.le_of_lt i.isLt, h'⟩
      have := d207_fs_le ν μ this
      omega
    obtain ⟨i, hi, hmin⟩ := d207_min_idx (fun i => μ i < ν i) r hex
    have hc : canAddBox r k μ i = true := by
      simp only [canAddBox, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨Nat.le_trans hi (hk i), ?_⟩
      split
      · rename_i hpos
        simp only [decide_eq_true_eq]
        have hj := hmin ⟨i.val - 1, by omega⟩ (by simp; omega)
        have := hν ⟨i.val - 1, by omega⟩ i (by simp)
        have := hle ⟨i.val - 1, by omega⟩
        omega
      · rfl
    simp only [pieriMult]
    apply d207_fs_pos _ i
    rw [if_pos hc]
    apply ih
    · intro a b hab
      by_cases hb : b = i
      · subst hb
        rw [d207_addBox_self]
        by_cases ha : a = b
        · subst ha; rw [d207_addBox_self]; exact Nat.le_refl _
        · rw [d207_addBox_ne μ b a ha]
          have hlt : a.val < b.val := by
            have : a.val ≠ b.val := fun h => ha (Fin.ext h)
            omega
          simp only [canAddBox, Bool.and_eq_true, decide_eq_true_eq] at hc
          have hc2 := hc.2
          rw [if_pos (by omega : 0 < b.val)] at hc2
          simp only [decide_eq_true_eq] at hc2
          have := hμ a ⟨b.val - 1, by omega⟩ (by simp; omega)
          omega
      · rw [d207_addBox_ne μ i b hb]
        have := d207_le_addBox μ i a
        have := hμ a b hab
        omega
    · exact hν
    · exact hk
    · intro j
      by_cases hj : j = i
      · subst hj; rw [d207_addBox_self]; omega
      · rw [d207_addBox_ne μ i j hj]; exact hle j
    · rw [d207_addBox_sum]; omega

theorem d207_part2 : ∀ (r k s : Nat) (μ ν : Part r k),
      0 < pieriMult r k s μ.row ν.row ↔
        Contains μ ν ∧ partWeight ν = partWeight μ + s := by
  intro r k s μ ν
  constructor
  · intro h
    exact d207_pieri_fwd r k s μ.row ν.row h
  · intro ⟨h1, h2⟩
    exact d207_pieri_bwd r k s μ.row ν.row μ.anti ν.anti ν.bound h1 h2

/-! ## D207 proof: range sums and branching coefficients -/

theorem d207_rec_pos (lo : Nat) (g : Nat → Nat) : ∀ n : Nat,
    0 < (Nat.rec (motive := fun _ => Nat) (g lo) (fun d acc => acc + g (lo + d + 1)) n) ↔
      ∃ v, lo ≤ v ∧ v ≤ lo + n ∧ 0 < g v := by
  intro n
  induction n with
  | zero =>
    constructor
    · intro h; exact ⟨lo, Nat.le_refl _, by omega, h⟩
    · intro ⟨v, h1, h2, h3⟩
      have : v = lo := by omega
      subst this; exact h3
  | succ n ih =>
    show 0 < (Nat.rec (motive := fun _ => Nat) (g lo) (fun d acc => acc + g (lo + d + 1)) n)
        + g (lo + n + 1) ↔ _
    constructor
    · intro h
      by_cases hg : 0 < g (lo + n + 1)
      · exact ⟨_, by omega, by omega, hg⟩
      · obtain ⟨v, h1, h2, h3⟩ := ih.1 (by omega)
        exact ⟨v, h1, by omega, h3⟩
    · intro ⟨v, h1, h2, h3⟩
      by_cases hv : v = lo + n + 1
      · subst hv; omega
      · have := ih.2 ⟨v, h1, by omega, h3⟩
        omega

theorem d207_sr_pos (lo hi : Nat) (g : Nat → Nat) :
    0 < sumRange lo hi g ↔ ∃ v, lo ≤ v ∧ v ≤ hi ∧ 0 < g v := by
  unfold sumRange
  by_cases h : lo ≤ hi
  · rw [if_pos h, d207_rec_pos]
    have : lo + (hi - lo) = hi := by omega
    rw [this]
  · rw [if_neg h]
    constructor
    · intro h'; exact absurd h' (Nat.lt_irrefl 0)
    · intro ⟨v, h1, h2, _⟩; omega

theorem d207_rec_single (lo : Nat) (g : Nat → Nat) (a : Nat) (hg : ∀ v, v ≠ a → g v = 0) :
    ∀ n : Nat,
    (Nat.rec (motive := fun _ => Nat) (g lo) (fun d acc => acc + g (lo + d + 1)) n) =
      if lo ≤ a ∧ a ≤ lo + n then g a else 0 := by
  intro n
  induction n with
  | zero =>
    show g lo = _
    by_cases h : lo = a
    · subst h; simp
    · rw [hg lo h, if_neg (by omega)]
  | succ n ih =>
    show (Nat.rec (motive := fun _ => Nat) (g lo) (fun d acc => acc + g (lo + d + 1)) n)
        + g (lo + n + 1) = _
    rw [ih]
    by_cases h : lo + n + 1 = a
    · subst h
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    · rw [hg _ h]
      by_cases h2 : lo ≤ a ∧ a ≤ lo + n
      · rw [if_pos h2, if_pos (by omega)]; rfl
      · rw [if_neg h2, if_neg (by omega)]

theorem d207_sr_single (lo hi : Nat) (g : Nat → Nat) (a : Nat) (hg : ∀ v, v ≠ a → g v = 0) :
    sumRange lo hi g = if lo ≤ a ∧ a ≤ hi then g a else 0 := by
  unfold sumRange
  by_cases h : lo ≤ hi
  · rw [if_pos h, d207_rec_single lo g a hg]
    have : lo + (hi - lo) = hi := by omega
    rw [this]
  · rw [if_neg h, if_neg (by omega)]

theorem d207_aux_succ (r kX kY d : Nat) (lam : Part (r + 1) kY) (lam' : Part r kX)
    (j : Nat) (hj : j + 1 ≤ r) (μ : Fin r → Nat) :
    branchCoeffAux r kX kY d lam lam' (j + 1) hj μ =
      sumRange (lam.row ⟨j + 1, Nat.succ_lt_succ hj⟩) (min (lam.row ⟨j, Nat.lt_succ_of_lt hj⟩) kX)
        (fun v => branchCoeffAux r kX kY d lam lam' j (Nat.le_of_lt hj)
          (fun t => if t.val = j then v else μ t)) := rfl

theorem d207_aux_pos (r kX kY d : Nat) (lam : Part (r + 1) kY) (lam' : Part r kX) :
    ∀ (rem : Nat) (hrem : rem ≤ r) (μ : Fin r → Nat),
    0 < branchCoeffAux r kX kY d lam lam' rem hrem μ ↔
      ∃ ν : Fin r → Nat, (∀ t : Fin r, rem ≤ t.val → ν t = μ t) ∧
        (∀ t : Fin r, t.val < rem → lam.row t.succ ≤ ν t ∧ ν t ≤ min (lam.row t.castSucc) kX) ∧
        0 < branchCoeffAux r kX kY d lam lam' 0 (Nat.zero_le _) ν := by
  intro rem
  induction rem with
  | zero =>
    intro hrem μ
    constructor
    · intro h
      exact ⟨μ, fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero _), h⟩
    · intro ⟨ν, h1, _, h3⟩
      have : ν = μ := funext fun t => h1 t (Nat.zero_le _)
      subst this; exact h3
  | succ j ih =>
    intro hrem μ
    rw [d207_aux_succ, d207_sr_pos]
    constructor
    · intro ⟨v, hv1, hv2, hv3⟩
      obtain ⟨ν, h1, h2, h3⟩ := (ih (Nat.le_of_lt hrem) _).1 hv3
      refine ⟨ν, ?_, ?_, h3⟩
      · intro t ht
        rw [h1 t (by omega)]
        simp only [if_neg (show t.val ≠ j by omega)]
      · intro t ht
        by_cases htj : t.val = j
        · have e1 := h1 t (by omega)
          simp only [htj, if_true] at e1
          rw [e1]
          have ea : t.succ = ⟨j + 1, Nat.succ_lt_succ hrem⟩ := Fin.ext (by simp [htj])
          have eb : t.castSucc = ⟨j, Nat.lt_succ_of_lt hrem⟩ := Fin.ext (by simp [htj])
          rw [ea, eb]
          exact ⟨hv1, hv2⟩
        · exact h2 t (by omega)
    · intro ⟨ν, h1, h2, h3⟩
      have hjr : j < r := hrem
      refine ⟨ν ⟨j, hjr⟩, ?_, ?_, ?_⟩
      · have := (h2 ⟨j, hjr⟩ (by simp)).1
        exact this
      · exact (h2 ⟨j, hjr⟩ (by simp)).2
      · apply (ih (Nat.le_of_lt hrem) _).2
        refine ⟨ν, ?_, fun t ht => h2 t (by omega), h3⟩
        intro t ht
        by_cases htj : t.val = j
        · simp only [htj, if_true]
          exact congrArg ν (Fin.ext htj)
        · simp only [if_neg htj]
          exact h1 t (by omega)

theorem d207_base_eq (r kX kY d : Nat) (lam : Part (r + 1) kY) (lam' : Part r kX)
    (ν : Fin r → Nat) :
    branchCoeffAux r kX kY d lam lam' 0 (Nat.zero_le _) ν =
      if finSumNat ν ≤ partWeight lam then
        (d ^ (partWeight lam - finSumNat ν)) * pieriMult r kX (partWeight lam - finSumNat ν) ν lam'.row
      else 0 := rfl

theorem d207_aux0 (r kX kY : Nat) (lam : Part (r + 1) kY) (lam' : Part r kX) :
    ∀ (rem : Nat) (hrem : rem ≤ r) (μ : Fin r → Nat),
    branchCoeffAux r kX kY 0 lam lam' rem hrem μ = 0 ∨
      (branchCoeffAux r kX kY 0 lam lam' rem hrem μ = 1 ∧
        ∀ t : Fin r, rem ≤ t.val → μ t = lam'.row t) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem μ
    rw [d207_base_eq]
    by_cases h1 : finSumNat μ ≤ partWeight lam
    · rw [if_pos h1]
      cases hx : partWeight lam - finSumNat μ with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul, pieriMult]
        by_cases hd : ∀ i : Fin r, μ i = lam'.row i
        · right; simp [hd]
        · left; simp [hd]
      | succ x =>
        left; simp
    · left; rw [if_neg h1]
  | succ j ih =>
    intro hrem μ
    have hjr : j < r := hrem
    rw [d207_aux_succ]
    rw [d207_sr_single _ _ _ (lam'.row ⟨j, hjr⟩)]
    · split
      · rcases ih (Nat.le_of_lt hrem) (fun t => if t.val = j then lam'.row ⟨j, hjr⟩ else μ t) with h | ⟨h1, h2⟩
        · left; exact h
        · right
          refine ⟨h1, fun t ht => ?_⟩
          have := h2 t (by omega)
          simp only [if_neg (show t.val ≠ j by omega)] at this
          exact this
      · left; rfl
    · intro v hv
      rcases ih (Nat.le_of_lt hrem) (fun t => if t.val = j then v else μ t) with h | ⟨_, h2⟩
      · exact h
      · have := h2 ⟨j, hjr⟩ (by simp)
        simp at this
        exact absurd this hv

theorem d207_pw_succ {r k : Nat} (lam : Part (r + 1) k) :
    partWeight lam = finSumNat (fun i : Fin r => lam.row i.castSucc) + lam.row (Fin.last r) := rfl

theorem d207_bc_pos (r kX kY d : Nat) (lam : Part (r + 1) kY) (lam' : Part r kX) :
    0 < branchCoeff r kX kY d lam lam' ↔
      ∃ ν : Fin r → Nat,
        (∀ t : Fin r, lam.row t.succ ≤ ν t ∧ ν t ≤ min (lam.row t.castSucc) kX) ∧
        finSumNat ν ≤ partWeight lam ∧ 0 < d ^ (partWeight lam - finSumNat ν) ∧
        0 < pieriMult r kX (partWeight lam - finSumNat ν) ν lam'.row := by
  unfold branchCoeff
  rw [d207_aux_pos]
  constructor
  · intro ⟨ν, _, h2, h3⟩
    rw [d207_base_eq] at h3
    by_cases hw : finSumNat ν ≤ partWeight lam
    · rw [if_pos hw] at h3
      have h4 := Nat.mul_ne_zero_iff.1 (Nat.pos_iff_ne_zero.1 h3)
      exact ⟨ν, fun t => h2 t t.isLt, hw, Nat.pos_iff_ne_zero.2 h4.1, Nat.pos_iff_ne_zero.2 h4.2⟩
    · rw [if_neg hw] at h3; exact absurd h3 (Nat.lt_irrefl 0)
  · intro ⟨ν, h1, hw, hd, hp⟩
    refine ⟨ν, fun t ht => absurd t.isLt (by omega), fun t _ => h1 t, ?_⟩
    rw [d207_base_eq, if_pos hw]
    exact Nat.mul_pos hd hp

theorem d207_part4 : ∀ (r n m d : Nat) (_ : r < n) (_ : n < m) (_ : 0 < d)
    (lam : Part (r + 1) (m - (r + 1))) (lam' : Part r (n - r)),
    0 < branchCoeff r (n - r) (m - (r + 1)) d lam lam' ↔
      partWeight lam' = partWeight lam ∧ ∀ i : Fin r, lam.row i.succ ≤ lam'.row i := by
  intro r n m d _ _ hd lam lam'
  rw [d207_bc_pos]
  constructor
  · intro ⟨ν, h1, hw, _, hp⟩
    obtain ⟨hle, hs⟩ := d207_pieri_fwd _ _ _ _ _ hp
    refine ⟨?_, fun i => Nat.le_trans (h1 i).1 (hle i)⟩
    show finSumNat lam'.row = partWeight lam
    omega
  · intro ⟨hw, hi⟩
    have hν : ∀ t : Fin r, lam.row t.succ ≤ lam'.row t := hi
    have hs := d207_fs_le (fun t : Fin r => lam.row t.succ) lam'.row hν
    have hw' : finSumNat lam'.row = partWeight lam := hw
    refine ⟨fun t => lam.row t.succ, ?_, by omega, Nat.pow_pos hd, ?_⟩
    · intro t
      refine ⟨Nat.le_refl _, ?_⟩
      show lam.row t.succ ≤ min (lam.row t.castSucc) (n - r)
      have := lam.anti t.castSucc t.succ (by simp)
      have := lam'.bound t
      have := hν t
      omega
    · apply d207_pieri_bwd
      · intro a b hab
        exact lam.anti a.succ b.succ (by simp; omega)
      · exact lam'.anti
      · exact lam'.bound
      · exact hν
      · omega

theorem d207_part3 : ∀ (r n m : Nat) (_ : r < n) (_ : n < m)
        (lam : Part (r + 1) (m - (r + 1))) (lam' : Part r (n - r)),
      (0 < branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' ↔
        lam.row (Fin.last r) = 0 ∧ ∀ i : Fin r, lam'.row i = lam.row i.castSucc) ∧
      (0 < branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' →
        branchCoeff r (n - r) (m - (r + 1)) 0 lam lam' = 1) := by
  intro r n m _ _ lam lam'
  refine ⟨?_, ?_⟩
  · rw [d207_bc_pos]
    constructor
    · intro ⟨ν, h1, hw, hd, hp⟩
      have hz : partWeight lam - finSumNat ν = 0 := by
        cases hx : partWeight lam - finSumNat ν with
        | zero => rfl
        | succ x => rw [hx] at hd; simp at hd
      rw [hz] at hp
      obtain ⟨hle, hs⟩ := d207_pieri_fwd _ _ _ _ _ hp
      have he := d207_fs_eq_of_le ν lam'.row hle (by omega)
      have hl1 : ∀ t : Fin r, lam'.row t ≤ lam.row t.castSucc := fun t => by
        have := (h1 t).2; rw [← he t]; omega
      have hs2 := d207_fs_le _ _ hl1
      rw [d207_pw_succ] at hz hw
      have hs3 : finSumNat lam'.row = finSumNat ν := by rw [funext he]
      have hlast : lam.row (Fin.last r) = 0 := by omega
      refine ⟨hlast, d207_fs_eq_of_le _ _ hl1 (by omega)⟩
    · intro ⟨hlast, he⟩
      have hw : finSumNat lam'.row = partWeight lam := by
        rw [d207_pw_succ, hlast, Nat.add_zero, funext he]
      refine ⟨lam'.row, ?_, by omega, ?_, ?_⟩
      · intro t
        rw [he t]
        refine ⟨lam.anti t.castSucc t.succ (by simp), ?_⟩
        have := lam'.bound t
        rw [he t] at this
        omega
      · rw [hw, Nat.sub_self]; decide
      · rw [hw, Nat.sub_self]
        apply d207_pieri_bwd
        · exact lam'.anti
        · exact lam'.anti
        · exact lam'.bound
        · intro i; exact Nat.le_refl _
        · rfl
  · intro h
    unfold branchCoeff at h ⊢
    rcases d207_aux0 r (n - r) (m - (r + 1)) lam lam' r (Nat.le_refl r) (fun _ => 0) with h0 | ⟨h1, _⟩
    · rw [h0] at h; exact absurd h (Nat.lt_irrefl 0)
    · exact h1

theorem d207_part5 :
    (branchCoeff 2 3 3 0 lam210 mu21 = 1 ∧
     branchCoeff 2 3 3 0 lam111 mu21 = 0 ∧
     branchCoeff 2 3 3 1 lam111 mu21 = 1 ∧
     branchCoeff 2 3 3 1 lam210 mu21 = 5 ∧
     branchCoeff 2 3 3 1 lam210 mu30 = 2 ∧
     branchCoeff 2 3 3 1 lam111 mu30 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## D207 proof: SSYT branching bijection (strip the largest entry) -/

theorem d207_entry_congr {r k : Nat} {lam : Part r k} (T : SSYT lam) (i1 i2 : Fin r)
    (e : i1 = i2) (j : Nat) (h1 : j < lam.row i1) (h2 : j < lam.row i2) :
    T.entry i1 j h1 = T.entry i2 j h2 := by
  subst e; rfl

theorem d207_ssyt_ext {r k : Nat} {lam : Part r k} (T1 T2 : SSYT lam)
    (h : ∀ i j hj, (T1.entry i j hj).val = (T2.entry i j hj).val) : T1 = T2 := by
  cases T1 with
  | mk e1 m1 c1 =>
    cases T2 with
    | mk e2 m2 c2 =>
      have : e1 = e2 := funext fun i => funext fun j => funext fun hj => Fin.ext (h i j hj)
      subst this
      rfl

theorem d207_cnt_succ {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin (r + 1))
    (m : Nat) (hm : m + 1 ≤ lam.row i) :
    countLtRow T i (m + 1) hm =
      countLtRow T i m (Nat.le_of_lt hm) + if (T.entry i m hm).val < r then 1 else 0 := rfl

theorem d207_cnt_le {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin (r + 1)) :
    ∀ (m : Nat) (hm : m ≤ lam.row i), countLtRow T i m hm ≤ m := by
  intro m
  induction m with
  | zero => intro _; exact Nat.le_refl _
  | succ m ih =>
    intro hm
    rw [d207_cnt_succ]
    have := ih (Nat.le_of_lt hm)
    split <;> omega

theorem d207_cnt_prefix {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin (r + 1)) :
    ∀ (m : Nat) (hm : m ≤ lam.row i) (j : Nat) (hj : j < lam.row i), j < m →
      ((T.entry i j hj).val < r ↔ j < countLtRow T i m hm) := by
  intro m
  induction m with
  | zero => intro _ j _ h; exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro hm j hj hjm
    rw [d207_cnt_succ]
    have hle := d207_cnt_le T i m (Nat.le_of_lt hm)
    by_cases hP : (T.entry i m hm).val < r
    · rw [if_pos hP]
      have hall : ∀ j' (hj' : j' < lam.row i), j' ≤ m → (T.entry i j' hj').val < r := by
        intro j' hj' hle'
        have := T.row_mono i j' m hj' hm hle'
        omega
      have hcm : countLtRow T i m (Nat.le_of_lt hm) = m := by
        cases m with
        | zero => rfl
        | succ m' =>
          have := (ih (Nat.le_of_lt hm) m' (by omega) (by omega)).1 (hall m' (by omega) (by omega))
          omega
      have := hall j hj (by omega)
      constructor
      · intro _; omega
      · intro _; exact this
    · rw [if_neg hP]
      by_cases hjm' : j < m
      · exact ih (Nat.le_of_lt hm) j hj hjm'
      · have hje : j = m := by omega
        subst hje
        constructor
        · intro h; exact absurd h hP
        · intro h; omega

theorem d207_cnt_min {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin (r + 1)) (a : Nat)
    (ha : ∀ j (hj : j < lam.row i), (T.entry i j hj).val < r ↔ j < a) :
    ∀ (m : Nat) (hm : m ≤ lam.row i), countLtRow T i m hm = min m a := by
  intro m
  induction m with
  | zero => intro _; simp [countLtRow]
  | succ m ih =>
    intro hm
    rw [d207_cnt_succ, ih]
    have := ha m hm
    by_cases h : m < a
    · rw [if_pos (this.2 h)]; omega
    · rw [if_neg (fun h' => h (this.1 h'))]; omega

theorem d207_entry_ge {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    ∀ (n : Nat) (i : Fin (r + 1)) (j : Nat) (hj : j < lam.row i), i.val = n →
      n ≤ (T.entry i j hj).val := by
  intro n
  induction n with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro i j hj hi
    have hn : n < r + 1 := by have := i.isLt; omega
    have hlt : j < lam.row ⟨n, hn⟩ := by
      have := lam.anti ⟨n, hn⟩ i (by simp; omega)
      omega
    have h1 := ih ⟨n, hn⟩ j hlt rfl
    have h2 := T.col_strict ⟨n, hn⟩ i j hlt hj (by simp; omega)
    omega

theorem d207_entry_last {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (j : Nat)
    (hj : j < lam.row (Fin.last r)) : (T.entry (Fin.last r) j hj).val = r := by
  have := d207_entry_ge T r (Fin.last r) j hj (by simp)
  have := (T.entry (Fin.last r) j hj).isLt
  omega

/-- Row lengths of the stripped tableau. -/
def d207_muRow {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) : Fin r → Nat :=
  fun i => countLtRow T i.castSucc (lam.row i.castSucc) (Nat.le_refl _)

theorem d207_mu_le {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin r) :
    d207_muRow T i ≤ lam.row i.castSucc :=
  d207_cnt_le T i.castSucc _ _

theorem d207_mu_ge {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin r) :
    lam.row i.succ ≤ d207_muRow T i := by
  apply Nat.le_of_not_lt
  intro h
  have hs := lam.anti i.castSucc i.succ (by simp)
  have hj1 : d207_muRow T i < lam.row i.castSucc := by omega
  have h2 := T.col_strict i.castSucc i.succ (d207_muRow T i) hj1 h (by simp)
  have h3 := (T.entry i.succ (d207_muRow T i) h).isLt
  have h4 := (d207_cnt_prefix T i.castSucc (lam.row i.castSucc) (Nat.le_refl _)
    (d207_muRow T i) hj1 hj1).1 (by omega)
  exact Nat.lt_irrefl _ h4

theorem d207_mu_prefix {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) (i : Fin r) (j : Nat)
    (hj : j < lam.row i.castSucc) :
    (T.entry i.castSucc j hj).val < r ↔ j < d207_muRow T i :=
  d207_cnt_prefix T i.castSucc _ _ j hj hj

/-- The stripped shape `μ`. -/
def d207_mu {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) : Part r k where
  row := d207_muRow T
  anti := by
    intro a b hab
    by_cases h : a.val = b.val
    · have : a = b := Fin.ext h
      subst this; exact Nat.le_refl _
    · have h1 := d207_mu_le T b
      have h2 := lam.anti a.succ b.castSucc (by simp; omega)
      have h3 := d207_mu_ge T a
      omega
  bound := by
    intro i
    have := d207_mu_le T i
    have := lam.bound i.castSucc
    omega

theorem d207_mu_inter {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    Interlaces (d207_mu T) lam :=
  fun i => ⟨d207_mu_ge T i, d207_mu_le T i⟩

/-- The stripped tableau `T'` of shape `μ` with entries in `Fin r`. -/
def d207_strip {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) : SSYT (d207_mu T) where
  entry := fun i j h =>
    ⟨(T.entry i.castSucc j (Nat.lt_of_lt_of_le h (d207_mu_le T i))).val,
      (d207_mu_prefix T i j _).2 h⟩
  row_mono := by
    intro i j₁ j₂ h₁ h₂ hle
    exact T.row_mono i.castSucc j₁ j₂ _ _ hle
  col_strict := by
    intro i₁ i₂ j h₁ h₂ hlt
    exact T.col_strict i₁.castSucc i₂.castSucc j _ _ hlt

/-- Forward map. -/
def d207_toPair {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val :=
  ⟨⟨d207_mu T, d207_mu_inter T⟩, d207_strip T⟩

/-- Entries of the glued tableau. -/
def d207_ofEntry {r k : Nat} (μ : Part r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat) : Fin (r + 1) :=
  if hi : i.val < r then
    (if hj : j < μ.row ⟨i.val, hi⟩ then (T'.entry ⟨i.val, hi⟩ j hj).castSucc else Fin.last r)
  else Fin.last r

theorem d207_ofEntry_lt {r k : Nat} (μ : Part r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat)
    (hi : i.val < r) (hj : j < μ.row ⟨i.val, hi⟩) :
    (d207_ofEntry μ T' i j).val = (T'.entry ⟨i.val, hi⟩ j hj).val := by
  unfold d207_ofEntry
  rw [dif_pos hi, dif_pos hj]
  rfl

theorem d207_ofEntry_ge {r k : Nat} (μ : Part r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat)
    (hi : i.val < r) (hj : ¬ j < μ.row ⟨i.val, hi⟩) :
    (d207_ofEntry μ T' i j).val = r := by
  unfold d207_ofEntry
  rw [dif_pos hi, dif_neg hj]
  rfl

theorem d207_ofEntry_last {r k : Nat} (μ : Part r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat)
    (hi : ¬ i.val < r) : (d207_ofEntry μ T' i j).val = r := by
  unfold d207_ofEntry
  rw [dif_neg hi]
  rfl

theorem d207_ofEntry_le {r k : Nat} (μ : Part r k) (T' : SSYT μ) (i : Fin (r + 1)) (j : Nat) :
    (d207_ofEntry μ T' i j).val ≤ r := by
  have := (d207_ofEntry μ T' i j).isLt
  omega

/-- Backward map: glue the largest entry back. -/
def d207_ofPair {r k : Nat} {lam : Part (r + 1) k}
    (P : Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val) : SSYT lam where
  entry := fun i j _ => d207_ofEntry P.1.val P.2 i j
  row_mono := by
    intro i j₁ j₂ h₁ h₂ hle
    by_cases hi : i.val < r
    · by_cases hb : j₂ < P.1.val.row ⟨i.val, hi⟩
      · have ha : j₁ < P.1.val.row ⟨i.val, hi⟩ := by omega
        rw [d207_ofEntry_lt _ _ _ _ hi ha, d207_ofEntry_lt _ _ _ _ hi hb]
        exact P.2.row_mono _ _ _ ha hb hle
      · rw [d207_ofEntry_ge _ _ _ _ hi hb]
        exact d207_ofEntry_le _ _ _ _
    · rw [d207_ofEntry_last _ _ _ _ hi, d207_ofEntry_last _ _ _ _ hi]
      exact Nat.le_refl _
  col_strict := by
    intro i₁ i₂ j h₁ h₂ hlt
    have hi1 : i₁.val < r := by have := i₂.isLt; omega
    have hint := (P.1.property ⟨i₁.val, hi1⟩).1
    have han := lam.anti (Fin.succ ⟨i₁.val, hi1⟩) i₂ (by simp; omega)
    have hj1 : j < P.1.val.row ⟨i₁.val, hi1⟩ := by omega
    rw [d207_ofEntry_lt _ _ _ _ hi1 hj1]
    by_cases hi2 : i₂.val < r
    · by_cases hj2 : j < P.1.val.row ⟨i₂.val, hi2⟩
      · rw [d207_ofEntry_lt _ _ _ _ hi2 hj2]
        exact P.2.col_strict _ _ _ hj1 hj2 hlt
      · rw [d207_ofEntry_ge _ _ _ _ hi2 hj2]
        exact (P.2.entry _ _ hj1).isLt
    · rw [d207_ofEntry_last _ _ _ _ hi2]
      exact (P.2.entry _ _ hj1).isLt

theorem d207_of_to {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    d207_ofPair (d207_toPair T) = T := by
  apply d207_ssyt_ext
  intro i j hj
  show (d207_ofEntry (d207_mu T) (d207_strip T) i j).val = _
  by_cases hi : i.val < r
  · have hci : (⟨i.val, hi⟩ : Fin r).castSucc = i := Fin.ext rfl
    have hj' : j < lam.row (⟨i.val, hi⟩ : Fin r).castSucc := by rw [hci]; exact hj
    by_cases hm : j < (d207_mu T).row ⟨i.val, hi⟩
    · rw [d207_ofEntry_lt _ _ _ _ hi hm]
      show (T.entry (⟨i.val, hi⟩ : Fin r).castSucc j _).val = _
      rw [d207_entry_congr T _ i hci j _ hj]
    · rw [d207_ofEntry_ge _ _ _ _ hi hm]
      have h1 : ¬ (T.entry (⟨i.val, hi⟩ : Fin r).castSucc j hj').val < r :=
        fun h => hm ((d207_mu_prefix T ⟨i.val, hi⟩ j hj').1 h)
      rw [d207_entry_congr T _ i hci j _ hj] at h1
      have := (T.entry i j hj).isLt
      omega
  · rw [d207_ofEntry_last _ _ _ _ hi]
    have hil : i = Fin.last r := Fin.ext (by have := i.isLt; simp; omega)
    subst hil
    rw [d207_entry_last]

theorem d207_sigma_ext {r k : Nat} {lam : Part (r + 1) k}
    (P Q : Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val)
    (h : P.1.val.row = Q.1.val.row)
    (he : ∀ i j h1 h2, (P.2.entry i j h1).val = (Q.2.entry i j h2).val) : P = Q := by
  obtain ⟨⟨⟨row1, a1, b1⟩, i1⟩, T1⟩ := P
  obtain ⟨⟨⟨row2, a2, b2⟩, i2⟩, T2⟩ := Q
  simp only at h
  subst h
  have : T1 = T2 := d207_ssyt_ext T1 T2 (fun i j hj => he i j hj hj)
  subst this
  rfl

theorem d207_to_of {r k : Nat} {lam : Part (r + 1) k}
    (P : Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val) :
    d207_toPair (d207_ofPair P) = P := by
  have hrow : ∀ i : Fin r, d207_muRow (d207_ofPair P) i = P.1.val.row i := by
    intro i
    have hle := (P.1.property i).2
    unfold d207_muRow
    rw [d207_cnt_min (d207_ofPair P) i.castSucc (P.1.val.row i)]
    · omega
    · intro j hj
      show (d207_ofEntry P.1.val P.2 i.castSucc j).val < r ↔ _
      have hi : i.castSucc.val < r := i.isLt
      by_cases hm : j < P.1.val.row i
      · rw [d207_ofEntry_lt _ _ _ _ hi hm]
        exact ⟨fun _ => hm, fun _ => (P.2.entry _ _ hm).isLt⟩
      · rw [d207_ofEntry_ge _ _ _ _ hi hm]
        exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h hm⟩
  apply d207_sigma_ext
  · exact funext hrow
  · intro i j h1 h2
    show (d207_ofEntry P.1.val P.2 i.castSucc j).val = _
    have hi : i.castSucc.val < r := i.isLt
    rw [d207_ofEntry_lt _ _ _ _ hi h2]
    rfl

theorem d207_count_last {r k : Nat} {lam : Part (r + 1) k} (T : SSYT lam) :
    countLastEntry T = partWeight lam - partWeight (d207_mu T) := by
  unfold countLastEntry
  rw [d207_fs_succ]
  have h0 : countLtRow T (Fin.last r) (lam.row (Fin.last r)) (Nat.le_refl _) = 0 := by
    rw [d207_cnt_min T (Fin.last r) 0]
    · omega
    · intro j hj
      rw [d207_entry_last]
      exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (Nat.not_lt_zero _)⟩
  rw [h0, d207_pw_succ]
  have := d207_fs_sub (fun i : Fin r => lam.row i.castSucc) (d207_muRow T) (d207_mu_le T)
  show finSumNat (fun i : Fin r => lam.row i.castSucc - d207_muRow T i) + (lam.row (Fin.last r) - 0) =
    finSumNat (fun i : Fin r => lam.row i.castSucc) + lam.row (Fin.last r) - finSumNat (d207_muRow T)
  omega

theorem d207_part1 : ∀ (r k : Nat) (lam : Part (r + 1) k),
      ∃ (toPair : SSYT lam → Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val)
        (ofPair : (Σ μ : { μ : Part r k // Interlaces μ lam }, SSYT μ.val) → SSYT lam),
        (∀ T, ofPair (toPair T) = T) ∧
        (∀ P, toPair (ofPair P) = P) ∧
        (∀ T, partWeight (toPair T).1.val ≤ partWeight lam ∧
              countLastEntry T = partWeight lam - partWeight (toPair T).1.val) := by
  intro r k lam
  refine ⟨d207_toPair, d207_ofPair, d207_of_to, d207_to_of, fun T => ⟨?_, d207_count_last T⟩⟩
  show finSumNat (d207_muRow T) ≤ partWeight lam
  rw [d207_pw_succ]
  have := d207_fs_le _ _ (d207_mu_le T)
  omega

theorem d207_all : type_of% @main :=
  ⟨d207_part1, d207_part2, d207_part3, d207_part4, d207_part5⟩

end OMA.S_mo_168141

theorem OMA.solution : type_of% @OMA.S_mo_168141.main := OMA.S_mo_168141.d207_all
