import OMAStatements.S_mo_260002

/-!
# Proof of mo-260002

* Emptiness: a (classical) decision function.
* Regular basis: every accepting run from a state is cut, by König's lemma on the binary tree
  of nodes not yet revisiting an accepting state, into blocks of a uniform depth `D` each
  containing an accepting state; restarting a chosen witness run at the end of every block
  gives a tree and run produced by a finite machine (state = current witness state and
  position in the block, encoded in `Fin (n * 2^D)`).
* Closure: disjoint union of states, product with a flag (Büchi intersection), and guessing
  the preimage letter (projection).
* Obstruction: a nondeterministic automaton guessing the path to a `1`, a deterministic one
  for the complement, and no deterministic automaton for `L_{∃1}`: changing the label of a
  node off a rejecting branch of the all-`0` tree does not change the run on that branch.
-/
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Basic lemmas -/

theorem branchPrefix_succ (π : Nat → Bool) (k : Nat) :
    branchPrefix π (k + 1) = branchPrefix π k ++ [π k] := rfl

theorem branchPrefix_length (π : Nat → Bool) (k : Nat) : (branchPrefix π k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [branchPrefix_succ, ih]

/-- Build a branch by iterating a choice function on nodes. -/
def pathOf (ch : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => pathOf ch k ++ [ch (pathOf ch k)]

theorem branchPrefix_pathOf (ch : List Bool → Bool) (k : Nat) :
    branchPrefix (fun i => ch (pathOf ch i)) k = pathOf ch k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [branchPrefix_succ, ih]; rfl

theorem snoc_ind {α : Type} {P : List α → Prop} (h0 : P [])
    (hs : ∀ w b, P w → P (w ++ [b])) : ∀ w, P w := by
  have key : ∀ l : List α, P l.reverse := by
    intro l
    induction l with
    | nil => exact h0
    | cons b l ih => rw [List.reverse_cons]; exact hs _ _ ih
  intro w
  have := key w.reverse
  rwa [List.reverse_reverse] at this

/-! ### Part 1 -/

open Classical in
theorem part1 : ∃ decideNonEmpty : BuchiTreeAuto → Bool,
    ∀ A : BuchiTreeAuto, decideNonEmpty A = true ↔ ∃ t : InfTree A.numAlpha, Lang A t :=
  ⟨fun A => decide (∃ t : InfTree A.numAlpha, Lang A t), fun _ => decide_eq_true_iff⟩

/-! ### Deterministic runs -/

theorem go_cons (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (pref : List Bool)
    (q : Fin D.numStates) (b : Bool) (rest : List Bool) :
    detRun.go D t pref q (b :: rest) =
      detRun.go D t (pref ++ [b])
        (if b then (D.delta q (t pref)).2 else (D.delta q (t pref)).1) rest := rfl

theorem go_append (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) :
    ∀ (rest : List Bool) (pref : List Bool) (q : Fin D.numStates) (b : Bool),
    detRun.go D t pref q (rest ++ [b]) =
      (if b then (D.delta (detRun.go D t pref q rest) (t (pref ++ rest))).2
        else (D.delta (detRun.go D t pref q rest) (t (pref ++ rest))).1) := by
  intro rest
  induction rest with
  | nil => intro pref q b; simp [detRun.go]
  | cons c rest ih =>
    intro pref q b
    rw [List.cons_append, go_cons, go_cons, ih]
    simp

theorem detRun_eq (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) :
    detRun D t w = detRun.go D t [] D.q0 w := by
  cases w <;> rfl

theorem detRun_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) (b : Bool) :
    detRun D t (w ++ [b]) =
      (if b then (D.delta (detRun D t w) (t w)).2 else (D.delta (detRun D t w) (t w)).1) := by
  rw [detRun_eq, detRun_eq, go_append]
  rfl

theorem detRun_nil (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) : detRun D t [] = D.q0 := rfl

theorem take_snoc_lt {α : Type} (w : List α) (b : α) (i : Nat) (h : i ≤ w.length) :
    (w ++ [b]).take i = w.take i := List.take_append_of_le_length h

/-- `detRun` only depends on labels of proper prefixes. -/
theorem detRun_congr (D : DetBuchiTreeAuto) (t t' : InfTree D.numAlpha) :
    ∀ w : List Bool, (∀ i, i < w.length → t (w.take i) = t' (w.take i)) →
      detRun D t w = detRun D t' w := by
  refine snoc_ind (fun _ => rfl) ?_
  intro w b ih h
  have hw : t w = t' w := by
    have := h w.length (by simp)
    rwa [take_snoc_lt _ _ _ (Nat.le_refl _), List.take_length] at this
  rw [detRun_snoc, detRun_snoc, hw, ih (fun i hi => by
    have := h i (by simp; omega)
    rwa [take_snoc_lt _ _ _ (Nat.le_of_lt hi)] at this)]

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Part 6 -/

def existsAuto : BuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  init q := decide (q.val = 0)
  delta q a q1 q2 :=
    if q.val = 0 then
      (if a.val = 1 then decide (q1.val = 1 ∧ q2.val = 1)
       else decide ((q1.val = 0 ∧ q2.val = 1) ∨ (q1.val = 1 ∧ q2.val = 0)))
    else decide (q1.val = 1 ∧ q2.val = 1)
  acc q := decide (q.val = 1)

theorem take_prefix_len (π : Nat → Bool) (j i : Nat) (h : i ≤ j) :
    (branchPrefix π j).take i = branchPrefix π i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      exact List.take_of_length_le (by rw [branchPrefix_length]; exact Nat.le_refl _)
    · rw [branchPrefix_succ, take_snoc_lt _ _ _ (by rw [branchPrefix_length]; omega), ih (by omega)]

/-- A shortest node labelled `1`. -/
theorem min_one (t : InfTree 2) :
    ∀ n (w : List Bool), w.length = n → (t w).val = 1 →
      ∃ w', (t w').val = 1 ∧ ∀ i, i < w'.length → (t (w'.take i)).val ≠ 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hw h1
    by_cases hex : ∃ i, i < w.length ∧ (t (w.take i)).val = 1
    · obtain ⟨i, hi, hti⟩ := hex
      exact ih (w.take i).length (by rw [List.length_take]; omega) _ rfl hti
    · exact ⟨w, h1, fun i hi h => hex ⟨i, hi, h⟩⟩

open Classical in
theorem exists_lang (t : InfTree 2) :
    Lang existsAuto t ↔ ∃ w : List Bool, (t w).val = 1 := by
  constructor
  · intro hL
    apply Classical.byContradiction
    intro hno
    have hno' : ∀ w, (t w).val = 0 := by
      intro w
      have : (t w).val ≠ 1 := fun h => hno ⟨w, h⟩
      have := (t w).isLt
      omega
    obtain ⟨ρ, ⟨hinit, hrun⟩, hacc⟩ := hL
    let ch : List Bool → Bool := fun v => decide ((ρ (v ++ [false])).val ≠ 0)
    have key : ∀ k, (ρ (pathOf ch k)).val = 0 := by
      intro k
      induction k with
      | zero =>
        have := hinit
        simp [existsAuto] at this
        exact this
      | succ k ih =>
        have hd := hrun (pathOf ch k)
        have hd' : ((ρ (pathOf ch k ++ [false])).val = 0 ∧ (ρ (pathOf ch k ++ [true])).val = 1) ∨
            ((ρ (pathOf ch k ++ [false])).val = 1 ∧ (ρ (pathOf ch k ++ [true])).val = 0) := by
          simpa [existsAuto, ih, hno'] using hd
        show (ρ (pathOf ch k ++ [ch (pathOf ch k)])).val = 0
        by_cases h0 : (ρ (pathOf ch k ++ [false])).val = 0
        · have : ch (pathOf ch k) = false := decide_eq_false (fun h => h h0)
          rw [this]; exact h0
        · have : ch (pathOf ch k) = true := decide_eq_true h0
          rw [this]; omega
    obtain ⟨j, -, hj⟩ := hacc (fun i => ch (pathOf ch i)) 0
    rw [branchPrefix_pathOf] at hj
    simp [existsAuto, key j] at hj
  · rintro ⟨w, hw⟩
    obtain ⟨w', hw1, hmin⟩ := min_one t _ w rfl hw
    let ρ : List Bool → Fin 2 := fun v => if v <+: w' then 0 else 1
    have hpre : ∀ v b, v ++ [b] <+: w' → v <+: w' := fun v b h =>
      List.IsPrefix.trans (List.prefix_append _ _) h
    refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
    · simp [ρ, existsAuto, List.nil_prefix]
    · intro v
      by_cases hv : v <+: w'
      · by_cases heq : v = w'
        · subst heq
          have h0 : ¬ v ++ [false] <+: v := fun h => by
            have := h.length_le; simp at this; omega
          have h1 : ¬ v ++ [true] <+: v := fun h => by
            have := h.length_le; simp at this; omega
          simp [ρ, existsAuto, hw1, h0, h1]
        · obtain ⟨r, hr⟩ := hv
          cases r with
          | nil => simp at hr; exact absurd hr heq
          | cons c r =>
            have hvl : v.length < w'.length := by rw [← hr]; simp
            have hlab : (t v).val ≠ 1 := by
              have := hmin v.length hvl
              rwa [← hr, List.take_left] at this
            have hc : v ++ [c] <+: w' := ⟨r, by rw [← hr]; simp⟩
            have hnc : ¬ v ++ [!c] <+: w' := by
              intro h
              have e1 := List.prefix_iff_eq_take.mp hc
              have e2 := List.prefix_iff_eq_take.mp h
              simp only [List.length_append, List.length_singleton] at e1 e2
              rw [← e1] at e2
              simp at e2
            have hv0 : (t v).val = 0 := by have := (t v).isLt; omega
            cases c
            · have hnc' : ¬ v ++ [true] <+: w' := hnc
              simp [ρ, existsAuto, hv0, show v <+: w' from ⟨_, hr⟩, hc, hnc']
            · have hnc' : ¬ v ++ [false] <+: w' := hnc
              simp [ρ, existsAuto, hv0, show v <+: w' from ⟨_, hr⟩, hc, hnc']
      · have h0 : ¬ v ++ [false] <+: w' := fun h => hv (hpre _ _ h)
        have h1 : ¬ v ++ [true] <+: w' := fun h => hv (hpre _ _ h)
        simp [ρ, existsAuto, hv, h0, h1]
    · intro π k
      refine ⟨max k (w'.length + 1), Nat.le_max_left _ _, ?_⟩
      have hn : ¬ branchPrefix π (max k (w'.length + 1)) <+: w' := by
        intro h
        have := h.length_le
        rw [branchPrefix_length] at this
        have := Nat.le_max_right k (w'.length + 1)
        omega
      simp [ρ, existsAuto, hn]

def okAuto : DetBuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  q0 := 0
  delta q a := if q.val = 0 ∧ a.val = 0 then (0, 0) else (1, 1)
  acc q := decide (q.val = 0)

theorem okDelta (q : Fin okAuto.numStates) (a : Fin okAuto.numAlpha) :
    okAuto.delta q a = if q.val = 0 ∧ a.val = 0 then ((0 : Fin 2), (0 : Fin 2)) else (1, 1) := rfl

theorem ok_run (t : InfTree okAuto.numAlpha) :
    ∀ w : List Bool, (detRun okAuto t w).val = 0 ↔ ∀ i, i < w.length → (t (w.take i)).val = 0 := by
  refine snoc_ind ?_ ?_
  · exact ⟨fun _ i hi => absurd hi (by simp), fun _ => rfl⟩
  · intro w b ih
    rw [detRun_snoc]
    have e : ∀ i, i < (w ++ [b]).length →
        ((t ((w ++ [b]).take i)).val = 0 ↔ (i < w.length → (t (w.take i)).val = 0) ∧
          (i = w.length → (t w).val = 0)) := by
      intro i hi
      simp at hi
      by_cases h : i < w.length
      · rw [take_snoc_lt _ _ _ (Nat.le_of_lt h)]
        constructor
        · intro h1; exact ⟨fun _ => h1, fun h2 => by omega⟩
        · intro h1; exact h1.1 h
      · have : i = w.length := by omega
        subst this
        rw [take_snoc_lt _ _ _ (Nat.le_refl _), List.take_length]
        constructor
        · intro h1; exact ⟨fun h2 => by omega, fun _ => h1⟩
        · intro h1; exact h1.2 rfl
    constructor
    · intro h i hi
      rw [e i hi]
      have hst : (detRun okAuto t w).val = 0 ∧ (t w).val = 0 := by
        by_cases hc : (detRun okAuto t w).val = 0 ∧ (t w).val = 0
        · exact hc
        · exfalso
          have : (if b then (okAuto.delta (detRun okAuto t w) (t w)).2
              else (okAuto.delta (detRun okAuto t w) (t w)).1) = (1 : Fin 2) := by
            rw [okDelta, if_neg hc]
            cases b <;> rfl
          rw [this] at h
          simp at h
      exact ⟨fun hlt => (ih.mp hst.1) i hlt, fun _ => hst.2⟩
    · intro h
      have h1 : (detRun okAuto t w).val = 0 := ih.mpr (fun i hi =>
        ((e i (by simp; omega)).mp (h i (by simp; omega))).1 hi)
      have h2 : (t w).val = 0 := ((e w.length (by simp)).mp (h w.length (by simp))).2 rfl
      have hd : okAuto.delta (detRun okAuto t w) (t w) = ((0 : Fin 2), (0 : Fin 2)) := by
        rw [okDelta, if_pos ⟨h1, h2⟩]
      rw [hd]
      cases b <;> rfl

theorem ok_lang (t : InfTree okAuto.numAlpha) :
    DetLang okAuto t ↔ ¬ ∃ w : List Bool, (t w).val = 1 := by
  constructor
  · rintro hD ⟨w, hw⟩
    let π : Nat → Bool := fun i => if h : i < w.length then w[i] else false
    have hpw : ∀ j, j ≤ w.length → branchPrefix π j = w.take j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [branchPrefix_succ, ih (by omega)]
        simp only [π, dif_pos (show j < w.length by omega)]
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
        rfl
    obtain ⟨j, hj, hacc⟩ := hD π (w.length + 1)
    have hst := (ok_run t (branchPrefix π j)).mp (of_decide_eq_true hacc) w.length
      (by rw [branchPrefix_length]; omega)
    rw [take_prefix_len π j w.length (by omega), hpw w.length (Nat.le_refl _),
      List.take_length] at hst
    omega
  · intro hno π k
    refine ⟨k, Nat.le_refl _, ?_⟩
    have : (detRun okAuto t (branchPrefix π k)).val = 0 := (ok_run t _).mpr (fun i _ => by
      have h1 : (t ((branchPrefix π k).take i)).val ≠ 1 := fun h => hno ⟨_, h⟩
      have := (t ((branchPrefix π k).take i)).isLt
      have hn : okAuto.numAlpha = 2 := rfl
      omega)
    exact decide_eq_true this

theorem no_det (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2) :
    ¬ ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  intro h
  let t0 : InfTree 2 := fun _ => 0
  have h0 : ¬ DetLang D (fun w => (t0 w).cast hD.symm) := by
    intro hl
    obtain ⟨w, hw⟩ := (h t0).mp hl
    simp [t0] at hw
  have h0' : ∃ π k, ∀ j, k ≤ j → D.acc (detRun D (fun w => (t0 w).cast hD.symm)
      (branchPrefix π j)) = false := by
    apply Classical.byContradiction
    intro hn
    apply h0
    intro π k
    apply Classical.byContradiction
    intro hn2
    apply hn
    refine ⟨π, k, fun j hj => ?_⟩
    cases hb : D.acc (detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j))
    · rfl
    · exact absurd ⟨j, hj, hb⟩ hn2
  obtain ⟨π, k, hk⟩ := h0'
  let t1 : InfTree 2 := fun w => if w = [!π 0] then 1 else 0
  have h1 : DetLang D (fun w => (t1 w).cast hD.symm) := (h t1).mpr ⟨[!π 0], by simp [t1]⟩
  obtain ⟨j, hj, hacc⟩ := h1 π k
  have hcong : detRun D (fun w => (t1 w).cast hD.symm) (branchPrefix π j) =
      detRun D (fun w => (t0 w).cast hD.symm) (branchPrefix π j) := by
    apply detRun_congr
    intro i hi
    rw [branchPrefix_length] at hi
    rw [take_prefix_len π j i (Nat.le_of_lt hi)]
    have hne : branchPrefix π i ≠ [!π 0] := by
      intro he
      have hl := congrArg List.length he
      rw [branchPrefix_length] at hl
      simp at hl
      subst hl
      simp [branchPrefix] at he
    simp [t1, t0, hne]
  rw [hcong, hk j hj] at hacc
  exact Bool.false_ne_true hacc

theorem part6 :
    (∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = 2,
        ∀ t : InfTree 2,
          Lang A (fun w => (t w).cast hA.symm) ↔ ∃ w : List Bool, (t w).val = 1) ∧
     (∃ D : DetBuchiTreeAuto, ∃ hD : D.numAlpha = 2,
        ∀ t : InfTree 2,
          DetLang D (fun w => (t w).cast hD.symm) ↔ ¬ ∃ w : List Bool, (t w).val = 1) ∧
     (∀ (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2),
        ¬ ∀ t : InfTree 2,
          DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1) :=
  ⟨⟨existsAuto, rfl, exists_lang⟩, ⟨okAuto, rfl, ok_lang⟩, no_det⟩

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Pairing on `Fin` -/

def pk {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    calc i.val * b + j.val < i.val * b + b := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * b := (Nat.succ_mul i.val b).symm
      _ ≤ a * b := Nat.mul_le_mul_right b i.isLt⟩

theorem pos_of_fin_mul {a b : Nat} (s : Fin (a * b)) : 0 < b := by
  apply Nat.pos_of_ne_zero
  intro h
  have h2 : s.val < a * b := s.isLt
  have h3 : a * b = 0 := by rw [h, Nat.mul_zero]
  omega

def u1 {a b : Nat} (s : Fin (a * b)) : Fin a :=
  ⟨s.val / b, Nat.div_lt_of_lt_mul (by
    have h2 : s.val < a * b := s.isLt
    have h3 : a * b = b * a := Nat.mul_comm a b
    omega)⟩

def u2 {a b : Nat} (s : Fin (a * b)) : Fin b :=
  ⟨s.val % b, Nat.mod_lt _ (pos_of_fin_mul s)⟩

theorem u1_pk {a b : Nat} (i : Fin a) (j : Fin b) : u1 (pk i j) = i := by
  apply Fin.ext
  show (i.val * b + j.val) / b = i.val
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem u2_pk {a b : Nat} (i : Fin a) (j : Fin b) : u2 (pk i j) = j := by
  apply Fin.ext
  show (i.val * b + j.val) % b = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-! ### Part 5: projection -/

def projAuto (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m') : BuchiTreeAuto where
  numStates := A.numStates * A.numAlpha
  numAlpha := m'
  init s := A.init (u1 s)
  delta s b s1 s2 := decide (f (u2 s) = b) && A.delta (u1 s) (u2 s) (u1 s1) (u1 s2)
  acc s := A.acc (u1 s)

theorem part5 (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m') :
    ∃ A' : BuchiTreeAuto, ∃ hA : A'.numAlpha = m',
      ∀ t' : InfTree m',
        Lang A' (fun w => (t' w).cast hA.symm) ↔
        ∃ t : InfTree A.numAlpha, (∀ w : List Bool, f (t w) = t' w) ∧ Lang A t := by
  refine ⟨projAuto A m' f, rfl, fun t' => ?_⟩
  show Lang (projAuto A m' f) t' ↔ _
  constructor
  · rintro ⟨ρ, ⟨hi, hr⟩, ha⟩
    refine ⟨fun w => u2 (ρ w), fun w => ?_, fun w => u1 (ρ w), ⟨hi, fun w => ?_⟩, ha⟩
    · have := hr w
      simp only [projAuto, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    · have := hr w
      simp only [projAuto, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
  · rintro ⟨t, ht, ρ, ⟨hi, hr⟩, ha⟩
    refine ⟨fun w => pk (ρ w) (t w), ⟨?_, fun w => ?_⟩, ?_⟩
    · show A.init (u1 (pk (ρ []) (t []))) = true
      rw [u1_pk]; exact hi
    · show (decide (f (u2 (pk (ρ w) (t w))) = t' w) &&
        A.delta (u1 (pk (ρ w) (t w))) (u2 (pk (ρ w) (t w)))
          (u1 (pk (ρ (w ++ [false])) (t (w ++ [false]))))
          (u1 (pk (ρ (w ++ [true])) (t (w ++ [true]))))) = true
      rw [u1_pk, u2_pk, u1_pk, u1_pk, ht w, hr w]
      simp
    · intro π k
      obtain ⟨j, hj, hac⟩ := ha π k
      refine ⟨j, hj, ?_⟩
      show A.acc (u1 (pk (ρ (branchPrefix π j)) (t (branchPrefix π j)))) = true
      rw [u1_pk]; exact hac

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Part 3: union -/

def unionAuto (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) : BuchiTreeAuto where
  numStates := A1.numStates + A2.numStates
  numAlpha := A1.numAlpha
  init s := if hs : s.val < A1.numStates then A1.init ⟨s.val, hs⟩
    else A2.init ⟨s.val - A1.numStates, by omega⟩
  delta s a s1 s2 :=
    if hs : s.val < A1.numStates ∧ s1.val < A1.numStates ∧ s2.val < A1.numStates then
      A1.delta ⟨s.val, hs.1⟩ a ⟨s1.val, hs.2.1⟩ ⟨s2.val, hs.2.2⟩
    else if hs' : A1.numStates ≤ s.val ∧ A1.numStates ≤ s1.val ∧ A1.numStates ≤ s2.val then
      A2.delta ⟨s.val - A1.numStates, by omega⟩ (a.cast h) ⟨s1.val - A1.numStates, by omega⟩
        ⟨s2.val - A1.numStates, by omega⟩
    else false
  acc s := if hs : s.val < A1.numStates then A1.acc ⟨s.val, hs⟩
    else A2.acc ⟨s.val - A1.numStates, by omega⟩

theorem part3 (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∨ Lang A2 (fun w => (t w).cast h) := by
  refine ⟨unionAuto A1 A2 h, rfl, fun t => ?_⟩
  show Lang (unionAuto A1 A2 h) t ↔ _
  constructor
  · rintro ⟨ρ, ⟨hi, hr⟩, ha⟩
    by_cases h0 : (ρ []).val < A1.numStates
    · have hall : ∀ w, (ρ w).val < A1.numStates := by
        refine snoc_ind h0 ?_
        intro w b ih
        have hd := hr w
        simp only [unionAuto] at hd
        by_cases hc : (ρ w).val < A1.numStates ∧ (ρ (w ++ [false])).val < A1.numStates ∧
            (ρ (w ++ [true])).val < A1.numStates
        · cases b
          · exact hc.2.1
          · exact hc.2.2
        · rw [dif_neg hc, dif_neg (fun h' => by omega)] at hd
          exact absurd hd (by simp)
      left
      refine ⟨fun w => ⟨(ρ w).val, hall w⟩, ⟨?_, fun w => ?_⟩, ?_⟩
      · have := hi
        simp only [unionAuto, dif_pos h0] at this
        exact this
      · have hd := hr w
        simp only [unionAuto] at hd
        rw [dif_pos ⟨hall w, hall _, hall _⟩] at hd
        exact hd
      · intro π k
        obtain ⟨j, hj, hac⟩ := ha π k
        refine ⟨j, hj, ?_⟩
        simp only [unionAuto, dif_pos (hall _)] at hac
        exact hac
    · have hall : ∀ w, A1.numStates ≤ (ρ w).val := by
        refine snoc_ind (by omega) ?_
        intro w b ih
        have hd := hr w
        simp only [unionAuto] at hd
        rw [dif_neg (fun h' => by omega)] at hd
        by_cases hc : A1.numStates ≤ (ρ w).val ∧ A1.numStates ≤ (ρ (w ++ [false])).val ∧
            A1.numStates ≤ (ρ (w ++ [true])).val
        · cases b
          · exact hc.2.1
          · exact hc.2.2
        · rw [dif_neg hc] at hd
          exact absurd hd (by simp)
      right
      refine ⟨fun w => ⟨(ρ w).val - A1.numStates, by
          have h1 : (ρ w).val < A1.numStates + A2.numStates := (ρ w).isLt
          have h2 := hall w
          omega⟩,
        ⟨?_, fun w => ?_⟩, ?_⟩
      · have := hi
        simp only [unionAuto, dif_neg h0] at this
        exact this
      · have hd := hr w
        simp only [unionAuto] at hd
        rw [dif_neg (fun h' => by have := hall w; omega), dif_pos ⟨hall w, hall _, hall _⟩] at hd
        exact hd
      · intro π k
        obtain ⟨j, hj, hac⟩ := ha π k
        refine ⟨j, hj, ?_⟩
        simp only [unionAuto, dif_neg (show ¬ (ρ (branchPrefix π j)).val < A1.numStates by
          have := hall (branchPrefix π j); omega)] at hac
        exact hac
  · rintro (⟨ρ, ⟨hi, hr⟩, ha⟩ | ⟨ρ, ⟨hi, hr⟩, ha⟩)
    · refine ⟨fun w => ⟨(ρ w).val, by
          have := (ρ w).isLt
          show _ < A1.numStates + A2.numStates
          omega⟩, ⟨?_, fun w => ?_⟩, ?_⟩
      · show (if hs : (ρ []).val < A1.numStates then A1.init ⟨(ρ []).val, hs⟩ else _) = true
        rw [dif_pos (ρ []).isLt]
        exact hi
      · show (if hs : (ρ w).val < A1.numStates ∧ (ρ (w ++ [false])).val < A1.numStates ∧
            (ρ (w ++ [true])).val < A1.numStates then _ else _) = true
        rw [dif_pos ⟨(ρ w).isLt, (ρ _).isLt, (ρ _).isLt⟩]
        exact hr w
      · intro π k
        obtain ⟨j, hj, hac⟩ := ha π k
        refine ⟨j, hj, ?_⟩
        show (if hs : (ρ (branchPrefix π j)).val < A1.numStates then _ else _) = true
        rw [dif_pos (ρ _).isLt]
        exact hac
    · refine ⟨fun w => ⟨A1.numStates + (ρ w).val, by
          have := (ρ w).isLt
          show _ < A1.numStates + A2.numStates
          omega⟩,
        ⟨?_, fun w => ?_⟩, ?_⟩
      · show (if hs : A1.numStates + (ρ []).val < A1.numStates then _ else
          A2.init ⟨A1.numStates + (ρ []).val - A1.numStates, _⟩) = true
        rw [dif_neg (by omega)]
        have e : (⟨A1.numStates + (ρ []).val - A1.numStates, by omega⟩ : Fin A2.numStates) = ρ [] :=
          Fin.ext (by simp)
        rw [e]; exact hi
      · show (if hs : A1.numStates + (ρ w).val < A1.numStates ∧
            A1.numStates + (ρ (w ++ [false])).val < A1.numStates ∧
            A1.numStates + (ρ (w ++ [true])).val < A1.numStates then _ else
          if hs' : A1.numStates ≤ A1.numStates + (ρ w).val ∧
            A1.numStates ≤ A1.numStates + (ρ (w ++ [false])).val ∧
            A1.numStates ≤ A1.numStates + (ρ (w ++ [true])).val then
          A2.delta ⟨A1.numStates + (ρ w).val - A1.numStates, _⟩ ((t w).cast h)
            ⟨A1.numStates + (ρ (w ++ [false])).val - A1.numStates, _⟩
            ⟨A1.numStates + (ρ (w ++ [true])).val - A1.numStates, _⟩ else false) = true
        rw [dif_neg (by omega), dif_pos ⟨by omega, by omega, by omega⟩]
        have e : ∀ v, (⟨A1.numStates + (ρ v).val - A1.numStates, by omega⟩ : Fin A2.numStates) =
            ρ v := fun v => Fin.ext (by simp)
        rw [e, e, e]
        exact hr w
      · intro π k
        obtain ⟨j, hj, hac⟩ := ha π k
        refine ⟨j, hj, ?_⟩
        show (if hs : A1.numStates + (ρ (branchPrefix π j)).val < A1.numStates then _ else
          A2.acc ⟨A1.numStates + (ρ (branchPrefix π j)).val - A1.numStates, _⟩) = true
        rw [dif_neg (by omega)]
        have e : (⟨A1.numStates + (ρ (branchPrefix π j)).val - A1.numStates, by omega⟩ :
            Fin A2.numStates) = ρ (branchPrefix π j) := Fin.ext (by simp)
        rw [e]; exact hac

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Part 4: intersection with a flag -/

def nf (f : Fin 2) (a1 a2 : Bool) : Fin 2 :=
  if f.val = 0 then (if a1 then 1 else 0) else (if a2 then 0 else 1)

theorem flag_seq (f : Nat → Fin 2) (a1 a2 : Nat → Bool)
    (hf : ∀ j, f (j + 1) = nf (f j) (a1 j) (a2 j)) :
    (∀ k, ∃ j, k ≤ j ∧ (f j).val = 0 ∧ a1 j = true) ↔
      (∀ k, ∃ j, k ≤ j ∧ a1 j = true) ∧ (∀ k, ∃ j, k ≤ j ∧ a2 j = true) := by
  constructor
  · intro H
    refine ⟨fun k => ?_, fun k => ?_⟩
    · obtain ⟨j, hj, -, h1⟩ := H k
      exact ⟨j, hj, h1⟩
    · obtain ⟨j, hj, h0, h1⟩ := H k
      have hf1 : (f (j + 1)).val = 1 := by rw [hf, nf, if_pos h0, if_pos h1]; rfl
      obtain ⟨j2, hj2, h20, -⟩ := H (j + 1)
      apply Classical.byContradiction
      intro hn
      have stay : ∀ d, j + 1 + d ≤ j2 → (f (j + 1 + d)).val = 1 := by
        intro d
        induction d with
        | zero => intro _; exact hf1
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have ha2 : a2 (j + 1 + d) = false := by
            cases h : a2 (j + 1 + d)
            · rfl
            · exact absurd ⟨j + 1 + d, by omega, h⟩ hn
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, hf, nf,
            if_neg (by omega), ha2]
          rfl
      have := stay (j2 - (j + 1)) (by omega)
      rw [show j + 1 + (j2 - (j + 1)) = j2 by omega] at this
      omega
  · rintro ⟨H1, H2⟩ k
    apply Classical.byContradiction
    intro hn
    have hn' : ∀ i, k ≤ i → (f i).val = 0 → a1 i = false := by
      intro i hi h0
      cases h : a1 i
      · rfl
      · exact absurd ⟨i, hi, h0, h⟩ hn
    obtain ⟨j, hj, h2⟩ := H2 k
    have hj1 : (f (j + 1)).val = 0 := by
      rw [hf, nf]
      by_cases h0 : (f j).val = 0
      · rw [if_pos h0, hn' j hj h0]; rfl
      · rw [if_neg h0, h2]; rfl
    have stay : ∀ d, (f (j + 1 + d)).val = 0 := by
      intro d
      induction d with
      | zero => exact hj1
      | succ d ih =>
        rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, hf, nf, if_pos ih,
          hn' _ (by omega) ih]
        rfl
    obtain ⟨j1, hj1', ha1⟩ := H1 (j + 1)
    have := stay (j1 - (j + 1))
    rw [show j + 1 + (j1 - (j + 1)) = j1 by omega] at this
    rw [hn' j1 (by omega) this] at ha1
    exact Bool.false_ne_true ha1

def interAuto (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) : BuchiTreeAuto where
  numStates := A1.numStates * A2.numStates * 2
  numAlpha := A1.numAlpha
  init s := A1.init (u1 (u1 s)) && A2.init (u2 (u1 s)) && decide ((u2 s).val = 0)
  delta s a s1 s2 :=
    A1.delta (u1 (u1 s)) a (u1 (u1 s1)) (u1 (u1 s2)) &&
    A2.delta (u2 (u1 s)) (a.cast h) (u2 (u1 s1)) (u2 (u1 s2)) &&
    decide (u2 s1 = nf (u2 s) (A1.acc (u1 (u1 s))) (A2.acc (u2 (u1 s)))) &&
    decide (u2 s2 = nf (u2 s) (A1.acc (u1 (u1 s))) (A2.acc (u2 (u1 s))))
  acc s := decide ((u2 s).val = 0) && A1.acc (u1 (u1 s))

/-- Flags computed along a node from two runs. -/
def flagG {n1 n2 : Nat} (acc1 : Fin n1 → Bool) (acc2 : Fin n2 → Bool)
    (ρ1 : List Bool → Fin n1) (ρ2 : List Bool → Fin n2) : List Bool → Fin 2
  | [] => 0
  | _ :: r => nf (flagG acc1 acc2 ρ1 ρ2 r) (acc1 (ρ1 r.reverse)) (acc2 (ρ2 r.reverse))

theorem flagG_snoc {n1 n2 : Nat} (acc1 : Fin n1 → Bool) (acc2 : Fin n2 → Bool)
    (ρ1 : List Bool → Fin n1) (ρ2 : List Bool → Fin n2) (w : List Bool) (b : Bool) :
    flagG acc1 acc2 ρ1 ρ2 (w ++ [b]).reverse =
      nf (flagG acc1 acc2 ρ1 ρ2 w.reverse) (acc1 (ρ1 w)) (acc2 (ρ2 w)) := by
  rw [List.reverse_append]
  show nf _ (acc1 (ρ1 w.reverse.reverse)) (acc2 (ρ2 w.reverse.reverse)) = _
  rw [List.reverse_reverse]
  rfl

theorem part4 (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∧ Lang A2 (fun w => (t w).cast h) := by
  refine ⟨interAuto A1 A2 h, rfl, fun t => ?_⟩
  show Lang (interAuto A1 A2 h) t ↔ _
  constructor
  · rintro ⟨ρ, ⟨hi, hr⟩, ha⟩
    have hi' := hi
    simp only [interAuto, Bool.and_eq_true, decide_eq_true_eq] at hi'
    have hr' : ∀ w, _ := fun w => by
      have := hr w
      simp only [interAuto, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this
    have hseq : ∀ π : Nat → Bool,
        ((∀ k, ∃ j, k ≤ j ∧ A1.acc (u1 (u1 (ρ (branchPrefix π j)))) = true) ∧
         (∀ k, ∃ j, k ≤ j ∧ A2.acc (u2 (u1 (ρ (branchPrefix π j)))) = true)) := by
      intro π
      refine (flag_seq (fun j => u2 (ρ (branchPrefix π j)))
        (fun j => A1.acc (u1 (u1 (ρ (branchPrefix π j)))))
        (fun j => A2.acc (u2 (u1 (ρ (branchPrefix π j))))) ?_).mp ?_
      · intro j
        show u2 (ρ (branchPrefix π j ++ [π j])) = _
        have := hr' (branchPrefix π j)
        cases π j
        · exact this.1.2
        · exact this.2
      · intro k
        obtain ⟨j, hj, hac⟩ := ha π k
        simp only [interAuto, Bool.and_eq_true, decide_eq_true_eq] at hac
        exact ⟨j, hj, hac.1, hac.2⟩
    refine ⟨⟨fun w => u1 (u1 (ρ w)), ⟨hi'.1.1, fun w => (hr' w).1.1.1⟩,
      fun π k => (hseq π).1 k⟩,
      ⟨fun w => u2 (u1 (ρ w)), ⟨hi'.1.2, fun w => (hr' w).1.1.2⟩,
      fun π k => (hseq π).2 k⟩⟩
  · rintro ⟨⟨ρ1, ⟨hi1, hr1⟩, ha1⟩, ⟨ρ2, ⟨hi2, hr2⟩, ha2⟩⟩
    let F : List Bool → Fin 2 := fun w => flagG A1.acc A2.acc ρ1 ρ2 w.reverse
    have hF : ∀ w b, F (w ++ [b]) = nf (F w) (A1.acc (ρ1 w)) (A2.acc (ρ2 w)) :=
      fun w b => flagG_snoc A1.acc A2.acc ρ1 ρ2 w b
    refine ⟨fun w => pk (pk (ρ1 w) (ρ2 w)) (F w), ⟨?_, fun w => ?_⟩, ?_⟩
    · show (A1.init (u1 (u1 (pk (pk (ρ1 []) (ρ2 [])) (F [])))) &&
        A2.init (u2 (u1 (pk (pk (ρ1 []) (ρ2 [])) (F [])))) &&
        decide ((u2 (pk (pk (ρ1 []) (ρ2 [])) (F []))).val = 0)) = true
      rw [u1_pk, u1_pk, u2_pk, u2_pk, hi1, hi2]
      rfl
    · show (A1.delta (u1 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w)))) (t w)
          (u1 (u1 (pk (pk (ρ1 (w ++ [false])) (ρ2 (w ++ [false]))) (F (w ++ [false])))))
          (u1 (u1 (pk (pk (ρ1 (w ++ [true])) (ρ2 (w ++ [true]))) (F (w ++ [true]))))) &&
        A2.delta (u2 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w)))) ((t w).cast h)
          (u2 (u1 (pk (pk (ρ1 (w ++ [false])) (ρ2 (w ++ [false]))) (F (w ++ [false])))))
          (u2 (u1 (pk (pk (ρ1 (w ++ [true])) (ρ2 (w ++ [true]))) (F (w ++ [true]))))) &&
        decide (u2 (pk (pk (ρ1 (w ++ [false])) (ρ2 (w ++ [false]))) (F (w ++ [false]))) =
          nf (u2 (pk (pk (ρ1 w) (ρ2 w)) (F w))) (A1.acc (u1 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w)))))
            (A2.acc (u2 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w)))))) &&
        decide (u2 (pk (pk (ρ1 (w ++ [true])) (ρ2 (w ++ [true]))) (F (w ++ [true]))) =
          nf (u2 (pk (pk (ρ1 w) (ρ2 w)) (F w))) (A1.acc (u1 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w)))))
            (A2.acc (u2 (u1 (pk (pk (ρ1 w) (ρ2 w)) (F w))))))) = true
      simp only [u1_pk, u2_pk, hF, hr1 w, hr2 w]
      simp
    · intro π k
      have := (flag_seq (fun j => F (branchPrefix π j)) (fun j => A1.acc (ρ1 (branchPrefix π j)))
        (fun j => A2.acc (ρ2 (branchPrefix π j))) (fun j => hF _ _)).mpr
        ⟨fun k => ha1 π k, fun k => ha2 π k⟩ k
      obtain ⟨j, hj, h0, h1⟩ := this
      refine ⟨j, hj, ?_⟩
      show (decide ((u2 (pk (pk (ρ1 (branchPrefix π j)) (ρ2 (branchPrefix π j)))
        (F (branchPrefix π j)))).val = 0) &&
        A1.acc (u1 (u1 (pk (pk (ρ1 (branchPrefix π j)) (ρ2 (branchPrefix π j)))
          (F (branchPrefix π j)))))) = true
      rw [u1_pk, u1_pk, u2_pk, h1]
      simp [h0]

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

/-! ### Part 2: regular basis -/

def RunFrom (A : BuchiTreeAuto) (q : Fin A.numStates) (t : InfTree A.numAlpha)
    (ρ : List Bool → Fin A.numStates) : Prop :=
  ρ [] = q ∧ (∀ w, A.delta (ρ w) (t w) (ρ (w ++ [false])) (ρ (w ++ [true])) = true) ∧
    BuchiAccepts A ρ

theorem bp_take_of_le (π : Nat → Bool) (v : List Bool)
    (hπ : ∀ i, i < v.length → π i = v.getD i false) :
    ∀ i, i ≤ v.length → branchPrefix π i = v.take i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [branchPrefix_succ, ih (by omega), hπ i (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < v.length by omega)]

theorem run_sub (A : BuchiTreeAuto) {q : Fin A.numStates} {t : InfTree A.numAlpha}
    {ρ : List Bool → Fin A.numStates} (h : RunFrom A q t ρ) (v : List Bool) :
    RunFrom A (ρ v) (fun u => t (v ++ u)) (fun u => ρ (v ++ u)) := by
  obtain ⟨-, hr, ha⟩ := h
  refine ⟨by simp, fun w => ?_, ?_⟩
  · have := hr (v ++ w)
    simp only [List.append_assoc] at this
    exact this
  · intro π' k
    let π : Nat → Bool := fun i => if i < v.length then v.getD i false else π' (i - v.length)
    have h1 : branchPrefix π v.length = v := by
      rw [bp_take_of_le π v (fun i hi => by simp [π, hi]) v.length (Nat.le_refl _),
        List.take_length]
    have h2 : ∀ j, branchPrefix π (v.length + j) = v ++ branchPrefix π' j := by
      intro j
      induction j with
      | zero =>
        show branchPrefix π (v.length + 0) = v ++ []
        rw [Nat.add_zero, List.append_nil]; exact h1
      | succ j ih =>
        rw [show v.length + (j + 1) = (v.length + j) + 1 by omega, branchPrefix_succ, ih,
          branchPrefix_succ, List.append_assoc]
        simp [π]
    obtain ⟨j', hj', hacc⟩ := ha π (v.length + k)
    refine ⟨j' - v.length, by omega, ?_⟩
    have := h2 (j' - v.length)
    rw [show v.length + (j' - v.length) = j' by omega] at this
    rw [this] at hacc
    exact hacc

open Classical in
theorem konig (A : BuchiTreeAuto) (ρ : List Bool → Fin A.numStates) (ha : BuchiAccepts A ρ) :
    ∃ D, 1 ≤ D ∧ ∀ u : List Bool, u.length = D →
      ∃ i, 1 ≤ i ∧ i ≤ D ∧ A.acc (ρ (u.take i)) = true := by
  apply Classical.byContradiction
  intro hn
  let bad : List Bool → Prop := fun u =>
    ∀ i, 1 ≤ i → i ≤ u.length → A.acc (ρ (u.take i)) = false
  have hbad : ∀ D, 1 ≤ D → ∃ u : List Bool, u.length = D ∧ bad u := by
    intro D hD
    apply Classical.byContradiction
    intro hno
    apply hn
    refine ⟨D, hD, fun u hu => ?_⟩
    apply Classical.byContradiction
    intro hno2
    apply hno
    refine ⟨u, hu, fun i hi1 hi2 => ?_⟩
    cases hc : A.acc (ρ (u.take i))
    · rfl
    · exact absurd ⟨i, hi1, by omega, hc⟩ hno2
  have bad_pre : ∀ w u, bad (w ++ u) → bad w := by
    intro w u h i hi1 hi2
    have := h i hi1 (by simp; omega)
    rwa [List.take_append_of_le_length hi2] at this
  let good : List Bool → Prop := fun w => ∀ D, ∃ u : List Bool, u.length = D ∧ bad (w ++ u)
  have good_nil : good [] := by
    intro D
    cases D with
    | zero => exact ⟨[], rfl, fun i hi1 hi2 => by simp at hi2; omega⟩
    | succ D =>
      obtain ⟨u, hu, hb⟩ := hbad (D + 1) (by omega)
      exact ⟨u, hu, by simpa using hb⟩
  have good_step : ∀ w, good w → good (w ++ [false]) ∨ good (w ++ [true]) := by
    intro w hw
    apply Classical.byContradiction
    intro hno
    have h0 : ¬ good (w ++ [false]) := fun h => hno (Or.inl h)
    have h1 : ¬ good (w ++ [true]) := fun h => hno (Or.inr h)
    have e0 : ∃ D0, ∀ u : List Bool, u.length = D0 → ¬ bad (w ++ [false] ++ u) := by
      apply Classical.byContradiction
      intro hc
      apply h0
      intro D
      apply Classical.byContradiction
      intro hc2
      apply hc
      refine ⟨D, fun u hu hb => hc2 ⟨u, hu, hb⟩⟩
    have e1 : ∃ D1, ∀ u : List Bool, u.length = D1 → ¬ bad (w ++ [true] ++ u) := by
      apply Classical.byContradiction
      intro hc
      apply h1
      intro D
      apply Classical.byContradiction
      intro hc2
      apply hc
      refine ⟨D, fun u hu hb => hc2 ⟨u, hu, hb⟩⟩
    obtain ⟨D0, hD0⟩ := e0
    obtain ⟨D1, hD1⟩ := e1
    obtain ⟨u, hu, hb⟩ := hw (max D0 D1 + 1)
    cases u with
    | nil => simp at hu
    | cons b u' =>
      simp at hu
      have hb' : bad (w ++ [b] ++ u') := by simpa using hb
      cases b
      · apply hD0 (u'.take D0) (by simp; omega)
        apply bad_pre _ (u'.drop D0)
        rw [List.append_assoc, List.take_append_drop]
        exact hb'
      · apply hD1 (u'.take D1) (by simp; omega)
        apply bad_pre _ (u'.drop D1)
        rw [List.append_assoc, List.take_append_drop]
        exact hb'
  let ch : List Bool → Bool := fun w => if good (w ++ [false]) then false else true
  have hpath : ∀ k, good (pathOf ch k) := by
    intro k
    induction k with
    | zero => exact good_nil
    | succ k ih =>
      show good (pathOf ch k ++ [ch (pathOf ch k)])
      by_cases hg : good (pathOf ch k ++ [false])
      · have : ch (pathOf ch k) = false := if_pos hg
        rw [this]; exact hg
      · have : ch (pathOf ch k) = true := if_neg hg
        rw [this]
        exact (good_step _ ih).resolve_left hg
  obtain ⟨j, hj, hacc⟩ := ha (fun i => ch (pathOf ch i)) 1
  rw [branchPrefix_pathOf] at hacc
  obtain ⟨u, hu, hb⟩ := hpath j 0
  have hlen : (pathOf ch j).length = j := by
    have := branchPrefix_length (fun i => ch (pathOf ch i)) j
    rwa [branchPrefix_pathOf] at this
  have := hb j hj (by simp [hu]; omega)
  rw [List.length_eq_zero_iff.mp hu, List.append_nil,
    List.take_of_length_le (by omega)] at this
  rw [this] at hacc
  exact Bool.false_ne_true hacc

end OMA.mo_260002_proof
namespace OMA.mo_260002_proof
open OMA.S_mo_260002

def stepB (A : BuchiTreeAuto) (D : Nat) (ρq : Fin A.numStates → List Bool → Fin A.numStates)
    (x : Fin A.numStates × List Bool) (b : Bool) : Fin A.numStates × List Bool :=
  if x.2.length + 1 < D then (x.1, x.2 ++ [b]) else (ρq x.1 (x.2 ++ [b]), [])

def Blk (A : BuchiTreeAuto) (D : Nat) (ρq : Fin A.numStates → List Bool → Fin A.numStates)
    (r0 : Fin A.numStates) (v : List Bool) : Fin A.numStates × List Bool :=
  v.foldl (stepB A D ρq) (r0, [])

theorem Blk_snoc (A : BuchiTreeAuto) (D : Nat) (ρq : Fin A.numStates → List Bool → Fin A.numStates)
    (r0 : Fin A.numStates) (v : List Bool) (b : Bool) :
    Blk A D ρq r0 (v ++ [b]) = stepB A D ρq (Blk A D ρq r0 v) b := by
  simp [Blk, List.foldl_append]

def code (w : List Bool) : Nat := w.foldl (fun c b => 2 * c + (if b then 1 else 0)) 1

theorem code_snoc (w : List Bool) (b : Bool) :
    code (w ++ [b]) = 2 * code w + (if b then 1 else 0) := by
  simp [code, List.foldl_append]

theorem code_bounds : ∀ w : List Bool, 1 ≤ code w ∧ code w < 2 ^ (w.length + 1) := by
  refine snoc_ind ⟨by decide, by decide⟩ ?_
  intro w b ih
  rw [code_snoc]
  simp only [List.length_append, List.length_singleton]
  rw [Nat.pow_succ]
  cases b <;> simp <;> omega

def dec (c : Nat) : List Bool :=
  if c ≤ 1 then [] else dec (c / 2) ++ [c % 2 == 1]
termination_by c
decreasing_by omega

theorem dec_code : ∀ w : List Bool, dec (code w) = w := by
  refine snoc_ind ?_ ?_
  · rw [dec]; rfl
  · intro w b ih
    have hb := (code_bounds w).1
    rw [code_snoc, dec, if_neg (by cases b <;> simp <;> omega)]
    have e1 : (2 * code w + (if b then 1 else 0)) / 2 = code w := by cases b <;> simp <;> omega
    have e2 : ((2 * code w + (if b then 1 else 0)) % 2 == 1) = b := by
      cases b <;> simp <;> omega
    rw [e1, e2, ih]

theorem sum_le {n : Nat} (bnd : Fin n → Nat) :
    ∀ (l : List (Fin n)) (q : Fin n), q ∈ l → bnd q ≤ l.foldr (fun q s => bnd q + s) 0 := by
  intro l
  induction l with
  | nil => intro q h; cases h
  | cons a l ih =>
    intro q h
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih q h; omega

open Classical in
theorem part2 (A : BuchiTreeAuto) :
    (∃ t : InfTree A.numAlpha, Lang A t) →
      ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t := by
  rintro ⟨t0, ρ0, ⟨hi0, hr0⟩, ha0⟩
  let Wn : Fin A.numStates → Prop := fun q => ∃ t ρ, RunFrom A q t ρ
  have hW0 : Wn (ρ0 []) := ⟨t0, ρ0, rfl, hr0, ha0⟩
  let tq : Fin A.numStates → InfTree A.numAlpha := fun q =>
    if h : Wn q then Classical.choose h else t0
  let ρq : Fin A.numStates → List Bool → Fin A.numStates := fun q =>
    if h : Wn q then Classical.choose (Classical.choose_spec h) else ρ0
  have hq : ∀ q, Wn q → RunFrom A q (tq q) (ρq q) := by
    intro q h
    simp only [tq, ρq, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec h)
  let bnd : Fin A.numStates → Nat := fun q =>
    if h : Wn q then Classical.choose (konig A (ρq q) (hq q h).2.2) else 0
  have hbnd : ∀ q (h : Wn q), 1 ≤ bnd q ∧ ∀ u : List Bool, u.length = bnd q →
      ∃ i, 1 ≤ i ∧ i ≤ bnd q ∧ A.acc (ρq q (u.take i)) = true := by
    intro q h
    simp only [bnd, dif_pos h]
    exact Classical.choose_spec (konig A (ρq q) (hq q h).2.2)
  let D : Nat := (List.finRange A.numStates).foldr (fun q s => bnd q + s) 0 + 1
  have hD1 : 1 ≤ D := Nat.le_add_left 1 _
  have hbD : ∀ q, bnd q ≤ D := by
    intro q
    have := sum_le bnd (List.finRange A.numStates) q (List.mem_finRange q)
    show bnd q ≤ _ + 1
    omega
  have hK : ∀ q, Wn q → ∀ u : List Bool, u.length = D →
      ∃ i, 1 ≤ i ∧ i ≤ D ∧ A.acc (ρq q (u.take i)) = true := by
    intro q h u hu
    obtain ⟨-, h2⟩ := hbnd q h
    obtain ⟨i, hi1, hi2, hac⟩ := h2 (u.take (bnd q)) (by
      rw [List.length_take, hu]; exact Nat.min_eq_left (hbD q))
    refine ⟨i, hi1, Nat.le_trans hi2 (hbD q), ?_⟩
    rwa [List.take_take, Nat.min_eq_left hi2] at hac
  let r0 := ρ0 []
  let B := Blk A D ρq r0
  have hBs : ∀ v b, B (v ++ [b]) = stepB A D ρq (B v) b := Blk_snoc A D ρq r0
  have hinv : ∀ v, Wn (B v).1 ∧ (B v).2.length < D := by
    refine snoc_ind ⟨hW0, by show 0 < D; omega⟩ ?_
    intro v b ih
    rw [hBs]
    unfold stepB
    by_cases hc : (B v).2.length + 1 < D
    · rw [if_pos hc]; exact ⟨ih.1, by simp; omega⟩
    · rw [if_neg hc]
      exact ⟨⟨_, _, run_sub A (hq _ ih.1) ((B v).2 ++ [b])⟩, by show 0 < D; omega⟩
  have hchild : ∀ v b, ρq (B (v ++ [b])).1 (B (v ++ [b])).2 = ρq (B v).1 ((B v).2 ++ [b]) := by
    intro v b
    rw [hBs]
    unfold stepB
    by_cases hc : (B v).2.length + 1 < D
    · rw [if_pos hc]
    · rw [if_neg hc]
      exact (hq _ ⟨_, _, run_sub A (hq _ (hinv v).1) ((B v).2 ++ [b])⟩).1
  -- the finite-state machine
  let M := 2 ^ D
  have hM : 0 < M := Nat.two_pow_pos D
  let enc : Fin A.numStates × List Bool → Fin (A.numStates * M) := fun x =>
    pk x.1 ⟨code x.2 % M, Nat.mod_lt _ hM⟩
  let stp : Fin (A.numStates * M) → Bool → Fin (A.numStates * M) := fun s b =>
    enc (stepB A D ρq (u1 s, dec (u2 s).val) b)
  let out : Fin (A.numStates * M) → Fin A.numAlpha := fun s => tq (u1 s) (dec (u2 s).val)
  let T : InfTree A.numAlpha := fun w =>
    out (w.foldl (fun s b => if b then stp s true else stp s false) (enc (r0, [])))
  have hdec : ∀ x : Fin A.numStates × List Bool, x.2.length < D →
      u1 (enc x) = x.1 ∧ dec (u2 (enc x)).val = x.2 := by
    intro x hx
    refine ⟨u1_pk _ _, ?_⟩
    rw [u2_pk]
    show dec (code x.2 % M) = x.2
    have hlt : code x.2 < M :=
      Nat.lt_of_lt_of_le (code_bounds x.2).2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hlt, dec_code]
  have hfold : ∀ v, v.foldl (fun s b => if b then stp s true else stp s false) (enc (r0, [])) =
      enc (B v) := by
    refine snoc_ind rfl ?_
    intro v b ih
    rw [List.foldl_append, ih, hBs]
    have hx := hdec (B v) (hinv v).2
    show (if b then stp (enc (B v)) true else stp (enc (B v)) false) = _
    have e : stp (enc (B v)) b = enc (stepB A D ρq (B v) b) := by
      show enc (stepB A D ρq (u1 (enc (B v)), dec (u2 (enc (B v))).val) b) = _
      rw [hx.1, hx.2]
    cases b <;> exact e
  have hT : ∀ v, T v = tq (B v).1 (B v).2 := by
    intro v
    show out _ = _
    rw [hfold]
    have hx := hdec (B v) (hinv v).2
    show tq (u1 (enc (B v))) (dec (u2 (enc (B v))).val) = _
    rw [hx.1, hx.2]
  -- block structure along a branch
  have Qgen : ∀ (π : Nat → Bool) m, (B (branchPrefix π m)).2 = [] → ∀ i, i < D →
      B (branchPrefix π (m + i)) = ((B (branchPrefix π m)).1, (branchPrefix π (m + i)).drop m) := by
    intro π m hm i
    induction i with
    | zero =>
      intro _
      rw [Nat.add_zero]
      have : (branchPrefix π m).drop m = [] := by
        apply List.drop_of_length_le; rw [branchPrefix_length]; exact Nat.le_refl _
      rw [this, ← hm]
    | succ i ih =>
      intro hi
      rw [show m + (i + 1) = (m + i) + 1 by omega, branchPrefix_succ, hBs, ih (by omega)]
      unfold stepB
      have hl : ((branchPrefix π (m + i)).drop m).length = i := by
        rw [List.length_drop, branchPrefix_length]; omega
      rw [if_pos (by simp only [hl]; omega), List.drop_append_of_le_length
        (by rw [branchPrefix_length]; omega)]
  have hP0 : ∀ (π : Nat → Bool) j, (B (branchPrefix π (j * D))).2 = [] := by
    intro π j
    induction j with
    | zero => rw [Nat.zero_mul]; rfl
    | succ j ih =>
      rw [show (j + 1) * D = (j * D + (D - 1)) + 1 by rw [Nat.succ_mul]; omega,
        branchPrefix_succ, hBs, Qgen π (j * D) ih (D - 1) (by omega)]
      unfold stepB
      have hl : ((branchPrefix π (j * D + (D - 1))).drop (j * D)).length = D - 1 := by
        rw [List.length_drop, branchPrefix_length]; omega
      rw [if_neg (by simp only [hl]; omega)]
  have hP : ∀ (π : Nat → Bool) j, (B (branchPrefix π (j * D))).2 = [] ∧
      ∀ i, i < D → B (branchPrefix π (j * D + i)) =
        ((B (branchPrefix π (j * D))).1, (branchPrefix π (j * D + i)).drop (j * D)) :=
    fun π j => ⟨hP0 π j, Qgen π (j * D) (hP0 π j)⟩
  refine ⟨T, ⟨fun v => ρq (B v).1 (B v).2, ⟨?_, fun v => ?_⟩, ?_⟩,
    ⟨A.numStates * M, enc (r0, []), fun s => stp s false, fun s => stp s true, out,
      fun w => rfl⟩⟩
  · show A.init (ρq r0 []) = true
    rw [(hq r0 hW0).1]
    exact hi0
  · show A.delta (ρq (B v).1 (B v).2) (T v) (ρq (B (v ++ [false])).1 (B (v ++ [false])).2)
      (ρq (B (v ++ [true])).1 (B (v ++ [true])).2) = true
    rw [hT, hchild, hchild]
    exact (hq _ (hinv v).1).2.1 _
  · intro π k
    obtain ⟨hk0, hk1⟩ := hP π k
    have hk0' := (hP π (k + 1)).1
    let q := (B (branchPrefix π (k * D))).1
    let u := (branchPrefix π ((k + 1) * D)).drop (k * D)
    have hu : u.length = D := by
      show ((branchPrefix π ((k + 1) * D)).drop (k * D)).length = D
      rw [List.length_drop, branchPrefix_length, Nat.succ_mul]; omega
    obtain ⟨i, hi1, hi2, hac⟩ := hK q (hinv _).1 u hu
    have hkD : k ≤ k * D := Nat.le_mul_of_pos_right k hD1
    refine ⟨k * D + i, by omega, ?_⟩
    show A.acc (ρq (B (branchPrefix π (k * D + i))).1 (B (branchPrefix π (k * D + i))).2) = true
    by_cases hiD : i < D
    · rw [hk1 i hiD]
      have e : (branchPrefix π (k * D + i)).drop (k * D) = u.take i := by
        show _ = ((branchPrefix π ((k + 1) * D)).drop (k * D)).take i
        rw [← take_prefix_len π ((k + 1) * D) (k * D + i) (by rw [Nat.succ_mul]; omega),
          List.drop_take]
        congr 1
        omega
      rw [e]
      exact hac
    · have hiD' : i = D := by omega
      subst hiD'
      rw [show k * D + D = (k * D + (D - 1)) + 1 by omega, branchPrefix_succ, hchild,
        hk1 (D - 1) (by omega)]
      have e : (branchPrefix π (k * D + (D - 1))).drop (k * D) ++ [π (k * D + (D - 1))] =
          u.take D := by
        rw [List.take_of_length_le (by omega)]
        show _ = (branchPrefix π ((k + 1) * D)).drop (k * D)
        rw [show (k + 1) * D = (k * D + (D - 1)) + 1 by rw [Nat.succ_mul]; omega,
          branchPrefix_succ, List.drop_append_of_le_length (by rw [branchPrefix_length]; omega)]
      rw [e]
      exact hac

end OMA.mo_260002_proof

open OMA.S_mo_260002 OMA.mo_260002_proof in
theorem OMA.solution : type_of% @OMA.S_mo_260002.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩
