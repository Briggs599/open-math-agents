import OMAStatements.S_mo_10972
import Mathlib


/-!
Proof of the three equalities. Oracle calls are compiled away: replacing every query of a
program by a fixed subprogram that simulates the oracle gives a program with the same run.
A search oracle is simulated with membership queries by extending a prefix one bit at a time,
asking whether some accepted witness extends the prefix followed by a zero. The parallel model
reduces to the same search over branches, and conversely a branch can be read as a padded
witness: the pure worker returns the first accepted prefix of its branch. A batch request of
length n is read as n coins and a coin is a batch request of length one, which uses the tape
in the same order, so the runs, the tape bounds and the success counts agree.
-/

namespace OMA.mo_10972_proof
open OMA.S_mo_10972

/-! ## Compiling away oracle calls -/

def comp {q r q' r' : Ty} (R : Code q' r' q r) : ∀ {a b : Ty}, Code q r a b → Code q' r' a b
  | _, _, .ident => .ident
  | _, _, .const v => .const v
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (comp R f) (comp R g)
  | _, _, .pair f g => .pair (comp R f) (comp R g)
  | _, _, .branch t y n => .branch (comp R t) (comp R y) (comp R n)
  | _, _, .loop c w i s => .loop (comp R c) (comp R w) (comp R i) (comp R s)
  | _, _, .ask => R

theorem run_seq {q r a b c : Ty} {σ : Type} (o : Oracle q r σ) (f : Code q r a b) (g : Code q r b c)
    (x : a.Val) (s : σ) : (Code.seq f g).run o x s = g.run o (f.run o x s).1 (f.run o x s).2 := rfl

theorem run_pair {q r a b c : Ty} {σ : Type} (o : Oracle q r σ) (f : Code q r a b) (g : Code q r a c)
    (x : a.Val) (s : σ) : (Code.pair f g).run o x s =
      (((f.run o x s).1, (g.run o x (f.run o x s).2).1), (g.run o x (f.run o x s).2).2) := rfl

theorem run_branch {q r a b : Ty} {σ : Type} (o : Oracle q r σ) (t : Code q r a .bit) (y n : Code q r a b)
    (x : a.Val) (s : σ) : (Code.branch t y n).run o x s =
      if (t.run o x s).1 then y.run o x (t.run o x s).2 else n.run o x (t.run o x s).2 := rfl

theorem run_loop {q r a b : Ty} {σ : Type} (o : Oracle q r σ) (c w : Code q r a .word) (i : Code q r a b)
    (st : Code q r (.prod a b) b) (x : a.Val) (s : σ) : (Code.loop c w i st).run o x s =
      runLoop (fun v => st.run o (x, v)) (b.clip (w.run o x (c.run o x s).2).1.length)
        (b.clip (w.run o x (c.run o x s).2).1.length (i.run o x (w.run o x (c.run o x s).2).2).1)
        (i.run o x (w.run o x (c.run o x s).2).2).2 (c.run o x s).1.length := rfl

theorem runLoop_succ {β σ : Type} (step : β → σ → β × σ) (clip : β → β) (start : β) (s : σ) (n : Nat) :
    runLoop step clip start s (n + 1) =
      (clip (step (runLoop step clip start s n).1 (runLoop step clip start s n).2).1,
        (step (runLoop step clip start s n).1 (runLoop step clip start s n).2).2) := rfl

theorem comp_run {q r q' r' : Ty} {σ : Type} (R : Code q' r' q r) (o : Oracle q r σ) (o' : Oracle q' r' σ)
    (hR : ∀ x s, R.run o' x s = o x s) : ∀ {a b : Ty} (c : Code q r a b) (x : a.Val) (s : σ),
    (comp R c).run o' x s = c.run o x s := by
  intro a b c
  induction c with
  | ident => intro x s; rfl
  | const v => intro x s; rfl
  | prim p => intro x s; rfl
  | fst => intro x s; rfl
  | snd => intro x s; rfl
  | seq f g ihf ihg => intro x s; simp only [comp, run_seq, ihf, ihg]
  | pair f g ihf ihg => intro x s; simp only [comp, run_pair, ihf, ihg]
  | branch t y n iht ihy ihn => intro x s; simp only [comp, run_branch, iht, ihy, ihn]
  | loop c w i st ihc ihw ihi ihst =>
    intro x s
    have h' : ∀ x, (comp R st).run o' x = st.run o x := fun x => funext (ihst x)
    simp only [comp, run_loop, ihc, ihw, ihi, h']
  | ask => intro x s; exact hR x s

theorem runLoop_val {β σ τ : Type} (f1 : β → σ → β × σ) (f2 : β → τ → β × τ) (clip : β → β)
    (h : ∀ v s t, (f1 v s).1 = (f2 v t).1) (st : β) (s : σ) (t : τ) :
    ∀ n, (runLoop f1 clip st s n).1 = (runLoop f2 clip st t n).1
  | 0 => rfl
  | n + 1 => by
    rw [runLoop_succ, runLoop_succ]
    show clip _ = clip _
    rw [runLoop_val f1 f2 clip h st s t n]
    exact congrArg clip (h _ _ _)

theorem val_indep {q r : Ty} {σ τ : Type} (o1 : Oracle q r σ) (o2 : Oracle q r τ)
    (h : ∀ x s t, (o1 x s).1 = (o2 x t).1) : ∀ {a b : Ty} (c : Code q r a b) (x : a.Val) (s : σ) (t : τ),
    (c.run o1 x s).1 = (c.run o2 x t).1 := by
  intro a b c
  induction c with
  | ident => intro x s t; rfl
  | const v => intro x s t; rfl
  | prim p => intro x s t; rfl
  | fst => intro x s t; rfl
  | snd => intro x s t; rfl
  | seq f g ihf ihg => intro x s t; simp only [run_seq]; rw [ihf x s t]; exact ihg _ _ _
  | pair f g ihf ihg =>
    intro x s t; simp only [run_pair]
    rw [ihf x s t, ihg x (f.run o1 x s).2 (f.run o2 x t).2]
  | branch tt y n iht ihy ihn =>
    intro x s t; simp only [run_branch]
    rw [iht x s t]
    split
    · exact ihy _ _ _
    · exact ihn _ _ _
  | loop c w i st ihc ihw ihi ihst =>
    intro x s t
    simp only [run_loop]
    rw [ihc x s t, ihw x (c.run o1 x s).2 (c.run o2 x t).2,
      ihi x (w.run o1 x (c.run o1 x s).2).2 (w.run o2 x (c.run o2 x t).2).2]
    exact runLoop_val _ _ _ (fun v s t => ihst (x, v) s t) _ _ _ _
  | ask => intro x s t; exact h x s t

theorem runLoop_keep {β σ : Type} (f1 : β → σ → β × σ) (f2 : β → Unit → β × Unit) (clip : β → β)
    (h : ∀ v s, f1 v s = ((f2 v ()).1, s)) (st : β) (s : σ) :
    ∀ n, runLoop f1 clip st s n = ((runLoop f2 clip st () n).1, s)
  | 0 => rfl
  | n + 1 => by
    rw [runLoop_succ, runLoop_succ, runLoop_keep f1 f2 clip h st s n, h]

/-- Pure code inside oracle code. -/
def lift {q r : Ty} {a b : Ty} (c : Pure a b) : Code q r a b := comp (Code.const ()) c

theorem lift_run {q r : Ty} {σ : Type} (o : Oracle q r σ) : ∀ {a b : Ty} (c : Pure a b) (x : a.Val) (s : σ),
    (lift c).run o x s = (Pure.eval c x, s) := by
  intro a b c
  unfold lift Pure.eval
  induction c with
  | ident => intro x s; rfl
  | const v => intro x s; rfl
  | prim p => intro x s; rfl
  | fst => intro x s; rfl
  | snd => intro x s; rfl
  | seq f g ihf ihg =>
    intro x s; simp only [comp, run_seq, ihf, ihg]
  | pair f g ihf ihg => intro x s; simp only [comp, run_pair, ihf, ihg]
  | branch t y n iht ihy ihn =>
    intro x s; simp only [comp, run_branch, iht, ihy, ihn]
    split <;> rfl
  | loop c w i st ihc ihw ihi ihst =>
    intro x s
    simp only [comp, run_loop, ihc, ihw, ihi]
    rw [runLoop_keep _ (fun v => st.run (fun (_ : Unit) (s : Unit) => ((), s)) (x, v)) _
      (fun v s => ihst (x, v) s)]
  | ask => intro x s; rfl

end OMA.mo_10972_proof

namespace OMA.mo_10972_proof
open OMA.S_mo_10972

/-! ## Evaluation of pure code -/

section pure
variable {a b c : Ty}

theorem eval_seq (f : Pure a b) (g : Pure b c) (x : a.Val) :
    Pure.eval (.seq f g) x = Pure.eval g (Pure.eval f x) := rfl
theorem eval_pair (f : Pure a b) (g : Pure a c) (x : a.Val) :
    Pure.eval (.pair f g) x = (Pure.eval f x, Pure.eval g x) := rfl
theorem eval_branch (t : Pure a .bit) (y n : Pure a b) (x : a.Val) :
    Pure.eval (.branch t y n) x = cond (Pure.eval t x) (Pure.eval y x) (Pure.eval n x) := by
  unfold Pure.eval
  rw [run_branch]
  cases h : (Code.run (fun (_ : Unit) (s : Unit) => ((), s)) t x ()).1 <;> rfl
theorem eval_fst (x : (Ty.prod a b).Val) : Pure.eval (.fst : Pure (.prod a b) a) x = x.1 := rfl
theorem eval_snd (x : (Ty.prod a b).Val) : Pure.eval (.snd : Pure (.prod a b) b) x = x.2 := rfl
theorem eval_ident (x : a.Val) : Pure.eval (.ident : Pure a a) x = x := rfl
theorem eval_const (v : b.Val) (x : a.Val) : Pure.eval (.const v : Pure a b) x = v := rfl
theorem eval_prim (p : Prim a b) (x : a.Val) : Pure.eval (.prim p) x = p.eval x := rfl

theorem runLoop_unit {β : Type} (f : β → Unit → β × Unit) (g : β → β) (clip : β → β) (h : ∀ v, (f v ()).1 = g v)
    (st : β) : ∀ n, (runLoop f clip st () n).1 = Nat.rec st (fun _ v => clip (g v)) n
  | 0 => rfl
  | n + 1 => by
    rw [runLoop_succ]
    show clip (f _ _).1 = clip (g (Nat.rec st (fun _ v => clip (g v)) n))
    rw [h, runLoop_unit f g clip h st n]

end pure

/-! ## Lists -/

theorem pre_nil (w : Word) : [] <+: w := ⟨w, rfl⟩

theorem pre_len {u w : Word} (h : u <+: w) : u.length ≤ w.length := by
  obtain ⟨t, rfl⟩ := h; simp [List.length_append]

theorem pre_eq {u w : Word} (h : u <+: w) (hl : w.length ≤ u.length) : w = u := by
  obtain ⟨t, rfl⟩ := h
  have ht : t.length = 0 := by
    have h2 := hl
    rw [List.length_append] at h2
    omega
  simp [List.length_eq_zero_iff.mp ht]

theorem pre_ext {u w : Word} (h : u <+: w) (hne : w ≠ u) : ∃ bb, u ++ [bb] <+: w := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => exact absurd (List.append_nil u) hne
  | cons bb t => exact ⟨bb, ⟨t, by simp⟩⟩

theorem pre_snoc {u w : Word} {bb : Bool} (h : u ++ [bb] <+: w) : u <+: w := by
  obtain ⟨t, rfl⟩ := h; exact ⟨[bb] ++ t, by simp⟩

/-! ## Search for a witness with membership queries -/

section search
variable {q : Ty} (B : Pure q .word) (T : Pure (.prod q .word) .bit)

def acc (x : q.Val) (w : Word) : Prop := w.length ≤ (Pure.eval B x).length ∧ Pure.eval T (x, w) = true

def VP : Verifier (.prod q .word) where
  bound := .seq .fst B
  test := .branch (.seq (.pair (.seq .fst .snd) .snd) (.prim .initialSegment))
    (.seq (.pair (.seq .fst .fst) .snd) T) (.const false)

theorem VP_acc (x : q.Val) (u w : Word) : (VP B T).accepts (x, u) w ↔ u <+: w ∧ acc B T x w := by
  show w.length ≤ (Pure.eval B x).length ∧ Pure.eval (VP B T).test ((x, u), w) = true ↔ _
  simp only [VP, eval_branch, eval_seq, eval_pair, eval_fst, eval_snd, eval_prim, eval_const, Prim.eval]
  unfold acc
  by_cases hp : u <+: w
  · simp [hp]
  · simp [hp]

theorem mem_val {q : Ty} (V : Verifier q) (x : q.Val) (s : Unit) :
    (membership V x s).1 = true ↔ ∃ w, V.accepts x w := by
  unfold membership; simp

abbrev QQ (q : Ty) := Ty.prod q .word

def stepC : Code (QQ q) .bit (QQ q) .word :=
  .branch (lift T) .snd
    (.branch (.seq (.pair .fst (.seq (.pair .snd (.const false)) (.prim .snoc))) .ask)
      (.seq (.pair .snd (.const false)) (.prim .snoc))
      (.seq (.pair .snd (.const true)) (.prim .snoc)))

def loopC : Code (QQ q) .bit q .word := .loop (lift B) (lift B) (.const []) (stepC T)

def searchC (out : Code (QQ q) .bit (QQ q) Reply) : Code (QQ q) .bit q Reply :=
  .branch (.seq (.pair .ident (.const [])) .ask) (.seq (.pair .ident (loopC B T)) out) (.const (false, []))

theorem step_T (x : q.Val) (u : Word) (s : Unit) (hT : Pure.eval T (x, u) = true) :
    ((stepC T).run (membership (VP B T)) (x, u) s).1 = u := by
  simp only [stepC, run_branch, lift_run, hT]
  rfl

theorem step_F (x : q.Val) (u : Word) (s : Unit) (hT : ¬ Pure.eval T (x, u) = true) (bb : Bool)
    (hm : (membership (VP B T) (x, u ++ [false]) ()).1 = bb) :
    ((stepC T).run (membership (VP B T)) (x, u) s).1 = u ++ [!bb] := by
  simp only [stepC, run_branch, lift_run, hT, run_seq, run_pair, Code.run, Prim.eval]
  cases s
  cases bb <;> simp [hm]

theorem loop_inv (x : q.Val) (hex : ∃ w, acc B T x w) : ∀ k,
    let u := (runLoop (fun v => (stepC T).run (membership (VP B T)) (x, v))
      (Ty.clip .word (Pure.eval B x).length) [] () k).1
    (∃ w, acc B T x w ∧ u <+: w) ∧ (acc B T x u ∨ u.length = k) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨w, hw⟩ := hex
    exact ⟨⟨w, hw, pre_nil w⟩, Or.inr rfl⟩
  | succ k ih =>
    simp only at ih ⊢
    rw [runLoop_succ]
    generalize (runLoop (fun v => (stepC T).run (membership (VP B T)) (x, v))
      (Ty.clip .word (Pure.eval B x).length) [] () k) = st at ih ⊢
    obtain ⟨u, t⟩ := st
    obtain ⟨⟨w, hw, hpw⟩, hk⟩ := ih
    simp only
    have clipid : ∀ v : Word, v.length ≤ (Pure.eval B x).length →
        Ty.clip .word (Pure.eval B x).length v = v := fun v hv => List.take_of_length_le hv
    by_cases hT : Pure.eval T (x, u) = true
    · rw [step_T B T x u () hT, clipid u (Nat.le_trans (pre_len hpw) hw.1)]
      exact ⟨⟨w, hw, hpw⟩, Or.inl ⟨Nat.le_trans (pre_len hpw) hw.1, hT⟩⟩
    · have hnacc : ¬ acc B T x u := fun h => hT h.2
      have hlen : u.length = k := hk.resolve_left hnacc
      by_cases hq : (membership (VP B T) (x, u ++ [false]) ()).1 = true
      · rw [step_F B T x u () hT true hq, Bool.not_true]
        obtain ⟨w', hw'⟩ := (mem_val _ _ _).mp hq
        obtain ⟨hp', hacc'⟩ := (VP_acc B T x _ _).mp hw'
        rw [clipid _ (Nat.le_trans (pre_len hp') hacc'.1)]
        exact ⟨⟨w', hacc', hp'⟩, Or.inr (by simp [hlen])⟩
      · rw [step_F B T x u () hT false (by simpa using hq), Bool.not_false]
        have hq' : ¬ ∃ w, (VP B T).accepts (x, u ++ [false]) w := fun h => hq ((mem_val _ _ _).mpr h)
        have hne : w ≠ u := by
          intro h; rw [h] at hw; exact hT hw.2
        obtain ⟨bb, hbb⟩ := pre_ext hpw hne
        cases bb with
        | false => exact absurd ⟨w, (VP_acc B T x _ _).mpr ⟨hbb, hw⟩⟩ hq'
        | true =>
          simp only at hbb
          rw [clipid _ (Nat.le_trans (pre_len hbb) hw.1)]
          exact ⟨⟨w, hw, hbb⟩, Or.inr (by simp [hlen])⟩

theorem loop_acc (x : q.Val) (hex : ∃ w, acc B T x w) (s : Unit) :
    acc B T x ((loopC B T).run (membership (VP B T)) x s).1 := by
  simp only [loopC, run_loop, lift_run, Code.run]
  have h := loop_inv B T x hex (Pure.eval B x).length
  simp only at h
  have e : Ty.clip .word (Pure.eval B x).length ([] : Word) = [] := by simp [Ty.clip]
  rw [e]
  obtain ⟨⟨w, hw, hpw⟩, hk⟩ := h
  rcases hk with hk | hk
  · exact hk
  · have := pre_eq hpw (by rw [hk]; exact hw.1)
    rw [← this]; exact hw

theorem search_none (out : Code (QQ q) .bit (QQ q) Reply) (x : q.Val) (s : Unit)
    (hno : ¬ ∃ w, acc B T x w) : (searchC B T out).run (membership (VP B T)) x s = ((false, []), s) := by
  simp only [searchC, run_branch, run_seq, run_pair]
  have : ¬ ((membership (VP B T) (x, []) s).1 = true) := by
    rw [mem_val]
    rintro ⟨w, hw⟩
    exact hno ⟨w, ((VP_acc B T x _ _).mp hw).2⟩
  simp only [Code.run]
  have hf : (membership (VP B T) (x, []) s).1 = false := by simpa using this
  simp only [hf]
  rfl

theorem search_some (out : Code (QQ q) .bit (QQ q) Reply) (x : q.Val) (s : Unit)
    (hex : ∃ w, acc B T x w) : ∃ u, acc B T x u ∧
      (searchC B T out).run (membership (VP B T)) x s = out.run (membership (VP B T)) (x, u) s := by
  refine ⟨((loopC B T).run (membership (VP B T)) x s).1, loop_acc B T x hex s, ?_⟩
  simp only [searchC, run_branch, run_seq, run_pair]
  have : (membership (VP B T) (x, []) s).1 = true := by
    rw [mem_val]
    obtain ⟨w, hw⟩ := hex
    exact ⟨w, (VP_acc B T x _ _).mpr ⟨pre_nil w, hw⟩⟩
  simp only [Code.run]
  simp only [this]
  rfl

end search

end OMA.mo_10972_proof

namespace OMA.mo_10972_proof
open OMA.S_mo_10972

theorem eval_loop {a b : Ty} (c w : Pure a .word) (i : Pure a b) (st : Pure (.prod a b) b) (x : a.Val) :
    Pure.eval (.loop c w i st) x =
      Nat.rec (b.clip (Pure.eval w x).length (Pure.eval i x))
        (fun _ v => b.clip (Pure.eval w x).length (Pure.eval st (x, v))) (Pure.eval c x).length := by
  unfold Pure.eval
  rw [run_loop]
  exact runLoop_unit _ (fun v => (st.run (fun (_ : Unit) (s : Unit) => ((), s)) (x, v) ()).1) _
    (fun v => rfl) _ _

theorem take_drop_step (br : Word) : ∀ k, k < br.length →
    br.take k ++ [(br.drop k).headD false] = br.take (k + 1) ∧ (br.drop k).drop 1 = br.drop (k + 1) := by
  induction br with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons bb bs ih =>
    intro k hk
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      have hk' : k < bs.length := by simp at hk; omega
      obtain ⟨h1, h2⟩ := ih k hk'
      exact ⟨congrArg (bb :: ·) h1, h2⟩

section prefixes
open Classical
variable {q : Ty} (V : Verifier q)

def accP : Pure (QQ q) .bit :=
  .branch (.seq (.pair .snd (.seq .fst V.bound)) (.prim .leLength)) V.test (.const false)

theorem accP_eval (x : q.Val) (w : Word) : Pure.eval (accP V) (x, w) = true ↔ V.accepts x w := by
  simp only [accP, eval_branch, eval_seq, eval_pair, eval_fst, eval_snd, eval_prim, eval_const, Prim.eval]
  unfold Verifier.accepts
  by_cases h : w.length ≤ (Pure.eval V.bound x).length
  · simp [h]
  · simp [h]

abbrev St : Ty := Ty.prod .word (.prod .word Reply)

def r0 : Pure (QQ q) Reply :=
  .branch (.seq (.pair .fst (.const [])) (accP V)) (.const (true, [])) (.const (false, []))
def initW : Pure (QQ q) St := .pair .snd (.pair (.const []) (r0 V))
def restC : Pure (.prod (QQ q) St) .word := .seq .snd .fst
def pC : Pure (.prod (QQ q) St) .word := .seq .snd (.seq .snd .fst)
def resC : Pure (.prod (QQ q) St) Reply := .seq .snd (.seq .snd .snd)
def newpC : Pure (.prod (QQ q) St) .word := .seq (.pair pC (.seq restC (.prim .head))) (.prim .snoc)
def stepW : Pure (.prod (QQ q) St) St :=
  .pair (.seq restC (.prim .tail)) (.pair newpC
    (.branch (.seq resC .fst) resC
      (.branch (.seq (.pair (.seq .fst .fst) newpC) (accP V)) (.pair (.const true) newpC) (.const (false, [])))))

/-- Returns the first accepted prefix of the branch, if there is one. -/
def Wp : Pure (QQ q) Reply := .seq (.loop .snd .snd (initW V) (stepW V)) (.seq .snd .snd)

def Spec (x : q.Val) (br : Word) (k : Nat) (R : Reply.Val) : Prop :=
  (R.1 = true → V.accepts x R.2) ∧ ((∃ j, j ≤ k ∧ V.accepts x (br.take j)) → R.1 = true) ∧
    R.2.length ≤ br.length

theorem Wp_inv (x : q.Val) (br : Word) : ∀ k, k ≤ br.length → ∃ R,
    (Nat.rec (St.clip br.length (Pure.eval (initW V) (x, br)))
      (fun _ v => St.clip br.length (Pure.eval (stepW V) ((x, br), v))) k : St.Val) =
      (br.drop k, (br.take k, R)) ∧ Spec V x br k R := by
  intro k
  induction k with
  | zero =>
    intro _
    by_cases h : V.accepts x []
    · have hb := (accP_eval V x []).mpr h
      refine ⟨(true, []), ?_, ⟨fun _ => h, fun _ => rfl, Nat.zero_le _⟩⟩
      show St.clip br.length (Pure.eval (initW V) (x, br)) = _
      simp only [initW, r0, eval_pair, eval_snd, eval_const, eval_branch, eval_seq, eval_fst, hb,
        cond_true, Ty.clip, List.take_length, List.take_nil, List.drop_zero, List.take_zero]
    · have hb : Pure.eval (accP V) (x, []) = false := by
        cases hc : Pure.eval (accP V) (x, []) with
        | false => rfl
        | true => exact absurd ((accP_eval V x []).mp hc) h
      refine ⟨(false, []), ?_, ⟨fun h' => absurd h' (by decide), fun ⟨j, hj, hacc⟩ => ?_, Nat.zero_le _⟩⟩
      · show St.clip br.length (Pure.eval (initW V) (x, br)) = _
        simp only [initW, r0, eval_pair, eval_snd, eval_const, eval_branch, eval_seq, eval_fst, hb,
          cond_false, Ty.clip, List.take_length, List.take_nil, List.drop_zero, List.take_zero]
      · have : j = 0 := by omega
        subst this
        exact absurd hacc h
  | succ k ih =>
    intro hk
    obtain ⟨R, hR, hS⟩ := ih (by omega)
    show ∃ R', St.clip br.length (Pure.eval (stepW V) ((x, br), (Nat.rec _ _ k : St.Val))) = _ ∧ _
    rw [hR]
    obtain ⟨h1, h2⟩ := take_drop_step br k (by omega)
    have hnew : Pure.eval (newpC (q := q)) ((x, br), (br.drop k, (br.take k, R))) = br.take (k + 1) := by
      simp only [newpC, pC, restC, eval_seq, eval_pair, eval_snd, eval_fst, eval_prim, Prim.eval]
      exact h1
    have hlen : (br.take (k + 1)).length ≤ br.length := by
      rw [List.length_take]; exact Nat.min_le_right _ _
    by_cases hR1 : R.1 = true
    · refine ⟨R, ?_, ⟨hS.1, fun _ => hR1, hS.2.2⟩⟩
      simp only [stepW, eval_pair, eval_seq, eval_branch, restC, resC, eval_snd, eval_fst, eval_prim,
        Prim.eval, hnew, hR1, cond_true, Ty.clip]
      rw [h2, List.take_of_length_le (by simp), List.take_of_length_le hlen,
        List.take_of_length_le hS.2.2, ← hR1]
    · have hR1' : R.1 = false := by simpa using hR1
      by_cases ha : V.accepts x (br.take (k + 1))
      · refine ⟨(true, br.take (k + 1)), ?_, ⟨fun _ => ha, fun _ => rfl, hlen⟩⟩
        have hb : Pure.eval (accP V) (x, br.take (k + 1)) = true := (accP_eval V _ _).mpr ha
        simp only [stepW, eval_pair, eval_seq, eval_branch, restC, resC, eval_snd, eval_fst, eval_prim,
          Prim.eval, hnew, hR1', eval_const, hb, cond_true, cond_false, Ty.clip]
        rw [h2, List.take_of_length_le (by simp), List.take_of_length_le hlen]
      · refine ⟨(false, []), ?_, ⟨fun h => absurd h (by decide), fun ⟨j, hj, hacc⟩ => ?_, Nat.zero_le _⟩⟩
        · have hb : Pure.eval (accP V) (x, br.take (k + 1)) = false := by
            cases hc : Pure.eval (accP V) (x, br.take (k + 1)) with
            | false => rfl
            | true => exact absurd ((accP_eval V _ _).mp hc) ha
          simp only [stepW, eval_pair, eval_seq, eval_branch, restC, resC, eval_snd, eval_fst, eval_prim,
            Prim.eval, hnew, hR1', eval_const, hb, cond_false, Ty.clip]
          rw [h2, List.take_of_length_le (by simp), List.take_of_length_le hlen]
          simp
        · rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
          · exact absurd (hS.2.1 ⟨j, by omega, hacc⟩) hR1
          · have : j = k + 1 := by omega
            subst this
            exact absurd hacc ha

theorem Wp_spec (x : q.Val) (br : Word) : Spec V x br br.length (Pure.eval (Wp V) (x, br)) := by
  obtain ⟨R, hR, hS⟩ := Wp_inv V x br br.length (Nat.le_refl _)
  have : Pure.eval (Wp V) (x, br) = R := by
    simp only [Wp, eval_seq, eval_loop, eval_snd]
    rw [hR]
  rw [this]; exact hS

end prefixes

end OMA.mo_10972_proof

namespace OMA.mo_10972_proof
open OMA.S_mo_10972

theorem resp_true {q : Ty} {cand : q.Val → Word → Prop} {x : q.Val} {w : Word}
    (h : Response cand x (true, w)) : cand x w := by
  unfold Response at h; rw [if_pos rfl] at h; exact h

theorem resp_false {q : Ty} {cand : q.Val → Word → Prop} {x : q.Val} {w : Word}
    (h : Response cand x (false, w)) : w = [] ∧ ¬ ∃ w, cand x w := by
  unfold Response at h; rw [if_neg Bool.false_ne_true] at h; exact h

theorem resp_of_true {q : Ty} {cand : q.Val → Word → Prop} {x : q.Val} {w : Word}
    (h : cand x w) : Response cand x (true, w) := by
  unfold Response; rw [if_pos rfl]; exact h

theorem resp_of_false {q : Ty} {cand : q.Val → Word → Prop} {x : q.Val}
    (h : ¬ ∃ w, cand x w) : Response cand x (false, []) := by
  unfold Response; rw [if_neg Bool.false_ne_true]; exact ⟨rfl, h⟩

theorem A_to_P (L : Set Word) (h : AskAndReceive L) : PNP L := by
  obtain ⟨q, V, c, hc⟩ := h
  let S := searchC V.bound V.test (.pair (.const true) .snd)
  refine ⟨QQ q, VP V.bound V.test, comp S c, fun x s => ?_⟩
  rw [comp_run S (fun x s => S.run (membership (VP V.bound V.test)) x s) _ (fun x s => rfl)]
  refine hc Unit _ (fun x s => ?_) x s
  by_cases hex : ∃ w, acc V.bound V.test x w
  · obtain ⟨u, hu, he⟩ := search_some V.bound V.test (.pair (.const true) .snd) x s hex
    show Response V.accepts x (S.run _ x s).1
    rw [he]
    exact resp_of_true hu
  · show Response V.accepts x (S.run _ x s).1
    rw [search_none V.bound V.test _ x s hex]
    exact resp_of_false hex

theorem bit_eq {q : Ty} (V : Verifier q) {cand : q.Val → Word → Prop} (x : q.Val) (a : Reply.Val) (t : Unit)
    (hr : Response cand x a) (h1 : ∀ w, cand x w → V.accepts x w)
    (h2 : (∃ w, V.accepts x w) → ∃ w, cand x w) : a.1 = (membership V x t).1 := by
  obtain ⟨b, w⟩ := a
  cases b with
  | true => exact ((mem_val V x t).mpr ⟨w, h1 w (resp_true hr)⟩).symm
  | false =>
    cases hm : (membership V x t).1 with
    | false => rfl
    | true => exact absurd (h2 ((mem_val V x t).mp hm)) (resp_false hr).2

theorem P_to_search {q : Ty} (V : Verifier q) (cand : q.Val → Word → Prop) (L : Set Word)
    (c : Code q .bit .word .bit) (hc : Correct L c (membership V))
    (h1 : ∀ x w, cand x w → V.accepts x w) (h2 : ∀ x, (∃ w, V.accepts x w) → ∃ w, cand x w) :
    WithSearch L cand := by
  refine ⟨comp (.seq .ask .fst) c, fun σ o hresp x s => ?_⟩
  let o2 : Oracle q .bit σ := fun x s => ((o x s).1.1, (o x s).2)
  rw [comp_run (.seq .ask .fst) o2 o (fun x s => rfl)]
  rw [val_indep o2 (membership V) (fun x s t => bit_eq V x (o x s).1 t (hresp x s) (h1 x) (h2 x)) c x s ()]
  exact hc x ()

theorem P_to_A (L : Set Word) (h : PNP L) : AskAndReceive L := by
  obtain ⟨q, V, c, hc⟩ := h
  exact ⟨q, V, P_to_search V V.accepts L c hc (fun _ _ h => h) (fun _ h => h)⟩

def T2 {q : Ty} (V : Verifier q) (W : Pure (.prod q .word) Reply) : Pure (QQ q) .bit :=
  .branch (.seq (.pair (.seq .fst V.bound) .snd) (.prim .leLength))
    (.branch (.seq W .fst) (.seq (.pair .fst (.seq W .snd)) (accP V)) (.const false)) (.const false)

theorem T2_iff {q : Ty} (V : Verifier q) (W : Pure (.prod q .word) Reply) (x : q.Val) (br : Word) :
    Pure.eval (T2 V W) (x, br) = true ↔ (Pure.eval V.bound x).length ≤ br.length ∧
      (Pure.eval W (x, br)).1 = true ∧ V.accepts x (Pure.eval W (x, br)).2 := by
  simp only [T2, eval_branch, eval_seq, eval_pair, eval_fst, eval_snd, eval_prim, eval_const, Prim.eval]
  by_cases h1 : (Pure.eval V.bound x).length ≤ br.length
  · simp only [h1, decide_true, cond_true, true_and]
    cases h2 : (Pure.eval W (x, br)).1
    · simp
    · simp only [cond_true, true_and]
      exact accP_eval V x _
  · simp [h1]

theorem Par_to_P (L : Set Word) (h : Parallel L) : PNP L := by
  obtain ⟨q, V, W, c, hc⟩ := h
  let S := searchC V.bound (T2 V W) (lift W)
  refine ⟨QQ q, VP V.bound (T2 V W), comp S c, fun x s => ?_⟩
  rw [comp_run S (fun x s => S.run (membership (VP V.bound (T2 V W))) x s) _ (fun x s => rfl)]
  refine hc Unit _ (fun x s => ?_) x s
  show Response (ParallelCandidates V W) x (S.run _ x s).1
  by_cases hex : ∃ w, acc V.bound (T2 V W) x w
  · obtain ⟨u, hu, he⟩ := search_some V.bound (T2 V W) (lift W) x s hex
    rw [he, lift_run]
    obtain ⟨hl, hT⟩ := hu
    obtain ⟨hl2, hb, ha⟩ := (T2_iff V W x u).mp hT
    show Response (ParallelCandidates V W) x (Pure.eval W (x, u))
    generalize hWe : Pure.eval W (x, u) = R at hb ha
    obtain ⟨b, w⟩ := R
    simp only at hb ha
    subst hb
    exact resp_of_true ⟨ha, u, Nat.le_antisymm hl hl2, hWe⟩
  · rw [search_none V.bound (T2 V W) _ x s hex]
    refine resp_of_false ?_
    rintro ⟨w, ha, br, hbr, hW⟩
    refine hex ⟨br, Nat.le_of_eq hbr, (T2_iff V W x br).mpr ⟨Nat.le_of_eq hbr.symm, ?_, ?_⟩⟩
    · rw [hW]
    · rw [hW]; exact ha

theorem P_to_Par (L : Set Word) (h : PNP L) : Parallel L := by
  obtain ⟨q, V, c, hc⟩ := h
  refine ⟨q, V, Wp V, P_to_search V (ParallelCandidates V (Wp V)) L c hc (fun _ _ h => h.1) (fun x hx => ?_)⟩
  obtain ⟨w, hw⟩ := hx
  let N := (Pure.eval V.bound x).length
  let br := w ++ List.replicate (N - w.length) false
  have hbr : br.length = N := by
    simp only [br, List.length_append, List.length_replicate]
    have := hw.1
    omega
  have hS := Wp_spec V x br
  have htake : br.take w.length = w := by simp [br]
  have h1 : (Pure.eval (Wp V) (x, br)).1 = true :=
    hS.2.1 ⟨w.length, by rw [hbr]; exact hw.1, by rw [htake]; exact hw⟩
  refine ⟨(Pure.eval (Wp V) (x, br)).2, hS.1 h1, br, hbr, ?_⟩
  generalize Pure.eval (Wp V) (x, br) = R at h1 ⊢
  obtain ⟨b, v⟩ := R
  simp only at h1
  rw [h1]

/-! ## Coins and batches -/

theorem chunk_length (tape : Nat → Bool) (i : Nat) : ∀ n, (chunk tape i n).length = n
  | 0 => rfl
  | n + 1 => by simp [chunk, chunk_length tape i n]

def Rb : Code .unit .bit .word .word :=
  .loop .ident .ident (.const []) (.seq (.pair .snd (.seq (.const ()) .ask)) (.prim .snoc))

theorem Rb_loop (tape : Nat → Bool) (req : Word) (i : Nat) : ∀ k, k ≤ req.length →
    runLoop (fun v => (Code.seq (Code.pair (Code.snd : Code .unit .bit (.prod .word .word) .word)
      (Code.seq (Code.const ()) Code.ask)) (Code.prim Prim.snoc)).run (coin tape) (req, v))
      (Ty.clip .word req.length) (Ty.clip .word req.length []) i k = (chunk tape i k, i + k) := by
  intro k
  induction k with
  | zero => intro _; show (Ty.clip .word req.length [], i) = ([], i + 0); simp [Ty.clip]
  | succ k ih =>
    intro hk
    rw [runLoop_succ, ih (by omega)]
    show (Ty.clip .word req.length (chunk tape i k ++ [tape (i + k)]), i + k + 1) = _
    rw [show Ty.clip .word req.length (chunk tape i k ++ [tape (i + k)]) = chunk tape i k ++ [tape (i + k)]
      from List.take_of_length_le (by simp [chunk_length]; omega)]
    rfl

theorem Rb_run (tape : Nat → Bool) (req : Word) (i : Nat) : Rb.run (coin tape) req i = batch tape req i := by
  exact Rb_loop tape req i req.length (Nat.le_refl _)

def Rc : Code .word .word .unit .bit := .seq (.seq (.const [false]) .ask) (.prim .head)

theorem Rc_run (tape : Nat → Bool) (u : Unit) (i : Nat) : Rc.run (batch tape) u i = coin tape u i := rfl

end OMA.mo_10972_proof

namespace OMA.mo_10972_proof
open OMA.S_mo_10972

theorem succ_eq {q r q' r' : Ty} (R : Code q' r' q r) (o : (Nat → Bool) → Oracle q r Nat)
    (o' : (Nat → Bool) → Oracle q' r' Nat) (hR : ∀ tape x s, R.run (o' tape) x s = o tape x s)
    (L : Set Word) (c : Code q r .word .bit) (x : Word) (n : Nat) :
    successes L (comp R c) o' x n = successes L c o x n := by
  unfold successes
  ext seed
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    comp_run R (o (seedTape seed)) (o' (seedTape seed)) (hR (seedTape seed))]

theorem BE_transfer {q r q' r' : Ty} (R : Code q' r' q r) (o : (Nat → Bool) → Oracle q r Nat)
    (o' : (Nat → Bool) → Oracle q' r' Nat) (hR : ∀ tape x s, R.run (o' tape) x s = o tape x s)
    (L : Set Word) (h : BoundedError L o) : BoundedError L o' := by
  obtain ⟨c, p, hb, hs⟩ := h
  refine ⟨comp R c, p, fun x tape => ?_, fun x => ?_⟩
  · rw [comp_run R (o tape) (o' tape) (hR tape)]; exact hb x tape
  · rw [succ_eq R o o' hR]; exact hs x

theorem solve : type_of% @OMA.S_mo_10972.main :=
  ⟨funext fun L => propext ⟨A_to_P L, P_to_A L⟩, funext fun L => propext ⟨Par_to_P L, P_to_Par L⟩,
    funext fun L => propext ⟨BE_transfer Rb batch coin (fun tape x s => Rb_run tape x s) L,
      BE_transfer Rc coin batch (fun tape x s => Rc_run tape x s) L⟩⟩

end OMA.mo_10972_proof

theorem OMA.solution : type_of% @OMA.S_mo_10972.main := OMA.mo_10972_proof.solve
