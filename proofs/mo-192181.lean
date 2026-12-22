import OMAStatements.S_mo_192181
import Mathlib

namespace OMA.mo_192181_proof

open OMA.S_mo_192181

/-- A Hilbert system with the K, S and double-negation axioms. -/
structure Hil (F : Type) where
  imp : F → F → F
  bot : F
  Thm : F → Prop
  k : ∀ a b : F, Thm (imp a (imp b a))
  s : ∀ a b c : F, Thm (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  dn : ∀ a : F, Thm (imp (imp (imp a bot) bot) a)
  mp : ∀ a b : F, Thm (imp a b) → Thm a → Thm b

section lib
variable {F : Type} (H : Hil F)

/-- negation -/
def Hil.neg (a : F) : F := H.imp a H.bot
/-- conjunction -/
def Hil.and (a b : F) : F := H.neg (H.imp a (H.neg b))

theorem kI {a b : F} (hb : H.Thm b) : H.Thm (H.imp a b) := H.mp _ _ (H.k b a) hb

theorem app {c a b : F} (f : H.Thm (H.imp c (H.imp a b))) (g : H.Thm (H.imp c a)) :
    H.Thm (H.imp c b) := H.mp _ _ (H.mp _ _ (H.s c a b) f) g

theorem idI (a : F) : H.Thm (H.imp a a) := app H (H.k a (H.imp a a)) (H.k a a)

theorem comp {a b c : F} (f : H.Thm (H.imp a b)) (g : H.Thm (H.imp b c)) :
    H.Thm (H.imp a c) := app H (kI H g) f

theorem app2 {c p q r : F} (f : H.Thm (H.imp c (H.imp p (H.imp q r))))
    (g : H.Thm (H.imp c (H.imp p q))) : H.Thm (H.imp c (H.imp p r)) :=
  app H (app H (kI H (H.s p q r)) f) g

theorem efq (a : F) : H.Thm (H.imp H.bot a) :=
  comp H (H.k H.bot (H.imp a H.bot)) (H.dn a)

theorem negElim (a x : F) : H.Thm (H.imp (H.neg a) (H.imp a x)) :=
  app2 H (kI H (kI H (efq H x))) (idI H (H.imp a H.bot))

theorem contra {p q : F} (f : H.Thm (H.imp p q)) : H.Thm (H.imp (H.neg q) (H.neg p)) :=
  app2 H (H.k (H.imp q H.bot) p) (kI H f)

theorem andE1 (a b : F) : H.Thm (H.imp (H.and a b) a) :=
  comp H (contra H (negElim H a (H.neg b))) (H.dn a)

theorem andE2 (a b : F) : H.Thm (H.imp (H.and a b) b) :=
  comp H (contra H (H.k (H.neg b) a)) (H.dn b)

theorem pmp (a x : F) : H.Thm (H.imp a (H.imp (H.imp a x) x)) :=
  app2 H (kI H (idI H (H.imp a x))) (H.k a (H.imp a x))

theorem app3 {c d p q r : F} (f : H.Thm (H.imp c (H.imp d (H.imp p (H.imp q r)))))
    (g : H.Thm (H.imp c (H.imp d (H.imp p q)))) : H.Thm (H.imp c (H.imp d (H.imp p r))) :=
  app2 H (app2 H (kI H (kI H (H.s p q r))) f) g

theorem pairing (a b : F) : H.Thm (H.imp a (H.imp b (H.and a b))) :=
  app3 H (comp H (pmp H a (H.neg b)) (H.k (H.imp (H.imp a (H.neg b)) (H.neg b)) b))
    (kI H (H.k b (H.imp a (H.neg b))))

theorem pair2 {c d x y : F} (fx : H.Thm (H.imp c (H.imp d x)))
    (fy : H.Thm (H.imp c (H.imp d y))) : H.Thm (H.imp c (H.imp d (H.and x y))) :=
  app2 H (app2 H (kI H (kI H (pairing H x y))) fx) fy

theorem andI {a b : F} (ha : H.Thm a) (hb : H.Thm b) : H.Thm (H.and a b) :=
  H.mp _ _ (H.mp _ _ (pairing H a b) ha) hb

theorem lift1 {c d x : F} (f : H.Thm (H.imp c x)) : H.Thm (H.imp c (H.imp d x)) :=
  comp H f (H.k x d)

end lib

/-- the Hilbert system of a provability theory -/
def ofT (T : ProvTheory) : Hil T.Form := ⟨T.imp, T.bot, T.Thm, T.axK, T.axS, T.axDN, T.mp⟩

/-- the Hilbert system `GL` -/
def GLH : Hil ModalForm :=
  ⟨ModalForm.imp, ModalForm.bot, GLProof, GLProof.axK, GLProof.axS, GLProof.axDN,
    fun _ _ h1 h2 => GLProof.mp h1 h2⟩

theorem lob (T : ProvTheory) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) (ψ : T.Form) (hψ : T.Thm (T.imp (T.Box ψ) ψ)) : T.Thm ψ := by
  obtain ⟨δ, hδ⟩ := hd ψ
  have e : (ofT T).Thm ((ofT T).and (T.imp δ (T.imp (T.Box δ) ψ)) (T.imp (T.imp (T.Box δ) ψ) δ)) :=
    hδ
  have d1 : T.Thm (T.imp δ (T.imp (T.Box δ) ψ)) := (ofT T).mp _ _ (andE1 (ofT T) _ _) e
  have d2 : T.Thm (T.imp (T.imp (T.Box δ) ψ) δ) := (ofT T).mp _ _ (andE2 (ofT T) _ _) e
  have hB1 := h1 _ d1
  have hB2 : T.Thm (T.imp (T.Box δ) (T.Box (T.imp (T.Box δ) ψ))) := T.mp _ _ (h2 _ _) hB1
  have hB3 : T.Thm (T.imp (T.Box δ) (T.imp (T.Box (T.Box δ)) (T.Box ψ))) :=
    comp (ofT T) hB2 (h2 _ _)
  have hB4 : T.Thm (T.imp (T.Box δ) (T.Box ψ)) := app (ofT T) hB3 (h3 δ)
  have hB5 : T.Thm (T.imp (T.Box δ) ψ) := comp (ofT T) hB4 hψ
  have hδ' : T.Thm δ := T.mp _ _ d2 hB5
  exact T.mp _ _ hB5 (h1 _ hδ')

theorem g2 (T : ProvTheory) (hc : Consistent T) (h1 : HBL1 T) (h2 : HBL2 T) (h3 : HBL3 T)
    (hd : HasNegBoxDiag T) : ¬ T.Thm (tNeg T (T.Box T.bot)) := fun h =>
  hc (lob T h1 h2 h3 hd T.bot h)

theorem dist {a b : ModalForm} (h : GLProof (.imp a b)) : GLProof (.imp (.box a) (.box b)) :=
  GLProof.mp (GLProof.axDist a b) (GLProof.nec h)

theorem sound (F : KripkeFrame) (hF : IsGLFrame F) {φ : ModalForm} (h : GLProof φ) :
    ValidInFrame F φ := by
  induction h with
  | axK φ ψ => intro V w a _; exact a
  | axS φ ψ χ => intro V w f g a; exact f a (g a)
  | axDN φ =>
    intro V w hnn
    exact Classical.byContradiction hnn
  | axDist φ ψ => intro V w hb ha u hu; exact hb u hu (ha u hu)
  | axLob φ =>
    intro V w hL u hu
    exact hF.2.induction (C := fun u => F.Rel w u → Forces F V u φ) u
      (fun u ih hwu => hL u hwu (fun v huv => ih v huv (hF.1 _ _ _ hwu huv))) hu
  | mp _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
  | nec _ ih => intro V w u _; exact ih V u

/-- the one-point frame with empty relation -/
def F0 : KripkeFrame := ⟨Unit, fun _ _ => False⟩

theorem hF0 : IsGLFrame F0 :=
  ⟨fun _ _ _ h _ => h.elim, ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩⟩

/-- the two-point frame `false → true` -/
def F1 : KripkeFrame := ⟨Bool, fun a b => a = false ∧ b = true⟩

theorem hF1 : IsGLFrame F1 := by
  refine ⟨?_, ?_⟩
  · rintro x y z ⟨_, rfl⟩ ⟨h, _⟩
    exact absurd h (by decide)
  · have acc_true : Acc (fun x y : F1.World => F1.Rel y x) true :=
      ⟨_, fun y h => absurd h.1 (by decide)⟩
    have acc_false : Acc (fun x y : F1.World => F1.Rel y x) false :=
      ⟨_, fun y h => by
        obtain ⟨-, rfl⟩ := h
        exact acc_true⟩
    exact ⟨fun b => by
      cases b with
      | false => exact acc_false
      | true => exact acc_true⟩

/-- propositional model with a given box -/
def propT (B : Prop → Prop) : ProvTheory where
  Form := Prop
  bot := False
  imp := fun a b => a → b
  Box := B
  Thm := fun p => p
  axK := fun _ _ a _ => a
  axS := fun _ _ _ f g a => f a (g a)
  axDN := fun _ h => Classical.byContradiction h
  mp := fun _ _ f a => f a

/-- the proposition `w = true` -/
def pB : Bool → Prop := fun w => w = true

/-- a non-normal box on `Bool → Prop` -/
def tB : ProvTheory where
  Form := Bool → Prop
  bot := fun _ => False
  imp := fun a b w => a w → b w
  Box := fun φ _ => φ = (fun _ => True) ∨ φ = pB ∨ φ = (fun w => pB w → False)
  Thm := fun φ => ∀ w, φ w
  axK := fun _ _ _ a _ => a
  axS := fun _ _ _ _ f g a => f a (g a)
  axDN := fun _ _ h => Classical.byContradiction h
  mp := fun _ _ f a w => f w (a w)

theorem tB_nobot (w : Bool) : ¬ tB.Box tB.bot w := by
  rintro (h | h | h)
  · exact cast (congrFun h true).symm trivial
  · exact cast (congrFun h true).symm rfl
  · exact cast (congrFun h false).symm (fun h' => Bool.false_ne_true h')

/-- a serial non-transitive Kripke relation on `Fin 3` -/
def RC (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 2)

instance (a b : Fin 3) : Decidable (RC a b) := by unfold RC; infer_instance

/-- the Kripke model on `Fin 3` -/
def tC : ProvTheory where
  Form := Fin 3 → Prop
  bot := fun _ => False
  imp := fun a b w => a w → b w
  Box := fun φ w => ∀ u, RC w u → φ u
  Thm := fun φ => ∀ w, φ w
  axK := fun _ _ _ a _ => a
  axS := fun _ _ _ _ f g a => f a (g a)
  axDN := fun _ _ h => Classical.byContradiction h
  mp := fun _ _ f a w => f w (a w)

end OMA.mo_192181_proof

open OMA.S_mo_192181 OMA.mo_192181_proof in
theorem OMA.solution : type_of% @OMA.S_mo_192181.main := by
  refine ⟨lob, g2, ?_, ?_, ?_, fun F hF φ h => sound F hF h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- (2)
  · intro T hc hcon
    refine Classical.byContradiction fun hn => ?_
    have a1 : HBL1 T := Classical.byContradiction fun n => hn (Or.inl n)
    have a2 : HBL2 T := Classical.byContradiction fun n => hn (Or.inr (Or.inl n))
    have a3 : HBL3 T := Classical.byContradiction fun n => hn (Or.inr (Or.inr (Or.inl n)))
    have a4 : HasNegBoxDiag T := Classical.byContradiction fun n => hn (Or.inr (Or.inr (Or.inr n)))
    exact g2 T hc a1 a2 a3 a4 hcon
  -- (3a)
  · intro φ
    let A := GLH.and φ (.box φ)
    have e2 : GLProof (.imp (.box A) (.box (.box φ))) := dist (andE2 GLH φ (.box φ))
    have e4 : GLProof (.imp (.box A) (.box φ)) := dist (andE1 GLH φ (.box φ))
    have e5 : GLProof (.imp φ (.imp (.box A) A)) :=
      pair2 GLH (GLH.k φ (.box A)) (kI GLH e4)
    have e7 : GLProof (.imp (.box φ) (.box A)) := comp GLH (dist e5) (GLProof.axLob A)
    exact comp GLH e7 e2
  -- (3b)
  · have f1 : GLProof (.imp mCon (mNeg (.box mCon))) := contra GLH (GLProof.axLob .bot)
    have f2 : GLProof (.imp (mNeg (.box mCon)) mCon) := contra GLH (dist (efq GLH mCon))
    exact andI GLH f1 f2
  -- (3d)
  · refine ⟨fun h => sound F0 hF0 h (fun _ _ => False) (), fun h => ?_, fun h => ?_⟩
    · exact sound F0 hF0 h (fun _ _ => False) () (fun _ hu => hu.elim)
    · exact sound F1 hF1 h (fun _ _ => False) false true ⟨rfl, rfl⟩
  -- (4)
  · intro T hc h1 h2 h3 hd
    refine ⟨?_, ?_, ?_⟩
    · have hX := pmp (ofT T) (T.Box T.bot) T.bot
      exact T.mp _ _ (pmp (ofT T) (T.imp (T.Box T.bot) (T.imp (T.imp (T.Box T.bot) T.bot) T.bot))
        T.bot) hX
    · intro φ ψ
      have a1 := lift1 (ofT T) (d := (guardedTheory T).Box φ)
        (andE1 (ofT T) (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
      have a2 := kI (ofT T) (a := (guardedTheory T).Box (T.imp φ ψ))
        (andE1 (ofT T) (T.Box φ) (tNeg T (T.Box T.bot)))
      have a3 := app2 (ofT T) (app2 (ofT T) (kI (ofT T) (kI (ofT T) (h2 φ ψ))) a1) a2
      have a4 := lift1 (ofT T) (d := (guardedTheory T).Box φ)
        (andE2 (ofT T) (T.Box (T.imp φ ψ)) (tNeg T (T.Box T.bot)))
      exact pair2 (ofT T) a3 a4
    · intro hg
      have := hg (T.imp T.bot T.bot) (idI (ofT T) T.bot)
      exact g2 T hc h1 h2 h3 hd (T.mp _ _ (andE2 (ofT T) _ _) this)
  -- (5a)
  · refine ⟨propT (fun _ => False), fun h => h, fun h => h, fun _ _ h => h.elim, fun h => h True trivial⟩
  -- (5b)
  · refine ⟨tB, fun h => h true, fun w h => tB_nobot w h, ?_, ?_, ?_⟩
    · intro φ h w
      refine Or.inl ?_
      exact funext fun v => propext ⟨fun _ => trivial, fun _ => h v⟩
    · intro φ w hb
      refine Or.inl ?_
      exact funext fun v => propext ⟨fun _ => trivial, fun _ => hb⟩
    · intro h
      exact tB_nobot true (h pB (fun _ => False) true (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
  -- (5c)
  · refine ⟨tC, fun h => h 0, ?_, fun φ h w u _ => h u, fun φ ψ w hb ha u hu => hb u hu (ha u hu), ?_⟩
    · intro w h
      rcases w with ⟨_ | _ | _ | n, hn⟩
      · exact h 1 (Or.inl ⟨rfl, rfl⟩)
      · exact h 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact h 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact absurd hn (by omega)
    · intro h
      have hb : tC.Box (fun w : Fin 3 => w = 1) 0 := by
        intro u hu
        rcases hu with ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · rfl
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      have := h (fun w : Fin 3 => w = 1) 0 hb 1 (by decide) 2 (by decide)
      exact absurd this (by decide)
  -- (5d)
  · refine ⟨propT id, fun h => h, fun h => h, fun _ h => h, fun _ _ f a => f a, fun _ a => a, ?_⟩
    intro h
    obtain ⟨δ, hδ⟩ := h False
    exact hδ (fun h1 h2 => (fun nd => nd (h2 nd)) (fun d => h1 d d))
