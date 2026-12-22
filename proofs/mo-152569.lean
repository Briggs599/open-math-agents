import OMAStatements.S_mo_152569

namespace OMA.S_mo_152569

theorem evLift (c : Nat) (ρ ρ' : Nat → Nat) (h : ∀ i, ρ' (if i < c then i else i + 1) = ρ i) :
    ∀ t, evalTerm ρ' (liftTerm c t) = evalTerm ρ t := by
  intro t; induction t with
  | zero => rfl
  | var n =>
    have := h n; by_cases hn : n < c
    · rw [if_pos hn] at this; simp only [liftTerm, if_pos hn, evalTerm, this]
    · rw [if_neg hn] at this; simp only [liftTerm, if_neg hn, evalTerm, this]
  | succ t ih => simp [liftTerm, evalTerm, ih]
  | add a b iha ihb => simp [liftTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp [liftTerm, evalTerm, iha, ihb]

theorem evSubst (c : Nat) (u : Term) (ρ ρ' : Nat → Nat)
    (h : ∀ i, (if i < c then ρ i else if i = c then evalTerm ρ u else ρ (i - 1)) = ρ' i) :
    ∀ t, evalTerm ρ (substTerm c u t) = evalTerm ρ' t := by
  intro t; induction t with
  | zero => rfl
  | var n =>
    have := h n; by_cases hn : n < c
    · rw [if_pos hn] at this; simp only [substTerm, if_pos hn, evalTerm, this]
    · by_cases hn' : n = c
      · rw [if_neg hn, if_pos hn'] at this; simp only [substTerm, if_neg hn, if_pos hn', evalTerm, this]
      · rw [if_neg hn, if_neg hn'] at this; simp only [substTerm, if_neg hn, if_neg hn', evalTerm, this]
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add a b iha ihb => simp [substTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp [substTerm, evalTerm, iha, ihb]

theorem sh0z (ρ : Nat → Nat) (n : Nat) : shift0 ρ 0 n 0 = n := rfl
theorem sh0s (ρ : Nat → Nat) (n i : Nat) : shift0 ρ 0 n (i + 1) = ρ i := by simp [shift0]

section
variable {Λ : Type} [DecidableEq Λ]

theorem satL0 : ∀ (φ : Form Λ) (c : Nat) (ρ ρ' : Nat → Nat) ρ2,
    (∀ i, ρ' (if i < c then i else i + 1) = ρ i) → (RamSat ρ' ρ2 (liftForm0 c φ) ↔ RamSat ρ ρ2 φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intro c ρ ρ' ρ2 h; simp only [liftForm0, RamSat, evLift c ρ ρ' h]
  | mem t α X => intro c ρ ρ' ρ2 h; simp only [liftForm0, RamSat, evLift c ρ ρ' h]
  | imp φ ψ ih1 ih2 => intro c ρ ρ' ρ2 h; exact imp_congr (ih1 c ρ ρ' ρ2 h) (ih2 c ρ ρ' ρ2 h)
  | all0 φ ih =>
    intro c ρ ρ' ρ2 h; exact forall_congr' fun n => ih (c + 1) _ _ ρ2 fun i => by
      cases i with
      | zero => rfl
      | succ i =>
        have := h i; by_cases hi : i < c
        · rw [if_pos hi] at this; rw [if_pos (by omega), sh0s, sh0s, this]
        · rw [if_neg hi] at this; rw [if_neg (by omega), sh0s, sh0s, this]
  | all2 α φ ih => intro c ρ ρ' ρ2 h; exact forall_congr' fun X => ih c ρ ρ' _ h

theorem satS0 : ∀ (φ : Form Λ) (c : Nat) (u : Term) (ρ ρ' : Nat → Nat) ρ2,
    (∀ i, (if i < c then ρ i else if i = c then evalTerm ρ u else ρ (i - 1)) = ρ' i) →
    (RamSat ρ ρ2 (substForm0 c u φ) ↔ RamSat ρ' ρ2 φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intro c u ρ ρ' ρ2 h; simp only [substForm0, RamSat, evSubst c u ρ ρ' h]
  | mem t α X => intro c u ρ ρ' ρ2 h; simp only [substForm0, RamSat, evSubst c u ρ ρ' h]
  | imp φ ψ ih1 ih2 => intro c u ρ ρ' ρ2 h; exact imp_congr (ih1 c u ρ ρ' ρ2 h) (ih2 c u ρ ρ' ρ2 h)
  | all0 φ ih =>
    intro c u ρ ρ' ρ2 h; exact forall_congr' fun n => ih (c + 1) _ _ _ ρ2 fun i => by
      have e : evalTerm (shift0 ρ 0 n) (liftTerm 0 u) = evalTerm ρ u :=
        evLift 0 ρ _ (fun i => by simp [shift0]) u
      cases i with
      | zero => rfl
      | succ i =>
        have := h i
        by_cases hi : i < c
        · rw [if_pos hi] at this; rw [if_pos (by omega), sh0s, sh0s, this]
        · by_cases hi' : i = c
          · rw [if_neg hi, if_pos hi'] at this; rw [if_neg (by omega), if_pos (by omega), e, sh0s, this]
          · rw [if_neg hi, if_neg hi'] at this
            rw [if_neg (by omega), if_neg (by omega), sh0s]
            obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
            rw [Nat.add_sub_cancel, sh0s]; exact this
  | all2 α φ ih => intro c u ρ ρ' ρ2 h; exact forall_congr' fun X => ih c u ρ ρ' _ h

theorem satL2 : ∀ (φ : Form Λ) (β : Λ) (c : Nat) ρ (ρ2 ρ2' : Λ → Nat → Nat → Prop),
    (∀ α X, ρ2' α (if α = β then liftIdx c X else X) = ρ2 α X) →
    (RamSat ρ ρ2' (liftForm2 β c φ) ↔ RamSat ρ ρ2 φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intros; exact Iff.rfl
  | mem t α X => intro β c ρ ρ2 ρ2' h; simp only [liftForm2, RamSat, h]
  | imp φ ψ ih1 ih2 => intro β c ρ ρ2 ρ2' h; exact imp_congr (ih1 β c ρ ρ2 ρ2' h) (ih2 β c ρ ρ2 ρ2' h)
  | all0 φ ih => intro β c ρ ρ2 ρ2' h; exact forall_congr' fun n => ih β c _ ρ2 ρ2' h
  | all2 α φ ih =>
    intro β c ρ ρ2 ρ2' h; exact forall_congr' fun Y => ih β _ ρ _ _ fun α' X => by
      by_cases e1 : α' = α
      · subst e1
        by_cases e2 : α' = β
        · subst e2
          cases X with
          | zero => simp [shift2, liftIdx]
          | succ j =>
            have := h α' j
            have hl : liftIdx (c + 1) (j + 1) = liftIdx c j + 1 := by simp only [liftIdx]; split <;> split <;> omega
            simp only [shift2, ↓reduceIte, hl] at this ⊢
            simpa using this
        · simp only [shift2, ↓reduceIte, if_neg e2]
          cases X with
          | zero => rfl
          | succ j => have := h α' j; rw [if_neg e2] at this; simp only [if_neg (Nat.succ_ne_zero j)]; exact this
      · by_cases e2 : α' = β
        · subst e2
          have hab : ¬ α = α' := fun e => e1 e.symm
          simp only [shift2, if_neg e1, ↓reduceIte, if_neg hab]; simpa using h α' X
        · simp only [shift2, if_neg e1, if_neg e2]; have := h α' X; rw [if_neg e2] at this; exact this

end
end OMA.S_mo_152569
namespace OMA.S_mo_152569
section
variable {Λ : Type} [DecidableEq Λ]

theorem satS2 : ∀ (φ : Form Λ) (β : Λ) (c v : Nat) ρ (ρ2 ρ2' : Λ → Nat → Nat → Prop),
    (∀ α X, ρ2 α (if α = β then substIdx c v X else X) = ρ2' α X) →
    (RamSat ρ ρ2 (substForm2 β c v φ) ↔ RamSat ρ ρ2' φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intros; exact Iff.rfl
  | mem t α X => intro β c v ρ ρ2 ρ2' h; simp only [substForm2, RamSat, h]
  | imp φ ψ ih1 ih2 => intro β c v ρ ρ2 ρ2' h; exact imp_congr (ih1 β c v ρ ρ2 ρ2' h) (ih2 β c v ρ ρ2 ρ2' h)
  | all0 φ ih => intro β c v ρ ρ2 ρ2' h; exact forall_congr' fun n => ih β c v _ ρ2 ρ2' h
  | all2 α φ ih =>
    intro β c v ρ ρ2 ρ2' h
    by_cases e : α = β
    · subst e; simp only [substForm2, ↓reduceIte]
      exact forall_congr' fun Y => ih α (c + 1) (v + 1) ρ _ _ fun α' X => by
        by_cases e1 : α' = α
        · subst e1
          cases X with
          | zero => simp [shift2, substIdx]
          | succ j =>
            have := h α' j
            have hl : substIdx (c + 1) (v + 1) (j + 1) = substIdx c v j + 1 := by
              simp only [substIdx]; split <;> split <;> (try split) <;> (try split) <;> omega
            simp only [shift2, ↓reduceIte, hl] at this ⊢
            simpa using this
        · simp only [shift2, if_neg e1]; have := h α' X; rw [if_neg e1] at this; exact this
    · simp only [substForm2, if_neg e]
      exact forall_congr' fun Y => ih β c v ρ _ _ fun α' X => by
        by_cases e1 : α' = α
        · subst e1
          simp only [shift2, ↓reduceIte, if_neg e]
          cases X with
          | zero => rfl
          | succ j => have := h α' j; rw [if_neg e] at this; simpa using this
        · by_cases e2 : α' = β
          · subst e2; simp only [shift2, if_neg e1, ↓reduceIte]; simpa using h α' X
          · simp only [shift2, if_neg e1, if_neg e2]; have := h α' X; rw [if_neg e2] at this; exact this

theorem satLB (lt : Λ → Λ → Prop) (β : Λ) : ∀ (φ : Form Λ) ρ (ρ2 ρ2' : Λ → Nat → Nat → Prop),
    LevelsBelow lt β φ → (∀ α, lt α β → ρ2 α = ρ2' α) → (RamSat ρ ρ2 φ ↔ RamSat ρ ρ2' φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intros; exact Iff.rfl
  | mem t α X => intro ρ ρ2 ρ2' hl h; simp only [RamSat, h α hl]
  | imp φ ψ ih1 ih2 => intro ρ ρ2 ρ2' hl h; exact imp_congr (ih1 ρ ρ2 ρ2' hl.1 h) (ih2 ρ ρ2 ρ2' hl.2 h)
  | all0 φ ih => intro ρ ρ2 ρ2' hl h; exact forall_congr' fun n => ih _ ρ2 ρ2' hl h
  | all2 α φ ih =>
    intro ρ ρ2 ρ2' hl h; exact forall_congr' fun Y => ih ρ _ _ hl.2 fun α' h' => by
      funext X; by_cases e : α' = α
      · subst e; simp only [shift2, ↓reduceIte, h α' h']
      · simp only [shift2, if_neg e, h α' h']

end
end OMA.S_mo_152569
namespace OMA.S_mo_152569

theorem evNum (ρ : Nat → Nat) : ∀ n, evalTerm ρ (numeral n) = n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => show evalTerm ρ (numeral n) + 1 = n + 1; rw [ih]

section
variable {Λ : Type} [DecidableEq Λ]

theorem finSound (lt : Λ → Λ → Prop) (irr : ∀ x, ¬ lt x x) :
    ∀ φ, FinProof Λ lt φ → ∀ ρ ρ2, RamSat ρ ρ2 φ := by
  intro φ π; induction π with
  | axK => intro ρ ρ2 a _; exact a
  | axS => intro ρ ρ2 a b c; exact a c (b c)
  | axDNE => intro ρ ρ2 a; exact Classical.byContradiction a
  | axAll0Dist => intro ρ ρ2 a b n; exact a n (b n)
  | axAll0Vac φ => intro ρ ρ2 a n; exact (satL0 φ 0 ρ _ ρ2 fun i => by simp [shift0]).2 a
  | axAll0Inst φ t => intro ρ ρ2 a; exact (satS0 φ 0 t ρ _ ρ2 fun i => rfl).2 (a _)
  | axAll2Dist => intro ρ ρ2 a b Y; exact a Y (b Y)
  | axAll2Vac α φ =>
    intro ρ ρ2 a Y; refine (satL2 φ α 0 ρ ρ2 _ fun α' X => ?_).2 a
    by_cases e : α' = α
    · subst e; simp [shift2, liftIdx]
    · simp [shift2, e]
  | axAll2Inst α φ v =>
    intro ρ ρ2 a; refine (satS2 φ α 0 v ρ ρ2 _ fun α' X => ?_).2 (a (ρ2 α v))
    by_cases e : α' = α
    · subst e; cases X <;> simp [shift2, substIdx]
    · simp [shift2, e]
  | axEqRefl => intro ρ ρ2; exact rfl
  | axEqSymm => intro ρ ρ2 h; exact Eq.symm h
  | axEqTrans => intro ρ ρ2 h1 h2; exact Eq.trans h1 h2
  | axEqCongSucc => intro ρ ρ2 h; show _ + 1 = _ + 1; rw [show evalTerm ρ _ = _ from h]
  | axEqCongAdd => intro ρ ρ2 h1 h2; show _ + _ = _ + _; rw [show evalTerm ρ _ = _ from h1, show evalTerm ρ _ = _ from h2]
  | axEqCongMul => intro ρ ρ2 h1 h2; show _ * _ = _ * _; rw [show evalTerm ρ _ = _ from h1, show evalTerm ρ _ = _ from h2]
  | axEqCongMem => intro ρ ρ2 h1 h2; show ρ2 _ _ _; rw [← show evalTerm ρ _ = _ from h1]; exact h2
  | axZeroNeSucc => intro ρ ρ2 h; exact Nat.noConfusion (show 0 = _ + 1 from h)
  | axSuccInj => intro ρ ρ2 h; exact Nat.succ.inj (show _ + 1 = _ + 1 from h)
  | axAddZero => intro ρ ρ2; exact rfl
  | axAddSucc => intro ρ ρ2; exact rfl
  | axMulZero => intro ρ ρ2; exact rfl
  | axMulSucc => intro ρ ρ2; exact rfl
  | axInd φ =>
    intro ρ ρ2 h0 hs n
    induction n with
    | zero => exact (satS0 φ 0 .zero ρ _ ρ2 fun i => rfl).1 h0
    | succ n ih =>
      have := (satS0 _ 0 _ _ _ ρ2 fun i => rfl).1 (hs n ih)
      refine (satL0 φ 1 _ _ ρ2 fun i => ?_).1 this
      cases i with
      | zero => rfl
      | succ i => simp [shift0]
  | axComp β φ hβ =>
    intro ρ ρ2 h
    refine h (fun n => RamSat (shift0 ρ 0 n) ρ2 φ) fun n => ?_
    have e := satLB lt β φ (shift0 ρ 0 n) (shift2 ρ2 β 0 (fun n => RamSat (shift0 ρ 0 n) ρ2 φ)) ρ2 hβ
      fun α hα => by
        have : ¬ α = β := fun e => irr α (e ▸ hα)
        funext X; simp [shift2, this]
    have hm : RamSat (shift0 ρ 0 n) (shift2 ρ2 β 0 (fun n => RamSat (shift0 ρ 0 n) ρ2 φ)) (.mem (.var 0) β 0)
        ↔ RamSat (shift0 ρ 0 n) ρ2 φ := by simp [RamSat, shift2, evalTerm, shift0]
    intro k; exact k (fun a => e.2 (hm.1 a)) fun b => hm.2 (e.1 b)
  | mp _ _ ih1 ih2 => intro ρ ρ2; exact ih1 ρ ρ2 (ih2 ρ ρ2)
  | gen0 _ ih => intro ρ ρ2 n; exact ih _ ρ2
  | gen2 α _ ih => intro ρ ρ2 Y; exact ih ρ _

theorem omSound (lt : Λ → Λ → Prop) (irr : ∀ x, ¬ lt x x) :
    ∀ φ, OmegaProof Λ lt φ → ∀ ρ ρ2, RamSat ρ ρ2 φ := by
  intro φ π; induction π with
  | ofFin π => exact finSound lt irr _ π
  | mp _ _ ih1 ih2 => intro ρ ρ2; exact ih1 ρ ρ2 (ih2 ρ ρ2)
  | gen0 _ ih => intro ρ ρ2 n; exact ih _ ρ2
  | gen2 α _ ih => intro ρ ρ2 Y; exact ih ρ _
  | omegaRule φ _ ih =>
    intro ρ ρ2 n; exact (satS0 φ 0 (numeral n) ρ _ ρ2 fun i => by rw [evNum]; rfl).1 (ih n ρ ρ2)

end
end OMA.S_mo_152569
namespace OMA.S_mo_152569
theorem nmap {α β : Sort _} (f : α → β) : Nonempty α → Nonempty β | ⟨a⟩ => ⟨f a⟩
section
variable {Λ : Type} [DecidableEq Λ] {lt : Λ → Λ → Prop}

theorem satAr : ∀ (φ : ArithForm) ρ (ρ2 : Λ → Nat → Nat → Prop), evalArith ρ φ ↔ RamSat ρ ρ2 (liftArith φ) := by
  intro φ; induction φ with
  | bot => intros; exact Iff.rfl
  | eq0 a b => intros; exact Iff.rfl
  | imp φ ψ ih1 ih2 => intro ρ ρ2; exact imp_congr (ih1 ρ ρ2) (ih2 ρ ρ2)
  | all0 φ ih =>
    intro ρ ρ2; refine forall_congr' fun n => ?_
    have : (fun k => if k = 0 then n else ρ (k - 1)) = shift0 ρ 0 n := by
      funext k; cases k <;> simp [shift0]
    rw [this]; exact ih _ ρ2

def pComp {A B C : Form Λ} (h1 : OmegaProof Λ lt (.imp A B)) (h2 : OmegaProof Λ lt (.imp B C)) : OmegaProof Λ lt (.imp A C) :=
  .mp (.mp (.ofFin (.axS A B C)) (.mp (.ofFin (.axK (.imp B C) A)) h2)) h1
def pWeak {A B : Form Λ} (h : OmegaProof Λ lt B) : OmegaProof Λ lt (.imp A B) := .mp (.ofFin (.axK B A)) h
def pI (A : Form Λ) : OmegaProof Λ lt (.imp A A) := .mp (.mp (.ofFin (.axS A (.imp A A) A)) (.ofFin (.axK A (.imp A A)))) (.ofFin (.axK A A))
def pEfq (B : Form Λ) : OmegaProof Λ lt (.imp .bot B) := pComp (.ofFin (.axK .bot (fNot B))) (.ofFin (.axDNE B))
def pDis {A B C : Form Λ} (h : OmegaProof Λ lt (.imp A (.imp B C))) (hb : OmegaProof Λ lt B) : OmegaProof Λ lt (.imp A C) :=
  .mp (.mp (.ofFin (.axS A B C)) h) (pWeak hb)
def pTr {a b c : Term} (h1 : OmegaProof Λ lt (.eq0 a b)) (h2 : OmegaProof Λ lt (.eq0 b c)) : OmegaProof Λ lt (.eq0 a c) :=
  .mp (.mp (.ofFin (.axEqTrans a b c)) h1) h2
def pSy {a b : Term} (h : OmegaProof Λ lt (.eq0 a b)) : OmegaProof Λ lt (.eq0 b a) := .mp (.ofFin (.axEqSymm a b)) h

def pAdd (a : Nat) : (b : Nat) → OmegaProof Λ lt (.eq0 (.add (numeral a) (numeral b)) (numeral (a + b)))
  | 0 => .ofFin (.axAddZero _)
  | b + 1 => pTr (.ofFin (.axAddSucc _ _)) (.mp (.ofFin (.axEqCongSucc _ _)) (pAdd a b))
def pMul (a : Nat) : (b : Nat) → OmegaProof Λ lt (.eq0 (.mul (numeral a) (numeral b)) (numeral (a * b)))
  | 0 => .ofFin (.axMulZero _)
  | b + 1 => pTr (.ofFin (.axMulSucc _ _))
      (pTr (.mp (.mp (.ofFin (.axEqCongAdd _ _ _ _)) (pMul a b)) (.ofFin (.axEqRefl _))) (pAdd (a * b) a))

theorem pTerm (ρ : Nat → Nat) : ∀ t, TermClosedBelow 0 t → Nonempty (OmegaProof Λ lt (.eq0 t (numeral (evalTerm ρ t)))) := by
  intro t; induction t with
  | zero => exact fun _ => ⟨.ofFin (.axEqRefl _)⟩
  | var n => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ t ih => exact fun h => nmap (fun p => .mp (.ofFin (.axEqCongSucc _ _)) p) (ih h)
  | add a b iha ihb =>
    intro h; obtain ⟨p⟩ := iha h.1; obtain ⟨q⟩ := ihb h.2
    exact ⟨pTr (.mp (.mp (.ofFin (.axEqCongAdd _ _ _ _)) p) q) (pAdd _ _)⟩
  | mul a b iha ihb =>
    intro h; obtain ⟨p⟩ := iha h.1; obtain ⟨q⟩ := ihb h.2
    exact ⟨pTr (.mp (.mp (.ofFin (.axEqCongMul _ _ _ _)) p) q) (pMul _ _)⟩

theorem pNe : ∀ a b : Nat, a ≠ b → Nonempty (OmegaProof Λ lt (fNot (.eq0 (numeral a) (numeral b)))) := by
  intro a; induction a with
  | zero => intro b h; cases b with
    | zero => exact absurd rfl h
    | succ b => exact ⟨.ofFin (.axZeroNeSucc _)⟩
  | succ a ih => intro b h; cases b with
    | zero => exact ⟨pComp (.ofFin (.axEqSymm _ _)) (.ofFin (.axZeroNeSucc _))⟩
    | succ b => exact nmap (fun p => pComp (.ofFin (.axSuccInj _ _)) p) (ih b fun e => h (e ▸ rfl))

def CB : Nat → Form Λ → Prop
  | _, .bot => True
  | b, .eq0 s t => TermClosedBelow b s ∧ TermClosedBelow b t
  | _, .mem _ _ _ => False
  | b, .imp φ ψ => CB b φ ∧ CB b ψ
  | b, .all0 φ => CB (b + 1) φ
  | _, .all2 _ _ => False

def sz : Form Λ → Nat
  | .imp φ ψ => sz φ + sz ψ + 1
  | .all0 φ => sz φ + 1
  | _ => 0

theorem szS : ∀ (φ : Form Λ) c u, sz (substForm0 c u φ) = sz φ := by
  intro φ; induction φ with
  | imp φ ψ ih1 ih2 => intro c u; simp only [substForm0, sz, ih1, ih2]
  | all0 φ ih => intro c u; simp only [substForm0, sz, ih]
  | _ => intros; rfl

theorem numCB (b : Nat) : ∀ n, TermClosedBelow b (numeral n) := by
  intro n; induction n with
  | zero => trivial
  | succ n ih => exact ih
theorem liftNum (c : Nat) : ∀ n, liftTerm c (numeral n) = numeral n := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => show Term.succ _ = _; rw [ih]; rfl

theorem tcbS (n : Nat) : ∀ t b c, TermClosedBelow (b + 1) t → c ≤ b → TermClosedBelow b (substTerm c (numeral n) t) := by
  intro t; induction t with
  | zero => intros; trivial
  | var k =>
    intro b c h hc; simp only [TermClosedBelow] at h; simp only [substTerm]
    by_cases h1 : k < c
    · rw [if_pos h1]; show k < b; omega
    · rw [if_neg h1]; by_cases h2 : k = c
      · rw [if_pos h2]; exact numCB b n
      · rw [if_neg h2]; show k - 1 < b; omega
  | succ t ih => exact ih
  | add a b' iha ihb => exact fun b c h hc => ⟨iha b c h.1 hc, ihb b c h.2 hc⟩
  | mul a b' iha ihb => exact fun b c h hc => ⟨iha b c h.1 hc, ihb b c h.2 hc⟩

theorem cbS (n : Nat) : ∀ (φ : Form Λ) b c, CB (b + 1) φ → c ≤ b → CB b (substForm0 c (numeral n) φ) := by
  intro φ; induction φ with
  | bot => intros; trivial
  | eq0 s t => exact fun b c h hc => ⟨tcbS n s b c h.1 hc, tcbS n t b c h.2 hc⟩
  | mem => exact fun _ _ h => h.elim
  | imp φ ψ ih1 ih2 => exact fun b c h hc => ⟨ih1 b c h.1 hc, ih2 b c h.2 hc⟩
  | all0 φ ih => intro b c h hc; show CB (b + 1) (substForm0 (c + 1) (liftTerm 0 (numeral n)) φ)
                 rw [liftNum]; exact ih (b + 1) (c + 1) h (by omega)
  | all2 => exact fun _ _ h => h.elim

theorem cbAr : ∀ (φ : ArithForm) b, ArithClosedBelow b φ → CB b (liftArith φ : Form Λ) := by
  intro φ; induction φ with
  | bot => intros; trivial
  | eq0 s t => exact fun b h => h
  | imp φ ψ ih1 ih2 => exact fun b h => ⟨ih1 b h.1, ih2 b h.2⟩
  | all0 φ ih => exact fun b h => ih (b + 1) h

theorem compl (ρ2 : Λ → Nat → Nat → Prop) : ∀ N (φ : Form Λ), sz φ < N → CB 0 φ →
    (RamSat (fun _ => 0) ρ2 φ → Nonempty (OmegaProof Λ lt φ)) ∧ (¬ RamSat (fun _ => 0) ρ2 φ → Nonempty (OmegaProof Λ lt (fNot φ))) := by
  intro N; induction N with
  | zero => intro φ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro φ hs hc
    match φ, hs, hc with
    | .bot, _, _ => exact ⟨fun h => h.elim, fun _ => ⟨pI _⟩⟩
    | .eq0 s t, _, hc =>
      obtain ⟨p⟩ := pTerm (lt := lt) (fun _ => 0) s hc.1
      obtain ⟨q⟩ := pTerm (lt := lt) (fun _ => 0) t hc.2
      refine ⟨fun h => ⟨pTr p (pSy ((show evalTerm (fun _ => 0) s = evalTerm (fun _ => 0) t from h) ▸ q))⟩, fun h => ?_⟩
      obtain ⟨r⟩ := pNe (lt := lt) _ _ h
      exact ⟨pComp (pComp (.mp (.ofFin (.axEqTrans _ s t)) (pSy p)) (pDis (.ofFin (.axEqTrans _ t _)) q)) r⟩
    | .imp A B, hs, hc =>
      have hA := ih A (by simp only [sz] at hs; omega) hc.1
      have hB := ih B (by simp only [sz] at hs; omega) hc.2
      constructor
      · intro h
        by_cases ha : RamSat (fun _ => 0) ρ2 A
        · exact nmap pWeak (hB.1 (h ha))
        · exact nmap (fun p => pComp p (pEfq B)) (hA.2 ha)
      · intro h
        have ha : RamSat (fun _ => 0) ρ2 A := Classical.byContradiction fun ha => h fun a => (ha a).elim
        have hb : ¬ RamSat (fun _ => 0) ρ2 B := fun b => h fun _ => b
        obtain ⟨p⟩ := hA.1 ha; obtain ⟨q⟩ := hB.2 hb
        exact ⟨pComp (pDis (pI _) p) q⟩
    | .all0 A, hs, hc =>
      have hn : ∀ n, RamSat (fun _ => 0) ρ2 (substForm0 0 (numeral n) A) ↔ RamSat (shift0 (fun _ => 0) 0 n) ρ2 A :=
        fun n => satS0 A 0 (numeral n) _ _ ρ2 fun i => by rw [evNum]; rfl
      have hi := fun n => ih (substForm0 0 (numeral n) A) (by rw [szS]; simp only [sz] at hs; omega)
        (cbS n A 0 0 hc (Nat.le_refl _))
      constructor
      · intro h; exact ⟨.omegaRule A fun n => Classical.choice ((hi n).1 ((hn n).2 (h n)))⟩
      · intro h
        have : ∃ n, ¬ RamSat (fun _ => 0) ρ2 (substForm0 0 (numeral n) A) :=
          Classical.byContradiction fun h' => h fun n => (hn n).1 (Classical.byContradiction fun h'' => h' ⟨n, h''⟩)
        obtain ⟨n, hn'⟩ := this
        exact nmap (fun p => pComp (.ofFin (.axAll0Inst A (numeral n))) p) ((hi n).2 hn')

end
end OMA.S_mo_152569
namespace OMA.S_mo_152569
section
variable {Λ : Type} [DecidableEq Λ]

def mapF (f : Λ → Nat) : Form Λ → Form Nat
  | .bot => .bot
  | .eq0 s t => .eq0 s t
  | .mem t α X => .mem t (f α) X
  | .imp φ ψ => .imp (mapF f φ) (mapF f ψ)
  | .all0 φ => .all0 (mapF f φ)
  | .all2 α φ => .all2 (f α) (mapF f φ)

theorem flMap (f : Λ → Nat) : ∀ φ : Form Λ, formLevels (mapF f φ) = (formLevels φ).map f := by
  intro φ; induction φ with
  | imp φ ψ ih1 ih2 => simp only [mapF, formLevels, ih1, ih2, List.map_append]
  | all0 φ ih => simp only [mapF, formLevels, ih]
  | all2 α φ ih => simp only [mapF, formLevels, ih, List.map_cons]
  | _ => rfl

theorem mapL0 (f : Λ → Nat) : ∀ (φ : Form Λ) c, mapF f (liftForm0 c φ) = liftForm0 c (mapF f φ) := by
  intro φ; induction φ with
  | imp φ ψ ih1 ih2 => intro c; simp only [mapF, liftForm0, ih1, ih2]
  | all0 φ ih => intro c; simp only [mapF, liftForm0, ih]
  | all2 α φ ih => intro c; simp only [mapF, liftForm0, ih]
  | _ => intros; rfl

theorem mapS0 (f : Λ → Nat) : ∀ (φ : Form Λ) c u, mapF f (substForm0 c u φ) = substForm0 c u (mapF f φ) := by
  intro φ; induction φ with
  | imp φ ψ ih1 ih2 => intro c u; simp only [mapF, substForm0, ih1, ih2]
  | all0 φ ih => intro c u; simp only [mapF, substForm0, ih]
  | all2 α φ ih => intro c u; simp only [mapF, substForm0, ih]
  | _ => intros; rfl

theorem mapL2 (f : Λ → Nat) (β : Λ) : ∀ (φ : Form Λ) c, (∀ x ∈ formLevels φ, f x = f β → x = β) →
    mapF f (liftForm2 β c φ) = liftForm2 (f β) c (mapF f φ) := by
  intro φ; induction φ with
  | mem t α X =>
    intro c h; have := h α (by simp [formLevels])
    simp only [mapF, liftForm2]
    by_cases e : α = β
    · subst e; simp
    · rw [if_neg e, if_neg fun e' => e (this e')]
  | imp φ ψ ih1 ih2 =>
    intro c h; simp only [mapF, liftForm2]
    rw [ih1 c fun x hx => h x (by simp [formLevels, hx]), ih2 c fun x hx => h x (by simp [formLevels, hx])]
  | all0 φ ih => intro c h; simp only [mapF, liftForm2]; rw [ih c h]
  | all2 α φ ih =>
    intro c h; have := h α (by simp [formLevels])
    have hc : (if α = β then c + 1 else c) = (if f α = f β then c + 1 else c) := by
      by_cases e : α = β
      · subst e; simp
      · rw [if_neg e, if_neg fun e' => e (this e')]
    simp only [mapF, liftForm2]; rw [ih _ fun x hx => h x (by simp [formLevels, hx]), hc]
  | _ => intros; rfl

theorem mapS2 (f : Λ → Nat) (β : Λ) : ∀ (φ : Form Λ) c v, (∀ x ∈ formLevels φ, f x = f β → x = β) →
    mapF f (substForm2 β c v φ) = substForm2 (f β) c v (mapF f φ) := by
  intro φ; induction φ with
  | mem t α X =>
    intro c v h; have := h α (by simp [formLevels])
    simp only [mapF, substForm2]
    by_cases e : α = β
    · subst e; simp
    · rw [if_neg e, if_neg fun e' => e (this e')]
  | imp φ ψ ih1 ih2 =>
    intro c v h; simp only [mapF, substForm2]
    rw [ih1 c v fun x hx => h x (by simp [formLevels, hx]), ih2 c v fun x hx => h x (by simp [formLevels, hx])]
  | all0 φ ih => intro c v h; simp only [mapF, substForm2]; rw [ih c v h]
  | all2 α φ ih =>
    intro c v h; have := h α (by simp [formLevels])
    have h' : ∀ x ∈ formLevels φ, f x = f β → x = β := fun x hx => h x (by simp [formLevels, hx])
    by_cases e : α = β
    · subst e; simp only [substForm2, ↓reduceIte, mapF]; rw [ih _ _ h']
    · simp only [substForm2, if_neg e, mapF, if_neg fun e' => e (this e')]; rw [ih _ _ h']
  | _ => intros; rfl

theorem mapLB (f : Λ → Nat) (lt : Λ → Λ → Prop) (β : Λ) : ∀ φ : Form Λ, LevelsBelow lt β φ →
    (∀ x ∈ formLevels φ, lt x β → f x < f β) → LevelsBelow (· < ·) (f β) (mapF f φ) := by
  intro φ; induction φ with
  | mem t α X => intro h1 h2; exact h2 α (by simp [formLevels]) h1
  | imp φ ψ ih1 ih2 =>
    intro h1 h2; exact ⟨ih1 h1.1 fun x hx => h2 x (by simp [formLevels, hx]), ih2 h1.2 fun x hx => h2 x (by simp [formLevels, hx])⟩
  | all0 φ ih => exact fun h1 h2 => ih h1 h2
  | all2 α φ ih =>
    intro h1 h2; exact ⟨h2 α (by simp [formLevels]) h1.1, ih h1.2 fun x hx => h2 x (by simp [formLevels, hx])⟩
  | _ => intros; trivial

theorem mapAr (f : Λ → Nat) : ∀ φ : ArithForm, mapF f (liftArith φ) = liftArith φ := by
  intro φ; induction φ with
  | imp φ ψ ih1 ih2 => simp only [liftArith, mapF, ih1, ih2]
  | all0 φ ih => simp only [liftArith, mapF, ih]
  | _ => rfl

theorem exCast {A B : Form Nat} (e : A = B) (q : FinProof Nat (· < ·) A) (L : List Nat)
    (h : proofLevels q = L) : ∃ p' : FinProof Nat (· < ·) B, proofLevels p' = L := by subst e; exact ⟨q, h⟩

theorem transl (lt : Λ → Λ → Prop) (f : Λ → Nat) (S : List Λ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) (mono : ∀ x ∈ S, ∀ y ∈ S, lt x y → f x < f y) :
    ∀ ψ (p : FinProof Λ lt ψ), (∀ x ∈ proofLevels p, x ∈ S) →
      ∃ p' : FinProof Nat (· < ·) (mapF f ψ), proofLevels p' = (proofLevels p).map f := by
  intro ψ p; induction p with
  | axK φ ψ => intro _; exact ⟨.axK _ _, by simp [proofLevels, flMap]⟩
  | axS φ ψ χ => intro _; exact ⟨.axS _ _ _, by simp [proofLevels, flMap]⟩
  | axDNE φ => intro _; exact ⟨.axDNE _, by simp [proofLevels, flMap]⟩
  | axAll0Dist φ ψ => intro _; exact ⟨.axAll0Dist _ _, by simp [proofLevels, flMap]⟩
  | axAll0Vac φ =>
    intro _; exact exCast (by simp only [mapF, mapL0]) (.axAll0Vac (mapF f φ)) _ (by simp [proofLevels, flMap])
  | axAll0Inst φ t =>
    intro _; exact exCast (by simp only [mapF, mapS0]) (.axAll0Inst (mapF f φ) t) _ (by simp [proofLevels, flMap])
  | axAll2Dist α φ ψ => intro _; exact ⟨.axAll2Dist _ _ _, by simp [proofLevels, flMap]⟩
  | axAll2Vac α φ =>
    intro h
    have e := mapL2 f α φ 0 fun x hx e => inj x (h x (by simp [proofLevels, hx])) α (h α (by simp [proofLevels])) e
    exact exCast (by simp only [mapF, e]) (.axAll2Vac (f α) (mapF f φ)) _ (by simp [proofLevels, flMap])
  | axAll2Inst α φ v =>
    intro h
    have e := mapS2 f α φ 0 v fun x hx e => inj x (h x (by simp [proofLevels, hx])) α (h α (by simp [proofLevels])) e
    exact exCast (by simp only [mapF, e]) (.axAll2Inst (f α) (mapF f φ) v) _ (by simp [proofLevels, flMap])
  | axEqRefl => intro _; exact ⟨.axEqRefl _, rfl⟩
  | axEqSymm => intro _; exact ⟨.axEqSymm _ _, rfl⟩
  | axEqTrans => intro _; exact ⟨.axEqTrans _ _ _, rfl⟩
  | axEqCongSucc => intro _; exact ⟨.axEqCongSucc _ _, rfl⟩
  | axEqCongAdd => intro _; exact ⟨.axEqCongAdd _ _ _ _, rfl⟩
  | axEqCongMul => intro _; exact ⟨.axEqCongMul _ _ _ _, rfl⟩
  | axEqCongMem => intro _; exact ⟨.axEqCongMem _ _ _ _, rfl⟩
  | axZeroNeSucc => intro _; exact ⟨.axZeroNeSucc _, rfl⟩
  | axSuccInj => intro _; exact ⟨.axSuccInj _ _, rfl⟩
  | axAddZero => intro _; exact ⟨.axAddZero _, rfl⟩
  | axAddSucc => intro _; exact ⟨.axAddSucc _ _, rfl⟩
  | axMulZero => intro _; exact ⟨.axMulZero _, rfl⟩
  | axMulSucc => intro _; exact ⟨.axMulSucc _ _, rfl⟩
  | axInd φ =>
    intro _; exact exCast (by simp only [mapF, mapS0, mapL0]) (.axInd (mapF f φ)) _ (by simp [proofLevels, flMap])
  | axComp β φ hβ =>
    intro h
    exact ⟨.axComp (f β) (mapF f φ) (mapLB f lt β φ hβ fun x hx hl =>
      mono x (h x (by simp [proofLevels, hx])) β (h β (by simp [proofLevels])) hl), by simp [proofLevels, flMap]⟩
  | mp p1 p2 ih1 ih2 =>
    intro h
    obtain ⟨q1, e1⟩ := ih1 fun x hx => h x (by simp [proofLevels, hx])
    obtain ⟨q2, e2⟩ := ih2 fun x hx => h x (by simp [proofLevels, hx])
    exact ⟨.mp q1 q2, (show proofLevels q1 ++ proofLevels q2 = _ by rw [e1, e2]; simp [proofLevels])⟩
  | gen0 p ih => intro h; obtain ⟨q, e⟩ := ih h; exact ⟨.gen0 q, by simp [proofLevels, e]⟩
  | gen2 α p ih =>
    intro h; obtain ⟨q, e⟩ := ih fun x hx => h x (by simp [proofLevels, hx])
    exact ⟨.gen2 (f α) q, by simp [proofLevels, e]⟩

end
end OMA.S_mo_152569
namespace OMA.S_mo_152569

def rk {Λ : Type} (lt : Λ → Λ → Prop) [DecidableRel lt] : List Λ → Λ → Nat
  | [], _ => 0
  | s :: L, x => (if lt s x then 1 else 0) + rk lt L x

theorem rkLe {Λ : Type} (lt : Λ → Λ → Prop) [DecidableRel lt] (x y : Λ) (h : ∀ s, lt s x → lt s y) :
    ∀ L, rk lt L x ≤ rk lt L y := by
  intro L; induction L with
  | nil => exact Nat.le_refl _
  | cons s L ih =>
    simp only [rk]; by_cases h1 : lt s x
    · rw [if_pos h1, if_pos (h s h1)]; omega
    · rw [if_neg h1]; split <;> omega

theorem rkLt {Λ : Type} (lt : Λ → Λ → Prop) [DecidableRel lt] (x y : Λ) (h : ∀ s, lt s x → lt s y)
    (hxy : lt x y) (irr : ¬ lt x x) : ∀ L, x ∈ L → rk lt L x < rk lt L y := by
  intro L; induction L with
  | nil => intro h; cases h
  | cons s L ih =>
    intro hm; simp only [rk]
    have := rkLe lt x y h L
    cases hm with
    | head => have := rkLe lt x y h L; rw [if_neg irr, if_pos hxy]; omega
    | tail _ hm =>
      have := ih hm
      by_cases h1 : lt s x
      · rw [if_pos h1, if_pos (h s h1)]; omega
      · rw [if_neg h1]; by_cases h2 : lt s y
        · rw [if_pos h2]; omega
        · rw [if_neg h2]; omega

theorem rkLen {Λ : Type} (lt : Λ → Λ → Prop) [DecidableRel lt] (x : Λ) : ∀ L, rk lt L x ≤ L.length := by
  intro L; induction L with
  | nil => exact Nat.le_refl _
  | cons s L ih => simp only [rk, List.length_cons]; split <;> omega

theorem part1 : ∀ (Λ : Type) [DecidableEq Λ] (lt : Λ → Λ → Prop) [DecidableRel lt],
      IsStrictLinearOrder lt →
      ∀ (φ : ArithForm),
        FinProof Λ lt (liftArith φ) →
        ∃ (N : Nat) (π' : FinProof Nat (· < ·) (liftArith φ)),
          ∀ k, k ∈ proofLevels π' → k < N := by
  intro Λ _ lt _ ⟨irr, tr, tri⟩ φ π
  let S := proofLevels π
  have mono : ∀ x ∈ S, ∀ y ∈ S, lt x y → rk lt S x < rk lt S y :=
    fun x hx y _ hxy => rkLt lt x y (fun s hs => tr s x y hs hxy) hxy (irr x) S hx
  have inj : ∀ x ∈ S, ∀ y ∈ S, rk lt S x = rk lt S y → x = y := by
    intro x hx y hy e
    rcases tri x y with h | h | h
    · exact absurd e (Nat.ne_of_lt (mono x hx y hy h))
    · exact h
    · exact absurd e.symm (Nat.ne_of_lt (mono y hy x hx h))
  obtain ⟨p, hp⟩ := transl lt (rk lt S) S inj mono _ π fun x hx => hx
  obtain ⟨q, hq⟩ := exCast (mapAr (rk lt S) φ) p _ hp
  refine ⟨S.length + 1, q, fun k hk => ?_⟩
  rw [hq, List.mem_map] at hk
  obtain ⟨x, _, rfl⟩ := hk
  exact Nat.lt_succ_of_le (rkLen lt x S)

def wφ : Form Nat := .eq0 (.var 0) (.var 0)
def wB (n : Nat) : OmegaProof Nat (· < ·) (.imp (.mem .zero n 0) (.mem .zero n 0)) :=
  .mp (.ofFin (.axEqCongMem .zero .zero n 0)) (.ofFin (.axEqRefl .zero))
def wg (n : Nat) : OmegaProof Nat (· < ·) (substForm0 0 (numeral n) wφ) :=
  .mp (.mp (.ofFin (.axK (.eq0 (numeral n) (numeral n)) _)) (.ofFin (.axEqRefl _))) (wB n)

theorem part4 : ∃ (φ : Form Nat) (π : OmegaProof Nat (· < ·) φ),
      ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ UsesLevel k π :=
  ⟨_, .omegaRule wφ wg, fun N => ⟨N, Nat.le_refl _, N, Or.inr (Or.inl (.head _))⟩⟩

end OMA.S_mo_152569

theorem OMA.solution : type_of% @OMA.S_mo_152569.main := by
  refine ⟨OMA.S_mo_152569.part1, fun Λ _ lt h φ π ρ ρ2 => OMA.S_mo_152569.omSound lt h.1 φ π ρ ρ2,
    fun Λ _ lt h => ⟨fun π => OMA.S_mo_152569.omSound lt h.1 _ π (fun _ => 0) (fun _ _ _ => True),
      fun π => OMA.S_mo_152569.finSound lt h.1 _ π (fun _ => 0) (fun _ _ _ => True)⟩,
    fun Λ _ lt h φ hc => ⟨fun ⟨π⟩ => ?_, fun he => ?_⟩, OMA.S_mo_152569.part4⟩
  · exact (OMA.S_mo_152569.satAr φ _ (fun _ _ _ => True)).2 (OMA.S_mo_152569.omSound lt h.1 _ π _ _)
  · exact (OMA.S_mo_152569.compl (lt := lt) (fun _ _ _ => True) _ _ (Nat.lt_succ_self _)
      (OMA.S_mo_152569.cbAr φ 0 hc)).1 ((OMA.S_mo_152569.satAr φ _ _).1 he)
