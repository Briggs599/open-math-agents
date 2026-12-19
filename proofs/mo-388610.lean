import OMAStatements.S_mo_388610

namespace OMA.S_mo_388610

def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem triS (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by rw [Nat.mul_comm (n + 1) (n + 1 + 1), show n + 1 + 1 = n + 2 from rfl, Nat.add_mul],
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem triM (k : Nat) : ∀ s, tri k ≤ tri (k + s)
  | 0 => Nat.le_refl _
  | s + 1 => by have := triM k s; have := triS (k + s); rw [← Nat.add_assoc]; omega

theorem triG : ∀ s, s ≤ tri s
  | 0 => Nat.le_refl _
  | s + 1 => by have := triG s; have := triS s; omega

theorem unpL : ∀ s k b n, b ≤ k + s → n + tri k = tri (k + s) + b → unpairAux n k = (k + s - b, b) := by
  intro s; induction s with
  | zero => intro k b n hb e; rw [unpairAux, dif_pos (by simp at e; omega)]; simp at e; rw [show n = b by omega]; simp
  | succ s ih =>
    intro k b n hb e
    have h1 := triS (k + s); have h2 := triS k; have hm := triM k s
    have h3 : tri (k + 1 + s) = tri (k + s) + (k + s + 1) := by rw [show k + 1 + s = (k + s) + 1 by omega, triS]
    rw [show k + (s + 1) = k + s + 1 by omega] at e ⊢
    rw [unpairAux, dif_neg (by omega), ih (k + 1) b (n - (k + 1)) (by omega) (by omega)]
    rw [show k + 1 + s = k + s + 1 by omega]

theorem unpP (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  unfold unpairNat; rw [unpL (a + b) 0 b _ (by omega) (by simp [tri, pairNat])]; simp

theorem pairG (a b : Nat) : a ≤ pairNat a b ∧ b ≤ pairNat a b := by
  have := triG (a + b); unfold pairNat; unfold tri at this; omega

end OMA.S_mo_388610
namespace OMA.S_mo_388610

theorem decT : ∀ (t : ArithTerm) (fuel : Nat), encodeTerm t < fuel → decodeTermFuel fuel (encodeTerm t) = some t := by
  intro t; induction t with
  | var i => intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
             simp only [decodeTermFuel, encodeTerm]
             simp only [show (8 * i + 1 - 1) % 8 = 0 by omega, show (8 * i + 1 - 1) / 8 = i by omega]; simp
  | zero => intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩; rfl
  | succ t ih =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeTerm] at h ⊢; simp only [decodeTermFuel]
    rw [show (8 * encodeTerm t + 3 - 1) % 8 = 2 by omega, show (8 * encodeTerm t + 3 - 1) / 8 = encodeTerm t by omega,
      ih f (by omega)]; simp
  | add a b iha ihb =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeTerm] at h ⊢; have := pairG (encodeTerm a) (encodeTerm b); simp only [decodeTermFuel]
    rw [show (8 * pairNat (encodeTerm a) (encodeTerm b) + 4 - 1) % 8 = 3 by omega,
      show (8 * pairNat (encodeTerm a) (encodeTerm b) + 4 - 1) / 8 = pairNat (encodeTerm a) (encodeTerm b) by omega,
      unpP, iha f (by omega), ihb f (by omega)]; simp
  | mul a b iha ihb =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeTerm] at h ⊢; have := pairG (encodeTerm a) (encodeTerm b); simp only [decodeTermFuel]
    rw [show (8 * pairNat (encodeTerm a) (encodeTerm b) + 5 - 1) % 8 = 4 by omega,
      show (8 * pairNat (encodeTerm a) (encodeTerm b) + 5 - 1) / 8 = pairNat (encodeTerm a) (encodeTerm b) by omega,
      unpP, iha f (by omega), ihb f (by omega)]; simp
  | diag t ih =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeTerm] at h ⊢; simp only [decodeTermFuel]
    rw [show (8 * encodeTerm t + 6 - 1) % 8 = 5 by omega, show (8 * encodeTerm t + 6 - 1) / 8 = encodeTerm t by omega,
      ih f (by omega)]; simp

theorem decTm (t : ArithTerm) : decodeTerm (encodeTerm t) = some t := decT t _ (Nat.lt_succ_self _)

theorem decF : ∀ (φ : FormT) (fuel : Nat), encodeForm φ < fuel → decodeFormFuel fuel (encodeForm φ) = some φ := by
  intro φ; induction φ with
  | eq a b =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm]; simp only [decodeFormFuel]
    rw [show (8 * pairNat (encodeTerm a) (encodeTerm b) + 1 - 1) % 8 = 0 by omega,
      show (8 * pairNat (encodeTerm a) (encodeTerm b) + 1 - 1) / 8 = pairNat (encodeTerm a) (encodeTerm b) by omega,
      unpP, decTm, decTm]; simp
  | truth t =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm]; simp only [decodeFormFuel]
    rw [show (8 * encodeTerm t + 2 - 1) % 8 = 1 by omega, show (8 * encodeTerm t + 2 - 1) / 8 = encodeTerm t by omega,
      decTm]; simp
  | bot => intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩; rfl
  | imp a b iha ihb =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm] at h ⊢; have := pairG (encodeForm a) (encodeForm b); simp only [decodeFormFuel]
    rw [show (8 * pairNat (encodeForm a) (encodeForm b) + 4 - 1) % 8 = 3 by omega,
      show (8 * pairNat (encodeForm a) (encodeForm b) + 4 - 1) / 8 = pairNat (encodeForm a) (encodeForm b) by omega,
      unpP, iha f (by omega), ihb f (by omega)]; simp
  | and a b iha ihb =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm] at h ⊢; have := pairG (encodeForm a) (encodeForm b); simp only [decodeFormFuel]
    rw [show (8 * pairNat (encodeForm a) (encodeForm b) + 5 - 1) % 8 = 4 by omega,
      show (8 * pairNat (encodeForm a) (encodeForm b) + 5 - 1) / 8 = pairNat (encodeForm a) (encodeForm b) by omega,
      unpP, iha f (by omega), ihb f (by omega)]; simp
  | or a b iha ihb =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm] at h ⊢; have := pairG (encodeForm a) (encodeForm b); simp only [decodeFormFuel]
    rw [show (8 * pairNat (encodeForm a) (encodeForm b) + 6 - 1) % 8 = 5 by omega,
      show (8 * pairNat (encodeForm a) (encodeForm b) + 6 - 1) / 8 = pairNat (encodeForm a) (encodeForm b) by omega,
      unpP, iha f (by omega), ihb f (by omega)]; simp
  | all a ih =>
    intro fuel h; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [encodeForm] at h ⊢; simp only [decodeFormFuel]
    rw [show (8 * encodeForm a + 7 - 1) % 8 = 6 by omega, show (8 * encodeForm a + 7 - 1) / 8 = encodeForm a by omega,
      ih f (by omega)]; simp

theorem decFm (φ : FormT) : decodeForm (encodeForm φ) = some φ := decF φ _ (Nat.lt_succ_self _)

theorem encInj {φ ψ : FormT} (h : encodeForm φ = encodeForm ψ) : φ = ψ := by
  have := decFm φ; rw [h, decFm] at this; exact (Option.some.inj this).symm

end OMA.S_mo_388610
namespace OMA.S_mo_388610
section
variable (M : Model)

theorem evLift (c : Nat) (ρ ρ' : Nat → M.Dom) (h : ∀ i, ρ' (if i < c then i else i + 1) = ρ i) :
    ∀ t, evalTerm M ρ' (liftTerm c t) = evalTerm M ρ t := by
  intro t; induction t with
  | var n => have := h n; by_cases hn : n < c
             · rw [if_pos hn] at this; simp only [liftTerm, if_pos hn, evalTerm, this]
             · rw [if_neg hn] at this; simp only [liftTerm, if_neg hn, evalTerm, this]
  | zero => rfl
  | succ t ih => simp only [liftTerm, evalTerm, ih]
  | add a b iha ihb => simp only [liftTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp only [liftTerm, evalTerm, iha, ihb]
  | diag t ih => simp only [liftTerm, evalTerm, ih]

theorem evSub (k : Nat) (s : ArithTerm) (ρ ρ' : Nat → M.Dom)
    (h : ∀ i, (if i = k then evalTerm M ρ s else if i < k then ρ i else ρ (i - 1)) = ρ' i) :
    ∀ t, evalTerm M ρ (substTerm k s t) = evalTerm M ρ' t := by
  intro t; induction t with
  | var n =>
    have := h n; simp only [substTerm]
    by_cases e : n = k
    · subst e; simp only [beq_self_eq_true, ↓reduceIte, if_pos rfl] at this ⊢; exact this
    · rw [if_neg e] at this; simp only [beq_iff_eq, e, ↓reduceIte]
      by_cases hn : n < k
      · rw [if_pos hn] at this; simp only [if_pos hn, evalTerm, this]
      · rw [if_neg hn] at this; simp only [if_neg hn, evalTerm, this]
  | zero => rfl
  | succ t ih => simp only [substTerm, evalTerm, ih]
  | add a b iha ihb => simp only [substTerm, evalTerm, iha, ihb]
  | mul a b iha ihb => simp only [substTerm, evalTerm, iha, ihb]
  | diag t ih => simp only [substTerm, evalTerm, ih]

theorem satSub (Tr : M.Dom → Prop) : ∀ (φ : FormT) (k : Nat) (s : ArithTerm) (ρ ρ' : Nat → M.Dom),
    (∀ i, (if i = k then evalTerm M ρ s else if i < k then ρ i else ρ (i - 1)) = ρ' i) →
    (SatT M Tr ρ (substForm k s φ) ↔ SatT M Tr ρ' φ) := by
  intro φ; induction φ with
  | eq a b => intro k s ρ ρ' h; simp only [substForm, SatT, evSub M k s ρ ρ' h]
  | truth t => intro k s ρ ρ' h; simp only [substForm, SatT, evSub M k s ρ ρ' h]
  | bot => intros; exact Iff.rfl
  | imp a b iha ihb => intro k s ρ ρ' h; exact imp_congr (iha k s ρ ρ' h) (ihb k s ρ ρ' h)
  | and a b iha ihb => intro k s ρ ρ' h; exact and_congr (iha k s ρ ρ' h) (ihb k s ρ ρ' h)
  | or a b iha ihb => intro k s ρ ρ' h; exact or_congr (iha k s ρ ρ' h) (ihb k s ρ ρ' h)
  | all a ih =>
    intro k s ρ ρ' h; refine forall_congr' fun d => ih (k + 1) _ _ _ fun i => ?_
    have e : evalTerm M (extendEnv ρ d) (liftTerm 0 s) = evalTerm M ρ s := evLift M 0 ρ _ (fun i => rfl) s
    cases i with
    | zero => rfl
    | succ i =>
      have := h i; rw [e]
      by_cases e1 : i = k
      · subst e1; simp only [if_pos rfl] at this ⊢; exact this
      · rw [if_neg e1] at this; rw [if_neg (by omega)]
        by_cases e2 : i < k
        · rw [if_pos e2] at this; rw [if_pos (by omega)]; exact this
        · rw [if_neg e2] at this; rw [if_neg (by omega)]
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          exact this

theorem sat0 (Tr : M.Dom → Prop) (φ : FormT) (s : ArithTerm) (ρ : Nat → M.Dom) :
    SatT M Tr ρ (substForm 0 s φ) ↔ SatT M Tr (extendEnv ρ (evalTerm M ρ s)) φ :=
  satSub M Tr φ 0 s ρ _ fun i => by cases i <;> simp [extendEnv]

theorem satCl (Tr : M.Dom → Prop) : ∀ (φ : FormT) k (ρ ρ' : Nat → M.Dom), ClosedAt k φ → (∀ i, i < k → ρ i = ρ' i) →
    (SatT M Tr ρ φ ↔ SatT M Tr ρ' φ) := by
  have ht : ∀ t k (ρ ρ' : Nat → M.Dom), TermClosedAt k t → (∀ i, i < k → ρ i = ρ' i) → evalTerm M ρ t = evalTerm M ρ' t := by
    intro t; induction t with
    | var n => intro k ρ ρ' h e; exact e n h
    | zero => intros; rfl
    | succ t ih => intro k ρ ρ' h e; simp only [evalTerm, ih k ρ ρ' h e]
    | add a b iha ihb => intro k ρ ρ' h e; simp only [evalTerm, iha k ρ ρ' h.1 e, ihb k ρ ρ' h.2 e]
    | mul a b iha ihb => intro k ρ ρ' h e; simp only [evalTerm, iha k ρ ρ' h.1 e, ihb k ρ ρ' h.2 e]
    | diag t ih => intro k ρ ρ' h e; simp only [evalTerm, ih k ρ ρ' h e]
  intro φ; induction φ with
  | eq a b => intro k ρ ρ' h e; simp only [SatT, ht a k ρ ρ' h.1 e, ht b k ρ ρ' h.2 e]
  | truth t => intro k ρ ρ' h e; simp only [SatT, ht t k ρ ρ' h e]
  | bot => intros; exact Iff.rfl
  | imp a b iha ihb => intro k ρ ρ' h e; exact imp_congr (iha k ρ ρ' h.1 e) (ihb k ρ ρ' h.2 e)
  | and a b iha ihb => intro k ρ ρ' h e; exact and_congr (iha k ρ ρ' h.1 e) (ihb k ρ ρ' h.2 e)
  | or a b iha ihb => intro k ρ ρ' h e; exact or_congr (iha k ρ ρ' h.1 e) (ihb k ρ ρ' h.2 e)
  | all a ih => intro k ρ ρ' h e; exact forall_congr' fun d => ih (k + 1) _ _ h fun i hi => by
                  cases i with
                  | zero => rfl
                  | succ i => exact e i (by omega)

end

theorem evNum (M : Model) (ρ : Nat → M.Dom) (n : Nat) : evalTerm M ρ (numeral n) = evalTerm M (fun _ => M.zeroI) (numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih => show M.succI _ = M.succI _; rw [ih]
theorem evNumS (ρ : Nat → Nat) (n : Nat) : evalTerm stdModel ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ _ = _; rw [ih]

end OMA.S_mo_388610
namespace OMA.S_mo_388610

theorem tcMono : ∀ t k, TermClosedAt k t → TermClosedAt (k + 1) t := by
  intro t; induction t with
  | var n => intro k h; show n < k + 1; exact Nat.lt_succ_of_lt h
  | zero => intros; trivial
  | succ t ih => exact fun k h => ih k h
  | add a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | mul a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | diag t ih => exact fun k h => ih k h

theorem clMono : ∀ φ k, ClosedAt k φ → ClosedAt (k + 1) φ := by
  intro φ; induction φ with
  | eq a b => exact fun k h => ⟨tcMono a k h.1, tcMono b k h.2⟩
  | truth t => exact fun k h => tcMono t k h
  | bot => intros; trivial
  | imp a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | and a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | or a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | all a ih => exact fun k h => ih (k + 1) h

theorem tcLift : ∀ t k, TermClosedAt k t → TermClosedAt (k + 1) (liftTerm 0 t) := by
  intro t; induction t with
  | var n => intro k h; show TermClosedAt (k + 1) (if n < 0 then _ else _); rw [if_neg (Nat.not_lt_zero _)]; have : n < k := h; show n + 1 < k + 1; omega
  | zero => intros; trivial
  | succ t ih => exact fun k h => ih k h
  | add a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | mul a b iha ihb => exact fun k h => ⟨iha k h.1, ihb k h.2⟩
  | diag t ih => exact fun k h => ih k h

theorem tcSub (s : ArithTerm) : ∀ t c j, TermClosedAt (j + 1) t → c ≤ j → TermClosedAt j s → TermClosedAt j (substTerm c s t) := by
  intro t; induction t with
  | var n =>
    intro c j h hc hs; simp only [substTerm]
    by_cases e : n = c
    · simp only [e, beq_self_eq_true, ↓reduceIte]; exact hs
    · simp only [beq_iff_eq, e, ↓reduceIte]; split
      · show n < j; omega
      · show n - 1 < j; simp only [TermClosedAt] at h; omega
  | zero => intros; trivial
  | succ t ih => exact fun c j h hc hs => ih c j h hc hs
  | add a b iha ihb => exact fun c j h hc hs => ⟨iha c j h.1 hc hs, ihb c j h.2 hc hs⟩
  | mul a b iha ihb => exact fun c j h hc hs => ⟨iha c j h.1 hc hs, ihb c j h.2 hc hs⟩
  | diag t ih => exact fun c j h hc hs => ih c j h hc hs

theorem clSub : ∀ φ c j s, ClosedAt (j + 1) φ → c ≤ j → TermClosedAt j s → ClosedAt j (substForm c s φ) := by
  intro φ; induction φ with
  | eq a b => exact fun c j s h hc hs => ⟨tcSub s a c j h.1 hc hs, tcSub s b c j h.2 hc hs⟩
  | truth t => exact fun c j s h hc hs => tcSub s t c j h hc hs
  | bot => intros; trivial
  | imp a b iha ihb => exact fun c j s h hc hs => ⟨iha c j s h.1 hc hs, ihb c j s h.2 hc hs⟩
  | and a b iha ihb => exact fun c j s h hc hs => ⟨iha c j s h.1 hc hs, ihb c j s h.2 hc hs⟩
  | or a b iha ihb => exact fun c j s h hc hs => ⟨iha c j s h.1 hc hs, ihb c j s h.2 hc hs⟩
  | all a ih => exact fun c j s h hc hs => ih (c + 1) (j + 1) _ h (by omega) (tcLift s j hs)

theorem baseSub : ∀ φ c s, IsBaseForm φ → IsBaseForm (substForm c s φ) := by
  intro φ; induction φ with
  | eq a b => intros; trivial
  | truth t => exact fun _ _ h => h.elim
  | bot => intros; trivial
  | imp a b iha ihb => exact fun c s h => ⟨iha c s h.1, ihb c s h.2⟩
  | and a b iha ihb => exact fun c s h => ⟨iha c s h.1, ihb c s h.2⟩
  | or a b iha ihb => exact fun c s h => ⟨iha c s h.1, ihb c s h.2⟩
  | all a ih => exact fun c s h => ih _ _ h

theorem numCl (k : Nat) : ∀ n, TermClosedAt k (numeral n)
  | 0 => trivial
  | n + 1 => numCl k n

/-- diagonal sentence -/
def dgL (ψ : FormT) : FormT := substForm 0 (.diag (.var 0)) ψ
def dgG (ψ : FormT) : FormT := substForm 0 (numeral (encodeForm (dgL ψ))) (dgL ψ)

theorem dgDiag (ψ : FormT) : diagFn (encodeForm (dgL ψ)) = encodeForm (dgG ψ) := by
  unfold diagFn; rw [decFm]; rfl

theorem dgSent (ψ : FormT) (h : ClosedAt 1 ψ) : IsSentence (dgG ψ) :=
  clSub _ 0 0 _ (clSub ψ 0 1 _ (clMono ψ 1 h) (Nat.zero_le _) (show 0 < 1 from Nat.one_pos)) (Nat.le_refl _) (numCl 0 _)

theorem dgSat (ψ : FormT) (h : ClosedAt 1 ψ) (Tr : Nat → Prop) :
    SatT stdModel Tr (fun _ => 0) (dgG ψ) ↔ SatT stdModel Tr (fun _ => 0) (substForm 0 (numeral (encodeForm (dgG ψ))) ψ) := by
  unfold dgG; rw [sat0, sat0, evNumS, evNumS]; unfold dgL; rw [sat0]
  refine satCl stdModel Tr ψ 1 _ _ h fun i hi => ?_
  obtain rfl : i = 0 := by omega
  exact dgDiag ψ

end OMA.S_mo_388610
namespace OMA.S_mo_388610
section
variable {Γ : FormT → Prop}

theorem hComp {A B C : FormT} (h1 : ProvT Γ (.imp A B)) (h2 : ProvT Γ (.imp B C)) : ProvT Γ (.imp A C) :=
  .mp _ _ (.mp _ _ (.s A B C) (.mp _ _ (.k (.imp B C) A) h2)) h1
theorem hDis {A B C : FormT} (h : ProvT Γ (.imp A (.imp B C))) (hb : ProvT Γ B) : ProvT Γ (.imp A C) :=
  .mp _ _ (.mp _ _ (.s A B C) h) (.mp _ _ (.k B A) hb)
theorem hS2 {A B C : FormT} (h1 : ProvT Γ (.imp A (.imp B C))) (h2 : ProvT Γ (.imp A B)) : ProvT Γ (.imp A C) :=
  .mp _ _ (.mp _ _ (.s A B C) h1) h2
theorem hTr (A B C : FormT) : ProvT Γ (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  hComp (.k (.imp B C) A) (.s A B C)
theorem hContra {A X : FormT} (h : ProvT Γ (.imp A X)) : ProvT Γ (.imp (neg X) (neg A)) := hDis (hTr A X .bot) h

theorem hLEM (A : FormT) : ProvT Γ (.or A (neg A)) :=
  .mp _ _ (.dne _) (hS2 (hContra (.orIntroR A (neg A))) (hContra (.orIntroL A (neg A))))

end

theorem liarS (c : Nat) : IsSentence (neg (.truth (.diag (numeral c)))) := ⟨numCl 0 c, trivial⟩

theorem liarInc : ProvT (fun χ => FullTBSchema χ ∨ χ = liarDiagEq) .bot := by
  let Γ := fun χ => FullTBSchema χ ∨ χ = liarDiagEq
  let D : ArithTerm := .diag (numeral (encodeForm liarTemplate))
  let N : ArithTerm := numeral (encodeForm liarSent)
  have hl : liarSent = neg (.truth D) := rfl
  have hS : IsSentence liarSent := by rw [hl]; exact liarS _
  have tb : ProvT Γ (iffF (.truth N) liarSent) := .ax _ (Or.inl ⟨_, hS, rfl⟩)
  have e : ProvT Γ (.eq D N) := .ax _ (Or.inr rfl)
  have t1 : ProvT Γ (.imp (.truth N) liarSent) := .mp _ _ (.andElimL _ _) tb
  have t2 : ProvT Γ (.imp liarSent (.truth N)) := .mp _ _ (.andElimR _ _) tb
  have dn : ProvT Γ (.imp (.truth D) (.truth N)) := .mp _ _ (.eqSubstTruth D N) e
  have nd : ProvT Γ (.imp (.truth N) (.truth D)) := .mp _ _ (.eqSubstTruth N D) (.mp _ _ (.eqSymm D N) e)
  have nN : ProvT Γ (neg (.truth N)) := hS2 (by rw [hl] at t1; exact t1) nd
  have l : ProvT Γ liarSent := by rw [hl]; exact hComp dn nN
  exact .mp _ _ nN (.mp _ _ t2 l)

theorem tarski : ¬ ∃ τ : FormT, IsBaseForm τ ∧ ClosedAt 1 τ ∧
    ∀ φ : FormT, IsBaseForm φ → IsSentence φ →
      (SatBase stdModel (fun _ => 0) (substForm 0 (numeral (encodeForm φ)) τ) ↔ SatBase stdModel (fun _ => 0) φ) := by
  intro ⟨τ, hb, hc, h⟩
  have hc' : ClosedAt 1 (neg τ) := ⟨hc, trivial⟩
  have ha := dgSat (neg τ) hc' (fun _ => False)
  have hg := h _ (baseSub _ 0 _ (baseSub (neg τ) 0 _ ⟨hb, trivial⟩)) (dgSent (neg τ) hc')
  have hpp : SatBase stdModel (fun _ => 0) (dgG (neg τ)) ↔ ¬ SatBase stdModel (fun _ => 0) (dgG (neg τ)) :=
    ha.trans (not_congr hg)
  have hn := fun p => hpp.1 p p
  exact hn (hpp.2 hn)

end OMA.S_mo_388610
namespace OMA.S_mo_388610

theorem sound (Γ : FormT → Prop) (φ : FormT) (h : ProvT Γ φ) : SemConseqArithT Γ φ := by
  intro M Tr _ hΓ
  induction h with
  | ax φ h => exact hΓ φ h
  | k => exact fun a _ => a
  | s => exact fun a b c => a c (b c)
  | dne => exact fun a => Classical.byContradiction a
  | andIntro => exact fun a b => ⟨a, b⟩
  | andElimL => exact fun a => a.1
  | andElimR => exact fun a => a.2
  | orIntroL => exact Or.inl
  | orIntroR => exact Or.inr
  | orElim => exact fun a b c => c.elim a b
  | eqRefl => exact rfl
  | eqSymm => exact Eq.symm
  | eqSubstTruth t u =>
    intro e h
    have e' : evalTerm M (fun _ => M.zeroI) t = evalTerm M (fun _ => M.zeroI) u := e
    show Tr _; rw [← e']; exact h
  | allElim φ t _ => exact fun a => (sat0 M Tr φ t _).2 (a _)
  | mp φ ψ _ _ ih1 ih2 => exact ih1 ih2

theorem baseTr (M : Model) (Tr Tr' : M.Dom → Prop) : ∀ φ, IsBaseForm φ → ∀ ρ, SatT M Tr ρ φ ↔ SatT M Tr' ρ φ := by
  intro φ; induction φ with
  | eq a b => intros; exact Iff.rfl
  | truth t => exact fun h => h.elim
  | bot => intros; exact Iff.rfl
  | imp a b iha ihb => exact fun h ρ => imp_congr (iha h.1 ρ) (ihb h.2 ρ)
  | and a b iha ihb => exact fun h ρ => and_congr (iha h.1 ρ) (ihb h.2 ρ)
  | or a b iha ihb => exact fun h ρ => or_congr (iha h.1 ρ) (ihb h.2 ρ)
  | all a ih => exact fun h ρ => forall_congr' fun d => ih h _

def trM (M : Model) (d : M.Dom) : Prop :=
  ∃ ψ, IsBaseForm ψ ∧ IsSentence ψ ∧ d = evalTerm M (fun _ => M.zeroI) (numeral (encodeForm ψ)) ∧ SatBase M (fun _ => M.zeroI) ψ

theorem trCode (M : Model) (hD : DistinctNumerals M) (φ : FormT) (hb : IsBaseForm φ) (hs : IsSentence φ) :
    trM M (evalTerm M (fun _ => M.zeroI) (numeral (encodeForm φ))) ↔ SatBase M (fun _ => M.zeroI) φ :=
  ⟨fun ⟨ψ, _, _, e, h⟩ => by rw [encInj (hD _ _ e)]; exact h, fun h => ⟨φ, hb, hs, rfl, h⟩⟩

theorem conserv (Γ : FormT → Prop) (hΓ : ∀ ψ, Γ ψ → IsBaseForm ψ) (φ : FormT) (hb : IsBaseForm φ) :
    SemConseqArithT (fun χ => Γ χ ∨ CTMinusAxioms χ) φ ↔ SemConseqArithBase Γ φ := by
  constructor
  · intro H M hD hG
    have bt := fun ψ (h : IsBaseForm ψ) => baseTr M (trM M) (fun _ => False) ψ h (fun _ => M.zeroI)
    refine (bt φ hb).1 (H M (trM M) hD fun χ hχ => ?_)
    rcases hχ with h | h
    · exact (bt χ (hΓ χ h)).2 (hG χ h)
    rcases h with ⟨ψ, h1, h2, rfl⟩ | rfl | ⟨a, b, ha, sa, hb', sb, rfl⟩ | ⟨a, b, ha, sa, hb', sb, rfl⟩ | ⟨a, b, ha, sa, hb', sb, rfl⟩
    · exact ⟨fun t => (bt ψ h1).2 ((trCode M hD ψ h1 h2).1 t), fun s => (trCode M hD ψ h1 h2).2 ((bt ψ h1).1 s)⟩
    · exact fun t => (trCode M hD .bot trivial trivial).1 t
    · rw [show (SatT M (trM M) _ (iffF (.truth (numeral (encodeForm (.and a b)))) _)) ↔ _ from Iff.rfl]
      have e := trCode M hD (.and a b) ⟨ha, hb'⟩ ⟨sa, sb⟩
      have ea := trCode M hD a ha sa; have eb := trCode M hD b hb' sb
      exact ⟨fun t => ⟨ea.2 (e.1 t).1, eb.2 (e.1 t).2⟩, fun ⟨x, y⟩ => e.2 ⟨ea.1 x, eb.1 y⟩⟩
    · have e := trCode M hD (.or a b) ⟨ha, hb'⟩ ⟨sa, sb⟩
      have ea := trCode M hD a ha sa; have eb := trCode M hD b hb' sb
      exact ⟨fun t => (e.1 t).elim (fun x => Or.inl (ea.2 x)) (fun y => Or.inr (eb.2 y)),
        fun t => e.2 (t.elim (fun x => Or.inl (ea.1 x)) (fun y => Or.inr (eb.1 y)))⟩
    · have e := trCode M hD (.imp a b) ⟨ha, hb'⟩ ⟨sa, sb⟩
      have ea := trCode M hD a ha sa; have eb := trCode M hD b hb' sb
      exact ⟨fun t x => eb.2 ((e.1 t) (ea.1 x)), fun f => e.2 fun x => eb.1 (f (ea.2 x))⟩
  · intro H M Tr hD hA
    have bt := fun ψ (h : IsBaseForm ψ) => baseTr M Tr (fun _ => False) ψ h (fun _ => M.zeroI)
    exact (bt φ hb).2 (H M hD fun ψ hψ => (bt ψ (hΓ ψ hψ)).1 (hA ψ (Or.inl hψ)))

theorem ptS (Γ : FormT → Prop) (φ : FormT) (h : IsSentence φ) : ProvTruth Γ (encodeForm φ) ↔ ProvT Γ φ :=
  ⟨fun ⟨ψ, _, e, hp⟩ => by rw [← encInj e]; exact hp, fun hp => ⟨φ, h, rfl, hp⟩⟩

def M2 : Model := ⟨Nat, 0, Nat.succ, fun _ _ => 1, Nat.mul, id⟩

theorem numM2 (n : Nat) : evalTerm M2 (fun _ => M2.zeroI) (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ _ = _; rw [ih]

theorem baBot : ¬ ProvT BaseArith .bot := fun h =>
  sound _ _ h stdModel (fun _ => False) (fun m n e => by rwa [evNumS, evNumS] at e)
    (fun ψ hψ => by rcases hψ with rfl | rfl
                    · exact fun a h => Nat.succ_ne_zero a h
                    · exact fun a b h => Nat.succ.inj h)

theorem part4 : (∀ (Γ : FormT → Prop) (φ ψ : FormT), IsSentence φ → IsSentence ψ →
        (ProvTruth Γ (encodeForm (.and φ ψ)) ↔ ProvTruth Γ (encodeForm φ) ∧ ProvTruth Γ (encodeForm ψ)))
    ∧ (∀ (Γ : FormT → Prop), ¬ ProvT Γ .bot →
        ∀ φ : FormT, IsSentence φ → ProvTruth Γ (encodeForm (neg φ)) → ¬ ProvTruth Γ (encodeForm φ))
    ∧ (¬ ProvT BaseArith .bot ∧ IsSentence zeroAddZero ∧ ¬ ProvTruth BaseArith (encodeForm zeroAddZero)
        ∧ ¬ ProvTruth BaseArith (encodeForm (neg zeroAddZero))
        ∧ ProvTruth BaseArith (encodeForm (.or zeroAddZero (neg zeroAddZero)))) := by
  have sz : IsSentence zeroAddZero := ⟨⟨trivial, trivial⟩, trivial⟩
  refine ⟨fun Γ φ ψ h1 h2 => ?_, fun Γ hc φ h hn hp => ?_, baBot, sz, fun h => ?_, fun h => ?_,
    (ptS _ (.or zeroAddZero (neg zeroAddZero)) ⟨sz, sz, trivial⟩).2 (hLEM _)⟩
  · rw [ptS _ (.and φ ψ) ⟨h1, h2⟩, ptS _ _ h1, ptS _ _ h2]
    exact ⟨fun p => ⟨.mp _ _ (.andElimL _ _) p, .mp _ _ (.andElimR _ _) p⟩, fun ⟨p, q⟩ => .mp _ _ (.mp _ _ (.andIntro _ _) p) q⟩
  · exact hc (.mp _ _ ((ptS _ (neg φ) ⟨h, trivial⟩).1 hn) ((ptS _ _ h).1 hp))
  · have := sound _ _ ((ptS _ _ sz).1 h) M2 (fun _ => False) (fun m n e => by rwa [numM2, numM2] at e)
      (fun ψ hψ => by rcases hψ with rfl | rfl
                      · exact fun a h => Nat.succ_ne_zero a h
                      · exact fun a b h => Nat.succ.inj h)
    exact Nat.noConfusion this
  · have := sound _ _ ((ptS _ (neg zeroAddZero) ⟨sz, trivial⟩).1 h) stdModel (fun _ => False) (fun m n e => by rwa [evNumS, evNumS] at e)
      (fun ψ hψ => by rcases hψ with rfl | rfl
                      · exact fun a h => Nat.succ_ne_zero a h
                      · exact fun a b h => Nat.succ.inj h)
    exact this rfl

end OMA.S_mo_388610
namespace OMA.S_mo_388610

mutual
theorem ktN : ∀ {φ : FormT}, KripkeTrue φ → KripkeFalse φ → False
  | _, .eq_t _ _ h, .eq_f _ _ h' => h' h
  | _, .truth_t _ φ hs hc _, .truth_f_noncode _ hn => hn φ hs hc
  | _, .truth_t _ _ _ hc hk, .truth_f _ _ _ hc' hk' => ktN hk ((encInj (hc'.trans hc.symm)) ▸ hk')
  | _, .and_t _ _ h1 _, .and_fl _ _ h => ktN h1 h
  | _, .and_t _ _ _ h2, .and_fr _ _ h => ktN h2 h
  | _, .or_tl _ _ h, .or_f _ _ h1 _ => ktN h h1
  | _, .or_tr _ _ h, .or_f _ _ _ h2 => ktN h h2
  | _, .imp_tl _ _ h, .imp_f _ _ h1 _ => kfN h h1
  | _, .imp_tr _ _ h, .imp_f _ _ _ h2 => ktN h h2
  | _, .all_t _ h, .all_f _ n h' => ktN (h n) h'
theorem kfN : ∀ {φ : FormT}, KripkeFalse φ → KripkeTrue φ → False
  | _, .eq_f _ _ h', .eq_t _ _ h => h' h
  | _, .truth_f_noncode _ hn, .truth_t _ φ hs hc _ => hn φ hs hc
  | _, .truth_f _ _ _ hc' hk', .truth_t _ _ _ hc hk => kfN hk' ((encInj (hc.trans hc'.symm)) ▸ hk)
  | _, .and_fl _ _ h, .and_t _ _ h1 _ => kfN h h1
  | _, .and_fr _ _ h, .and_t _ _ _ h2 => kfN h h2
  | _, .or_f _ _ h1 _, .or_tl _ _ h => kfN h1 h
  | _, .or_f _ _ _ h2, .or_tr _ _ h => kfN h2 h
  | _, .imp_f _ _ h1 _, .imp_tl _ _ h => ktN h1 h
  | _, .imp_f _ _ _ h2, .imp_tr _ _ h => kfN h2 h
  | _, .all_f _ n h', .all_t _ h => kfN h' (h n)
end

end OMA.S_mo_388610
namespace OMA.S_mo_388610

theorem trans5 (φ : FormT) (hs : IsSentence φ) :
    (KripkeTrue (.truth (numeral (encodeForm φ))) ↔ KripkeTrue φ) ∧
    (KripkeFalse (.truth (numeral (encodeForm φ))) ↔ KripkeFalse φ) := by
  have e : evalStd (numeral (encodeForm φ)) = encodeForm φ := evNumS _ _
  refine ⟨⟨fun h => ?_, fun h => .truth_t _ φ hs e.symm h⟩, ⟨fun h => ?_, fun h => .truth_f _ φ hs e.symm h⟩⟩
  · cases h with
    | truth_t _ φ' _ hc hk => rw [e] at hc; rw [← encInj hc]; exact hk
  · cases h with
    | truth_f_noncode _ hn => exact absurd e.symm (hn φ hs)
    | truth_f _ φ' _ hc hk => rw [e] at hc; rw [← encInj hc]; exact hk

def fsz : FormT → Nat
  | .imp a b => fsz a + fsz b + 1
  | .and a b => fsz a + fsz b + 1
  | .or a b => fsz a + fsz b + 1
  | .all a => fsz a + 1
  | _ => 0

theorem fszS : ∀ (φ : FormT) k s, fsz (substForm k s φ) = fsz φ := by
  intro φ; induction φ with
  | imp a b iha ihb => intro k s; simp only [substForm, fsz, iha, ihb]
  | and a b iha ihb => intro k s; simp only [substForm, fsz, iha, ihb]
  | or a b iha ihb => intro k s; simp only [substForm, fsz, iha, ihb]
  | all a ih => intro k s; simp only [substForm, fsz, ih]
  | _ => intros; rfl

theorem baseK : ∀ N (φ : FormT), fsz φ < N → IsBaseForm φ → IsSentence φ →
    (KripkeTrue φ ↔ SatBase stdModel (fun _ => 0) φ) ∧ (KripkeFalse φ ↔ ¬ SatBase stdModel (fun _ => 0) φ) := by
  intro N; induction N with
  | zero => intro φ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro φ hN hb hs
    match φ, hN, hb, hs with
    | .eq t u, _, _, _ =>
      exact ⟨⟨fun h => by cases h with | eq_t _ _ h => exact h, fun h => .eq_t _ _ h⟩,
        ⟨fun h => by cases h with | eq_f _ _ h => exact h, fun h => .eq_f _ _ h⟩⟩
    | .bot, _, _, _ => exact ⟨⟨(fun h => nomatch h), False.elim⟩, ⟨fun _ h => h, fun _ => .bot_f⟩⟩
    | .imp a b, hN, hb, hs =>
      have ha := ih a (by simp only [fsz] at hN; omega) hb.1 hs.1
      have hb' := ih b (by simp only [fsz] at hN; omega) hb.2 hs.2
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · cases h with
        | imp_tl _ _ h => exact fun x => absurd x (ha.2.1 h)
        | imp_tr _ _ h => exact fun _ => hb'.1.1 h
      · by_cases x : SatBase stdModel (fun _ => 0) a
        · exact .imp_tr _ _ (hb'.1.2 (h x))
        · exact .imp_tl _ _ (ha.2.2 x)
      · cases h with
        | imp_f _ _ h1 h2 => exact fun f => hb'.2.1 h2 (f (ha.1.1 h1))
      · have x : SatBase stdModel (fun _ => 0) a := Classical.byContradiction fun x => h fun y => (x y).elim
        exact .imp_f _ _ (ha.1.2 x) (hb'.2.2 fun y => h fun _ => y)
    | .and a b, hN, hb, hs =>
      have ha := ih a (by simp only [fsz] at hN; omega) hb.1 hs.1
      have hb' := ih b (by simp only [fsz] at hN; omega) hb.2 hs.2
      refine ⟨⟨fun h => ?_, fun h => .and_t _ _ (ha.1.2 h.1) (hb'.1.2 h.2)⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · cases h with
        | and_t _ _ h1 h2 => exact ⟨ha.1.1 h1, hb'.1.1 h2⟩
      · cases h with
        | and_fl _ _ h => exact fun x => ha.2.1 h x.1
        | and_fr _ _ h => exact fun x => hb'.2.1 h x.2
      · by_cases x : SatBase stdModel (fun _ => 0) a
        · exact .and_fr _ _ (hb'.2.2 fun y => h ⟨x, y⟩)
        · exact .and_fl _ _ (ha.2.2 x)
    | .or a b, hN, hb, hs =>
      have ha := ih a (by simp only [fsz] at hN; omega) hb.1 hs.1
      have hb' := ih b (by simp only [fsz] at hN; omega) hb.2 hs.2
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => .or_f _ _ (ha.2.2 fun x => h (Or.inl x)) (hb'.2.2 fun y => h (Or.inr y))⟩⟩
      · cases h with
        | or_tl _ _ h => exact Or.inl (ha.1.1 h)
        | or_tr _ _ h => exact Or.inr (hb'.1.1 h)
      · exact h.elim (fun x => .or_tl _ _ (ha.1.2 x)) (fun y => .or_tr _ _ (hb'.1.2 y))
      · cases h with
        | or_f _ _ h1 h2 => exact fun x => x.elim (ha.2.1 h1) (hb'.2.1 h2)
    | .all a, hN, hb, hs =>
      have hi : ∀ n, (KripkeTrue (substForm 0 (numeral n) a) ↔ SatBase stdModel (fun _ => 0) (substForm 0 (numeral n) a)) ∧
          (KripkeFalse (substForm 0 (numeral n) a) ↔ ¬ SatBase stdModel (fun _ => 0) (substForm 0 (numeral n) a)) :=
        fun n => ih _ (by rw [fszS]; simp only [fsz] at hN; omega) (baseSub a 0 _ hb) (clSub a 0 0 _ hs (Nat.le_refl _) (numCl 0 n))
      have hn : ∀ n, SatBase stdModel (fun _ => 0) (substForm 0 (numeral n) a) ↔ SatT stdModel (fun _ => False) (extendEnv (fun _ => 0) n) a :=
        fun n => by unfold SatBase; rw [sat0, evNumS]
      refine ⟨⟨fun h => ?_, fun h => .all_t _ fun n => (hi n).1.2 ((hn n).2 (h n))⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · cases h with
        | all_t _ h => exact fun n => (hn n).1 ((hi n).1.1 (h n))
      · cases h with
        | all_f _ n h => exact fun x => (hi n).2.1 h ((hn n).2 (x n))
      · have : ∃ n, ¬ SatT stdModel (fun _ => False) (extendEnv (fun _ => 0) n) a :=
          Classical.byContradiction fun h' => h fun n => Classical.byContradiction fun x => h' ⟨n, x⟩
        obtain ⟨n, x⟩ := this
        exact .all_f _ n ((hi n).2.2 fun y => x ((hn n).1 y))

def Bad (φ : FormT) : Prop := φ = liarSent ∨ ∃ t, φ = .truth t ∧ evalStd t = encodeForm liarSent

theorem liarEq : liarSent = .imp (.truth (.diag (numeral (encodeForm liarTemplate)))) .bot := rfl
theorem evD (n : Nat) : evalStd (.diag (numeral n)) = diagFn n := by
  show diagFn (evalTerm stdModel (fun _ => 0) (numeral n)) = diagFn n; rw [evNumS]
theorem liarD : evalStd (.diag (numeral (encodeForm liarTemplate))) = encodeForm liarSent := by
  rw [evD]; unfold diagFn; rw [decFm]; rfl
theorem liarSS : IsSentence liarSent := by rw [liarEq]; exact liarS _

mutual
theorem ktB : ∀ {φ : FormT}, KripkeTrue φ → ¬ Bad φ
  | _, .eq_t _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .truth_t t _ _ hc hk, h => by
      rcases h with h | ⟨_, h, e⟩
      · rw [liarEq] at h; exact FormT.noConfusion h
      · cases h; exact ktB hk (Or.inl (encInj (hc.trans e)))
  | _, .and_t _ _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .or_tl _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .or_tr _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .imp_tl _ _ hk, h => by
      rcases h with h | ⟨_, h, _⟩
      · rw [liarEq] at h; injection h with h1 _
        exact kfB hk (Or.inr ⟨_, h1, liarD⟩)
      · exact FormT.noConfusion h
  | _, .imp_tr _ _ hk, h => by
      rcases h with h | ⟨_, h, _⟩
      · rw [liarEq] at h; injection h with _ h2; subst h2; exact nomatch hk
      · exact FormT.noConfusion h
  | _, .all_t _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
theorem kfB : ∀ {φ : FormT}, KripkeFalse φ → ¬ Bad φ
  | _, .eq_f _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .bot_f, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .truth_f_noncode t hn, h => by
      rcases h with h | ⟨_, h, e⟩
      · rw [liarEq] at h; exact FormT.noConfusion h
      · cases h; exact hn _ liarSS e.symm
  | _, .truth_f t _ _ hc hk, h => by
      rcases h with h | ⟨_, h, e⟩
      · rw [liarEq] at h; exact FormT.noConfusion h
      · cases h; exact kfB hk (Or.inl (encInj (hc.trans e)))
  | _, .and_fl _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .and_fr _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .or_f _ _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
  | _, .imp_f _ _ hk _, h => by
      rcases h with h | ⟨_, h, _⟩
      · rw [liarEq] at h; injection h with h1 _
        exact ktB hk (Or.inr ⟨_, h1, liarD⟩)
      · exact FormT.noConfusion h
  | _, .all_f _ _ _, h => by rcases h with h | ⟨_, h, _⟩ <;> (try rw [liarEq] at h) <;> exact FormT.noConfusion h
end

end OMA.S_mo_388610
theorem OMA.solution : type_of% @OMA.S_mo_388610.main := by
  open OMA.S_mo_388610 in
  obtain ⟨p4a, p4b, p4c⟩ := part4
  open OMA.S_mo_388610 in
  exact ⟨decFm, fun ψ h => ⟨dgG ψ, dgSent ψ h, fun hb => baseSub _ 0 _ (baseSub ψ 0 _ hb), fun Tr => dgSat ψ h Tr⟩,
    tarski, liarInc, sound, fun Γ hΓ φ hb _ => conserv Γ hΓ φ hb, fun _ _ _ hR hb hp => hb (hR _ hp),
    p4a, p4b, p4c, fun _ ⟨a, b⟩ => ktN a b, trans5, fun φ hb hs => baseK _ φ (Nat.lt_succ_self _) hb hs,
    liarSS, fun h => ktB h (Or.inl rfl), fun h => kfB h (Or.inl rfl),
    fun h => by
      cases h with
      | imp_tl _ _ h => exact kfB h (Or.inl rfl)
      | imp_tr _ _ h => exact nomatch h⟩
