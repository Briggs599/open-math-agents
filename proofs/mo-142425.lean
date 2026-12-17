import OMAStatements.S_mo_142425

namespace OMA.S_mo_142425

theorem p1 (P : CohomologyProfile) (m : Int) (h : ModuleRegular P m) : SheafRegular P m := by
  intro j hj d hd
  rw [P.serre_comparison j hj d]
  exact h (j + 1) d (by have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
                        omega)

theorem p2 (P : CohomologyProfile) (m : Int) : ModuleRegular P m ↔
    SheafRegular P m ∧ (∀ d : Int, d > m → P.dimH 0 d = 0) ∧ (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
  constructor
  · intro h
    refine ⟨p1 P m h, fun d hd => h 0 d (by omega), fun d hd => h 1 d (by omega)⟩
  · intro ⟨hs, h0, h1⟩ i d hd
    rcases i with _ | _ | k
    · exact h0 d (by omega)
    · exact h1 d (by omega)
    · rw [← P.serre_comparison (k + 1) (by omega) d]
      exact hs (k + 1) (by omega) d (by omega)

def exH (r : Int) : Nat → Int → Nat
  | 1, d => if d = r - 1 then 1 else 0
  | 2, d => if d = -1 then 1 else 0
  | _, _ => 0

def exP (r : Int) : CohomologyProfile where
  dimH := exH r
  dimSheafH j d := if j = 0 then (if d = r - 1 then 1 else 0) else exH r (j + 1) d
  dimMod _ := 0
  serre_comparison j hj d := by simp only [show j ≠ 0 by omega, ↓reduceIte]
  exact_euler d := by simp [exH]

theorem p5 (r : Int) (hr : 2 ≤ r) : ∃ P : CohomologyProfile,
        SheafRegular P 1 ∧ ¬ SheafRegular P 0 ∧ ModuleRegular P r ∧
        (∀ m : Int, m < r → ¬ ModuleRegular P m) := by
  refine ⟨exP r, ?_, ?_, ?_, ?_⟩
  · intro j hj d hd
    show (if j = 0 then (if d = r - 1 then 1 else 0) else exH r (j + 1) d) = 0
    rcases j with _ | _ | k
    · omega
    · have : d ≠ -1 := by omega
      simp [exH, this]
    · simp [exH]
  · intro h
    have := h 1 (by omega) (-1) (by omega)
    simp [exP, exH] at this
  · intro i d hd
    show exH r i d = 0
    rcases i with _ | _ | _ | k
    · rfl
    · simp only [exH]; split <;> omega
    · simp only [exH]; split <;> omega
    · rfl
  · intro m hm h
    have := h 1 (r - 1) (by omega)
    simp [exP, exH] at this

end OMA.S_mo_142425

theorem OMA.solution : type_of% @OMA.S_mo_142425.main :=
  ⟨OMA.S_mo_142425.p1, OMA.S_mo_142425.p2,
   fun P h0 h1 m => (OMA.S_mo_142425.p2 P m).trans
     ⟨fun h => h.1, fun h => ⟨h, fun d _ => h0 d, fun d _ => h1 d⟩⟩,
   fun P r => ⟨fun m => Iff.rfl, fun hne m hm h => hne (by
     have := h 1 (r - 1) (by omega)
     simpa [OMA.S_mo_142425.truncateProfile, show r - 1 < r by omega] using this)⟩,
   OMA.S_mo_142425.p5⟩
