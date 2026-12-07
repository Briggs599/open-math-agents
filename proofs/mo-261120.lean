import OMAStatements.S_mo_261120

open CategoryTheory in
open OMA.S_mo_261120 in
theorem OMA.solution : type_of% @OMA.S_mo_261120.main := by
  intro C _ J X A
  have key : (∀ B : Over X, Subsingleton (B ⟶ A)) ↔ Mono A.hom := by
    constructor
    · intro h
      constructor
      intro Z f g hfg
      have := (h (Over.mk (f ≫ A.hom))).elim (Over.homMk f rfl) (Over.homMk g hfg.symm)
      exact congrArg (fun φ => φ.left) this
    · intro hm B
      constructor
      intro f g
      ext1
      rw [← cancel_mono A.hom, Over.w f, Over.w g]
  rw [key, Sheaf.Hom.mono_iff_presheaf_mono, NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]
