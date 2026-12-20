import OMAStatements.S_mo_389789

namespace OMA.S_mo_389789

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem mainProof : type_of% @main := by
  intro C _ _ F _
  refine ⟨fun f => autMapHom f.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f σ
    exact comp_autMap f.val σ
  · intro A
    refine MonoidHom.ext fun σ => ?_
    exact congrFun (autMap_id (A := A.obj)) σ
  · intro A B D f g
    refine MonoidHom.ext fun σ => ?_
    exact congrFun (autMap_comp f.val g.val) σ
  · intro t ht
    apply funext
    intro A
    apply funext
    intro B
    apply funext
    intro f
    refine MonoidHom.ext fun σ => ?_
    exact (autMap_unique f.val σ (t f σ) (ht.1 f σ)).symm

end OMA.S_mo_389789

theorem OMA.solution : type_of% @OMA.S_mo_389789.main := OMA.S_mo_389789.mainProof
