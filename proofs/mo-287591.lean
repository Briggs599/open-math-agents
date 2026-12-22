import OMAStatements.S_mo_287591

open CategoryTheory OMA.S_mo_287591

theorem OMA.solution : type_of% @OMA.S_mo_287591.main := by
  intro k _ C D _ _ _ _ _ _ I L R S T e a b he ha hb hST
  obtain ⟨r, l, hr, hl⟩ := hST
  refine Exists.intro (fun X Y => (a Y (S.obj (I.obj X))).trans
      ((r (I.obj X) (I.obj Y)).trans (e X Y).dualMap)) (Exists.intro
    (fun X Y => (b (T.obj (I.obj Y)) X).trans
      ((l (I.obj X) (I.obj Y)).trans (e X Y).dualMap)) ⟨?_, ?_⟩)
  · intro X Y X' Y' f g t h
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [he, he]
    have h1 : a Y' (S.obj (I.obj X')) (g ≫ t ≫ (I ⋙ S ⋙ R).map f) =
        I.map g ≫ a Y (S.obj (I.obj X)) t ≫ S.map (I.map f) := ha g t (S.map (I.map f))
    rw [h1, hr (I.map f) (I.map g) (a Y (S.obj (I.obj X)) t) (I.map h)]
    rw [Functor.map_comp, Functor.map_comp]
  · intro X Y X' Y' f g t h
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply]
    rw [he, he]
    have h1 : b (T.obj (I.obj Y')) X' ((I ⋙ T ⋙ L).map g ≫ t ≫ f) =
        T.map (I.map g) ≫ b (T.obj (I.obj Y)) X t ≫ I.map f := hb (T.map (I.map g)) t f
    rw [h1, hl (I.map f) (I.map g) (b (T.obj (I.obj Y)) X t) (I.map h)]
    rw [Functor.map_comp, Functor.map_comp]
