import OMAStatements.S_mo_76369

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
open OMA.S_mo_76369 in
theorem OMA.solution : type_of% @OMA.S_mo_76369.main := by
  intro C D A B A' B' X Y i j k l _ _ _ _ a b a' b' h1 h2 u v s t hs ht hext
  obtain ⟨f, hf⟩ := hext (v.symm ≪≫ u)
  have ht' : j ≫ (t ≪≫ f).hom = u.hom ≫ l := by
    calc j ≫ (t ≪≫ f).hom = (j ≫ t.hom) ≫ f.hom := by simp
      _ = (v.hom ≫ l) ≫ f.hom := by rw [ht]
      _ = v.hom ≫ (l ≫ f.hom) := Category.assoc _ _ _
      _ = v.hom ≫ ((v.symm ≪≫ u).hom ≫ l) := by rw [hf]
      _ = u.hom ≫ l := by simp
  have h3 : IsPushout k l (s.inv ≫ a) ((t ≪≫ f).inv ≫ b) :=
    h1.of_iso u s (t ≪≫ f) (Iso.refl X) hs ht' (by simp) (by simp)
  exact ⟨h3.isColimit.coconePointUniqueUpToIso h2.isColimit⟩
