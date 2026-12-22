import OMAStatements.S_mo_112578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L _ _ _ _ a u v V i j χ cls add z U dbl twice br rel deg
    hinj hrep hUz hdz hUadd hdadd hUd hUbr hbr1 hbr2 hclsu hclsv hVi hχi hext hF h4 hdeg
  have key : ∀ l : List (L × L),
      U (l.foldr (fun b t => add (br b.1 b.2) t) z) =
        dbl (dbl (l.foldr (fun b t => add (br b.1 b.2) t) z)) := by
    intro l
    induction l with
    | nil =>
      simp only [List.foldr_nil]
      rw [hUz, hdz, hdz]
    | cons b l ih =>
      simp only [List.foldr_cons]
      rw [hUadd, ih, hUbr, hbr1, hbr2, hdadd, hdadd]
  have hUdd : ∀ x, U x = dbl (dbl x) := by
    intro x
    apply hinj
    obtain ⟨l, hl⟩ := hrep x
    rw [← hUd, hl, key]
  have hcls : cls (a.comp v) = cls (u.comp a) := by
    rw [hclsv, hclsu, hUdd]
  obtain ⟨e, he, hre⟩ := hext (χ.comp V) (a.comp v) (u.comp a)
    (fun s => by
      show χ (V (i s)) = j (a (v s))
      rw [hVi, hχi]) hcls
  obtain ⟨F, hFj, hFχ⟩ := hF (j.comp u) e (fun s => he s)
  refine ⟨F, ?_, fun w => hFj w⟩
  rw [hdeg F (fun w => ⟨u w, hFj w⟩)]
  have hFe : F.comp χ = e := ContinuousMap.ext hFχ
  rw [hFe, hre, h4]
