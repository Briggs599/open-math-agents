import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R4
import Mathlib

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1 := by
  unfold OMA.R_aist_loebl_komlos_sos_conjecture_R4.H1
  intro n k hn G _ hdeg T _ hc
  obtain ⟨c, hc⟩ := hc
  have hne : (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.card_empty] at hdeg
    omega
  obtain ⟨v, hv⟩ := hne
  have hvk : k ≤ G.degree v := (Finset.mem_filter.mp hv).2
  have hcard : Fintype.card (Fin k) ≤ Fintype.card (G.neighborFinset v) := by
    rw [Fintype.card_fin, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]
    exact hvk
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let z : ∀ x : Fin (k + 1), x ≠ c → Fin k := fun x h =>
    Classical.choose (Fin.exists_succAbove_eq h)
  have hz : ∀ x (h : x ≠ c), c.succAbove (z x h) = x := fun x h =>
    Classical.choose_spec (Fin.exists_succAbove_eq h)
  let φ : Fin (k + 1) → Fin n := fun x => if h : x = c then v else ((g (z x h) : _) : Fin n)
  have hφc : φ c = v := by
    first
    | exact dif_pos rfl
    | simp [φ]
  have hφo : ∀ x (h : x ≠ c), φ x = ((g (z x h) : _) : Fin n) := by
    intro x h
    first
    | exact dif_neg h
    | simp [φ, h]
  have hmem : ∀ x (h : x ≠ c), G.Adj v (φ x) := by
    intro x h
    rw [hφo x h]
    have hm := (g (z x h)).2
    rw [SimpleGraph.mem_neighborFinset] at hm
    exact hm
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩⟩
  · intro a b hab
    have he : s(a, b) ∈ T.edgeSet := hab
    rcases Sym2.mem_iff.mp (hc _ he) with h | h
    · have hb : b ≠ c := fun hb => hab.ne (h.symm.trans hb.symm)
      rw [← h, hφc]
      exact hmem b hb
    · have ha : a ≠ c := fun ha => hab.ne (ha.trans h)
      rw [← h, hφc]
      exact (hmem a ha).symm
  · intro x y hxy
    change φ x = φ y at hxy
    by_cases hx : x = c
    · by_cases hy : y = c
      · rw [hx, hy]
      · exfalso
        have h1 := hmem y hy
        rw [← hxy, hx, hφc] at h1
        exact G.irrefl h1
    · by_cases hy : y = c
      · exfalso
        have h1 := hmem x hx
        rw [hxy, hy, hφc] at h1
        exact G.irrefl h1
      · rw [hφo x hx, hφo y hy] at hxy
        have h2 : z x hx = z y hy := g.injective (Subtype.ext hxy)
        calc x = c.succAbove (z x hx) := (hz x hx).symm
          _ = c.succAbove (z y hy) := by rw [h2]
          _ = y := hz y hy
