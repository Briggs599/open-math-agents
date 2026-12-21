import OMAStatements.S_mo_439440

/-!
A closed set that is not nowhere dense has nonempty interior. Each `F i` is
closed and uncountable, so it is not nowhere dense, hence has nonempty
interior. The interiors are pairwise disjoint nonempty open subsets of the
separable space `X`, so the index type is countable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439440.main := by
  intro X I F hnd hcl hunc hdisj
  have hint : ∀ i, (interior (F i)).Nonempty := by
    intro i
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hunc i (hnd _ ((hcl i).isNowhereDense_iff.2 h))
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => interior (F i)) ?_
    (fun i => isOpen_interior) hint
  intro i j hij
  have h2 : Disjoint (F i) (F j) := hdisj hij
  exact h2.mono interior_subset interior_subset
