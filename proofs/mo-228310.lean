import OMAStatements.S_mo_228310

namespace OMA.S_mo_228310.Proof

open OMA.S_mo_228310

theorem exists_nonzero_image {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) (hf : f ≠ 0) : ∃ x, f x ≠ 0 := by
  by_contra h
  apply hf
  apply LinearMap.ext
  intro y
  by_contra hy
  apply h
  refine ⟨y, ?_⟩
  intro h0
  apply hy
  rw [h0, LinearMap.zero_apply]

theorem span_top_of {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [Fintype I] (v : I → V) (hli : LinearIndependent F v)
    (hcard : Fintype.card I = Module.finrank F V) : ⊤ ≤ Submodule.span F (Set.range v) := by
  rcases isEmpty_or_nonempty I with hI | hI
  · have h0 : Module.finrank F V = 0 := by
      first
      | rw [← hcard, Fintype.card_eq_zero]
      | simp [← hcard]
    have hs : Subsingleton V := by
      first
      | exact Module.finrank_zero_iff.mp h0
      | exact finrank_zero_iff.mp h0
    intro w _
    rw [Subsingleton.elim w 0]
    exact Submodule.zero_mem _
  · first
    | exact (hli.span_eq_top_of_card_eq_finrank hcard).ge
    | exact (span_eq_top_of_linearIndependent_of_card_eq_finrank hli hcard).ge
    | exact (LinearIndependent.span_eq_top_of_card_eq_finrank' hli hcard).ge

end OMA.S_mo_228310.Proof

open OMA.S_mo_228310 OMA.S_mo_228310.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_228310.main := by
  intro F V I _ _ _ _ _ P hcard hne hid horth
  classical
  have hx : ∀ i, ∃ x, P i x ≠ 0 := fun i => exists_nonzero_image (P i) (hne i)
  choose x hx using hx
  have hli : LinearIndependent F (fun i => P i (x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, g j • P j (x j) = 0 := hg
    have h1 := congrArg (P i) hg'
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h1
    · rw [map_smul, hid] at h1
      rcases smul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h (hx i)
    · intro j _ hj
      rw [map_smul, horth i j (fun h => hj h.symm), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hsp := span_top_of (fun i => P i (x i)) hli hcard
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis I F V, ∀ j, b j = P j (x j) :=
    ⟨Module.Basis.mk hli hsp, fun j => by
      first
      | exact Module.Basis.mk_apply hli hsp j
      | simp
      | rfl⟩
  refine ⟨b, fun T hT i => ?_⟩
  have key : T (b i) = P i (T (b i)) := by
    rw [hT i, hb i, hid]
  refine ⟨b.repr (T (b i)) i, ?_⟩
  have hs := b.sum_repr (T (b i))
  calc T (b i) = P i (T (b i)) := key
    _ = P i (∑ j, b.repr (T (b i)) j • b j) := by rw [hs]
    _ = b.repr (T (b i)) i • b i := by
        rw [map_sum, Finset.sum_eq_single i]
        · rw [map_smul, hb i, hid]
        · intro j _ hj
          rw [map_smul, hb j, horth i j (fun h => hj h.symm), smul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
