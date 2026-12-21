import OMAStatements.S_mo_34312

namespace P34312

open LieAlgebra

theorem dmap_le {k L L' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LieRing L']
    [LieAlgebra k L'] (f : L →ₗ⁅k⁆ L') (I : LieIdeal k L) (n : ℕ) :
    (derivedSeriesOfIdeal k L n I).map f ≤ derivedSeriesOfIdeal k L' n (I.map f) := by
  induction n with
  | zero => rw [derivedSeriesOfIdeal_zero, derivedSeriesOfIdeal_zero]
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ]
    exact (LieIdeal.map_bracket_le f).trans (LieSubmodule.mono_lie ih ih)

theorem dmap_eq {k L L' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LieRing L']
    [LieAlgebra k L'] (f : L →ₗ⁅k⁆ L') (hf : Function.Surjective f) (I : LieIdeal k L) (n : ℕ) :
    (derivedSeriesOfIdeal k L n I).map f = derivedSeriesOfIdeal k L' n (I.map f) := by
  induction n with
  | zero => rw [derivedSeriesOfIdeal_zero, derivedSeriesOfIdeal_zero]
  | succ n ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f hf, ih]

end P34312

open P34312 LieAlgebra OMA.S_mo_34312 in
theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro k L _ _ _ _ _
  have hsucc : ∀ n, kseq k L (n + 1) =
      (LieIdeal.killingCompl k (L ⧸ kseq k L n) ⊤).comap (qhom k L (kseq k L n)) := fun n => rfl
  have hsurj : ∀ I : LieIdeal k L, Function.Surjective (qhom k L I) := by
    intro I y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, rfl⟩
  have hzero : ∀ (I : LieIdeal k L) (x : L), qhom k L I x = 0 ↔ x ∈ I := by
    intro I x
    show LieSubmodule.Quotient.mk' I x = 0 ↔ x ∈ I
    first
    | exact LieSubmodule.Quotient.mk_eq_zero' (N := I) (m := x)
    | exact LieSubmodule.Quotient.mk_eq_zero (N := I) (m := x)
    | exact Submodule.Quotient.mk_eq_zero (I : Submodule k L) (x := x)
    | simp
  have hfin : ∀ I : LieIdeal k L, Module.Finite k (L ⧸ I) := fun I =>
    Module.Finite.of_surjective ((qhom k L I : L →ₗ⁅k⁆ L ⧸ I) : L →ₗ[k] L ⧸ I) (hsurj I)
  have hmono : ∀ n, kseq k L n ≤ kseq k L (n + 1) := by
    intro n x hx
    rw [hsucc, LieIdeal.mem_comap, (hzero _ x).2 hx]
    exact zero_mem _
  let F : ℕ →o Submodule k L :=
    ⟨fun n => (kseq k L n : Submodule k L), fun a b h =>
      (LieSubmodule.toSubmodule_le_toSubmodule _ _).2 (monotone_nat_of_le_succ hmono h)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  have hN' : ∀ m, N ≤ m → kseq k L N = kseq k L m := fun m hm =>
    LieSubmodule.toSubmodule_injective (hN m hm)
  have hsolv : ∀ n, ∃ b, derivedSeriesOfIdeal k L b (kseq k L n) = ⊥ := by
    intro n
    induction n with
    | zero => exact ⟨0, derivedSeries_of_bot_eq_bot 0⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      haveI := hfin (kseq k L n)
      obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable (R := k)
        (L := ↥(radical k (L ⧸ kseq k L n)))
      have ha' := (LieIdeal.derivedSeries_eq_bot_iff (radical k (L ⧸ kseq k L n)) a).1 ha
      have hmapJ : (kseq k L (n + 1)).map (qhom k L (kseq k L n)) ≤
          radical k (L ⧸ kseq k L n) := by
        rw [hsucc]
        exact LieIdeal.map_comap_le.trans (killingCompl_top_le_radical k (L ⧸ kseq k L n))
      have hDa : derivedSeriesOfIdeal k (L ⧸ kseq k L n) a
          ((kseq k L (n + 1)).map (qhom k L (kseq k L n))) = ⊥ :=
        eq_bot_iff.2 ((derivedSeriesOfIdeal_mono hmapJ a).trans ha'.le)
      have hle : derivedSeriesOfIdeal k L a (kseq k L (n + 1)) ≤ kseq k L n := by
        intro x hx
        have h1 := dmap_le (qhom k L (kseq k L n)) (kseq k L (n + 1)) a (LieIdeal.mem_map hx)
        rw [hDa] at h1
        exact (hzero _ x).1 ((LieSubmodule.mem_bot _).1 h1)
      refine ⟨b + a, ?_⟩
      rw [derivedSeriesOfIdeal_add]
      exact eq_bot_iff.2 ((derivedSeriesOfIdeal_mono hle b).trans hb.le)
  have hle_rad : ∀ n, kseq k L n ≤ radical k L := by
    intro n
    obtain ⟨b, hb⟩ := hsolv n
    exact (LieIdeal.solvable_iff_le_radical k L _).1
      (LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ b).2 hb))
  have hrad_le : radical k L ≤ kseq k L N := by
    haveI := hfin (kseq k L N)
    have hkill : LieIdeal.killingCompl k (L ⧸ kseq k L N) ⊤ = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj (kseq k L N) y
      have hx : x ∈ kseq k L (N + 1) := by
        rw [hsucc, LieIdeal.mem_comap]
        exact hy
      rw [← hN' (N + 1) (by omega)] at hx
      exact (LieSubmodule.mem_bot _).2 ((hzero _ x).2 hx)
    haveI : IsKilling k (L ⧸ kseq k L N) := ⟨hkill⟩
    have hradQ : radical k (L ⧸ kseq k L N) = ⊥ := HasTrivialRadical.radical_eq_bot
    obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable (R := k) (L := ↥(radical k L))
    have ha' := (LieIdeal.derivedSeries_eq_bot_iff (radical k L) a).1 ha
    have hD : derivedSeriesOfIdeal k (L ⧸ kseq k L N) a
        ((radical k L).map (qhom k L (kseq k L N))) = ⊥ := by
      rw [← dmap_eq (qhom k L (kseq k L N)) (hsurj _), ha']
      exact (LieIdeal.map_eq_bot_iff).2 bot_le
    have hmap : (radical k L).map (qhom k L (kseq k L N)) ≤ radical k (L ⧸ kseq k L N) :=
      (LieIdeal.solvable_iff_le_radical k (L ⧸ kseq k L N) _).1
        (LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ a).2 hD))
    intro x hx
    have h1 := hmap (LieIdeal.mem_map hx)
    rw [hradQ] at h1
    exact (hzero _ x).1 ((LieSubmodule.mem_bot _).1 h1)
  refine ⟨N, fun n hn => le_antisymm (hle_rad n) ?_⟩
  rw [← hN' n hn]
  exact hrad_le
