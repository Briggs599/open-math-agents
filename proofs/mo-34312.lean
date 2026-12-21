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

noncomputable def qh {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] (I : LieIdeal k L) :
    L →ₗ⁅k⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I).toLinearMap with
    map_lie' := fun {x y} => LieSubmodule.Quotient.mk_bracket I x y }

end P34312

open P34312 LieAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_34312.main := by
  intro k _ _ L _ _ _ I hI0 hI
  have hsurj : ∀ I : LieIdeal k L, Function.Surjective (qh I) := by
    intro I y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨x, rfl⟩
  have hzero : ∀ (I : LieIdeal k L) (x : L), qh I x = 0 ↔ x ∈ I := by
    intro I x
    show LieSubmodule.Quotient.mk' I x = 0 ↔ x ∈ I
    first
    | exact LieSubmodule.Quotient.mk_eq_zero' (N := I) (m := x)
    | exact LieSubmodule.Quotient.mk_eq_zero (N := I) (m := x)
    | exact Submodule.Quotient.mk_eq_zero (I : Submodule k L) (x := x)
    | simp
  have hfin : ∀ I : LieIdeal k L, Module.Finite k (L ⧸ I) := fun I =>
    Module.Finite.of_surjective ((qh I : L →ₗ⁅k⁆ L ⧸ I) : L →ₗ[k] L ⧸ I) (hsurj I)
  have hmem : ∀ n x, x ∈ I (n + 1) ↔ qh (I n) x ∈ LieIdeal.killingCompl k (L ⧸ I n) ⊤ := by
    intro n x
    rw [hI n x, LieIdeal.mem_killingCompl]
    constructor
    · intro h y _
      obtain ⟨y', rfl⟩ := hsurj (I n) y
      have h1 := h y'
      first
      | (rw [LieModule.traceForm_comm]; exact h1)
      | (rw [LieModule.traceForm_comm] at h1; exact h1)
      | exact (LieModule.traceForm_comm k _ _ _ _).trans h1
    · intro h y
      have h1 := h (qh (I n) y) (LieSubmodule.mem_top _)
      first
      | (rw [LieModule.traceForm_comm]; exact h1)
      | (rw [LieModule.traceForm_comm] at h1; exact h1)
      | exact (LieModule.traceForm_comm k _ _ _ _).trans h1
  have hmono : ∀ n, I n ≤ I (n + 1) := by
    intro n x hx
    rw [hmem, (hzero _ x).2 hx]
    exact zero_mem _
  let F : ℕ →o Submodule k L :=
    ⟨fun n => (I n : Submodule k L), fun a b h =>
      (LieSubmodule.toSubmodule_le_toSubmodule _ _).2 (monotone_nat_of_le_succ hmono h)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  have hN' : ∀ m, N ≤ m → I N = I m := fun m hm =>
    LieSubmodule.toSubmodule_injective (hN m hm)
  have hsolv : ∀ n, ∃ b, derivedSeriesOfIdeal k L b (I n) = ⊥ := by
    intro n
    induction n with
    | zero => exact ⟨0, by rw [hI0]; exact derivedSeries_of_bot_eq_bot 0⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      haveI := hfin (I n)
      obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable (R := k)
        (L := ↥(radical k (L ⧸ I n)))
      have ha' := (LieIdeal.derivedSeries_eq_bot_iff (radical k (L ⧸ I n)) a).1 ha
      have hmapJ : (I (n + 1)).map (qh (I n)) ≤
          radical k (L ⧸ I n) := by
        refine (LieIdeal.map_le_iff_le_comap).2 ?_ |>.trans (killingCompl_top_le_radical k (L ⧸ I n))
        intro x hx
        exact (hmem n x).1 hx
      have hDa : derivedSeriesOfIdeal k (L ⧸ I n) a
          ((I (n + 1)).map (qh (I n))) = ⊥ :=
        eq_bot_iff.2 ((derivedSeriesOfIdeal_mono hmapJ a).trans ha'.le)
      have hle : derivedSeriesOfIdeal k L a (I (n + 1)) ≤ I n := by
        intro x hx
        have h1 := dmap_le (qh (I n)) (I (n + 1)) a (LieIdeal.mem_map hx)
        rw [hDa] at h1
        exact (hzero _ x).1 ((LieSubmodule.mem_bot _).1 h1)
      refine ⟨b + a, ?_⟩
      rw [derivedSeriesOfIdeal_add]
      exact eq_bot_iff.2 ((derivedSeriesOfIdeal_mono hle b).trans hb.le)
  have hle_rad : ∀ n, I n ≤ radical k L := by
    intro n
    obtain ⟨b, hb⟩ := hsolv n
    exact (LieIdeal.solvable_iff_le_radical k L _).1
      (LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ b).2 hb))
  haveI := hfin (I N)
  have hkill : LieIdeal.killingCompl k (L ⧸ I N) ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hsurj (I N) y
    have hx : x ∈ I (N + 1) := (hmem N x).2 hy
    rw [← hN' (N + 1) (by omega)] at hx
    exact (LieSubmodule.mem_bot _).2 ((hzero _ x).2 hx)
  haveI : IsKilling k (L ⧸ I N) := ⟨hkill⟩
  have hrad_le : radical k L ≤ I N := by
    have hradQ : radical k (L ⧸ I N) = ⊥ := HasTrivialRadical.radical_eq_bot
    obtain ⟨a, ha⟩ := LieAlgebra.IsSolvable.solvable (R := k) (L := ↥(radical k L))
    have ha' := (LieIdeal.derivedSeries_eq_bot_iff (radical k L) a).1 ha
    have hD : derivedSeriesOfIdeal k (L ⧸ I N) a
        ((radical k L).map (qh (I N))) = ⊥ := by
      rw [← dmap_eq (qh (I N)) (hsurj _), ha']
      exact (LieIdeal.map_eq_bot_iff).2 bot_le
    have hmap : (radical k L).map (qh (I N)) ≤ radical k (L ⧸ I N) :=
      (LieIdeal.solvable_iff_le_radical k (L ⧸ I N) _).1
        (LieAlgebra.IsSolvable.mk ((LieIdeal.derivedSeries_eq_bot_iff _ a).2 hD))
    intro x hx
    have h1 := hmap (LieIdeal.mem_map hx)
    rw [hradQ] at h1
    exact (hzero _ x).1 ((LieSubmodule.mem_bot _).1 h1)
  refine ⟨N, fun n hn => ?_, inferInstance⟩
  refine le_antisymm (hle_rad n) ?_
  rw [← hN' n hn]
  exact hrad_le
