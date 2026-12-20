import OMAStatements.S_mo_473433

namespace OMA.mo_473433_proof

universe u

def Bad (M : Type*) [AddCommGroup M] : Prop :=
  ∃ x : M, x + x = 0 ∧ ∀ y : M, y + y ≠ x

theorem good_free (I : Type*) (y : I →₀ ZMod 4) (hy : y + y = 0) :
    ∃ z : I →₀ ZMod 4, z + z = y := by
  refine ⟨Finsupp.mapRange (fun a : ZMod 4 => if a = 2 then 1 else 0) (by decide) y, ?_⟩
  ext i
  have hi : y i + y i = 0 := by
    rw [← Finsupp.add_apply, hy, Finsupp.zero_apply]
  rw [Finsupp.add_apply, Finsupp.mapRange_apply]
  generalize y i = a at hi ⊢
  revert a
  decide

theorem bad_not_free {M : Type*} [AddCommGroup M] [Module (ZMod 4) M] (I : Type*)
    (e : (I →₀ ZMod 4) ≃ₗ[ZMod 4] M) : ¬ Bad M := by
  rintro ⟨x, hx, hnot⟩
  have h0 : e.symm x + e.symm x = 0 := by
    rw [← map_add, hx, map_zero]
  obtain ⟨z, hz⟩ := good_free I (e.symm x) h0
  apply hnot (e z)
  rw [← map_add, hz, LinearEquiv.apply_symm_apply]

theorem bad_ker {M : Type*} [AddCommGroup M] [Module (ZMod 4) M] (I : Type*)
    (d : (I →₀ ZMod 4) →ₗ[ZMod 4] M) (hd : Function.Surjective d) (hb : Bad M) :
    Bad (LinearMap.ker d) := by
  obtain ⟨x, hx, hnot⟩ := hb
  obtain ⟨y, hy⟩ := hd x
  have hmem : y + y ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker, map_add, hy, hx]
  refine ⟨⟨y + y, hmem⟩, ?_, ?_⟩
  · apply Subtype.ext
    show y + y + (y + y) = 0
    ext i
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.zero_apply]
    generalize y i = a
    revert a
    decide
  · intro k hk
    have hk' : (k : I →₀ ZMod 4) + k = y + y := congrArg Subtype.val hk
    have h0 : (y - k) + (y - k) = 0 := by
      rw [show (y - k) + (y - k) = (y + y) - ((k : I →₀ ZMod 4) + k) by abel, hk', sub_self]
    obtain ⟨z, hz⟩ := good_free I (y - k) h0
    apply hnot (d z)
    rw [← map_add, hz, map_sub, hy, LinearMap.mem_ker.1 k.2, sub_zero]

theorem no_res : ∀ (n : ℕ) (M : ModuleCat.{u} (ZMod 4)), Bad M →
    ¬ OMA.S_mo_473433.HasFreeResolution n M := by
  intro n
  induction n with
  | zero =>
    intro M hb h
    obtain ⟨I, ⟨e⟩⟩ := h
    exact bad_not_free I e hb
  | succ n ih =>
    intro M hb h
    obtain ⟨I, d, hd, hres⟩ := h
    exact ih (ModuleCat.of (ZMod 4) (LinearMap.ker d)) (bad_ker I d hd hb) hres

abbrev Q : Type := ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}

theorem finite_Q : Finite Q :=
  Finite.of_surjective _ Ideal.Quotient.mk_surjective

theorem bad_Q : Bad (ULift.{u} Q) := by
  have key : ∀ a c : ZMod 4, a + a - 1 ≠ 2 * c := by decide
  refine ⟨ULift.up (Ideal.Quotient.mk _ 1), ?_, ?_⟩
  · apply ULift.ext
    show Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) 1 +
      Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) 1 = 0
    rw [← map_add, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨1, by decide⟩
  · rintro ⟨q⟩ hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h1 : Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) a +
        Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) a =
        Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)}) 1 := congrArg ULift.down hq
    rw [← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact key a c hc

end OMA.mo_473433_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := by
  intro h
  haveI : Finite OMA.mo_473433_proof.Q := OMA.mo_473433_proof.finite_Q
  obtain ⟨n, hn⟩ := h (ModuleCat.of (ZMod 4) (ULift OMA.mo_473433_proof.Q))
    (Finite.of_equiv _ Equiv.ulift.symm)
  exact OMA.mo_473433_proof.no_res n _ OMA.mo_473433_proof.bad_Q hn
