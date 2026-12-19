import OMAStatements.S_mo_426576

namespace OMA.S_mo_426576.D233M

open OMA.S_mo_426576 Polynomial

noncomputable section

variable {k : Type*} [Field k]

variable (k) in
def tX : RatFunc k := RatFunc.X

theorem tX_ne : (tX k) ≠ 0 := RatFunc.X_ne_zero

theorem tX_tr : Transcendental k (tX k) := RatFunc.transcendental_X

theorem tXinv_tr : Transcendental k (tX k)⁻¹ := by
  intro h
  exact tX_tr ((IsAlgebraic.inv_iff).mp h)

theorem top_X : IntermediateField.adjoin k {(tX k)} = ⊤ := RatFunc.adjoin_X

theorem top_Xinv : IntermediateField.adjoin k {(tX k)⁻¹} = ⊤ := by
  rw [eq_top_iff, ← top_X]
  apply IntermediateField.adjoin_le_iff.mpr
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  have h := inv_mem (IntermediateField.mem_adjoin_simple_self k (tX k)⁻¹)
  rwa [inv_inv] at h

theorem chart (x : (RatFunc k)) (hx : Transcendental k x) (htop : IntermediateField.adjoin k {x} = ⊤) :
    IsChart (Algebra.adjoin k {x}) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Subalgebra.fg_adjoin_finset (R := k) ({x} : Finset (RatFunc k))
    rw [Finset.coe_singleton] at h
    exact (Subalgebra.fg_iff_finiteType _).mp h
  · have hinj : Function.Injective (Polynomial.aeval x : k[X] →ₐ[k] (RatFunc k)) :=
      transcendental_iff_injective.mp hx
    let e1 : k[X] ≃ₐ[k] (Polynomial.aeval x : k[X] →ₐ[k] (RatFunc k)).range := AlgEquiv.ofInjective _ hinj
    let e2 : (Polynomial.aeval x : k[X] →ₐ[k] (RatFunc k)).range ≃ₐ[k] Algebra.adjoin k {x} :=
      Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x).symm
    exact IsIntegrallyClosed.of_equiv (e1.trans e2).toRingEquiv
  · rw [eq_top_iff, ← htop]
    apply IntermediateField.adjoin.mono
    rw [Set.singleton_subset_iff]
    exact Algebra.self_mem_adjoin_singleton k x

variable (k) in
def SA : Subalgebra k (RatFunc k) := Algebra.adjoin k {tX k}
variable (k) in
def SB : Subalgebra k (RatFunc k) := Algebra.adjoin k {(tX k)⁻¹}

theorem cover : IsCover (SA k) (SB k) := by
  refine ⟨chart (tX k) tX_tr top_X, chart (tX k)⁻¹ tXinv_tr top_Xinv, fun V hV => ?_⟩
  rcases hV (tX k) with h | h
  · left
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)
  · right
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr h)

variable (k) in
def Ssum : Submodule k (RatFunc k) := (SA k).toSubmodule ⊔ (SB k).toSubmodule

theorem memA (p : k[X]) : Polynomial.aeval (tX k) p ∈ (SA k) := by
  show Polynomial.aeval (tX k) p ∈ Algebra.adjoin k {(tX k)}
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem memB (p : k[X]) : Polynomial.aeval (tX k)⁻¹ p ∈ (SB k) := by
  show Polynomial.aeval (tX k)⁻¹ p ∈ Algebra.adjoin k {(tX k)⁻¹}
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem repA {a : (RatFunc k)} (ha : a ∈ (SA k)) : ∃ p : k[X], Polynomial.aeval (tX k) p = a := by
  have h : a ∈ Algebra.adjoin k {(tX k)} := ha
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

theorem repB {b : (RatFunc k)} (hb : b ∈ (SB k)) : ∃ p : k[X], Polynomial.aeval (tX k)⁻¹ p = b := by
  have h : b ∈ Algebra.adjoin k {(tX k)⁻¹} := hb
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

theorem inA {a : (RatFunc k)} (ha : a ∈ (SA k)) : a ∈ (Ssum k) := Submodule.mem_sup_left ha
theorem inB {b : (RatFunc k)} (hb : b ∈ (SB k)) : b ∈ (Ssum k) := Submodule.mem_sup_right hb

/-- Peel off the constant term: aeval y p = c + y * aeval y (divX p). -/
theorem peel (y : (RatFunc k)) (p : k[X]) :
    Polynomial.aeval y p = algebraMap k (RatFunc k) (p.coeff 0) + y * Polynomial.aeval y (Polynomial.divX p) := by
  conv_lhs => rw [← Polynomial.X_mul_divX_add p]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  ring

theorem mulX {z : (RatFunc k)} (hz : z ∈ (Ssum k)) : (tX k) * z ∈ (Ssum k) := by
  have hz' : z ∈ (SA k).toSubmodule ⊔ (SB k).toSubmodule := hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz'
  rw [mul_add]
  refine (Ssum k).add_mem (inA ((SA k).mul_mem (Algebra.self_mem_adjoin_singleton k (tX k)) ha)) ?_
  obtain ⟨p, rfl⟩ := repB hb
  rw [peel (tX k)⁻¹ p, mul_add, ← mul_assoc, mul_inv_cancel₀ tX_ne, one_mul]
  refine (Ssum k).add_mem (inA ?_) (inB (memB _))
  rw [mul_comm, ← Algebra.smul_def]
  exact (SA k).smul_mem (Algebra.self_mem_adjoin_singleton k (tX k)) _

theorem mulXinv {z : (RatFunc k)} (hz : z ∈ (Ssum k)) : (tX k)⁻¹ * z ∈ (Ssum k) := by
  have hz' : z ∈ (SA k).toSubmodule ⊔ (SB k).toSubmodule := hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz'
  rw [mul_add]
  refine (Ssum k).add_mem ?_ (inB ((SB k).mul_mem (Algebra.self_mem_adjoin_singleton k (tX k)⁻¹) hb))
  obtain ⟨p, rfl⟩ := repA ha
  rw [peel (tX k) p, mul_add, ← mul_assoc, inv_mul_cancel₀ tX_ne, one_mul]
  refine (Ssum k).add_mem (inB ?_) (inA (memA _))
  rw [mul_comm, ← Algebra.smul_def]
  exact (SB k).smul_mem (Algebra.self_mem_adjoin_singleton k (tX k)⁻¹) _

theorem polymul (p : k[X]) : ∀ z ∈ (Ssum k), Polynomial.aeval (tX k) p * z ∈ (Ssum k) := by
  induction p using Polynomial.induction_on with
  | C c =>
    intro z hz
    rw [Polynomial.aeval_C, ← Algebra.smul_def]
    exact (Ssum k).smul_mem c hz
  | add p q hp hq =>
    intro z hz
    rw [map_add, add_mul]
    exact (Ssum k).add_mem (hp z hz) (hq z hz)
  | monomial n c h =>
    intro z hz
    have e : Polynomial.aeval (tX k) (Polynomial.C c * Polynomial.X ^ (n + 1)) * z
        = (tX k) * (Polynomial.aeval (tX k) (Polynomial.C c * Polynomial.X ^ n) * z) := by
      simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      ring
    rw [e]
    exact mulX (h z hz)

theorem overlap_le : overlap (SA k) (SB k) ≤ (Ssum k) := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, b, rfl⟩
  obtain ⟨p, hp⟩ := repA a.2
  rw [← hp]
  exact polymul p _ (inB b.2)

theorem cg0 : coverGenus (SA k) (SB k) = 0 := by
  unfold coverGenus
  haveI : Subsingleton ((overlap (SA k) (SB k)) ⧸
      ((SA k).toSubmodule ⊔ (SB k).toSubmodule).comap (overlap (SA k) (SB k)).subtype) := by
    refine subsingleton_of_forall_eq 0 fun q => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    exact overlap_le x.2
  exact Module.finrank_zero_of_subsingleton

theorem genus0 : genus k (RatFunc k) = 0 := by
  unfold genus
  rw [Nat.sInf_eq_zero]
  exact Or.inl ⟨(SA k), (SB k), cover, cg0⟩

theorem curve [IsAlgClosed k] : IsCurveField k (RatFunc k) := by
  refine ⟨⟨(tX k), tX_tr, ?_⟩, fun x hx => ?_⟩
  · rw [top_X, IntermediateField.finrank_top]
    exact Nat.one_pos
  · have hi : IsIntegral k x := hx.isIntegral
    have hd : (minpoly k x).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible (k := k) (minpoly.irreducible hi)
    exact minpoly.mem_range_of_degree_eq_one (A := k) (x := x) hd

theorem range_id : (AlgHom.id k (RatFunc k)).fieldRange = ⊤ :=
  eq_top_iff.mpr fun x _ => AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩

theorem deg1 : degree (AlgHom.id k (RatFunc k)) = 1 := by
  unfold degree
  rw [range_id, IntermediateField.finrank_top]

end

end OMA.S_mo_426576.D233M

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426576.main) := by
  intro h
  open OMA.S_mo_426576.D233M in
  obtain ⟨B, -, hB, -, -⟩ := h (AlgebraicClosure (ULift ℚ))
    (RatFunc (AlgebraicClosure (ULift ℚ))) (RatFunc (AlgebraicClosure (ULift ℚ)))
    (RatFunc (AlgebraicClosure (ULift ℚ))) (RatFunc (AlgebraicClosure (ULift ℚ)))
    curve curve curve curve
    (AlgHom.id _ _) (AlgHom.id _ _) (AlgHom.id _ _)
    (by rw [deg1]; exact Nat.one_pos) (by rw [deg1]; exact Nat.one_pos)
    (by rw [deg1]; exact Nat.one_pos)
    (by rw [range_id]; exact top_sup_eq _) (by rw [range_id]; exact top_sup_eq _)
    (by rw [range_id]; exact top_sup_eq _)
  rw [OMA.S_mo_426576.D233M.deg1, OMA.S_mo_426576.D233M.genus0] at hB
  simp [OMA.S_mo_426576.pairBound] at hB
