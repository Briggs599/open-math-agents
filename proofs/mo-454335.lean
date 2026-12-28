import OMAStatements.S_mo_454335
import Mathlib

namespace LV31mo454335

open scoped ENNReal

/-- `ℓ∞(S)` is injective: coordinatewise Hahn–Banach extension of a bounded operator. -/
theorem inj_ext {𝕜 : Type} [RCLike 𝕜] {S : Type*} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] (p : Submodule 𝕜 V) (φ : p →L[𝕜] lp (fun _ : S => 𝕜) ∞) :
    ∃ ψ : V →L[𝕜] lp (fun _ : S => 𝕜) ∞, ∀ x : p, ψ x = φ x := by
  have hcoord : ∀ s : S, ∃ g : StrongDual 𝕜 V, (∀ x : p, g x = φ x s) ∧ ‖g‖ ≤ ‖φ‖ := by
    intro s
    let φs : StrongDual 𝕜 p := LinearMap.mkContinuous
      { toFun := fun x => φ x s
        map_add' := fun x y => by
          first
          | (rw [map_add, lp.coeFn_add]; rfl)
          | (rw [map_add, lp.coeFn_add])
          | simp
        map_smul' := fun c x => by
          first
          | (rw [map_smul, lp.coeFn_smul]; rfl)
          | (rw [map_smul, lp.coeFn_smul])
          | simp } ‖φ‖ (fun x => by
          calc ‖φ x s‖ ≤ ‖φ x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
            _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x)
    obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq p φs
    refine ⟨g, fun x => (hg x).trans rfl, ?_⟩
    rw [hgn]
    exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _
  choose g hg hgn using hcoord
  have hb : ∀ x : V, ∀ s, ‖g s x‖ ≤ ‖φ‖ * ‖x‖ := fun x s =>
    ((g s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hgn s) (norm_nonneg x))
  let L : V →ₗ[𝕜] lp (fun _ : S => 𝕜) ∞ :=
    { toFun := fun x => ⟨fun s => g s x, memℓp_infty ⟨‖φ‖ * ‖x‖, by
        rintro _ ⟨s, rfl⟩
        exact hb x s⟩⟩
      map_add' := fun x y => lp.ext (funext fun s => by
        first
        | exact map_add (g s) x y
        | (rw [lp.coeFn_add]; exact map_add (g s) x y))
      map_smul' := fun c x => lp.ext (funext fun s => by
        first
        | exact map_smul (g s) c x
        | (rw [lp.coeFn_smul]; exact map_smul (g s) c x)) }
  refine ⟨L.mkContinuous ‖φ‖ (fun x => lp.norm_le_of_forall_le (f := L x) (by positivity) (fun s => hb x s)),
    fun x => ?_⟩
  apply lp.ext
  funext s
  exact hg s x


variable {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem canon : Nonempty (X →ₗᵢ[𝕜] OMA.S_mo_454335.Ambient 𝕜 X) := by
  have hbd : ∀ x : X, ∀ f : {f : StrongDual 𝕜 X // ‖f‖ ≤ 1}, ‖f.1 x‖ ≤ ‖x‖ := fun x f =>
    (f.1.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) f.2)
  let ι : X →ₗ[𝕜] OMA.S_mo_454335.Ambient 𝕜 X :=
    { toFun := fun x => ⟨fun f => f.1 x, memℓp_infty ⟨‖x‖, by
        rintro _ ⟨f, rfl⟩
        exact hbd x f⟩⟩
      map_add' := fun x y => lp.ext (funext fun f => by
        first
        | exact map_add f.1 x y
        | (rw [lp.coeFn_add]; exact map_add f.1 x y))
      map_smul' := fun c x => lp.ext (funext fun f => by
        first
        | exact map_smul f.1 c x
        | (rw [lp.coeFn_smul]; exact map_smul f.1 c x)) }
  refine ⟨⟨ι, fun x => ?_⟩⟩
  apply le_antisymm (lp.norm_le_of_forall_le (f := ι x) (norm_nonneg x) (fun f => hbd x f))
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' 𝕜 x
  calc ‖x‖ = ‖g x‖ := by
        rw [hgx]
        first
        | simp
        | rw [RCLike.norm_ofReal, abs_norm]
    _ ≤ ‖ι x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (ι x) ⟨g, hg1⟩

theorem eqv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (j : X →ₗᵢ[𝕜] E) (x : X) :
    j.equivRange.symm ⟨j x, LinearMap.mem_range_self j.toLinearMap x⟩ = x := by
  apply j.equivRange.injective
  rw [j.equivRange.apply_symm_apply]
  first
  | exact Subtype.ext (LinearIsometry.equivRange_apply_coe j x).symm
  | exact Subtype.ext rfl
  | (ext; simp)

theorem eqv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (j : X →ₗᵢ[𝕜] E)
    (z : LinearMap.range j.toLinearMap) : j (j.equivRange.symm z) = z := by
  have h := congrArg Subtype.val (j.equivRange.apply_symm_apply z)
  first
  | exact h
  | (rw [LinearIsometry.equivRange_apply_coe] at h; exact h)

theorem fwd [CompleteSpace X] (j : X →ₗᵢ[𝕜] OMA.S_mo_454335.Ambient 𝕜 X) :
    OMA.S_mo_454335.Extensible 𝕜 X → OMA.S_mo_454335.Splitting j := by
  let R : Submodule 𝕜 (OMA.S_mo_454335.Ambient 𝕜 X) := LinearMap.range j.toLinearMap
  let e := j.equivRange
  have hE1 : ∀ x : X, e.symm ⟨j x, LinearMap.mem_range_self j.toLinearMap x⟩ = x := eqv1 j
  have hE2 : ∀ z : R, j (e.symm z) = z := eqv2 j
  intro hext T
  let A : Submodule 𝕜 X := Submodule.comap (T.toLinearMap ∘ₗ j.toLinearMap) R
  have hRc : IsClosed (R : Set (OMA.S_mo_454335.Ambient 𝕜 X)) := by
    have hR : (R : Set (OMA.S_mo_454335.Ambient 𝕜 X)) = Set.range j := by
      first
      | exact LinearMap.range_coe _
      | rfl
      | (ext z; simp [R])
    rw [hR]
    exact j.isometry.isClosedEmbedding.isClosed_range
  have hAc : IsClosed (A : Set X) := IsClosed.preimage (T.continuous.comp j.continuous) hRc
  let K : A →L[𝕜] R :=
    (T.comp (j.toContinuousLinearMap.comp A.subtypeL)).codRestrict R (fun a => a.2)
  let hA : A →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap.comp K
  obtain ⟨f, hf⟩ := hext A hAc hA
  let φ : R →L[𝕜] OMA.S_mo_454335.Ambient 𝕜 X :=
    j.toContinuousLinearMap.comp (f.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  obtain ⟨F, hF⟩ := inj_ext (S := {f : StrongDual 𝕜 X // ‖f‖ ≤ 1}) R φ
  have hFj : ∀ x, F (j x) = j (f x) := fun x =>
    (hF ⟨j x, LinearMap.mem_range_self j.toLinearMap x⟩).trans
      (congrArg (fun w => j (f w)) (hE1 x))
  refine ⟨F, T - F, by abel, fun x => ⟨f x, (hFj x).symm⟩, fun x y hxy => ?_⟩
  have h1 : T (j x) = j (f x + y) := by
    rw [map_add, ← hxy, ← hFj x, ContinuousLinearMap.sub_apply]
    abel
  have hxA : x ∈ A := Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨f x + y, h1.symm⟩)
  have h2 : f x = hA ⟨x, hxA⟩ := hf ⟨x, hxA⟩
  have h3 : j (f x) = T (j x) := by
    rw [h2]
    exact hE2 (K ⟨x, hxA⟩)
  have h4 : j y = 0 := by
    rw [← hxy, ContinuousLinearMap.sub_apply, ← h3, hFj x, sub_self]
  exact j.injective (h4.trans (map_zero j).symm)

theorem bwd (j : X →ₗᵢ[𝕜] OMA.S_mo_454335.Ambient 𝕜 X) :
    OMA.S_mo_454335.Splitting j → OMA.S_mo_454335.Extensible 𝕜 X := by
  let R : Submodule 𝕜 (OMA.S_mo_454335.Ambient 𝕜 X) := LinearMap.range j.toLinearMap
  let e := j.equivRange
  have hE1 : ∀ x : X, e.symm ⟨j x, LinearMap.mem_range_self j.toLinearMap x⟩ = x := eqv1 j
  have hE2 : ∀ z : R, j (e.symm z) = z := eqv2 j
  intro hsplit A _ h
  let φ₁ : A →L[𝕜] OMA.S_mo_454335.Ambient 𝕜 X := j.toContinuousLinearMap.comp h
  obtain ⟨ψ₁, hψ₁⟩ := inj_ext (S := {f : StrongDual 𝕜 X // ‖f‖ ≤ 1}) A φ₁
  let φ' : R →L[𝕜] OMA.S_mo_454335.Ambient 𝕜 X :=
    ψ₁.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨T, hT⟩ := inj_ext (S := {f : StrongDual 𝕜 X // ‖f‖ ≤ 1}) R φ'
  have hTj : ∀ x, T (j x) = ψ₁ x := fun x =>
    (hT ⟨j x, LinearMap.mem_range_self j.toLinearMap x⟩).trans (congrArg ψ₁ (hE1 x))
  obtain ⟨F, G, hTFG, hF, hG⟩ := hsplit T
  have hF' : ∀ x, (F.comp j.toContinuousLinearMap) x ∈ R := fun x => by
    obtain ⟨y, hy⟩ := hF x
    exact LinearMap.mem_range.2 ⟨y, hy⟩
  let K : X →L[𝕜] R := (F.comp j.toContinuousLinearMap).codRestrict R hF'
  refine ⟨e.symm.toLinearIsometry.toContinuousLinearMap.comp K, fun a => ?_⟩
  apply j.injective
  obtain ⟨y0, hy0⟩ := hF a
  have e1 : T (j a) = j (h a) := by
    rw [hTj]
    exact hψ₁ a
  have hGa : G (j a) = j (h a - y0) := by
    rw [map_sub, hy0, ← e1, hTFG, ContinuousLinearMap.add_apply]
    abel
  have hz := hG a (h a - y0) hGa
  have hy : y0 = h a := (sub_eq_zero.1 hz).symm
  have h5 : j (e.symm (K a)) = (K a : OMA.S_mo_454335.Ambient 𝕜 X) := hE2 (K a)
  refine h5.trans ?_
  show F (j a) = j (h a)
  rw [← hy0, hy]

end LV31mo454335

open LV31mo454335 in
theorem OMA.solution : type_of% @OMA.S_mo_454335.main := by
  intro 𝕜 _ X _ _ _
  exact ⟨canon, fun j => ⟨fwd j, bwd j⟩⟩
