import OMAStatements.S_mo_409690_c3
import Mathlib

/-! A homomorphism from a group of exponent `n` to `ℚ/ℤ` has finite image, so for both topologies
on `ℚ/ℤ` continuity means that all fibres are open. If `χ` vanishes on `ker f`, the finiteness
hypothesis gives an open subgroup `W` of the restricted product that meets the image of `f` only
in `0`; then `χ` factors through the image in the quotient by `W` and extends to that quotient
because `ℚ/ℤ` is injective. The last part is the first isomorphism theorem. -/

namespace RR2M409690

open scoped RestrictedProduct

abbrev QZ := AddCircle (1 : ℚ)

theorem t1QZ : T1Space QZ := by
  have e : ((AddSubgroup.zmultiples (1 : ℚ)) : Set ℚ) = Set.range (fun k : ℤ => (k : ℚ)) := by
    ext x
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp⟩
  haveI : IsClosed ((AddSubgroup.zmultiples (1 : ℚ)) : Set ℚ) := by
    rw [e]
    exact Int.isClosedEmbedding_coe_rat.isClosed_range
  haveI : T3Space (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := inferInstance
  exact (inferInstance : T1Space (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))

theorem disc_iff {P : Type} [AddCommGroup P] [Module ℤ P] [TopologicalSpace P] (n : ℕ)
    (hn : 0 < n) (hP : ∀ y : P, n • y = 0) (ψ : P →ₗ[ℤ] QZ) :
    @Continuous P QZ _ ⊥ ψ ↔ Continuous ψ := by
  constructor
  · intro h
    exact continuous_le_rng bot_le h
  · intro h
    refine (@continuous_def P QZ _ ⊥ _).2 fun s _ => ?_
    haveI := t1QZ
    haveI : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
    have hT : {u : QZ | n • u = 0}.Finite := AddCircle.finite_torsion (1 : ℚ) hn
    have hc : IsOpen ({u : QZ | n • u = 0} \ s)ᶜ :=
      (hT.subset (fun _ h => h.1)).isClosed.isOpen_compl
    have e : ψ ⁻¹' s = ψ ⁻¹' ({u : QZ | n • u = 0} \ s)ᶜ := by
      ext y
      have ht : n • ψ y = 0 := by rw [← map_nsmul, hP, map_zero]
      constructor
      · intro hy h'
        exact h'.2 hy
      · intro hy
        by_contra hns
        exact hy ⟨ht, hns⟩
    rw [e]
    exact hc.preimage h

theorem ext_char {P H : Type} [AddCommGroup P] [mP : Module ℤ P] [AddCommGroup H]
    (f : H →ₗ[ℤ] P) (W : AddSubgroup P) (hW : ∀ x, f x ∈ W → f x = 0) (χ : H →ₗ[ℤ] QZ)
    (hχ : ∀ x, f x = 0 → χ x = 0) :
    ∃ ψ : P →ₗ[ℤ] QZ, (∀ y ∈ W, ψ y = 0) ∧ ∀ x, ψ (f x) = χ x := by
  have hm : mP = @AddCommGroup.toIntModule P _ := Subsingleton.elim _ _
  subst hm
  let g : H →ₗ[ℤ] P ⧸ (AddSubgroup.toIntSubmodule W) :=
    (AddSubgroup.toIntSubmodule W).mkQ.comp f
  have hg : LinearMap.ker g ≤ LinearMap.ker χ := by
    intro x hx
    have h1 : (AddSubgroup.toIntSubmodule W).mkQ (f x) = 0 := LinearMap.mem_ker.1 hx
    have h2 : f x ∈ AddSubgroup.toIntSubmodule W :=
      (Submodule.Quotient.mk_eq_zero (AddSubgroup.toIntSubmodule W)).1 h1
    exact LinearMap.mem_ker.2 (hχ x (hW x h2))
  let j : (H ⧸ LinearMap.ker g) →ₗ[ℤ] P ⧸ (AddSubgroup.toIntSubmodule W) :=
    (LinearMap.ker g).liftQ g le_rfl
  have hj : Function.Injective j :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot (LinearMap.ker g) g le_rfl le_rfl)
  obtain ⟨c, hc⟩ := CharacterModule.dual_surjective_of_injective j hj
    ((LinearMap.ker g).liftQ χ hg).toAddMonoidHom
  refine ⟨(AddMonoidHom.toIntLinearMap (show (P ⧸ (AddSubgroup.toIntSubmodule W)) →+ QZ
    from c)).comp (AddSubgroup.toIntSubmodule W).mkQ, ?_, ?_⟩
  · intro y hy
    have h1 : (AddSubgroup.toIntSubmodule W).mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero (AddSubgroup.toIntSubmodule W)).2 hy
    rw [LinearMap.comp_apply, h1, map_zero]
  · intro x
    exact DFunLike.congr_fun hc (Submodule.Quotient.mk x)

theorem ext_sub {H : Type} [AddCommGroup H] (K : Submodule ℤ H) (χ : K →ₗ[ℤ] QZ) :
    ∃ ψ : H →ₗ[ℤ] QZ, ∀ x : K, ψ x = χ x := by
  obtain ⟨c, hc⟩ := CharacterModule.dual_surjective_of_injective K.subtype
    (Submodule.injective_subtype K) χ.toAddMonoidHom
  exact ⟨AddMonoidHom.toIntLinearMap (show H →+ QZ from c), fun x => DFunLike.congr_fun hc x⟩

theorem first_iso {X Y D : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup D]
    (r : X →ₗ[ℤ] Y) (hr : Function.Surjective r) (g : X →ₗ[ℤ] D) (hg : Function.Surjective g)
    (h : ∀ x, g x = 0 ↔ r x = 0) : ∃ e : D ≃ₗ[ℤ] Y, ∀ x, e (g x) = r x := by
  have h1 : LinearMap.ker g ≤ LinearMap.ker r := fun x hx =>
    LinearMap.mem_ker.2 ((h x).1 (LinearMap.mem_ker.1 hx))
  have hs : ∀ d, g (Function.surjInv hg d) = d := Function.surjInv_eq hg
  have key : ∀ x y, g x = g y → r x = r y := by
    intro x y hxy
    have h2 : g (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h3 := (h _).1 h2
    rwa [map_sub, sub_eq_zero] at h3
  let E : D →ₗ[ℤ] Y :=
    { toFun := fun d => r (Function.surjInv hg d)
      map_add' := fun a b => by
        rw [← map_add]
        exact key _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun a b => by
        rw [RingHom.id_apply, ← map_smul]
        exact key _ _ (by rw [map_smul, hs, hs]) }
  have hE : ∀ x, E (g x) = r x := fun x => key _ _ (hs (g x))
  have hb : Function.Bijective E := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hg a
      obtain ⟨y, rfl⟩ := hg b
      rw [hE, hE] at hab
      have h2 : r (x - y) = 0 := by rw [map_sub, hab, sub_self]
      have h3 := (h _).2 h2
      rwa [map_sub, sub_eq_zero] at h3
    · intro y
      obtain ⟨x, rfl⟩ := hr y
      exact ⟨g x, hE x⟩
  exact ⟨LinearEquiv.ofBijective E hb, hE⟩

section product

variable {I : Type} {L : I → Type} [∀ i, AddCommGroup (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, DiscreteTopology (L i)] (U : ∀ i, AddSubgroup (L i))

theorem nbhd (F : Finset I) (x : Πʳ i, [L i, U i]) :
    ∃ N : Set (Πʳ i, [L i, U i]), IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, (∀ i, y i - x i ∈ U i) ∧ ∀ i ∈ F, y i - x i = 0 := by
  classical
  have hB : {i | ¬ (x.1 i ∈ (U i : Set (L i)))}.Finite := Filter.eventually_cofinite.1 x.2
  have o1 : IsOpen {y : Πʳ i, [L i, U i] |
      ∀ i, x.1 i ∈ (U i : Set (L i)) → y.1 i ∈ (U i : Set (L i))} :=
    RestrictedProduct.isOpen_forall_imp_mem (fun i => isOpen_discrete _)
  have o2 : ∀ i, IsOpen {y : Πʳ i, [L i, U i] | y i = x i} := fun i =>
    (isOpen_discrete ({x i} : Set (L i))).preimage (RestrictedProduct.continuous_eval i)
  refine ⟨_, o1.inter (isOpen_biInter_finset (s := hB.toFinset ∪ F) fun i _ => o2 i),
    ⟨fun i h => h, Set.mem_iInter₂.2 fun i _ => rfl⟩, ?_⟩
  rintro y ⟨h1, h2⟩
  have h3 : ∀ i, i ∈ hB.toFinset ∪ F → y i = x i := fun i hi => Set.mem_iInter₂.1 h2 i hi
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases h : x.1 i ∈ (U i : Set (L i))
    · exact (U i).sub_mem (h1 i h) h
    · rw [h3 i (Finset.mem_union_left _ (hB.mem_toFinset.2 h)), sub_self]
      exact (U i).zero_mem
  · rw [h3 i (Finset.mem_union_right _ hi), sub_self]

/-- The elements of the product of the `U i` that vanish at the places of `F`. -/
def W (F : Finset I) : AddSubgroup (Πʳ i, [L i, U i]) where
  carrier := {y | (∀ i, y i ∈ U i) ∧ ∀ i ∈ F, y i = 0}
  zero_mem' := ⟨fun i => (U i).zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun i => (U i).add_mem (ha.1 i) (hb.1 i), fun i hi => by
    show a i + b i = 0
    rw [ha.2 i hi, hb.2 i hi, add_zero]⟩
  neg_mem' := fun {a} ha => ⟨fun i => (U i).neg_mem (ha.1 i), fun i hi => by
    show -(a i) = 0
    rw [ha.2 i hi, neg_zero]⟩

theorem disc_of_W [Module ℤ (Πʳ i, [L i, U i])] (F : Finset I)
    (ψ : (Πʳ i, [L i, U i]) →ₗ[ℤ] QZ) (h : ∀ y ∈ W U F, ψ y = 0) :
    @Continuous (Πʳ i, [L i, U i]) QZ _ ⊥ ψ := by
  refine (@continuous_def (Πʳ i, [L i, U i]) QZ _ ⊥ _).2 fun s _ =>
    isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨N, hN, hxN, hy⟩ := nbhd U F x
  refine ⟨N, fun y hyN => ?_, hN, hxN⟩
  have h1 : ψ (y - x) = 0 := h _ ⟨fun i => (hy y hyN).1 i, fun i hi => (hy y hyN).2 i hi⟩
  rw [map_sub, sub_eq_zero] at h1
  show ψ y ∈ s
  rw [h1]
  exact hx

theorem exists_F {H : Type} (f : H → Πʳ i, [L i, U i])
    (hf : {x : H | ∀ i, f x i ∈ U i}.Finite) :
    ∃ F : Finset I, ∀ x, f x ∈ W U F → f x = 0 := by
  classical
  have h : ∀ x, ∃ G : Finset I, (∀ i ∈ G, f x i = 0) → f x = 0 := by
    intro x
    by_cases hx : f x = 0
    · exact ⟨∅, fun _ => hx⟩
    · have h1 : ∃ i, f x i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (DFunLike.ext _ _ hc)
      obtain ⟨i, hi⟩ := h1
      exact ⟨{i}, fun h2 => absurd (h2 i (Finset.mem_singleton_self i)) hi⟩
  choose G hG using h
  refine ⟨hf.toFinset.biUnion G, fun x hx => hG x fun i hi => hx.2 i ?_⟩
  exact Finset.mem_biUnion.2 ⟨x, hf.mem_toFinset.2 hx.1, hi⟩

theorem torsion (n : ℕ) (hL : ∀ i (x : L i), n • x = 0) (y : Πʳ i, [L i, U i]) :
    n • y = 0 := by
  refine DFunLike.ext _ _ fun i => ?_
  let ev : (Πʳ i, [L i, U i]) →+ L i :=
    { toFun := fun y => y i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : ev (n • y) = n • ev y := map_nsmul ev n y
  exact h.trans (hL i _)

end product

end RR2M409690

theorem OMA.solution : type_of% @OMA.S_mo_409690_c3.main := by
  intro I H _ L _ _ _ _ U f hf n hn hL r Disc
  have h2 : ∀ χ : H →ₗ[ℤ] AddCircle (1 : ℚ), r χ = 0 ↔
      ∃ ψ : OMA.S_mo_409690_c3.LocalProduct L U →ₗ[ℤ] AddCircle (1 : ℚ),
        Disc ψ ∧ ψ.comp f = χ := by
    intro χ
    constructor
    · intro h
      obtain ⟨F, hF⟩ := RR2M409690.exists_F U f hf
      obtain ⟨ψ, h3, h4⟩ := RR2M409690.ext_char f (RR2M409690.W U F) hF χ
        (fun x hx => LinearMap.congr_fun h ⟨x, LinearMap.mem_ker.2 hx⟩)
      exact ⟨ψ, RR2M409690.disc_of_W U F ψ h3, LinearMap.ext h4⟩
    · rintro ⟨ψ, _, rfl⟩
      refine LinearMap.ext fun x => ?_
      show ψ (f x.1) = 0
      rw [LinearMap.mem_ker.1 x.2, map_zero]
  have h3 : Function.Surjective r := by
    intro χ
    obtain ⟨ψ, hψ⟩ := RR2M409690.ext_sub (LinearMap.ker f) χ
    exact ⟨ψ, LinearMap.ext hψ⟩
  refine ⟨fun ψ => RR2M409690.disc_iff n hn (RR2M409690.torsion U n hL) ψ, h2, h3, ?_⟩
  intro D _ g hg hk
  exact RR2M409690.first_iso r h3 g hg fun χ => (hk χ).trans (h2 χ).symm
