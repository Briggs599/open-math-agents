import OMAStatements.S_mo_95911
import Mathlib

namespace OMA.mo_95911_proof

open OMA.S_mo_95911

lemma milnor_ext {G : Type} [Group G] {x y : MilnorBG G} (hw : x.weight = y.weight)
    (hr : x.ratio = y.ratio) : x = y := by
  cases x
  cases y
  cases hw
  cases hr
  rfl

lemma isOpen_weightSet {G : Type} [Group G] [TopologicalSpace G] (i : ℕ) {U : Set ℝ}
    (hU : IsOpen U) : IsOpen (MilnorBG.weightSet (G := G) i U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨i, U, hU, rfl⟩)

lemma isOpen_ratioSet {G : Type} [Group G] [TopologicalSpace G] (i j : ℕ) {U : Set G}
    (hU : IsOpen U) : IsOpen (MilnorBG.ratioSet i j U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨i, j, U, hU, rfl⟩)

lemma continuous_milnorMap {G K : Type} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] (f : G →* K) (hf : Continuous f) : Continuous (MilnorBG.map f) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro s (⟨i, U, hU, rfl⟩ | ⟨i, j, U, hU, rfl⟩)
  · exact isOpen_weightSet i hU
  · exact isOpen_ratioSet i j (hU.preimage hf)

end OMA.mo_95911_proof

open OMA.S_mo_95911 OMA.mo_95911_proof in
theorem OMA.solution : type_of% @OMA.S_mo_95911.main := by
  intro I _ _ H _ _ _ _ directed bond _ _
  obtain ⟨i0⟩ := ‹Nonempty I›
  have hprop : ∀ (y : SpaceLimit bond) (i j : I) (h : i ≤ j),
      (y.val j).map (bond i j h) = y.val i := fun y => y.prop
  have hw : ∀ (y : SpaceLimit bond) (i j : I), (y.val i).weight = (y.val j).weight := by
    intro y i j
    obtain ⟨k, hik, hjk⟩ := directed i j
    have h1 : (y.val k).weight = (y.val i).weight := congrArg MilnorBG.weight (hprop y i k hik)
    have h2 : (y.val k).weight = (y.val j).weight := congrArg MilnorBG.weight (hprop y j k hjk)
    rw [← h1, ← h2]
  have hmem : ∀ g : groupLimit bond, ∀ (i j : I) (h : i ≤ j), bond i j h (g.val j) = g.val i :=
    fun g => g.prop
  have hcoord : ∀ i : I, Continuous (fun y : SpaceLimit bond => y.val i) :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  let rat : SpaceLimit bond → ℕ → ℕ → groupLimit bond := fun y a b =>
    ⟨fun i => (y.val i).ratio a b, fun i j h =>
      congrFun (congrFun (congrArg MilnorBG.ratio (hprop y i j h)) a) b⟩
  let ψ : SpaceLimit bond → MilnorBG (groupLimit bond) := fun y =>
    { weight := (y.val i0).weight
      nonneg := (y.val i0).nonneg
      finite_support := (y.val i0).finite_support
      total := (y.val i0).total
      ratio := rat y
      inactive := fun a b hab => Subtype.ext (funext fun i => by
        show (y.val i).ratio a b = 1
        apply (y.val i).inactive
        rw [hw y i i0]
        exact hab)
      cocycle := fun a b c ha hb hc => Subtype.ext (funext fun i => by
        show (y.val i).ratio a b * (y.val i).ratio b c = (y.val i).ratio a c
        exact (y.val i).cocycle a b c (by rw [hw y i i0]; exact ha)
          (by rw [hw y i i0]; exact hb) (by rw [hw y i i0]; exact hc)) }
  let φ : MilnorBG (groupLimit bond) → SpaceLimit bond := fun x =>
    ⟨fun i => x.map (limitProj bond i), fun i j h =>
      milnor_ext rfl (funext fun a => funext fun b => hmem (x.ratio a b) i j h)⟩
  have hproj : ∀ i : I, Continuous (limitProj bond i) :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have hφ : Continuous φ :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_milnorMap _ (hproj i)) _
  have hψ : Continuous ψ := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro s (⟨a, U, hU, rfl⟩ | ⟨a, b, U, hU, rfl⟩)
    · exact (isOpen_weightSet a hU).preimage (hcoord i0)
    · rw [isOpen_iff_forall_mem_open]
      intro y hy
      obtain ⟨hpos, hyU⟩ := hy
      obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
      have hyV : (rat y a b).val ∈ V := by
        rw [← hVU] at hyU
        exact hyU
      obtain ⟨F, u, hu, hFu⟩ := isOpen_pi_iff.mp hV _ hyV
      refine ⟨(fun y' : SpaceLimit bond => y'.val i0) ⁻¹'
          (MilnorBG.weightSet a (Set.Ioi 0) ∩ MilnorBG.weightSet b (Set.Ioi 0)) ∩
          ⋂ i ∈ F, (fun y' : SpaceLimit bond => y'.val i) ⁻¹' MilnorBG.ratioSet a b (u i),
        ?_, ?_, ?_⟩
      · rintro y' ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rw [← hVU]
        apply hFu
        intro i hi
        exact (Set.mem_iInter₂.mp h3 i hi).2
      · refine IsOpen.inter ((((isOpen_weightSet a isOpen_Ioi).inter
          (isOpen_weightSet b isOpen_Ioi))).preimage (hcoord i0)) ?_
        exact isOpen_biInter_finset fun i hi =>
          (isOpen_ratioSet a b (hu i hi).1).preimage (hcoord i)
      · refine ⟨⟨hpos.1, hpos.2⟩, Set.mem_iInter₂.mpr fun i hi => ?_⟩
        refine ⟨⟨?_, ?_⟩, (hu i hi).2⟩
        · show 0 < (y.val i).weight a
          rw [hw y i i0]
          exact hpos.1
        · show 0 < (y.val i).weight b
          rw [hw y i i0]
          exact hpos.2
  refine ⟨{ toFun := φ, invFun := ψ, left_inv := ?_, right_inv := ?_, continuous_toFun := hφ, continuous_invFun := hψ }, fun x i => rfl⟩
  · intro x
    exact milnor_ext rfl (funext fun a => funext fun b => Subtype.ext rfl)
  · intro y
    exact Subtype.ext (funext fun i => milnor_ext (hw y i0 i) rfl)
