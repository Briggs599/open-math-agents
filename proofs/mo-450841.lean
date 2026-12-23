import OMAStatements.S_mo_450841
import Mathlib

/-!
Proof of mo-450841.

Every class of closed one-forms contains forms which are nearly coclosed in mean square. This uses an
a priori estimate and the method of continuity, started from the flat Laplacian and trigonometric
polynomials, so no regularity theory is needed. The integrated Bochner formula makes the dual fields
nearly parallel, hence the curvature nearly kills them, and their Gram matrix is nearly constant and
uniformly positive. In the limit the curvature vanishes.
-/

open scoped ContDiff
open MeasureTheory Module Filter Topology

namespace OMA.mo_450841_proof

/-! ### Periodic functions and their mean -/

section torus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The torus in the coordinates of the lattice basis. -/
abbrev Tor (ι : Type) : Type := ι → AddCircle (1 : ℝ)

/-- Periodicity with respect to the lattice spanned by the basis. -/
def Per (b : Basis ι ℝ E) (f : E → F) : Prop :=
  ∀ (k : ι → ℤ) (x : E), f (x + ∑ i, (k i : ℝ) • b i) = f x

/-- The projection to the torus. -/
noncomputable def pr (b : Basis ι ℝ E) (x : E) : Tor ι := fun i => ((b.repr x i : ℝ) : AddCircle (1 : ℝ))

theorem pr_add (b : Basis ι ℝ E) (x y : E) : pr b (x + y) = pr b x + pr b y := by
  funext i
  show ((b.repr (x + y) i : ℝ) : AddCircle (1 : ℝ)) =
    ((b.repr x i : ℝ) : AddCircle (1 : ℝ)) + ((b.repr y i : ℝ) : AddCircle (1 : ℝ))
  rw [map_add, Finsupp.add_apply, AddCircle.coe_add]

theorem pr_quot (b : Basis ι ℝ E) : IsOpenQuotientMap (pr b) := by
  have h1 : IsOpenQuotientMap
      (Pi.map (fun (_ : ι) (y : ℝ) => (y : AddCircle (1 : ℝ)))) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact h1.comp b.equivFunL.toHomeomorph.isOpenQuotientMap

theorem pr_eq (b : Basis ι ℝ E) {x y : E} (h : pr b x = pr b y) :
    ∃ k : ι → ℤ, x = y + ∑ i, (k i : ℝ) • b i := by
  have h1 : ∀ i, ∃ m : ℤ, (m : ℝ) = b.repr x i - b.repr y i := by
    intro i
    have h2 : ((b.repr x i - b.repr y i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h i
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    exact ⟨m, by simpa using hm⟩
  choose k hk using h1
  refine ⟨k, ?_⟩
  have h3 : ∑ i, (k i : ℝ) • b i = x - y := by
    calc ∑ i, (k i : ℝ) • b i = ∑ i, (b.repr (x - y) i) • b i :=
          Finset.sum_congr rfl (fun i _ => by rw [hk, map_sub, Finsupp.sub_apply])
      _ = x - y := b.sum_repr _
  rw [h3]
  abel

/-- A set-theoretic section of the projection. -/
noncomputable def sc (b : Basis ι ℝ E) : Tor ι → E := Function.surjInv (pr_quot b).surjective

theorem pr_sc (b : Basis ι ℝ E) (t : Tor ι) : pr b (sc b t) = t :=
  Function.surjInv_eq (pr_quot b).surjective t

theorem Per.congr {b : Basis ι ℝ E} {f : E → F} (hf : Per b f) {x y : E} (h : pr b x = pr b y) :
    f x = f y := by
  obtain ⟨k, rfl⟩ := pr_eq b h
  exact hf k y

theorem Per.shift {b : Basis ι ℝ E} {f : E → F} (hf : Per b f) (t : Tor ι) (h : E) :
    f (sc b t + h) = f (sc b (pr b h + t)) := by
  apply hf.congr
  rw [pr_add, pr_sc, pr_sc, add_comm]

/-- Continuous periodic maps. -/
structure CP (b : Basis ι ℝ E) (f : E → F) : Prop where
  cont : Continuous f
  per : Per b f

/-- Smooth periodic maps. -/
structure SP (b : Basis ι ℝ E) (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  per : Per b f

variable {b : Basis ι ℝ E}

theorem SP.cp {f : E → F} (h : SP b f) : CP b f := ⟨h.smooth.continuous, h.per⟩

theorem CP.comp {f : E → F} (h : CP b f) {φ : F → G} (hφ : Continuous φ) :
    CP b (fun x => φ (f x)) :=
  ⟨hφ.comp h.cont, fun k x => congrArg φ (h.per k x)⟩

theorem CP.pair {f : E → F} {g : E → G} (hf : CP b f) (hg : CP b g) :
    CP b (fun x => (f x, g x)) :=
  ⟨hf.cont.prodMk hg.cont, fun k x => Prod.ext (hf.per k x) (hg.per k x)⟩

theorem CP.const (c : F) : CP b (fun _ => c) := ⟨continuous_const, fun _ _ => rfl⟩

theorem CP.add {f g : E → F} (hf : CP b f) (hg : CP b g) : CP b (fun x => f x + g x) :=
  (hf.pair hg).comp (φ := fun p : F × F => p.1 + p.2) (by fun_prop)

theorem CP.sub {f g : E → F} (hf : CP b f) (hg : CP b g) : CP b (fun x => f x - g x) :=
  (hf.pair hg).comp (φ := fun p : F × F => p.1 - p.2) (by fun_prop)

theorem CP.neg {f : E → F} (hf : CP b f) : CP b (fun x => -f x) := hf.comp continuous_neg

theorem CP.mul {f g : E → ℝ} (hf : CP b f) (hg : CP b g) : CP b (fun x => f x * g x) :=
  (hf.pair hg).comp (φ := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)

theorem CP.sq {f : E → ℝ} (hf : CP b f) : CP b (fun x => f x ^ 2) :=
  hf.comp (φ := fun t : ℝ => t ^ 2) (by fun_prop)

theorem CP.abs {f : E → ℝ} (hf : CP b f) : CP b (fun x => |f x|) := hf.comp continuous_abs

theorem CP.sum {κ : Type*} (S : Finset κ) {f : κ → E → F} (hf : ∀ i ∈ S, CP b (f i)) :
    CP b (fun x => ∑ i ∈ S, f i x) :=
  ⟨continuous_finset_sum _ fun i hi => (hf i hi).cont,
    fun k x => Finset.sum_congr rfl fun i hi => (hf i hi).per k x⟩

theorem SP.comp {f : E → F} (h : SP b f) {φ : F → G} (hφ : ContDiff ℝ ∞ φ) :
    SP b (fun x => φ (f x)) :=
  ⟨hφ.comp h.smooth, fun k x => congrArg φ (h.per k x)⟩

theorem SP.const (c : F) : SP b (fun _ => c) := ⟨contDiff_const, fun _ _ => rfl⟩

theorem SP.add {f g : E → F} (hf : SP b f) (hg : SP b g) : SP b (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, fun k x => congrArg₂ (· + ·) (hf.per k x) (hg.per k x)⟩

theorem SP.sub {f g : E → F} (hf : SP b f) (hg : SP b g) : SP b (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth, fun k x => congrArg₂ (· - ·) (hf.per k x) (hg.per k x)⟩

theorem SP.smul {f : E → ℝ} {g : E → F} (hf : SP b f) (hg : SP b g) : SP b (fun x => f x • g x) :=
  ⟨hf.smooth.smul hg.smooth, fun k x => congrArg₂ (· • ·) (hf.per k x) (hg.per k x)⟩

theorem SP.mul {f g : E → ℝ} (hf : SP b f) (hg : SP b g) : SP b (fun x => f x * g x) :=
  ⟨hf.smooth.mul hg.smooth, fun k x => congrArg₂ (· * ·) (hf.per k x) (hg.per k x)⟩

theorem SP.sum {κ : Type*} (S : Finset κ) {f : κ → E → F} (hf : ∀ i ∈ S, SP b (f i)) :
    SP b (fun x => ∑ i ∈ S, f i x) :=
  ⟨ContDiff.sum fun i hi => (hf i hi).smooth,
    fun k x => Finset.sum_congr rfl fun i hi => (hf i hi).per k x⟩

theorem SP.clm_apply {f : E → F →L[ℝ] G} {g : E → F} (hf : SP b f) (hg : SP b g) :
    SP b (fun x => f x (g x)) :=
  ⟨hf.smooth.clm_apply hg.smooth, fun k x => by rw [hf.per k x, hg.per k x]⟩

theorem SP.fderiv {f : E → F} (hf : SP b f) : SP b (fderiv ℝ f) := by
  refine ⟨hf.smooth.fderiv_right (by exact le_of_eq rfl), fun k x => ?_⟩
  have h : (fun y => f (y + ∑ i, (k i : ℝ) • b i)) = f := funext (hf.per k)
  rw [← fderiv_comp_add_right, h]

theorem SP.diff {f : E → F} (hf : SP b f) (x : E) : DifferentiableAt ℝ f x :=
  hf.smooth.contDiffAt.differentiableAt (by decide)

/-- The derivative in the direction `v`. -/
noncomputable def dv (v : E) (f : E → F) : E → F := fun x => fderiv ℝ f x v

theorem SP.dv {f : E → F} (hf : SP b f) (v : E) : SP b (dv v f) :=
  hf.fderiv.clm_apply (SP.const v)

theorem CP.lift {f : E → F} (hf : CP b f) : Continuous fun t => f (sc b t) := by
  refine ((pr_quot b).isQuotientMap.continuous_iff).2 ?_
  have h : ((fun t => f (sc b t)) ∘ pr b) = f := funext fun x => hf.per.congr (pr_sc b _)
  rw [h]
  exact hf.cont

theorem CP.bdd {f : E → F} (hf : CP b f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.lift.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h : f x = f (sc b (pr b x)) := hf.per.congr (pr_sc b _).symm
  rw [h]
  exact (hC _ (Set.mem_univ _)).trans (le_max_left _ _)

/-- The normalised Haar measure of the torus. -/
noncomputable def hm (ι : Type) [Fintype ι] : Measure (Tor ι) := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure (hm ι) :=
  ⟨by
    have h := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Tor ι)))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

instance : Measure.IsAddHaarMeasure (hm ι) := by
  unfold hm
  infer_instance

/-- The mean of a periodic function. -/
noncomputable def mn (b : Basis ι ℝ E) (f : E → ℝ) : ℝ := ∫ t, f (sc b t) ∂(hm ι)

theorem int_of_cont {H : Tor ι → ℝ} (h : Continuous H) : Integrable H (hm ι) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem CP.int {f : E → ℝ} (hf : CP b f) : Integrable (fun t => f (sc b t)) (hm ι) :=
  int_of_cont hf.lift

theorem mn_add {f g : E → ℝ} (hf : CP b f) (hg : CP b g) :
    mn b (fun x => f x + g x) = mn b f + mn b g := integral_add hf.int hg.int

theorem mn_sub {f g : E → ℝ} (hf : CP b f) (hg : CP b g) :
    mn b (fun x => f x - g x) = mn b f - mn b g := integral_sub hf.int hg.int

theorem mn_cm (c : ℝ) (f : E → ℝ) : mn b (fun x => c * f x) = c * mn b f :=
  integral_const_mul c _

theorem mn_const (c : ℝ) : mn b (fun _ => c) = c := by
  unfold mn
  simp

theorem mn_neg (f : E → ℝ) : mn b (fun x => -f x) = -mn b f := integral_neg _

theorem mn_sum {κ : Type*} (S : Finset κ) {f : κ → E → ℝ} (hf : ∀ i ∈ S, CP b (f i)) :
    mn b (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, mn b (f i) :=
  integral_finsetSum S fun i hi => (hf i hi).int

theorem mn_mono {f g : E → ℝ} (hf : CP b f) (hg : CP b g) (h : ∀ x, f x ≤ g x) :
    mn b f ≤ mn b g := integral_mono hf.int hg.int fun t => h (sc b t)

theorem mn_nonneg {f : E → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mn b f := integral_nonneg fun t => h (sc b t)

theorem mn_eq_zero {f : E → ℝ} (hf : CP b f) (h : ∀ x, 0 ≤ f x) (h0 : mn b f = 0) (x : E) :
    f x = 0 := by
  have h1 : (fun t => f (sc b t)) =ᵐ[hm ι] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun t => h (sc b t)) hf.int).1 h0
  have h2 : (fun t => f (sc b t)) = 0 :=
    (Continuous.ae_eq_iff_eq (hm ι) hf.lift continuous_const).1 h1
  have h3 : f x = f (sc b (pr b x)) := hf.per.congr (pr_sc b _).symm
  rw [h3]
  exact congrFun h2 (pr b x)

theorem mn_shift {f : E → ℝ} (hf : CP b f) (h : E) : mn b (fun x => f (x + h)) = mn b f := by
  unfold mn
  simp only [hf.per.shift]
  exact integral_add_left_eq_self (μ := hm ι) (fun t => f (sc b t)) (pr b h)

/-- The squared Cauchy-Schwarz inequality. -/
theorem mn_cs {f g : E → ℝ} (hf : CP b f) (hg : CP b g) :
    mn b (fun x => f x * g x) ^ 2 ≤ mn b (fun x => f x ^ 2) * mn b (fun x => g x ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ mn b (fun x => g x ^ 2) * (t * t) + 2 * mn b (fun x => f x * g x) * t +
      mn b (fun x => f x ^ 2) := by
    intro t
    have e : mn b (fun x => (f x + t * g x) ^ 2) = mn b (fun x => g x ^ 2) * (t * t) +
        2 * mn b (fun x => f x * g x) * t + mn b (fun x => f x ^ 2) := by
      have e1 : (fun x => (f x + t * g x) ^ 2) =
          fun x => ((t * t) * g x ^ 2 + (2 * t) * (f x * g x)) + f x ^ 2 := by
        funext x
        ring
      rw [e1, mn_add (((CP.const _).mul hg.sq).add ((CP.const _).mul (hf.mul hg))) hf.sq,
        mn_add ((CP.const _).mul hg.sq) ((CP.const _).mul (hf.mul hg)), mn_cm, mn_cm]
      ring
    rw [← e]
    exact mn_nonneg fun x => sq_nonneg _
  have h1 := discrim_le_zero h
  unfold discrim at h1
  nlinarith

/-- The fundamental theorem of calculus on a segment. -/
theorem seg_ftc {f : E → ℝ} (hf : SP b f) (x v : E) :
    f (x + v) - f x = ∫ s in Set.Ioc (0 : ℝ) 1, dv v f (x + s • v) := by
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (x + s • v)) (dv v f (x + s • v)) s := by
    intro s _
    have h2 : HasDerivAt (fun s : ℝ => x + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add x
    exact (hf.diff _).hasFDerivAt.comp_hasDerivAt s h2
  have h3 : Continuous fun s : ℝ => dv v f (x + s • v) := (hf.dv v).cp.cont.comp (by fun_prop)
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (h3.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h4
  rw [h4]
  simp

/-- The unit segment as a probability space. -/
noncomputable def lam : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

theorem seg_int {g : E → ℝ} (hg : CP b g) (x v : E) :
    Integrable (fun s : ℝ => g (x + s • v)) lam := by
  obtain ⟨C, _, hC⟩ := hg.bdd
  have h3 : Continuous fun s : ℝ => g (x + s • v) := hg.cont.comp (by fun_prop)
  exact Integrable.of_bound h3.aestronglyMeasurable C (Eventually.of_forall fun s => hC _)

/-- Averaging over translates along a segment does not change the mean. -/
theorem mn_seg {g : E → ℝ} (hg : CP b g) (v : E) :
    mn b (fun x => ∫ s, g (x + s • v) ∂lam) = mn b g := by
  obtain ⟨C, _, hC⟩ := hg.bdd
  have hc : Continuous fun p : Tor ι × ℝ => g (sc b p.1 + p.2 • v) := by
    have e : (fun p : Tor ι × ℝ => g (sc b p.1 + p.2 • v)) =
        fun p : Tor ι × ℝ => (fun t => g (sc b t)) (pr b (p.2 • v) + p.1) :=
      funext fun p => hg.per.shift p.1 _
    rw [e]
    have h1 : Continuous fun p : Tor ι × ℝ => pr b (p.2 • v) + p.1 :=
      ((pr_quot b).continuous.comp (by fun_prop)).add continuous_fst
    exact hg.lift.comp h1
  have hi : Integrable (Function.uncurry fun (t : Tor ι) (s : ℝ) => g (sc b t + s • v))
      ((hm ι).prod lam) :=
    Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun p => hC _)
  unfold mn
  rw [integral_integral_swap hi]
  have e : ∀ s : ℝ, ∫ t, g (sc b t + s • v) ∂(hm ι) = mn b g := fun s => mn_shift hg (s • v)
  simp only [e]
  unfold mn
  simp

/-- The mean of a derivative vanishes. -/
theorem mn_dv {f : E → ℝ} (hf : SP b f) (v : E) : mn b (dv v f) = 0 := by
  rw [← mn_seg (hf.dv v).cp v]
  have e : (fun x => ∫ s, dv v f (x + s • v) ∂lam) = fun x => f (x + v) - f x :=
    funext fun x => (seg_ftc hf x v).symm
  have h1 : CP b fun x => f (x + v) :=
    ⟨hf.cp.cont.comp (by fun_prop), fun k x => by
      have h := hf.per k (x + v)
      rw [← h]
      congr 1
      abel⟩
  rw [e, mn_sub h1 hf.cp, mn_shift hf.cp, sub_self]

theorem dv_mul {f g : E → ℝ} (hf : SP b f) (hg : SP b g) (v x : E) :
    dv v (fun x => f x * g x) x = f x * dv v g x + g x * dv v f x := by
  unfold dv
  rw [fderiv_fun_mul (hf.diff x) (hg.diff x)]
  simp

/-- Integration by parts. -/
theorem mn_ibp {f g : E → ℝ} (hf : SP b f) (hg : SP b g) (v : E) :
    mn b (fun x => f x * dv v g x) = -mn b (fun x => dv v f x * g x) := by
  have h := mn_dv (hf.mul hg) v
  have e : dv v (fun x => f x * g x) = fun x => f x * dv v g x + dv v f x * g x :=
    funext fun x => by rw [dv_mul hf hg]; ring
  rw [e, mn_add (hf.cp.mul (hg.dv v).cp) ((hf.dv v).cp.mul hg.cp)] at h
  linarith

/-- The Poincaré inequality, for a convex function `Φ`. -/
theorem poincare {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (hc : Continuous Φ) {f : E → ℝ}
    (hf : SP b f) {B : ℝ}
    (hB : ∀ v : E, (∀ i, |b.repr v i| ≤ 1) → mn b (fun x => Φ (dv v f x)) ≤ B) :
    mn b (fun x => Φ (mn b f - f x)) ≤ B := by
  have key : ∀ t : Tor ι,
      ∫ u, Φ (f (sc b (t + u)) - f (sc b u)) ∂(hm ι) ≤ B := by
    intro t
    obtain ⟨v, hv1, hv2⟩ : ∃ v : E, pr b v = t ∧ ∀ i, |b.repr v i| ≤ 1 := by
      refine ⟨∑ i, Int.fract (b.repr (sc b t) i) • b i, ?_, fun i => ?_⟩
      · have e : sc b t = ∑ i, Int.fract (b.repr (sc b t) i) • b i +
            ∑ i, ((⌊b.repr (sc b t) i⌋ : ℤ) : ℝ) • b i := by
          rw [← Finset.sum_add_distrib]
          conv_lhs => rw [← b.sum_repr (sc b t)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← add_smul, Int.fract_add_floor]
        conv_rhs => rw [← pr_sc b t, e, pr_add]
        have e2 : pr b (∑ i, ((⌊b.repr (sc b t) i⌋ : ℤ) : ℝ) • b i) = 0 := by
          funext i
          show ((b.repr (∑ i, ((⌊b.repr (sc b t) i⌋ : ℤ) : ℝ) • b i) i : ℝ) :
            AddCircle (1 : ℝ)) = 0
          rw [Basis.repr_sum_self]
          exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨⌊b.repr (sc b t) i⌋, by simp⟩
        rw [e2, add_zero]
      · rw [Basis.repr_sum_self]
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
    refine le_trans ?_ (hB v hv2)
    have hg : CP b fun x => Φ (dv v f x) := (hf.dv v).cp.comp hc
    rw [← mn_seg hg v]
    have h1 : CP b fun x => ∫ s, Φ (dv v f (x + s • v)) ∂lam := by
      obtain ⟨C, _, hC⟩ := hg.bdd
      refine ⟨?_, fun k x => ?_⟩
      · refine continuous_of_dominated (bound := fun _ => C) (fun x => ?_) (fun x => ?_) ?_ ?_
        · exact (hg.cont.comp (by fun_prop : Continuous fun s : ℝ => x + s • v)).aestronglyMeasurable
        · exact Eventually.of_forall fun s => hC _
        · exact integrable_const C
        · exact Eventually.of_forall fun s =>
            hg.cont.comp (by fun_prop : Continuous fun x : E => x + s • v)
      · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        show Φ (dv v f (x + ∑ i, (k i : ℝ) • b i + s • v)) = Φ (dv v f (x + s • v))
        have h := hg.per k (x + s • v)
        have e : x + ∑ i, (k i : ℝ) • b i + s • v = x + s • v + ∑ i, (k i : ℝ) • b i := by abel
        rw [e]
        exact h
    refine integral_mono (int_of_cont ?_) h1.int fun u => ?_
    · exact hc.comp ((hf.cp.lift.comp (continuous_const.add continuous_id)).sub hf.cp.lift)
    · have e1 : f (sc b (t + u)) = f (sc b u + v) := by
        rw [hf.per.shift, hv1]
      show Φ (f (sc b (t + u)) - f (sc b u)) ≤ ∫ s, Φ (dv v f (sc b u + s • v)) ∂lam
      rw [e1, seg_ftc hf]
      exact hΦ.map_integral_le hc.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) (seg_int (hf.dv v).cp _ v)
        (seg_int hg _ v)
  have hF : Continuous fun p : Tor ι × Tor ι => Φ (f (sc b (p.2 + p.1)) - f (sc b p.1)) :=
    hc.comp ((hf.cp.lift.comp (continuous_snd.add continuous_fst)).sub
      (hf.cp.lift.comp continuous_fst))
  have hFi : Integrable (Function.uncurry fun u t : Tor ι =>
      Φ (f (sc b (t + u)) - f (sc b u))) ((hm ι).prod (hm ι)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ∀ u : Tor ι, Φ (mn b f - f (sc b u)) ≤
      ∫ t, Φ (f (sc b (t + u)) - f (sc b u)) ∂(hm ι) := by
    intro u
    have c1 : Continuous fun t : Tor ι => f (sc b (t + u)) :=
      hf.cp.lift.comp (continuous_id.add continuous_const)
    have c2 : Continuous fun t : Tor ι => f (sc b (t + u)) - f (sc b u) := c1.sub continuous_const
    have e : mn b f - f (sc b u) = ∫ t, (f (sc b (t + u)) - f (sc b u)) ∂(hm ι) := by
      rw [integral_sub (int_of_cont c1) (integrable_const _)]
      have e3 : ∫ t, f (sc b (t + u)) ∂(hm ι) = mn b f := by
        have h := integral_add_left_eq_self (μ := hm ι) (fun t => f (sc b t)) u
        simp only [add_comm u] at h
        exact h
      rw [e3]
      simp
    rw [e]
    exact hΦ.map_integral_le hc.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _) (int_of_cont c2) (int_of_cont (hc.comp c2))
  calc mn b (fun x => Φ (mn b f - f x))
      ≤ ∫ u, ∫ t, Φ (f (sc b (t + u)) - f (sc b u)) ∂(hm ι) ∂(hm ι) := by
        refine integral_mono (int_of_cont ?_) hFi.integral_prod_left h2
        exact hc.comp (continuous_const.sub hf.cp.lift)
    _ = ∫ t, ∫ u, Φ (f (sc b (t + u)) - f (sc b u)) ∂(hm ι) ∂(hm ι) := integral_integral_swap hFi
    _ ≤ ∫ _t : Tor ι, B ∂(hm ι) :=
        integral_mono hFi.integral_prod_right (integrable_const B) key
    _ = B := by simp

theorem dv_expand {f : E → ℝ} (hf : SP b f) (v x : E) :
    dv v f x = ∑ i, b.repr v i * dv (b i) f x := by
  unfold dv
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

/-- The Poincaré inequality for squares. -/
theorem poinc_s {f : E → ℝ} (hf : SP b f) :
    mn b (fun x => (f x - mn b f) ^ 2) ≤
      (Fintype.card ι : ℝ) * ∑ i, mn b (fun x => dv (b i) f x ^ 2) := by
  have h := poincare (Φ := fun t => t ^ 2) (even_two.convexOn_pow) (by fun_prop) hf
    (B := (Fintype.card ι : ℝ) * ∑ i, mn b (fun x => dv (b i) f x ^ 2)) (fun v hv => ?_)
  · refine le_of_eq_of_le ?_ h
    congr 1
    funext x
    ring
  · rw [← mn_sum Finset.univ fun i _ => (hf.dv (b i)).cp.sq, ← mn_cm]
    refine mn_mono (hf.dv v).cp.sq
      ((CP.const _).mul (CP.sum Finset.univ fun i _ => (hf.dv (b i)).cp.sq)) fun x => ?_
    have h1 : dv v f x ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (b.repr v i * dv (b i) f x) ^ 2 := by
      rw [dv_expand hf]
      exact sq_sum_le_card_mul_sum_sq
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
    rw [mul_pow]
    have h2 : b.repr v i ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hv i)
    exact mul_le_of_le_one_left (sq_nonneg _) h2

/-- The Poincaré inequality for absolute values. -/
theorem poinc_a {f : E → ℝ} (hf : SP b f) :
    mn b (fun x => |f x - mn b f|) ≤ ∑ i, mn b (fun x => |dv (b i) f x|) := by
  have hc : ConvexOn ℝ Set.univ fun t : ℝ => |t| := ⟨convex_univ, fun x _ y _ p q hp hq _ => by
    simpa [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq] using abs_add_le (p * x) (q * y)⟩
  have h := poincare hc continuous_abs hf (B := ∑ i, mn b (fun x => |dv (b i) f x|)) (fun v hv => ?_)
  · refine le_of_eq_of_le ?_ h
    congr 1
    funext x
    exact abs_sub_comm _ _
  · rw [← mn_sum Finset.univ fun i _ => (hf.dv (b i)).cp.abs]
    refine mn_mono (hf.dv v).cp.abs (CP.sum Finset.univ fun i _ => (hf.dv (b i)).cp.abs) fun x => ?_
    rw [dv_expand hf]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hv i)

end torus

/-! ### An elliptic operator and its a priori estimate -/

section elliptic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable {b : Basis ι ℝ E}

/-- The mean of the square. -/
noncomputable def nn (b : Basis ι ℝ E) (f : E → ℝ) : ℝ := mn b fun x => f x ^ 2

theorem nn_nonneg (f : E → ℝ) : 0 ≤ nn b f := mn_nonneg fun x => sq_nonneg _

theorem dv_comm {u : E → ℝ} (hu : SP b u) (v w x : E) : dv v (dv w u) x = dv w (dv v u) x := by
  have h1 : ∀ v w : E, dv v (dv w u) x = fderiv ℝ (fderiv ℝ u) x v w := by
    intro v w
    have h2 : HasFDerivAt (fun y => fderiv ℝ u y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x (hu.fderiv.diff x).hasFDerivAt
    show fderiv ℝ (fun y => fderiv ℝ u y w) x v = _
    rw [h2.fderiv]
    rfl
  rw [h1, h1]
  have h3 : IsSymmSndFDerivAt ℝ u x := by
    refine (hu.smooth.contDiffAt).isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  exact h3 v w

theorem dv_sum {κ : Type*} (S : Finset κ) {f : κ → E → ℝ} (hf : ∀ i ∈ S, SP b (f i)) (v x : E) :
    dv v (fun y => ∑ i ∈ S, f i y) x = ∑ i ∈ S, dv v (f i) x := by
  unfold dv
  rw [fderiv_fun_sum fun i hi => (hf i hi).diff x]
  simp

theorem dv_add {f g : E → ℝ} (hf : SP b f) (hg : SP b g) (v x : E) :
    dv v (fun y => f y + g y) x = dv v f x + dv v g x := by
  unfold dv
  rw [fderiv_fun_add (hf.diff x) (hg.diff x)]
  rfl

theorem dv_sub {f g : E → ℝ} (hf : SP b f) (hg : SP b g) (v x : E) :
    dv v (fun y => f y - g y) x = dv v f x - dv v g x := by
  unfold dv
  rw [fderiv_fun_sub (hf.diff x) (hg.diff x)]
  rfl

theorem dv_const (c : ℝ) (v x : E) : dv v (fun _ : E => c) x = 0 := by
  unfold dv
  simp

theorem dv_cm {f : E → ℝ} (hf : SP b f) (c : ℝ) (v x : E) :
    dv v (fun y => c * f y) x = c * dv v f x := by
  rw [dv_mul (SP.const c) hf, dv_const, mul_zero, add_zero]

/-- The flux of `u`. -/
noncomputable def flux (b : Basis ι ℝ E) (a : ι → ι → E → ℝ) (u : E → ℝ) (i : ι) : E → ℝ :=
  fun x => ∑ j, a i j x * dv (b j) u x

/-- The operator `u ↦ ∑ ∂_i (a_ij ∂_j u)`. -/
noncomputable def op (b : Basis ι ℝ E) (a : ι → ι → E → ℝ) (u : E → ℝ) : E → ℝ :=
  fun x => ∑ i, dv (b i) (flux b a u i) x

theorem flux_sp {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) {u : E → ℝ} (hu : SP b u) (i : ι) :
    SP b (flux b a u i) := SP.sum Finset.univ fun j _ => (ha i j).mul (hu.dv (b j))

theorem op_sp {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) {u : E → ℝ} (hu : SP b u) :
    SP b (op b a u) := SP.sum Finset.univ fun i _ => (flux_sp ha hu i).dv (b i)

theorem mn_op {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) {u : E → ℝ} (hu : SP b u) :
    mn b (op b a u) = 0 := by
  unfold op
  rw [mn_sum Finset.univ fun i _ => ((flux_sp ha hu i).dv (b i)).cp]
  exact Finset.sum_eq_zero fun i _ => mn_dv (flux_sp ha hu i) (b i)

/-- The weak form of the operator. -/
theorem op_weak {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) {u φ : E → ℝ} (hu : SP b u)
    (hφ : SP b φ) :
    mn b (fun x => φ x * op b a u x) = -∑ i, mn b (fun x => dv (b i) φ x * flux b a u i x) := by
  have e : (fun x => φ x * op b a u x) = fun x => ∑ i, φ x * dv (b i) (flux b a u i) x :=
    funext fun x => Finset.mul_sum _ _ _
  rw [e, mn_sum Finset.univ fun i _ => hφ.cp.mul ((flux_sp ha hu i).dv (b i)).cp,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => mn_ibp hφ (flux_sp ha hu i) (b i)

/-- Uniform bounds for the coefficients: ellipticity `l` and size `M` of first derivatives. -/
structure Ell (b : Basis ι ℝ E) (l M : ℝ) (a : ι → ι → E → ℝ) : Prop where
  sp : ∀ i j, SP b (a i j)
  low : ∀ (x : E) (ξ : ι → ℝ), l * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, ξ i * (a i j x * ξ j)
  up : ∀ i j k x, |dv (b k) (a i j) x| ≤ M

/-- The sum of the squares of the first derivatives. -/
noncomputable def h1 (b : Basis ι ℝ E) (u : E → ℝ) : ℝ := ∑ i, nn b (dv (b i) u)

/-- The sum of the squares of the second derivatives. -/
noncomputable def h2 (b : Basis ι ℝ E) (u : E → ℝ) : ℝ := ∑ k, h1 b (dv (b k) u)

theorem h1_nonneg (u : E → ℝ) : 0 ≤ h1 b u := Finset.sum_nonneg fun _ _ => nn_nonneg _

theorem h2_nonneg (u : E → ℝ) : 0 ≤ h2 b u := Finset.sum_nonneg fun _ _ => h1_nonneg _

theorem h1_eq {u : E → ℝ} (hu : SP b u) : h1 b u = mn b fun x => ∑ i, dv (b i) u x ^ 2 :=
  (mn_sum Finset.univ fun i _ => (hu.dv (b i)).cp.sq).symm

theorem en_low {l M : ℝ} {a : ι → ι → E → ℝ} (ha : Ell b l M a) {u : E → ℝ} (hu : SP b u) :
    l * h1 b u ≤ ∑ i, mn b (fun x => dv (b i) u x * flux b a u i x) := by
  rw [h1_eq hu, ← mn_cm,
    ← mn_sum Finset.univ fun i _ => (hu.dv (b i)).cp.mul (flux_sp ha.sp hu i).cp]
  refine mn_mono ((CP.const _).mul (CP.sum Finset.univ fun i _ => (hu.dv (b i)).cp.sq))
    (CP.sum Finset.univ fun i _ => (hu.dv (b i)).cp.mul (flux_sp ha.sp hu i).cp) fun x => ?_
  refine (ha.low x fun i => dv (b i) u x).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold flux
  rw [Finset.mul_sum]

theorem est1 {l M : ℝ} (hl : 0 < l) {a : ι → ι → E → ℝ} (ha : Ell b l M a) {u : E → ℝ}
    (hu : SP b u) : h1 b u ≤ (Fintype.card ι : ℝ) / l ^ 2 * nn b (op b a u) := by
  have hw : SP b fun x => u x - mn b u := hu.sub (SP.const _)
  have hdw : ∀ i, dv (b i) (fun x => u x - mn b u) = dv (b i) u := fun i => funext fun x => by
    rw [dv_sub hu (SP.const _), dv_const, sub_zero]
  have e1 := op_weak ha.sp hu hw
  simp only [hdw] at e1
  have e2 := en_low ha hu
  have e3 := mn_cs hw.cp (op_sp ha.sp hu).cp
  have e4 := poinc_s hu
  have e5 : l * h1 b u ≤ -mn b (fun x => (u x - mn b u) * op b a u x) := by
    rw [e1, neg_neg]
    exact e2
  have hS := h1_nonneg (b := b) u
  have hN := nn_nonneg (b := b) (op b a u)
  have hK : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  change mn b (fun x => (u x - mn b u) * op b a u x) ^ 2 ≤
    mn b (fun x => (u x - mn b u) ^ 2) * nn b (op b a u) at e3
  change mn b (fun x => (u x - mn b u) ^ 2) ≤ (Fintype.card ι : ℝ) * h1 b u at e4
  have e6 : (l * h1 b u) ^ 2 ≤ (Fintype.card ι : ℝ) * h1 b u * nn b (op b a u) := by
    have h3 : (l * h1 b u) ^ 2 ≤ mn b (fun x => (u x - mn b u) * op b a u x) ^ 2 := by
      have h4 := pow_le_pow_left₀ (mul_nonneg hl.le hS) e5 2
      rwa [neg_sq] at h4
    exact h3.trans (e3.trans (mul_le_mul_of_nonneg_right e4 hN))
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h5 : h1 b u * (h1 b u * l ^ 2) ≤ h1 b u * ((Fintype.card ι : ℝ) * nn b (op b a u)) := by
      nlinarith
    exact le_of_mul_le_mul_left h5 h0

theorem mn_amgm {f g : E → ℝ} (hf : CP b f) (hg : CP b g) {l : ℝ} (hl : 0 < l) :
    mn b (fun x => f x * g x) ≤ l / 4 * nn b f + 1 / l * nn b g := by
  unfold nn
  rw [← mn_cm, ← mn_cm, ← mn_add ((CP.const _).mul hf.sq) ((CP.const _).mul hg.sq)]
  refine mn_mono (hf.mul hg) (((CP.const _).mul hf.sq).add ((CP.const _).mul hg.sq)) fun x => ?_
  have h : l / 4 * f x ^ 2 + 1 / l * g x ^ 2 - f x * g x = 1 / l * (l / 2 * f x - g x) ^ 2 := by
    field_simp
    ring
  have h' : 0 ≤ 1 / l * (l / 2 * f x - g x) ^ 2 := by positivity
  linarith

theorem est2 {l M : ℝ} (hl : 0 < l) {a : ι → ι → E → ℝ} (ha : Ell b l M a) {u : E → ℝ}
    (hu : SP b u) (k : ι) :
    h1 b (dv (b k) u) ≤ 2 / l ^ 2 * (nn b (op b a u) +
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * M ^ 2 * h1 b u)) := by
  classical
  have hw : SP b (dv (b k) u) := hu.dv (b k)
  let c : ι → E → ℝ := fun i x => ∑ j, dv (b k) (a i j) x * dv (b j) u x
  have hc : ∀ i, SP b (c i) := fun i =>
    SP.sum Finset.univ fun j _ => ((ha.sp i j).dv (b k)).mul (hu.dv (b j))
  have e1 : ∀ i x, flux b a (dv (b k) u) i x = dv (b k) (flux b a u i) x - c i x := by
    intro i x
    unfold flux
    rw [dv_sum Finset.univ fun j _ => (ha.sp i j).mul (hu.dv (b j)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dv_mul (ha.sp i j) (hu.dv (b j)), dv_comm hu (b j) (b k)]
    ring
  have e2 : ∑ i, mn b (fun x => dv (b i) (dv (b k) u) x * dv (b k) (flux b a u i) x) =
      mn b (fun x => dv (b k) (dv (b k) u) x * op b a u x) := by
    rw [op_weak ha.sp hu (hw.dv (b k)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mn_ibp (hw.dv (b i)) (flux_sp ha.sp hu i) (b k)]
    congr 2
    funext x
    rw [dv_comm hw (b k) (b i)]
  have e3 : ∑ i, mn b (fun x => dv (b i) (dv (b k) u) x * flux b a (dv (b k) u) i x) =
      mn b (fun x => dv (b k) (dv (b k) u) x * op b a u x) +
        ∑ i, mn b (fun x => dv (b i) (dv (b k) u) x * -c i x) := by
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mn_add ((hw.dv (b i)).cp.mul ((flux_sp ha.sp hu i).dv (b k)).cp)
      ((hw.dv (b i)).cp.mul (hc i).cp.neg)]
    congr 1
    funext x
    rw [e1]
    ring
  have e4 := en_low ha hw
  rw [e3] at e4
  have e5 := mn_amgm (hw.dv (b k)).cp (op_sp ha.sp hu).cp hl
  have e6 : nn b (dv (b k) (dv (b k) u)) ≤ h1 b (dv (b k) u) :=
    Finset.single_le_sum (f := fun i => nn b (dv (b i) (dv (b k) u))) (fun _ _ => nn_nonneg _)
      (Finset.mem_univ k)
  have hM : ∀ i, nn b (fun x => -c i x) ≤ (Fintype.card ι : ℝ) * M ^ 2 * h1 b u := by
    intro i
    rw [h1_eq hu, ← mn_cm]
    refine mn_mono (hc i).cp.neg.sq
      ((CP.const _).mul (CP.sum Finset.univ fun i _ => (hu.dv (b i)).cp.sq)) fun x => ?_
    show (-c i x) ^ 2 ≤ _
    rw [neg_sq]
    have h3 : c i x ^ 2 ≤ (Fintype.card ι : ℝ) *
        ∑ j, (dv (b k) (a i j) x * dv (b j) u x) ^ 2 := sq_sum_le_card_mul_sum_sq
    refine h3.trans ?_
    rw [mul_assoc, Finset.mul_sum (a := M ^ 2)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha.up i j k x) 2
  have e7 : ∑ i, mn b (fun x => dv (b i) (dv (b k) u) x * -c i x) ≤
      l / 4 * h1 b (dv (b k) u) +
        1 / l * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * M ^ 2 * h1 b u)) := by
    calc ∑ i, mn b (fun x => dv (b i) (dv (b k) u) x * -c i x)
        ≤ ∑ i, (l / 4 * nn b (dv (b i) (dv (b k) u)) +
            1 / l * ((Fintype.card ι : ℝ) * M ^ 2 * h1 b u)) :=
          Finset.sum_le_sum fun i _ => (mn_amgm (hw.dv (b i)).cp (hc i).cp.neg hl).trans
            (add_le_add_right (mul_le_mul_of_nonneg_left (hM i) (by positivity)) _)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          unfold h1
          ring
  have h8 : l / 4 * nn b (dv (b k) (dv (b k) u)) ≤ l / 4 * h1 b (dv (b k) u) :=
    mul_le_mul_of_nonneg_left e6 (by positivity)
  set T := h1 b (dv (b k) u) with hT
  set R := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * M ^ 2 * h1 b u) with hR
  have h9 : l / 2 * T ≤ 1 / l * (nn b (op b a u) + R) := by
    have h10 : 1 / l * (nn b (op b a u) + R) = 1 / l * nn b (op b a u) + 1 / l * R := by ring
    rw [h10]
    linarith
  have h11 : T = 2 / l * (l / 2 * T) := by
    field_simp
  rw [h11]
  calc 2 / l * (l / 2 * T) ≤ 2 / l * (1 / l * (nn b (op b a u) + R)) :=
        mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = 2 / l ^ 2 * (nn b (op b a u) + R) := by
        field_simp

/-- The a priori estimate, uniform in the coefficients. -/
theorem apriori (b : Basis ι ℝ E) {l : ℝ} (hl : 0 < l) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, Ell b l M a → ∀ u, SP b u → h1 b u + h2 b u ≤ C * nn b (op b a u) := by
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨K / l ^ 2 + K * (2 / l ^ 2 * (1 + K * (K * M ^ 2 * (K / l ^ 2)))) + 1, by positivity,
    fun a ha u hu => ?_⟩
  have e1 := est1 hl ha hu
  have hN := nn_nonneg (b := b) (op b a u)
  have e2 : h2 b u ≤ K * (2 / l ^ 2 * (nn b (op b a u) +
      K * (K * M ^ 2 * (K / l ^ 2 * nn b (op b a u))))) := by
    unfold h2
    calc ∑ k, h1 b (dv (b k) u)
        ≤ ∑ _k : ι, 2 / l ^ 2 * (nn b (op b a u) +
            K * (K * M ^ 2 * (K / l ^ 2 * nn b (op b a u)))) := by
          refine Finset.sum_le_sum fun k _ => (est2 hl ha hu k).trans ?_
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 (by positivity)) hK0
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc h1 b u + h2 b u ≤ K / l ^ 2 * nn b (op b a u) + K * (2 / l ^ 2 * (nn b (op b a u) +
        K * (K * M ^ 2 * (K / l ^ 2 * nn b (op b a u))))) := add_le_add e1 e2
    _ ≤ _ := by
        have h3 : (K / l ^ 2 + K * (2 / l ^ 2 * (1 + K * (K * M ^ 2 * (K / l ^ 2)))) + 1) *
            nn b (op b a u) = K / l ^ 2 * nn b (op b a u) + K * (2 / l ^ 2 * (nn b (op b a u) +
              K * (K * M ^ 2 * (K / l ^ 2 * nn b (op b a u))))) + nn b (op b a u) := by ring
        rw [h3]
        linarith

/-- A bound for an operator with bounded coefficients. -/
theorem op_bound {d : ι → ι → E → ℝ} (hd : ∀ i j, SP b (d i j)) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ i j x, |d i j x| ≤ M) (h1' : ∀ i j k x, |dv (b k) (d i j) x| ≤ M) {u : E → ℝ}
    (hu : SP b u) :
    nn b (op b d u) ≤ 4 * (Fintype.card ι : ℝ) ^ 3 * M ^ 2 * (h1 b u + h2 b u) := by
  set K : ℝ := (Fintype.card ι : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hpt : ∀ x, op b d u x ^ 2 ≤ 2 * K ^ 2 * M ^ 2 * (K * ∑ j, dv (b j) u x ^ 2) +
      2 * K ^ 2 * M ^ 2 * ∑ i, ∑ j, dv (b i) (dv (b j) u) x ^ 2 := by
    intro x
    have e : op b d u x = ∑ i, ∑ j, (d i j x * dv (b i) (dv (b j) u) x +
        dv (b j) u x * dv (b i) (d i j) x) := by
      unfold op flux
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dv_sum Finset.univ fun j _ => (hd i j).mul (hu.dv (b j))]
      exact Finset.sum_congr rfl fun j _ => dv_mul (hd i j) (hu.dv (b j)) (b i) x
    have e1 : ∀ i j, (d i j x * dv (b i) (dv (b j) u) x + dv (b j) u x * dv (b i) (d i j) x) ^ 2 ≤
        2 * M ^ 2 * dv (b i) (dv (b j) u) x ^ 2 + 2 * M ^ 2 * dv (b j) u x ^ 2 := by
      intro i j
      have k1 : d i j x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h0 i j x) 2
      have k2 : dv (b i) (d i j) x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1' i j i x) 2
      have k3 := mul_le_mul_of_nonneg_right k1 (sq_nonneg (dv (b i) (dv (b j) u) x))
      have k4 := mul_le_mul_of_nonneg_right k2 (sq_nonneg (dv (b j) u x))
      have k5 := sq_nonneg (d i j x * dv (b i) (dv (b j) u) x - dv (b j) u x * dv (b i) (d i j) x)
      nlinarith
    rw [e]
    calc (∑ i, ∑ j, (d i j x * dv (b i) (dv (b j) u) x + dv (b j) u x * dv (b i) (d i j) x)) ^ 2
        ≤ K * ∑ i, (∑ j, (d i j x * dv (b i) (dv (b j) u) x +
            dv (b j) u x * dv (b i) (d i j) x)) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ i, (K * ∑ j, (d i j x * dv (b i) (dv (b j) u) x +
            dv (b j) u x * dv (b i) (d i j) x) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq) hK0
      _ ≤ K * ∑ i, (K * ∑ j, (2 * M ^ 2 * dv (b i) (dv (b j) u) x ^ 2 +
            2 * M ^ 2 * dv (b j) u x ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => e1 i j) hK0) hK0
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
  have c1 : CP b fun x => ∑ j, dv (b j) u x ^ 2 :=
    CP.sum Finset.univ fun j _ => (hu.dv (b j)).cp.sq
  have c2 : CP b fun x => ∑ i, ∑ j, dv (b i) (dv (b j) u) x ^ 2 :=
    CP.sum Finset.univ fun i _ => CP.sum Finset.univ fun j _ => ((hu.dv (b j)).dv (b i)).cp.sq
  have e3 : mn b (fun x => ∑ i, ∑ j, dv (b i) (dv (b j) u) x ^ 2) = h2 b u := by
    rw [mn_sum Finset.univ fun i _ => CP.sum Finset.univ fun j _ => ((hu.dv (b j)).dv (b i)).cp.sq]
    unfold h2 h1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      mn_sum Finset.univ fun j _ => ((hu.dv (b j)).dv (b i)).cp.sq
  have e4 : nn b (op b d u) ≤ 2 * K ^ 2 * M ^ 2 * (K * h1 b u) + 2 * K ^ 2 * M ^ 2 * h2 b u := by
    rw [h1_eq hu, ← e3, ← mn_cm K, ← mn_cm, ← mn_cm,
      ← mn_add ((CP.const _).mul ((CP.const _).mul c1)) ((CP.const _).mul c2)]
    exact mn_mono (op_sp hd hu).cp.sq (((CP.const _).mul ((CP.const _).mul c1)).add
      ((CP.const _).mul c2)) hpt
  have h1n := h1_nonneg (b := b) u
  have h2n := h2_nonneg (b := b) u
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hz : op b d u = fun _ => 0 := funext fun x => by
      unfold op
      exact Finset.sum_of_isEmpty _
    have hz2 : nn b (op b d u) = 0 := by
      rw [hz]
      unfold nn
      simp [mn_const]
    rw [hz2]
    positivity
  · have hK1 : 1 ≤ K := by
      rw [hK]
      exact_mod_cast Fintype.card_pos
    refine e4.trans ?_
    have h5 : 2 * K ^ 2 * M ^ 2 * h2 b u ≤ 2 * K ^ 2 * M ^ 2 * (K * h2 b u) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h2n hK1) (by positivity)
    have h6 : 0 ≤ K ^ 3 * M ^ 2 * h1 b u := by positivity
    have h7 : 0 ≤ K ^ 3 * M ^ 2 * h2 b u := by positivity
    nlinarith

end elliptic

/-! ### Solving the equation approximately -/

section solve
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable {b : Basis ι ℝ E}

theorem nn_add_le {f g : E → ℝ} (hf : CP b f) (hg : CP b g) :
    nn b (fun x => f x + g x) ≤ 2 * nn b f + 2 * nn b g := by
  unfold nn
  rw [← mn_cm, ← mn_cm, ← mn_add ((CP.const _).mul hf.sq) ((CP.const _).mul hg.sq)]
  refine mn_mono (hf.add hg).sq (((CP.const _).mul hf.sq).add ((CP.const _).mul hg.sq)) fun x => ?_
  show (f x + g x) ^ 2 ≤ 2 * f x ^ 2 + 2 * g x ^ 2
  nlinarith [sq_nonneg (f x - g x)]

theorem nn_cm (c : ℝ) (f : E → ℝ) : nn b (fun x => c * f x) = c ^ 2 * nn b f := by
  unfold nn
  rw [← mn_cm]
  congr 1
  funext x
  ring

theorem op_add {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) {u v : E → ℝ} (hu : SP b u)
    (hv : SP b v) (x : E) : op b a (fun y => u y + v y) x = op b a u x + op b a v x := by
  unfold op
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dv_add (flux_sp ha hu i) (flux_sp ha hv i)]
  congr 1
  funext y
  unfold flux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dv_add hu hv, mul_add]

theorem op_pert {a d : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) (hd : ∀ i j, SP b (d i j))
    (s : ℝ) {u : E → ℝ} (hu : SP b u) (x : E) :
    op b (fun i j y => a i j y + s * d i j y) u x = op b a u x + s * op b d u x := by
  unfold op
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dv_cm (flux_sp hd hu i), ← dv_add (flux_sp ha hu i) ((SP.const s).mul (flux_sp hd hu i))]
  congr 1
  funext y
  unfold flux
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The equation `op a u = f` can be solved approximately. -/
def Dens (b : Basis ι ℝ E) (a : ι → ι → E → ℝ) : Prop :=
  ∀ f, SP b f → mn b f = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ u, SP b u ∧ nn b (fun x => f x - op b a u x) ≤ ε

theorem dens_of_half {a : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j))
    (h : ∀ f, SP b f → mn b f = 0 →
      ∃ u, SP b u ∧ nn b (fun x => f x - op b a u x) ≤ 1 / 2 * nn b f) : Dens b a := by
  intro f hf hf0 ε hε
  have key : ∀ m : ℕ, ∃ u, SP b u ∧ nn b (fun x => f x - op b a u x) ≤ (1 / 2) ^ m * nn b f := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => 0, SP.const 0, le_of_eq ?_⟩
      have e : op b a (fun _ => (0 : ℝ)) = fun _ => 0 := funext fun x => by
        unfold op
        refine Finset.sum_eq_zero fun i _ => ?_
        have e1 : flux b a (fun _ => (0 : ℝ)) i = fun _ => 0 := funext fun y => by
          unfold flux
          exact Finset.sum_eq_zero fun j _ => by rw [dv_const, mul_zero]
        rw [e1, dv_const]
      rw [e]
      simp
    | succ m ih =>
      obtain ⟨u, hu, h1⟩ := ih
      have hr : SP b fun x => f x - op b a u x := hf.sub (op_sp ha hu)
      have hr0 : mn b (fun x => f x - op b a u x) = 0 := by
        rw [mn_sub hf.cp (op_sp ha hu).cp, hf0, mn_op ha hu, sub_zero]
      obtain ⟨v, hv, h2⟩ := h _ hr hr0
      refine ⟨fun x => u x + v x, hu.add hv, ?_⟩
      have e : (fun x => f x - op b a (fun y => u y + v y) x) =
          fun x => f x - op b a u x - op b a v x := funext fun x => by
        rw [op_add ha hu hv]
        ring
      rw [e]
      refine h2.trans ?_
      calc 1 / 2 * nn b (fun x => f x - op b a u x) ≤ 1 / 2 * ((1 / 2) ^ m * nn b f) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (1 / 2) ^ (m + 1) * nn b f := by rw [pow_succ]; ring
  have hN := nn_nonneg (b := b) f
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < nn b f + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨u, hu, h1⟩ := key m
  refine ⟨u, hu, h1.trans ?_⟩
  have h3 : (1 / 2 : ℝ) ^ m * (nn b f + 1) < ε := (lt_div_iff₀ (by linarith)).1 hm
  have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  nlinarith

theorem dens_step {a d : ι → ι → E → ℝ} (ha : ∀ i j, SP b (a i j)) (hd : ∀ i j, SP b (d i j))
    {C D s : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h1' : ∀ u, SP b u → h1 b u + h2 b u ≤ C * nn b (op b a u))
    (h2' : ∀ u, SP b u → nn b (op b d u) ≤ D * (h1 b u + h2 b u))
    (hs : s ^ 2 * (D * C) ≤ 1 / 16) (h : Dens b a) :
    Dens b fun i j y => a i j y + s * d i j y := by
  refine dens_of_half (fun i j => (ha i j).add ((SP.const s).mul (hd i j))) fun f hf hf0 => ?_
  have hN := nn_nonneg (b := b) f
  rcases hN.eq_or_lt with h0 | h0
  · -- take the zero function, through a small error
    refine ⟨fun _ => 0, SP.const 0, ?_⟩
    have e : ∀ x, op b (fun i j y => a i j y + s * d i j y) (fun _ => (0 : ℝ)) x = 0 := by
      intro x
      unfold op
      refine Finset.sum_eq_zero fun i _ => ?_
      have e1 : flux b (fun i j y => a i j y + s * d i j y) (fun _ => (0 : ℝ)) i = fun _ => 0 :=
        funext fun y => by
          unfold flux
          exact Finset.sum_eq_zero fun j _ => by rw [dv_const, mul_zero]
      rw [e1, dv_const]
    simp only [e, sub_zero]
    show nn b f ≤ 1 / 2 * nn b f
    rw [← h0]
    norm_num
  · obtain ⟨u, hu, k1⟩ := h f hf hf0 (nn b f / 16) (by linarith)
    refine ⟨u, hu, ?_⟩
    have hou := op_sp ha hu
    have hdu := op_sp hd hu
    have hr : SP b fun x => f x - op b a u x := hf.sub hou
    have e1 : (fun x => f x - op b (fun i j y => a i j y + s * d i j y) u x) =
        fun x => (f x - op b a u x) + -s * op b d u x := funext fun x => by
      rw [op_pert ha hd s hu]
      ring
    have k2 : nn b (op b a u) ≤ 2 * nn b f + 2 * nn b (fun x => -1 * (f x - op b a u x)) := by
      have e2 : op b a u = fun x => f x + -1 * (f x - op b a u x) := funext fun x => by ring
      conv_lhs => rw [e2]
      exact nn_add_le hf.cp ((CP.const _).mul hr.cp)
    rw [nn_cm] at k2
    have k3 : nn b (op b d u) ≤ D * (C * nn b (op b a u)) :=
      (h2' u hu).trans (mul_le_mul_of_nonneg_left (h1' u hu) hD)
    have k4 : s ^ 2 * nn b (op b d u) ≤ 1 / 16 * nn b (op b a u) := by
      calc s ^ 2 * nn b (op b d u) ≤ s ^ 2 * (D * (C * nn b (op b a u))) :=
            mul_le_mul_of_nonneg_left k3 (sq_nonneg s)
        _ = s ^ 2 * (D * C) * nn b (op b a u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (nn_nonneg _)
    rw [e1]
    refine (nn_add_le hr.cp ((CP.const _).mul hdu.cp)).trans ?_
    rw [nn_cm, neg_sq]
    linarith

/-- The method of continuity. -/
theorem dens_cont {a₀ a₁ : ι → ι → E → ℝ} {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (h₀ : Ell b l M a₀) (h₁ : Ell b l M a₁) (b₀ : ∀ i j x, |a₀ i j x| ≤ M)
    (b₁ : ∀ i j x, |a₁ i j x| ≤ M) (h : Dens b a₀) : Dens b a₁ := by
  let d : ι → ι → E → ℝ := fun i j x => a₁ i j x - a₀ i j x
  have hd : ∀ i j, SP b (d i j) := fun i j => (h₁.sp i j).sub (h₀.sp i j)
  let A : ℝ → ι → ι → E → ℝ := fun s i j x => a₀ i j x + s * d i j x
  have hA : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Ell b l M (A s) := by
    intro s hs0 hs1
    refine ⟨fun i j => (h₀.sp i j).add ((SP.const s).mul (hd i j)), fun x ξ => ?_,
      fun i j k x => ?_⟩
    · have e : ∑ i, ∑ j, ξ i * (A s i j x * ξ j) =
          (1 - s) * ∑ i, ∑ j, ξ i * (a₀ i j x * ξ j) + s * ∑ i, ∑ j, ξ i * (a₁ i j x * ξ j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        show ξ i * ((a₀ i j x + s * (a₁ i j x - a₀ i j x)) * ξ j) = _
        ring
      rw [e]
      have k0 := mul_le_mul_of_nonneg_left (h₀.low x ξ) (by linarith : 0 ≤ 1 - s)
      have k1 := mul_le_mul_of_nonneg_left (h₁.low x ξ) hs0
      nlinarith
    · have e : dv (b k) (A s i j) x = (1 - s) * dv (b k) (a₀ i j) x + s * dv (b k) (a₁ i j) x := by
        show dv (b k) (fun y => a₀ i j y + s * d i j y) x = _
        rw [dv_add (h₀.sp i j) ((SP.const s).mul (hd i j)), dv_cm (hd i j)]
        show _ + s * dv (b k) (fun y => a₁ i j y - a₀ i j y) x = _
        rw [dv_sub (h₁.sp i j) (h₀.sp i j)]
        ring
      rw [e]
      have k0 := abs_le.1 (h₀.up i j k x)
      have k1 := abs_le.1 (h₁.up i j k x)
      rw [abs_le]
      constructor <;> nlinarith
  obtain ⟨C, hC, hap⟩ := apriori b hl M
  have hdb : ∀ i j x, |d i j x| ≤ 2 * M := fun i j x => by
    have k0 := abs_le.1 (b₀ i j x)
    have k1 := abs_le.1 (b₁ i j x)
    show |a₁ i j x - a₀ i j x| ≤ _
    rw [abs_le]
    constructor <;> linarith
  have hdb' : ∀ i j k x, |dv (b k) (d i j) x| ≤ 2 * M := fun i j k x => by
    have k0 := abs_le.1 (h₀.up i j k x)
    have k1 := abs_le.1 (h₁.up i j k x)
    show |dv (b k) (fun y => a₁ i j y - a₀ i j y) x| ≤ _
    rw [dv_sub (h₁.sp i j) (h₀.sp i j), abs_le]
    constructor <;> linarith
  set D : ℝ := 4 * (Fintype.card ι : ℝ) ^ 3 * (2 * M) ^ 2 with hDdef
  have hD : 0 ≤ D := by positivity
  have hob : ∀ u, SP b u → nn b (op b d u) ≤ D * (h1 b u + h2 b u) := fun u hu =>
    op_bound hd (by linarith) hdb hdb' hu
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * (D * C) + 1)
  have hDC : 0 ≤ D * C := mul_nonneg hD hC.le
  have hm0 : (0 : ℝ) < m := by linarith
  have hs : (1 / (m : ℝ)) ^ 2 * (D * C) ≤ 1 / 16 := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have k : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    linarith
  have key : ∀ k : ℕ, k ≤ m → Dens b (A ((k : ℝ) / m)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have e : A (((0 : ℕ) : ℝ) / m) = a₀ := by
        funext i j x
        show a₀ i j x + ((0 : ℕ) : ℝ) / m * d i j x = a₀ i j x
        simp
      rw [e]
      exact h
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
      have hE := hA ((k : ℝ) / m) (by positivity) ((div_le_one hm0).2 (by linarith))
      have hstep := dens_step hE.sp hd hC.le hD (fun u hu => hap _ hE u hu) hob hs
        (ih (by omega))
      have e : A (((k + 1 : ℕ) : ℝ) / m) =
          fun i j y => A ((k : ℝ) / m) i j y + 1 / (m : ℝ) * d i j y := by
        funext i j x
        show a₀ i j x + ((k + 1 : ℕ) : ℝ) / m * d i j x =
          a₀ i j x + (k : ℝ) / m * d i j x + 1 / (m : ℝ) * d i j x
        push_cast
        ring
      rw [e]
      exact hstep
  have hfin := key m le_rfl
  have e : A ((m : ℝ) / m) = a₁ := by
    funext i j x
    show a₀ i j x + (m : ℝ) / m * (a₁ i j x - a₀ i j x) = a₁ i j x
    rw [div_self hm0.ne']
    ring
  rw [e] at hfin
  exact hfin

/-! ### The flat Laplacian -/

/-- The coefficients of the flat Laplacian. -/
def lap [DecidableEq ι] : ι → ι → E → ℝ := fun i j _ => if i = j then 1 else 0

theorem op_lap [DecidableEq ι] (u : E → ℝ) (x : E) :
    op b lap u x = ∑ i, dv (b i) (dv (b i) u) x := by
  unfold op
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext y
  unfold flux lap
  simp

theorem lap_sp [DecidableEq ι] (i j : ι) : SP b (lap (E := E) i j) := SP.const _

theorem pr_per (b : Basis ι ℝ E) (k : ι → ℤ) (x : E) :
    pr b (x + ∑ i, (k i : ℝ) • b i) = pr b x := by
  rw [pr_add]
  have e2 : pr b (∑ i, (k i : ℝ) • b i) = 0 := by
    funext i
    show ((b.repr (∑ i, (k i : ℝ) • b i) i : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [Basis.repr_sum_self]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k i, by simp⟩
  rw [e2, add_zero]

/-- The phase of a character. -/
noncomputable def phase (b : Basis ι ℝ E) (k : ι → ℤ) : E →L[ℝ] ℝ :=
  ∑ i, (2 * Real.pi * k i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
    (b.equivFunL : E →L[ℝ] ι → ℝ)

theorem phase_apply (k : ι → ℤ) (x : E) : phase b k x = ∑ i, 2 * Real.pi * k i * b.repr x i := by
  unfold phase
  rw [ContinuousLinearMap.sum_apply]
  rfl

theorem char_eq (k : ι → ℤ) (x : E) :
    UnitAddTorus.mFourier k (pr b x) = Complex.exp (Complex.I * (phase b k x : ℂ)) := by
  show ∏ i, fourier (k i) ((b.repr x i : ℝ) : AddCircle (1 : ℝ)) = _
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum, phase_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A real trigonometric monomial. -/
noncomputable def tr (b : Basis ι ℝ E) (k : ι → ℤ) (z : ℂ) (x : E) : ℝ :=
  (z * Complex.exp (Complex.I * (phase b k x : ℂ))).re

theorem tr_hd (z : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (z * Complex.exp (Complex.I * (t : ℂ))).re)
      (z * Complex.I * Complex.exp (Complex.I * (t : ℂ))).re t := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have h2 : HasDerivAt (fun t : ℝ => z * Complex.exp (Complex.I * (t : ℂ)))
      (z * (Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1))) t := h1.cexp.const_mul z
  have h3 := (Complex.reCLM.hasFDerivAt (x := z * Complex.exp (Complex.I * (t : ℂ)))).comp_hasDerivAt
    t h2
  have e : z * Complex.I * Complex.exp (Complex.I * (t : ℂ)) =
      z * (Complex.exp (Complex.I * (t : ℂ)) * (Complex.I * 1)) := by ring
  rw [e]
  exact h3

theorem tr_sp (k : ι → ℤ) (z : ℂ) : SP b (tr b k z) := by
  refine ⟨?_, fun m x => ?_⟩
  · unfold tr
    have h1 : ContDiff ℝ ∞ fun x : E => (phase b k x : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (phase b k).contDiff
    exact Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul h1).cexp)
  · unfold tr
    rw [← char_eq, ← char_eq, pr_per]

theorem tr_dv (k : ι → ℤ) (z : ℂ) (w x : E) :
    dv w (tr b k z) x = phase b k w * tr b k (z * Complex.I) x := by
  have h := (tr_hd z (phase b k x)).comp_hasFDerivAt x (phase b k).hasFDerivAt
  unfold dv
  have e : tr b k z = (fun t : ℝ => (z * Complex.exp (Complex.I * (t : ℂ))).re) ∘ phase b k := rfl
  rw [e, h.fderiv]
  show (z * Complex.I * Complex.exp (Complex.I * (phase b k x : ℂ))).re * phase b k w = _
  unfold tr
  ring

theorem phase_basis [DecidableEq ι] (k : ι → ℤ) (i : ι) : phase b k (b i) = 2 * Real.pi * k i := by
  rw [phase_apply, Finset.sum_eq_single i]
  · rw [Basis.repr_self, Finsupp.single_eq_same, mul_one]
  · intro j _ hj
    rw [Basis.repr_self, Finsupp.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem tr_neg (k : ι → ℤ) (z : ℂ) (x : E) :
    tr b k (z * Complex.I * Complex.I) x = -tr b k z x := by
  unfold tr
  rw [mul_assoc z, Complex.I_mul_I, mul_neg_one, neg_mul, Complex.neg_re]

theorem tr_solve [DecidableEq ι] (k : ι → ℤ) (z : ℂ) :
    ∃ (c : ℝ) (u : E → ℝ), SP b u ∧ ∀ x, tr b k z x = c + op b lap u x := by
  by_cases hk : k = 0
  · refine ⟨z.re, fun _ => 0, SP.const 0, fun x => ?_⟩
    rw [op_lap]
    have e : ∀ i, dv (b i) (dv (b i) fun _ : E => (0 : ℝ)) x = 0 := by
      intro i
      have e1 : dv (b i) (fun _ : E => (0 : ℝ)) = fun _ => 0 := funext fun y => dv_const 0 _ y
      rw [e1, dv_const]
    rw [Finset.sum_eq_zero fun i _ => e i, add_zero]
    unfold tr
    rw [phase_apply, hk]
    simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i, k i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hk (funext h)
    set S : ℝ := ∑ i, (2 * Real.pi * k i) ^ 2 with hS
    have hS0 : 0 < S := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i => (2 * Real.pi * (k i : ℝ)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
      have h1 : (k i₀ : ℝ) ≠ 0 := by exact_mod_cast hi₀
      have h2 := Real.pi_pos.ne'
      positivity
    refine ⟨0, fun x => -(1 / S) * tr b k z x, (SP.const _).mul (tr_sp k z), fun x => ?_⟩
    rw [op_lap]
    have e : ∀ i, dv (b i) (dv (b i) fun x => -(1 / S) * tr b k z x) x =
        (2 * Real.pi * k i) ^ 2 * (1 / S * tr b k z x) := by
      intro i
      have e1 : dv (b i) (fun x => -(1 / S) * tr b k z x) =
          fun y => (-(1 / S) * (2 * Real.pi * k i)) * tr b k (z * Complex.I) y := funext fun y => by
        rw [dv_cm (tr_sp k z), tr_dv, phase_basis]
        ring
      rw [e1, dv_cm (tr_sp k _), tr_dv, phase_basis, tr_neg]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, ← hS, zero_add]
    field_simp

theorem dens_lap [DecidableEq ι] : Dens b (lap (ι := ι) (E := E)) := by
  intro f hf hf0 ε hε
  have key : ∀ q ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))),
      ∀ z : ℂ, ∃ (c : ℝ) (u : E → ℝ), SP b u ∧ ∀ x, (z * q (pr b x)).re = c + op b lap u x := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q h =>
      obtain ⟨k, rfl⟩ := h
      intro z
      obtain ⟨c, u, hu, h⟩ := tr_solve (b := b) k z
      refine ⟨c, u, hu, fun x => ?_⟩
      rw [← h x, char_eq]
      rfl
    | zero =>
      intro z
      obtain ⟨c, u, hu, h⟩ := tr_solve (b := b) 0 0
      refine ⟨c, u, hu, fun x => ?_⟩
      rw [← h x]
      unfold tr
      simp
    | add q₁ q₂ _ _ h₁ h₂ =>
      intro z
      obtain ⟨c₁, u₁, hu₁, k₁⟩ := h₁ z
      obtain ⟨c₂, u₂, hu₂, k₂⟩ := h₂ z
      refine ⟨c₁ + c₂, fun x => u₁ x + u₂ x, hu₁.add hu₂, fun x => ?_⟩
      rw [op_add lap_sp hu₁ hu₂]
      have e : (z * (q₁ + q₂) (pr b x)).re = (z * q₁ (pr b x)).re + (z * q₂ (pr b x)).re := by
        rw [← Complex.add_re, ← mul_add]
        rfl
      rw [e, k₁, k₂]
      ring
    | smul a q _ h =>
      intro z
      obtain ⟨c, u, hu, k⟩ := h (z * a)
      refine ⟨c, u, hu, fun x => ?_⟩
      rw [← k x, mul_assoc]
      rfl
  let F : C(UnitAddTorus ι, ℂ) :=
    ⟨fun t => ((f (sc b t) : ℝ) : ℂ), Complex.continuous_ofReal.comp hf.cp.lift⟩
  have hF : F ∈ closure (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι))) :
      Set C(UnitAddTorus ι, ℂ)) := by
    have h : F ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).topologicalClosure :=
      by
        rw [UnitAddTorus.span_mFourier_closure_eq_top]
        trivial
    exact h
  set δ : ℝ := min 1 (ε / 4) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 hF δ hδ0
  obtain ⟨c, u, hu, h⟩ := key q hq 1
  have h3 : ∀ x, |f x - (c + op b lap u x)| ≤ δ := by
    intro x
    rw [← h x, one_mul]
    have h4 : ‖F (pr b x) - q (pr b x)‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (ContinuousMap.dist_apply_le_dist (pr b x)).trans hd.le
    have h5 : F (pr b x) = ((f x : ℝ) : ℂ) :=
      congrArg (fun r : ℝ => (r : ℂ)) (hf.per.congr (pr_sc b (pr b x)))
    rw [h5] at h4
    have h6 := (Complex.abs_re_le_norm _).trans h4
    rwa [Complex.sub_re, Complex.ofReal_re] at h6
  have hou : SP b (op b lap u) := op_sp lap_sp hu
  have hc : |c| ≤ δ := by
    have e : mn b (fun x => f x - (c + op b lap u x)) = -c := by
      rw [mn_sub hf.cp ((CP.const _).add hou.cp), mn_add (CP.const _) hou.cp, mn_const, hf0,
        mn_op lap_sp hu]
      ring
    have hcp : CP b fun x => f x - (c + op b lap u x) := hf.cp.sub ((CP.const _).add hou.cp)
    have k1 := mn_mono hcp (CP.const δ) fun x => (abs_le.1 (h3 x)).2
    have k2 := mn_mono (CP.const (-δ)) hcp fun x => (abs_le.1 (h3 x)).1
    rw [e, mn_const] at k1
    rw [e, mn_const] at k2
    rw [abs_le]
    constructor <;> linarith
  refine ⟨u, hu, ?_⟩
  have k3 : nn b (fun x => f x - op b lap u x) ≤ mn b fun _ => (2 * δ) ^ 2 := by
    refine mn_mono (hf.cp.sub hou.cp).sq (CP.const _) fun x => ?_
    have k4 := abs_le.1 (h3 x)
    have k5 := abs_le.1 hc
    show (f x - op b lap u x) ^ 2 ≤ (2 * δ) ^ 2
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_le]
    constructor <;> linarith
  rw [mn_const] at k3
  refine k3.trans ?_
  have k6 : δ ≤ 1 := min_le_left _ _
  have k7 : δ ≤ ε / 4 := min_le_right _ _
  nlinarith

/-- Approximate solutions for elliptic coefficients. -/
theorem dens_ell {a : ι → ι → E → ℝ} {l : ℝ} (hl : 0 < l) (ha : ∀ i j, SP b (a i j))
    (hlow : ∀ (x : E) (ξ : ι → ℝ), l * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, ξ i * (a i j x * ξ j)) :
    Dens b a := by
  classical
  have h1 : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |a i j x| ≤ C := fun i j => (ha i j).cp.bdd
  have h2 : ∀ i j k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |dv (b k) (a i j) x| ≤ C := fun i j k =>
    ((ha i j).dv (b k)).cp.bdd
  choose C₁ hC₁ hb₁ using h1
  choose C₂ hC₂ hb₂ using h2
  set M : ℝ := 1 + ∑ i, ∑ j, C₁ i j + ∑ i, ∑ j, ∑ k, C₂ i j k with hMdef
  have s1 : 0 ≤ ∑ i, ∑ j, C₁ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC₁ i j
  have s2 : 0 ≤ ∑ i, ∑ j, ∑ k, C₂ i j k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC₂ i j k
  have hM : 0 ≤ M := by linarith
  have le1 : ∀ i j, C₁ i j ≤ M := by
    intro i j
    have k1 : C₁ i j ≤ ∑ j, C₁ i j :=
      Finset.single_le_sum (f := fun j => C₁ i j) (fun j _ => hC₁ i j) (Finset.mem_univ j)
    have k2 : ∑ j, C₁ i j ≤ ∑ i, ∑ j, C₁ i j :=
      Finset.single_le_sum (f := fun i => ∑ j, C₁ i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC₁ i j) (Finset.mem_univ i)
    linarith
  have le2 : ∀ i j k, C₂ i j k ≤ M := by
    intro i j k
    have k0 : C₂ i j k ≤ ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun k => C₂ i j k) (fun k _ => hC₂ i j k) (Finset.mem_univ k)
    have k1 : ∑ k, C₂ i j k ≤ ∑ j, ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun j => ∑ k, C₂ i j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hC₂ i j k) (Finset.mem_univ j)
    have k2 : ∑ j, ∑ k, C₂ i j k ≤ ∑ i, ∑ j, ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun i => ∑ j, ∑ k, C₂ i j k)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC₂ i j k)
        (Finset.mem_univ i)
    linarith
  set l' : ℝ := min l 1 with hl'
  have hl0 : 0 < l' := lt_min hl one_pos
  refine dens_cont (a₀ := lap) (a₁ := a) (l := l') (M := M) hl0 hM ?_ ?_ ?_ ?_ dens_lap
  · refine ⟨lap_sp, fun x ξ => ?_, fun i j k x => ?_⟩
    · have e : ∑ i, ∑ j, ξ i * (lap (E := E) i j x * ξ j) = ∑ i, ξ i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold lap
        simp [sq]
      rw [e]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => sq_nonneg _) (min_le_right _ _)
    · have e : dv (b k) (lap (E := E) i j) x = 0 := dv_const _ _ _
      rw [e, abs_zero]
      exact hM
  · exact ⟨ha, fun x ξ => (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hlow x ξ),
      fun i j k x => (hb₂ i j k x).trans (le2 i j k)⟩
  · intro i j x
    unfold lap
    split_ifs
    · rw [abs_one]
      linarith
    · rw [abs_zero]
      exact hM
  · exact fun i j x => (hb₁ i j x).trans (le1 i j)

end solve

/-! ### Traces -/

section traces
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]

/-- The trace of a continuous endomorphism. -/
noncomputable def trc (f : E →L[ℝ] E) : ℝ := LinearMap.trace ℝ E (f : E →ₗ[ℝ] E)

theorem trc_add (f g : E →L[ℝ] E) : trc (f + g) = trc f + trc g := by
  unfold trc
  rw [ContinuousLinearMap.toLinearMap_add, map_add]

theorem trc_sub (f g : E →L[ℝ] E) : trc (f - g) = trc f - trc g := by
  unfold trc
  rw [ContinuousLinearMap.toLinearMap_sub, map_sub]

theorem trc_smul (c : ℝ) (f : E →L[ℝ] E) : trc (c • f) = c * trc f := by
  unfold trc
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

theorem trc_comm (f g : E →L[ℝ] E) : trc (f.comp g) = trc (g.comp f) :=
  LinearMap.trace_mul_comm ℝ (f : E →ₗ[ℝ] E) (g : E →ₗ[ℝ] E)

/-- The coordinate functionals. -/
noncomputable def co (b : Basis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (b.equivFunL : E →L[ℝ] ι → ℝ)

theorem co_apply (b : Basis ι ℝ E) (i : ι) (x : E) : co b i x = b.repr x i := rfl

theorem sum_co (b : Basis ι ℝ E) (x : E) : ∑ i, co b i x • b i = x := b.sum_repr x

theorem trc_eq (b : Basis ι ℝ E) (f : E →L[ℝ] E) : trc f = ∑ i, co b i (f (b i)) := by
  classical
  unfold trc
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

theorem trc_r1 (b : Basis ι ℝ E) (φ : E →L[ℝ] ℝ) (z : E) : trc (φ.smulRight z) = φ z := by
  rw [trc_eq b]
  conv_rhs => rw [← sum_co b z, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem bil_sum (B : E →L[ℝ] E →L[ℝ] ℝ) (s t : ι → ℝ) (y z : ι → E) :
    B (∑ i, s i • y i) (∑ j, t j • z j) = ∑ i, ∑ j, s i * t j * B (y i) (z j) := by
  have h1 : B (∑ i, s i • y i) = ∑ i, s i • B (y i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  show s i * B (y i) (∑ j, t j • z j) = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The pointwise algebra of the Bochner formula. `A` is the derivative of the vector field `X`,
`H` its second derivative, `G` the connection and `K` the derivative of the connection. -/
theorem boch_a (b : Basis ι ℝ E) (X : E) (A : E →L[ℝ] E) (H G : E →L[ℝ] E →L[ℝ] E)
    (K : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (hH : ∀ v w, H v w = H w v) (hG : ∀ v w, G v w = G w v)
    (hK : ∀ z v w, K z v w = K z w v) (S : E →L[ℝ] E) (hS : S = A + G X)
    (T₁ T₃ R : E →L[ℝ] E)
    (h₁ : ∀ v, T₁ v = H v X + K v X X + G (A v) X)
    (h₃ : ∀ w, T₃ w = H X w + K X X w + G (A X) w)
    (hR : ∀ v, R v = K v X X - K X v X + G v (G X X) - G X (G v X)) :
    trc T₁ + trc (S.comp A) - trc T₃ - trc S * trc A + trc (G (S X - trc S • X)) =
      trc R + trc (S.comp S) - trc S ^ 2 := by
  have e₁ : T₁ = H X + (K.flip X).flip X + (G X).comp A := by
    ext v
    rw [h₁]
    show _ = H X v + K v X X + G X (A v)
    rw [hH v X, hG (A v) X]
  have e₃ : T₃ = H X + K X X + G (A X) := by
    ext w
    rw [h₃]
    rfl
  have eR : R = (K.flip X).flip X - K X X + G (G X X) - (G X).comp (G X) := by
    ext v
    rw [hR]
    show _ = K v X X - K X X v + G (G X X) v - G X (G X v)
    rw [hK X v X, hG v (G X X), hG v X]
  have eG : G (S X - trc S • X) = G (A X) + G (G X X) - trc S • G X := by
    rw [hS, map_sub, map_smul]
    show G (A X + G X X) - _ = _
    rw [map_add]
  have k1 : trc (S.comp S) = trc (S.comp A) + (trc ((G X).comp A) + trc ((G X).comp (G X))) := by
    have k2 : S.comp S = S.comp A + S.comp (G X) := by
      conv_lhs => rw [hS]
      conv_rhs => rw [hS]
      ext v
      show A (A v + G X v) + G X (A v + G X v) = _
      show _ = (A (A v) + G X (A v)) + (A (G X v) + G X (G X v))
      rw [map_add, map_add]
      abel
    have k3 : S.comp (G X) = A.comp (G X) + (G X).comp (G X) := by
      rw [hS]
      rfl
    rw [k2, trc_add, k3, trc_add, trc_comm A (G X)]
  have k4 : trc S = trc A + trc (G X) := by rw [hS, trc_add]
  rw [k1, e₁, e₃, eR, eG]
  simp only [trc_add, trc_sub, trc_smul]
  have k5 : trc S ^ 2 = trc S * trc A + trc S * trc (G X) := by
    rw [sq]
    conv_lhs => rw [k4]
    rw [k4]
    ring
  rw [k5]
  ring

/-- For an endomorphism which is self-adjoint for a positive definite form, `tr T² ≥ 0`. -/
theorem trc_sq_nonneg [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, g u v = g v u)
    (hp : ∀ u, u ≠ 0 → 0 < g u u) (T : E →L[ℝ] E) (hT : ∀ u v, g (T u) v = g (T v) u) :
    0 ≤ trc (T.comp T) := by
  classical
  let B : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun u v => g u v) (fun u u' v => by simp) (fun c u v => by simp)
      (fun u v v' => by simp) (fun c u v => by simp)
  have hB : ∀ u v, B u v = g u v := fun u v => rfl
  have hsymm : LinearMap.IsSymm B := LinearMap.isSymm_def.2 fun u v => hs u v
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have he' : ∀ i j, i ≠ j → g (e i) (e j) = 0 := fun i j hij => by
    show B (e i) (e j) = 0
    exact he hij
  have hpos : ∀ i, 0 < g (e i) (e i) := fun i => hp _ (e.ne_zero i)
  have hco : ∀ i z, g z (e i) = co e i z * g (e i) (e i) := by
    intro i z
    have h0 : g z = ∑ j, co e j z • g (e j) := by
      conv_lhs => rw [← sum_co e z, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [h0, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
    · rfl
    · intro j _ hj
      show co e j z * g (e j) (e i) = 0
      rw [he' j i hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hT2 : ∀ i j, co e i (T (e j)) * g (e i) (e i) = co e j (T (e i)) * g (e j) (e j) := by
    intro i j
    rw [← hco, ← hco, hT]
  rw [trc_eq e]
  refine Finset.sum_nonneg fun i _ => ?_
  show 0 ≤ co e i (T (T (e i)))
  conv_rhs => rw [← sum_co e (T (e i)), map_sum, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  have h1 := hT2 i j
  have h2 : co e j (T (e i)) * co e i (T (e j)) * g (e i) (e i) =
      co e j (T (e i)) ^ 2 * g (e j) (e j) := by
    rw [mul_assoc, h1]
    ring
  have h3 : 0 ≤ co e j (T (e i)) * co e i (T (e j)) * g (e i) (e i) := by
    rw [h2]
    exact mul_nonneg (sq_nonneg _) (hpos j).le
  exact nonneg_of_mul_nonneg_left h3 (hpos i)

/-- The entries of a self-adjoint endomorphism are bounded by `tr S²`. -/
theorem ent_b (b : Basis ι ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ u v, g u v = g v u)
    (hp : ∀ u, u ≠ 0 → 0 < g u u) (S : E →L[ℝ] E) (hS : ∀ u v, g (S u) v = g (S v) u) (v w : E) :
    (g (S v) w) ^ 2 ≤ (g v w ^ 2 + g v v * g w w) / 2 * trc (S.comp S) := by
  haveI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let R : E →L[ℝ] E := (g v).smulRight w + (g w).smulRight v
  have hR : ∀ u, R u = g v u • w + g w u • v := fun u => rfl
  have h1 : ∀ t : ℝ, 0 ≤ trc (R.comp R) * (t * t) + 2 * trc (S.comp R) * t + trc (S.comp S) := by
    intro t
    have h2 := trc_sq_nonneg g hs hp (S + t • R) (fun x y => by
      show g (S x + t • R x) y = g (S y + t • R y) x
      rw [map_add, map_add, map_smul, map_smul, hR, hR]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
        smul_eq_mul]
      rw [hS x y]
      ring)
    have h3 : (S + t • R).comp (S + t • R) =
        (S.comp S + t • S.comp R) + (t • R.comp S + (t * t) • R.comp R) := by
      ext x
      show S (S x + t • R x) + t • R (S x + t • R x) =
        (S (S x) + t • S (R x)) + (t • R (S x) + (t * t) • R (R x))
      rw [map_add, map_add, map_smul, map_smul, smul_add, smul_smul]
    rw [h3, trc_add, trc_add, trc_add, trc_smul, trc_smul, trc_smul, trc_comm R S] at h2
    linarith
  have h4 := discrim_le_zero h1
  have h5 : trc (S.comp R) = 2 * g (S v) w := by
    have h6 : S.comp R = (g v).smulRight (S w) + (g w).smulRight (S v) := by
      ext x
      show S (g v x • w + g w x • v) = g v x • S w + g w x • S v
      rw [map_add, map_smul, map_smul]
    rw [h6, trc_add, trc_r1 b, trc_r1 b, hs v, hs w, hS w v]
    ring
  have h7 : trc (R.comp R) = 2 * (g v w ^ 2 + g v v * g w w) := by
    have h8 : R.comp R = (g v).smulRight (R w) + (g w).smulRight (R v) := by
      ext x
      show R (g v x • w + g w x • v) = g v x • R w + g w x • R v
      rw [map_add, map_smul, map_smul]
    rw [h8, trc_add, trc_r1 b, trc_r1 b, hR, hR]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [hs w v]
    ring
  rw [h5, h7] at h4
  unfold discrim at h4
  nlinarith

end traces

/-! ### The Levi-Civita connection -/

section connection
open OMA.S_mo_450841
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable {Λ : Submodule ℤ E} (m : TorusMetric E Λ) (b : Basis ι ℝ E)

/-- The basis consists of lattice vectors. -/
def InL (b : Basis ι ℝ E) (Λ : Submodule ℤ E) : Prop := ∀ i, b i ∈ Λ

variable {b}

theorem InL.sum (h : InL b Λ) (k : ι → ℤ) : ∑ i, (k i : ℝ) • b i ∈ Λ :=
  Submodule.sum_mem _ fun i _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact Λ.smul_mem _ (h i)

theorem g_sp (h : InL b Λ) : SP b m.g := ⟨m.smooth, fun k x => m.periodic _ (h.sum k) x⟩

theorem g_inj (x : E) {u v : E} (h : m.g x u = m.g x v) : u = v := by
  by_contra hne
  have h1 := m.pos x (u - v) (sub_ne_zero.2 hne)
  have h2 : m.g x (u - v) = 0 := by rw [map_sub, h, sub_self]
  rw [h2] at h1
  exact lt_irrefl _ h1

theorem g_inv [FiniteDimensional ℝ E] (x : E) : (m.g x).IsInvertible := by
  have h1 : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  let e : E ≃ₗ[ℝ] (E →L[ℝ] ℝ) :=
    LinearMap.linearEquivOfInjective (m.g x : E →ₗ[ℝ] (E →L[ℝ] ℝ)) (fun u v h => g_inj m x h) h1
  exact ⟨e.toContinuousLinearEquiv, by ext u v; rfl⟩

/-- The vector dual to a covector. -/
noncomputable def shp (x : E) : (E →L[ℝ] ℝ) →L[ℝ] E := (m.g x).inverse

theorem g_shp [FiniteDimensional ℝ E] (x : E) (φ : E →L[ℝ] ℝ) : m.g x (shp m x φ) = φ :=
  (((g_inv m x).inverse_apply_eq (x := shp m x φ) (y := φ)).1 rfl).symm

theorem shp_sp [FiniteDimensional ℝ E] (h : InL b Λ) : SP b (shp m) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun k x => ?_⟩
  · exact ((g_inv m x).contDiffAt_map_inverse (n := ∞)).comp x m.smooth.contDiffAt
  · unfold shp
    rw [(g_sp m h).per k x]

theorem kos_apply (x u v w : E) : m.koszul x u v w = 1 / 2 * (fderiv ℝ m.g x u v w +
    fderiv ℝ m.g x v u w - fderiv ℝ m.g x w u v) := by
  have h : m.koszul x u v w = 1 / 2 * (fderiv ℝ m.g x u v w + fderiv ℝ m.g x v u w) +
      -1 / 2 * fderiv ℝ m.g x w u v := rfl
  rw [h]
  ring

theorem chr_apply (x u v : E) : m.christoffel x u v = shp m x (m.koszul x u v) := rfl

theorem g_chr [FiniteDimensional ℝ E] (x u v w : E) :
    m.g x (m.christoffel x u v) w = 1 / 2 * (fderiv ℝ m.g x u v w +
      fderiv ℝ m.g x v u w - fderiv ℝ m.g x w u v) := by
  rw [chr_apply, g_shp, kos_apply]

theorem g_diff (x : E) : DifferentiableAt ℝ m.g x :=
  m.smooth.contDiffAt.differentiableAt (by decide)

theorem apply_fd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {f' : E →L[ℝ] F →L[ℝ] G} {x : E}
    (h : HasFDerivAt f f' x) (v : F) :
    HasFDerivAt (fun y => f y v) ((ContinuousLinearMap.apply ℝ G v).comp f') x :=
  (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x h

theorem dg_fd (x u v : E) : HasFDerivAt (fun y => m.g y u v)
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).comp (fderiv ℝ m.g x))) x :=
  apply_fd (apply_fd (g_diff m x).hasFDerivAt u) v

theorem dg_symm (x w u v : E) : fderiv ℝ m.g x w u v = fderiv ℝ m.g x w v u := by
  have h1 := dg_fd m x u v
  have h2 := dg_fd m x v u
  have e : (fun y => m.g y u v) = fun y => m.g y v u := funext fun y => m.symm y u v
  rw [e] at h1
  exact congrArg (fun L : E →L[ℝ] ℝ => L w) (h1.unique h2)

theorem chr_symm [FiniteDimensional ℝ E] (x u v : E) :
    m.christoffel x u v = m.christoffel x v u := by
  apply g_inj m x
  ext w
  rw [g_chr, g_chr, dg_symm m x w u v]
  ring

/-- The connection is metric. -/
theorem compat [FiniteDimensional ℝ E] (x v u w : E) :
    fderiv ℝ m.g x v u w = m.g x (m.christoffel x v u) w + m.g x u (m.christoffel x v w) := by
  rw [m.symm x u, g_chr, g_chr, dg_symm m x v w u, dg_symm m x w v u, dg_symm m x u v w]
  ring

theorem clm_sp [FiniteDimensional ℝ E] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G}
    (h : ∀ v, SP b fun x => f x v) : SP b f :=
  ⟨contDiff_clm_apply_iff.2 fun v => (h v).smooth, fun k x => by
    ext v
    exact (h v).per k x⟩

theorem chr_sp [FiniteDimensional ℝ E] (h : InL b Λ) : SP b m.christoffel := by
  have hg := (g_sp m h).fderiv
  have h1 : ∀ u v w, SP b fun x => fderiv ℝ m.g x u v w := fun u v w =>
    ((hg.clm_apply (SP.const u)).clm_apply (SP.const v)).clm_apply (SP.const w)
  refine clm_sp fun u => clm_sp fun v => ?_
  have h2 : SP b fun x => m.koszul x u v := clm_sp fun w => by
    simp only [kos_apply]
    exact (SP.const (1 / 2 : ℝ)).mul (((h1 u v w).add (h1 v u w)).sub (h1 w u v))
  exact (shp_sp m h).clm_apply h2

theorem dchr_symm [FiniteDimensional ℝ E] (h : InL b Λ) (x z u v : E) :
    fderiv ℝ m.christoffel x z u v = fderiv ℝ m.christoffel x z v u := by
  have h0 : ∀ u v, HasFDerivAt (fun y => m.christoffel y u v)
      ((ContinuousLinearMap.apply ℝ E v).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] E) u).comp (fderiv ℝ m.christoffel x))) x :=
    fun u v => apply_fd (apply_fd ((chr_sp m h).diff x).hasFDerivAt u) v
  have h1 := h0 u v
  have h2 := h0 v u
  have e : (fun y => m.christoffel y u v) = fun y => m.christoffel y v u :=
    funext fun y => chr_symm m y u v
  rw [e] at h1
  exact congrArg (fun L : E →L[ℝ] E => L z) (h1.unique h2)

/-! ### The volume density -/

variable [DecidableEq ι]

/-- The Gram matrix of the metric. -/
noncomputable def gm (b : Basis ι ℝ E) (x : E) : Matrix ι ι ℝ := Matrix.of fun i j => m.g x (b i) (b j)

/-- The volume density. -/
noncomputable def rho (b : Basis ι ℝ E) (x : E) : ℝ := Real.sqrt (gm m b x).det

theorem gm_det_pos (x : E) : 0 < (gm m b x).det := by
  refine Matrix.PosDef.det_pos (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_)
  · ext i j
    show star (m.g x (b j) (b i)) = m.g x (b i) (b j)
    rw [star_trivial, m.symm]
  · have e : star y ⬝ᵥ (gm m b x).mulVec y = m.g x (∑ i, y i • b i) (∑ j, y j • b j) := by
      rw [bil_sum]
      show ∑ i, star (y i) * ∑ j, m.g x (b i) (b j) * y j = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine m.pos x _ fun h0 => hy ?_
    funext i
    have h1 := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at h1
    exact h1 y h0 i

theorem rho_pos (x : E) : 0 < rho m b x := Real.sqrt_pos.2 (gm_det_pos m x)

theorem gm_det_sp (h : InL b Λ) : SP b fun x => (gm m b x).det := by
  have h1 : ∀ i j, SP b fun x => gm m b x i j := fun i j =>
    ((g_sp m h).clm_apply (SP.const (b i))).clm_apply (SP.const (b j))
  have e : (fun x => (gm m b x).det) =
      fun x => ∑ s : Equiv.Perm ι, ((Equiv.Perm.sign s : ℤ) : ℝ) * ∏ i, gm m b x (s i) i :=
    funext fun x => Matrix.det_apply' _
  rw [e]
  refine SP.sum _ fun s _ => (SP.const _).mul ⟨?_, fun k x => ?_⟩
  · exact contDiff_prod fun i _ => (h1 (s i) i).smooth
  · exact Finset.prod_congr rfl fun i _ => (h1 (s i) i).per k x

theorem rho_sp (h : InL b Λ) : SP b (rho m b) :=
  ⟨(gm_det_sp m h).smooth.sqrt fun x => (gm_det_pos m x).ne', fun k x =>
    congrArg Real.sqrt ((gm_det_sp m h).per k x)⟩

/-- Jacobi's formula for the Gram determinant. -/
theorem gm_det_deriv [FiniteDimensional ℝ E] (h : InL b Λ) (x v : E) :
    fderiv ℝ (fun y => (gm m b y).det) x v = 2 * (gm m b x).det * trc (m.christoffel x v) := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    ⟨(Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap,
      Continuous.matrix_det continuous_id⟩
  have hD : ∀ M : Matrix ι ι ℝ, D M = M.det := fun M => rfl
  have hrow : ∀ i, HasFDerivAt (fun y => (fun j => m.g y (b i) (b j) : ι → ℝ))
      (ContinuousLinearMap.pi fun j => (ContinuousLinearMap.apply ℝ ℝ (b j)).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).comp (fderiv ℝ m.g x))) x :=
    fun i => hasFDerivAt_pi.2 fun j => dg_fd m x (b i) (b j)
  have h1 := HasFDerivAt.multilinear_comp (f := D) hrow
  have h2 : (fun y => (gm m b y).det) = fun y => D fun i => (fun j => m.g y (b i) (b j) : ι → ℝ) :=
    rfl
  rw [h2, h1.fderiv, ContinuousLinearMap.sum_apply]
  let C : Matrix ι ι ℝ := Matrix.of fun i j => co b i (m.christoffel x v (b j))
  let M : Matrix ι ι ℝ := gm m b x
  have hC : trc (m.christoffel x v) = C.trace := by
    rw [trc_eq b]
    rfl
  let M' : Matrix ι ι ℝ := Matrix.of fun i j => fderiv ℝ m.g x v (b i) (b j)
  have hM' : M' = C.transpose * M + M * C := by
    ext i j
    show fderiv ℝ m.g x v (b i) (b j) = _
    rw [compat, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    congr 1
    · have h0 : m.g x (m.christoffel x v (b i)) =
          ∑ k, co b k (m.christoffel x v (b i)) • m.g x (b k) := by
        conv_lhs => rw [← sum_co b (m.christoffel x v (b i)), map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      rw [h0, ContinuousLinearMap.sum_apply]
      rfl
    · conv_lhs => rw [← sum_co b (m.christoffel x v (b j)), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
  have h3 : ∀ i, (M.updateRow i (M' i)).det = (M' * M.adjugate) i i := by
    intro i
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose, Matrix.mul_apply]
    show ∑ j, M.adjugate j i * M' i j = ∑ j, M' i j * M.adjugate j i
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h4 : ∑ i, (M.updateRow i (M' i)).det = 2 * M.det * C.trace := by
    calc ∑ i, (M.updateRow i (M' i)).det = (M' * M.adjugate).trace :=
          Finset.sum_congr rfl fun i _ => h3 i
      _ = (C.transpose * (M * M.adjugate)).trace + (M.adjugate * M * C).trace := by
          rw [hM', Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc C.transpose]
          congr 1
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul,
            Matrix.trace_transpose, smul_eq_mul]
          ring
  rw [hC, ← h4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

theorem rho_deriv [FiniteDimensional ℝ E] (h : InL b Λ) (x v : E) :
    fderiv ℝ (rho m b) x v = rho m b x * trc (m.christoffel x v) := by
  have h1 : HasFDerivAt (rho m b)
      ((1 / (2 * Real.sqrt (gm m b x).det)) • fderiv ℝ (fun y => (gm m b y).det) x) x :=
    ((gm_det_sp m h).diff x).hasFDerivAt.sqrt (gm_det_pos m x).ne'
  rw [h1.fderiv, ContinuousLinearMap.smul_apply, gm_det_deriv m h, smul_eq_mul]
  have h2 := rho_pos (b := b) m x
  have h3 : (gm m b x).det = rho m b x ^ 2 := (Real.sq_sqrt (gm_det_pos m x).le).symm
  show 1 / (2 * rho m b x) * _ = _
  rw [h3]
  field_simp

end connection

/-! ### The integrated Bochner formula -/

section bochner
open OMA.S_mo_450841
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable [DecidableEq ι] [FiniteDimensional ℝ E]
variable {Λ : Submodule ℤ E} (m : TorusMetric E Λ) {b : Basis ι ℝ E}

theorem co_fd {Z : E → E} {Z' : E →L[ℝ] E} {x : E} (h : HasFDerivAt Z Z' x) (i : ι) :
    HasFDerivAt (fun y => co b i (Z y)) ((co b i).comp Z') x := (co b i).hasFDerivAt.comp x h

/-- The mean of a divergence vanishes. -/
theorem mn_div {Z : E → E} (hZ : SP b Z) : mn b (fun x => trc (fderiv ℝ Z x)) = 0 := by
  have h1 : ∀ i, SP b fun y => co b i (Z y) := fun i => hZ.comp (co b i).contDiff
  have e : (fun x => trc (fderiv ℝ Z x)) = fun x => ∑ i, dv (b i) (fun y => co b i (Z y)) x := by
    funext x
    rw [trc_eq b]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold dv
    rw [(co_fd (hZ.diff x).hasFDerivAt i).fderiv]
    rfl
  rw [e, mn_sum Finset.univ fun i _ => ((h1 i).dv (b i)).cp]
  exact Finset.sum_eq_zero fun i _ => mn_dv (h1 i) (b i)

/-- The trace as a continuous functional. -/
noncomputable def tL (b : Basis ι ℝ E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (co b i).comp (ContinuousLinearMap.apply ℝ E (b i))

theorem tL_apply (f : E →L[ℝ] E) : tL b f = trc f := by
  unfold tL
  rw [ContinuousLinearMap.sum_apply, trc_eq b]
  rfl

theorem trc_sp {f : E → E →L[ℝ] E} (hf : SP b f) : SP b fun x => trc (f x) := by
  have e : (fun x => trc (f x)) = fun x => tL b (f x) := funext fun x => (tL_apply (f x)).symm
  rw [e]
  exact hf.comp (tL b).contDiff

/-- The covariant derivative of the vector field `X`. -/
noncomputable def cov (X : E → E) (x : E) : E →L[ℝ] E := fderiv ℝ X x + m.christoffel x (X x)

theorem cov_sp (h : InL b Λ) {X : E → E} (hX : SP b X) : SP b (cov m X) :=
  hX.fderiv.add ((chr_sp m h).clm_apply hX)

/-- The derivative of the covariant derivative. -/
noncomputable def dcov (X : E → E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (fderiv ℝ X) x + ((m.christoffel x).comp (fderiv ℝ X x) +
    (fderiv ℝ m.christoffel x).flip (X x))

theorem cov_fd (h : InL b Λ) {X : E → E} (hX : SP b X) (x : E) :
    HasFDerivAt (cov m X) (dcov m X x) x :=
  (hX.fderiv.diff x).hasFDerivAt.add
    (((chr_sp m h).diff x).hasFDerivAt.clm_apply (hX.diff x).hasFDerivAt)

theorem snd_symm {X : E → E} (hX : SP b X) (x v w : E) :
    fderiv ℝ (fderiv ℝ X) x v w = fderiv ℝ (fderiv ℝ X) x w v := by
  have h3 : IsSymmSndFDerivAt ℝ X x := by
    refine (hX.smooth.contDiffAt).isSymmSndFDerivAt ?_
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  exact h3 v w

/-- `div (ρ X) = ρ tr (∇ X)`. -/
theorem div_rho (h : InL b Λ) {X : E → E} (hX : SP b X) (x : E) :
    trc (fderiv ℝ (fun y => rho m b y • X y) x) = rho m b x * trc (cov m X x) := by
  have h1 := ((rho_sp m h).diff x).hasFDerivAt.smul (hX.diff x).hasFDerivAt
  have h2 : fderiv ℝ (fun y => rho m b y • X y) x =
      rho m b x • fderiv ℝ X x + (fderiv ℝ (rho m b) x).smulRight (X x) := h1.fderiv
  rw [h2, trc_add, trc_smul, trc_r1 b, rho_deriv m h]
  unfold cov
  rw [trc_add]
  ring

theorem boch_i (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) {X : E → E} (hX : SP b X) :
    mn b (fun x => rho m b x * trc ((cov m X x).comp (cov m X x))) =
      mn b (fun x => rho m b x * trc (cov m X x) ^ 2) := by
  have hS := cov_sp m h hX
  have ht := trc_sp hS
  have hr := rho_sp m h
  let Y : E → E := fun x => cov m X x (X x) - trc (cov m X x) • X x
  have hY : SP b Y := (hS.clm_apply hX).sub (ht.smul hX)
  have h0 := mn_div (hr.smul hY)
  have e : (fun x => trc (fderiv ℝ (fun y => rho m b y • Y y) x)) = fun x =>
      rho m b x * trc ((cov m X x).comp (cov m X x)) - rho m b x * trc (cov m X x) ^ 2 := by
    funext x
    have k1 := (hX.diff x).hasFDerivAt
    have k2 := cov_fd m h hX x
    have k3 : HasFDerivAt (fun y => trc (cov m X y)) ((tL b).comp (dcov m X x)) x := by
      have k4 := (tL b).hasFDerivAt.comp x k2
      have k5 : (fun y => trc (cov m X y)) = ⇑(tL b) ∘ cov m X :=
        funext fun y => (tL_apply (cov m X y)).symm
      rw [k5]
      exact k4
    have k6 : fderiv ℝ Y x = ((cov m X x).comp (fderiv ℝ X x) + (dcov m X x).flip (X x)) -
        (trc (cov m X x) • fderiv ℝ X x + ((tL b).comp (dcov m X x)).smulRight (X x)) :=
      ((k2.clm_apply k1).sub (k3.smul k1)).fderiv
    have k7 := boch_a b (X x) (fderiv ℝ X x) (fderiv ℝ (fderiv ℝ X) x) (m.christoffel x)
      (fderiv ℝ m.christoffel x) (snd_symm hX x) (chr_symm m x) (dchr_symm m h x)
      (cov m X x) rfl ((dcov m X x).flip (X x)) (dcov m X x (X x)) (m.curvature x (X x) (X x))
      (fun v => by
        show fderiv ℝ (fderiv ℝ X) x v (X x) + (m.christoffel x (fderiv ℝ X x v) (X x) +
          fderiv ℝ m.christoffel x v (X x) (X x)) = _
        abel)
      (fun w => by
        show fderiv ℝ (fderiv ℝ X) x (X x) w + (m.christoffel x (fderiv ℝ X x (X x)) w +
          fderiv ℝ m.christoffel x (X x) (X x) w) = _
        abel)
      (fun v => rfl)
    have k8 : trc (m.curvature x (X x) (X x)) = 0 := hRic x (X x) (X x)
    have k9 : ((tL b).comp (dcov m X x)) (X x) = trc (dcov m X x (X x)) := tL_apply _
    have hc : cov m Y x = fderiv ℝ Y x + m.christoffel x (Y x) := rfl
    rw [div_rho m h hY x, hc, trc_add, k6, trc_sub, trc_add, trc_add, trc_smul, trc_r1 b, k9]
    rw [k8, zero_add] at k7
    have k10 : Y x = cov m X x (X x) - trc (cov m X x) • X x := rfl
    rw [k10]
    linear_combination rho m b x * k7
  rw [e, mn_sub (hr.cp.mul (trc_sp ⟨hS.smooth.clm_comp hS.smooth, fun k x => by
      show (cov m X _).comp (cov m X _) = (cov m X x).comp (cov m X x)
      rw [hS.per k x]⟩).cp) (hr.cp.mul ht.cp.sq)] at h0
  linarith

/-! ### The vector fields dual to closed one-forms -/

/-- The closed form `c + du`. -/
noncomputable def al (c : E →L[ℝ] ℝ) (u : E → ℝ) (x : E) : E →L[ℝ] ℝ := c + fderiv ℝ u x

/-- The dual vector field. -/
noncomputable def xx (c : E →L[ℝ] ℝ) (u : E → ℝ) (x : E) : E := shp m x (al c u x)

theorem al_sp (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) : SP b (al c u) := (SP.const c).add hu.fderiv

theorem xx_sp (h : InL b Λ) (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) : SP b (xx m c u) :=
  (shp_sp m h).clm_apply (al_sp c hu)

theorem g_xx (c : E →L[ℝ] ℝ) (u : E → ℝ) (x w : E) : m.g x (xx m c u x) w = c w + dv w u x := by
  unfold xx
  rw [g_shp]
  rfl

/-- The covariant derivative in components. -/
noncomputable def ent (c : E →L[ℝ] ℝ) (u : E → ℝ) (v w x : E) : ℝ := m.g x (cov m (xx m c u) x v) w

theorem ent_sp (h : InL b Λ) (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) (v w : E) :
    SP b (ent m c u v w) :=
  ((g_sp m h).clm_apply ((cov_sp m h (xx_sp m h c hu)).clm_apply (SP.const v))).clm_apply
    (SP.const w)

/-- The derivative of `g(X, w)` for a vector field `X`. -/
theorem dg_field (h : InL b Λ) {X : E → E} (hX : SP b X) (x v w : E) :
    dv v (fun y => m.g y (X y) w) x = m.g x (cov m X x v) w + m.g x (X x) (m.christoffel x v w) := by
  have h1 := (((g_diff m x).hasFDerivAt).clm_apply (hX.diff x).hasFDerivAt).clm_apply
    (hasFDerivAt_const w x)
  unfold dv
  rw [h1.fderiv]
  show m.g x (X x) 0 + (m.g x (fderiv ℝ X x v) w + fderiv ℝ m.g x v (X x) w) = _
  rw [map_zero, compat]
  unfold cov
  show _ = m.g x (fderiv ℝ X x v + m.christoffel x (X x) v) w + _
  rw [map_add, chr_symm m x v (X x)]
  show _ = m.g x (fderiv ℝ X x v) w + m.g x (m.christoffel x (X x) v) w + _
  ring

theorem ent_symm (h : InL b Λ) (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) (v w x : E) :
    ent m c u v w x = ent m c u w v x := by
  have key : ∀ v w, ent m c u v w x = dv v (dv w u) x - al c u x (m.christoffel x v w) := by
    intro v w
    have h1 := dg_field m h (xx_sp m h c hu) x v w
    have h2 : (fun y => m.g y (xx m c u y) w) = fun y => c w + dv w u y :=
      funext fun y => g_xx m c u y w
    rw [h2, dv_add (SP.const (b := b) _) (hu.dv w), dv_const, zero_add] at h1
    have h3 : m.g x (xx m c u x) (m.christoffel x v w) = al c u x (m.christoffel x v w) := by
      unfold xx
      rw [g_shp]
    rw [h3] at h1
    unfold ent
    linarith
  rw [key, key, dv_comm hu, chr_symm m x v w]

/-- The coefficients of the Laplacian in divergence form. -/
noncomputable def aa (b : Basis ι ℝ E) (i j : ι) (x : E) : ℝ :=
  rho m b x * co b i (shp m x (co b j))

theorem aa_sp (h : InL b Λ) (i j : ι) : SP b (aa m b i j) :=
  (rho_sp m h).mul (((shp_sp m h).clm_apply (SP.const (co b j))).comp (co b i).contDiff)

/-- The divergence of the dual field of a constant form. -/
noncomputable def fc (b : Basis ι ℝ E) (c : E →L[ℝ] ℝ) : E → ℝ := fun x =>
  ∑ i, dv (b i) (fun y => ∑ j, aa m b i j y * c (b j)) x

theorem fc_sp0 (h : InL b Λ) (c : E →L[ℝ] ℝ) (i : ι) :
    SP b fun y => ∑ j, aa m b i j y * c (b j) :=
  SP.sum _ fun j _ => (aa_sp m h i j).mul (SP.const _)

theorem fc_sp (h : InL b Λ) (c : E →L[ℝ] ℝ) : SP b (fc m b c) :=
  SP.sum _ fun i _ => (fc_sp0 m h c i).dv (b i)

theorem mn_fc (h : InL b Λ) (c : E →L[ℝ] ℝ) : mn b (fc m b c) = 0 := by
  unfold fc
  rw [mn_sum _ fun i _ => ((fc_sp0 m h c i).dv (b i)).cp]
  exact Finset.sum_eq_zero fun i _ => mn_dv (fc_sp0 m h c i) (b i)

theorem cov_ex (b : Basis ι ℝ E) (φ : E →L[ℝ] ℝ) : φ = ∑ j, φ (b j) • co b j := by
  ext x
  rw [ContinuousLinearMap.sum_apply]
  conv_lhs => rw [← sum_co b x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The residual `ρ div X`. -/
theorem residual (h : InL b Λ) (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) (x : E) :
    rho m b x * trc (cov m (xx m c u) x) = op b (aa m b) u x + fc m b c x := by
  have hX := xx_sp m h c hu
  have hZ : SP b fun y => rho m b y • xx m c u y := (rho_sp m h).smul hX
  rw [← div_rho m h hX x, trc_eq b]
  unfold op fc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← dv_add (flux_sp (aa_sp m h) hu i) (fc_sp0 m h c i)]
  have e : (fun y => flux b (aa m b) u i y + ∑ j, aa m b i j y * c (b j)) =
      fun y => co b i (rho m b y • xx m c u y) := by
    funext y
    unfold flux
    rw [← Finset.sum_add_distrib, map_smul, smul_eq_mul]
    have e1 : xx m c u y = ∑ j, al c u y (b j) • shp m y (co b j) := by
      unfold xx
      conv_lhs => rw [cov_ex b (al c u y), map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    rw [e1, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    have e2 : al c u y (b j) = c (b j) + dv (b j) u y := rfl
    rw [e2]
    unfold aa
    ring
  rw [e]
  unfold dv
  rw [(co_fd (hZ.diff x).hasFDerivAt i).fderiv]
  rfl

/-- The Cauchy-Schwarz inequality for the metric. -/
theorem g_cs (x u v : E) : m.g x u v ^ 2 ≤ m.g x u u * m.g x v v := by
  have h : ∀ t : ℝ, 0 ≤ m.g x v v * (t * t) + 2 * m.g x u v * t + m.g x u u := by
    intro t
    have h1 : 0 ≤ m.g x (u + t • v) (u + t • v) := by
      by_cases h0 : u + t • v = 0
      · exact le_of_eq (by rw [h0, map_zero])
      · exact (m.pos x _ h0).le
    have h2 : m.g x (u + t • v) (u + t • v) =
        m.g x v v * (t * t) + 2 * m.g x u v * t + m.g x u u := by
      simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      rw [m.symm x v u]
      ring
    rwa [h2] at h1
  have h1 := discrim_le_zero h
  unfold discrim at h1
  nlinarith

/-- The metric on covectors is uniformly positive. -/
theorem shp_low (h : InL b Λ) : ∃ G : ℝ, 0 < G ∧ ∀ (x : E) (φ : E →L[ℝ] ℝ),
    ∑ i, φ (b i) ^ 2 ≤ G * m.g x (shp m x φ) (shp m x φ) := by
  have h1 : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |m.g x (b i) (b j)| ≤ C := fun i j =>
    (((g_sp m h).clm_apply (SP.const (b i))).clm_apply (SP.const (b j))).cp.bdd
  choose C hC hb using h1
  set G : ℝ := 1 + (Fintype.card ι : ℝ) * ∑ i, ∑ j, C i j with hG
  have s1 : 0 ≤ ∑ i, ∑ j, C i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  have hG0 : 0 < G := by positivity
  refine ⟨G, hG0, fun x φ => ?_⟩
  set v : E := ∑ i, φ (b i) • b i with hv
  set s : ℝ := ∑ i, φ (b i) ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have k1 : φ v = s := by
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, sq]
  have k2 : m.g x v v ≤ G * s := by
    have e : m.g x v v = ∑ i, ∑ j, φ (b i) * φ (b j) * m.g x (b i) (b j) := by
      rw [hv]
      exact bil_sum (m.g x) _ _ _ _
    have k3 : ∀ i j, φ (b i) * φ (b j) * m.g x (b i) (b j) ≤ s * C i j := by
      intro i j
      have a1 : φ (b i) ^ 2 ≤ s := Finset.single_le_sum (f := fun i => φ (b i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      have a2 : φ (b j) ^ 2 ≤ s := Finset.single_le_sum (f := fun i => φ (b i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have a3 : |φ (b i) * φ (b j)| ≤ s := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (φ (b i) - φ (b j)), sq_nonneg (φ (b i) + φ (b j))]
      calc φ (b i) * φ (b j) * m.g x (b i) (b j) ≤ |φ (b i) * φ (b j) * m.g x (b i) (b j)| :=
            le_abs_self _
        _ = |φ (b i) * φ (b j)| * |m.g x (b i) (b j)| := abs_mul _ _
        _ ≤ s * C i j := mul_le_mul a3 (hb i j x) (abs_nonneg _) hs0
    have k4 : m.g x v v ≤ s * ∑ i, ∑ j, C i j := by
      rw [e, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => k3 i j
    refine k4.trans ?_
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : s = 0 := Finset.sum_of_isEmpty _
      rw [this]
      simp
    · have hK1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      have k5 : ∑ i, ∑ j, C i j ≤ G := by nlinarith
      nlinarith
  have k6 : s ^ 2 ≤ m.g x (shp m x φ) (shp m x φ) * m.g x v v := by
    have h6 := g_cs m x (shp m x φ) v
    have h7 : m.g x (shp m x φ) v = s := by rw [g_shp, k1]
    rwa [h7] at h6
  have hq : 0 ≤ m.g x (shp m x φ) (shp m x φ) := by
    by_cases h0 : shp m x φ = 0
    · exact le_of_eq (by rw [h0, map_zero])
    · exact (m.pos x _ h0).le
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have k7 : s * s ≤ s * (G * m.g x (shp m x φ) (shp m x φ)) := by
      have k8 := mul_le_mul_of_nonneg_left k2 hq
      calc s * s = s ^ 2 := (sq s).symm
        _ ≤ _ := k6
        _ ≤ _ := k8
        _ = _ := by ring
    exact le_of_mul_le_mul_left k7 h0

theorem rinv_sp (h : InL b Λ) : SP b fun x => (rho m b x)⁻¹ :=
  ⟨(rho_sp m h).smooth.inv fun x => (rho_pos m x).ne', fun k x =>
    congrArg (fun r : ℝ => r⁻¹) ((rho_sp m h).per k x)⟩

/-- The operator is elliptic. -/
theorem aa_low (h : InL b Λ) : ∃ l : ℝ, 0 < l ∧ ∀ (x : E) (ξ : ι → ℝ),
    l * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, ξ i * (aa m b i j x * ξ j) := by
  obtain ⟨G, hG, hlow⟩ := shp_low m h
  obtain ⟨B, hB, hb⟩ := (rinv_sp m h).cp.bdd
  refine ⟨1 / ((B + 1) * G), by positivity, fun x ξ => ?_⟩
  set φ : E →L[ℝ] ℝ := ∑ i, ξ i • co b i with hφ
  have k1 : ∀ i, φ (b i) = ξ i := by
    intro i
    rw [hφ, ContinuousLinearMap.sum_apply, Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.smul_apply, co_apply, Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hj
      rw [ContinuousLinearMap.smul_apply, co_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne hj, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have k2 := hlow x φ
  simp only [k1] at k2
  have k3 : ∑ i, ∑ j, ξ i * (aa m b i j x * ξ j) =
      rho m b x * m.g x (shp m x φ) (shp m x φ) := by
    rw [g_shp]
    conv_rhs => rw [hφ, map_sum, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, ContinuousLinearMap.sum_apply, smul_eq_mul, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold aa
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [k3]
  have hr := rho_pos (b := b) m x
  have k4 : 1 ≤ (B + 1) * rho m b x := by
    have k5 := hb x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_le_iff_one_le_mul₀ hr] at k5
    nlinarith
  have hq : 0 ≤ m.g x (shp m x φ) (shp m x φ) := by
    have h5 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right (h5.trans k2) hG
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc ∑ i, ξ i ^ 2 ≤ G * m.g x (shp m x φ) (shp m x φ) := k2
    _ ≤ (G * m.g x (shp m x φ) (shp m x φ)) * ((B + 1) * rho m b x) :=
        le_mul_of_one_le_right (mul_nonneg hG.le hq) k4
    _ = _ := by ring

/-- The covariant derivative is controlled by the residual. -/
theorem ent_small (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) (v w : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : E →L[ℝ] ℝ) (u : E → ℝ), SP b u →
      nn b (ent m c u v w) ≤ C * nn b (fun x => op b (aa m b) u x + fc m b c x) := by
  obtain ⟨B, hB, hb⟩ := (rinv_sp m h).cp.bdd
  have hg : ∀ v w : E, SP b fun x => m.g x v w := fun v w =>
    ((g_sp m h).clm_apply (SP.const v)).clm_apply (SP.const w)
  obtain ⟨Q, hQ, hq⟩ := (((hg v w).cp.sq.add ((hg v v).cp.mul (hg w w).cp))).bdd
  refine ⟨Q / 2 * B * B, by positivity, fun c u hu => ?_⟩
  have hX := xx_sp m h c hu
  have hS := cov_sp m h hX
  have hSS : SP b fun x => (cov m (xx m c u) x).comp (cov m (xx m c u) x) :=
    ⟨hS.smooth.clm_comp hS.smooth, fun k x => by
      show (cov m (xx m c u) _).comp (cov m (xx m c u) _) = _
      rw [hS.per k x]⟩
  have hr := rho_sp m h
  have hR : SP b fun x => op b (aa m b) u x + fc m b c x :=
    (op_sp (aa_sp m h) hu).add (fc_sp m h c)
  have hpos : ∀ x, 0 ≤ trc ((cov m (xx m c u) x).comp (cov m (xx m c u) x)) := fun x =>
    trc_sq_nonneg (m.g x) (m.symm x) (m.pos x) _ fun u' v' => ent_symm m h c hu u' v' x
  have hri : ∀ x, (rho m b x)⁻¹ ≤ B := fun x => (le_abs_self _).trans (hb x)
  have k1 : nn b (ent m c u v w) ≤
      mn b (fun x => Q / 2 * B * (rho m b x * trc ((cov m (xx m c u) x).comp (cov m (xx m c u) x)))) := by
    refine mn_mono (ent_sp m h c hu v w).cp.sq
      ((CP.const _).mul (hr.cp.mul (trc_sp hSS).cp)) fun x => ?_
    have e1 := ent_b b (m.g x) (m.symm x) (m.pos x) (cov m (xx m c u) x)
      (fun u' v' => ent_symm m h c hu u' v' x) v w
    have e2 : (m.g x v w ^ 2 + m.g x v v * m.g x w w) / 2 ≤ Q / 2 := by
      have := (le_abs_self _).trans (hq x)
      linarith
    have hrx := rho_pos (b := b) m x
    have e3 : (1 : ℝ) ≤ B * rho m b x := by
      have := hri x
      rwa [inv_le_iff_one_le_mul₀ hrx] at this
    have ht := hpos x
    calc ent m c u v w x ^ 2
        ≤ (m.g x v w ^ 2 + m.g x v v * m.g x w w) / 2 *
          trc ((cov m (xx m c u) x).comp (cov m (xx m c u) x)) := e1
      _ ≤ Q / 2 * trc ((cov m (xx m c u) x).comp (cov m (xx m c u) x)) :=
          mul_le_mul_of_nonneg_right e2 ht
      _ ≤ (Q / 2 * trc ((cov m (xx m c u) x).comp (cov m (xx m c u) x))) * (B * rho m b x) :=
          le_mul_of_one_le_right (mul_nonneg (by linarith) ht) e3
      _ = _ := by ring
  rw [mn_cm, boch_i m h hRic hX] at k1
  have k2 : mn b (fun x => rho m b x * trc (cov m (xx m c u) x) ^ 2) ≤
      B * nn b (fun x => op b (aa m b) u x + fc m b c x) := by
    unfold nn
    rw [← mn_cm]
    refine mn_mono (hr.cp.mul (trc_sp hS).cp.sq) ((CP.const _).mul hR.cp.sq) fun x => ?_
    show _ ≤ B * (op b (aa m b) u x + fc m b c x) ^ 2
    rw [← residual m h c hu x]
    have hrx := rho_pos (b := b) m x
    have e4 : rho m b x * trc (cov m (xx m c u) x) ^ 2 =
        (rho m b x)⁻¹ * (rho m b x * trc (cov m (xx m c u) x)) ^ 2 := by
      field_simp
    rw [e4]
    exact mul_le_mul_of_nonneg_right (hri x) (sq_nonneg _)
  calc nn b (ent m c u v w)
      ≤ Q / 2 * B * mn b (fun x => rho m b x * trc (cov m (xx m c u) x) ^ 2) := k1
    _ ≤ Q / 2 * B * (B * nn b (fun x => op b (aa m b) u x + fc m b c x)) :=
        mul_le_mul_of_nonneg_left k2 (by positivity)
    _ = _ := by ring

end bochner

/-! ### Curvature of the approximately parallel fields -/

section final
open OMA.S_mo_450841
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable [DecidableEq ι] [FiniteDimensional ℝ E]
variable {Λ : Submodule ℤ E} (m : TorusMetric E Λ) {b : Basis ι ℝ E}

theorem mn_ps {f g : E → ℝ} (hf : CP b f) (hg : CP b g) {F K δ : ℝ} (hδ : 0 < δ)
    (hF : nn b f ≤ F) (hK : nn b g ≤ K * δ ^ 2) : mn b (fun x => |f x * g x|) ≤ (F + K) * δ := by
  have h1 : mn b (fun x => |f x * g x|) ≤ δ * nn b f + 1 / δ * nn b g := by
    unfold nn
    rw [← mn_cm, ← mn_cm, ← mn_add ((CP.const _).mul hf.sq) ((CP.const _).mul hg.sq)]
    refine mn_mono (hf.mul hg).abs (((CP.const _).mul hf.sq).add ((CP.const _).mul hg.sq)) fun x => ?_
    show |f x * g x| ≤ δ * f x ^ 2 + 1 / δ * g x ^ 2
    have e1 : δ * f x ^ 2 + 1 / δ * g x ^ 2 - f x * g x =
        1 / δ * ((δ * f x - g x / 2) ^ 2 + 3 / 4 * g x ^ 2) := by
      field_simp
      ring
    have e2 : δ * f x ^ 2 + 1 / δ * g x ^ 2 + f x * g x =
        1 / δ * ((δ * f x + g x / 2) ^ 2 + 3 / 4 * g x ^ 2) := by
      field_simp
      ring
    have p1 : 0 ≤ 1 / δ * ((δ * f x - g x / 2) ^ 2 + 3 / 4 * g x ^ 2) := by positivity
    have p2 : 0 ≤ 1 / δ * ((δ * f x + g x / 2) ^ 2 + 3 / 4 * g x ^ 2) := by positivity
    rw [abs_le]
    constructor <;> linarith
  have h2 : 1 / δ * nn b g ≤ 1 / δ * (K * δ ^ 2) := mul_le_mul_of_nonneg_left hK (by positivity)
  have h3 : 1 / δ * (K * δ ^ 2) = K * δ := by
    field_simp
  have h4 : δ * nn b f ≤ δ * F := mul_le_mul_of_nonneg_left hF hδ.le
  linarith

theorem abs_mn_le {f : E → ℝ} (hf : CP b f) : |mn b f| ≤ mn b fun x => |f x| := by
  rw [abs_le]
  constructor
  · rw [← mn_neg]
    exact mn_mono hf.abs.neg hf fun x => neg_abs_le _
  · exact mn_mono hf hf.abs fun x => le_abs_self _

theorem nn_sum_mul {f s : ι → E → ℝ} (hf : ∀ j, CP b (f j)) (hs : ∀ j, CP b (s j)) {F B : ℝ}
    (hF : ∀ j, nn b (f j) ≤ F) (hB : ∀ j x, |s j x| ≤ B) :
    nn b (fun x => ∑ j, f j x * s j x) ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (B ^ 2 * F)) := by
  have h1 : nn b (fun x => ∑ j, f j x * s j x) ≤
      mn b (fun x => (Fintype.card ι : ℝ) * ∑ j, B ^ 2 * f j x ^ 2) := by
    refine mn_mono (CP.sum _ fun j _ => (hf j).mul (hs j)).sq
      ((CP.const _).mul (CP.sum _ fun j _ => (CP.const _).mul (hf j).sq)) fun x => ?_
    have h2 : (∑ j, f j x * s j x) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, (f j x * s j x) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _))
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB j x) 2
  refine h1.trans ?_
  rw [mn_cm, mn_sum _ fun j _ => (CP.const _).mul (hf j).sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ j, mn b (fun x => B ^ 2 * f j x ^ 2) ≤ ∑ _j : ι, B ^ 2 * F := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mn_cm]
        exact mul_le_mul_of_nonneg_left (hF j) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The commutator formula for the curvature. -/
theorem curv_comm (h : InL b Λ) {X : E → E} (hX : SP b X) (x v w : E) :
    m.curvature x w (X x) v =
      cov m (fun y => cov m X y w) x v - cov m (fun y => cov m X y v) x w := by
  have h1 : ∀ w, fderiv ℝ (fun y => cov m X y w) x = (dcov m X x).flip w := by
    intro w
    have h2 := (cov_fd m h hX x).clm_apply (hasFDerivAt_const w x)
    rw [h2.fderiv]
    ext v
    show cov m X x 0 + dcov m X x v w = dcov m X x v w
    rw [map_zero, zero_add]
  unfold cov
  have h3 := h1 w
  have h4 := h1 v
  unfold cov at h3 h4
  rw [h3, h4]
  show fderiv ℝ m.christoffel x v w (X x) - fderiv ℝ m.christoffel x w v (X x) +
      m.christoffel x v (m.christoffel x w (X x)) - m.christoffel x w (m.christoffel x v (X x)) =
    (fderiv ℝ (fderiv ℝ X) x v w + (m.christoffel x (fderiv ℝ X x v) w +
        fderiv ℝ m.christoffel x v (X x) w) +
      m.christoffel x (fderiv ℝ X x w + m.christoffel x (X x) w) v) -
    (fderiv ℝ (fderiv ℝ X) x w v + (m.christoffel x (fderiv ℝ X x w) v +
        fderiv ℝ m.christoffel x w (X x) v) +
      m.christoffel x (fderiv ℝ X x v + m.christoffel x (X x) v) w)
  rw [snd_symm hX x v w, dchr_symm m h x v w (X x), dchr_symm m h x w v (X x),
    chr_symm m x w (X x), chr_symm m x v (X x), chr_symm m x v (m.christoffel x (X x) w),
    chr_symm m x w (m.christoffel x (X x) v), map_add, map_add]
  simp only [ContinuousLinearMap.add_apply]
  abel

/-- A component of the curvature applied to a field. -/
noncomputable def qq (v w z : E) (Y : E → E) (x : E) : ℝ := m.g x (m.curvature x w (Y x) v) z

theorem qq_sp (h : InL b Λ) (v w z : E) {Y : E → E} (hY : SP b Y) : SP b (qq m v w z Y) := by
  have hc := chr_sp m h
  have hd := hc.fderiv
  have h1 : ∀ v w, SP b fun x => fderiv ℝ m.christoffel x v w (Y x) := fun v w =>
    ((hd.clm_apply (SP.const v)).clm_apply (SP.const w)).clm_apply hY
  have h2 : ∀ v w, SP b fun x => m.christoffel x v (m.christoffel x w (Y x)) := fun v w =>
    (hc.clm_apply (SP.const v)).clm_apply ((hc.clm_apply (SP.const w)).clm_apply hY)
  exact ((g_sp m h).clm_apply ((((h1 v w).sub (h1 w v)).add (h2 v w)).sub (h2 w v))).clm_apply
    (SP.const z)

theorem curv_lin (x v w : E) : ∃ L : E →L[ℝ] E, ∀ y, m.curvature x w y v = L y :=
  ⟨fderiv ℝ m.christoffel x v w - fderiv ℝ m.christoffel x w v +
    (m.christoffel x v).comp (m.christoffel x w) - (m.christoffel x w).comp (m.christoffel x v),
    fun _ => rfl⟩

theorem xx_ex (c : E →L[ℝ] ℝ) (u : E → ℝ) (x : E) :
    xx m c u x = ∑ j, al c u x (b j) • shp m x (co b j) := by
  unfold xx
  conv_lhs => rw [cov_ex b (al c u x), map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- The coefficients of the curvature in the coframe. -/
noncomputable def ze (b : Basis ι ℝ E) (v w z : E) (j : ι) : E → ℝ :=
  qq m v w z fun x => shp m x (co b j)

theorem ze_sp (h : InL b Λ) (v w z : E) (j : ι) : SP b (ze m b v w z j) :=
  qq_sp m h v w z ((shp_sp m h).clm_apply (SP.const _))

theorem qq_ex (v w z : E) (c : E →L[ℝ] ℝ) (u : E → ℝ) (x : E) :
    qq m v w z (xx m c u) x = ∑ j, al c u x (b j) * ze m b v w z j x := by
  obtain ⟨L, hL⟩ := curv_lin m x v w
  unfold ze qq
  simp only [hL]
  rw [xx_ex m (b := b) c u x, map_sum, map_sum, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem ent_ex (c : E →L[ℝ] ℝ) (u : E → ℝ) (v y x : E) :
    m.g x (cov m (xx m c u) x v) y = ∑ k, co b k y * ent m c u v (b k) x := by
  conv_lhs => rw [← sum_co b y, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem qq_ent (h : InL b Λ) (v w z : E) (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) (x : E) :
    qq m v w z (xx m c u) x = dv v (ent m c u w z) x - dv w (ent m c u v z) x -
      ∑ k, co b k (m.christoffel x v z) * ent m c u w (b k) x +
      ∑ k, co b k (m.christoffel x w z) * ent m c u v (b k) x := by
  have hX := xx_sp m h c hu
  have hS := cov_sp m h hX
  have h1 : ∀ v w, dv v (ent m c u w z) x = m.g x (cov m (fun y => cov m (xx m c u) y w) x v) z +
      m.g x (cov m (xx m c u) x w) (m.christoffel x v z) := fun v w =>
    dg_field m h (hS.clm_apply (SP.const w)) x v z
  unfold qq
  rw [curv_comm m h hX, map_sub, ContinuousLinearMap.sub_apply, h1 v w, h1 w v, ← ent_ex,
    ← ent_ex]
  ring

/-- `u` makes the form `c + du` nearly coclosed. -/
structure App (b : Basis ι ℝ E) (δ : ℝ) (c : E →L[ℝ] ℝ) (u : E → ℝ) : Prop where
  sp : SP b u
  err : nn b (fun x => op b (aa m b) u x + fc m b c x) ≤ δ ^ 2

theorem app_ex (h : InL b Λ) (c : E →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ u, App m b δ c u := by
  obtain ⟨l, hl, hlow⟩ := aa_low (b := b) m h
  have hD := dens_ell hl (aa_sp m h) hlow
  have hf : SP b fun x => -1 * fc m b c x := (SP.const _).mul (fc_sp m h c)
  have hf0 : mn b (fun x => -1 * fc m b c x) = 0 := by rw [mn_cm, mn_fc m h, mul_zero]
  obtain ⟨u, hu, h1⟩ := hD _ hf hf0 (δ ^ 2) (by positivity)
  refine ⟨u, hu, le_trans (le_of_eq ?_) h1⟩
  unfold nn
  congr 1
  funext x
  ring

/-- First derivatives are controlled by the operator. -/
theorem h1_ctrl (h : InL b Λ) : ∃ C : ℝ, 0 < C ∧ ∀ u, SP b u → h1 b u ≤ C * nn b (op b (aa m b) u) := by
  obtain ⟨l, hl, hlow⟩ := aa_low (b := b) m h
  have h2 : ∀ i j k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |dv (b k) (aa m b i j) x| ≤ C := fun i j k =>
    ((aa_sp m h i j).dv (b k)).cp.bdd
  choose C₂ hC₂ hb₂ using h2
  have hE : Ell b l (∑ i, ∑ j, ∑ k, C₂ i j k) (aa m b) := by
    refine ⟨aa_sp m h, hlow, fun i j k x => (hb₂ i j k x).trans ?_⟩
    have k0 : C₂ i j k ≤ ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun k => C₂ i j k) (fun k _ => hC₂ i j k) (Finset.mem_univ k)
    have k1 : ∑ k, C₂ i j k ≤ ∑ j, ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun j => ∑ k, C₂ i j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hC₂ i j k) (Finset.mem_univ j)
    have k2 : ∑ j, ∑ k, C₂ i j k ≤ ∑ i, ∑ j, ∑ k, C₂ i j k :=
      Finset.single_le_sum (f := fun i => ∑ j, ∑ k, C₂ i j k)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hC₂ i j k)
        (Finset.mem_univ i)
    exact k0.trans (k1.trans k2)
  obtain ⟨C, hC, hap⟩ := apriori b hl (∑ i, ∑ j, ∑ k, C₂ i j k)
  refine ⟨C, hC, fun u hu => ?_⟩
  have h3 := hap _ hE u hu
  have h4 := h2_nonneg (b := b) u
  linarith

theorem dv_le_h1 (u : E → ℝ) (j : ι) : nn b (dv (b j) u) ≤ h1 b u :=
  Finset.single_le_sum (f := fun i => nn b (dv (b i) u)) (fun _ _ => nn_nonneg _)
    (Finset.mem_univ j)

theorem al_cp (c : E →L[ℝ] ℝ) {u : E → ℝ} (hu : SP b u) (v : E) : SP b fun x => al c u x v :=
  (al_sp c hu).clm_apply (SP.const v)

/-- The components of the approximate harmonic forms are bounded. -/
theorem al_bdd (h : InL b Λ) (c : E →L[ℝ] ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (δ : ℝ) (u : E → ℝ), δ ^ 2 ≤ 1 →
    App m b δ c u → ∀ j, nn b (fun x => al c u x (b j)) ≤ A := by
  obtain ⟨C, hC, hc⟩ := h1_ctrl (b := b) m h
  refine ⟨2 * ∑ j, c (b j) ^ 2 + 2 * (C * (2 * 1 + 2 * nn b (fc m b c))), ?_, fun δ u hδ hu j => ?_⟩
  · have := nn_nonneg (b := b) (fc m b c)
    have h2 : 0 ≤ ∑ j, c (b j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · have k1 : nn b (fun x => al c u x (b j)) ≤
        2 * nn b (fun _ : E => c (b j)) + 2 * nn b (dv (b j) u) :=
      nn_add_le (CP.const (c (b j))) (hu.sp.dv (b j)).cp
    have k2 : nn b (fun _ : E => c (b j)) = c (b j) ^ 2 := mn_const _
    have k3 : c (b j) ^ 2 ≤ ∑ j, c (b j) ^ 2 :=
      Finset.single_le_sum (f := fun j => c (b j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hop := op_sp (aa_sp m h) hu.sp
    have k4 : nn b (op b (aa m b) u) ≤
        2 * nn b (fun x => op b (aa m b) u x + fc m b c x) + 2 * nn b (fun x => -1 * fc m b c x) := by
      have e : op b (aa m b) u = fun x => (op b (aa m b) u x + fc m b c x) + -1 * fc m b c x :=
        funext fun x => by ring
      conv_lhs => rw [e]
      exact nn_add_le (hop.add (fc_sp m h c)).cp ((CP.const _).mul (fc_sp m h c).cp)
    rw [nn_cm] at k4
    have k5 : nn b (op b (aa m b) u) ≤ 2 * 1 + 2 * nn b (fc m b c) := by
      have := hu.err
      linarith
    have k6 := (dv_le_h1 (b := b) u j).trans ((hc u hu.sp).trans (mul_le_mul_of_nonneg_left k5 hC.le))
    linarith

/-- All components of the covariant derivative are small, uniformly. -/
theorem ent_unif (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ : ℝ) (c : E →L[ℝ] ℝ) (u : E → ℝ), App m b δ c u →
      ∀ i j, nn b (ent m c u (b i) (b j)) ≤ K * δ ^ 2 := by
  have h1 : ∀ i j, _ := fun i j => ent_small (b := b) m h hRic (b i) (b j)
  choose C hC hc using h1
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,
    fun δ c u hu i j => ?_⟩
  have k1 : C i j ≤ ∑ i, ∑ j, C i j :=
    (Finset.single_le_sum (f := fun j => C i j) (fun j _ => hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))
  exact (hc i j c u hu.sp).trans (mul_le_mul k1 hu.err (nn_nonneg _) ((hC i j).trans k1))

theorem qq_pair (h : InL b Λ) {K : ℝ} {φ : E → ℝ} (hφ : SP b φ) (i j l : ι) (hK : 0 ≤ K)
    (hK' : ∀ (δ : ℝ) (c : E →L[ℝ] ℝ) (u : E → ℝ), App m b δ c u →
      ∀ i j, nn b (ent m c u (b i) (b j)) ≤ K * δ ^ 2) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (δ : ℝ) (c : E →L[ℝ] ℝ) (u : E → ℝ), 0 < δ → App m b δ c u →
      mn b (fun x => φ x * qq m (b i) (b j) (b l) (xx m c u) x) ≤ P * δ := by
  have hγ : ∀ i k, SP b fun x => φ x * co b k (m.christoffel x (b i) (b l)) := fun i k =>
    hφ.mul ((((chr_sp m h).clm_apply (SP.const (b i))).clm_apply (SP.const (b l))).comp
      (co b k).contDiff)
  refine ⟨(nn b (dv (b i) φ) + K) + (nn b (dv (b j) φ) + K) +
    ∑ k, (nn b (fun x => φ x * co b k (m.christoffel x (b i) (b l))) + K) +
    ∑ k, (nn b (fun x => φ x * co b k (m.christoffel x (b j) (b l))) + K), ?_, fun δ c u hδ hu => ?_⟩
  · have n1 := nn_nonneg (b := b) (dv (b i) φ)
    have n2 := nn_nonneg (b := b) (dv (b j) φ)
    have n3 : ∀ i, 0 ≤ ∑ k, (nn b (fun x => φ x * co b k (m.christoffel x (b i) (b l))) + K) :=
      fun i => Finset.sum_nonneg fun k _ => add_nonneg (nn_nonneg _) hK
    have := n3 i
    have := n3 j
    linarith
  · have he : ∀ i j, SP b (ent m c u (b i) (b j)) := fun i j => ent_sp m h c hu.sp (b i) (b j)
    have key : ∀ {ψ : E → ℝ}, SP b ψ → ∀ i j,
        |mn b (fun x => ψ x * ent m c u (b i) (b j) x)| ≤ (nn b ψ + K) * δ := fun hψ i j =>
      (abs_mn_le (hψ.cp.mul (he i j).cp)).trans
        (mn_ps hψ.cp (he i j).cp hδ le_rfl (hK' δ c u hu i j))
    have e1 : (fun x => φ x * qq m (b i) (b j) (b l) (xx m c u) x) = fun x =>
        ((φ x * dv (b i) (ent m c u (b j) (b l)) x - φ x * dv (b j) (ent m c u (b i) (b l)) x) -
          ∑ k, φ x * co b k (m.christoffel x (b i) (b l)) * ent m c u (b j) (b k) x) +
          ∑ k, φ x * co b k (m.christoffel x (b j) (b l)) * ent m c u (b i) (b k) x := by
      funext x
      rw [qq_ent m h (b i) (b j) (b l) c hu.sp x, mul_add, mul_sub, mul_sub, Finset.mul_sum,
        Finset.mul_sum]
      simp only [mul_assoc]
    have c1 := hφ.cp.mul ((he j l).dv (b i)).cp
    have c2 := hφ.cp.mul ((he i l).dv (b j)).cp
    have c3 : ∀ i j, CP b fun x =>
        ∑ k, φ x * co b k (m.christoffel x (b i) (b l)) * ent m c u (b j) (b k) x := fun i j =>
      CP.sum _ fun k _ => (hγ i k).cp.mul (he j k).cp
    rw [e1, mn_add ((c1.sub c2).sub (c3 i j)) (c3 j i), mn_sub (c1.sub c2) (c3 i j), mn_sub c1 c2,
      mn_ibp hφ (he j l), mn_ibp hφ (he i l),
      mn_sum _ fun k _ => (hγ i k).cp.mul (he j k).cp,
      mn_sum _ fun k _ => (hγ j k).cp.mul (he i k).cp]
    have b1 := abs_le.1 (key (hφ.dv (b i)) j l)
    have b2 := abs_le.1 (key (hφ.dv (b j)) i l)
    have b3 : ∀ i j, |∑ k, mn b (fun x => φ x * co b k (m.christoffel x (b i) (b l)) *
        ent m c u (b j) (b k) x)| ≤
        (∑ k, (nn b (fun x => φ x * co b k (m.christoffel x (b i) (b l))) + K)) * δ := by
      intro i j
      rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => key (hγ i k) j k)
    have b4 := abs_le.1 (b3 i j)
    have b5 := abs_le.1 (b3 j i)
    rw [add_mul, add_mul, add_mul]
    linarith [b1.1, b2.2, b4.1, b5.2]

/-- The curvature of the approximately parallel fields is small. -/
theorem qq_small (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) (i j l : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (c : E →L[ℝ] ℝ) (u : E → ℝ), App m b δ c u →
      nn b (qq m (b i) (b j) (b l) (xx m c u)) ≤ C * δ ^ 2 := by
  obtain ⟨K, hK, hK'⟩ := ent_unif (b := b) m h hRic
  obtain ⟨C, hC, hc⟩ := h1_ctrl (b := b) m h
  have hz : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |ze m b (b i) (b j) (b l) k x| ≤ B := fun k =>
    (ze_sp m h (b i) (b j) (b l) k).cp.bdd
  choose B hB hb using hz
  set S : ℝ := ∑ k, B k with hS
  have hBS : ∀ k x, |ze m b (b i) (b j) (b l) k x| ≤ S := fun k x => (hb k x).trans
    (Finset.single_le_sum (f := B) (fun k _ => hB k) (Finset.mem_univ k))
  set N : ℝ := (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (S ^ 2 * (C * 2))) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨N, hN0, fun δ c u hu => ?_⟩
  have hq := qq_sp m h (b i) (b j) (b l) (xx_sp m h c hu.sp)
  obtain ⟨P, hP, hP'⟩ := qq_pair m h hq i j l hK hK'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t : ℝ := min 1 (ε / (N + 2 * P + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : (N + 2 * P + 1) * t ≤ ε := by
    have := min_le_right 1 (ε / (N + 2 * P + 1))
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 this
  obtain ⟨u', hu'⟩ := app_ex (b := b) m h c ht0
  have hq' := qq_sp m h (b i) (b j) (b l) (xx_sp m h c hu'.sp)
  have k1 := hP' t c u' ht0 hu'
  have hd : SP b fun x => u x - u' x := hu.sp.sub hu'.sp
  have k2 : nn b (fun x => qq m (b i) (b j) (b l) (xx m c u) x -
      qq m (b i) (b j) (b l) (xx m c u') x) ≤ N * (δ ^ 2 + t ^ 2) := by
    have e1 : (fun x => qq m (b i) (b j) (b l) (xx m c u) x -
        qq m (b i) (b j) (b l) (xx m c u') x) = fun x =>
        ∑ k, dv (b k) (fun y => u y - u' y) x * ze m b (b i) (b j) (b l) k x := by
      funext x
      rw [qq_ex m (b := b), qq_ex m (b := b), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dv_sub hu.sp hu'.sp]
      show (c (b k) + dv (b k) u x) * _ - (c (b k) + dv (b k) u' x) * _ = _
      ring
    have e2 : nn b (op b (aa m b) fun y => u y - u' y) ≤ 2 * (δ ^ 2 + t ^ 2) := by
      have e3 : (op b (aa m b) fun y => u y - u' y) = fun x =>
          (op b (aa m b) u x + fc m b c x) + -1 * (op b (aa m b) u' x + fc m b c x) := by
        funext x
        have e4 := op_add (aa_sp m h) hd hu'.sp x
        have e5 : (fun y => (u y - u' y) + u' y) = u := funext fun y => by ring
        rw [e5] at e4
        rw [e4]
        ring
      rw [e3]
      refine (nn_add_le ((op_sp (aa_sp m h) hu.sp).add (fc_sp m h c)).cp
        ((CP.const _).mul ((op_sp (aa_sp m h) hu'.sp).add (fc_sp m h c)).cp)).trans ?_
      rw [nn_cm]
      have := hu.err
      have := hu'.err
      linarith
    rw [e1]
    refine (nn_sum_mul (F := C * (2 * (δ ^ 2 + t ^ 2))) (B := S) (fun k => (hd.dv (b k)).cp)
      (fun k => (ze_sp m h _ _ _ k).cp) (fun k => ?_) hBS).trans (le_of_eq ?_)
    · exact (dv_le_h1 _ k).trans ((hc _ hd).trans (mul_le_mul_of_nonneg_left e2 hC.le))
    · rw [hN]
      ring
  have k3 : nn b (qq m (b i) (b j) (b l) (xx m c u)) ≤
      nn b (fun x => qq m (b i) (b j) (b l) (xx m c u) x - qq m (b i) (b j) (b l) (xx m c u') x) +
      2 * mn b (fun x => qq m (b i) (b j) (b l) (xx m c u) x *
        qq m (b i) (b j) (b l) (xx m c u') x) := by
    unfold nn
    rw [← mn_cm, ← mn_add (hq.cp.sub hq'.cp).sq ((CP.const _).mul (hq.cp.mul hq'.cp))]
    refine mn_mono hq.cp.sq ((hq.cp.sub hq'.cp).sq.add ((CP.const _).mul (hq.cp.mul hq'.cp)))
      fun x => ?_
    nlinarith [sq_nonneg (qq m (b i) (b j) (b l) (xx m c u') x)]
  have k4 : t ^ 2 ≤ t := by nlinarith
  nlinarith

end final

/-! ### The Gram matrix and the conclusion -/

section conclusion
open OMA.S_mo_450841
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι]
variable [DecidableEq ι] [FiniteDimensional ℝ E]
variable {Λ : Submodule ℤ E} (m : TorusMetric E Λ) {b : Basis ι ℝ E}

/-- The derivative of the inner product of two fields. -/
theorem dg_two (h : InL b Λ) {X Y : E → E} (hX : SP b X) (hY : SP b Y) (x v : E) :
    dv v (fun y => m.g y (X y) (Y y)) x = m.g x (cov m X x v) (Y x) + m.g x (cov m Y x v) (X x) := by
  have h1 := (((g_diff m x).hasFDerivAt).clm_apply (hX.diff x).hasFDerivAt).clm_apply
    (hY.diff x).hasFDerivAt
  unfold dv
  rw [h1.fderiv]
  show m.g x (X x) (fderiv ℝ Y x v) + (m.g x (fderiv ℝ X x v) (Y x) +
    fderiv ℝ m.g x v (X x) (Y x)) = _
  rw [compat]
  show _ = m.g x (fderiv ℝ X x v + m.christoffel x (X x) v) (Y x) +
    m.g x (fderiv ℝ Y x v + m.christoffel x (Y x) v) (X x)
  rw [chr_symm m x (X x) v, chr_symm m x (Y x) v, map_add, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, m.symm x (X x), m.symm x (X x)]
  ring

/-- The coordinates of the dual fields are bounded in mean square. -/
theorem xx_bdd (h : InL b Λ) (c : E →L[ℝ] ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (δ : ℝ) (u : E → ℝ), δ ^ 2 ≤ 1 →
    App m b δ c u → ∀ k, nn b (fun x => co b k (xx m c u x)) ≤ A := by
  obtain ⟨A, hA, ha⟩ := al_bdd (b := b) m h c
  have hs : ∀ j k, SP b fun x => co b k (shp m x (co b j)) := fun j k =>
    ((shp_sp m h).clm_apply (SP.const (co b j))).comp (co b k).contDiff
  have hz : ∀ j k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |co b k (shp m x (co b j))| ≤ B := fun j k =>
    (hs j k).cp.bdd
  choose B hB hb using hz
  refine ⟨(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ((∑ j, ∑ k, B j k) ^ 2 * A)), by positivity,
    fun δ u hδ hu k => ?_⟩
  have e : (fun x => co b k (xx m c u x)) =
      fun x => ∑ j, al c u x (b j) * co b k (shp m x (co b j)) := by
    funext x
    rw [xx_ex m (b := b) c u x, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  rw [e]
  refine nn_sum_mul (fun j => (al_cp c hu.sp (b j)).cp) (fun j => (hs j k).cp)
    (fun j => ha δ u hδ hu j) fun j x => (hb j k x).trans ?_
  exact (Finset.single_le_sum (f := fun k => B j k) (fun k _ => hB j k) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun j => ∑ k, B j k)
      (fun j _ => Finset.sum_nonneg fun k _ => hB j k) (Finset.mem_univ j))

/-- The Gram matrix of the fields. -/
noncomputable def hh (c c' : E →L[ℝ] ℝ) (u u' : E → ℝ) (x : E) : ℝ :=
  m.g x (xx m c u x) (xx m c' u' x)

theorem hh_sp (h : InL b Λ) (c c' : E →L[ℝ] ℝ) {u u' : E → ℝ} (hu : SP b u) (hu' : SP b u') :
    SP b (hh m c c' u u') :=
  ((g_sp m h).clm_apply (xx_sp m h c hu)).clm_apply (xx_sp m h c' hu')

/-- The Gram matrix is nearly constant. -/
theorem hh_small (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) (c c' : E →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (u u' : E → ℝ), 0 < δ → δ ^ 2 ≤ 1 → App m b δ c u →
      App m b δ c' u' →
      mn b (fun x => |hh m c c' u u' x - mn b (hh m c c' u u')|) ≤ C * δ := by
  obtain ⟨K, hK, hK'⟩ := ent_unif (b := b) m h hRic
  obtain ⟨A, hA, ha⟩ := xx_bdd (b := b) m h c
  obtain ⟨A', hA', ha'⟩ := xx_bdd (b := b) m h c'
  refine ⟨(Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ((A' + K) + (A + K))), by positivity,
    fun δ u u' hδ hδ1 hu hu' => ?_⟩
  refine (poinc_a (hh_sp m h c c' hu.sp hu'.sp)).trans ?_
  have hco : ∀ (c : E →L[ℝ] ℝ) {u : E → ℝ}, SP b u → ∀ k, SP b fun x => co b k (xx m c u x) :=
    fun c u hu k => (xx_sp m h c hu).comp (co b k).contDiff
  have key : ∀ i, mn b (fun x => |dv (b i) (hh m c c' u u') x|) ≤
      (Fintype.card ι : ℝ) * ((A' + K) + (A + K)) * δ := by
    intro i
    have c1 : ∀ k, CP b fun x => co b k (xx m c' u' x) * ent m c u (b i) (b k) x := fun k =>
      (hco c' hu'.sp k).cp.mul (ent_sp m h c hu.sp (b i) (b k)).cp
    have c2 : ∀ k, CP b fun x => co b k (xx m c u x) * ent m c' u' (b i) (b k) x := fun k =>
      (hco c hu.sp k).cp.mul (ent_sp m h c' hu'.sp (b i) (b k)).cp
    calc mn b (fun x => |dv (b i) (hh m c c' u u') x|)
        ≤ mn b (fun x => ∑ k, (|co b k (xx m c' u' x) * ent m c u (b i) (b k) x| +
            |co b k (xx m c u x) * ent m c' u' (b i) (b k) x|)) := by
          refine mn_mono ((hh_sp m h c c' hu.sp hu'.sp).dv (b i)).cp.abs
            (CP.sum _ fun k _ => (c1 k).abs.add (c2 k).abs) fun x => ?_
          have e1 : dv (b i) (hh m c c' u u') x =
              ∑ k, (co b k (xx m c' u' x) * ent m c u (b i) (b k) x +
                co b k (xx m c u x) * ent m c' u' (b i) (b k) x) := by
            rw [Finset.sum_add_distrib, ← ent_ex, ← ent_ex]
            exact dg_two m h (xx_sp m h c hu.sp) (xx_sp m h c' hu'.sp) x (b i)
          rw [e1]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => abs_add_le _ _)
      _ = ∑ k, (mn b (fun x => |co b k (xx m c' u' x) * ent m c u (b i) (b k) x|) +
            mn b (fun x => |co b k (xx m c u x) * ent m c' u' (b i) (b k) x|)) := by
          rw [mn_sum _ fun k _ => (c1 k).abs.add (c2 k).abs]
          exact Finset.sum_congr rfl fun k _ => mn_add (c1 k).abs (c2 k).abs
      _ ≤ ∑ _k : ι, ((A' + K) * δ + (A + K) * δ) := by
          refine Finset.sum_le_sum fun k _ => add_le_add ?_ ?_
          · exact mn_ps (hco c' hu'.sp k).cp (ent_sp m h c hu.sp (b i) (b k)).cp hδ
              (ha' δ u' hδ1 hu' k) (hK' δ c u hu i k)
          · exact mn_ps (hco c hu.sp k).cp (ent_sp m h c' hu'.sp (b i) (b k)).cp hδ
              (ha δ u hδ1 hu k) (hK' δ c' u' hu' i k)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc ∑ i, mn b (fun x => |dv (b i) (hh m c c' u u') x|)
      ≤ ∑ _i : ι, (Fintype.card ι : ℝ) * ((A' + K) + (A + K)) * δ :=
        Finset.sum_le_sum fun i _ => key i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- The mean Gram matrix is uniformly positive. -/
theorem gram_low (h : InL b Λ) : ∃ κ : ℝ, 0 < κ ∧ ∀ u : ι → E → ℝ, (∀ a, SP b (u a)) →
    ∀ s : ι → ℝ, κ * ∑ a, s a ^ 2 ≤
      ∑ a, ∑ a', s a * s a' * mn b (hh m (co b a) (co b a') (u a) (u a')) := by
  obtain ⟨G, hG, hlow⟩ := shp_low (b := b) m h
  refine ⟨1 / G, by positivity, fun u hu s => ?_⟩
  let φ : E → E →L[ℝ] ℝ := fun x => ∑ a, s a • al (co b a) (u a) x
  have hφ : SP b φ := SP.sum _ fun a _ => (SP.const (s a)).smul (al_sp (co b a) (hu a))
  have hφv : ∀ v, SP b fun x => φ x v := fun v => hφ.clm_apply (SP.const v)
  have hshp : ∀ x, shp m x (φ x) = ∑ a, s a • xx m (co b a) (u a) x := fun x => by
    show shp m x (∑ a, s a • al (co b a) (u a) x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have e1 : (fun x => m.g x (shp m x (φ x)) (shp m x (φ x))) = fun x =>
      ∑ a, ∑ a', s a * s a' * hh m (co b a) (co b a') (u a) (u a') x := by
    funext x
    rw [hshp]
    exact bil_sum (m.g x) _ _ _ _
  have hc : ∀ a a', CP b fun x => s a * s a' * hh m (co b a) (co b a') (u a) (u a') x :=
    fun a a' => (CP.const _).mul (hh_sp m h _ _ (hu a) (hu a')).cp
  have e2 : ∑ a, ∑ a', s a * s a' * mn b (hh m (co b a) (co b a') (u a) (u a')) =
      mn b (fun x => m.g x (shp m x (φ x)) (shp m x (φ x))) := by
    rw [e1, mn_sum _ fun a _ => CP.sum _ fun a' _ => hc a a']
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mn_sum _ fun a' _ => hc a a']
    exact Finset.sum_congr rfl fun a' _ => (mn_cm _ _).symm
  have e3 : ∀ j, mn b (fun x => φ x (b j)) = s j := by
    intro j
    have e4 : (fun x => φ x (b j)) = fun x => s j + ∑ a, s a * dv (b j) (u a) x := by
      funext x
      show (∑ a, s a • al (co b a) (u a) x) (b j) = _
      rw [ContinuousLinearMap.sum_apply]
      have e5 : ∀ a, (s a • al (co b a) (u a) x) (b j) =
          s a * co b a (b j) + s a * dv (b j) (u a) x := fun a => by
        show s a * (co b a (b j) + dv (b j) (u a) x) = _
        ring
      rw [Finset.sum_congr rfl fun a _ => e5 a, Finset.sum_add_distrib, Finset.sum_eq_single j]
      · rw [co_apply, Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro a _ ha
        rw [co_apply, Basis.repr_self, Finsupp.single_eq_of_ne ha, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have c1 : ∀ a ∈ Finset.univ, CP b fun x => s a * dv (b j) (u a) x := fun a _ =>
      (CP.const _).mul ((hu a).dv (b j)).cp
    rw [e4, mn_add (CP.const _) (CP.sum _ c1), mn_const, mn_sum _ c1]
    rw [Finset.sum_eq_zero fun a _ => by rw [mn_cm, mn_dv (hu a), mul_zero], add_zero]
  have e6 : ∀ j, s j ^ 2 ≤ nn b fun x => φ x (b j) := by
    intro j
    have k := mn_cs (hφv (b j)).cp (CP.const (b := b) (1 : ℝ))
    simp only [mul_one, one_pow, mn_const, e3] at k
    exact k
  have e7 : ∑ j, s j ^ 2 ≤ G * mn b (fun x => m.g x (shp m x (φ x)) (shp m x (φ x))) := by
    rw [← mn_cm]
    calc ∑ j, s j ^ 2 ≤ ∑ j, nn b (fun x => φ x (b j)) := Finset.sum_le_sum fun j _ => e6 j
      _ = mn b (fun x => ∑ j, φ x (b j) ^ 2) := (mn_sum _ fun j _ => (hφv (b j)).cp.sq).symm
      _ ≤ _ := mn_mono (CP.sum _ fun j _ => (hφv (b j)).cp.sq)
          ((CP.const _).mul (((g_sp m h).clm_apply ((shp_sp m h).clm_apply hφ)).clm_apply
            ((shp_sp m h).clm_apply hφ)).cp) fun x => hlow x (φ x)
  rw [e2, div_mul_eq_mul_div, one_mul, div_le_iff₀ hG, mul_comm]
  exact e7

/-- A component of the curvature on basis vectors vanishes. -/
theorem curv_basis (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) (i j k l : ι) (x : E) :
    m.g x (m.curvature x (b j) (b k) (b i)) (b l) = 0 := by
  let ψ : E → ℝ := qq m (b i) (b j) (b l) fun _ => b k
  have hψ : SP b ψ := qq_sp m h _ _ _ (SP.const _)
  obtain ⟨M, hM, hbM⟩ := hψ.cp.bdd
  obtain ⟨Q, hQ, hbQ⟩ := (((g_sp m h).clm_apply (SP.const (b k))).clm_apply (SP.const (b k))).cp.bdd
  obtain ⟨κ, hκ, hgram⟩ := gram_low (b := b) m h
  obtain ⟨C, hC, hq⟩ := qq_small (b := b) m h hRic i j l
  have hH : ∀ a a' : ι, _ := fun a a' => hh_small (b := b) m h hRic (co b a) (co b a')
  choose D hD hd using hH
  set T : ℝ := 2 / κ * Q * ((Fintype.card ι : ℝ) * C) + 2 * M ^ 2 / κ * ∑ a, ∑ a', D a a' with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑ a, ∑ a', D a a' :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => hD a a'
    positivity
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → nn b ψ ≤ T * δ := by
    intro δ hδ hδ1
    have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
    choose u hu using fun a : ι => app_ex (b := b) m h (co b a) hδ
    let F : E → ℝ := fun x => ∑ a, ∑ a', |hh m (co b a) (co b a') (u a) (u a') x -
      mn b (hh m (co b a) (co b a') (u a) (u a'))|
    have cH : ∀ a a', CP b fun x => |hh m (co b a) (co b a') (u a) (u a') x -
        mn b (hh m (co b a) (co b a') (u a) (u a'))| := fun a a' =>
      ((hh_sp m h _ _ (hu a).sp (hu a').sp).cp.sub (CP.const _)).abs
    have hF : CP b F := CP.sum _ fun a _ => CP.sum _ fun a' _ => cH a a'
    have hF0 : ∀ x, 0 ≤ F x := fun x =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => abs_nonneg _
    have cq : ∀ a, CP b (qq m (b i) (b j) (b l) (xx m (co b a) (u a))) := fun a =>
      (qq_sp m h _ _ _ (xx_sp m h _ (hu a).sp)).cp
    have pt : ∀ x, ψ x ^ 2 ≤
        2 / κ * Q * ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2 +
          2 * M ^ 2 / κ * F x := by
      intro x
      have hsq : 0 ≤ ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2 :=
        Finset.sum_nonneg fun a _ => sq_nonneg _
      rcases le_or_gt (F x) (κ / 2) with hx | hx
      · -- the fields form a basis at `x`
        have low : ∀ s : ι → ℝ, κ / 2 * ∑ a, s a ^ 2 ≤
            m.g x (∑ a, s a • xx m (co b a) (u a) x) (∑ a, s a • xx m (co b a) (u a) x) := by
          intro s
          have e1 : m.g x (∑ a, s a • xx m (co b a) (u a) x) (∑ a, s a • xx m (co b a) (u a) x) =
              ∑ a, ∑ a', s a * s a' * hh m (co b a) (co b a') (u a) (u a') x := by
            exact bil_sum (m.g x) _ _ _ _
          have e2 := hgram u (fun a => (hu a).sp) s
          set n2 : ℝ := ∑ a, s a ^ 2 with hn2
          have hn0 : 0 ≤ n2 := Finset.sum_nonneg fun a _ => sq_nonneg _
          have e3 : ∑ a, ∑ a', s a * s a' * mn b (hh m (co b a) (co b a') (u a) (u a')) -
              ∑ a, ∑ a', s a * s a' * hh m (co b a) (co b a') (u a) (u a') x ≤ n2 * F x := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum fun a' _ => ?_
            rw [← mul_sub]
            have a1 : s a ^ 2 ≤ n2 := Finset.single_le_sum (f := fun a => s a ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            have a2 : s a' ^ 2 ≤ n2 := Finset.single_le_sum (f := fun a => s a ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ a')
            have a3 : |s a * s a'| ≤ n2 := by
              rw [abs_le]
              constructor <;> nlinarith [sq_nonneg (s a - s a'), sq_nonneg (s a + s a')]
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right a3 (abs_nonneg _)
          have e4 : n2 * F x ≤ n2 * (κ / 2) := mul_le_mul_of_nonneg_left hx hn0
          rw [e1]
          linarith
        let L : (ι → ℝ) →ₗ[ℝ] E := ∑ a, (LinearMap.proj a : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight
          (xx m (co b a) (u a) x)
        have hL : ∀ s, L s = ∑ a, s a • xx m (co b a) (u a) x := fun s => by
          show (∑ a, (LinearMap.proj a : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (xx m (co b a) (u a) x)) s = _
          rw [LinearMap.sum_apply]
          rfl
        have hinj : Function.Injective L := by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro s hs
          have h1 := low s
          rw [← hL, hs, map_zero] at h1
          have h2 : ∑ a, s a ^ 2 ≤ 0 := by
            have h3 : κ / 2 * ∑ a, s a ^ 2 ≤ κ / 2 * 0 := by
              rw [mul_zero]
              exact h1
            exact le_of_mul_le_mul_left h3 (by linarith)
          funext a
          have h4 : s a ^ 2 ≤ 0 := (Finset.single_le_sum (f := fun a => s a ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans h2
          exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _))
        have hfr : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ E := by
          rw [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b]
        obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hinj (b k)
        rw [hL] at hs
        have h1 := low s
        rw [hs] at h1
        have h2 : m.g x (b k) (b k) ≤ Q := (le_abs_self _).trans (hbQ x)
        have h3 : ∑ a, s a ^ 2 ≤ 2 / κ * Q := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
          linarith
        have h4 : ψ x = ∑ a, s a * qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x := by
          obtain ⟨R, hR⟩ := curv_lin m x (b i) (b j)
          show m.g x (m.curvature x (b j) (b k) (b i)) (b l) = _
          rw [hR, ← hs, map_sum, map_sum, ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          unfold qq
          rw [hR]
        have h5 : ψ x ^ 2 ≤ (∑ a, s a ^ 2) *
            ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2 := by
          rw [h4]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have h6 : 0 ≤ 2 * M ^ 2 / κ * F x := mul_nonneg (by positivity) (hF0 x)
        exact (h5.trans (mul_le_mul_of_nonneg_right h3 hsq)).trans (le_add_of_nonneg_right h6)
      · have h1 : ψ x ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbM x) 2
        have h2 : M ^ 2 ≤ 2 * M ^ 2 / κ * F x := by
          have h3 : M ^ 2 = 2 * M ^ 2 / κ * (κ / 2) := by
            field_simp
          conv_lhs => rw [h3]
          exact mul_le_mul_of_nonneg_left hx.le (by positivity)
        have h4 : 0 ≤ 2 / κ * Q * ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2 :=
          mul_nonneg (by positivity) hsq
        linarith
    have cs : CP b fun x => ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2 :=
      CP.sum _ fun a _ => (cq a).sq
    have i1 : nn b ψ ≤ 2 / κ * Q *
        mn b (fun x => ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2) +
        2 * M ^ 2 / κ * mn b F := by
      rw [← mn_cm, ← mn_cm, ← mn_add ((CP.const _).mul cs) ((CP.const _).mul hF)]
      exact mn_mono hψ.cp.sq (((CP.const _).mul cs).add ((CP.const _).mul hF)) pt
    have i2 : mn b (fun x => ∑ a, qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2) ≤
        (Fintype.card ι : ℝ) * C * δ := by
      rw [mn_sum _ fun a _ => (cq a).sq]
      calc ∑ a, mn b (fun x => qq m (b i) (b j) (b l) (xx m (co b a) (u a)) x ^ 2)
          ≤ ∑ _a : ι, C * δ ^ 2 := Finset.sum_le_sum fun a _ => hq δ _ _ (hu a)
        _ = (Fintype.card ι : ℝ) * C * δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ ≤ (Fintype.card ι : ℝ) * C * δ :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have i3 : mn b F ≤ (∑ a, ∑ a', D a a') * δ := by
      show mn b (fun x => ∑ a, ∑ a', |hh m (co b a) (co b a') (u a) (u a') x -
        mn b (hh m (co b a) (co b a') (u a) (u a'))|) ≤ _
      rw [mn_sum _ fun a _ => CP.sum _ fun a' _ => cH a a', Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mn_sum _ fun a' _ => cH a a', Finset.sum_mul]
      exact Finset.sum_le_sum fun a' _ => hd a a' δ _ _ hδ hδ2 (hu a) (hu a')
    have i4 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 2 / κ * Q)
    have i5 := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 2 * M ^ 2 / κ)
    calc nn b ψ ≤ 2 / κ * Q * ((Fintype.card ι : ℝ) * C * δ) +
          2 * M ^ 2 / κ * ((∑ a, ∑ a', D a a') * δ) := i1.trans (add_le_add i4 i5)
      _ = T * δ := by
          rw [hT]
          ring
  have hzero : nn b ψ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (nn_nonneg _)
    have ht0 : 0 < min 1 (ε / (T + 1)) := lt_min one_pos (by positivity)
    refine (key _ ht0 (min_le_left _ _)).trans ?_
    have h1 : (T + 1) * min 1 (ε / (T + 1)) ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [zero_add]
    linarith
  have h1 := mn_eq_zero hψ.cp.sq (fun x => sq_nonneg _) hzero x
  exact pow_eq_zero_iff two_ne_zero |>.1 h1

/-- Ricci-flat metrics on tori are flat. -/
theorem flat_of_ric (h : InL b Λ) (hRic : ∀ x v w, m.ricci x v w = 0) (x v w : E) :
    m.curvature x v w = 0 := by
  have hc := chr_sp m h
  have h1 : ∀ i j k, m.curvature x (b j) (b k) (b i) = 0 := by
    intro i j k
    apply g_inj m x
    rw [map_zero, cov_ex b (m.g x (m.curvature x (b j) (b k) (b i)))]
    exact Finset.sum_eq_zero fun l _ => by rw [curv_basis m h hRic i j k l x, zero_smul]
  have h2 : ∀ i j, m.curvature x (b j) w (b i) = 0 := by
    intro i j
    obtain ⟨L, hL⟩ := curv_lin m x (b i) (b j)
    rw [hL, ← sum_co b w, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, ← hL, h1, smul_zero]
  have h3 : ∀ i, m.curvature x v w (b i) = 0 := by
    intro i
    let L : E →L[ℝ] E := ((fderiv ℝ m.christoffel x (b i)).flip w -
      ((fderiv ℝ m.christoffel x).flip (b i)).flip w) +
      (m.christoffel x (b i)).comp ((m.christoffel x).flip w) -
      (m.christoffel x).flip (m.christoffel x (b i) w)
    have hL : ∀ v, m.curvature x v w (b i) = L v := fun v => rfl
    rw [hL, ← sum_co b v, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, ← hL, h2, smul_zero]
  ext y
  rw [← sum_co b y, map_sum, ContinuousLinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, h3, smul_zero]

end conclusion

end OMA.mo_450841_proof

open OMA.S_mo_450841 OMA.mo_450841_proof in
theorem OMA.solution : type_of% @OMA.S_mo_450841.main := by
  intro n _ Λ _ _ m hRic x v w
  classical
  haveI : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  haveI : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  let b₀ := Module.Free.chooseBasis ℤ Λ
  let b := b₀.ofZLatticeBasis ℝ Λ
  have h : InL b Λ := fun i => by
    show (b₀.ofZLatticeBasis ℝ Λ) i ∈ Λ
    rw [Module.Basis.ofZLatticeBasis_apply]
    exact (b₀ i).2
  exact flat_of_ric m h hRic x v w
