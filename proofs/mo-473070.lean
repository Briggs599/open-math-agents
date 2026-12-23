import OMAStatements.S_mo_473070
import Mathlib

namespace OMA.mo_473070_proof

open OMA.S_mo_473070

open IntermediateField

section general

variable {L K : Type} [Field L] [Field K] [Algebra L K] {I : K}

lemma int_I (hI : I * I = -1) : IsIntegral L I :=
  ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.monic_X_pow_add_C _ two_ne_zero, by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_one]
    linear_combination hI⟩

lemma form (hI : I * I = -1) {z : K} (hz : z ∈ L⟮I⟯) :
    ∃ a b : L, z = algebraMap L K a + algebraMap L K b * I := by
  have hz' : z ∈ Algebra.adjoin L {I} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (int_I hI).isAlgebraic]
    exact hz
  refine Algebra.adjoin_induction
    (p := fun z _ => ∃ a b : L, z = algebraMap L K a + algebraMap L K b * I) ?_ ?_ ?_ ?_ hz'
  · intro x hx
    exact ⟨0, 1, by rw [Set.mem_singleton_iff.1 hx]; simp⟩
  · intro r
    exact ⟨r, 0, by simp⟩
  · rintro x y _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
  · rintro x y _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    refine ⟨a * a' - b * b', a * b' + b * a', ?_⟩
    simp only [map_add, map_sub, map_mul]
    linear_combination (algebraMap L K b * algebraMap L K b') * hI

lemma irr_of_nosq (hL : ∀ x : L, x * x ≠ -1) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial L) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Polynomial.natDegree_X_pow_add_C]
    simp
  · intro x hx
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hx
    exact hL x (by linear_combination hx)

lemma finrank_two (hI : I * I = -1) (hL : ∀ x : L, x * x ≠ -1) :
    Module.finrank L L⟮I⟯ = 2 := by
  rw [IntermediateField.adjoin.finrank (int_I hI),
    ← minpoly.eq_of_irreducible_of_monic (irr_of_nosq hL) ?_
      (Polynomial.monic_X_pow_add_C _ two_ne_zero), Polynomial.natDegree_X_pow_add_C]
  rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
  linear_combination hI

lemma nosq_of_closed [Algebra ℝ L]
    (hc : ∀ x : L, IsAlgebraic ℝ x → x ∈ Set.range (algebraMap ℝ L)) (x : L) : x * x ≠ -1 := by
  intro hx
  obtain ⟨r, rfl⟩ := hc x (int_I hx).isAlgebraic
  have h : r * r = -1 := (algebraMap ℝ L).injective (by rw [map_mul, hx, map_neg, map_one])
  nlinarith [mul_self_nonneg r]

lemma closed_of_nosq [Algebra ℝ L] (hL : ∀ x : L, x * x ≠ -1) (x : L) (hx : IsAlgebraic ℝ x) :
    x ∈ Set.range (algebraMap ℝ L) := by
  haveI : Algebra.IsAlgebraic ℝ ℝ⟮x⟯ := isAlgebraic_adjoin_simple hx.isIntegral
  rcases Real.nonempty_algEquiv_or ℝ⟮x⟯ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · refine ⟨e ⟨x, mem_adjoin_simple_self ℝ x⟩, ?_⟩
    have h : algebraMap ℝ ℝ⟮x⟯ (e ⟨x, mem_adjoin_simple_self ℝ x⟩) =
        ⟨x, mem_adjoin_simple_self ℝ x⟩ := e.injective (by rw [e.commutes]; rfl)
    exact congrArg Subtype.val h
  · have h : e.symm Complex.I * e.symm Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    exact absurd (congrArg Subtype.val h) (hL _)

lemma aut_ext {y : K} (ht : L⟮y⟯ = ⊤) {g₁ g₂ : K ≃ₐ[L] K} (h : g₁ y = g₂ y) : g₁ = g₂ := by
  refine AlgEquiv.ext fun e => ?_
  have he : e ∈ L⟮y⟯ := by rw [ht]; exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction L (p := fun x _ => g₁ x = g₂ x) ?_ ?_ ?_ ?_ ?_ he
  · intro x hx
    rw [Set.mem_singleton_iff.1 hx, h]
  · intro x
    rw [g₁.commutes, g₂.commutes]
  · intro a b _ _ ha hb
    rw [map_add, map_add, show g₁ a = g₂ a from ha, show g₁ b = g₂ b from hb]
  · intro a _ ha
    rw [map_inv₀, map_inv₀, show g₁ a = g₂ a from ha]
  · intro a b _ _ ha hb
    rw [map_mul, map_mul, show g₁ a = g₂ a from ha, show g₁ b = g₂ b from hb]

/-- The ring homomorphism `ℂ → K` that sends `i` to `I`. -/
noncomputable def cmap (r : ℝ →+* K) (I : K) (hI : I * I = -1) : ℂ →+* K where
  toFun w := r w.re + r w.im * I
  map_one' := by simp
  map_zero' := by simp
  map_add' v w := by
    simp only [Complex.add_re, Complex.add_im, map_add]
    ring
  map_mul' v w := by
    simp only [Complex.mul_re, Complex.mul_im, map_add, map_sub, map_mul]
    linear_combination (-(r v.im * r w.im)) * hI

end general

section cover

variable {n : ℕ} {F E EC : Type} [Field F] [Field E] [Field EC] [Algebra ℝ E]
  [Algebra F E] [Algebra E EC] [Algebra F EC] [IsScalarTower F E EC] {I : EC} {c : EC ≃ₐ[E] EC}

lemma I_ne (hI : I * I = -1) : I ≠ 0 := by
  rintro rfl
  simp at hI

lemma memF (I : EC) (x : F) : algebraMap F EC x ∈ F⟮I⟯ := IntermediateField.algebraMap_mem _ x

lemma g_fix (g : EC ≃ₐ[F⟮I⟯] EC) {z : EC} (hz : z ∈ F⟮I⟯) : g z = z := g.commutes ⟨z, hz⟩

lemma c_F (c : EC ≃ₐ[E] EC) (x : F) : c (algebraMap F EC x) = algebraMap F EC x := by
  rw [IsScalarTower.algebraMap_apply F E EC, c.commutes]

lemma indep (h : IsRealCover n (F := F) I c) {a b e : E}
    (hh : algebraMap E EC e = algebraMap E EC a + algebraMap E EC b * I) : b = 0 ∧ e = a := by
  haveI : CharZero EC :=
    charZero_of_injective_ringHom ((algebraMap E EC).comp (algebraMap ℝ E)).injective
  have h2 := congrArg c hh
  rw [map_add, map_mul, c.commutes, c.commutes, c.commutes, h.conj] at h2
  have h3 : algebraMap E EC b * (2 * I) = 0 := by linear_combination h2 - hh
  have h4 : b = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact (map_eq_zero _).1 h5
    · exact absurd h5 (mul_ne_zero two_ne_zero (I_ne h.sq))
  subst h4
  exact ⟨rfl, (algebraMap E EC).injective (by simpa using hh)⟩

lemma formE (h : IsRealCover n (F := F) I c) (z : EC) :
    ∃ a b : E, z = algebraMap E EC a + algebraMap E EC b * I :=
  form h.sq (by rw [h.gen]; exact IntermediateField.mem_top)

lemma desc (h : IsRealCover n (F := F) I c) {e : E} (he : algebraMap E EC e ∈ F⟮I⟯) :
    ∃ f : F, algebraMap F E f = e := by
  obtain ⟨a, b, hab⟩ := form h.sq he
  rw [IsScalarTower.algebraMap_apply F E EC a, IsScalarTower.algebraMap_apply F E EC b] at hab
  exact ⟨a, (indep h hab).2.symm⟩

lemma c_c (h : IsRealCover n (F := F) I c) (z : EC) : c (c z) = z := by
  obtain ⟨a, b, rfl⟩ := formE h z
  simp only [map_add, map_mul, c.commutes, h.conj, map_neg, neg_neg]

lemma c_fix (h : IsRealCover n (F := F) I c) {z : EC} (hz : c z = z) :
    ∃ e : E, algebraMap E EC e = z := by
  haveI : CharZero EC :=
    charZero_of_injective_ringHom ((algebraMap E EC).comp (algebraMap ℝ E)).injective
  obtain ⟨a, b, rfl⟩ := formE h z
  rw [map_add, map_mul, c.commutes, c.commutes, h.conj] at hz
  have h3 : algebraMap E EC b * (2 * I) = 0 := by linear_combination -hz
  rcases mul_eq_zero.1 h3 with h5 | h5
  · exact ⟨a, by rw [h5, zero_mul, add_zero]⟩
  · exact absurd h5 (mul_ne_zero two_ne_zero (I_ne h.sq))

lemma c_mem (h : IsRealCover n (F := F) I c) {z : EC} (hz : z ∈ F⟮I⟯) : c z ∈ F⟮I⟯ := by
  obtain ⟨a, b, rfl⟩ := form h.sq hz
  rw [map_add, map_mul, c_F, c_F, h.conj]
  exact add_mem (memF I a) (mul_mem (memF I b) (neg_mem (mem_adjoin_simple_self F I)))

lemma degK (h : IsRealCover n (F := F) I c) : Module.finrank F⟮I⟯ EC = n := by
  have hns := nosq_of_closed h.closed
  have h1 : Module.finrank F F⟮I⟯ = 2 := finrank_two h.sq fun x hx =>
    hns (algebraMap F E x) (by rw [← map_mul, hx, map_neg, map_one])
  have h2 := IntermediateField.finrank_top' (F := E) (E := EC)
  rw [← h.gen, finrank_two h.sq hns] at h2
  have h3 := Module.finrank_mul_finrank F E EC
  have h4 := Module.finrank_mul_finrank F F⟮I⟯ EC
  rw [h.degree, ← h2] at h3
  rw [h1] at h4
  omega

lemma eig (g : EC ≃ₐ[F⟮I⟯] EC) {Y : EC} (hY : Y ^ n ∈ F⟮I⟯) : ∃ ζ : EC, ζ ^ n = 1 ∧ g Y = ζ * Y := by
  by_cases h0 : Y = 0
  · exact ⟨1, one_pow _, by rw [h0, map_zero, mul_zero]⟩
  · exact ⟨g Y / Y, by rw [div_pow, ← map_pow, g_fix g hY, div_self (pow_ne_zero n h0)],
      (div_mul_cancel₀ _ h0).symm⟩

variable [Algebra ℝ F] [IsScalarTower ℝ F E]

lemma cmap_mem (hI : I * I = -1) (w : ℂ) :
    cmap ((algebraMap F EC).comp (algebraMap ℝ F)) I hI w ∈ F⟮I⟯ :=
  add_mem (memF I _) (mul_mem (memF I _) (mem_adjoin_simple_self F I))

lemma cmap_conj (h : IsRealCover n (F := F) I c) (w : ℂ) :
    c (cmap ((algebraMap F EC).comp (algebraMap ℝ F)) I h.sq w) =
      cmap ((algebraMap F EC).comp (algebraMap ℝ F)) I h.sq ((starRingEnd ℂ) w) := by
  change c (algebraMap F EC (algebraMap ℝ F w.re) + algebraMap F EC (algebraMap ℝ F w.im) * I) =
    algebraMap F EC (algebraMap ℝ F ((starRingEnd ℂ) w).re) +
      algebraMap F EC (algebraMap ℝ F ((starRingEnd ℂ) w).im) * I
  rw [map_add, map_mul, c_F, c_F, h.conj, Complex.conj_re, Complex.conj_im, map_neg, map_neg]
  ring

lemma root_one (h : IsRealCover n (F := F) I c) {ζ : EC} (hζ : ζ ^ n = 1) :
    ζ ∈ F⟮I⟯ ∧ c ζ * ζ = 1 := by
  haveI : NeZero n := ⟨h.pos.ne'⟩
  have hw := Complex.isPrimitiveRoot_exp n h.pos.ne'
  obtain ⟨i, _, hi⟩ := (hw.map_of_injective
    (cmap ((algebraMap F EC).comp (algebraMap ℝ F)) I h.sq).injective).eq_pow_of_pow_eq_one hζ
  rw [← map_pow] at hi
  have hw1 : (Complex.exp (2 * Real.pi * Complex.I / n) ^ i) ^ n = 1 := by
    rw [← pow_mul, mul_comm i n, pow_mul, hw.pow_eq_one, one_pow]
  rw [← hi]
  refine ⟨cmap_mem h.sq _, ?_⟩
  rw [cmap_conj h, ← map_mul, Complex.conj_mul', Complex.norm_eq_one_of_pow_eq_one hw1 h.pos.ne']
  simp

lemma prim (h : IsRealCover n (F := F) I c) : ∃ ζ : F⟮I⟯, IsPrimitiveRoot ζ n := by
  have hw := (Complex.isPrimitiveRoot_exp n h.pos.ne').map_of_injective
    (cmap ((algebraMap F EC).comp (algebraMap ℝ F)) I h.sq).injective
  refine ⟨⟨_, cmap_mem h.sq (Complex.exp (2 * Real.pi * Complex.I / n))⟩, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap F⟮I⟯ EC) hw
    (algebraMap F⟮I⟯ EC).injective

lemma inv_of_root (h : IsRealCover n (F := F) I c) {f : F} {y : E}
    (hy : y ^ n = algebraMap F E f) (ht : F⟮y⟯ = ⊤) : ConjugationInverts F I c := by
  intro g z
  have hY : (algebraMap E EC y) ^ n ∈ F⟮I⟯ := by
    rw [← map_pow, hy, ← IsScalarTower.algebraMap_apply F E EC]
    exact memF I f
  obtain ⟨ζ, hζ, hgY⟩ := eig g hY
  obtain ⟨hζK, hcζ⟩ := root_one h hζ
  have hAy : g (c (g (c (algebraMap E EC y)))) = algebraMap E EC y := by
    have h1 := congrArg g hcζ
    rw [map_mul, g_fix g hζK, map_one] at h1
    rw [c.commutes, hgY, map_mul, c.commutes, map_mul, hgY, ← mul_assoc, h1, one_mul]
  have hAE : ∀ e : E, g (c (g (c (algebraMap E EC e)))) = algebraMap E EC e := by
    intro e
    have he : e ∈ F⟮y⟯ := by rw [ht]; exact IntermediateField.mem_top
    refine IntermediateField.adjoin_induction F
      (p := fun x _ => g (c (g (c (algebraMap E EC x)))) = algebraMap E EC x) ?_ ?_ ?_ ?_ ?_ he
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact hAy
    · intro x
      have hx : algebraMap E EC (algebraMap F E x) ∈ F⟮I⟯ := by
        rw [← IsScalarTower.algebraMap_apply F E EC]
        exact memF I x
      rw [c.commutes, g_fix g hx, c.commutes, g_fix g hx]
    · intro a b _ _ ha hb
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    · intro a _ ha
      simp only [map_inv₀]
      exact congrArg (·⁻¹) ha
    · intro a b _ _ ha hb
      simp only [map_mul]
      exact congrArg₂ (· * ·) ha hb
  have hII := mem_adjoin_simple_self F I
  have hAI : g (c (g (c I))) = I := by
    rw [h.conj, map_neg, g_fix g hII, map_neg, h.conj, neg_neg, g_fix g hII]
  apply g.injective
  rw [g.apply_symm_apply]
  obtain ⟨a, b, rfl⟩ := formE h z
  simp only [map_add, map_mul]
  rw [hAE a, hAE b, hAI]

lemma root_of_inv (h : IsRealCover n (F := F) I c) (hi : ConjugationInverts F I c) :
    ∃ (f : F) (y : E), f ≠ 0 ∧ y ^ n = algebraMap F E f ∧ F⟮y⟯ = ⊤ := by
  haveI := h.galois
  haveI := h.cyclic
  haveI : FiniteDimensional F⟮I⟯ EC :=
    Module.finite_of_finrank_pos (by rw [degK h]; exact h.pos)
  haveI : CharZero EC :=
    charZero_of_injective_ringHom ((algebraMap E EC).comp (algebraMap ℝ E)).injective
  have hII := mem_adjoin_simple_self F I
  obtain ⟨α, hα0, hαn, hα⟩ : ∃ α : EC, α ≠ 0 ∧ α ^ n ∈ F⟮I⟯ ∧ F⟮I⟯⟮α⟯ = ⊤ := by
    obtain ⟨ζ, hζ⟩ := prim h
    obtain ⟨α, ⟨k, hk⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic F⟮I⟯ EC
      ⟨ζ, by rw [degK h]; exact (mem_primitiveRoots h.pos).2 hζ⟩
    rw [degK h] at hk
    by_cases h0 : α = 0
    · refine ⟨1, one_ne_zero, by rw [one_pow]; exact one_mem _, ?_⟩
      rw [IntermediateField.adjoin_one, ← hα, h0, IntermediateField.adjoin_zero]
    · exact ⟨α, h0, by rw [← hk]; exact k.2, hα⟩
  have key : ∀ g : EC ≃ₐ[F⟮I⟯] EC, ∃ ζ : EC, g α = ζ * α ∧ g (c α) = ζ * c α := by
    intro g
    obtain ⟨ζ, hζ, hg⟩ := eig g hαn
    obtain ⟨hζK, hcζ⟩ := root_one h hζ
    have h1 : g.symm α = c ζ * α := by
      have h2 := congrArg g hcζ
      rw [map_mul, g_fix g hζK, map_one] at h2
      apply g.injective
      rw [g.apply_symm_apply, map_mul, hg, ← mul_assoc, h2, one_mul]
    have h3 : g (c α) = c (g.symm α) := by rw [← hi g α, c_c h]
    rw [h1, map_mul, c_c h] at h3
    exact ⟨ζ, hg, h3⟩
  obtain ⟨v, hv0, hcv, hgv⟩ : ∃ v : EC, v ≠ 0 ∧ c v = v ∧
      ∀ g : EC ≃ₐ[F⟮I⟯] EC, ∃ ζ : EC, g α = ζ * α ∧ g v = ζ * v := by
    by_cases h0 : α + c α = 0
    · refine ⟨I * α, mul_ne_zero (I_ne h.sq) hα0, ?_, fun g => ?_⟩
      · rw [map_mul, h.conj]
        linear_combination (-I) * h0
      · obtain ⟨ζ, hg, _⟩ := key g
        exact ⟨ζ, hg, by rw [map_mul, g_fix g hII, hg]; ring⟩
    · refine ⟨α + c α, h0, by rw [map_add, c_c h, add_comm], fun g => ?_⟩
      obtain ⟨ζ, hg, hg'⟩ := key g
      exact ⟨ζ, hg, by rw [map_add, hg, hg']; ring⟩
  have hq : v / α ∈ F⟮I⟯ := by
    obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F⟮I⟯) (v / α)).2 (by
      intro g
      obtain ⟨ζ, hg, hg'⟩ := hgv g
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hg
        exact hα0 ((map_eq_zero g).1 hg)
      rw [map_div₀, hg, hg', mul_div_mul_left _ _ hζ0])
    rw [← hq]
    exact q.2
  have hvn : v ^ n ∈ F⟮I⟯ := by
    have h1 : v ^ n = (v / α) ^ n * α ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hα0]
    rw [h1]
    exact mul_mem (pow_mem hq n) hαn
  have hvt : F⟮I⟯⟮v⟯ = ⊤ := by
    rw [eq_top_iff, ← hα]
    refine adjoin_simple_le_iff.2 ?_
    have h1 : α = (v / α)⁻¹ * v := by
      rw [inv_div, div_mul_cancel₀ _ hv0]
    have h2 : v / α ∈ F⟮I⟯⟮v⟯ :=
      IntermediateField.algebraMap_mem F⟮I⟯⟮v⟯ (⟨v / α, hq⟩ : F⟮I⟯)
    rw [h1]
    exact mul_mem (inv_mem h2) (mem_adjoin_simple_self _ v)
  have hvi : IsIntegral F⟮I⟯ v := Algebra.IsIntegral.isIntegral v
  obtain ⟨y, rfl⟩ := c_fix h hcv
  obtain ⟨f, hf⟩ := desc h (e := y ^ n) (by rw [map_pow]; exact hvn)
  refine ⟨f, y, ?_, hf.symm, ?_⟩
  · intro hf0
    rw [hf0, map_zero] at hf
    exact hv0 (by rw [(pow_eq_zero_iff h.pos.ne').1 hf.symm, map_zero])
  · refine top_unique fun e _ => ?_
    have he : algebraMap E EC e ∈ Algebra.adjoin F⟮I⟯ {algebraMap E EC y} := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hvi.isAlgebraic, hvt]
      exact (IntermediateField.mem_top : _ ∈ (⊤ : IntermediateField F⟮I⟯ EC))
    have h1 : ∃ a ∈ F⟮y⟯, ∃ b ∈ F⟮y⟯,
        algebraMap E EC e = algebraMap E EC a + algebraMap E EC b * I := by
      refine Algebra.adjoin_induction (p := fun z _ => ∃ a ∈ F⟮y⟯, ∃ b ∈ F⟮y⟯,
        z = algebraMap E EC a + algebraMap E EC b * I) ?_ ?_ ?_ ?_ he
      · intro x hx
        exact ⟨y, mem_adjoin_simple_self F y, 0, zero_mem _, by
          rw [Set.mem_singleton_iff.1 hx]; simp⟩
      · intro r
        obtain ⟨a, b, hab⟩ := form h.sq r.2
        refine ⟨algebraMap F E a, IntermediateField.algebraMap_mem _ a,
          algebraMap F E b, IntermediateField.algebraMap_mem _ b, ?_⟩
        rw [← IsScalarTower.algebraMap_apply F E EC, ← IsScalarTower.algebraMap_apply F E EC]
        exact hab
      · rintro x x' _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by simp only [map_add]; ring⟩
      · rintro x x' _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a' - b * b', sub_mem (mul_mem ha ha') (mul_mem hb hb'),
          a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), ?_⟩
        simp only [map_add, map_sub, map_mul]
        linear_combination (algebraMap E EC b * algebraMap E EC b') * h.sq
    obtain ⟨a, ha, b, _, hab⟩ := h1
    rw [(indep h hab).2]
    exact ha

omit [Algebra ℝ F] [IsScalarTower ℝ F E] in
lemma inv_two (h : IsRealCover 2 (F := F) I c) : ConjugationInverts F I c := by
  intro g z
  haveI := h.galois
  haveI : FiniteDimensional F⟮I⟯ EC :=
    Module.finite_of_finrank_pos (by rw [degK h]; exact h.pos)
  have card : Nat.card (EC ≃ₐ[F⟮I⟯] EC) = 2 := by rw [IsGalois.card_aut_eq_finrank, degK h]
  let g' : EC ≃ₐ[F⟮I⟯] EC := AlgEquiv.ofRingEquiv
    (f := (c.toRingEquiv.trans g.toRingEquiv).trans c.toRingEquiv) (fun x => by
      change c (g (c (x : EC))) = x
      rw [g_fix g (c_mem h x.2), c_c h])
  have hg' : ∀ w, g' w = c (g (c w)) := fun _ => rfl
  suffices hs : g' = g.symm by rw [← hg', hs]
  obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' (1 : EC ≃ₐ[F⟮I⟯] EC)).1 card
  by_cases hg1 : g = 1
  · subst hg1
    refine AlgEquiv.ext fun w => ?_
    exact c_c h w
  · have h1 : g' ≠ 1 := fun e => hg1 (AlgEquiv.ext fun w => by
      have h3 : g' (c w) = c w := by rw [e]; rfl
      rw [hg', c_c h] at h3
      exact c.injective h3)
    have h2 : g.symm ≠ 1 := fun e => hg1 (AlgEquiv.ext fun w => by
      have h3 : g.symm (g w) = g w := by rw [e]; rfl
      rw [g.symm_apply_apply] at h3
      exact h3.symm)
    exact (hu _ h1).trans (hu _ h2).symm

omit [Algebra ℝ F] [IsScalarTower ℝ F E] in
lemma not_of_galois (h : IsRealCover n (F := F) I c) (hn : 3 ≤ n) (hG : IsGalois F E) {f : F}
    {y : E} (hf : f ≠ 0) (hy : y ^ n = algebraMap F E f) (ht : F⟮y⟯ = ⊤) : False := by
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).2 hf
  have y0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow h.pos.ne'] at hy
    exact hf' hy.symm
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [h.degree]; exact h.pos)
  have key : ∀ g : E ≃ₐ[F] E, g y = y ∨ g y = -y := by
    intro g
    have hζ : (g y / y) ^ n = 1 := by
      rw [div_pow, ← map_pow, hy, g.commutes, div_self hf']
    have hg : g y = g y / y * y := (div_mul_cancel₀ _ y0).symm
    obtain ⟨r, hr⟩ := h.closed (g y / y)
      (IsIntegral.of_pow h.pos (by rw [hζ]; exact isIntegral_one)).isAlgebraic
    have hr1 : r ^ n = 1 := (algebraMap ℝ E).injective (by rw [map_pow, hr, hζ, map_one])
    rw [← hr] at hg
    rcases (pow_eq_one_iff_of_ne_zero h.pos.ne').1 hr1 with h1 | ⟨h1, _⟩
    · left
      rw [h1, map_one, one_mul] at hg
      exact hg
    · right
      rw [h1, map_neg, map_one, neg_one_mul] at hg
      exact hg
  classical
  have inj : Function.Injective (fun g : E ≃ₐ[F] E => decide (g y = y)) := by
    intro g₁ g₂ h12
    have h12' : (g₁ y = y) ↔ (g₂ y = y) := decide_eq_decide.1 h12
    refine aut_ext ht ?_
    by_cases h1 : g₁ y = y
    · rw [h1, h12'.1 h1]
    · rw [(key g₁).resolve_left h1, (key g₂).resolve_left fun h2 => h1 (h12'.2 h2)]
  have h1 := Nat.card_le_card_of_injective _ inj
  have h2 : Nat.card Bool = 2 := by simp
  rw [IsGalois.card_aut_eq_finrank, h.degree, h2] at h1
  omega

lemma cover_of_galois (hn : 0 < n) (hd : Module.finrank F E = n)
    (hns : ∀ x : E, x * x ≠ -1) (hI : I * I = -1) (hg : E⟮I⟯ = ⊤) (hc : c I = -I)
    (hG : IsGalois F E) (hcyc : IsCyclic (E ≃ₐ[F] E)) : IsRealCover n (F := F) I c := by
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hd]; exact hn)
  haveI : CharZero F := charZero_of_injective_ringHom (algebraMap ℝ F).injective
  haveI n1 : Normal F (IsScalarTower.toAlgHom F E EC).fieldRange :=
    Normal.of_algEquiv (IsScalarTower.toAlgHom F E EC).equivFieldRange
  haveI : Algebra.IsQuadraticExtension F F⟮I⟯ :=
    { finrank_eq_two' := finrank_two hI fun x hx =>
        hns (algebraMap F E x) (by rw [← map_mul, hx, map_neg, map_one]) }
  have sup : (IsScalarTower.toAlgHom F E EC).fieldRange ⊔ F⟮I⟯ = ⊤ := by
    refine top_unique fun z _ => ?_
    obtain ⟨a, b, rfl⟩ := form (L := E) hI (z := z) (by rw [hg]; exact IntermediateField.mem_top)
    have hE : ∀ e : E, algebraMap E EC e ∈ (IsScalarTower.toAlgHom F E EC).fieldRange ⊔ F⟮I⟯ :=
      fun e => (le_sup_left : (IsScalarTower.toAlgHom F E EC).fieldRange ≤ _) ⟨e, rfl⟩
    exact add_mem (hE a) (mul_mem (hE b)
      ((le_sup_right : F⟮I⟯ ≤ _) (mem_adjoin_simple_self F I)))
  have n2 : Normal F ((IsScalarTower.toAlgHom F E EC).fieldRange ⊔ F⟮I⟯ :
    IntermediateField F EC) := inferInstance
  rw [sup] at n2
  haveI n3 : Normal F EC := Normal.of_algEquiv IntermediateField.topEquiv
  haveI g1 : IsGalois F EC := { }
  refine ⟨hn, hd, closed_of_nosq hns, hI, hg, hc, IsGalois.tower_top_of_isGalois F F⟮I⟯ EC, ?_⟩
  refine isCyclic_of_injective ((AlgEquiv.restrictNormalHom (F := F) (K₁ := EC) E).comp
    (AlgEquiv.restrictScalarsHom F : (EC ≃ₐ[F⟮I⟯] EC) →* (EC ≃ₐ[F] EC))) ?_
  refine (injective_iff_map_eq_one _).2 fun g hg1 => AlgEquiv.ext fun z => ?_
  have h1 : (g.restrictScalars F).restrictNormal E = 1 := hg1
  have h2 : ∀ e : E, g (algebraMap E EC e) = algebraMap E EC e := by
    intro e
    have h3 := AlgEquiv.restrictNormal_commutes (g.restrictScalars F) E e
    rw [h1] at h3
    exact h3.symm
  obtain ⟨a, b, rfl⟩ := form (L := E) hI (z := z) (by rw [hg]; exact IntermediateField.mem_top)
  rw [map_add, map_mul, h2, h2, g_fix g (mem_adjoin_simple_self F I)]
  rfl

end cover

section ideals

lemma lb_iff {n : ℕ} (hn : 0 < n) (A F E : Type) [CommRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field E] [Algebra F E] : ComesFromLineBundle n A F E ↔
      ∃ (f : F) (y : E), f ≠ 0 ∧ y ^ n = algebraMap F E f ∧ F⟮y⟯ = ⊤ := by
  constructor
  · rintro ⟨_, _, f, y, hf, _, _, hy, ht⟩
    exact ⟨f, y, hf, hy, ht⟩
  · rintro ⟨f, y, hf, hy, ht⟩
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) f
    have hab' : f * algebraMap A F (b : A) = algebraMap A F a := hab
    have hb0 : algebraMap A F (b : A) ≠ 0 := (IsLocalization.map_units F b).ne_zero
    have ha0 : algebraMap A F a ≠ 0 := by rw [← hab']; exact mul_ne_zero hf hb0
    have hu : ∀ x : F, x ≠ 0 → FractionalIdeal.spanSingleton (nonZeroDivisors A) x *
        FractionalIdeal.spanSingleton (nonZeroDivisors A) x⁻¹ = 1 := by
      intro x hx
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hx,
        FractionalIdeal.spanSingleton_one]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨⟨FractionalIdeal.spanSingleton (nonZeroDivisors A) (algebraMap A F (b : A))⁻¹,
      FractionalIdeal.spanSingleton (nonZeroDivisors A) (algebraMap A F (b : A)),
      by rw [mul_comm]; exact hu _ hb0, hu _ hb0⟩, Ideal.span {a * (b : A) ^ m}, f, y, hf,
      ?_, ?_, hy, ht⟩
    · rw [FractionalIdeal.coeIdeal_span_singleton]
      have h0 : algebraMap A F (a * (b : A) ^ m) ≠ 0 := by
        rw [map_mul, map_pow]
        exact mul_ne_zero ha0 (pow_ne_zero m hb0)
      exact ⟨⟨_, _, hu _ h0, by rw [mul_comm]; exact hu _ h0⟩, rfl⟩
    · change FractionalIdeal.spanSingleton (nonZeroDivisors A) (algebraMap A F (b : A))⁻¹ ^
        (m + 1) * _ = _
      rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_pow,
        FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 1
      have h1 := inv_mul_cancel₀ hb0
      rw [map_mul, map_pow, ← hab']
      calc (algebraMap A F (b : A))⁻¹ ^ (m + 1) *
            (f * algebraMap A F (b : A) * algebraMap A F (b : A) ^ m)
          = f * ((algebraMap A F (b : A))⁻¹ ^ (m + 1) * algebraMap A F (b : A) ^ (m + 1)) := by
            rw [pow_succ (algebraMap A F (b : A)) m]
            generalize (algebraMap A F (b : A))⁻¹ ^ (m + 1) = t
            ring
        _ = f := by rw [← mul_pow, h1, one_pow, mul_one]

end ideals

section permutation

lemma frac_nosq (σ : Type) (x : FractionRing (MvPolynomial σ ℝ)) : x * x ≠ -1 := by
  intro hx
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial σ ℝ)) x
  have hpq' : x * algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))
    (q : MvPolynomial σ ℝ) = algebraMap _ _ p := hpq
  have h1 : p * p = -((q : MvPolynomial σ ℝ) * q) := by
    apply IsFractionRing.injective (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))
    rw [map_neg, map_mul, map_mul, ← hpq']
    linear_combination (algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) q *
      algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) q) * hx
  refine nonZeroDivisors.ne_zero q.2 (MvPolynomial.funext fun t => ?_)
  have h2 := congrArg (MvPolynomial.eval t) h1
  rw [map_neg, map_mul, map_mul] at h2
  rw [map_zero]
  exact mul_self_eq_zero.1 (le_antisymm
    (by nlinarith [mul_self_nonneg (MvPolynomial.eval t p)]) (mul_self_nonneg _))

lemma exists_shift (n : ℕ) :
    ∃ s : FractionRing (MvPolynomial (ZMod n) ℝ) ≃ₐ[ℝ] FractionRing (MvPolynomial (ZMod n) ℝ),
      orderOf s = n := by
  let t : MvPolynomial (ZMod n) ℝ ≃ₐ[ℝ] MvPolynomial (ZMod n) ℝ :=
    MvPolynomial.renameEquiv ℝ (Equiv.addRight (1 : ZMod n))
  have ht : ∀ i : ZMod n, t (MvPolynomial.X i) = MvPolynomial.X (i + 1) := by
    intro i
    change MvPolynomial.rename _ (MvPolynomial.X i) = _
    rw [MvPolynomial.rename_X]
    rfl
  have hk : ∀ (k : ℕ) (i : ZMod n), (t ^ k) (MvPolynomial.X i) = MvPolynomial.X (i + k) := by
    intro k
    induction k with
    | zero => intro i; rw [pow_zero, Nat.cast_zero, add_zero]; rfl
    | succ k ih =>
      intro i
      rw [pow_succ', AlgEquiv.mul_apply, ih, ht, Nat.cast_succ, add_assoc]
  refine ⟨IsFractionRing.fieldEquivOfAlgEquivHom ℝ (FractionRing (MvPolynomial (ZMod n) ℝ)) t, ?_⟩
  rw [orderOf_injective _ (IsFractionRing.fieldEquivOfAlgEquivHom_injective ℝ
    (MvPolynomial (ZMod n) ℝ) ℝ (FractionRing (MvPolynomial (ZMod n) ℝ)))]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    have h1 : ((t ^ n : MvPolynomial (ZMod n) ℝ ≃ₐ[ℝ] MvPolynomial (ZMod n) ℝ) :
        MvPolynomial (ZMod n) ℝ →ₐ[ℝ] MvPolynomial (ZMod n) ℝ) = AlgHom.id ℝ _ := by
      refine MvPolynomial.algHom_ext fun i => ?_
      change (t ^ n) (MvPolynomial.X i) = MvPolynomial.X i
      rw [hk, ZMod.natCast_self, add_zero]
    exact AlgEquiv.ext fun p => DFunLike.congr_fun h1 p
  · have h1 := hk (orderOf t) 0
    rw [pow_orderOf_eq_one, zero_add] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 (MvPolynomial.X_injective h1).symm

lemma exists_conj (E : Type) [Field E] (hns : ∀ x : E, x * x ≠ -1) :
    ∃ (EC : Type) (_ : Field EC) (_ : Algebra E EC) (I : EC) (c : EC ≃ₐ[E] EC),
      I * I = -1 ∧ E⟮I⟯ = ⊤ ∧ c I = -I := by
  haveI : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)) :=
    ⟨irr_of_nosq hns⟩
  have hI : AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E) *
      AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E) = -1 := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)
    have h1 : (AdjoinRoot.of (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)) 1 = 1 := map_one _
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, h1] at h
    linear_combination h
  have hev : (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E).eval₂
      (Algebra.ofId E (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)))
      (-AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)) = 0 := by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    refine (congrArg (_ + ·) (map_one _)).trans ?_
    linear_combination hI
  let c0 := AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E)
    (Algebra.ofId E (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E))) _ hev
  have hc0 : c0 (AdjoinRoot.root _) = -AdjoinRoot.root _ := AdjoinRoot.liftAlgHom_root _ _ _ hev
  have hcc : c0.comp c0 = AlgHom.id E _ := by
    apply AdjoinRoot.algHom_ext
    change c0 (c0 (AdjoinRoot.root _)) = AdjoinRoot.root _
    rw [hc0, map_neg, hc0, neg_neg]
  exact ⟨AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial E), inferInstance,
    inferInstance, AdjoinRoot.root _, AlgEquiv.ofAlgHom c0 c0 hcc hcc, hI,
    IntermediateField.adjoin_root_eq_top _, hc0⟩

lemma exists_cover {n : ℕ} (hn : 0 < n) (E : Type) [Field E] [Algebra ℝ E]
    (hns : ∀ x : E, x * x ≠ -1) (s : E ≃ₐ[ℝ] E) (hs : orderOf s = n) :
    ∃ (F : IntermediateField ℝ E) (EC : Type) (_ : Field EC) (_ : Algebra E EC) (I : EC)
      (c : EC ≃ₐ[E] EC), IsRealCover n (F := F) I c ∧ IsGalois F E ∧ IsCyclic (E ≃ₐ[F] E) := by
  obtain ⟨EC, _, _, I, c, hI, hg, hc⟩ := exists_conj E hns
  have hcard : Nat.card (Subgroup.zpowers s) = n := by rw [Nat.card_zpowers, hs]
  haveI : Finite (Subgroup.zpowers s) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hn.ne')
  haveI hgal : IsGaloisGroup (Subgroup.zpowers s)
      (IntermediateField.fixedField (Subgroup.zpowers s)) E :=
    { faithful := inferInstance
      commutes := ⟨fun g f e => by
        have hf : g • (f : E) = f := f.2 g
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
        exact congrArg (· * (g • e)) hf⟩
      isInvariant := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩ }
  have hG : IsGalois (IntermediateField.fixedField (Subgroup.zpowers s)) E :=
    IsGaloisGroup.isGalois (Subgroup.zpowers s) _ E
  have hcyc : IsCyclic (E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers s)] E) :=
    isCyclic_of_surjective (IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers s)
      (IntermediateField.fixedField (Subgroup.zpowers s)) E) (MulEquiv.surjective _)
  have hd : Module.finrank (IntermediateField.fixedField (Subgroup.zpowers s)) E = n := by
    rw [← IsGaloisGroup.card_eq_finrank (Subgroup.zpowers s), hcard]
  exact ⟨IntermediateField.fixedField (Subgroup.zpowers s), EC, _, _, I, c,
    cover_of_galois hn hd hns hI hg hc hG hcyc, hG, hcyc⟩

end permutation

theorem covers : type_of% @OMA.S_mo_473070.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A F E EC _ _ _ _ _ _ _ _ _ _ _ _ _ I c h
    rw [lb_iff h.pos]
    exact ⟨fun ⟨_, _, _, hy, ht⟩ => inv_of_root h hy ht, root_of_inv h⟩
  · intro A F E EC _ _ _ _ _ _ _ _ _ _ _ _ _ I c h
    rw [lb_iff h.pos]
    exact root_of_inv h (inv_two h)
  · intro n A F E EC _ _ _ _ _ _ _ _ _ _ _ _ _ I c hn h hG
    rw [lb_iff h.pos]
    rintro ⟨f, y, hf, hy, ht⟩
    exact not_of_galois h hn hG hf hy ht
  · intro n hn
    obtain ⟨s, hs⟩ := exists_shift n
    exact exists_cover (by omega) _ (frac_nosq (ZMod n)) s hs

end OMA.mo_473070_proof

theorem OMA.solution : type_of% @OMA.S_mo_473070.main :=
  OMA.mo_473070_proof.covers
