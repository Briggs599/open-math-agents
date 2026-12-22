import OMAStatements.S_mo_248241
import Mathlib

namespace OMA.S_mo_248241.D132

/-! ### Generic field lemmas -/

theorem descent {F : Type} [Field F] (σ : F →+* F) (i : F) (hσσ : ∀ r : F, σ (σ r) = r)
    (hi : σ i = -i) (hii : i * i = -1) (h2 : (2 : F) ≠ 0) (r : F) :
    ∃ r₁ r₂ : F,
      σ r₁ = r₁ ∧ σ r₂ = r₂ ∧ r = r₁ + i * r₂ ∧
      ∀ s₁ s₂ : F, σ s₁ = s₁ → σ s₂ = s₂ → r = s₁ + i * s₂ → s₁ = r₁ ∧ s₂ = r₂ := by
  obtain ⟨t, htd⟩ : ∃ t : F, t = (2 : F)⁻¹ := ⟨_, rfl⟩
  have ht2 : 2 * t = 1 := by
    rw [htd]
    exact mul_inv_cancel₀ h2
  have hσt : σ t = t := by
    rw [htd, map_inv₀, map_ofNat]
  refine ⟨t * (r + σ r), t * (i * (σ r - r)), ?_, ?_, ?_, ?_⟩
  · rw [map_mul, map_add, hσt, hσσ]
    ring
  · rw [map_mul, map_mul, map_sub, hσt, hi, hσσ]
    ring
  · linear_combination (-r) * ht2 - (t * (σ r - r)) * hii
  · intro s₁ s₂ h1 h2' hr
    have hσr : σ r = s₁ - i * s₂ := by
      rw [hr, map_add, map_mul, h1, h2', hi]
      ring
    constructor
    · linear_combination (-t) * hr + (-t) * hσr + (-s₁) * ht2
    · linear_combination (i * t) * hr + (-(i * t)) * hσr + (i ^ 2 * s₂) * ht2 + s₂ * hii

theorem xy_lemma {F : Type} [Field F] (σ : F →+* F) (i x : F) (hi : σ i = -i)
    (hii : i * i = -1) (hx : x ≠ 0) (hσx : σ x = -x⁻¹) (h2 : (2 : F) ≠ 0) :
    σ ((x - x⁻¹) / 2) = (x - x⁻¹) / 2 ∧
    σ (i * (x + x⁻¹) / 2) = i * (x + x⁻¹) / 2 ∧
    (x - x⁻¹) / 2 * ((x - x⁻¹) / 2) + i * (x + x⁻¹) / 2 * (i * (x + x⁻¹) / 2) + 1 = 0 ∧
    (x - x⁻¹) / 2 - i * (i * (x + x⁻¹) / 2) = x ∧
    (x - x⁻¹) / 2 + i * (i * (x + x⁻¹) / 2) = σ x := by
  obtain ⟨w, hwd⟩ : ∃ w : F, w = (2 : F)⁻¹ := ⟨_, rfl⟩
  have hw : 2 * w = 1 := by
    rw [hwd]
    exact mul_inv_cancel₀ h2
  have hxv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have e : ∀ a : F, a / 2 = a * w := fun a => by rw [hwd, div_eq_mul_inv]
  have hσ2 : σ 2 = 2 := map_ofNat σ 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [map_div₀, map_sub, map_inv₀, hσx, hσ2, inv_neg, inv_inv]
    ring
  · rw [map_div₀, map_mul, map_add, map_inv₀, hσx, hi, hσ2, inv_neg, inv_inv]
    ring
  · rw [e, e]
    linear_combination (-(2 * w + 1)) * hw - 4 * w ^ 2 * hxv + (w ^ 2 * (x + x⁻¹) ^ 2) * hii
  · rw [e, e]
    linear_combination x * hw - ((x + x⁻¹) * w) * hii
  · rw [e, e, hσx]
    linear_combination (-x⁻¹) * hw + ((x + x⁻¹) * w) * hii

/-! ### The twisted involutions of `K(t)` -/

variable {K : Type} [Field K]

theorem two_ne (conj : K →+* K)
    (hfix : ∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) : (2 : K) ≠ 0 := by
  intro h
  exact hfix 1 0 (map_one conj) (map_zero conj) (by linear_combination h)

theorem rf_ext (f g : RatFunc K →+* RatFunc K)
    (hC : ∀ c : K, f (rfC K c) = g (rfC K c)) (hX : f (rfX K) = g (rfX K)) : f = g := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, RatFunc.algebraMap_C]
    exact hC a
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    exact hX

theorem X_not_C : ¬ ∃ c : K, rfX K = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply Polynomial.X_ne_C c
  apply RatFunc.algebraMap_injective K
  rw [RatFunc.algebraMap_C]
  exact hc

theorem negInvX_not_C : ¬ ∃ c : K, -(rfX K)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : rfX K = RatFunc.C (-c)⁻¹ := by
    rw [map_inv₀, map_neg, ← hc, neg_neg, inv_inv]
  exact X_not_C ⟨(-c)⁻¹, h1⟩

noncomputable def phi (conj : K →+* K) (y : RatFunc K) : Polynomial K →+* RatFunc K :=
  Polynomial.eval₂RingHom ((rfC K).comp conj) y

theorem phi_apply (conj : K →+* K) (y : RatFunc K) (p : Polynomial K) :
    phi conj y p = Polynomial.eval₂ ((rfC K).comp conj) y p := rfl

theorem phi_nz (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c) :
    nonZeroDivisors (Polynomial K) ≤ (nonZeroDivisors (RatFunc K)).comap (phi conj y) := by
  intro p hp
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  intro h0
  apply RatFunc.transcendental_of_ne_C (f := y) hy
  unfold IsAlgebraic
  refine ⟨p.map conj, Polynomial.map_ne_zero hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact h0

noncomputable def sig (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c) :
    RatFunc K →+* RatFunc K :=
  RatFunc.liftRingHom (phi conj y) (phi_nz conj y hy)

theorem sig_C (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c) (c : K) :
    sig conj y hy (rfC K c) = rfC K (conj c) := by
  have h := RatFunc.liftRingHom_C (phi conj y) (phi_nz conj y hy) c
  rw [phi_apply, Polynomial.eval₂_C] at h
  exact h

theorem sig_X (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c) :
    sig conj y hy (rfX K) = y := by
  have h := RatFunc.liftRingHom_X (phi conj y) (phi_nz conj y hy)
  rw [phi_apply, Polynomial.eval₂_X] at h
  exact h

theorem sig_div (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c)
    (f g : Polynomial K) :
    sig conj y hy (algebraMap (Polynomial K) (RatFunc K) f /
      algebraMap (Polynomial K) (RatFunc K) g) =
    Polynomial.eval₂ ((rfC K).comp conj) y f / Polynomial.eval₂ ((rfC K).comp conj) y g :=
  RatFunc.liftRingHom_apply_div (phi conj y) (phi_nz conj y hy) f g

theorem sig_invol (conj : K →+* K) (y : RatFunc K) (hy : ¬ ∃ c : K, y = RatFunc.C c)
    (hinv : ∀ c : K, conj (conj c) = c) (hyy : sig conj y hy y = rfX K) (r : RatFunc K) :
    sig conj y hy (sig conj y hy r) = r := by
  have h : (sig conj y hy).comp (sig conj y hy) = RingHom.id (RatFunc K) := by
    apply rf_ext
    · intro c
      rw [RingHom.comp_apply, sig_C, sig_C, hinv, RingHom.id_apply]
    · rw [RingHom.comp_apply, sig_X, hyy, RingHom.id_apply]
  exact RingHom.congr_fun h r

theorem sigY (conj : K →+* K) :
    sig conj (-(rfX K)⁻¹) negInvX_not_C (-(rfX K)⁻¹) = rfX K := by
  rw [map_neg, map_inv₀, sig_X, inv_neg, inv_inv, neg_neg]

theorem X_sq_ne : rfX K * rfX K ≠ -1 := by
  intro h
  have h' : algebraMap (Polynomial K) (RatFunc K) (Polynomial.X * Polynomial.X) =
      algebraMap (Polynomial K) (RatFunc K) (-1) := by
    rw [map_mul, map_neg, map_one]
    exact h
  have h'' := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective K h')
  simp at h''

/-! ### The cocycle is not a coboundary -/

theorem cobound (conj : K →+* K) (I : K) (hinv : ∀ c : K, conj (conj c) = c)
    (hII : I * I = -1) (hconjI : conj I = -I)
    (hfix : ∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) :
    ¬ ∃ (A : (K × K) × (K × K)) (lam : K),
      A.1.1 * A.2.2 - A.1.2 * A.2.1 ≠ 0 ∧
      lam ≠ 0 ∧
      matMul2 A ((0, -1), (1, 0)) = matScale2 lam (matConj2 conj A) := by
  rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, lam, hdet, _hlam, h⟩
  simp only [matMul2, matScale2, matConj2, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : b = lam * conj a := by linear_combination h1
  have e3 : d = lam * conj c := by linear_combination h3
  have hb : conj b = conj lam * a := by rw [e1, map_mul, hinv]
  have hd : conj d = conj lam * c := by rw [e3, map_mul, hinv]
  have ha : a * (lam * conj lam + 1) = 0 := by linear_combination (-1) * h2 - lam * hb
  have hc : c * (lam * conj lam + 1) = 0 := by linear_combination (-1) * h4 - lam * hd
  have h2K : (2 : K) ≠ 0 := two_ne conj hfix
  have hI0 : I ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hII
    exact absurd (by linear_combination hII : (1 : K) = 0) one_ne_zero
  have hll : lam * conj lam = -1 := by
    by_contra hne
    have hne' : lam * conj lam + 1 ≠ 0 := fun h0 => hne (by linear_combination h0)
    have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hne'
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hne'
    have hb0 : b = 0 := by rw [e1, ha0, map_zero, mul_zero]
    have hd0 : d = 0 := by rw [e3, hc0, map_zero, mul_zero]
    apply hdet
    show a * d - b * c = 0
    rw [ha0, hb0]
    ring
  obtain ⟨w, hwd⟩ : ∃ w : K, w = (2 : K)⁻¹ := ⟨_, rfl⟩
  have hw : 2 * w = 1 := by
    rw [hwd]
    exact mul_inv_cancel₀ h2K
  have hcw : conj w = w := by rw [hwd, map_inv₀, map_ofNat]
  obtain ⟨j, hjd⟩ : ∃ j : K, j = I⁻¹ := ⟨_, rfl⟩
  have hj : I * j = 1 := by
    rw [hjd]
    exact mul_inv_cancel₀ hI0
  have hcj : conj j = -j := by rw [hjd, map_inv₀, hconjI, inv_neg]
  apply hfix (w * (lam + conj lam)) (w * j * (lam - conj lam))
  · rw [map_mul, map_add, hcw, hinv]
    ring
  · rw [map_mul, map_mul, map_sub, hcw, hcj, hinv]
    ring
  · linear_combination (4 * w ^ 2) * hll - (2 * w + 1) * hw +
      (w ^ 2 * (lam - conj lam) ^ 2 * j ^ 2) * hII -
      (w ^ 2 * (lam - conj lam) ^ 2 * (I * j + 1)) * hj

/-! ### Part 1-3: the twisted involution -/

theorem partA (conj : K →+* K) (I : K) (hinv : ∀ c : K, conj (conj c) = c)
    (hII : I * I = -1) (hconjI : conj I = -I)
    (hfix : ∀ a b : K, conj a = a → conj b = b → a * a + b * b ≠ -1) :
      (∃ σ : RatFunc K →+* RatFunc K,
        (∀ c : K, σ (rfC K c) = rfC K (conj c)) ∧
        σ (rfX K) = -(rfX K)⁻¹ ∧
        rfX K * σ (rfX K) = -1 ∧
        (∀ r : RatFunc K, σ (σ r) = r) ∧
        (∀ f g : Polynomial K, g ≠ 0 →
          σ (algebraMap (Polynomial K) (RatFunc K) f /
             algebraMap (Polynomial K) (RatFunc K) g) =
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) f /
          Polynomial.eval₂ ((rfC K).comp conj) (-(rfX K)⁻¹) g) ∧
        (∀ τ : RatFunc K →+* RatFunc K,
          (∀ c : K, τ (rfC K c) = rfC K (conj c)) →
          τ (rfX K) = -(rfX K)⁻¹ →
          τ = σ) ∧
        (∀ r : RatFunc K,
          ∃ r₁ r₂ : RatFunc K,
            σ r₁ = r₁ ∧ σ r₂ = r₂ ∧ r = r₁ + rfC K I * r₂ ∧
            ∀ s₁ s₂ : RatFunc K,
              σ s₁ = s₁ → σ s₂ = s₂ → r = s₁ + rfC K I * s₂ →
              s₁ = r₁ ∧ s₂ = r₂) ∧
        (let X : RatFunc K := (rfX K - (rfX K)⁻¹) / rfC K 2
         let Y : RatFunc K := rfC K I * (rfX K + (rfX K)⁻¹) / rfC K 2
         σ X = X ∧ σ Y = Y ∧
         X * X + Y * Y + 1 = 0 ∧
         X - rfC K I * Y = rfX K ∧
         X + rfC K I * Y = σ (rfX K))) := by
  have h2K : (2 : K) ≠ 0 := two_ne conj hfix
  have h2R : (2 : RatFunc K) ≠ 0 := by
    rw [← map_ofNat (rfC K) 2]
    exact (map_ne_zero (rfC K)).mpr h2K
  have hX0 : rfX K ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hσσ := sig_invol conj (-(rfX K)⁻¹) negInvX_not_C hinv (sigY conj)
  have hi : sig conj (-(rfX K)⁻¹) negInvX_not_C (rfC K I) = -rfC K I := by
    rw [sig_C, hconjI, map_neg]
  have hii : rfC K I * rfC K I = -1 := by
    rw [← map_mul (rfC K) I I, hII, map_neg, map_one]
  refine ⟨sig conj (-(rfX K)⁻¹) negInvX_not_C, fun c => sig_C _ _ _ c, sig_X _ _ _, ?_, hσσ,
    fun f g _ => sig_div _ _ _ f g, ?_, ?_, ?_⟩
  · rw [sig_X, mul_neg, mul_inv_cancel₀ hX0]
  · intro τ hτC hτX
    exact rf_ext _ _ (fun c => by rw [hτC, sig_C]) (by rw [hτX, sig_X])
  · intro r
    exact descent _ (rfC K I) hσσ hi hii h2R r
  · rw [show rfC K 2 = (2 : RatFunc K) from map_ofNat (rfC K) 2]
    exact xy_lemma _ (rfC K I) (rfX K) hi hii hX0 (sig_X _ _ _) h2R

theorem main_proof : type_of% @OMA.S_mo_248241.main := by
  intro K _ conj I hinv hII hconjI hfix
  refine ⟨partA conj I hinv hII hconjI hfix,
    ⟨sig conj (rfX K) X_not_C, fun c => sig_C _ _ _ c, sig_X _ _ _,
      sig_invol _ _ _ hinv (sig_X _ _ _), ?_⟩,
    ⟨by simp [matMul2, matConj2], cobound conj I hinv hII hconjI hfix⟩⟩
  rw [sig_X]
  exact X_sq_ne

end OMA.S_mo_248241.D132

theorem OMA.solution : type_of% @OMA.S_mo_248241.main := OMA.S_mo_248241.D132.main_proof
