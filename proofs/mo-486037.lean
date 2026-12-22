import OMAStatements.S_mo_486037
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

namespace OMA.S_mo_486037

open scoped unitInterval

/-! ## Generic continuity helpers -/

theorem d284_qcont {A : Type*} [TopologicalSpace A] {s : Setoid A}
    (H : I × A → A) (hH : Continuous H) (hs : ∀ t a b, s.r a b → s.r (H (t, a)) (H (t, b))) :
    Continuous (fun p : I × Quotient s =>
      Quotient.map' (fun a => H (p.1, a)) (fun a b h => hs p.1 a b h) p.2) := by
  refine (isQuotientMap_quotient_mk' (s := s)).continuous_lift_prod_right ?_
  exact continuous_quotient_mk'.comp hH

theorem d284_scont {F : ℕ → Type*} [∀ k, TopologicalSpace (F k)]
    (g : ∀ k, I × F k → F k) (hg : ∀ k, Continuous (g k)) :
    Continuous (fun p : I × (Σ k, F k) => (⟨p.2.1, g p.2.1 (p.1, p.2.2)⟩ : Σ k, F k)) := by
  have h1 : Continuous (fun s : Σ k, F k × I => (⟨s.1, g s.1 (s.2.2, s.2.1)⟩ : Σ k, F k)) := by
    apply continuous_sigma
    intro k
    exact continuous_sigmaMk.comp ((hg k).comp (continuous_snd.prodMk continuous_fst))
  refine (h1.comp ((Homeomorph.sigmaProdDistrib).continuous.comp continuous_swap)).congr ?_
  rintro ⟨t, k, q⟩
  rfl

theorem d284_comb {a b c d t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : a < b) (h2 : c < d) :
    (1 - t) * a + t * c < (1 - t) * b + t * d := by
  rcases lt_or_eq_of_le ht1 with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h1), mul_nonneg ht0 (sub_pos.2 h2).le]
  · subst h; linarith

theorem d284_perm2 (τ : Equiv.Perm (Fin 2)) :
    (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0) := by
  have h : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  revert h
  generalize τ 0 = a
  generalize τ 1 = b
  revert a b
  decide

/-! ## Part 3: `UnorderedConf 1 k` is contractible -/

noncomputable def d284_rk {k : ℕ} (x : OrderedConf 1 k) (i : Fin k) : ℝ :=
  ∑ j : Fin k, if x.1 j 0 < x.1 i 0 then (1 : ℝ) else 0

theorem d284_ne0 {n k : ℕ} (x : OrderedConf (n + 1) k) {i j : Fin k} (hij : i ≠ j)
    (h : ∀ c : Fin (n + 1), c ≠ 0 → x.1 i c = x.1 j c) : x.1 i 0 ≠ x.1 j 0 := by
  intro h0
  apply hij
  apply x.2
  funext c
  by_cases hc : c = 0
  · subst hc; exact h0
  · exact h c hc

theorem d284_ne1 {k : ℕ} (x : OrderedConf 1 k) {i j : Fin k} (hij : i ≠ j) :
    x.1 i 0 ≠ x.1 j 0 := by
  intro h0
  apply hij
  apply x.2
  funext c
  rw [Subsingleton.elim c 0]
  exact h0

theorem d284_rk_lt {k : ℕ} (x : OrderedConf 1 k) {i j : Fin k} (h : x.1 i 0 < x.1 j 0) :
    d284_rk x i < d284_rk x j := by
  unfold d284_rk
  apply Finset.sum_lt_sum
  · intro l _
    by_cases h1 : x.1 l 0 < x.1 i 0 <;> by_cases h2 : x.1 l 0 < x.1 j 0 <;>
      first | exact absurd (h1.trans h) h2 | simp [h1, h2]
  · exact ⟨i, Finset.mem_univ _, by simp [h]⟩

theorem d284_rk_perm {k : ℕ} (x y : OrderedConf 1 k) (τ : Equiv.Perm (Fin k))
    (h : ∀ i, x.1 (τ i) = y.1 i) (i : Fin k) : d284_rk x (τ i) = d284_rk y i := by
  unfold d284_rk
  rw [← Equiv.sum_comp τ]
  simp only [h]

theorem d284_rk_cont {k : ℕ} (i : Fin k) : Continuous (fun x : OrderedConf 1 k => d284_rk x i) := by
  unfold d284_rk
  refine continuous_finset_sum _ (fun j _ => ?_)
  have hc : ∀ l : Fin k, Continuous (fun y : OrderedConf 1 k => y.1 l 0) := fun l =>
    (continuous_apply 0).comp ((continuous_apply l).comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hji : j = i
  · subst hji
    simpa using (continuousAt_const : ContinuousAt (fun _ : OrderedConf 1 k => (0 : ℝ)) x)
  rcases lt_or_gt_of_ne (d284_ne1 x hji) with h | h
  · refine (continuousAt_const : ContinuousAt (fun _ : OrderedConf 1 k => (1 : ℝ)) x).congr ?_
    filter_upwards [(isOpen_lt (hc j) (hc i)).mem_nhds h] with y hy
    have hy' : y.1 j 0 < y.1 i 0 := hy
    simp [hy']
  · refine (continuousAt_const : ContinuousAt (fun _ : OrderedConf 1 k => (0 : ℝ)) x).congr ?_
    filter_upwards [(isOpen_lt (hc i) (hc j)).mem_nhds h] with y hy
    have hy' : ¬ y.1 j 0 < y.1 i 0 := not_lt.2 (le_of_lt hy)
    simp [hy']

noncomputable def d284_hC {k : ℕ} (p : I × OrderedConf 1 k) : OrderedConf 1 k :=
  ⟨fun i _ => (1 - (p.1 : ℝ)) * d284_rk p.2 i + (p.1 : ℝ) * p.2.1 i 0, by
    intro i j hij
    have h0 := congrFun hij 0
    by_contra hne
    rcases lt_or_gt_of_ne (d284_ne1 p.2 hne) with h | h
    · have := d284_comb p.1.2.1 p.1.2.2 (d284_rk_lt p.2 h) h
      simp only at h0
      linarith
    · have := d284_comb p.1.2.1 p.1.2.2 (d284_rk_lt p.2 h) h
      simp only at h0
      linarith⟩

theorem d284_hC_cont {k : ℕ} : Continuous (fun p : I × OrderedConf 1 k => d284_hC p) := by
  apply Continuous.subtype_mk
  refine continuous_pi (fun i => continuous_pi (fun _ => ?_))
  have ht : Continuous (fun p : I × OrderedConf 1 k => ((p.1 : I) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : I × OrderedConf 1 k => d284_rk p.2 i) :=
    (d284_rk_cont i).comp continuous_snd
  have hx : Continuous (fun p : I × OrderedConf 1 k => p.2.1 i 0) :=
    (continuous_apply 0).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub ht).mul hr).add (ht.mul hx)

theorem d284_hC_resp {k : ℕ} (t : I) (a b : OrderedConf 1 k)
    (h : (confPermSetoid 1 k).r a b) :
    (confPermSetoid 1 k).r (d284_hC (t, a)) (d284_hC (t, b)) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ, fun i => ?_⟩
  funext c
  show (1 - (t : ℝ)) * d284_rk a (τ i) + (t : ℝ) * a.1 (τ i) 0 =
    (1 - (t : ℝ)) * d284_rk b i + (t : ℝ) * b.1 i 0
  rw [d284_rk_perm a b τ hτ i, hτ i]

def d284_std (k : ℕ) : OrderedConf 1 k :=
  ⟨fun i _ => ((i : ℕ) : ℝ), by
    intro i j hij
    have h := congrFun hij 0
    simp only [Nat.cast_inj] at h
    exact Fin.ext h⟩

theorem d284_rk_eq {k : ℕ} (x : OrderedConf 1 k) (i : Fin k) :
    d284_rk x i = ((Finset.univ.filter (fun j => x.1 j 0 < x.1 i 0)).card : ℝ) := by
  unfold d284_rk
  rw [Finset.sum_boole]

theorem d284_rkN_lt {k : ℕ} (x : OrderedConf 1 k) (i : Fin k) :
    (Finset.univ.filter (fun j => x.1 j 0 < x.1 i 0)).card < k := by
  have h := Finset.card_lt_card
    (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, lt_irrefl _⟩ :
      Finset.univ.filter (fun j => x.1 j 0 < x.1 i 0) ⊂ Finset.univ)
  simpa using h

theorem d284_hC_zero {k : ℕ} (x : OrderedConf 1 k) :
    (Quotient.mk (confPermSetoid 1 k) (d284_hC (0, x))) =
      Quotient.mk (confPermSetoid 1 k) (d284_std k) := by
  let f : Fin k → Fin k := fun i => ⟨_, d284_rkN_lt x i⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hv : (d284_rk x i) = d284_rk x j := by
      rw [d284_rk_eq, d284_rk_eq]
      have := congrArg (fun z : Fin k => (z : ℕ)) hij
      simp only [f] at this
      rw [this]
    rcases lt_or_gt_of_ne (d284_ne1 x hne) with h | h
    · exact absurd hv (ne_of_lt (d284_rk_lt x h))
    · exact absurd hv (ne_of_gt (d284_rk_lt x h))
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  refine (Quotient.sound ?_).symm
  refine ⟨τ, fun i => ?_⟩
  funext c
  show (((f i : Fin k) : ℕ) : ℝ) = (1 - ((0 : I) : ℝ)) * d284_rk x i + ((0 : I) : ℝ) * x.1 i 0
  simp [d284_rk_eq, f]

theorem d284_hC_one {k : ℕ} (x : OrderedConf 1 k) : d284_hC (1, x) = x := by
  apply Subtype.ext
  funext i c
  rw [Subsingleton.elim c 0]
  show (1 - ((1 : I) : ℝ)) * d284_rk x i + ((1 : I) : ℝ) * x.1 i 0 = x.1 i 0
  simp

noncomputable def d284_part3 (k : ℕ) : ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit where
  toFun := ⟨fun _ => PUnit.unit, continuous_const⟩
  invFun := ⟨fun _ => Quotient.mk (confPermSetoid 1 k) (d284_std k), continuous_const⟩
  left_inv := ⟨⟨⟨fun p : I × UnorderedConf 1 k =>
      Quotient.map' (fun a => d284_hC (p.1, a)) (fun a b h => d284_hC_resp p.1 a b h) p.2,
      d284_qcont (s := confPermSetoid 1 k) (fun p => d284_hC p) d284_hC_cont
        (fun t a b h => d284_hC_resp t a b h)⟩,
    fun q => by
      refine Quotient.inductionOn q (fun x => ?_)
      exact d284_hC_zero x,
    fun q => by
      refine Quotient.inductionOn q (fun x => ?_)
      exact congrArg (Quotient.mk _) (d284_hC_one x)⟩⟩
  right_inv := ⟨⟨⟨fun p => p.2, continuous_snd⟩, fun _ => rfl, fun _ => rfl⟩⟩

/-! ## Part 4: `UnorderedConf 2 2 ≃ₕ Circle` -/

noncomputable def d284_w (x : OrderedConf 2 2) : ℂ :=
  ⟨x.1 0 0 - x.1 1 0, x.1 0 1 - x.1 1 1⟩

theorem d284_w_ne (x : OrderedConf 2 2) : d284_w x ≠ 0 := by
  intro h
  have h0 : x.1 0 0 - x.1 1 0 = 0 := congrArg Complex.re h
  have h1 : x.1 0 1 - x.1 1 1 = 0 := congrArg Complex.im h
  have : x.1 0 = x.1 1 := by
    funext c
    fin_cases c
    · simpa [sub_eq_zero] using h0
    · simpa [sub_eq_zero] using h1
  exact absurd (x.2 this) (by decide)

theorem d284_w_cont : Continuous (fun x : OrderedConf 2 2 => d284_w x) := by
  have hc : ∀ (i c : Fin 2), Continuous (fun y : OrderedConf 2 2 => y.1 i c) := fun i c =>
    (continuous_apply c).comp ((continuous_apply i).comp continuous_subtype_val)
  have : (fun x : OrderedConf 2 2 => d284_w x) = fun x =>
      ((x.1 0 0 - x.1 1 0 : ℝ) : ℂ) + ((x.1 0 1 - x.1 1 1 : ℝ) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [d284_w]
  rw [this]
  exact (Complex.continuous_ofReal.comp ((hc 0 0).sub (hc 1 0))).add
    ((Complex.continuous_ofReal.comp ((hc 0 1).sub (hc 1 1))).mul continuous_const)

theorem d284_circ_norm (z : ℂ) (hz : z ≠ 0) : ‖z / (starRingEnd ℂ) z‖ = 1 := by
  rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hz)]

noncomputable def d284_F0 (x : OrderedConf 2 2) : Circle :=
  ⟨d284_w x / (starRingEnd ℂ) (d284_w x),
    mem_sphere_zero_iff_norm.2 (d284_circ_norm _ (d284_w_ne x))⟩

theorem d284_F0_resp (a b : OrderedConf 2 2) (h : (confPermSetoid 2 2).r a b) :
    d284_F0 a = d284_F0 b := by
  obtain ⟨τ, hτ⟩ := h
  apply Subtype.ext
  show d284_w a / (starRingEnd ℂ) (d284_w a) = d284_w b / (starRingEnd ℂ) (d284_w b)
  rcases d284_perm2 τ with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have e0 := hτ 0
    have e1 := hτ 1
    rw [h0] at e0
    rw [h1] at e1
    have : d284_w a = d284_w b := by
      apply Complex.ext <;> simp [d284_w, e0, e1]
    rw [this]
  · have e0 := hτ 0
    have e1 := hτ 1
    rw [h0] at e0
    rw [h1] at e1
    have : d284_w b = -d284_w a := by
      apply Complex.ext <;> simp [d284_w, ← e0, ← e1]
    rw [this, map_neg, neg_div_neg_eq]

noncomputable def d284_F : C(UnorderedConf 2 2, Circle) :=
  ⟨Quotient.lift d284_F0 d284_F0_resp, by
    apply Continuous.quotient_lift
    apply Continuous.subtype_mk
    exact d284_w_cont.div (Complex.continuous_conj.comp d284_w_cont)
      (fun x => by simpa using d284_w_ne x)⟩

/-- The pair `{e^{iθ/2}, -e^{iθ/2}}`. -/
noncomputable def d284_pair (θ : ℝ) : OrderedConf 2 2 :=
  ⟨![![Real.cos (θ / 2), Real.sin (θ / 2)], ![-Real.cos (θ / 2), -Real.sin (θ / 2)]], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrFun hij 0
      have h1 := congrFun hij 1
      simp at h0 h1
      have := Real.cos_sq_add_sin_sq (θ / 2)
      have hc : Real.cos (θ / 2) = 0 := by linarith
      have hs : Real.sin (θ / 2) = 0 := by linarith
      rw [hc, hs] at this
      norm_num at this
    · exfalso
      have h0 := congrFun hij 0
      have h1 := congrFun hij 1
      simp at h0 h1
      have := Real.cos_sq_add_sin_sq (θ / 2)
      have hc : Real.cos (θ / 2) = 0 := by linarith
      have hs : Real.sin (θ / 2) = 0 := by linarith
      rw [hc, hs] at this
      norm_num at this
    · rfl⟩

noncomputable def d284_g (θ : ℝ) : UnorderedConf 2 2 :=
  Quotient.mk (confPermSetoid 2 2) (d284_pair θ)

theorem d284_g_periodic : Function.Periodic d284_g (2 * Real.pi) := by
  intro θ
  apply Quotient.sound
  refine ⟨Equiv.swap 0 1, fun i => ?_⟩
  have hc : Real.cos ((θ + 2 * Real.pi) / 2) = -Real.cos (θ / 2) := by
    rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.cos_add_pi]
  have hs : Real.sin ((θ + 2 * Real.pi) / 2) = -Real.sin (θ / 2) := by
    rw [show (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi by ring, Real.sin_add_pi]
  fin_cases i <;> funext c <;> fin_cases c <;> simp [d284_pair, hc, hs]

theorem d284_pair_cont : Continuous d284_pair := by
  apply Continuous.subtype_mk
  refine continuous_pi (fun i => continuous_pi (fun c => ?_))
  fin_cases i <;> fin_cases c <;> simp <;> fun_prop

theorem d284_g_cont : Continuous d284_g :=
  continuous_quotient_mk'.comp d284_pair_cont

noncomputable def d284_glift : AddCircle (2 * Real.pi) → UnorderedConf 2 2 :=
  Quotient.lift d284_g (by
    intro a b h
    have h' : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) := QuotientAddGroup.leftRel_apply.mp h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
    have hb : b = a + n • (2 * Real.pi) := by rw [hn]; ring
    rw [hb, (d284_g_periodic.zsmul n) a])

theorem d284_glift_cont : Continuous d284_glift :=
  d284_g_cont.quotient_lift _

noncomputable def d284_G : C(Circle, UnorderedConf 2 2) :=
  ⟨fun z => d284_glift (AddCircle.homeomorphCircle'.symm z),
    d284_glift_cont.comp AddCircle.homeomorphCircle'.symm.continuous⟩

theorem d284_symm_exp (θ : ℝ) :
    AddCircle.homeomorphCircle'.symm (Circle.exp θ) = (θ : AddCircle (2 * Real.pi)) := by
  rw [Homeomorph.symm_apply_eq]
  exact (AddCircle.homeomorphCircle'_apply_mk θ).symm

theorem d284_G_exp (θ : ℝ) : d284_G (Circle.exp θ) = d284_g θ := by
  show d284_glift (AddCircle.homeomorphCircle'.symm (Circle.exp θ)) = d284_g θ
  rw [d284_symm_exp]
  rfl

theorem d284_exp_conj (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = (Complex.exp (φ * Complex.I))⁻¹ := by
  have hn : Complex.normSq (Complex.exp (φ * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [Complex.inv_def, hn]
  simp

theorem d284_ratio (N : ℂ) (hN : N ≠ 0) (φ : ℝ) :
    N * Complex.exp (φ * Complex.I) / (N * (Complex.exp (φ * Complex.I))⁻¹) =
      Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
  rw [mul_div_mul_left _ _ hN, div_inv_eq_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem d284_FG (z : Circle) : d284_F (d284_G z) = z := by
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = z := by
    refine ⟨Complex.arg z, ?_⟩
    apply Subtype.ext
    show Complex.exp (↑(Complex.arg (z : ℂ)) * Complex.I) = (z : ℂ)
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    exact this
  rw [d284_G_exp]
  apply Subtype.ext
  show d284_w (d284_pair θ) / (starRingEnd ℂ) (d284_w (d284_pair θ)) =
    Complex.exp (θ * Complex.I)
  have he : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (θ / 2) : ℝ) : ℂ) + ((Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have key : ∀ c d : ℝ, (⟨c - -c, d - -d⟩ : ℂ) = 2 * ((c : ℂ) + (d : ℂ) * Complex.I) := by
    intro c d
    apply Complex.ext <;> simp <;> ring
  have hw : d284_w (d284_pair θ) = 2 * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [he]
    exact key _ _
  rw [hw, map_mul, d284_exp_conj]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  rw [h2, d284_ratio 2 two_ne_zero (θ / 2)]
  congr 2
  push_cast
  ring

/-- Straightening homotopy on `OrderedConf 2 2`. -/
theorem d284_hD_aux (t s a b : ℝ) (hpos : 0 < t + (1 - t) * s)
    (h : t * a + (1 - t) * ((a - (a + b) / 2) * s) = t * b + (1 - t) * ((b - (a + b) / 2) * s)) :
    a = b := by
  have h3 : (t + (1 - t) * s) * (a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · linarith

theorem d284_hD_pos (t : I) (x : OrderedConf 2 2) :
    0 < (t : ℝ) + (1 - (t : ℝ)) * (2 / ‖d284_w x‖) := by
  have hs : 0 < 2 / ‖d284_w x‖ := div_pos two_pos (norm_pos_iff.2 (d284_w_ne x))
  have h0 := t.2.1
  have h1 := t.2.2
  rcases lt_or_eq_of_le h1 with h | h
  · have := mul_pos (sub_pos.2 h) hs
    linarith
  · rw [h]; norm_num

noncomputable def d284_hD (p : I × OrderedConf 2 2) : OrderedConf 2 2 :=
  ⟨fun i c => (p.1 : ℝ) * p.2.1 i c + (1 - (p.1 : ℝ)) *
      ((p.2.1 i c - (p.2.1 0 c + p.2.1 1 c) / 2) * (2 / ‖d284_w p.2‖)), by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have key : ∀ c, p.2.1 0 c = p.2.1 1 c := fun c =>
        d284_hD_aux _ _ _ _ (d284_hD_pos p.1 p.2) (congrFun hij c)
      exact absurd (p.2.2 (funext key)) (by decide)
    · exfalso
      have key : ∀ c, p.2.1 0 c = p.2.1 1 c := fun c =>
        d284_hD_aux _ _ _ _ (d284_hD_pos p.1 p.2) (congrFun hij.symm c)
      exact absurd (p.2.2 (funext key)) (by decide)
    · rfl⟩

theorem d284_hD_cont : Continuous (fun p : I × OrderedConf 2 2 => d284_hD p) := by
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : I × OrderedConf 2 2 => ((p.1 : I) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : ∀ i c : Fin 2, Continuous (fun p : I × OrderedConf 2 2 => p.2.1 i c) := fun i c =>
    (continuous_apply c).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  have hn : Continuous (fun p : I × OrderedConf 2 2 => ‖d284_w p.2‖) :=
    (d284_w_cont.comp continuous_snd).norm
  refine continuous_pi (fun i => continuous_pi (fun c => ?_))
  exact (ht.mul (hx i c)).add ((continuous_const.sub ht).mul
    (((hx i c).sub (((hx 0 c).add (hx 1 c)).div_const 2)).mul
      (continuous_const.div hn (fun p => norm_ne_zero_iff.2 (d284_w_ne p.2)))))

theorem d284_w_swap (a b : OrderedConf 2 2) (e0 : a.1 1 = b.1 0) (e1 : a.1 0 = b.1 1) :
    d284_w b = -d284_w a := by
  apply Complex.ext <;> simp [d284_w, ← e0, ← e1]

theorem d284_hD_resp (t : I) (a b : OrderedConf 2 2) (h : (confPermSetoid 2 2).r a b) :
    (confPermSetoid 2 2).r (d284_hD (t, a)) (d284_hD (t, b)) := by
  obtain ⟨τ, hτ⟩ := h
  have hsn : (∀ c, a.1 0 c + a.1 1 c = b.1 0 c + b.1 1 c) ∧ ‖d284_w a‖ = ‖d284_w b‖ := by
    rcases d284_perm2 τ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have e0 := hτ 0
      have e1 := hτ 1
      rw [h0] at e0
      rw [h1] at e1
      refine ⟨fun c => by rw [e0, e1], ?_⟩
      have : d284_w a = d284_w b := by
        apply Complex.ext <;> simp [d284_w, e0, e1]
      rw [this]
    · have e0 := hτ 0
      have e1 := hτ 1
      rw [h0] at e0
      rw [h1] at e1
      refine ⟨fun c => by rw [← e0, ← e1]; ring, ?_⟩
      rw [d284_w_swap a b e0 e1, norm_neg]
  refine ⟨τ, fun i => ?_⟩
  funext c
  show (t : ℝ) * a.1 (τ i) c + (1 - (t : ℝ)) *
      ((a.1 (τ i) c - (a.1 0 c + a.1 1 c) / 2) * (2 / ‖d284_w a‖)) =
    (t : ℝ) * b.1 i c + (1 - (t : ℝ)) *
      ((b.1 i c - (b.1 0 c + b.1 1 c) / 2) * (2 / ‖d284_w b‖))
  rw [hτ i, hsn.1 c, hsn.2]

theorem d284_hD_one (x : OrderedConf 2 2) : d284_hD (1, x) = x := by
  apply Subtype.ext
  funext i c
  show ((1 : I) : ℝ) * x.1 i c + (1 - ((1 : I) : ℝ)) *
      ((x.1 i c - (x.1 0 c + x.1 1 c) / 2) * (2 / ‖d284_w x‖)) = x.1 i c
  simp

theorem d284_F_mk (x : OrderedConf 2 2) :
    d284_F (Quotient.mk _ x) = Circle.exp (2 * Complex.arg (d284_w x)) := by
  apply Subtype.ext
  show d284_w x / (starRingEnd ℂ) (d284_w x) =
    Complex.exp (((2 * Complex.arg (d284_w x) : ℝ) : ℂ) * Complex.I)
  have hw := Complex.norm_mul_exp_arg_mul_I (d284_w x)
  have hne : ((‖d284_w x‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_ne_zero_iff.2 (d284_w_ne x))
  conv_lhs => rw [← hw]
  rw [map_mul, Complex.conj_ofReal, d284_exp_conj]
  exact d284_ratio _ hne _


theorem d284_pair_arg (x : OrderedConf 2 2) :
    (d284_pair (2 * Complex.arg (d284_w x))).1 =
      ![![(x.1 0 0 - x.1 1 0) / ‖d284_w x‖, (x.1 0 1 - x.1 1 1) / ‖d284_w x‖],
        ![-((x.1 0 0 - x.1 1 0) / ‖d284_w x‖), -((x.1 0 1 - x.1 1 1) / ‖d284_w x‖)]] := by
  have hθ : 2 * Complex.arg (d284_w x) / 2 = Complex.arg (d284_w x) := by ring
  have hc : Real.cos (Complex.arg (d284_w x)) = (x.1 0 0 - x.1 1 0) / ‖d284_w x‖ := by
    rw [Complex.cos_arg (d284_w_ne x)]
    rfl
  have hs : Real.sin (Complex.arg (d284_w x)) = (x.1 0 1 - x.1 1 1) / ‖d284_w x‖ := by
    rw [Complex.sin_arg]
    rfl
  show ![![Real.cos (2 * Complex.arg (d284_w x) / 2), Real.sin (2 * Complex.arg (d284_w x) / 2)],
      ![-Real.cos (2 * Complex.arg (d284_w x) / 2), -Real.sin (2 * Complex.arg (d284_w x) / 2)]] = _
  rw [hθ, hc, hs]

theorem d284_hD_zero (x : OrderedConf 2 2) :
    Quotient.mk (confPermSetoid 2 2) (d284_hD (0, x)) = d284_G (d284_F (Quotient.mk _ x)) := by
  rw [d284_F_mk, d284_G_exp]
  unfold d284_g
  apply congrArg
  apply Subtype.ext
  have hne : ‖d284_w x‖ ≠ 0 := norm_ne_zero_iff.2 (d284_w_ne x)
  rw [d284_pair_arg]
  funext i c
  show ((0 : I) : ℝ) * x.1 i c + (1 - ((0 : I) : ℝ)) *
      ((x.1 i c - (x.1 0 c + x.1 1 c) / 2) * (2 / ‖d284_w x‖)) = _
  fin_cases i <;> fin_cases c <;> simp <;> field_simp <;> ring

noncomputable def d284_part4 : ContinuousMap.HomotopyEquiv (UnorderedConf 2 2) Circle where
  toFun := d284_F
  invFun := d284_G
  left_inv := ⟨⟨⟨fun p : I × UnorderedConf 2 2 =>
      Quotient.map' (fun a => d284_hD (p.1, a)) (fun a b h => d284_hD_resp p.1 a b h) p.2,
      d284_qcont (s := confPermSetoid 2 2) (fun p => d284_hD p) d284_hD_cont
        (fun t a b h => d284_hD_resp t a b h)⟩,
    fun q => by
      refine Quotient.inductionOn q (fun x => ?_)
      exact d284_hD_zero x,
    fun q => by
      refine Quotient.inductionOn q (fun x => ?_)
      exact congrArg (Quotient.mk _) (d284_hD_one x)⟩⟩
  right_inv := ⟨⟨⟨fun p => p.2, continuous_snd⟩, fun x => (d284_FG x).symm, fun _ => rfl⟩⟩

/-! ## Part 2: labels in `S^0` -/

def d284_dropL {n k : ℕ} (p : LabeledOrderedConf n sphereZero k) : OrderedConf n k :=
  ⟨p.val.1, p.property.1⟩

def d284_addL {n k : ℕ} (x : OrderedConf n k) : LabeledOrderedConf n sphereZero k :=
  ⟨(x.1, fun _ => (true : Bool)), x.2, fun _ => by show (true : Bool) ≠ false; decide⟩

theorem d284_label_true (b : Bool) (h : b ≠ false) : b = true := by
  cases b <;> simp_all

theorem d284_addL_dropL {n k : ℕ} (p : LabeledOrderedConf n sphereZero k) :
    d284_addL (d284_dropL p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i => ?_)
  · rfl
  · exact (d284_label_true _ (p.property.2 i)).symm

theorem d284_dropL_cont {n k : ℕ} : Continuous (d284_dropL (n := n) (k := k)) := by
  unfold d284_dropL
  exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

theorem d284_addL_cont {n k : ℕ} : Continuous (d284_addL (n := n) (k := k)) := by
  unfold d284_addL
  exact Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _

theorem d284_dropL_resp {n k : ℕ} (a b : LabeledOrderedConf n sphereZero k)
    (h : (labeledPermSetoid n sphereZero k).r a b) :
    (confPermSetoid n k).r (d284_dropL a) (d284_dropL b) := by
  obtain ⟨τ, h1, _⟩ := h
  exact ⟨τ, fun i => h1 i⟩

theorem d284_addL_resp {n k : ℕ} (a b : OrderedConf n k) (h : (confPermSetoid n k).r a b) :
    (labeledPermSetoid n sphereZero k).r (d284_addL a) (d284_addL b) := by
  obtain ⟨τ, h1⟩ := h
  exact ⟨τ, fun i => h1 i, fun i => rfl⟩

noncomputable def d284_labConf (n : ℕ) : LabeledConfSpace n sphereZero ≃ₜ ConfSpace n where
  toFun := Sigma.map id (fun k => Quotient.map' d284_dropL (d284_dropL_resp (n := n) (k := k)))
  invFun := Sigma.map id (fun k => Quotient.map' d284_addL (d284_addL_resp (n := n) (k := k)))
  left_inv := by
    rintro ⟨k, q⟩
    refine Quotient.inductionOn q (fun p => ?_)
    exact Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) (d284_addL_dropL p)))
  right_inv := by
    rintro ⟨k, q⟩
    refine Quotient.inductionOn q (fun p => ?_)
    rfl
  continuous_toFun := Continuous.sigma_map (fun k => d284_dropL_cont.quotient_map' _)
  continuous_invFun := Continuous.sigma_map (fun k => d284_addL_cont.quotient_map' _)

def d284_dropLB {m k : ℕ} (p : LabeledBoundedOrderedConf m sphereZero k) :
    BoundedOrderedConf m k :=
  ⟨(p.val.1, p.val.2.1), p.property.1, p.property.2.1, p.property.2.2.1⟩

def d284_addLB {m k : ℕ} (x : BoundedOrderedConf m k) :
    LabeledBoundedOrderedConf m sphereZero k :=
  ⟨(x.val.1, x.val.2, fun _ => (true : Bool)), x.property.1, x.property.2.1, x.property.2.2,
    fun _ => by show (true : Bool) ≠ false; decide⟩

theorem d284_addLB_dropLB {m k : ℕ} (p : LabeledBoundedOrderedConf m sphereZero k) :
    d284_addLB (d284_dropLB p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
  · rfl
  · rfl
  · exact (d284_label_true _ (p.property.2.2.2 i)).symm

theorem d284_dropLB_cont {m k : ℕ} : Continuous (d284_dropLB (m := m) (k := k)) := by
  unfold d284_dropLB
  exact Continuous.subtype_mk ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp
      continuous_subtype_val) _

theorem d284_addLB_cont {m k : ℕ} : Continuous (d284_addLB (m := m) (k := k)) := by
  unfold d284_addLB
  exact Continuous.subtype_mk ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).comp
      continuous_subtype_val) _

theorem d284_dropLB_resp {m k : ℕ} (a b : LabeledBoundedOrderedConf m sphereZero k)
    (h : (labeledBoundedPermSetoid m sphereZero k).r a b) :
    (boundedPermSetoid m k).r (d284_dropLB a) (d284_dropLB b) := by
  obtain ⟨hL, τ, h1, _⟩ := h
  exact ⟨hL, τ, fun i => h1 i⟩

theorem d284_addLB_resp {m k : ℕ} (a b : BoundedOrderedConf m k)
    (h : (boundedPermSetoid m k).r a b) :
    (labeledBoundedPermSetoid m sphereZero k).r (d284_addLB a) (d284_addLB b) := by
  obtain ⟨hL, τ, h1⟩ := h
  exact ⟨hL, τ, fun i => h1 i, fun i => rfl⟩

noncomputable def d284_labSeg (m : ℕ) : LabeledSegalMonoid m sphereZero ≃ₜ SegalMonoid m where
  toFun := Sigma.map id (fun k => Quotient.map' d284_dropLB (d284_dropLB_resp (m := m) (k := k)))
  invFun := Sigma.map id (fun k => Quotient.map' d284_addLB (d284_addLB_resp (m := m) (k := k)))
  left_inv := by
    rintro ⟨k, q⟩
    refine Quotient.inductionOn q (fun p => ?_)
    exact Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) (d284_addLB_dropLB p)))
  right_inv := by
    rintro ⟨k, q⟩
    refine Quotient.inductionOn q (fun p => ?_)
    rfl
  continuous_toFun := Continuous.sigma_map (fun k => d284_dropLB_cont.quotient_map' _)
  continuous_invFun := Continuous.sigma_map (fun k => d284_addLB_cont.quotient_map' _)

theorem d284_labSeg_one (m : ℕ) : d284_labSeg m (labeledSegalOne m sphereZero) = segalOne m := rfl

theorem d284_labSeg_mul (m : ℕ) (a b : LabeledSegalMonoid m sphereZero) :
    d284_labSeg m (labeledSegalMul a b) = segalMul (d284_labSeg m a) (d284_labSeg m b) := by
  obtain ⟨k₁, q₁⟩ := a
  obtain ⟨k₂, q₂⟩ := b
  refine Quotient.inductionOn q₁ (fun p₁ => ?_)
  refine Quotient.inductionOn q₂ (fun p₂ => ?_)
  rfl


/-! ## Part 1: Segal's monoid -/

theorem d284_shift_shift {m : ℕ} (L₁ L₂ : ℝ) (v : Fin (m + 1) → ℝ) :
    shiftFirstCoord L₁ (shiftFirstCoord L₂ v) = shiftFirstCoord (L₁ + L₂) v := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [shiftFirstCoord, add_assoc, add_comm, add_left_comm]
  · simp [shiftFirstCoord, hj]

theorem d284_shift_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : shiftFirstCoord 0 v = v := by
  funext j
  by_cases hj : j = 0
  · subst hj; simp [shiftFirstCoord]
  · simp [shiftFirstCoord, hj]

theorem d284_cat_pts {m k₁ k₂ : ℕ} (p₁ : BoundedOrderedConf m k₁) (p₂ : BoundedOrderedConf m k₂) :
    (concatBounded p₁ p₂).val.2 =
      Fin.addCases p₁.val.2 (fun j => shiftFirstCoord p₁.val.1 (p₂.val.2 j)) := rfl

theorem d284_cat_L {m k₁ k₂ : ℕ} (p₁ : BoundedOrderedConf m k₁) (p₂ : BoundedOrderedConf m k₂) :
    (concatBounded p₁ p₂).val.1 = p₁.val.1 + p₂.val.1 := rfl

theorem d284_sig {m k k' : ℕ} (h : k = k') (p : BoundedOrderedConf m k)
    (p' : BoundedOrderedConf m k') (hL : p.val.1 = p'.val.1)
    (hx : ∀ i, p.val.2 i = p'.val.2 (Fin.cast h i)) :
    (⟨k, Quotient.mk _ p⟩ : SegalMonoid m) = ⟨k', Quotient.mk _ p'⟩ := by
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply congrArg
  apply Subtype.ext
  apply Prod.ext hL
  funext i
  simpa using hx i

theorem d284_assoc {m : ℕ} (a b c : SegalMonoid m) :
    segalMul (segalMul a b) c = segalMul a (segalMul b c) := by
  obtain ⟨k₁, q₁⟩ := a
  obtain ⟨k₂, q₂⟩ := b
  obtain ⟨k₃, q₃⟩ := c
  refine Quotient.inductionOn q₁ (fun p₁ => ?_)
  refine Quotient.inductionOn q₂ (fun p₂ => ?_)
  refine Quotient.inductionOn q₃ (fun p₃ => ?_)
  refine d284_sig (Nat.add_assoc k₁ k₂ k₃) (concatBounded (concatBounded p₁ p₂) p₃)
    (concatBounded p₁ (concatBounded p₂ p₃)) ?_ ?_
  · show p₁.val.1 + p₂.val.1 + p₃.val.1 = p₁.val.1 + (p₂.val.1 + p₃.val.1)
    ring
  · intro i
    simp only [d284_cat_pts, d284_cat_L]
    refine Fin.addCases (fun l => ?_) (fun r => ?_) i
    · refine Fin.addCases (fun ll => ?_) (fun lr => ?_) l
      · rw [show Fin.cast (Nat.add_assoc k₁ k₂ k₃) (Fin.castAdd k₃ (Fin.castAdd k₂ ll)) =
            Fin.castAdd (k₂ + k₃) ll from Fin.ext rfl]
        rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      · rw [show Fin.cast (Nat.add_assoc k₁ k₂ k₃) (Fin.castAdd k₃ (Fin.natAdd k₁ lr)) =
            Fin.natAdd k₁ (Fin.castAdd k₃ lr) from Fin.ext rfl]
        rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
    · rw [show Fin.cast (Nat.add_assoc k₁ k₂ k₃) (Fin.natAdd (k₁ + k₂) r) =
          Fin.natAdd k₁ (Fin.natAdd k₂ r) from Fin.ext (by simp; omega)]
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, d284_shift_shift]

theorem d284_one_mul {m : ℕ} (a : SegalMonoid m) : segalMul (segalOne m) a = a := by
  obtain ⟨k, q⟩ := a
  refine Quotient.inductionOn q (fun p => ?_)
  refine d284_sig (Nat.zero_add k) (concatBounded _ p) p ?_ ?_
  · show (0 : ℝ) + p.val.1 = p.val.1
    ring
  · intro i
    refine Fin.addCases (fun l => Fin.elim0 l) (fun r => ?_) i
    simp only [concatBounded, Fin.addCases_right, d284_shift_zero]
    congr 1
    ext
    simp

theorem d284_mul_one {m : ℕ} (a : SegalMonoid m) : segalMul a (segalOne m) = a := by
  obtain ⟨k, q⟩ := a
  refine Quotient.inductionOn q (fun p => ?_)
  refine d284_sig (Nat.add_zero k) (concatBounded p _) p ?_ ?_
  · show p.val.1 + (0 : ℝ) = p.val.1
    ring
  · intro i
    refine Fin.addCases (fun l => ?_) (fun r => Fin.elim0 r) i
    simp only [concatBounded, Fin.addCases_left]
    congr 1
    try (ext; simp)

noncomputable def d284_ψ (s : ℝ) : ℝ := (Real.arctan s + Real.pi / 2) / Real.pi

theorem d284_ψ_pos (s : ℝ) : 0 < d284_ψ s := by
  unfold d284_ψ
  refine div_pos ?_ Real.pi_pos
  linarith [Real.neg_pi_div_two_lt_arctan s]

theorem d284_ψ_lt (s : ℝ) : d284_ψ s < 1 := by
  unfold d284_ψ
  rw [div_lt_one Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two s]

theorem d284_ψ_mono : StrictMono d284_ψ := by
  intro a b h
  unfold d284_ψ
  simp only [div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right (by linarith [Real.arctan_strictMono h]) (inv_pos.2 Real.pi_pos)

theorem d284_ψ_cont : Continuous d284_ψ := by
  unfold d284_ψ
  exact (Real.continuous_arctan.add continuous_const).div_const _

theorem d284_mix_mono (t : I) : StrictMono (fun s => (1 - (t : ℝ)) * d284_ψ s + (t : ℝ) * s) := by
  intro a b h
  exact d284_comb t.2.1 t.2.2 (d284_ψ_mono h) h

/-- interpolated point configuration -/
noncomputable def d284_mixPts {m k : ℕ} (t : I) (x : Fin k → Fin (m + 1) → ℝ) :
    Fin k → Fin (m + 1) → ℝ :=
  fun i j => if j = 0 then (1 - (t : ℝ)) * d284_ψ (x i 0) + (t : ℝ) * x i 0 else x i j

theorem d284_mixPts_inj {m k : ℕ} (t : I) (x : Fin k → Fin (m + 1) → ℝ)
    (hx : Function.Injective x) : Function.Injective (d284_mixPts t x) := by
  intro i j hij
  apply hx
  funext c
  by_cases hc : c = 0
  · subst hc
    have h := congrFun hij 0
    simp only [d284_mixPts, eq_self_iff_true, if_true] at h
    exact (d284_mix_mono t).injective h
  · have h := congrFun hij c
    simp only [d284_mixPts, hc, if_false] at h
    exact h

theorem d284_mixPts_cont {m k : ℕ} {X : Type*} [TopologicalSpace X] (tf : X → I)
    (xf : X → Fin k → Fin (m + 1) → ℝ) (ht : Continuous tf) (hx : Continuous xf) :
    Continuous (fun a => d284_mixPts (tf a) (xf a)) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  have hxi : ∀ c, Continuous (fun a => xf a i c) := fun c =>
    (continuous_apply c).comp ((continuous_apply i).comp hx)
  have htr : Continuous (fun a => ((tf a : I) : ℝ)) := continuous_subtype_val.comp ht
  by_cases hj : j = 0
  · subst hj
    simp only [d284_mixPts, eq_self_iff_true, if_true]
    exact ((continuous_const.sub htr).mul (d284_ψ_cont.comp (hxi 0))).add (htr.mul (hxi 0))
  · simp only [d284_mixPts, hj, if_false]
    exact hxi j

theorem d284_mixPts_cont2 {m k : ℕ} :
    Continuous (fun q : I × (Fin k → Fin (m + 1) → ℝ) => d284_mixPts q.1 q.2) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  have hxi : ∀ c, Continuous (fun q : I × (Fin k → Fin (m + 1) → ℝ) => q.2 i c) := fun c =>
    (continuous_apply c).comp ((continuous_apply i).comp continuous_snd)
  have htr : Continuous (fun q : I × (Fin k → Fin (m + 1) → ℝ) => ((q.1 : I) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  by_cases hj : j = 0
  · subst hj
    simp only [d284_mixPts, eq_self_iff_true, if_true]
    exact ((continuous_const.sub htr).mul (d284_ψ_cont.comp (hxi 0))).add (htr.mul (hxi 0))
  · simp only [d284_mixPts, hj, if_false]
    exact hxi j

theorem d284_mixPts_one {m k : ℕ} (x : Fin k → Fin (m + 1) → ℝ) : d284_mixPts 1 x = x := by
  funext i j
  by_cases hj : j = 0
  · subst hj; simp [d284_mixPts]
  · simp [d284_mixPts, hj]

/-- forward: forget the width -/
def d284_fwc {m k : ℕ} (p : BoundedOrderedConf m k) : OrderedConf (m + 1) k :=
  ⟨p.val.2, p.property.2.1⟩

/-- backward: squeeze into the strip of width 1 -/
noncomputable def d284_bwc {m k : ℕ} (x : OrderedConf (m + 1) k) : BoundedOrderedConf m k :=
  ⟨(1, d284_mixPts 0 x.1), zero_le_one, d284_mixPts_inj 0 x.1 x.2, fun i => by
    refine ⟨?_, ?_⟩ <;> simp [d284_mixPts, d284_ψ_pos, d284_ψ_lt]⟩

theorem d284_fwc_resp {m k : ℕ} (a b : BoundedOrderedConf m k) (h : (boundedPermSetoid m k).r a b) :
    (confPermSetoid (m + 1) k).r (d284_fwc a) (d284_fwc b) := by
  obtain ⟨_, τ, h1⟩ := h
  exact ⟨τ, h1⟩

theorem d284_bwc_resp {m k : ℕ} (a b : OrderedConf (m + 1) k) (h : (confPermSetoid (m + 1) k).r a b) :
    (boundedPermSetoid m k).r (d284_bwc a) (d284_bwc b) := by
  obtain ⟨τ, h1⟩ := h
  refine ⟨rfl, τ, fun i => ?_⟩
  funext j
  simp only [d284_bwc, d284_mixPts, h1]

theorem d284_fwc_cont {m k : ℕ} : Continuous (d284_fwc (m := m) (k := k)) := by
  unfold d284_fwc
  exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _

theorem d284_bwc_cont {m k : ℕ} : Continuous (d284_bwc (m := m) (k := k)) := by
  unfold d284_bwc
  exact Continuous.subtype_mk (continuous_const.prodMk
    (d284_mixPts_cont2.comp (continuous_const.prodMk continuous_subtype_val))) _

noncomputable def d284_fw (m : ℕ) : C(SegalMonoid m, ConfSpace (m + 1)) :=
  ⟨Sigma.map id (fun k => Quotient.map' d284_fwc (d284_fwc_resp (m := m) (k := k))),
    Continuous.sigma_map (fun k => d284_fwc_cont.quotient_map' _)⟩

noncomputable def d284_bw (m : ℕ) : C(ConfSpace (m + 1), SegalMonoid m) :=
  ⟨Sigma.map id (fun k => Quotient.map' d284_bwc (d284_bwc_resp (m := m) (k := k))),
    Continuous.sigma_map (fun k => d284_bwc_cont.quotient_map' _)⟩

/-- homotopy on the Segal side -/
noncomputable def d284_hS {m k : ℕ} (p : I × BoundedOrderedConf m k) : BoundedOrderedConf m k :=
  ⟨((1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * p.2.val.1, d284_mixPts p.1 p.2.val.2),
    by nlinarith [p.1.2.1, p.1.2.2, p.2.property.1],
    d284_mixPts_inj p.1 _ p.2.property.2.1, fun i => by
      simp only [d284_mixPts, eq_self_iff_true, if_true]
      have h1 := (p.2.property.2.2 i).1
      have h2 := (p.2.property.2.2 i).2
      constructor
      · have := d284_comb p.1.2.1 p.1.2.2 (d284_ψ_pos (p.2.val.2 i 0)) h1
        linarith
      · exact d284_comb p.1.2.1 p.1.2.2 (d284_ψ_lt (p.2.val.2 i 0)) h2⟩

noncomputable def d284_hF {m k : ℕ} (p : I × OrderedConf (m + 1) k) : OrderedConf (m + 1) k :=
  ⟨d284_mixPts p.1 p.2.1, d284_mixPts_inj p.1 _ p.2.2⟩

theorem d284_hS_cont {m k : ℕ} : Continuous (fun p : I × BoundedOrderedConf m k => d284_hS p) := by
  apply Continuous.subtype_mk
  have ht : Continuous (fun p : I × BoundedOrderedConf m k => ((p.1 : I) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hL : Continuous (fun p : I × BoundedOrderedConf m k => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  exact (((continuous_const.sub ht).mul continuous_const).add (ht.mul hL)).prodMk
    (d284_mixPts_cont2.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))

theorem d284_hF_cont {m k : ℕ} : Continuous (fun p : I × OrderedConf (m + 1) k => d284_hF p) := by
  apply Continuous.subtype_mk
  exact d284_mixPts_cont2.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem d284_hS_resp {m k : ℕ} (t : I) (a b : BoundedOrderedConf m k)
    (h : (boundedPermSetoid m k).r a b) :
    (boundedPermSetoid m k).r (d284_hS (t, a)) (d284_hS (t, b)) := by
  obtain ⟨hL, τ, h1⟩ := h
  refine ⟨?_, τ, fun i => ?_⟩
  · show (1 - (t : ℝ)) * 1 + (t : ℝ) * a.val.1 = (1 - (t : ℝ)) * 1 + (t : ℝ) * b.val.1
    rw [hL]
  · funext j
    simp only [d284_hS, d284_mixPts, h1]

theorem d284_hF_resp {m k : ℕ} (t : I) (a b : OrderedConf (m + 1) k)
    (h : (confPermSetoid (m + 1) k).r a b) :
    (confPermSetoid (m + 1) k).r (d284_hF (t, a)) (d284_hF (t, b)) := by
  obtain ⟨τ, h1⟩ := h
  refine ⟨τ, fun i => ?_⟩
  funext j
  simp only [d284_hF, d284_mixPts, h1]

noncomputable def d284_part1 (m : ℕ) : ContinuousMap.HomotopyEquiv (SegalMonoid m) (ConfSpace (m + 1)) where
  toFun := d284_fw m
  invFun := d284_bw m
  left_inv := ⟨⟨⟨fun p : I × SegalMonoid m =>
      ⟨p.2.1, Quotient.map' (fun a => d284_hS (p.1, a))
        (fun a b h => d284_hS_resp p.1 a b h) p.2.2⟩,
      d284_scont (F := fun k => BoundedUnorderedConf m k)
        (fun k p => Quotient.map' (fun a => d284_hS (p.1, a))
          (fun a b h => d284_hS_resp p.1 a b h) p.2)
        (fun k => d284_qcont (s := boundedPermSetoid m k) (fun p => d284_hS p) d284_hS_cont
          (fun t a b h => d284_hS_resp t a b h))⟩,
    fun s => by
      obtain ⟨k, q⟩ := s
      refine Quotient.inductionOn q (fun p => ?_)
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      show ((1 - ((0 : I) : ℝ)) * 1 + ((0 : I) : ℝ) * p.val.1, d284_mixPts 0 p.val.2) =
        (1, d284_mixPts 0 p.val.2)
      simp,
    fun s => by
      obtain ⟨k, q⟩ := s
      refine Quotient.inductionOn q (fun p => ?_)
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      show ((1 - ((1 : I) : ℝ)) * 1 + ((1 : I) : ℝ) * p.val.1, d284_mixPts 1 p.val.2) = p.val
      rw [d284_mixPts_one]
      refine Prod.ext ?_ ?_ <;> simp⟩⟩
  right_inv := ⟨⟨⟨fun p : I × ConfSpace (m + 1) =>
      ⟨p.2.1, Quotient.map' (fun a => d284_hF (p.1, a))
        (fun a b h => d284_hF_resp p.1 a b h) p.2.2⟩,
      d284_scont (F := fun k => UnorderedConf (m + 1) k)
        (fun k p => Quotient.map' (fun a => d284_hF (p.1, a))
          (fun a b h => d284_hF_resp p.1 a b h) p.2)
        (fun k => d284_qcont (s := confPermSetoid (m + 1) k) (fun p => d284_hF p) d284_hF_cont
          (fun t a b h => d284_hF_resp t a b h))⟩,
    fun s => by
      obtain ⟨k, q⟩ := s
      refine Quotient.inductionOn q (fun p => ?_)
      rfl,
    fun s => by
      obtain ⟨k, q⟩ := s
      refine Quotient.inductionOn q (fun p => ?_)
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      exact d284_mixPts_one p.1⟩⟩

end OMA.S_mo_486037

theorem OMA.solution : type_of% @OMA.S_mo_486037.main := by
  refine ⟨fun m => ⟨OMA.S_mo_486037.d284_assoc, OMA.S_mo_486037.d284_one_mul,
    OMA.S_mo_486037.d284_mul_one, ⟨OMA.S_mo_486037.d284_part1 m⟩⟩,
    ⟨fun n => ⟨OMA.S_mo_486037.d284_labConf n⟩, fun m => ⟨OMA.S_mo_486037.d284_labSeg m,
      OMA.S_mo_486037.d284_labSeg_one m, OMA.S_mo_486037.d284_labSeg_mul m⟩⟩,
    fun k => ⟨OMA.S_mo_486037.d284_part3 k⟩, ⟨OMA.S_mo_486037.d284_part4⟩⟩
