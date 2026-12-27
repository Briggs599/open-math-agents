import OMAStatements.S_mo_290596_c2
import Mathlib

/-!
Proof of `mo-290596-c2`.

Write `O = {w | 1 < ‖w‖}` and `G` for the inverse of `Ψ : O → Eᶜ`. Let `p / q` be the given
representative of `R` and let `a` run over the roots of `q` (all of norm at least `r`).

* `D z = ∏ (z - Ψ a)` and `K w = ∏ dslope Ψ a w`, so `D (Ψ w) = K w * ∏ (w - a)`.
* `h w = p w * K w / lc q + S (1 / w) * D (Ψ w)` is holomorphic on `O`, and on the collar
  `1 < ‖w‖ < r` it equals `F (Ψ w) * D (Ψ w)`.
* `H = F * D` on `E` and `H = h ∘ G` off `E` is entire: off `E` by the inverse function theorem
  at regular points and the removable singularity theorem at isolated critical points; near `E`
  it agrees with `F * D` because `E ∪ Ψ (collar)` is a neighbourhood of `E`.
* A connectedness argument on large circles shows `‖G z‖ → ∞`, which gives
  `‖H z‖ ≤ C ‖z‖ ^ N` with `N = max (deg p) (deg q)`; Cauchy estimates make `H` a polynomial of
  degree at most `N`, and `F = H / D` near `E`.
-/

namespace OMA.mo290596c2_proof

open Filter Topology Set Function Metric Polynomial
open scoped Classical

lemma norm_prod_le_pow {ι : Type*} (s : Multiset ι) (f : ι → ℂ) (B : ℝ) :
    (∀ a ∈ s, ‖f a‖ ≤ B) → ‖(s.map f).prod‖ ≤ B ^ Multiset.card s := by
  refine Multiset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ih hB
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    have h1 : ‖f a‖ ≤ B := hB a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 : ‖(s.map f).prod‖ ≤ B ^ Multiset.card s :=
      ih (fun b hb => hB b (Multiset.mem_cons.2 (Or.inr hb)))
    have h0 : 0 ≤ ‖f a‖ := norm_nonneg _
    have h3 : 0 ≤ ‖(s.map f).prod‖ := norm_nonneg _
    calc ‖f a‖ * ‖(s.map f).prod‖ ≤ B * B ^ Multiset.card s :=
          mul_le_mul h1 h2 h3 (h0.trans h1)
      _ = B ^ Multiset.card s * B := by ring

lemma diffAt_prod {ι : Type*} (s : Multiset ι) (f : ι → ℂ → ℂ) (z : ℂ) :
    (∀ a ∈ s, DifferentiableAt ℂ (f a) z) →
      DifferentiableAt ℂ (fun w => (s.map (fun a => f a w)).prod) z := by
  refine Multiset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ih h
    have h1 : DifferentiableAt ℂ (f a) z := h a (Multiset.mem_cons.2 (Or.inl rfl))
    have h2 : DifferentiableAt ℂ (fun w => (s.map (fun a => f a w)).prod) z :=
      ih (fun b hb => h b (Multiset.mem_cons.2 (Or.inr hb)))
    have e : (fun w => ((a ::ₘ s).map (fun a => f a w)).prod) =
        fun w => f a w * (s.map (fun a => f a w)).prod := by
      funext w
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [e]
    exact h1.mul h2

lemma norm_eval_le (p : Polynomial ℂ) (w : ℂ) (hw : 1 ≤ ‖w‖) :
    ‖p.eval w‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * ‖w‖ ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hi') (norm_nonneg _)

/-- An entire function of polynomial growth is a polynomial (Cauchy estimates). -/
lemma poly_of_growth (H : ℂ → ℂ) (hH : Differentiable ℂ H) (N : ℕ) (C ρ0 : ℝ)
    (hb : ∀ z : ℂ, ρ0 ≤ ‖z‖ → ‖H z‖ ≤ C * ‖z‖ ^ N) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧ ∀ z, H z = P.eval z := by
  have hvan : ∀ n, N < n → iteratedDeriv n H 0 = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv n H 0‖ := norm_pos_iff.2 hne
    obtain ⟨x, hx⟩ : ∃ x, x = ‖iteratedDeriv n H 0‖ := ⟨_, rfl⟩
    rw [← hx] at hpos
    obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max (max ρ0 1) ((n.factorial : ℝ) * |C| / x + 1) :=
      ⟨_, rfl⟩
    have hR1 : 1 ≤ R := by rw [hRdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hRρ : ρ0 ≤ R := by rw [hRdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hRbig : (n.factorial : ℝ) * |C| / x + 1 ≤ R := by rw [hRdef]; exact le_max_right _ _
    have hR0 : 0 < R := by linarith
    have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (0 : ℂ))
      (R := R) (C := |C| * R ^ N) (f := H) n hR0 hH.diffContOnCl (by
        intro z hz
        have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
        have hzN : 0 ≤ ‖z‖ ^ N := pow_nonneg (norm_nonneg _) N
        calc ‖H z‖ ≤ C * ‖z‖ ^ N := hb z (by rw [hz']; exact hRρ)
          _ ≤ |C| * ‖z‖ ^ N := mul_le_mul_of_nonneg_right (le_abs_self C) hzN
          _ = |C| * R ^ N := by rw [hz'])
    rw [← hx] at hest
    have hpow : R ^ n = R ^ N * R ^ (n - N) := by
      rw [← pow_add]; congr 1; omega
    have hRk : R ≤ R ^ (n - N) := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ (n - N) := pow_le_pow_right₀ hR1 (by omega)
    have hRN : 0 < R ^ N := pow_pos hR0 N
    have hRk0 : 0 < R ^ (n - N) := pow_pos hR0 _
    have hA : 0 ≤ (n.factorial : ℝ) * |C| := by positivity
    have key : (n.factorial : ℝ) * (|C| * R ^ N) / R ^ n ≤ (n.factorial : ℝ) * |C| / R := by
      rw [hpow, div_le_div_iff₀ (mul_pos hRN hRk0) hR0]
      have := mul_le_mul_of_nonneg_left hRk (mul_nonneg hA hRN.le)
      nlinarith
    have key2 : (n.factorial : ℝ) * |C| / R < x := by
      rw [div_lt_iff₀ hR0]
      have h1 : (n.factorial : ℝ) * |C| / x * x = (n.factorial : ℝ) * |C| :=
        div_mul_cancel₀ _ hpos.ne'
      have h2 : ((n.factorial : ℝ) * |C| / x + 1) * x ≤ R * x :=
        mul_le_mul_of_nonneg_right hRbig hpos.le
      nlinarith
    linarith
  refine ⟨∑ n ∈ Finset.range (N + 1),
    Polynomial.C (((n.factorial : ℂ))⁻¹ * iteratedDeriv n H 0) * Polynomial.X ^ n, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  · intro z
    rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hH]
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · simp [Polynomial.eval_finset_sum]
    · intro n hn
      have hn' : N < n := by
        have := Finset.mem_range.not.1 hn
        omega
      rw [hvan n hn']
      simp

theorem result : ∀ (m : ℕ), 0 < m → ∀ (E U : Set ℂ),
    E.Infinite → IsCompact E → IsOpen U → E ⊆ U →
    ∀ (Ψ F R S : ℂ → ℂ), OMA.S_mo_290596_c2.exterior Ψ E → DifferentiableOn ℂ F U →
    ∀ (r : ℝ), 1 < r →
    OMA.S_mo_290596_c2.boundedRationalOn (m - 1) {w | ‖w‖ < r} R →
    DifferentiableOn ℂ S {t | ‖t‖ < 1} → S 0 = 0 →
    (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r →
      Ψ w ∈ U ∧ F (Ψ w) = R w + S (w⁻¹)) →
    ∃ V : Set ℂ, IsOpen V ∧ E ⊆ V ∧ V ⊆ U ∧
      OMA.S_mo_290596_c2.boundedRationalOn (m - 1) V F := by
  intro m _ E U _ hEc hUo hEU Ψ F R S hext hF r hr hR hS _ hcol
  obtain ⟨hbij, hΨd, c, hc, hlim⟩ := hext
  obtain ⟨p, q, hq0, hdeg, hpq⟩ := hR
  -- the exterior of the unit disk
  obtain ⟨O, hO⟩ : ∃ O : Set ℂ, O = {w : ℂ | 1 < ‖w‖} := ⟨_, rfl⟩
  have hmemO : ∀ w, w ∈ O ↔ 1 < ‖w‖ := by intro w; rw [hO]; rfl
  rw [← hO] at hbij hΨd
  have hOo : IsOpen O := by rw [hO]; exact isOpen_lt continuous_const continuous_norm
  have hEcl : IsClosed E := hEc.isClosed
  have hEco : IsOpen Eᶜ := hEcl.isOpen_compl
  have hΨc : ContinuousOn Ψ O := hΨd.continuousOn
  have hΨE : ∀ w ∈ O, Ψ w ∉ E := fun w hw => hbij.mapsTo hw
  -- the inverse map
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = Function.invFunOn Ψ O := ⟨_, rfl⟩
  have hGmem : ∀ z, z ∉ E → G z ∈ O := by
    intro z hz; rw [hG]; exact Function.invFunOn_mem (hbij.surjOn hz)
  have hGeq : ∀ z, z ∉ E → Ψ (G z) = z := by
    intro z hz; rw [hG]; exact Function.invFunOn_eq (hbij.surjOn hz)
  have hGl : ∀ w ∈ O, G (Ψ w) = w := by
    intro w hw
    have hex : ∃ a ∈ O, Ψ a = Ψ w := ⟨w, hw, rfl⟩
    rw [hG]
    exact hbij.injOn (Function.invFunOn_mem hex) hw (Function.invFunOn_eq hex)
  -- local open mapping
  have hΨan : ∀ w ∈ O, AnalyticAt ℂ Ψ w := fun w hw => hΨd.analyticAt (hOo.mem_nhds hw)
  have hnotconst : ∀ w ∈ O, ¬ (∀ᶠ v in 𝓝 w, Ψ v = Ψ w) := by
    intro w hw hev
    have h2 : ∀ᶠ v in 𝓝[≠] w, Ψ v = Ψ w ∧ v ∈ O :=
      (hev.and (hOo.mem_nhds hw)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ v in 𝓝[≠] w, v ∈ ({w}ᶜ : Set ℂ) := self_mem_nhdsWithin
    obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := (h2.and h3).exists
    exact (Set.mem_compl_singleton_iff.1 hv3) (hbij.injOn hv2 hw hv1)
  have hopen : ∀ w ∈ O, 𝓝 (Ψ w) ≤ map Ψ (𝓝 w) := fun w hw =>
    ((hΨan w hw).eventually_constant_or_nhds_le_map_nhds).resolve_left (hnotconst w hw)
  have hGcont : ∀ z, z ∉ E → ContinuousAt G z := by
    intro z hz
    have hw := hGmem z hz
    rw [ContinuousAt, Filter.tendsto_def]
    intro B hB
    have hB' : B ∩ O ∈ 𝓝 (G z) := Filter.inter_mem hB (hOo.mem_nhds hw)
    have him : Ψ '' (B ∩ O) ∈ 𝓝 z := by
      have := hopen (G z) hw (Filter.image_mem_map hB')
      rwa [hGeq z hz] at this
    filter_upwards [him] with y hy
    obtain ⟨v, ⟨hvB, hvO⟩, rfl⟩ := hy
    show G (Ψ v) ∈ B
    rw [hGl v hvO]
    exact hvB
  have hGcontOn : ContinuousOn G Eᶜ := fun z hz => (hGcont z hz).continuousWithinAt
  -- roots of q
  have hroot : ∀ a ∈ q.roots, r ≤ ‖a‖ := by
    intro a ha
    by_contra hlt
    push_neg at hlt
    have h1 : q.eval a ≠ 0 := (hpq a hlt).1
    exact h1 ((Polynomial.mem_roots hq0).1 ha)
  have hrootO : ∀ a ∈ q.roots, a ∈ O := fun a ha => (hmemO a).2 (lt_of_lt_of_le hr (hroot a ha))
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq0
  have hqfac : ∀ w, q.eval w = q.leadingCoeff * (q.roots.map (fun a => w - a)).prod := by
    intro w
    have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q))
    have h2 := congrArg (Polynomial.eval w) h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at h2
    exact h2.symm
  -- the auxiliary functions
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = fun w => (q.roots.map (fun a => dslope Ψ a w)).prod :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ, D = fun z => (q.roots.map (fun a => z - Ψ a)).prod := ⟨_, rfl⟩
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℂ → ℂ,
      hh = fun w => p.eval w * K w / q.leadingCoeff + S w⁻¹ * D (Ψ w) := ⟨_, rfl⟩
  have hKd : ∀ w ∈ O, DifferentiableAt ℂ K w := by
    intro w hw
    rw [hK]
    exact diffAt_prod q.roots (fun a => dslope Ψ a) w (fun a ha =>
      ((Complex.differentiableOn_dslope (hOo.mem_nhds (hrootO a ha))).2 hΨd).differentiableAt
        (hOo.mem_nhds hw))
  have hDd : ∀ z, DifferentiableAt ℂ D z := by
    intro z
    rw [hD]
    exact diffAt_prod q.roots (fun a => fun z => z - Ψ a) z
      (fun a _ => differentiableAt_id.sub_const (Ψ a))
  have hDK : ∀ w, D (Ψ w) = K w * (q.roots.map (fun a => w - a)).prod := by
    intro w
    simp only [hD, hK]
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    rw [← sub_smul_dslope Ψ a w, smul_eq_mul, mul_comm]
  have hcolH : ∀ w, 1 < ‖w‖ → ‖w‖ < r → F (Ψ w) * D (Ψ w) = hh w := by
    intro w h1 h2
    obtain ⟨_, hFw⟩ := hcol w h1 h2
    obtain ⟨hqw, hRw⟩ := hpq w h2
    have hq' := hqfac w
    have hP : (q.roots.map (fun a => w - a)).prod ≠ 0 := by
      intro h0; apply hqw; rw [hq', h0, mul_zero]
    simp only [hhdef]
    rw [hFw, hRw, hDK w, hq', add_mul]
    congr 1
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ hP]
  have hhd : ∀ w ∈ O, DifferentiableAt ℂ hh w := by
    intro w hw
    have hw1 : 1 < ‖w‖ := (hmemO w).1 hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw1; linarith
    have hinv : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1
    have hSd : DifferentiableAt ℂ S w⁻¹ :=
      hS.differentiableAt ((isOpen_lt continuous_norm continuous_const).mem_nhds hinv)
    have hSc : DifferentiableAt ℂ (fun v => S v⁻¹) w := hSd.comp w (differentiableAt_inv hw0)
    have hDΨ : DifferentiableAt ℂ (fun v => D (Ψ v)) w :=
      (hDd (Ψ w)).comp w (hΨd.differentiableAt (hOo.mem_nhds hw))
    have hpd : DifferentiableAt ℂ (fun v => p.eval v) w := (Polynomial.differentiable p) w
    rw [hhdef]
    exact ((hpd.mul (hKd w hw)).div_const q.leadingCoeff).add (hSc.mul hDΨ)
  -- the glued function
  obtain ⟨H, hHdef⟩ : ∃ H : ℂ → ℂ, H = fun z => if z ∈ E then F z * D z else hh (G z) :=
    ⟨_, rfl⟩
  -- differentiability off E
  have hGder : ∀ y, y ∉ E → deriv Ψ (G y) ≠ 0 → DifferentiableAt ℂ G y := by
    intro y hy hd
    have hΨda : HasDerivAt Ψ (deriv Ψ (G y)) (G y) :=
      (hΨd.differentiableAt (hOo.mem_nhds (hGmem y hy))).hasDerivAt
    have hev : ∀ᶠ x in 𝓝 y, Ψ (G x) = x := by
      filter_upwards [hEco.mem_nhds hy] with x hx using hGeq x hx
    exact (HasDerivAt.of_local_left_inverse (hGcont y hy) hΨda hd hev).differentiableAt
  have hcompA : ∀ y, y ∉ E → deriv Ψ (G y) ≠ 0 →
      DifferentiableAt ℂ (fun x => hh (G x)) y := by
    intro y hy hd
    exact (hhd (G y) (hGmem y hy)).comp y (hGder y hy hd)
  have hcompB : ∀ z, z ∉ E → DifferentiableAt ℂ (fun x => hh (G x)) z := by
    intro z hz
    have hw0O := hGmem z hz
    have hda : AnalyticAt ℂ (deriv Ψ) (G z) := (hΨan (G z) hw0O).deriv
    rcases hda.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (hOo.mem_nhds hw0O))
      apply hnotconst (G z) hw0O
      have hsub : ball (G z) ε ⊆ O := by
        intro v hv; exact (hball v hv).2
      have hzero : Set.EqOn (deriv Ψ) 0 (ball (G z) ε) := by
        intro v hv; exact (hball v hv).1
      have hconst : ∀ v ∈ ball (G z) ε, Ψ v = Ψ (G z) := by
        intro v hv
        exact IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
          (convex_ball (G z) ε).isPreconnected (hΨd.mono hsub) hzero hv (Metric.mem_ball_self hε)
      filter_upwards [Metric.ball_mem_nhds (G z) hε] with v hv
      exact hconst v hv
    · have hcont : ContinuousAt (fun x => hh (G x)) z :=
        ((hhd (G z) hw0O).continuousAt).comp (hGcont z hz)
      have hGne : Tendsto G (𝓝[≠] z) (𝓝[≠] (G z)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact Filter.Tendsto.mono_left (hGcont z hz) nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hEco.mem_nhds hz)]
            with x hx hxE
          rw [Set.mem_compl_singleton_iff]
          intro heq
          apply Set.mem_compl_singleton_iff.1 hx
          have := congrArg Ψ heq
          rw [hGeq x hxE, hGeq z hz] at this
          exact this
      have hev : ∀ᶠ x in 𝓝[≠] z, deriv Ψ (G x) ≠ 0 := hGne.eventually hne
      have hs : {x | x ∉ E ∧ (x ≠ z → deriv Ψ (G x) ≠ 0)} ∈ 𝓝 z := by
        have h1 := eventually_nhdsWithin_iff.1 hev
        filter_upwards [h1, hEco.mem_nhds hz] with x hx hxE
        exact ⟨hxE, fun hxz => hx (Set.mem_compl_singleton_iff.2 hxz)⟩
      have hdon : DifferentiableOn ℂ (fun x => hh (G x))
          ({x | x ∉ E ∧ (x ≠ z → deriv Ψ (G x) ≠ 0)} \ {z}) := by
        intro x hx
        have hx1 : x ∉ E ∧ (x ≠ z → deriv Ψ (G x) ≠ 0) := hx.1
        have hx2 : x ≠ z := hx.2
        exact (hcompA x hx1.1 (hx1.2 hx2)).differentiableWithinAt
      have hon := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
        ⟨hdon, hcont⟩
      exact hon.differentiableAt hs
  have hHout : ∀ z, z ∉ E → DifferentiableAt ℂ H z := by
    intro z hz
    apply (hcompB z hz).congr_of_eventuallyEq
    filter_upwards [hEco.mem_nhds hz] with x hx
    have hx' : x ∉ E := hx
    simp [hHdef, hx']
  -- growth of Ψ
  have hev1 : ∀ᶠ w in Bornology.cobounded ℂ, Ψ w / w ∈ ball (c : ℂ) (c / 2) :=
    hlim.eventually (Metric.ball_mem_nhds _ (half_pos hc))
  obtain ⟨M, -, hM⟩ := (Filter.hasBasis_cobounded_norm).eventually_iff.1 hev1
  have hgrow : ∀ w : ℂ, M ≤ ‖w‖ → 1 ≤ ‖w‖ →
      c / 2 * ‖w‖ ≤ ‖Ψ w‖ ∧ ‖Ψ w‖ ≤ 3 * c / 2 * ‖w‖ := by
    intro w hMw h1
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    have hd : Ψ w / w ∈ ball (c : ℂ) (c / 2) := hM (show w ∈ {x : ℂ | M ≤ ‖x‖} from hMw)
    rw [Metric.mem_ball, dist_eq_norm] at hd
    have hnorm : ‖Ψ w‖ = ‖Ψ w / w‖ * ‖w‖ := by
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
    have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
    have h3 : |‖Ψ w / w‖ - ‖(c : ℂ)‖| ≤ ‖Ψ w / w - c‖ := abs_norm_sub_norm_le _ _
    rw [hcn] at h3
    have h4 := abs_le.1 (h3.trans hd.le)
    have hwpos : 0 < ‖w‖ := by linarith
    rw [hnorm]
    constructor
    · nlinarith [h4.1, h4.2, hwpos]
    · nlinarith [h4.1, h4.2, hwpos]
  -- bound for E
  obtain ⟨T, hT⟩ := hEc.isBounded.exists_norm_le
  -- E ∪ Ψ (collar) is a neighbourhood of E
  obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = {z | z ∈ E ∨ (z ∉ E ∧ ‖G z‖ < r)} := ⟨_, rfl⟩
  have hWn : ∀ e ∈ E, W ∈ 𝓝 e := by
    intro e he
    obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = max (max M 1) (2 * (T + 1) / c) := ⟨_, rfl⟩
    have hM1M : M ≤ M1 := by rw [hM1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hM11 : 1 ≤ M1 := by rw [hM1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hM1c : T + 1 ≤ c / 2 * M1 := by
      have h1 : 2 * (T + 1) / c ≤ M1 := by rw [hM1]; exact le_max_right _ _
      rw [div_le_iff₀ hc] at h1
      linarith
    obtain ⟨A, hA⟩ : ∃ A : Set ℂ, A = closedBall 0 M1 ∩ {w | r ≤ ‖w‖} := ⟨_, rfl⟩
    have hAc : IsCompact A := by
      rw [hA]
      exact (isCompact_closedBall 0 M1).inter_right (isClosed_le continuous_const continuous_norm)
    have hAO : A ⊆ O := by
      intro w hw
      rw [hA] at hw
      have : r ≤ ‖w‖ := hw.2
      exact (hmemO w).2 (lt_of_lt_of_le hr this)
    have hIc : IsClosed (Ψ '' A) := (hAc.image_of_continuousOn (hΨc.mono hAO)).isClosed
    have heA : e ∉ Ψ '' A := by
      rintro ⟨w, hwA, hwe⟩
      exact hΨE w (hAO hwA) (by rw [hwe]; exact he)
    filter_upwards [hIc.isOpen_compl.mem_nhds heA, Metric.ball_mem_nhds e one_pos] with z hz1 hz2
    rw [hW]
    by_cases hzE : z ∈ E
    · exact Or.inl hzE
    · refine Or.inr ⟨hzE, ?_⟩
      by_contra hge
      push_neg at hge
      have hwO := hGmem z hzE
      have hzΨ := hGeq z hzE
      by_cases hle : ‖G z‖ ≤ M1
      · exact hz1 ⟨G z, (by rw [hA]; exact ⟨mem_closedBall_zero_iff.2 hle, hge⟩), hzΨ⟩
      · push_neg at hle
        have hg := (hgrow (G z) (by linarith) (by linarith)).1
        rw [hzΨ] at hg
        have hzb : ‖z‖ < T + 1 := by
          have h1 : dist z e < 1 := hz2
          rw [dist_eq_norm] at h1
          have h2 := norm_sub_norm_le z e
          linarith [hT e he]
        have : c / 2 * M1 < c / 2 * ‖G z‖ := mul_lt_mul_of_pos_left hle (half_pos hc)
        linarith
  have hWU : W ⊆ U := by
    intro z hz
    rw [hW] at hz
    rcases hz with hzE | ⟨hzE, hzr⟩
    · exact hEU hzE
    · have h1 : 1 < ‖G z‖ := (hmemO _).1 (hGmem z hzE)
      have := (hcol (G z) h1 hzr).1
      rwa [hGeq z hzE] at this
  have hHW : ∀ z ∈ W, H z = F z * D z := by
    intro z hz
    rw [hW] at hz
    rcases hz with hzE | ⟨hzE, hzr⟩
    · simp [hHdef, hzE]
    · have h1 : 1 < ‖G z‖ := (hmemO _).1 (hGmem z hzE)
      have e1 := hcolH (G z) h1 hzr
      rw [hGeq z hzE] at e1
      simp [hHdef, hzE, e1]
  have hHin : ∀ e ∈ E, DifferentiableAt ℂ H e := by
    intro e he
    have hFD : DifferentiableAt ℂ (fun z => F z * D z) e :=
      (hF.differentiableAt (hUo.mem_nhds (hEU he))).mul (hDd e)
    apply hFD.congr_of_eventuallyEq
    filter_upwards [hWn e he] with z hz using hHW z hz
  have hHd : Differentiable ℂ H := by
    intro z
    by_cases hz : z ∈ E
    · exact hHin z hz
    · exact hHout z hz
  -- constants for the growth bound
  obtain ⟨Ba, hBa⟩ : ∃ Ba : ℝ, Ba = ∑ a ∈ q.roots.toFinset, ‖a‖ := ⟨_, rfl⟩
  obtain ⟨Bψ, hBψ⟩ : ∃ Bψ : ℝ, Bψ = ∑ a ∈ q.roots.toFinset, ‖Ψ a‖ := ⟨_, rfl⟩
  have hBa0 : 0 ≤ Ba := by rw [hBa]; exact Finset.sum_nonneg (fun a _ => norm_nonneg a)
  have hBψ0 : 0 ≤ Bψ := by rw [hBψ]; exact Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hBa' : ∀ a ∈ q.roots, ‖a‖ ≤ Ba := by
    intro a ha
    rw [hBa]
    exact Finset.single_le_sum (f := fun a => ‖a‖) (fun i _ => norm_nonneg i)
      (Multiset.mem_toFinset.2 ha)
  have hBψ' : ∀ a ∈ q.roots, ‖Ψ a‖ ≤ Bψ := by
    intro a ha
    rw [hBψ]
    exact Finset.single_le_sum (f := fun a => ‖Ψ a‖) (fun i _ => norm_nonneg _)
      (Multiset.mem_toFinset.2 ha)
  have hhalf : closedBall (0 : ℂ) (1 / 2) ⊆ {t : ℂ | ‖t‖ < 1} := by
    intro t ht
    have : ‖t‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 ht
    show ‖t‖ < 1
    linarith
  obtain ⟨Bs, hBs⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hS.continuousOn.mono hhalf)
  have hBs0 : 0 ≤ Bs := (norm_nonneg _).trans (hBs 0 (mem_closedBall_self (by norm_num)))
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = max (max M 2) (2 * Ba + 1) := ⟨_, rfl⟩
  have hM2M : M ≤ M2 := by rw [hM2]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hM22 : 2 ≤ M2 := by rw [hM2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hM2a : 2 * Ba + 1 ≤ M2 := by rw [hM2]; exact le_max_right _ _
  have hsphO : sphere (0 : ℂ) M2 ⊆ O := by
    intro w hw
    have : ‖w‖ = M2 := mem_sphere_zero_iff_norm.1 hw
    exact (hmemO w).2 (by linarith)
  obtain ⟨BΓ, hBΓ⟩ := ((isCompact_sphere (0 : ℂ) M2).image_of_continuousOn
    (hΨc.mono hsphO)).isBounded.exists_norm_le
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = max (max T BΓ) 1 + 1 := ⟨_, rfl⟩
  have hρT : T < ρ0 := by
    rw [hρ0]; linarith [le_max_left T BΓ, le_max_left (max T BΓ) 1]
  have hρB : BΓ < ρ0 := by
    rw [hρ0]; linarith [le_max_right T BΓ, le_max_left (max T BΓ) 1]
  have hρ1 : 1 ≤ ρ0 := by
    rw [hρ0]; linarith [le_max_right (max T BΓ) 1]
  -- far from the origin, the preimage is far from the unit circle
  have hfar : ∀ z : ℂ, ρ0 ≤ ‖z‖ → z ∉ E ∧ M2 < ‖G z‖ := by
    intro z hz
    have hzE : z ∉ E := by
      intro h; have := hT z h; linarith
    refine ⟨hzE, ?_⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = ‖z‖ := ⟨_, rfl⟩
    have hρρ : ρ0 ≤ ρ := by rw [hρ]; exact hz
    obtain ⟨u, hu⟩ : ∃ u : Set ℂ, u = Eᶜ ∩ G ⁻¹' {w | M2 < ‖w‖} := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : Set ℂ, v = Eᶜ ∩ G ⁻¹' {w | ‖w‖ < M2} := ⟨_, rfl⟩
    have huo : IsOpen u := by
      rw [hu]; exact hGcontOn.isOpen_inter_preimage hEco (isOpen_lt continuous_const continuous_norm)
    have hvo : IsOpen v := by
      rw [hv]; exact hGcontOn.isOpen_inter_preimage hEco (isOpen_lt continuous_norm continuous_const)
    have huv : Disjoint u v := by
      rw [Set.disjoint_left]
      intro y hyu hyv
      rw [hu] at hyu
      rw [hv] at hyv
      have h1 : M2 < ‖G y‖ := hyu.2
      have h2 : ‖G y‖ < M2 := hyv.2
      linarith
    have hcover : sphere (0 : ℂ) ρ ⊆ u ∪ v := by
      intro y hy
      have hyn : ‖y‖ = ρ := mem_sphere_zero_iff_norm.1 hy
      have hyE : y ∉ E := by
        intro h; have := hT y h; linarith
      have hne : ‖G y‖ ≠ M2 := by
        intro heq
        have hmem : Ψ (G y) ∈ Ψ '' sphere (0 : ℂ) M2 :=
          ⟨G y, mem_sphere_zero_iff_norm.2 heq, rfl⟩
        rw [hGeq y hyE] at hmem
        have := hBΓ y hmem
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (by rw [hv]; exact ⟨hyE, hlt⟩)
      · exact Or.inl (by rw [hu]; exact ⟨hyE, hgt⟩)
    have hnonempty : (sphere (0 : ℂ) ρ ∩ u).Nonempty := by
      obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = max M2 (2 * ρ / c) := ⟨_, rfl⟩
      have ht1M : M2 ≤ t1 := by rw [ht1]; exact le_max_left _ _
      have ht1c : ρ ≤ c / 2 * t1 := by
        have h1 : 2 * ρ / c ≤ t1 := by rw [ht1]; exact le_max_right _ _
        rw [div_le_iff₀ hc] at h1
        linarith
      have hnormt : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ = t := by
        intro t ht
        rw [Complex.norm_real, Real.norm_of_nonneg ht]
      have hmaps : ∀ t ∈ Set.Icc M2 t1, (t : ℂ) ∈ O := by
        intro t ht
        rw [hmemO, hnormt t (by linarith [ht.1])]
        linarith [ht.1]
      have hcont : ContinuousOn (fun t : ℝ => ‖Ψ (t : ℂ)‖) (Set.Icc M2 t1) := by
        apply continuous_norm.comp_continuousOn
        exact hΨc.comp Complex.continuous_ofReal.continuousOn (fun t ht => hmaps t ht)
      have hfM2 : ‖Ψ (M2 : ℂ)‖ < ρ := by
        have hmem : Ψ (M2 : ℂ) ∈ Ψ '' sphere (0 : ℂ) M2 :=
          ⟨(M2 : ℂ), mem_sphere_zero_iff_norm.2 (hnormt M2 (by linarith)), rfl⟩
        have := hBΓ _ hmem
        linarith
      have hft1 : ρ ≤ ‖Ψ (t1 : ℂ)‖ := by
        have hn := hnormt t1 (by linarith)
        have hg := (hgrow (t1 : ℂ) (by rw [hn]; linarith) (by rw [hn]; linarith)).1
        rw [hn] at hg
        linarith
      obtain ⟨t, htI, htv⟩ := intermediate_value_Icc ht1M hcont ⟨hfM2.le, hft1⟩
      have htv' : ‖Ψ (t : ℂ)‖ = ρ := htv
      have htO : (t : ℂ) ∈ O := hmaps t htI
      have htne : t ≠ M2 := by
        intro h
        rw [h] at htv'
        linarith
      have htgt : M2 < t := lt_of_le_of_ne htI.1 (Ne.symm htne)
      refine ⟨Ψ (t : ℂ), ?_, ?_⟩
      · exact mem_sphere_zero_iff_norm.2 htv'
      · rw [hu]
        refine ⟨hΨE _ htO, ?_⟩
        show M2 < ‖G (Ψ (t : ℂ))‖
        rw [hGl _ htO, hnormt t (by linarith [htI.1])]
        exact htgt
    have hsu := IsPreconnected.subset_left_of_subset_union huo hvo huv hcover hnonempty
      (isPreconnected_sphere (by simp) (0 : ℂ) ρ)
    have hzs : z ∈ sphere (0 : ℂ) ρ := mem_sphere_zero_iff_norm.2 hρ.symm
    have hzu := hsu hzs
    rw [hu] at hzu
    exact hzu.2
  -- the growth bound for H
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max p.natDegree q.natDegree := ⟨_, rfl⟩
  have hNp : p.natDegree ≤ N := by rw [hN]; exact le_max_left _ _
  have hkN : Multiset.card q.roots ≤ N := by
    rw [hN]; exact (Polynomial.card_roots' q).trans (le_max_right _ _)
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ, Cp = ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ :=
    ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = 3 * c + 2 * Bψ := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by rw [hB2]; linarith
  have hlcn : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.2 hlc
  obtain ⟨Ctot, hCtot⟩ : ∃ Ctot : ℝ, Ctot = Cp * (2 / c) ^ p.natDegree *
      B2 ^ Multiset.card q.roots / ‖q.leadingCoeff‖ +
      Bs * (1 + Bψ) ^ Multiset.card q.roots := ⟨_, rfl⟩
  have hbound : ∀ z : ℂ, ρ0 ≤ ‖z‖ → ‖H z‖ ≤ Ctot * ‖z‖ ^ N := by
    intro z hz
    obtain ⟨hzE, hwM⟩ := hfar z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans hρ1 hz
    have hwO := hGmem z hzE
    have hzΨ := hGeq z hzE
    obtain ⟨w, hwdef⟩ : ∃ w, w = G z := ⟨_, rfl⟩
    rw [← hwdef] at hwM hwO hzΨ
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have hw2 : 2 ≤ ‖w‖ := by linarith
    have hgw := hgrow w (by linarith) hw1
    rw [hzΨ] at hgw
    have hwz : ‖w‖ ≤ 2 / c * ‖z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [hgw.1]
    have hHz0 : H z = hh (G z) := by
      rw [hHdef]
      exact if_neg hzE
    have hHz : H z = p.eval w * K w / q.leadingCoeff + S w⁻¹ * D z := by
      rw [hHz0, ← hwdef]
      simp only [hhdef, hzΨ]
    -- the factors
    have hpw := norm_eval_le p w hw1
    rw [← hCp] at hpw
    have hΨw : ‖Ψ w‖ ≤ 3 * c / 2 * ‖w‖ := by rw [hzΨ]; exact hgw.2
    have hKw : ‖K w‖ ≤ B2 ^ Multiset.card q.roots := by
      simp only [hK]
      apply norm_prod_le_pow
      intro a ha
      show ‖dslope Ψ a w‖ ≤ B2
      have haB := hBa' a ha
      have hψB := hBψ' a ha
      have hwa : w ≠ a := by
        intro h; rw [h] at hwM; linarith
      rw [dslope_of_ne _ hwa, slope_def_module, norm_smul, norm_inv]
      have hden : ‖w‖ / 2 ≤ ‖w - a‖ := by
        have := norm_sub_norm_le w a
        linarith
      have hdpos : 0 < ‖w - a‖ := by linarith
      have hnum : ‖Ψ w - Ψ a‖ ≤ 3 * c / 2 * ‖w‖ + Bψ := by
        have := norm_sub_le (Ψ w) (Ψ a)
        linarith
      rw [inv_mul_le_iff₀ hdpos, hB2]
      nlinarith [mul_le_mul_of_nonneg_right hden (by linarith : (0:ℝ) ≤ 3 * c + 2 * Bψ),
        mul_nonneg (by linarith : (0:ℝ) ≤ ‖w‖ - 1) hBψ0]
    have hSw : ‖S w⁻¹‖ ≤ Bs := by
      apply hBs
      rw [mem_closedBall_zero_iff, norm_inv]
      calc ‖w‖⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hw2
        _ = 1 / 2 := by norm_num
    have hDz : ‖D z‖ ≤ ((1 + Bψ) * ‖z‖) ^ Multiset.card q.roots := by
      simp only [hD]
      apply norm_prod_le_pow
      intro a ha
      show ‖z - Ψ a‖ ≤ (1 + Bψ) * ‖z‖
      have hψB := hBψ' a ha
      have := norm_sub_le z (Ψ a)
      nlinarith [mul_nonneg (sub_nonneg.2 hz1) hBψ0]
    have hKn : 0 ≤ ‖K w‖ := norm_nonneg _
    have t1 : ‖p.eval w‖ * ‖K w‖ ≤ (Cp * ‖w‖ ^ p.natDegree) * B2 ^ Multiset.card q.roots :=
      mul_le_mul hpw hKw hKn (mul_nonneg hCp0 (pow_nonneg (norm_nonneg _) _))
    have t2 : ‖S w⁻¹‖ * ‖D z‖ ≤ Bs * ((1 + Bψ) * ‖z‖) ^ Multiset.card q.roots :=
      mul_le_mul hSw hDz (norm_nonneg _) hBs0
    have t3 : (Cp * ‖w‖ ^ p.natDegree) * B2 ^ Multiset.card q.roots ≤
        (Cp * (2 / c * ‖z‖) ^ p.natDegree) * B2 ^ Multiset.card q.roots :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwz _) hCp0)
        (pow_nonneg hB20 _)
    have hc2 : (0 : ℝ) ≤ 2 / c := (div_pos two_pos hc).le
    have hA0 : 0 ≤ Cp * (2 / c) ^ p.natDegree * B2 ^ Multiset.card q.roots /
        ‖q.leadingCoeff‖ :=
      div_nonneg (mul_nonneg (mul_nonneg hCp0 (pow_nonneg hc2 _)) (pow_nonneg hB20 _)) hlcn.le
    have hB0 : 0 ≤ Bs * (1 + Bψ) ^ Multiset.card q.roots :=
      mul_nonneg hBs0 (pow_nonneg (by linarith) _)
    have t4 : ‖z‖ ^ p.natDegree ≤ ‖z‖ ^ N := pow_le_pow_right₀ hz1 hNp
    have t5 : ‖z‖ ^ Multiset.card q.roots ≤ ‖z‖ ^ N := pow_le_pow_right₀ hz1 hkN
    calc ‖H z‖ = ‖p.eval w * K w / q.leadingCoeff + S w⁻¹ * D z‖ := by rw [hHz]
      _ ≤ ‖p.eval w‖ * ‖K w‖ / ‖q.leadingCoeff‖ + ‖S w⁻¹‖ * ‖D z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_div, norm_mul, norm_mul]
      _ ≤ (Cp * ‖w‖ ^ p.natDegree) * B2 ^ Multiset.card q.roots / ‖q.leadingCoeff‖ +
            Bs * ((1 + Bψ) * ‖z‖) ^ Multiset.card q.roots :=
          add_le_add (div_le_div_of_nonneg_right t1 hlcn.le) t2
      _ ≤ (Cp * (2 / c * ‖z‖) ^ p.natDegree) * B2 ^ Multiset.card q.roots / ‖q.leadingCoeff‖ +
            Bs * ((1 + Bψ) * ‖z‖) ^ Multiset.card q.roots :=
          add_le_add (div_le_div_of_nonneg_right t3 hlcn.le) le_rfl
      _ = Cp * (2 / c) ^ p.natDegree * B2 ^ Multiset.card q.roots / ‖q.leadingCoeff‖ *
              ‖z‖ ^ p.natDegree +
            Bs * (1 + Bψ) ^ Multiset.card q.roots * ‖z‖ ^ Multiset.card q.roots := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ Cp * (2 / c) ^ p.natDegree * B2 ^ Multiset.card q.roots / ‖q.leadingCoeff‖ *
              ‖z‖ ^ N +
            Bs * (1 + Bψ) ^ Multiset.card q.roots * ‖z‖ ^ N :=
          add_le_add (mul_le_mul_of_nonneg_left t4 hA0) (mul_le_mul_of_nonneg_left t5 hB0)
      _ = Ctot * ‖z‖ ^ N := by rw [hCtot]; ring
  obtain ⟨P, hPdeg, hPeq⟩ := poly_of_growth H hHd N Ctot ρ0 hbound
  -- the denominator
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Polynomial ℂ,
      Dp = ((q.roots.map Ψ).map (fun b => Polynomial.X - Polynomial.C b)).prod := ⟨_, rfl⟩
  have hDpeval : ∀ z, Dp.eval z = D z := by
    intro z
    rw [hDp, hD]
    simp [Polynomial.eval_multiset_prod, Function.comp_def]
  have hDpmon : Dp.Monic := by
    rw [hDp]
    exact Polynomial.monic_multiset_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)
  have hDpdeg : Dp.natDegree ≤ N := by
    rw [hDp, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
    exact hkN
  refine ⟨interior W, isOpen_interior, fun e he => mem_interior_iff_mem_nhds.2 (hWn e he),
    interior_subset.trans hWU, ?_⟩
  refine ⟨P, Dp, hDpmon.ne_zero, ?_, ?_⟩
  · have hNm : N ≤ m - 1 := by rw [hN]; exact hdeg
    exact max_le (hPdeg.trans hNm) (hDpdeg.trans hNm)
  · intro z hz
    have hzW : z ∈ W := interior_subset hz
    have hDz : D z ≠ 0 := by
      simp only [hD]
      apply Multiset.prod_ne_zero
      intro h0
      obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 h0
      have hza : z = Ψ a := sub_eq_zero.1 ha0
      have haO := hrootO a ha
      rw [hW] at hzW
      rcases hzW with hzE | ⟨hzE, hzr⟩
      · exact hΨE a haO (by rw [← hza]; exact hzE)
      · rw [hza, hGl a haO] at hzr
        have := hroot a ha
        linarith
    refine ⟨by rw [hDpeval]; exact hDz, ?_⟩
    rw [hDpeval, ← hPeq, hHW z hzW, mul_div_assoc, div_self hDz, mul_one]

end OMA.mo290596c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_290596_c2.main :=
  OMA.mo290596c2_proof.result
