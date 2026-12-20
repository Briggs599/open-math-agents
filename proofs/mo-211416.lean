import OMAStatements.S_mo_211416

namespace P211416

open OMA.S_mo_211416 Set Filter
open scoped Topology InnerProductSpace

theorem core {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e a b : F) (hae : inner ℝ a e = 0) (hbe : inner ℝ b e = 0) (hba : inner ℝ b a = 0)
    (hb : b ≠ 0) (K : Set F) (hK : IsCompact K) (hne : K.Nonempty)
    (hneg : ∀ y ∈ K, inner ℝ a y < 0) :
    ∃ u : F, ‖u‖ = 1 ∧ inner ℝ u e = 0 ∧
      ∃ x ∈ K, inner ℝ u x = 0 ∧ ∀ y ∈ K, inner ℝ u y ≤ 0 := by
  have hc : ContinuousOn (fun y => inner ℝ b y / (-inner ℝ a y)) K := by
    refine ContinuousOn.div ?_ ?_ ?_
    · exact (continuous_const.inner continuous_id).continuousOn
    · exact (continuous_const.inner continuous_id).neg.continuousOn
    · intro y hy
      exact (neg_pos.mpr (hneg y hy)).ne'
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨m, hm⟩ : ∃ m, m = inner ℝ b x / (-inner ℝ a x) := ⟨_, rfl⟩
  have key : ∀ y ∈ K, inner ℝ b y + m * inner ℝ a y ≤ 0 := by
    intro y hy
    have h1 : inner ℝ b y / (-inner ℝ a y) ≤ inner ℝ b x / (-inner ℝ a x) :=
      isMaxOn_iff.mp hmax y hy
    have h2 : 0 < -inner ℝ a y := neg_pos.mpr (hneg y hy)
    rw [← hm, div_le_iff₀ h2, mul_neg] at h1
    linarith
  have hx0 : inner ℝ b x + m * inner ℝ a x = 0 := by
    have h2 : 0 < -inner ℝ a x := neg_pos.mpr (hneg x hxK)
    have h3 : m * (-inner ℝ a x) = inner ℝ b x := by
      rw [hm, div_mul_cancel₀ _ h2.ne']
    rw [mul_neg] at h3
    linarith
  obtain ⟨u0, hu0⟩ : ∃ u0 : F, u0 = b + m • a := ⟨_, rfl⟩
  have hin : ∀ y, inner ℝ u0 y = inner ℝ b y + m * inner ℝ a y := by
    intro y
    rw [hu0, inner_add_left, real_inner_smul_left]
  have hu0ne : u0 ≠ 0 := by
    intro h
    have h1 := hin b
    rw [h, inner_zero_left, real_inner_comm b a, hba, mul_zero, add_zero] at h1
    exact hb (inner_self_eq_zero.mp h1.symm)
  have hn0 : ‖u0‖ ≠ 0 := norm_ne_zero_iff.mpr hu0ne
  refine ⟨‖u0‖⁻¹ • u0, ?_, ?_, x, hxK, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
  · rw [real_inner_smul_left, hin, hbe, hae, mul_zero, add_zero, mul_zero]
  · rw [real_inner_smul_left, hin, hx0, mul_zero]
  · intro y hy
    rw [real_inner_smul_left, hin]
    have h1 := key y hy
    have h2 : 0 ≤ ‖u0‖⁻¹ := inv_nonneg.mpr (norm_nonneg u0)
    exact mul_nonpos_of_nonneg_of_nonpos h2 h1

theorem frame (n : ℕ) (hn : 3 ≤ n) (e a z : Space n) (he : ‖e‖ = 1) (ha : a ≠ 0)
    (hae : inner ℝ a e = 0) :
    ∃ c : Space n, c ≠ 0 ∧ inner ℝ c e = 0 ∧ inner ℝ c a = 0 ∧
      ∃ α β γ : ℝ, z = α • e + β • a + γ • c := by
  obtain ⟨r, hr⟩ : ∃ r : Space n,
      r = z - (inner ℝ e z) • e - (inner ℝ a z / ‖a‖ ^ 2) • a := ⟨_, rfl⟩
  have hna : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hre : inner ℝ r e = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hae,
      real_inner_self_eq_norm_sq, he, real_inner_comm e z]
    ring
  have hra : inner ℝ r a = 0 := by
    rw [hr, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm a e, hae, real_inner_comm a z,
      div_mul_cancel₀ _ hna]
    ring
  have hz : z = (inner ℝ e z) • e + (inner ℝ a z / ‖a‖ ^ 2) • a + r := by
    rw [hr]; abel
  by_cases h0 : r = 0
  · have hW := finrank_range_le_card (R := ℝ) ![e, a]
    rw [Fintype.card_fin] at hW
    unfold Set.finrank at hW
    have hsum := (Submodule.span ℝ (Set.range ![e, a])).finrank_add_finrank_orthogonal
    have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    rw [hdim] at hsum
    have hne : (Submodule.span ℝ (Set.range ![e, a]))ᗮ ≠ ⊥ := by
      intro h
      have h1 := (Submodule.finrank_eq_zero (S := (Submodule.span ℝ (Set.range ![e, a]))ᗮ)).mpr h
      omega
    obtain ⟨c, hcW, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have heW : e ∈ Submodule.span ℝ (Set.range ![e, a]) := Submodule.subset_span ⟨0, by simp⟩
    have haW : a ∈ Submodule.span ℝ (Set.range ![e, a]) := Submodule.subset_span ⟨1, by simp⟩
    refine ⟨c, hc0, ?_, ?_, inner ℝ e z, inner ℝ a z / ‖a‖ ^ 2, 0, ?_⟩
    · rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal heW hcW
    · rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal haW hcW
    · rw [zero_smul, add_zero]
      rw [h0, add_zero] at hz
      exact hz
  · exact ⟨r, h0, hre, hra, inner ℝ e z, inner ℝ a z / ‖a‖ ^ 2, 1, by rw [one_smul]; exact hz⟩

theorem radon_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → ℂ) (v : F) (s : ℝ)
    (h : ∀ w ∈ (ℝ ∙ v)ᗮ, f (s • v + w) = 0) : radon f v s = 0 := by
  have : ∀ y : EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ ∙ v)ᗮ)),
      f (s • v + ↑((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).repr.symm y)) = 0 :=
    fun y => h _ (Submodule.coe_mem _)
  simp only [radon, this, MeasureTheory.integral_zero]

theorem slice_compact {n : ℕ} (q : Space n → ℂ) (hq : HasCompactSupport q)
    (H : Submodule ℝ (Space n)) : IsCompact (tsupport (Slice q H)) :=
  (hq.comp_isClosedEmbedding H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal).isCompact

theorem slice_sub {n : ℕ} (q : Space n → ℂ) (H : Submodule ℝ (Space n)) (y : H)
    (hy : y ∈ tsupport (Slice q H)) : (y : Space n) ∈ tsupport q :=
  tsupport_comp_subset_preimage q continuous_subtype_val hy

theorem geo (n : ℕ) (hn : 3 ≤ n) (e : Space n) (he : ‖e‖ = 1)
    (q : Space n → ℂ) (hq : HasCompactSupport q)
    (a : Space n) (ha : inner ℝ a e = 0)
    (hsep : ∀ x ∈ tsupport q, inner ℝ a x < 0) (hq0 : q ≠ 0) :
    ∃ (H : Submodule ℝ (Space n)) (_ : Module.finrank ℝ H = 3) (heH : e ∈ H),
      ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u (⟨e, heH⟩ : H) = 0 ∧
        ∃ x ∈ tsupport (Slice q H), inner ℝ u x = 0 ∧
          ∀ y ∈ tsupport (Slice q H), inner ℝ u y ≤ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hq0
  have hz' : q z ≠ 0 := hz
  have hzs : z ∈ tsupport q := subset_tsupport _ hz'
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := hsep z hzs
    rw [inner_zero_left] at this
    exact lt_irrefl _ this
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [norm_zero] at he
    exact zero_ne_one he
  obtain ⟨c, hc0, hce, hca, α, β, γ, hzeq⟩ := frame n hn e a z he ha0 ha
  have h1 : inner ℝ e a = 0 := by rw [real_inner_comm]; exact ha
  have h2 : inner ℝ e c = 0 := by rw [real_inner_comm]; exact hce
  have h3 : inner ℝ a c = 0 := by rw [real_inner_comm]; exact hca
  have hli : LinearIndependent ℝ ![e, a, c] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [he0, ha0, hc0]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | simp [h1, h2, h3, ha, hce, hca]
  have hH : Module.finrank ℝ (Submodule.span ℝ (Set.range ![e, a, c])) = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have heH : e ∈ Submodule.span ℝ (Set.range ![e, a, c]) := Submodule.subset_span ⟨0, by simp⟩
  have haH : a ∈ Submodule.span ℝ (Set.range ![e, a, c]) := Submodule.subset_span ⟨1, by simp⟩
  have hcH : c ∈ Submodule.span ℝ (Set.range ![e, a, c]) := Submodule.subset_span ⟨2, by simp⟩
  have hzH : z ∈ Submodule.span ℝ (Set.range ![e, a, c]) := by
    rw [hzeq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ heH) (Submodule.smul_mem _ _ haH))
      (Submodule.smul_mem _ _ hcH)
  generalize Submodule.span ℝ (Set.range ![e, a, c]) = H at hH heH haH hcH hzH
  have hK := slice_compact q hq H
  have hneK : (tsupport (Slice q H)).Nonempty :=
    ⟨⟨z, hzH⟩, subset_tsupport _ (show q z ≠ 0 from hz')⟩
  have hnegK : ∀ y ∈ tsupport (Slice q H), inner ℝ (⟨a, haH⟩ : H) y < 0 := by
    intro y hy
    rw [Submodule.coe_inner]
    exact hsep _ (slice_sub q H y hy)
  have hae' : inner ℝ (⟨a, haH⟩ : H) (⟨e, heH⟩ : H) = 0 := by
    rw [Submodule.coe_inner]; exact ha
  have hce' : inner ℝ (⟨c, hcH⟩ : H) (⟨e, heH⟩ : H) = 0 := by
    rw [Submodule.coe_inner]; exact hce
  have hca' : inner ℝ (⟨c, hcH⟩ : H) (⟨a, haH⟩ : H) = 0 := by
    rw [Submodule.coe_inner]; exact hca
  have hc0' : (⟨c, hcH⟩ : H) ≠ 0 := by
    intro h
    apply hc0
    have := congrArg Subtype.val h
    exact this
  exact ⟨H, hH, heH, core _ _ _ hae' hce' hca' hc0' _ hK hneK hnegK⟩

theorem main' : type_of% @OMA.S_mo_211416.main := by
  intro n hn e he q _ hq a ha hsep δ hδ
  refine ⟨fun h1 => ?_, fun h2 hos => ?_⟩
  · by_contra hq0
    obtain ⟨H, hH, heH, u, hu1, hue, x, hxK, hux, hmax⟩ := geo n hn e he q hq a ha hsep hq0
    have hfam : InFamily (⟨e, heH⟩ : H) δ u 0 := by
      unfold InFamily
      refine ⟨hu1, ?_⟩
      rw [hue]
      nlinarith
    have hnc := h1 H hH heH u 0 hfam
    unfold NoNormalContact at hnc
    apply hnc x hux 1
    unfold ExteriorNormal
    refine ⟨hxK, ?_, innerSL ℝ ((1 : ℝ) • u), (innerSL ℝ ((1 : ℝ) • u)).contDiff,
      (innerSL ℝ ((1 : ℝ) • u)).hasFDerivAt, ?_⟩
    · rw [one_smul]
      intro h
      rw [h, norm_zero] at hu1
      exact zero_ne_one hu1
    · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun y hy => ?_)
      rw [innerSL_apply_apply, innerSL_apply_apply, one_smul, hux]
      exact hmax y hy
  · by_contra hq0
    obtain ⟨H, hH, heH, u, hu1, hue, x, hxK, hux, hmax⟩ := geo n hn e he q hq a ha hsep hq0
    obtain ⟨R, hR⟩ := (slice_compact q hq H).isBounded.exists_norm_le
    have hMpos : 0 < |R| + 1 := by positivity
    have hεpos : 0 < δ / (2 * (|R| + 1)) := by positivity
    have hεM : δ / (2 * (|R| + 1)) * (|R| + 1) = δ / 2 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hMpos.ne']
    have hεle : δ / (2 * (|R| + 1)) ≤ δ / 2 := by
      rw [← div_div]
      exact div_le_self (by positivity) (by have := abs_nonneg R; linarith)
    have hen : ‖(⟨e, heH⟩ : H)‖ = 1 := he
    have hrad : ∀ (v : H) (s : ℝ), ‖v‖ = 1 → ‖v - u‖ < δ / (2 * (|R| + 1)) → -(δ / 2) < s →
        radon (Slice q H) v s = 0 := by
      intro v s hv1 hvu hs
      by_cases hsδ : s < δ / 2
      · apply h2 H hH heH v s
        unfold InFamily
        refine ⟨hv1, ?_⟩
        have hve : inner ℝ v (⟨e, heH⟩ : H) = inner ℝ (v - u) (⟨e, heH⟩ : H) := by
          rw [inner_sub_left, hue, sub_zero]
        have hb := abs_real_inner_le_norm (v - u) (⟨e, heH⟩ : H)
        rw [hen, mul_one] at hb
        rw [hve]
        have ht : |inner ℝ (v - u) (⟨e, heH⟩ : H)| < δ / 2 := by linarith
        obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
        nlinarith [mul_pos (sub_pos.mpr ht2) (show 0 < δ / 2 + inner ℝ (v - u) (⟨e, heH⟩ : H) by
          linarith), mul_pos (sub_pos.mpr hsδ) (show 0 < δ / 2 + s by linarith), mul_pos hδ hδ]
      · push_neg at hsδ
        apply radon_zero
        intro w hw
        by_contra hne
        have hmem : s • v + w ∈ tsupport (Slice q H) := subset_tsupport _ hne
        have hw0 : inner ℝ v w = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
        have hval : inner ℝ v (s • v + w) = s := by
          have hsm : inner ℝ v (s • v) = s * inner ℝ v v := real_inner_smul_right v v s
          rw [inner_add_right, hsm, real_inner_self_eq_norm_sq, hv1, hw0]
          ring
        have hsplit : inner ℝ v (s • v + w) =
            inner ℝ u (s • v + w) + inner ℝ (v - u) (s • v + w) := by
          rw [inner_sub_left]; ring
        have hp1 := hmax _ hmem
        have hp2 := real_inner_le_norm (v - u) (s • v + w)
        have hp3 : ‖s • v + w‖ ≤ |R| + 1 := by
          have := hR _ hmem
          have := le_abs_self R
          linarith
        have hp4 : ‖v - u‖ * ‖s • v + w‖ ≤ ‖v - u‖ * (|R| + 1) :=
          mul_le_mul_of_nonneg_left hp3 (norm_nonneg _)
        have hp5 : ‖v - u‖ * (|R| + 1) < δ / (2 * (|R| + 1)) * (|R| + 1) :=
          mul_lt_mul_of_pos_right hvu hMpos
        linarith
    have hos0 := hos H hH heH
    unfold OneSidedSupport at hos0
    have hos' := hos0 u (-(δ / 2)) hu1 ⟨δ / (2 * (|R| + 1)), hεpos, hrad⟩
    have hxn : x ∉ tsupport (Slice q H) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      have hU : IsOpen {y : H | -(δ / 2) < inner ℝ u y} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have hxU : x ∈ {y : H | -(δ / 2) < inner ℝ u y} := by
        show -(δ / 2) < inner ℝ u x
        rw [hux]
        linarith
      exact Filter.eventually_of_mem (hU.mem_nhds hxU) (fun y hy => hos' y hy)
    exact hxn hxK

end P211416

theorem OMA.solution : type_of% @OMA.S_mo_211416.main := P211416.main'
