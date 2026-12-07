import OMAStatements.S_mo_301908
import Mathlib

open OMA.S_mo_301908
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_301908.main := by
  rintro x ⟨c, hc0, ha, -, hp, K, hK⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = x.b - x.a := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact sub_pos.mpr x.ordered
  have hk1 : 0 < |K| + 1 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = δ^2 / 8 / (|K| + 1) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεK : (|K| + 1) * ε = δ^2 / 8 := by
    rw [hεdef]; field_simp
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), (c t).a < x.a + δ/2 := by
    have hlt : (c 0).a < x.a + δ/2 := by rw [hc0]; linarith
    exact Filter.Tendsto.eventually ha (Iio_mem_nhds hlt)
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), (1:ℝ)/2 < t⁻¹ • ((c (0 + t)).p - (c 0).p) :=
    Filter.Tendsto.eventually hp.tendsto_slope_zero_right (lt_mem_nhds (by norm_num))
  have h3 : ∀ᶠ t in 𝓝 (0:ℝ), t < ε := Iio_mem_nhds hε
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hall := h0.and (h2.and ((h1.filter_mono nhdsWithin_le_nhds).and
    ((h3.filter_mono nhdsWithin_le_nhds).and (hK.filter_mono nhdsWithin_le_nhds))))
  obtain ⟨t, ht, hsl, hta, hte, u, v, w, z, hu, hv, hw, hz, e1, e2, e3, e4, hcost⟩ :=
    hall.exists
  rw [smul_eq_mul, zero_add, hc0] at hsl
  have hpt : t / 2 < (c t).p - x.p := by
    have hm : t * (1/2) < t * (t⁻¹ * ((c t).p - x.p)) := mul_lt_mul_of_pos_left hsl ht
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hm
    linarith
  have hw' : t / 2 < w := by linarith
  have hd : δ / 2 < x.b - (c t).a := by linarith
  have hsq : (δ/2)^2 ≤ (x.b - (c t).a)^2 := by
    nlinarith [mul_pos (sub_pos.2 hd) (by linarith : (0:ℝ) < x.b - (c t).a + δ/2)]
  have hA : 0 ≤ u * (x.a - (c t).a)^2 := mul_nonneg hu (sq_nonneg _)
  have hB : 0 ≤ v * (x.a - (c t).b)^2 := mul_nonneg hv (sq_nonneg _)
  have hD : 0 ≤ z * (x.b - (c t).b)^2 := mul_nonneg hz (sq_nonneg _)
  have hC : t/2 * (δ/2)^2 ≤ w * (x.b - (c t).a)^2 :=
    mul_le_mul hw'.le hsq (sq_nonneg _) hw
  have key : t * (δ^2/8) ≤ t * (K * t) := by nlinarith
  have key2 : δ^2/8 ≤ K * t := le_of_mul_le_mul_left key ht
  have hK1 : K * t ≤ |K| * t := mul_le_mul_of_nonneg_right (le_abs_self K) ht.le
  have hK2 : |K| * t < (|K| + 1) * ε := by nlinarith [abs_nonneg K]
  linarith
