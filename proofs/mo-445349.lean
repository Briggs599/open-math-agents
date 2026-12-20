import OMAStatements.S_mo_445349

namespace OMA.mo_445349_proof

open OMA.S_mo_445349 MeasureTheory

theorem sigma_const (n k : ℕ) (t : ℝ) :
    sigma (n := n) k (fun _ => t) = (n.choose k : ℝ) * t ^ k := by
  have h : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ i ∈ s, (fun _ : Fin n => t) i) = t ^ k := by
    intro s hs
    rw [Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]
  unfold sigma
  rw [Finset.sum_congr rfl h]
  simp [Finset.card_powersetCard]

theorem schouten_const {n : ℕ} (c : ℝ) (p : Sphere n) (a b : Tangent p) :
    schouten (fun _ : Ambient n => c) p a b = inner ℝ a b / 2 := by
  simp [schouten]
  first
    | exact Or.inl (Or.inr norm_zero)
    | exact Or.inl (Or.inr ContinuousLinearMap.opNorm_zero)
    | exact Or.inl (Or.inr (le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ le_rfl (fun x => by simp)) (norm_nonneg _)))
    | (left; right; rfl)
    | (left; right; simp)
    | simp_all

theorem mem_gamma (n k : ℕ) (hk : k ≤ n) (t : ℝ) (ht : 0 < t) :
    (fun _ : Fin n => t) ∈ gamma n k := by
  unfold gamma
  have hS : IsPreconnected ((fun s : ℝ => fun _ : Fin n => s) '' Set.Ioi 0) :=
    isPreconnected_Ioi.image _ (continuous_pi fun _ => continuous_id).continuousOn
  have h1 : (fun _ : Fin n => (1 : ℝ)) ∈ (fun s : ℝ => fun _ : Fin n => s) '' Set.Ioi 0 :=
    ⟨1, by norm_num, rfl⟩
  have hsub : (fun s : ℝ => fun _ : Fin n => s) '' Set.Ioi 0 ⊆ {l | 0 < sigma k l} := by
    rintro _ ⟨s, hs, rfl⟩
    show 0 < sigma k (fun _ : Fin n => s)
    rw [sigma_const]
    have hc : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    exact mul_pos hc (pow_pos hs k)
  exact hS.subset_connectedComponentIn h1 hsub ⟨t, ht, rfl⟩

theorem solves_const (n k : ℕ) (hk : k ≤ n) (c : ℝ) (hc : 0 < c) :
    Solves (n := n) k (fun _ => sigma k (fun _ : Fin n => (2 * metricScale n c)⁻¹))
      (fun _ => c) := by
  have hms : 0 < metricScale n c := Real.rpow_pos_of_pos hc _
  have hhalf : metricScale n c * (2 * metricScale n c)⁻¹ = 2⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hms.ne', mul_one]
  unfold Solves
  refine ⟨fun _ => hc, fun _ => c, contDiff_const, fun _ => rfl, ?_⟩
  intro p
  haveI : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hp : (p : Ambient n) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hdim : Module.finrank ℝ (Tangent p) = n := Submodule.finrank_orthogonal_span_singleton hp
  refine ⟨(stdOrthonormalBasis ℝ (Tangent p)).reindex (finCongr hdim),
    fun _ => (2 * metricScale n c)⁻¹, ?_, mem_gamma n k hk _ (inv_pos.2 (mul_pos two_pos hms)), rfl⟩
  intro i j
  dsimp only
  rw [schouten_const, hhalf]
  ring

end OMA.mo_445349_proof

theorem OMA.solution : type_of% @OMA.S_mo_445349.main := by
  intro n k hn hk2 hkn μ hker
  obtain ⟨G, hG⟩ := hker
  have hn' : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hα : 0 ≤ 4 / ((n : ℝ) - 2) := div_nonneg (by norm_num) (by linarith)
  obtain ⟨x, hx⟩ : (Metric.sphere (0 : OMA.S_mo_445349.Ambient n) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  obtain ⟨_, e1⟩ := hG _ _ (OMA.mo_445349_proof.solves_const n k hkn 1 one_pos) ⟨x, hx⟩
  obtain ⟨_, e2⟩ := hG _ _ (OMA.mo_445349_proof.solves_const n k hkn 2 two_pos) ⟨x, hx⟩
  try dsimp only at e1 e2
  rw [MeasureTheory.integral_mul_const, OMA.mo_445349_proof.sigma_const] at e1 e2
  have hm1 : OMA.S_mo_445349.metricScale n 1 = 1 := by
    unfold OMA.S_mo_445349.metricScale
    exact Real.one_rpow _
  have hm2 : 1 ≤ OMA.S_mo_445349.metricScale n 2 := by
    unfold OMA.S_mo_445349.metricScale
    exact Real.one_le_rpow (by norm_num) hα
  rw [hm1] at e1
  set I := ∫ y, G ⟨x, hx⟩ y ∂μ
  set L2 := (2 * OMA.S_mo_445349.metricScale n 2)⁻¹ with hL2
  have hL2pos : 0 < L2 := by
    rw [hL2]
    exact inv_pos.2 (mul_pos two_pos (lt_of_lt_of_le one_pos hm2))
  have hL2le : L2 ≤ (2 * 1)⁻¹ := by
    rw [hL2]
    apply inv_anti₀ (by norm_num)
    linarith
  have hc : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hK1 : 0 < (n.choose k : ℝ) * ((2 * 1 : ℝ)⁻¹) ^ k :=
    mul_pos hc (pow_pos (by norm_num) k)
  have hK21 : (n.choose k : ℝ) * L2 ^ k ≤ (n.choose k : ℝ) * ((2 * 1 : ℝ)⁻¹) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL2pos.le hL2le k) hc.le
  have hI : 0 < I := by
    by_contra hneg
    push_neg at hneg
    have : I * ((n.choose k : ℝ) * ((2 * 1 : ℝ)⁻¹) ^ k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg hK1.le
    linarith
  have := mul_le_mul_of_nonneg_left hK21 hI.le
  linarith
