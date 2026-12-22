import OMAStatements.S_mo_302702

namespace OMA.S_mo_302702

open Set Filter Topology Metric

instance dq_fact : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem dq_part1 : ∀ (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
      (pathComponentSubgroup G).Normal ∧
      ∀ (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
        (∀ g h : G, Joined g h →
          ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h)) ∧
        (∀ (M : Type) (ρ : C(X, X) → M → M),
          (∀ f₁ f₂ : C(X, X), ContinuousMap.Homotopic f₁ f₂ → ρ f₁ = ρ f₂) →
          (∀ g h : G, g⁻¹ * h ∈ pathComponentSubgroup G →
            ρ (leftActionMap (X := X) g) = ρ (leftActionMap (X := X) h)) ∧
          (PathConnectedSpace G →
            ∀ g : G, ρ (leftActionMap (X := X) g) = ρ (ContinuousMap.id X))) := by
  intro G _ _ _
  refine ⟨⟨fun n hn g => ?_⟩, fun X _ _ _ => ?_⟩
  · have hn' : Joined (1 : G) n := hn
    have h2 := hn'.map (f := fun x => g * x * g⁻¹)
      ((continuous_const.mul continuous_id).mul continuous_const)
    simp only [mul_one, mul_inv_cancel] at h2
    exact h2
  · have hb : ∀ g h : G, Joined g h →
        ContinuousMap.Homotopic (leftActionMap (X := X) g) (leftActionMap (X := X) h) := by
      rintro g h ⟨γ⟩
      exact ⟨{
        toFun := fun p => γ p.1 • p.2
        continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
        map_zero_left := fun x => by simp [leftActionMap]
        map_one_left := fun x => by simp [leftActionMap] }⟩
    refine ⟨hb, fun M ρ hρ => ⟨fun g h hgh => ?_, fun hP g => ?_⟩⟩
    · have h1 : Joined (1 : G) (g⁻¹ * h) := hgh
      have h2 := h1.map (f := fun x => g * x) (continuous_const.mul continuous_id)
      simp only [mul_one, mul_inv_cancel_left] at h2
      exact hρ _ _ (hb g h h2)
    · have hid : leftActionMap (X := X) (1 : G) = ContinuousMap.id X := by
        ext x
        simp [leftActionMap]
      rw [← hid]
      exact hρ _ _ (hb g 1 (PathConnectedSpace.joined g 1))

theorem dq_closed : IsClosed (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) := by
  show IsClosed {x : ℕ → AddCircle (1 : ℝ) | ∀ n : ℕ, x (n + 1) + x (n + 1) = x n}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun n =>
    isClosed_eq ((continuous_apply _).add (continuous_apply _)) (continuous_apply _)

theorem dq_compact : CompactSpace dyadicSolenoid :=
  isCompact_iff_compactSpace.mp dq_closed.isCompact

theorem dq_key (x : ℕ → AddCircle (1 : ℝ)) (hx : x ∈ dyadicSolenoid) (N : ℕ) (s : ℝ)
    (hs : (s : AddCircle (1 : ℝ)) = x N) :
    ∀ j, j ≤ N → x (N - j) = ((2 ^ j * s : ℝ) : AddCircle (1 : ℝ)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [hs]
  | succ j ih =>
    intro hj
    have e1 : N - j = N - (j + 1) + 1 := by omega
    have h1 : x (N - (j + 1) + 1) + x (N - (j + 1) + 1) = x (N - (j + 1)) := hx (N - (j + 1))
    rw [← e1, ih (by omega), ← AddCircle.coe_add] at h1
    rw [← h1]
    congr 1
    ring

theorem dq_connected : ConnectedSpace dyadicSolenoid := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → (ℕ → AddCircle (1 : ℝ)),
      ∀ t n, φ t n = ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) := ⟨_, fun _ _ => rfl⟩
  have hφc : Continuous φ := by
    have e : φ = fun t n => ((t / 2 ^ n : ℝ) : AddCircle (1 : ℝ)) :=
      funext fun t => funext fun n => hφ t n
    rw [e]
    exact continuous_pi fun n => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const _)
  have hφS : ∀ t, φ t ∈ dyadicSolenoid := by
    intro t n
    show φ t (n + 1) + φ t (n + 1) = φ t n
    rw [hφ, hφ, ← AddCircle.coe_add]
    congr 1
    ring
  have hdense : ∀ x ∈ (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))), x ∈ closure (range φ) := by
    intro x hx
    choose s hs using fun N => QuotientAddGroup.mk_surjective (x N)
    have htend : Tendsto (fun N => φ (2 ^ N * s N)) atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro n
      apply tendsto_atTop_of_eventually_const (i₀ := n)
      intro N hN
      show φ (2 ^ N * s N) n = x n
      rw [hφ]
      have h3 := dq_key x hx N (s N) (hs N) (N - n) (by omega)
      rw [show N - (N - n) = n by omega] at h3
      rw [h3]
      congr 1
      rw [show (2 : ℝ) ^ N = 2 ^ (N - n) * 2 ^ n by rw [← pow_add, Nat.sub_add_cancel hN]]
      rw [mul_right_comm, mul_div_assoc, div_self (pow_ne_zero _ two_ne_zero), mul_one]
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun N => mem_range_self _)
  have hEq : (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) = closure (range φ) :=
    Subset.antisymm hdense (closure_minimal (range_subset_iff.mpr hφS) dq_closed)
  have hconn : IsConnected (dyadicSolenoid : Set (ℕ → AddCircle (1 : ℝ))) := by
    rw [hEq]
    exact (isConnected_range hφc).closure
  exact isConnected_iff_connectedSpace.mp hconn

noncomputable def dqN : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco 1 (-(1 / 2)) (fun x : ℝ => |x|)

theorem dqN_cont : Continuous dqN := by
  unfold dqN
  refine AddCircle.liftIco_continuous ?_ continuous_abs.continuousOn
  show |(-(1 / 2) : ℝ)| = |(-(1 / 2) : ℝ) + 1|
  rw [abs_neg]
  norm_num

theorem dqN_coe (x : ℝ) (hx : |x| ≤ 1 / 2) : dqN (x : AddCircle (1 : ℝ)) = |x| := by
  by_cases h : x = 1 / 2
  · subst h
    have e : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_add_period (1 : ℝ) (-(1 / 2) : ℝ)]
      congr 1
      norm_num
    rw [e]
    unfold dqN
    rw [AddCircle.liftIco_coe_apply (by constructor <;> norm_num)]
    norm_num
  · have h1 : x ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
      constructor
      · linarith [neg_abs_le x]
      · have h2 : x ≤ 1 / 2 := le_trans (le_abs_self x) hx
        have h3 : x < 1 / 2 := lt_of_le_of_ne h2 h
        linarith
    unfold dqN
    exact AddCircle.liftIco_coe_apply h1

theorem dqN_rep (z : AddCircle (1 : ℝ)) :
    ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = z ∧ |x| ≤ 1 / 2 ∧ dqN z = |x| := by
  have hz : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Icc (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ z
  obtain ⟨x, hx, rfl⟩ := hz
  have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact ⟨x, rfl, hx', dqN_coe x hx'⟩

theorem dqN_zero : dqN 0 = 0 := by
  have h := dqN_coe 0 (by norm_num)
  rwa [AddCircle.coe_zero, abs_zero] at h

theorem dqN_two (y : AddCircle (1 : ℝ)) :
    dqN y = dqN (y + y) / 2 ∨ dqN y = 1 / 2 - dqN (y + y) / 2 := by
  obtain ⟨x, rfl, hx, hy⟩ := dqN_rep y
  rw [hy, ← AddCircle.coe_add]
  rcases le_or_gt |x| (1 / 4) with h | h
  · left
    have h2 : |x + x| ≤ 1 / 2 := by
      have := abs_add_le x x
      linarith
    rw [dqN_coe (x + x) h2, ← two_mul, abs_mul, abs_two]
    ring
  · right
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h hx ⊢
      have e : ((x + x : ℝ) : AddCircle (1 : ℝ)) = ((x + x - 1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_add_period (1 : ℝ) (x + x - 1)]
        congr 1
        ring
      rw [e, dqN_coe (x + x - 1) (abs_le.mpr ⟨by linarith, by linarith⟩),
        abs_of_nonpos (show x + x - 1 ≤ 0 by linarith)]
      ring
    · rw [abs_of_neg h0] at h hx ⊢
      have e : ((x + x : ℝ) : AddCircle (1 : ℝ)) = ((x + x + 1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_add_period]
      rw [e, dqN_coe (x + x + 1) (abs_le.mpr ⟨by linarith, by linarith⟩),
        abs_of_nonneg (show (0 : ℝ) ≤ x + x + 1 by linarith)]
      ring

noncomputable def dqA : ℕ → AddCircle (1 : ℝ) := fun n => (((-1 : ℝ) ^ n / 3 : ℝ) : AddCircle (1 : ℝ))

theorem dqA_mem : dqA ∈ dyadicSolenoid := by
  intro n
  show dqA (n + 1) + dqA (n + 1) = dqA n
  simp only [dqA]
  rw [← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-((-1 : ℤ) ^ n), ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem dqA_N (n : ℕ) : dqN (dqA n) = 1 / 3 := by
  have h : |(-1 : ℝ) ^ n / 3| = 1 / 3 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
  show dqN (((-1 : ℝ) ^ n / 3 : ℝ) : AddCircle (1 : ℝ)) = 1 / 3
  rw [dqN_coe ((-1 : ℝ) ^ n / 3) (by rw [h]; norm_num), h]

theorem dq_notJoined : ¬ Joined (0 : dyadicSolenoid) ⟨dqA, dqA_mem⟩ := by
  rintro ⟨γ⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ → AddCircle (1 : ℝ),
      ∀ n t, G n t = ((γ.extend t : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n :=
    ⟨_, fun _ _ => rfl⟩
  have hGc : ∀ n, Continuous (G n) := by
    intro n
    have e : G n = fun t => ((γ.extend t : dyadicSolenoid) : ℕ → AddCircle (1 : ℝ)) n :=
      funext fun t => hG n t
    rw [e]
    exact (continuous_apply n).comp (continuous_subtype_val.comp γ.continuous_extend)
  have hG0 : ∀ n, G n 0 = 0 := by
    intro n
    rw [hG, Path.extend_zero]
    try rfl
  have hG1 : ∀ n, G n 1 = dqA n := by
    intro n
    rw [hG, Path.extend_one]
    try rfl
  have hG2 : ∀ n t, G (n + 1) t + G (n + 1) t = G n t := by
    intro n t
    rw [hG, hG]
    exact (γ.extend t).2 n
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1)
    (c := fun s : ℝ => {t : ℝ | dqN (G 0 t - G 0 s) < 1 / 6}) isCompact_Icc
    (fun s => isOpen_lt (dqN_cont.comp ((hGc 0).sub continuous_const)) continuous_const)
    (fun t _ => mem_iUnion.mpr ⟨t, by
      show dqN (G 0 t - G 0 t) < 1 / 6
      rw [sub_self, dqN_zero]
      norm_num⟩)
  have hsmall0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' : ℝ, |t' - t| < δ →
      dqN (G 0 t' - G 0 t) < 1 / 3 := by
    intro t ht t' htt
    obtain ⟨s, hs⟩ := hleb t ht
    have h1 : dqN (G 0 t - G 0 s) < 1 / 6 := hs (mem_ball_self hδ)
    have h2b : t' ∈ ball t δ := by
      rw [mem_ball, Real.dist_eq]
      exact htt
    have h2 : dqN (G 0 t' - G 0 s) < 1 / 6 := hs h2b
    obtain ⟨e1, he1, -, hn1⟩ := dqN_rep (G 0 t - G 0 s)
    obtain ⟨e2, he2, -, hn2⟩ := dqN_rep (G 0 t' - G 0 s)
    rw [hn1] at h1
    rw [hn2] at h2
    have e : G 0 t' - G 0 t = ((e2 - e1 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_sub, he1, he2]
      abel
    have a1 := abs_lt.mp h1
    have a2 := abs_lt.mp h2
    have h3 : |e2 - e1| < 1 / 3 := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [e, dqN_coe (e2 - e1) (by linarith)]
    exact h3
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hδ
  have hK : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  obtain ⟨tp, htp⟩ : ∃ tp : ℕ → ℝ, ∀ k, tp k = (k : ℝ) / ((n0 : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have htp_mem : ∀ k, k ≤ n0 + 1 → tp k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    rw [htp]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hK]
    exact_mod_cast hk
  have htp_step : ∀ k u, tp k ≤ u → u ≤ tp (k + 1) → |u - tp k| < δ := by
    intro k u h1 h2
    have h3 : tp (k + 1) - tp k = 1 / ((n0 : ℝ) + 1) := by
      rw [htp, htp, ← sub_div]
      push_cast
      ring
    rw [abs_of_nonneg (show (0 : ℝ) ≤ u - tp k by linarith)]
    linarith
  have hP : ∀ m : ℕ, ∀ k, k < n0 + 1 → ∀ u, tp k ≤ u → u ≤ tp (k + 1) →
      dqN (G m u - G m (tp k)) < 1 / 3 / 2 ^ m := by
    intro m
    induction m with
    | zero =>
      intro k hk u h1 h2
      rw [pow_zero, div_one]
      exact hsmall0 (tp k) (htp_mem k (by omega)) u (htp_step k u h1 h2)
    | succ m ih =>
      intro k hk u h1 h2
      have hc0 : (0 : ℝ) < 1 / 3 / 2 ^ m := by positivity
      have hc1 : (1 : ℝ) / 3 / 2 ^ m ≤ 1 / 3 :=
        div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      have hc : (1 : ℝ) / 3 / 2 ^ (m + 1) = (1 / 3 / 2 ^ m) / 2 := by
        rw [pow_succ]
        ring
      rw [hc]
      have hdich : ∀ v, tp k ≤ v → v ≤ u →
          dqN (G (m + 1) v - G (m + 1) (tp k)) < (1 / 3 / 2 ^ m) / 2 ∨
          1 / 3 < dqN (G (m + 1) v - G (m + 1) (tp k)) := by
        intro v hv1 hv2
        have hz := ih k hk v hv1 (le_trans hv2 h2)
        have hyz : (G (m + 1) v - G (m + 1) (tp k)) + (G (m + 1) v - G (m + 1) (tp k)) =
            G m v - G m (tp k) := by
          rw [← hG2 m v, ← hG2 m (tp k)]
          abel
        rcases dqN_two (G (m + 1) v - G (m + 1) (tp k)) with h3 | h3
        · left
          rw [h3, hyz]
          linarith
        · right
          rw [h3, hyz]
          linarith
      by_contra hcon
      push_neg at hcon
      have hF : ContinuousOn (fun v => dqN (G (m + 1) v - G (m + 1) (tp k))) (Icc (tp k) u) :=
        (dqN_cont.comp ((hGc (m + 1)).sub continuous_const)).continuousOn
      have hmem : (1 / 3 / 2 ^ m) / 2 ∈ Icc (dqN (G (m + 1) (tp k) - G (m + 1) (tp k)))
          (dqN (G (m + 1) u - G (m + 1) (tp k))) := by
        rw [sub_self, dqN_zero]
        exact ⟨by positivity, hcon⟩
      obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc h1 hF hmem
      have hv'' : dqN (G (m + 1) v - G (m + 1) (tp k)) = 1 / 3 / 2 ^ m / 2 := hv'
      rcases hdich v hv.1 hv.2 with h4 | h4
      · linarith
      · linarith
  have hpow : ∀ k : ℕ, (k : ℝ) < 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ]
      linarith
  have hQ : ∀ j, j ≤ n0 + 1 → ∃ E : ℝ,
      (E : AddCircle (1 : ℝ)) = G (n0 + 1) (tp j) - G (n0 + 1) 0 ∧
      |E| ≤ j * (1 / 3 / 2 ^ (n0 + 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, ?_, by simp⟩
      rw [htp, AddCircle.coe_zero]
      simp
    | succ j ih =>
      intro hj
      obtain ⟨E, hE1, hE2⟩ := ih (by omega)
      have hinc := hP (n0 + 1) j (by omega) (tp (j + 1)) (by
        rw [htp, htp]
        apply div_le_div_of_nonneg_right _ hK.le
        push_cast
        linarith) le_rfl
      obtain ⟨e, he1, -, he3⟩ := dqN_rep (G (n0 + 1) (tp (j + 1)) - G (n0 + 1) (tp j))
      rw [he3] at hinc
      refine ⟨E + e, ?_, ?_⟩
      · rw [AddCircle.coe_add, hE1, he1]
        abel
      · have := abs_add_le E e
        push_cast
        linarith
  obtain ⟨E, hE1, hE2⟩ := hQ (n0 + 1) le_rfl
  have ht1 : tp (n0 + 1) = 1 := by
    rw [htp]
    push_cast
    exact div_self hK.ne'
  rw [ht1, hG1, hG0, sub_zero] at hE1
  have hb : |E| < 1 / 3 := by
    have h5 : ((n0 + 1 : ℕ) : ℝ) * (1 / 3 / 2 ^ (n0 + 1)) < 1 / 3 := by
      have h6 := hpow (n0 + 1)
      have h7 : (0 : ℝ) < 2 ^ (n0 + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ h7]
      nlinarith
    linarith
  have h8 := dqA_N (n0 + 1)
  rw [← hE1, dqN_coe E (by linarith)] at h8
  linarith

end OMA.S_mo_302702

open OMA.S_mo_302702 in
theorem OMA.solution : type_of% @OMA.S_mo_302702.main := by
  classical
  refine ⟨dq_part1, dq_compact, inferInstance, dq_connected,
    fun hP => dq_notJoined (@PathConnectedSpace.joined _ _ hP _ _), ⟨dqA, dqA_mem⟩, dq_notJoined, ?_, ?_⟩
  · rintro ⟨H⟩
    apply dq_notJoined
    have hj : Joined (⟨dqA, dqA_mem⟩ + 0 : dyadicSolenoid) (0 : dyadicSolenoid) := ⟨{
      toFun := fun t => H (t, 0)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simp
      target' := by simp }⟩
    simpa using hj.symm
  · refine ⟨fun x => if Joined (0 : dyadicSolenoid) x then 0 else 1, ?_, ?_⟩
    · intro x y hxy
      by_cases h : Joined (0 : dyadicSolenoid) x
      · have h' : Joined (0 : dyadicSolenoid) y := h.trans hxy
        simp [h, h']
      · have h' : ¬ Joined (0 : dyadicSolenoid) y := fun h' => h (h'.trans hxy.symm)
        simp [h, h']
    · have h0 : Joined (0 : dyadicSolenoid) 0 := Joined.refl 0
      simp [h0, dq_notJoined]
