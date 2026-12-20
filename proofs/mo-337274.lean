import OMAStatements.S_mo_337274

/-! Own proof of mo-337274 (lane D244). -/
namespace OMA.S_mo_337274
namespace P244

open MvPowerSeries Filter

noncomputable section

/-! ## Algebraic properties of the section spaces -/

theorem mul_mem {k : Type} [Field k] {n r : ℕ} {a : Fin (n + 1) → Series k r} {s t : ℕ}
    {f g : Series k r} (hf : f ∈ sections a s) (hg : g ∈ sections a t) :
    f * g ∈ sections a (s + t) := by
  intro i hi
  have h := (chart a i).mul_mem (hf i hi) (hg i hi)
  have e : algebraMap (Series k r) (FractionRing (Series k r)) (f * g) /
      algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ (s + t) =
      (algebraMap (Series k r) (FractionRing (Series k r)) f /
        algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ s) *
      (algebraMap (Series k r) (FractionRing (Series k r)) g /
        algebraMap (Series k r) (FractionRing (Series k r)) (a i) ^ t) := by
    rw [map_mul, pow_add, mul_div_mul_comm]
  rw [e]
  exact h

theorem one_mem_zero {k : Type} [Field k] {n r : ℕ} (a : Fin (n + 1) → Series k r) :
    (1 : Series k r) ∈ sections a 0 := by
  intro i _
  rw [map_one, pow_zero, div_one]
  exact (chart a i).one_mem

theorem one_mem_one {k : Type} [Field k] {n r : ℕ} (a : Fin (n + 1) → Series k r)
    (ha0 : a 0 = 1) : (1 : Series k r) ∈ sections a 1 := by
  intro i _
  rw [pow_one, ← ha0]
  exact Algebra.subset_adjoin ⟨0, rfl⟩

theorem X_mem {k : Type} [Field k] {n r : ℕ} (a : Fin (n + 1) → Series k r)
    (hX : ∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j) (j : Fin r) :
    (MvPowerSeries.X j : Series k r) ∈ sections a 1 := by
  intro i _
  obtain ⟨i', hi'⟩ := hX j
  rw [pow_one, ← hi']
  exact Algebra.subset_adjoin ⟨i', rfl⟩

theorem pow_mem {k : Type} [Field k] {n r : ℕ} {a : Fin (n + 1) → Series k r} {d : ℕ}
    {f : Series k r} (hf : f ∈ sections a d) (j : ℕ) : f ^ j ∈ sections a (j * d) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact one_mem_zero a
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem ih hf

theorem mono_le {k : Type} [Field k] {n r : ℕ} {a : Fin (n + 1) → Series k r}
    (ha0 : a 0 = 1) {s t : ℕ} (h : s ≤ t) {f : Series k r} (hf : f ∈ sections a s) :
    f ∈ sections a t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := pow_mem (one_mem_one a ha0) u
  rw [one_pow, Nat.mul_one] at h1
  have h2 := mul_mem hf h1
  rwa [mul_one] at h2

theorem monomial_mem {k : Type} [Field k] {n r : ℕ} (a : Fin (n + 1) → Series k r)
    (hX : ∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j) (e : Fin r →₀ ℕ) :
    (MvPowerSeries.monomial e (1 : k)) ∈ sections a (Finsupp.degree e) := by
  refine Finsupp.induction e ?_ ?_
  · rw [MvPowerSeries.monomial_zero_one, map_zero]
    exact one_mem_zero a
  · intro i b f _ _ ih
    have hm : (MvPowerSeries.monomial (Finsupp.single i b + f) (1 : k)) =
        (MvPowerSeries.X i : Series k r) ^ b * MvPowerSeries.monomial f (1 : k) := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [hm, map_add, Finsupp.degree_single]
    have hx := pow_mem (X_mem a hX i) b
    rw [Nat.mul_one] at hx
    exact mul_mem hx ih

/-! ## The dimension count -/

def mono (k : Type) [Field k] (r L : ℕ) (α : Fin r → Fin L) : Series k r :=
  MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) (1 : k)

theorem mono_inj {r L : ℕ} {α β : Fin r → Fin L}
    (h : Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ)) =
      Finsupp.equivFunOnFinite.symm (fun i => (β i : ℕ))) : α = β := by
  have h' := congrArg Finsupp.equivFunOnFinite h
  simp only [Equiv.apply_symm_apply] at h'
  funext i
  exact Fin.ext (congrFun h' i)

theorem mono_li (k : Type) [Field k] (r L : ℕ) : LinearIndependent k (mono k r L) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs β hβ
  have h := congrArg (MvPowerSeries.coeff
    (Finsupp.equivFunOnFinite.symm (fun i => (β i : ℕ)))) hs
  rw [map_sum, map_zero] at h
  simp only [map_smul, mono, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h
  rw [Finset.sum_eq_single β] at h
  · simpa using h
  · intro α _ hαβ
    rw [if_neg]
    intro h2
    exact hαβ (mono_inj h2).symm
  · intro hβs
    exact absurd hβ hβs

theorem key {k : Type} [Field k] {n r : ℕ} (hr : 1 ≤ r) (a : Fin (n + 1) → Series k r)
    (ha0 : a 0 = 1) (hX : ∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j)
    (hfin : ∀ t, Module.Finite k (sections a t)) {d m : ℕ} (hdm : d < m)
    {f : Series k r} (hf : f ∈ sections a d) (hf0 : f ≠ 0) (hord : (m : ℕ∞) ≤ f.order)
    (j : ℕ) (hj : 1 ≤ j) :
    Module.finrank k (sections a (r * j * (m - d))) + (j * m) ^ r ≤
      Module.finrank k (sections a (r * j * d + r * j * (m - d))) := by
  classical
  have hT : r * j * d + r * j * (m - d) = r * (j * m) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hdm.le, Nat.mul_assoc]
  set T := r * j * d + r * j * (m - d) with hTdef
  set T' := r * j * (m - d) with hT'def
  set L := j * m with hLdef
  haveI := hfin T
  haveI := hfin T'
  -- the multiplication part
  have hg : f ^ (r * j) ∈ sections a (r * j * d) := pow_mem hf (r * j)
  have hg0 : f ^ (r * j) ≠ 0 := pow_ne_zero _ hf0
  let φ : Series k r →ₗ[k] Series k r := LinearMap.mulLeft k (f ^ (r * j))
  have hφ : Function.Injective φ := fun x y hxy => mul_left_cancel₀ hg0 hxy
  let V : Submodule k (Series k r) := (sections a T').map φ
  have hV : V ≤ sections a T := by
    rintro _ ⟨y, hy, rfl⟩
    exact mul_mem hg hy
  have hVr : Module.finrank k V = Module.finrank k (sections a T') :=
    (Submodule.equivMapOfInjective φ hφ (sections a T')).finrank_eq.symm
  -- the monomial part
  let W : Submodule k (Series k r) := Submodule.span k (Set.range (mono k r L))
  have hdeg : ∀ α : Fin r → Fin L,
      Finsupp.degree (Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) ≤ r * L := by
    intro α
    rw [Finsupp.degree_eq_sum]
    calc ∑ i, (Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))) i
        ≤ ∑ _i : Fin r, L := Finset.sum_le_sum (fun i _ => by
          rw [Finsupp.coe_equivFunOnFinite_symm]
          exact (α i).isLt.le)
      _ = r * L := by simp
  have hW : W ≤ sections a T := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact mono_le ha0 (by rw [hT]; exact hdeg α) (monomial_mem a hX _)
  have hWr : Module.finrank k W = L ^ r := by
    rw [finrank_span_eq_card (mono_li k r L)]
    simp
  -- the intersection is trivial
  have hbox : ∀ x ∈ W, ∀ e : Fin r →₀ ℕ, (∃ i, L ≤ e i) → MvPowerSeries.coeff e x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      intro e ⟨i, hi⟩
      simp only [mono, MvPowerSeries.coeff_monomial]
      rw [if_neg]
      intro h2
      rw [h2] at hi
      rw [Finsupp.coe_equivFunOnFinite_symm] at hi
      exact absurd (α i).isLt (not_lt.mpr hi)
    | zero => intro e _; exact map_zero _
    | add x y _ _ hx hy => intro e he; rw [map_add, hx e he, hy e he, add_zero]
    | smul c x _ hx => intro e he; rw [map_smul, hx e he, smul_zero]
  have hinf : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    obtain ⟨⟨y, _, rfl⟩, hxW⟩ := hx
    rw [Submodule.mem_bot]
    have hordx : ((r * L : ℕ) : ℕ∞) ≤ (φ y).order := by
      have h1 : ((r * j) • (f.order)) ≤ (f ^ (r * j)).order := le_order_pow _
      have h2 : (f ^ (r * j)).order + y.order ≤ (f ^ (r * j) * y).order := le_order_mul
      have h3 : ((r * L : ℕ) : ℕ∞) ≤ (r * j) • f.order := by
        rw [nsmul_eq_mul]
        calc ((r * L : ℕ) : ℕ∞) = ((r * j : ℕ) : ℕ∞) * (m : ℕ∞) := by
              rw [hLdef]; push_cast; ring
          _ ≤ ((r * j : ℕ) : ℕ∞) * f.order := mul_le_mul_right hord _
      exact h3.trans (h1.trans (le_trans le_self_add h2))
    ext e
    rw [map_zero]
    by_cases he : ∃ i, L ≤ e i
    · exact hbox _ hxW e he
    · push_neg at he
      apply MvPowerSeries.coeff_of_lt_order
      refine lt_of_lt_of_le ?_ hordx
      have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
        (by omega) (by omega))
      have hdeg2 : Finsupp.degree e < r * L := by
        rw [Finsupp.degree_eq_sum]
        calc ∑ i, e i ≤ ∑ _i : Fin r, (L - 1) :=
              Finset.sum_le_sum (fun i _ => Nat.le_sub_one_of_lt (he i))
          _ = r * (L - 1) := by simp
          _ < r * L := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact_mod_cast hdeg2
  -- combine
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le hW
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hinf, finrank_bot, add_zero, hVr, hWr] at hsum
  have hle : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (sections a T) :=
    Submodule.finrank_mono (sup_le hV hW)
  omega

/-! ## Real arithmetic -/

theorem real_core {u v c q s ε M R Dd : ℝ} (hu : |u - c| < ε) (hv : |v - c| < ε)
    (huv : v * q + s ≤ u) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hB : 1 - R * Dd / M ≤ q)
    (hε : ε = s / 4) (hs : 0 < s) (hM : 0 < M) (hc : 0 ≤ c) :
    s * M < 2 * c * (R * Dd) := by
  have hu' := (abs_lt.mp hu).2
  have hv' := (abs_lt.mp hv).1
  have h1 : (c - ε) * q ≤ v * q := mul_le_mul_of_nonneg_right (by linarith) hq0
  have h2 : ε * q ≤ ε := by
    have : 0 ≤ ε := by rw [hε]; positivity
    nlinarith
  have h3 : s / 2 < c * (1 - q) := by nlinarith
  have h4 : c * (1 - q) ≤ c * (R * Dd / M) := mul_le_mul_of_nonneg_left (by linarith) hc
  have h5 : s / 2 < c * (R * Dd) / M := by
    calc s / 2 < c * (1 - q) := h3
      _ ≤ c * (R * Dd / M) := h4
      _ = c * (R * Dd) / M := by ring
  rw [lt_div_iff₀ hM] at h5
  linarith

theorem mainP :
    ∀ δ n : ℕ, ∃ C : ℕ, ∀ (k : Type) [Field k] (r : ℕ), r ≤ n →
      ∀ (a : Fin (n + 1) → Series k r), a 0 = 1 →
        (∀ i, i ≠ 0 → MvPowerSeries.constantCoeff (a i) = 0) →
        (∀ j : Fin r, ∃ i, a i = MvPowerSeries.X j) →
        hasDegree a δ →
        ∀ d m : ℕ, C * (d + 1) < m →
          ∀ f ∈ sections a d, (m : ℕ∞) ≤ f.order → f = 0 := by
  intro δ n
  refine ⟨2 * δ * n ^ (n + 1) + 1, ?_⟩
  intro k _ r hrn a ha0 _ hX hdeg d m hm f hf hord
  by_contra hf0
  have hdm : d < m := by
    have : d + 1 ≤ (2 * δ * n ^ (n + 1) + 1) * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    apply hf0
    ext e
    rw [Subsingleton.elim e 0, map_zero]
    apply MvPowerSeries.coeff_of_lt_order
    rw [map_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (show 0 < m by omega)) hord
  · -- the asymptotic argument
    have hs : 0 < (1 / (r : ℝ)) ^ r := by positivity
    have hc : 0 ≤ (δ : ℝ) / (r.factorial : ℝ) := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdeg.2 ((1 / (r : ℝ)) ^ r / 4) (by positivity)
    set j := N + 1 with hjdef
    have hj : 1 ≤ j := by omega
    have hk := key (by omega) a ha0 hX hdeg.1 hdm hf hf0 hord j hj
    set T := r * j * d + r * j * (m - d) with hTdef
    set T' := r * j * (m - d) with hT'def
    have hTeq : T = r * j * m := by
      rw [hTdef, ← Nat.mul_add, Nat.add_sub_cancel' hdm.le]
    have hT'ge : N ≤ T' := by
      have : j ≤ T' := by
        rw [hT'def]
        calc j = 1 * j * 1 := by ring
          _ ≤ r * j * (m - d) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (by omega)
      omega
    have hTge : N ≤ T := le_trans hT'ge (by omega)
    have hu := hN T hTge
    have hv := hN T' hT'ge
    rw [Real.dist_eq] at hu hv
    -- real versions
    set A : ℝ := (Module.finrank k (sections a T) : ℝ) with hA
    set B : ℝ := (Module.finrank k (sections a T') : ℝ) with hB
    have hkR : B + ((j : ℝ) * m) ^ r ≤ A := by
      have := (Nat.cast_le (α := ℝ)).mpr hk
      push_cast at this
      linarith
    have hR : (0 : ℝ) < r := by exact_mod_cast hr
    have hJ : (0 : ℝ) < j := by exact_mod_cast hj
    have hMd : (0 : ℝ) < (m : ℝ) - d := by
      have : (d : ℝ) < m := by exact_mod_cast hdm
      linarith
    have hM : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hTR : (T : ℝ) = r * j * m := by rw [hTeq]; push_cast; ring
    have hT'R : (T' : ℝ) = r * j * ((m : ℝ) - d) := by
      rw [hT'def]; push_cast [Nat.cast_sub hdm.le]; ring
    rw [hTR] at hu
    rw [hT'R] at hv
    set q : ℝ := (((m : ℝ) - d) / m) ^ r with hqdef
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      rw [div_le_one hM]
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    have hBern : 1 - (r : ℝ) * d / m ≤ q := by
      have h := one_add_mul_le_pow (a := -((d : ℝ) / m)) (by
        have : (d : ℝ) / m ≤ 1 := by
          rw [div_le_one hM]; exact_mod_cast hdm.le
        have : (0 : ℝ) ≤ (d : ℝ) / m := by positivity
        linarith) r
      have hm0 : (m : ℝ) ≠ 0 := hM.ne'
      have e1 : 1 + -((d : ℝ) / m) = ((m : ℝ) - d) / m := by
        rw [eq_div_iff hm0, add_mul, neg_mul, div_mul_cancel₀ _ hm0, one_mul]
        ring
      rw [e1] at h
      have e2 : (1 : ℝ) + (r : ℝ) * -((d : ℝ) / m) = 1 - (r : ℝ) * d / m := by ring
      rw [e2] at h
      exact h
    have huv : B / ((r : ℝ) * j * ((m : ℝ) - d)) ^ r * q + (1 / (r : ℝ)) ^ r ≤
        A / ((r : ℝ) * j * m) ^ r := by
      have e1 : B / ((r : ℝ) * j * ((m : ℝ) - d)) ^ r * q = B / ((r : ℝ) * j * m) ^ r := by
        have hrj : (r : ℝ) * j ≠ 0 := (mul_pos hR hJ).ne'
        have hPQ : ((m : ℝ) - d) / m = ((r : ℝ) * j * ((m : ℝ) - d)) / ((r : ℝ) * j * m) := by
          rw [mul_div_mul_left _ _ hrj]
        have hP : ((r : ℝ) * j * ((m : ℝ) - d)) ^ r ≠ 0 :=
          pow_ne_zero _ (mul_pos (mul_pos hR hJ) hMd).ne'
        rw [hqdef, hPQ, div_pow, div_mul_div_comm,
          mul_comm (((r : ℝ) * j * ((m : ℝ) - d)) ^ r) (((r : ℝ) * j * m) ^ r),
          mul_div_mul_right _ _ hP]
      have e2 : (1 / (r : ℝ)) ^ r = ((j : ℝ) * m) ^ r / ((r : ℝ) * j * m) ^ r := by
        rw [div_pow, one_pow]
        field_simp <;> ring
      rw [e1, e2, ← add_div]
      exact div_le_div_of_nonneg_right hkR (by positivity)
    have hcore := real_core hu hv huv hq0 hq1 hBern rfl hs hM hc
    -- unfold s and c
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hRn : (r : ℝ) ^ (r + 1) ≤ (n : ℝ) ^ (n + 1) := by
      have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      calc (r : ℝ) ^ (r + 1) ≤ (n : ℝ) ^ (r + 1) := pow_le_pow_left₀ hR.le hrn' _
        _ ≤ (n : ℝ) ^ (n + 1) := pow_le_pow_right₀ hn1 (by omega)
    have hmR : ((2 * δ * n ^ (n + 1) + 1 : ℕ) : ℝ) * ((d : ℝ) + 1) < m := by
      exact_mod_cast hm
    push_cast at hmR
    -- from hcore: s * m < 2 c r d, i.e. m < 2 δ r^(r+1) d / r!
    have hrr : (0 : ℝ) < (r : ℝ) ^ r := by positivity
    have hf' : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    have hc1 : (m : ℝ) < 2 * ((δ : ℝ) / r.factorial) * ((r : ℝ) * d) * (r : ℝ) ^ r := by
      have := hcore
      rw [div_pow, one_pow, one_div, inv_mul_lt_iff₀ hrr] at this
      linarith
    have hcore2 : (m : ℝ) * (r.factorial : ℝ) < 2 * δ * (r : ℝ) ^ (r + 1) * d := by
      have h6 := mul_lt_mul_of_pos_right hc1 hf'
      have e3 : 2 * ((δ : ℝ) / r.factorial) * ((r : ℝ) * d) * (r : ℝ) ^ r * r.factorial =
          2 * δ * (r : ℝ) ^ (r + 1) * d := by
        rw [pow_succ]
        field_simp <;> ring
      linarith
    have hδ : (0 : ℝ) ≤ δ := by positivity
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have h3 : (m : ℝ) ≤ (m : ℝ) * (r.factorial : ℝ) := by nlinarith
    have h4 : 2 * (δ : ℝ) * (r : ℝ) ^ (r + 1) * d ≤ 2 * δ * (n : ℝ) ^ (n + 1) * d := by
      have := mul_le_mul_of_nonneg_left hRn (by positivity : (0 : ℝ) ≤ 2 * δ)
      nlinarith
    have h7 : (2 * (δ : ℝ) * (n : ℝ) ^ (n + 1) + 1) * ((d : ℝ) + 1) =
        2 * δ * (n : ℝ) ^ (n + 1) * d + (2 * δ * (n : ℝ) ^ (n + 1) + d + 1) := by ring
    have h8 : 0 ≤ 2 * (δ : ℝ) * (n : ℝ) ^ (n + 1) := by positivity
    linarith [hmR, h7, h8, hd0, h3, hcore2, h4]

end

end P244
end OMA.S_mo_337274

theorem OMA.solution : type_of% @OMA.S_mo_337274.main := @OMA.S_mo_337274.P244.mainP
