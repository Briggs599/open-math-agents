import OMAStatements.S_mo_321330
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Group.Ultra

noncomputable section

namespace P321330
open OMA.S_mo_321330 Filter Topology

/-! ## Real-valued cofinite lemmas -/

theorem tz_fin {ι : Type*} {u : ι → ℝ} (h : Tendsto u cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ u i}.Finite := by
  have := (Metric.tendsto_nhds.1 h) ε hε
  rw [Filter.eventually_cofinite] at this
  refine this.subset fun i hi => ?_
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt] at hi ⊢
  exact hi.trans (le_abs_self _)

theorem tz_of_fin {ι : Type*} {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (h : ∀ ε > 0, {i | ε ≤ u i}.Finite) : Tendsto u cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  rw [Filter.eventually_cofinite]
  refine (h ε hε).subset fun i hi => ?_
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt, abs_of_nonneg (hu i)] at hi ⊢
  exact hi

theorem tz_bdd {ι : Type*} {u : ι → ℝ} (h : Tendsto u cofinite (𝓝 0)) :
    ∃ M, 0 ≤ M ∧ ∀ i, u i ≤ M := by
  obtain ⟨M, hM⟩ := h.bddAbove_range_of_cofinite
  exact ⟨max M 0, le_max_right _ _, fun i => (hM ⟨i, rfl⟩).trans (le_max_left _ _)⟩

theorem tz_squeeze {ι : Type*} {u v : ι → ℝ} (h0 : ∀ i, 0 ≤ u i) (h : ∀ i, u i ≤ v i)
    (hv : Tendsto v cofinite (𝓝 0)) : Tendsto u cofinite (𝓝 0) :=
  squeeze_zero h0 h hv

theorem tz_prod {ι κ : Type*} {a : ι → ℝ} {c : κ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (hc0 : ∀ j, 0 ≤ c j)
    (ha : Tendsto a cofinite (𝓝 0)) (hc : Tendsto c cofinite (𝓝 0)) :
    Tendsto (fun p : ι × κ => a p.1 * c p.2) cofinite (𝓝 0) := by
  obtain ⟨A, hA0, hA⟩ := tz_bdd ha
  obtain ⟨C, hC0, hC⟩ := tz_bdd hc
  refine tz_of_fin (fun p => mul_nonneg (ha0 _) (hc0 _)) fun ε hε => ?_
  have e1 : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have e2 : 0 < ε / (A + 1) := div_pos hε (by linarith)
  refine ((tz_fin ha e1).prod (tz_fin hc e2)).subset ?_
  rintro ⟨i, j⟩ hij
  simp only [Set.mem_setOf_eq, Set.mem_prod] at hij ⊢
  constructor
  · by_contra h
    push_neg at h
    have h3 : a i * c j ≤ ε / (C + 1) * C := mul_le_mul h.le (hC j) (hc0 j) e1.le
    have h4 : ε / (C + 1) * C < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · by_contra h
    push_neg at h
    have h3 : a i * c j ≤ A * (ε / (A + 1)) := mul_le_mul (hA i) h.le (hc0 j) hA0
    have h4 : A * (ε / (A + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- shear version: `(α, β) ↦ a α * c (β - α)` -/
theorem tz_shear {G : Type*} [AddCommGroup G] {a c : G → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hc0 : ∀ j, 0 ≤ c j) (ha : Tendsto a cofinite (𝓝 0)) (hc : Tendsto c cofinite (𝓝 0)) :
    Tendsto (fun p : G × G => a p.1 * c (p.2 - p.1)) cofinite (𝓝 0) := by
  have hinj : Function.Injective (fun p : G × G => (p.1, p.2 - p.1)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext h.1 ?_
    have := h.2
    rw [h.1] at this
    exact sub_left_injective this
  exact (tz_prod ha0 hc0 ha hc).comp hinj.tendsto_cofinite

/-! ## Weights -/

variable {K : Type*} [NontriviallyNormedField K] {n : ℕ} {s : ℝ}

theorem w_pos (hs : 1 ≤ s) (α : Fin n → ℤ) : 0 < laurentWeight s α :=
  pow_pos (by linarith) _

theorem w_one (hs : 1 ≤ s) (α : Fin n → ℤ) : 1 ≤ laurentWeight s α :=
  one_le_pow₀ hs

theorem w_add (hs : 1 ≤ s) (α β : Fin n → ℤ) :
    laurentWeight s (α + β) ≤ laurentWeight s α * laurentWeight s β := by
  unfold laurentWeight
  rw [← pow_add, ← Finset.sum_add_distrib]
  exact pow_le_pow_right₀ hs (Finset.sum_le_sum fun i _ => by
    simpa using Int.natAbs_add_le (α i) (β i))

theorem w_sub (hs : 1 ≤ s) (γ α : Fin n → ℤ) :
    laurentWeight s γ ≤ laurentWeight s α * laurentWeight s (γ - α) := by
  have h := w_add hs α (γ - α)
  have e : α + (γ - α) = γ := by abel
  rwa [e] at h

theorem w_zero : laurentWeight s (0 : Fin n → ℤ) = 1 := by
  simp [laurentWeight]

theorem w_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (α : Fin n → ℤ) :
    laurentWeight s α ≤ laurentWeight t α :=
  pow_le_pow_left₀ (by linarith) hst _

/-! ## Coefficient predicates -/

def TZ (s : ℝ) (c : (Fin n → ℤ) → K) : Prop :=
  Tendsto (fun α => ‖c α‖ * laurentWeight s α) cofinite (𝓝 0)

theorem tz_abs {c : (Fin n → ℤ) → K} :
    TZ s c ↔ Tendsto (fun α => ‖c α‖ * |laurentWeight s α|) cofinite (𝓝 0) := by
  unfold TZ
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simp only [Function.comp_def, abs_mul, abs_norm]

theorem tz_le {c d : (Fin n → ℤ) → K} (hd : TZ s d) (C : ℝ)
    (h : ∀ α, ‖c α‖ ≤ C * ‖d α‖) : TZ s c := by
  rw [tz_abs] at hd ⊢
  have := hd.const_mul C
  rw [mul_zero] at this
  refine tz_squeeze (fun α => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (fun α => ?_) this
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h α) (abs_nonneg _)

theorem tz_zero : TZ s (0 : (Fin n → ℤ) → K) := by
  unfold TZ
  simp only [Pi.zero_apply, norm_zero, zero_mul]
  exact tendsto_const_nhds

theorem tz_add {c d : (Fin n → ℤ) → K} (hc : TZ s c) (hd : TZ s d) : TZ s (c + d) := by
  rw [tz_abs] at hc hd ⊢
  have := hc.add hd
  rw [add_zero] at this
  refine tz_squeeze (fun α => mul_nonneg (norm_nonneg _) (abs_nonneg _)) (fun α => ?_) this
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (abs_nonneg _)

theorem pext {f g : PolyannulusSeries K n s} (h : ∀ α, f.coeff α = g.coeff α) : f = g := by
  cases f
  cases g
  congr
  funext α
  exact h α

theorem coeff_inj : Function.Injective
    (PolyannulusSeries.coeff : PolyannulusSeries K n s → (Fin n → ℤ) → K) :=
  fun f g h => pext (congrFun h)

instance : Zero (PolyannulusSeries K n s) := ⟨⟨0, tz_zero⟩⟩
instance : Add (PolyannulusSeries K n s) := ⟨fun f g => ⟨f.coeff + g.coeff, tz_add f.2 g.2⟩⟩
instance : SMul K (PolyannulusSeries K n s) :=
  ⟨fun c f => ⟨c • f.coeff, tz_le f.2 ‖c‖ fun α => by simp [norm_mul]⟩⟩
instance : Neg (PolyannulusSeries K n s) :=
  ⟨fun f => ⟨-f.coeff, tz_le f.2 1 fun α => by simp⟩⟩
instance : Sub (PolyannulusSeries K n s) :=
  ⟨fun f g => ⟨f.coeff - g.coeff, by rw [sub_eq_add_neg]; exact tz_add f.2 (-g).2⟩⟩
instance : SMul ℕ (PolyannulusSeries K n s) :=
  ⟨fun m f => ⟨m • f.coeff, tz_le f.2 ‖(m : K)‖ fun α => by simp [nsmul_eq_mul, norm_mul]⟩⟩
instance : SMul ℤ (PolyannulusSeries K n s) :=
  ⟨fun m f => ⟨m • f.coeff, tz_le f.2 ‖(m : K)‖ fun α => by simp [zsmul_eq_mul, norm_mul]⟩⟩

instance : AddCommGroup (PolyannulusSeries K n s) :=
  coeff_inj.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

def coeffHom : PolyannulusSeries K n s →+ ((Fin n → ℤ) → K) :=
  AddMonoidHom.mk' PolyannulusSeries.coeff fun _ _ => rfl

instance : Module K (PolyannulusSeries K n s) :=
  coeff_inj.module K coeffHom fun _ _ => rfl

/-! ## Gauss norm -/

section G

theorem le_gn (hs : 1 ≤ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) :
    ‖f.coeff α‖ * laurentWeight s α ≤ gaussNorm f :=
  le_ciSup f.2.bddAbove_range_of_cofinite α

theorem gn_le (hs : 1 ≤ s) (f : PolyannulusSeries K n s) {C : ℝ}
    (h : ∀ α, ‖f.coeff α‖ * laurentWeight s α ≤ C) : gaussNorm f ≤ C :=
  ciSup_le h

theorem gn_nonneg (hs : 1 ≤ s) (f : PolyannulusSeries K n s) : 0 ≤ gaussNorm f :=
  (mul_nonneg (norm_nonneg _) (w_pos hs 0).le).trans (le_gn hs f 0)

theorem coeff_le (hs : 1 ≤ s) (f : PolyannulusSeries K n s) (α : Fin n → ℤ) : ‖f.coeff α‖ ≤ gaussNorm f :=
  (le_mul_of_one_le_right (norm_nonneg _) (w_one hs α)).trans (le_gn hs f α)

def gN (hs : 1 ≤ s) : AddGroupNorm (PolyannulusSeries K n s) where
  toFun := gaussNorm
  map_zero' := le_antisymm (gn_le hs _ fun α => by
    show ‖(0 : K)‖ * _ ≤ 0
    simp) (gn_nonneg hs _)
  add_le' f g := gn_le hs _ fun α => by
    show ‖f.coeff α + g.coeff α‖ * _ ≤ _
    calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α
        ≤ (‖f.coeff α‖ + ‖g.coeff α‖) * laurentWeight s α :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (w_pos hs α).le
      _ = ‖f.coeff α‖ * laurentWeight s α + ‖g.coeff α‖ * laurentWeight s α := add_mul _ _ _
      _ ≤ gaussNorm f + gaussNorm g := add_le_add (le_gn hs f α) (le_gn hs g α)
  neg' f := by
    show (⨆ α, ‖-(f.coeff α)‖ * laurentWeight s α) = ⨆ α, ‖f.coeff α‖ * laurentWeight s α
    simp only [norm_neg]
  eq_zero_of_map_eq_zero' f h := pext fun α => by
    have h1 := le_gn hs f α
    have h0 : gaussNorm f = 0 := h
    rw [h0] at h1
    have h2 : ‖f.coeff α‖ * laurentWeight s α = 0 :=
      le_antisymm h1 (mul_nonneg (norm_nonneg _) (w_pos hs α).le)
    exact norm_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (w_pos hs α).ne')

end G

/-! ## Convolution -/

theorem summ_of {ι E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] [CompleteSpace E]
    {F : ι → E} (h : Tendsto (fun i => ‖F i‖) cofinite (𝓝 0)) : Summable F :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_zero_iff_norm_tendsto_zero.2 h)

def mon (α : Fin n → ℤ) : PolyannulusSeries K n s :=
  ⟨fun β => if β = α then 1 else 0, by
    refine tendsto_const_nhds.congr' (Filter.eventually_cofinite.2
      ((Set.finite_singleton α).subset fun β hβ => ?_))
    by_contra h
    exact hβ (by simp [show β ≠ α from h])⟩

theorem mon_coeff (α β : Fin n → ℤ) : (mon α : PolyannulusSeries K n s).coeff β =
    if β = α then 1 else 0 := rfl

section Conv
variable [IsUltrametricDist K] [CompleteSpace K]

theorem conv_summ (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    Summable fun α => f.coeff α * g.coeff (γ - α) := by
  refine summ_of ?_
  have := f.2.mul_const (gaussNorm g)
  rw [zero_mul] at this
  refine tz_squeeze (fun α => norm_nonneg _) (fun α => ?_) this
  rw [norm_mul]
  exact mul_le_mul ((le_mul_of_one_le_right (norm_nonneg _) (w_one hs α))) (coeff_le hs g _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (w_pos hs α).le)

theorem conv_bound (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ α, ‖f.coeff α‖ * laurentWeight s α * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) ≤ C) :
    ‖∑' α, f.coeff α * g.coeff (γ - α)‖ * laurentWeight s γ ≤ C := by
  rw [← le_div_iff₀ (w_pos hs γ)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hC (w_pos hs γ).le)
    fun α => ?_
  rw [norm_mul, le_div_iff₀ (w_pos hs γ)]
  calc ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * laurentWeight s γ
      ≤ ‖f.coeff α‖ * ‖g.coeff (γ - α)‖ * (laurentWeight s α * laurentWeight s (γ - α)) :=
        mul_le_mul_of_nonneg_left (w_sub hs γ α) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖f.coeff α‖ * laurentWeight s α * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α)) := by ring
    _ ≤ C := h α

theorem tz_conv (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    TZ s (fun γ => ∑' α, f.coeff α * g.coeff (γ - α)) := by
  have T := tz_shear (fun α => mul_nonneg (norm_nonneg (f.coeff α)) (w_pos hs α).le)
    (fun α => mul_nonneg (norm_nonneg (g.coeff α)) (w_pos hs α).le) f.2 g.2
  refine tz_of_fin (fun γ => mul_nonneg (norm_nonneg _) (w_pos hs γ).le) fun ε hε => ?_
  refine ((tz_fin T (half_pos hε)).image Prod.snd).subset fun γ hγ => ?_
  simp only [Set.mem_setOf_eq] at hγ
  by_contra hn
  have hb : ∀ α, ‖f.coeff α‖ * laurentWeight s α * (‖g.coeff (γ - α)‖ * laurentWeight s (γ - α))
      ≤ ε / 2 := by
    intro α
    by_contra h'
    push_neg at h'
    exact hn ⟨(α, γ), le_of_lt h', rfl⟩
  have := conv_bound hs f g γ (ε / 2) (by linarith) hb
  linarith

def pmul (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) : PolyannulusSeries K n s :=
  ⟨fun γ => ∑' α, f.coeff α * g.coeff (γ - α), tz_conv hs f g⟩

theorem pmul_coeff (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) (γ : Fin n → ℤ) :
    (pmul hs f g).coeff γ = ∑' α, f.coeff α * g.coeff (γ - α) := rfl

theorem pmul_comm (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) : pmul hs f g = pmul hs g f := pext fun γ => by
  rw [pmul_coeff, pmul_coeff, ← (Equiv.subLeft γ).tsum_eq (fun α => g.coeff α * f.coeff (γ - α))]
  congr 1
  funext α
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  ring

theorem pmul_add (hs : 1 ≤ s) (f g h : PolyannulusSeries K n s) :
    pmul hs f (g + h) = pmul hs f g + pmul hs f h := pext fun γ => by
  show ∑' α, f.coeff α * (g.coeff (γ - α) + h.coeff (γ - α)) =
    (∑' α, f.coeff α * g.coeff (γ - α)) + ∑' α, f.coeff α * h.coeff (γ - α)
  simp only [mul_add]
  exact ((conv_summ hs f g γ).hasSum.add (conv_summ hs f h γ).hasSum).tsum_eq

theorem add_pmul (hs : 1 ≤ s) (f g h : PolyannulusSeries K n s) :
    pmul hs (f + g) h = pmul hs f h + pmul hs g h := by
  rw [pmul_comm, pmul_add, pmul_comm hs h, pmul_comm hs h]

theorem one_pmul (hs : 1 ≤ s) (g : PolyannulusSeries K n s) : pmul hs (mon 0) g = g := pext fun γ => by
  rw [pmul_coeff, tsum_eq_single 0 (fun α h => by rw [mon_coeff, if_neg h, zero_mul])]
  rw [mon_coeff, if_pos rfl, one_mul, sub_zero]

theorem pmul_one (hs : 1 ≤ s) (g : PolyannulusSeries K n s) : pmul hs g (mon 0) = g := by
  rw [pmul_comm, one_pmul]

theorem zero_pmul (hs : 1 ≤ s) (g : PolyannulusSeries K n s) : pmul hs 0 g = 0 := pext fun γ => by
  show ∑' α, (0 : K) * g.coeff (γ - α) = 0
  simp

theorem pmul_zero (hs : 1 ≤ s) (g : PolyannulusSeries K n s) : pmul hs g 0 = 0 := by
  rw [pmul_comm, zero_pmul]

theorem pmul_assoc (hs : 1 ≤ s) (f g h : PolyannulusSeries K n s) :
    pmul hs (pmul hs f g) h = pmul hs f (pmul hs g h) := pext fun γ => by
  simp only [pmul_coeff]
  have hS : Summable (Function.uncurry fun (α β : Fin n → ℤ) =>
      f.coeff α * g.coeff (β - α) * h.coeff (γ - β)) := by
    refine summ_of ?_
    have T := tz_shear (fun α => mul_nonneg (norm_nonneg (f.coeff α)) (w_pos hs α).le)
      (fun α => mul_nonneg (norm_nonneg (g.coeff α)) (w_pos hs α).le) f.2 g.2
    have T2 := T.mul_const (gaussNorm h)
    rw [zero_mul] at T2
    refine tz_squeeze (fun p => norm_nonneg _) (fun p => ?_) T2
    show ‖f.coeff p.1 * g.coeff (p.2 - p.1) * h.coeff (γ - p.2)‖ ≤ _
    rw [norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (le_mul_of_one_le_right (norm_nonneg _) (w_one hs _))
      (le_mul_of_one_le_right (norm_nonneg _) (w_one hs _)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (w_pos hs _).le)) (coeff_le hs h _) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (w_pos hs _).le)
        (mul_nonneg (norm_nonneg _) (w_pos hs _).le))
  calc ∑' β, (∑' α, f.coeff α * g.coeff (β - α)) * h.coeff (γ - β)
      = ∑' β, ∑' α, f.coeff α * g.coeff (β - α) * h.coeff (γ - β) := by
        congr 1
        funext β
        exact tsum_mul_right.symm
    _ = ∑' α, ∑' β, f.coeff α * g.coeff (β - α) * h.coeff (γ - β) := hS.tsum_comm
    _ = ∑' α, f.coeff α * ∑' β, g.coeff (β - α) * h.coeff (γ - β) := by
        congr 1
        funext α
        rw [← tsum_mul_left]
        congr 1
        funext β
        ring
    _ = ∑' α, f.coeff α * ∑' δ, g.coeff δ * h.coeff (γ - α - δ) := by
        congr 1
        funext α
        congr 1
        rw [← (Equiv.addLeft α).tsum_eq (fun β => g.coeff (β - α) * h.coeff (γ - β))]
        congr 1
        funext δ
        simp only [Equiv.coe_addLeft, add_sub_cancel_left, sub_add_eq_sub_sub]

theorem smul_pmul (hs : 1 ≤ s) (c : K) (f g : PolyannulusSeries K n s) :
    pmul hs (c • f) g = c • pmul hs f g := pext fun γ => by
  show ∑' α, c * f.coeff α * g.coeff (γ - α) = c * ∑' α, f.coeff α * g.coeff (γ - α)
  rw [← tsum_mul_left]
  congr 1
  funext α
  ring

theorem pmul_smul (hs : 1 ≤ s) (c : K) (f g : PolyannulusSeries K n s) :
    pmul hs f (c • g) = c • pmul hs f g := by
  rw [pmul_comm, smul_pmul, pmul_comm]

theorem mon_mul (hs : 1 ≤ s) (α β : Fin n → ℤ) :
    pmul hs (mon α) (mon β) = (mon (α + β) : PolyannulusSeries K n s) := pext fun γ => by
  rw [pmul_coeff, tsum_eq_single α (fun δ hδ => by rw [mon_coeff, if_neg hδ, zero_mul])]
  rw [mon_coeff, mon_coeff, mon_coeff, if_pos rfl, one_mul]
  by_cases h : γ = α + β
  · rw [if_pos h, if_pos (by rw [h]; abel)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; abel))]

abbrev ringOf (hs : 1 ≤ s) : CommRing (PolyannulusSeries K n s) :=
  { (inferInstance : AddCommGroup (PolyannulusSeries K n s)) with
    mul := pmul hs
    one := mon 0
    mul_assoc := pmul_assoc hs
    one_mul := one_pmul hs
    mul_one := pmul_one hs
    zero_mul := zero_pmul hs
    mul_zero := pmul_zero hs
    left_distrib := pmul_add hs
    right_distrib := add_pmul hs
    mul_comm := pmul_comm hs }

abbrev algOf (hs : 1 ≤ s) : @Algebra K (PolyannulusSeries K n s) _ (ringOf (K := K) (n := n) hs).toSemiring :=
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  @Algebra.ofModule K (PolyannulusSeries K n s) _ (ringOf (K := K) (n := n) hs).toSemiring
    (inferInstanceAs (Module K (PolyannulusSeries K n s)))
    (fun c f g => smul_pmul hs c f g) (fun c f g => pmul_smul hs c f g)

theorem gn_mul (hs : 1 ≤ s) (f g : PolyannulusSeries K n s) :
    gaussNorm (pmul hs f g) ≤ gaussNorm f * gaussNorm g :=
  gn_le hs _ fun γ => conv_bound hs f g γ _ (mul_nonneg (gn_nonneg hs f) (gn_nonneg hs g))
    fun α => mul_le_mul (le_gn hs f α) (le_gn hs g _)
      (mul_nonneg (norm_nonneg _) (w_pos hs _).le) (gn_nonneg hs f)

abbrev ncrOf (hs : 1 ≤ s) : NormedCommRing (PolyannulusSeries K n s) :=
  { (gN hs).toNormedAddCommGroup, ringOf hs with
    norm_mul_le := fun f g => gn_mul hs f g }

abbrev nalgOf (hs : 1 ≤ s) : @NormedAlgebra K (PolyannulusSeries K n s) _
    (ncrOf (K := K) (n := n) hs).toSeminormedCommRing.toSeminormedRing :=
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  { algOf hs with
    norm_smul_le := fun c f => gn_le hs _ fun α => by
      show ‖c * f.coeff α‖ * _ ≤ _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_gn hs f α) (norm_nonneg c) }

theorem ultra (hs : 1 ≤ s) : @IsUltrametricDist (PolyannulusSeries K n s) (ncrOf (K := K) (n := n) hs).toDist := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g =>
    gn_le hs _ fun α => ?_
  show ‖f.coeff α + g.coeff α‖ * _ ≤ max (gaussNorm f) (gaussNorm g)
  calc ‖f.coeff α + g.coeff α‖ * laurentWeight s α
      ≤ max ‖f.coeff α‖ ‖g.coeff α‖ * laurentWeight s α :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (w_pos hs α).le
    _ = max (‖f.coeff α‖ * laurentWeight s α) (‖g.coeff α‖ * laurentWeight s α) :=
        max_mul_of_nonneg _ _ (w_pos hs α).le
    _ ≤ max (gaussNorm f) (gaussNorm g) := max_le_max (le_gn hs f α) (le_gn hs g α)

theorem compl (hs : 1 ≤ s) : @CompleteSpace (PolyannulusSeries K n s) (ncrOf (K := K) (n := n) hs).toUniformSpace := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hd : ∀ f g : PolyannulusSeries K n s, dist f g = gaussNorm (f - g) := fun f g => dist_eq_norm f g
  have hc : ∀ α, CauchySeq fun j => (u j).coeff α := by
    intro α
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu ε hε
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj
    rw [hd] at h1
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (coeff_le hs (u j - u N) α) h1
  choose c hcl using fun α => cauchySeq_tendsto_of_complete (hc α)
  have key : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ α,
      ‖(u j).coeff α - c α‖ * laurentWeight s α ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun j hj α => ?_⟩
    have ht : Tendsto (fun l => ‖(u j).coeff α - (u l).coeff α‖ * laurentWeight s α) atTop
        (𝓝 (‖(u j).coeff α - c α‖ * laurentWeight s α)) :=
      ((tendsto_const_nhds.sub (hcl α)).norm).mul_const _
    refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun l hl => ?_⟩)
    have h1 := hN j hj l hl
    rw [hd] at h1
    exact (le_gn hs (u j - u l) α).trans h1.le
  have hT : TZ s c := by
    refine tz_of_fin (fun α => mul_nonneg (norm_nonneg _) (w_pos hs α).le) fun ε hε => ?_
    obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
    refine (tz_fin (u N).2 (half_pos hε)).subset fun α hα => ?_
    simp only [Set.mem_setOf_eq] at hα ⊢
    have h1 := hN N le_rfl α
    have h2 : ‖c α‖ ≤ ‖(u N).coeff α‖ + ‖(u N).coeff α - c α‖ := by
      have := norm_sub_le ((u N).coeff α) ((u N).coeff α - c α)
      rwa [sub_sub_cancel] at this
    have h3 := mul_le_mul_of_nonneg_right h2 (w_pos hs α).le
    rw [add_mul] at h3
    linarith
  refine ⟨⟨c, hT⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := key (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj => ?_⟩
  rw [hd]
  exact lt_of_le_of_lt (gn_le hs _ fun α => hN j hj α) (half_lt_self hε)

def monH (hs : 1 ≤ s) : letI : CommRing (PolyannulusSeries K n s) := ringOf hs
    Multiplicative (Fin n → ℤ) →* PolyannulusSeries K n s :=
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  { toFun := fun x => mon x.toAdd
    map_one' := rfl
    map_mul' := fun x y => (mon_mul hs x.toAdd y.toAdd).symm }

def iota (hs : 1 ≤ s) : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs
    TorusCoordRing K n →ₐ[K] PolyannulusSeries K n s :=
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  letI : Algebra K (PolyannulusSeries K n s) := algOf hs
  AddMonoidAlgebra.lift K (PolyannulusSeries K n s) (Fin n → ℤ) (monH hs)

theorem iota_single (hs : 1 ≤ s) (α : Fin n → ℤ) (a : K) (β : Fin n → ℤ) :
    (iota hs (AddMonoidAlgebra.single α a)).coeff β = if β = α then a else 0 := by
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  letI : Algebra K (PolyannulusSeries K n s) := algOf hs
  show (AddMonoidAlgebra.lift K (PolyannulusSeries K n s) (Fin n → ℤ) (monH hs)
    (AddMonoidAlgebra.single α a)).coeff β = _
  rw [AddMonoidAlgebra.lift_single]
  show a * (if β = α then 1 else 0) = _
  split_ifs <;> simp

theorem iota_mon (hs : 1 ≤ s) (α : Fin n → ℤ) : iota hs (AddMonoidAlgebra.single α (1 : K)) = mon α :=
  pext fun β => (iota_single hs α 1 β).trans rfl

theorem gn_mon (hs : 1 ≤ s) (α : Fin n → ℤ) : gaussNorm (mon α : PolyannulusSeries K n s) =
    laurentWeight s α := by
  refine le_antisymm (gn_le hs _ fun β => ?_) ?_
  · rw [mon_coeff]
    split_ifs with h
    · subst h
      simp
    · simp [(w_pos hs α).le]
  · have := le_gn hs (mon α : PolyannulusSeries K n s) α
    rw [mon_coeff, if_pos rfl, norm_one, one_mul] at this
    exact this

end Conv

/-! ## Restriction maps -/

section Res
variable [IsUltrametricDist K] [CompleteSpace K] {t : ℝ}

def resF (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ t) (f : PolyannulusSeries K n t) : PolyannulusSeries K n s :=
  ⟨f.coeff, tz_squeeze (fun α => mul_nonneg (norm_nonneg _) (w_pos hs α).le)
    (fun α => mul_le_mul_of_nonneg_left (w_mono hs hst α) (norm_nonneg _)) f.2⟩

def resA (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ t) : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : CommRing (PolyannulusSeries K n t) := ringOf ht
    letI : Algebra K (PolyannulusSeries K n s) := algOf hs; letI : Algebra K (PolyannulusSeries K n t) := algOf ht
    PolyannulusSeries K n t →ₐ[K] PolyannulusSeries K n s :=
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  letI : CommRing (PolyannulusSeries K n t) := ringOf ht
  letI : Algebra K (PolyannulusSeries K n s) := algOf hs
  letI : Algebra K (PolyannulusSeries K n t) := algOf ht
  { toFun := resF hs ht hst
    map_one' := pext fun _ => rfl
    map_mul' := fun _ _ => pext fun _ => rfl
    map_zero' := pext fun _ => rfl
    map_add' := fun _ _ => pext fun _ => rfl
    commutes' := fun _ => pext fun _ => rfl }

theorem res_cont (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : s ≤ t) : @Continuous _ _ (ncrOf (K := K) (n := n) ht).toUniformSpace.toTopologicalSpace
    (ncrOf (K := K) (n := n) hs).toUniformSpace.toTopologicalSpace (resA hs ht hst) := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  letI : NormedCommRing (PolyannulusSeries K n t) := ncrOf ht
  refine AddMonoidHomClass.continuous_of_bound (resA hs ht hst) 1 fun f => ?_
  rw [one_mul]
  exact gn_le hs _ fun α => (mul_le_mul_of_nonneg_left (w_mono hs hst α) (norm_nonneg _)).trans
    (le_gn ht f α)

end Res

theorem kext {B : Type*} [Semiring B] [Algebra K B] {φ₁ φ₂ : TorusCoordRing K n →ₐ[K] B}
    (h : ∀ m, φ₁ (AddMonoidAlgebra.single m (1 : K)) = φ₂ (AddMonoidAlgebra.single m (1 : K))) : φ₁ = φ₂ :=
  AddMonoidAlgebra.algHom_ext h (AlgHom.ext fun c =>
    ((φ₁.comp AddMonoidAlgebra.singleZeroAlgHom).commutes c).trans
      ((φ₂.comp AddMonoidAlgebra.singleZeroAlgHom).commutes c).symm)

theorem res_iota [IsUltrametricDist K] [CompleteSpace K] {t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hst : s ≤ t) (p : TorusCoordRing K n) : resA hs ht hst (iota ht p) = iota hs p := by
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  letI : CommRing (PolyannulusSeries K n t) := ringOf ht
  letI : Algebra K (PolyannulusSeries K n s) := algOf hs
  letI : Algebra K (PolyannulusSeries K n t) := algOf ht
  have : (resA hs ht hst).comp (iota (K := K) (n := n) ht) = iota (K := K) (n := n) hs :=
    kext (n := n) fun (m : Fin n → ℤ) => pext fun (β : Fin n → ℤ) => by
    show (iota ht (AddMonoidAlgebra.single m (1 : K))).coeff β = _
    rw [iota_single, iota_single]
  exact AlgHom.congr_fun this p

/-! ## Universal property -/

section Ext
variable [IsUltrametricDist K] [CompleteSpace K]
variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

def bφ (φ : TorusCoordRing K n →ₐ[K] B) (α : Fin n → ℤ) : B := φ (AddMonoidAlgebra.single α (1 : K))

theorem bφ_add (φ : TorusCoordRing K n →ₐ[K] B) (α β : Fin n → ℤ) :
    bφ φ (α + β) = bφ φ α * bφ φ β := by
  unfold bφ
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem bφ_zero (φ : TorusCoordRing K n →ₐ[K] B) : bφ φ 0 = 1 := by
  unfold bφ
  rw [← AddMonoidAlgebra.one_def, map_one]

theorem bφ_nsmul (φ : TorusCoordRing K n →ₐ[K] B) (α : Fin n → ℤ) (m : ℕ) :
    bφ φ (m • α) = bφ φ α ^ m := by
  unfold bφ
  rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]

def Φ0 (φ : TorusCoordRing K n →ₐ[K] B) (f : PolyannulusSeries K n s) : B :=
  ∑' α, f.coeff α • bφ φ α


theorem sumT (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (f : PolyannulusSeries K n s) : Summable fun α => f.coeff α • bφ φ α := by
  refine summ_of ?_
  have := f.2.const_mul C
  rw [mul_zero] at this
  refine tz_squeeze (fun α => norm_nonneg _) (fun α => ?_) this
  refine (norm_smul_le _ _).trans ?_
  calc ‖f.coeff α‖ * ‖bφ φ α‖ ≤ ‖f.coeff α‖ * (C * laurentWeight s α) :=
        mul_le_mul_of_nonneg_left (hb α) (norm_nonneg _)
    _ = C * (‖f.coeff α‖ * laurentWeight s α) := by ring

theorem Φ0_bound (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (f : PolyannulusSeries K n s) : ‖Φ0 φ f‖ ≤ C * gaussNorm f := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg hC (gn_nonneg hs f)) fun α => (norm_smul_le _ _).trans ?_
  calc ‖f.coeff α‖ * ‖bφ φ α‖ ≤ ‖f.coeff α‖ * (C * laurentWeight s α) :=
        mul_le_mul_of_nonneg_left (hb α) (norm_nonneg _)
    _ = C * (‖f.coeff α‖ * laurentWeight s α) := by ring
    _ ≤ C * gaussNorm f := mul_le_mul_of_nonneg_left (le_gn hs f α) hC

theorem Φ0_add (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (f g : PolyannulusSeries K n s) : Φ0 φ (f + g) = Φ0 φ f + Φ0 φ g := by
  show ∑' α, (f.coeff α + g.coeff α) • bφ φ α = _
  simp only [add_smul]
  exact ((sumT hs φ C hC hb f).hasSum.add (sumT hs φ C hC hb g).hasSum).tsum_eq

theorem Φ0_smul (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (c : K) (f : PolyannulusSeries K n s) : Φ0 φ (c • f) = c • Φ0 φ f := by
  show ∑' α, (c * f.coeff α) • bφ φ α = _
  simp only [mul_smul]
  exact ((sumT hs φ C hC hb f).hasSum.const_smul c).tsum_eq

theorem Φ0_mon (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (α : Fin n → ℤ) : Φ0 φ (mon α : PolyannulusSeries K n s) = bφ φ α := by
  show ∑' β, (if β = α then (1 : K) else 0) • bφ φ β = _
  rw [tsum_eq_single α (fun β h => by rw [if_neg h, zero_smul]), if_pos rfl, one_smul]

theorem Φ0_mul (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) (f g : PolyannulusSeries K n s) :
    Φ0 φ (pmul hs f g) = Φ0 φ f * Φ0 φ g := by
  have ha0 : ∀ α, 0 ≤ ‖f.coeff α‖ * laurentWeight s α :=
    fun α => mul_nonneg (norm_nonneg _) (w_pos hs α).le
  have hc0 : ∀ α, 0 ≤ ‖g.coeff α‖ * laurentWeight s α :=
    fun α => mul_nonneg (norm_nonneg _) (w_pos hs α).le
  have hprod : Summable fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
      (f.coeff p.1 • bφ φ p.1) * (g.coeff p.2 • bφ φ p.2) := by
    refine summ_of ?_
    have T := (tz_prod ha0 hc0 f.2 g.2).const_mul (C * C)
    rw [mul_zero] at T
    refine tz_squeeze (fun p => norm_nonneg _) (fun p => ?_) T
    refine (norm_mul_le _ _).trans ?_
    calc ‖f.coeff p.1 • bφ φ p.1‖ * ‖g.coeff p.2 • bφ φ p.2‖
        ≤ (‖f.coeff p.1‖ * (C * laurentWeight s p.1)) * (‖g.coeff p.2‖ * (C * laurentWeight s p.2)) :=
          mul_le_mul ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
            ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg hC (w_pos hs _).le))
      _ = C * C * (‖f.coeff p.1‖ * laurentWeight s p.1 * (‖g.coeff p.2‖ * laurentWeight s p.2)) :=
          by ring
  have hH : Summable (Function.uncurry fun (α γ : Fin n → ℤ) =>
      (f.coeff α * g.coeff (γ - α)) • bφ φ γ) := by
    refine summ_of ?_
    have T := (tz_shear ha0 hc0 f.2 g.2).const_mul C
    rw [mul_zero] at T
    refine tz_squeeze (fun p => norm_nonneg _) (fun p => ?_) T
    show ‖(f.coeff p.1 * g.coeff (p.2 - p.1)) • bφ φ p.2‖ ≤ _
    refine (norm_smul_le _ _).trans ?_
    rw [norm_mul]
    calc ‖f.coeff p.1‖ * ‖g.coeff (p.2 - p.1)‖ * ‖bφ φ p.2‖
        ≤ ‖f.coeff p.1‖ * ‖g.coeff (p.2 - p.1)‖ * (C * (laurentWeight s p.1 *
            laurentWeight s (p.2 - p.1))) :=
          mul_le_mul_of_nonneg_left ((hb _).trans (mul_le_mul_of_nonneg_left (w_sub hs _ _) hC))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * (‖f.coeff p.1‖ * laurentWeight s p.1 *
            (‖g.coeff (p.2 - p.1)‖ * laurentWeight s (p.2 - p.1))) := by ring
  have e1 : Φ0 φ (pmul hs f g) =
      ∑' γ, ∑' α, (f.coeff α * g.coeff (γ - α)) • bφ φ γ := by
    show ∑' γ, (∑' α, f.coeff α * g.coeff (γ - α)) • bφ φ γ = _
    congr 1
    funext γ
    exact ((conv_summ hs f g γ).tsum_smul_const _).symm
  rw [e1, hH.tsum_comm, Φ0, Φ0, (sumT hs φ C hC hb f).tsum_mul_tsum (sumT hs φ C hC hb g) hprod,
    hprod.tsum_prod]
  congr 1
  funext α
  rw [← (Equiv.addLeft α).tsum_eq (fun γ => (f.coeff α * g.coeff (γ - α)) • bφ φ γ)]
  congr 1
  funext β
  simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  rw [smul_mul_smul_comm, bφ_add]

def extA (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs
    PolyannulusSeries K n s →ₐ[K] B :=
  letI : CommRing (PolyannulusSeries K n s) := ringOf hs
  letI : Algebra K (PolyannulusSeries K n s) := algOf hs
  { toFun := Φ0 φ
    map_one' := (Φ0_mon hs φ C hC hb 0).trans (bφ_zero φ)
    map_mul' := Φ0_mul hs φ C hC hb
    map_zero' := by
      show ∑' α, (0 : K) • bφ φ α = 0
      simp
    map_add' := Φ0_add hs φ C hC hb
    commutes' := fun c => by
      show Φ0 φ (c • mon 0) = algebraMap K B c
      rw [Φ0_smul hs φ C hC hb, Φ0_mon hs φ C hC hb, bφ_zero, Algebra.algebraMap_eq_smul_one] }

theorem extA_cont (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) : @Continuous _ _ (ncrOf (K := K) (n := n) hs).toUniformSpace.toTopologicalSpace _
    (extA hs φ C hC hb) := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  exact AddMonoidHomClass.continuous_of_bound (extA hs φ C hC hb) C fun f => by
    show ‖Φ0 φ f‖ ≤ C * gaussNorm f
    exact Φ0_bound hs φ C hC hb f

theorem extA_iota (hs : 1 ≤ s) (φ : TorusCoordRing K n →ₐ[K] B) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ α, ‖bφ φ α‖ ≤ C * laurentWeight s α) : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs; (extA hs φ C hC hb).comp (iota hs) = φ := kext fun m => by
  show Φ0 φ (iota hs (AddMonoidAlgebra.single m (1 : K))) = _
  rw [iota_mon hs]
  exact Φ0_mon hs φ C hC hb m

end Ext

theorem hasSum_mon [IsUltrametricDist K] [CompleteSpace K] (hs : 1 ≤ s)
    (f : PolyannulusSeries K n s) :
    letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
    HasSum (fun α => f.coeff α • (mon α : PolyannulusSeries K n s)) f := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  haveI := ultra (K := K) (n := n) hs
  haveI := compl (K := K) (n := n) hs
  have hS : Summable fun α => f.coeff α • (mon α : PolyannulusSeries K n s) := by
    refine summ_of ?_
    refine f.2.congr fun α => ?_
    show _ = gaussNorm (f.coeff α • mon α)
    refine le_antisymm ?_ ?_
    · refine le_trans ?_ (le_gn hs _ α)
      show _ ≤ ‖f.coeff α * (if α = α then 1 else 0)‖ * _
      rw [if_pos rfl, mul_one]
      all_goals exact le_rfl
    · refine gn_le hs _ fun β => ?_
      show ‖f.coeff α * (if β = α then 1 else 0)‖ * _ ≤ _
      split_ifs with h
      · subst h
        rw [mul_one]
        all_goals exact le_rfl
      · simp [mul_nonneg (norm_nonneg _) (w_pos hs α).le]
  have hcont : ∀ β, Continuous fun g : PolyannulusSeries K n s => g.coeff β := fun β =>
    AddMonoidHomClass.continuous_of_bound
      ((Pi.evalAddMonoidHom (fun _ => K) β).comp coeffHom) 1 fun g => by
        rw [one_mul]
        exact coeff_le hs g β
  convert hS.hasSum
  refine pext fun β => ?_
  have := (hS.hasSum.map ((Pi.evalAddMonoidHom (fun _ => K) β).comp coeffHom) (hcont β)).tsum_eq
  refine Eq.trans ?_ this
  rw [tsum_eq_single β (fun α h => by
    show f.coeff α * (if β = α then 1 else 0) = 0
    rw [if_neg (Ne.symm h), mul_zero])]
  show f.coeff β = f.coeff β * (if β = β then 1 else 0)
  rw [if_pos rfl, mul_one]

theorem uniq [IsUltrametricDist K] [CompleteSpace K] {B : Type*} [NormedCommRing B]
    [NormedAlgebra K B] (hs : 1 ≤ s)
    (Ψ₁ Ψ₂ : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs; PolyannulusSeries K n s →ₐ[K] B)
    (h₁ : letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs; Continuous Ψ₁)
    (h₂ : letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs; Continuous Ψ₂)
    (he : ∀ p, Ψ₁ (iota hs p) = Ψ₂ (iota hs p)) : Ψ₁ = Ψ₂ := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  letI : NormedAlgebra K (PolyannulusSeries K n s) := nalgOf hs
  refine AlgHom.ext fun f => ?_
  have hf := hasSum_mon hs f
  have e : ∀ α, Ψ₁ (f.coeff α • mon α) = Ψ₂ (f.coeff α • mon α) := fun α => by
    rw [map_smul, map_smul, ← iota_mon hs α]
    exact congrArg _ (he _)
  have h1 := hf.map Ψ₁ h₁
  have h2 := hf.map Ψ₂ h₂
  have : (Ψ₁ ∘ fun α => f.coeff α • (mon α : PolyannulusSeries K n s)) =
      Ψ₂ ∘ fun α => f.coeff α • (mon α : PolyannulusSeries K n s) := funext e
  rw [this] at h1
  exact h1.unique h2

/-! ## Bounds on monomial images -/

theorem npow_bd {B : Type*} [NormedRing B] (y : B) (m : ℕ) :
    ‖y ^ m‖ ≤ max ‖(1 : B)‖ 1 * ‖y‖ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc ‖y ^ m * y‖ ≤ ‖y ^ m‖ * ‖y‖ := norm_mul_le _ _
      _ ≤ max ‖(1 : B)‖ 1 * ‖y‖ ^ m * ‖y‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg _)
      _ = _ := by ring

theorem prod_bd {B ι : Type*} [NormedCommRing B] (S : Finset ι) (y : ι → B) :
    ‖∏ i ∈ S, y i‖ ≤ max ‖(1 : B)‖ 1 * ∏ i ∈ S, ‖y i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    calc ‖y j * ∏ i ∈ S, y i‖ ≤ ‖y j‖ * ‖∏ i ∈ S, y i‖ := norm_mul_le _ _
      _ ≤ ‖y j‖ * (max ‖(1 : B)‖ 1 * ∏ i ∈ S, ‖y i‖) :=
          mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring

theorem zpow_bd {B : Type*} [NormedCommRing B] (b : Multiplicative (Fin n → ℤ) →* B)
    (hs : 1 ≤ s) (x : Multiplicative (Fin n → ℤ)) (h1 : ‖b x‖ ≤ s) (h2 : ‖b x⁻¹‖ ≤ s) (m : ℤ) :
    ‖b (x ^ m)‖ ≤ max ‖(1 : B)‖ 1 * s ^ m.natAbs := by
  have hD : 0 ≤ max ‖(1 : B)‖ 1 := le_trans zero_le_one (le_max_right _ _)
  cases m with
  | ofNat k =>
    show ‖b (x ^ (k : ℤ))‖ ≤ max ‖(1 : B)‖ 1 * s ^ k
    rw [zpow_natCast, map_pow]
    exact (npow_bd _ k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h1 k) hD)
  | negSucc k =>
    show ‖b (x ^ Int.negSucc k)‖ ≤ max ‖(1 : B)‖ 1 * s ^ (k + 1)
    rw [zpow_negSucc, ← inv_pow, map_pow]
    exact (npow_bd _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h2 _) hD)

theorem bbound {B : Type*} [NormedCommRing B] (b : Multiplicative (Fin n → ℤ) →* B)
    (hs : 1 ≤ s) (h1 : ∀ i, ‖b (Multiplicative.ofAdd (Pi.single i 1))‖ ≤ s)
    (h2 : ∀ i, ‖b (Multiplicative.ofAdd (-Pi.single i 1))‖ ≤ s) (α : Fin n → ℤ) :
    ‖b (Multiplicative.ofAdd α)‖ ≤ max ‖(1 : B)‖ 1 ^ (n + 1) * laurentWeight s α := by
  have hD : 0 ≤ max ‖(1 : B)‖ 1 := le_trans zero_le_one (le_max_right _ _)
  have hdec : Multiplicative.ofAdd α =
      ∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (α i) := by
    conv_lhs => rw [← Finset.univ_sum_single α]
    rw [ofAdd_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ofAdd_zsmul]
    congr 1
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [hdec, map_prod]
  refine (prod_bd _ _).trans ?_
  have hi : ∀ i ∈ Finset.univ, ‖b (Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ α i)‖ ≤
      max ‖(1 : B)‖ 1 * s ^ (α i).natAbs := fun i _ =>
    zpow_bd b hs _ (h1 i) (by rw [← ofAdd_neg]; exact h2 i) (α i)
  calc max ‖(1 : B)‖ 1 * ∏ i, ‖b (Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ^ α i)‖
      ≤ max ‖(1 : B)‖ 1 * ∏ i, (max ‖(1 : B)‖ 1 * s ^ (α i).natAbs) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => norm_nonneg _) hi) hD
    _ = max ‖(1 : B)‖ 1 ^ (n + 1) * laurentWeight s α := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, laurentWeight, pow_succ]
        ring

def bM {B : Type*} [Semiring B] [Algebra K B] (φ : TorusCoordRing K n →ₐ[K] B) :
    Multiplicative (Fin n → ℤ) →* B :=
  (φ : TorusCoordRing K n →* B).comp (AddMonoidAlgebra.of K (Fin n → ℤ))

theorem le_of_pow_bd {x t C : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (h : ∀ m : ℕ, x ^ m ≤ C * t ^ m) :
    x ≤ t := by
  by_contra hn
  push_neg at hn
  have h1 : 1 < x / t := (one_lt_div ht).2 hn
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C h1
  have := h m
  rw [div_pow, lt_div_iff₀ (pow_pos ht m)] at hm
  linarith

theorem w_nsmul_single (i : Fin n) (m : ℕ) (σ : ℤ) (hσ : σ.natAbs = 1) :
    laurentWeight s (m • Pi.single i σ) = s ^ m := by
  unfold laurentWeight
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [nsmul_eq_mul, Int.natAbs_mul, hσ]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem inv_bd [IsUltrametricDist K] [CompleteSpace K] (hs : 1 ≤ s)
    (φ : TorusCoordRing K n →ₐ[K] K) (i : Fin n) (hz : s⁻¹ ≤ ‖bφ φ (Pi.single i 1)‖) :
    ‖bφ φ (-Pi.single i 1)‖ ≤ s := by
  have hzw : bφ φ (Pi.single i 1) * bφ φ (-Pi.single i 1) = 1 := by
    rw [← bφ_add, add_neg_cancel, bφ_zero]
  have h1 : ‖bφ φ (Pi.single i 1)‖ * ‖bφ φ (-Pi.single i 1)‖ = 1 := by
    rw [← norm_mul, hzw, norm_one]
  have hs0 : 0 < s := by linarith
  by_contra hw
  push_neg at hw
  have a1 : s⁻¹ * ‖bφ φ (-Pi.single i 1)‖ ≤ ‖bφ φ (Pi.single i 1)‖ * ‖bφ φ (-Pi.single i 1)‖ :=
    mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have a2 : s⁻¹ * s < s⁻¹ * ‖bφ φ (-Pi.single i 1)‖ := mul_lt_mul_of_pos_left hw (inv_pos.2 hs0)
  have a3 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
  linarith

theorem pt_bound [IsUltrametricDist K] [CompleteSpace K] (hs : 1 ≤ s)
    (φ : TorusCoordRing K n →ₐ[K] K)
    (Φ : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs; PolyannulusSeries K n s →ₐ[K] K)
    (hc : letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs; Continuous Φ)
    (he : letI : CommRing (PolyannulusSeries K n s) := ringOf hs; letI : Algebra K (PolyannulusSeries K n s) := algOf hs; Φ.comp (iota hs) = φ) (i : Fin n) :
    s⁻¹ ≤ ‖φ (torusVar K i)‖ ∧ ‖φ (torusVar K i)‖ ≤ s := by
  letI : NormedCommRing (PolyannulusSeries K n s) := ncrOf hs
  letI : NormedAlgebra K (PolyannulusSeries K n s) := nalgOf hs
  let L : PolyannulusSeries K n s →L[K] K := ⟨Φ.toLinearMap, hc⟩
  have hL : ∀ f, ‖Φ f‖ ≤ ‖L‖ * gaussNorm f := fun f => L.le_opNorm f
  have hm : ∀ α, Φ (mon α) = bφ φ α := fun α => by
    rw [← iota_mon hs α]
    exact AlgHom.congr_fun he _
  have key : ∀ σ : ℤ, σ.natAbs = 1 → ‖bφ φ (Pi.single i σ)‖ ≤ s := fun σ hσ => by
    refine le_of_pow_bd (C := ‖L‖) (by linarith) (norm_nonneg _) fun m => ?_
    rw [← norm_pow, ← bφ_nsmul, ← hm, ← w_nsmul_single i m σ hσ, ← gn_mon (K := K) (n := n) hs]
    exact hL _
  have hup : ‖bφ φ (Pi.single i 1)‖ ≤ s := key 1 rfl
  have hw : ‖bφ φ (-Pi.single i 1)‖ ≤ s := by
    have := key (-1) rfl
    rwa [Pi.single_neg] at this
  have hzw : bφ φ (Pi.single i 1) * bφ φ (-Pi.single i 1) = 1 := by
    rw [← bφ_add, add_neg_cancel, bφ_zero]
  have h1 : 1 ≤ ‖bφ φ (Pi.single i 1)‖ * s := by
    calc (1 : ℝ) = ‖bφ φ (Pi.single i 1) * bφ φ (-Pi.single i 1)‖ := by rw [hzw, norm_one]
      _ = ‖bφ φ (Pi.single i 1)‖ * ‖bφ φ (-Pi.single i 1)‖ := norm_mul _ _
      _ ≤ ‖bφ φ (Pi.single i 1)‖ * s := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  refine ⟨?_, hup⟩
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  exact h1

theorem kzero {B : Type*} [NormedCommRing B] [Algebra K B] (φ : TorusCoordRing K n →ₐ[K] B)
    {r : ℝ} (hr : 1 < r) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin n,
      ‖bM φ (Multiplicative.ofAdd (Pi.single i 1))‖ ≤ r ^ k ∧
      ‖bM φ (Multiplicative.ofAdd (-Pi.single i 1))‖ ≤ r ^ k := by
  obtain ⟨k₀, hk⟩ := pow_unbounded_of_one_lt (∑ i : Fin n,
    (‖bM φ (Multiplicative.ofAdd (Pi.single i 1))‖ +
      ‖bM φ (Multiplicative.ofAdd (-Pi.single i 1))‖)) hr
  refine ⟨k₀, fun k hk' i => ?_⟩
  have hM := hk.trans_le (pow_le_pow_right₀ hr.le hk')
  have hi : ‖bM φ (Multiplicative.ofAdd (Pi.single i 1))‖ +
      ‖bM φ (Multiplicative.ofAdd (-Pi.single i 1))‖ ≤ ∑ i : Fin n,
      (‖bM φ (Multiplicative.ofAdd (Pi.single i 1))‖ +
        ‖bM φ (Multiplicative.ofAdd (-Pi.single i 1))‖) :=
    Finset.single_le_sum (f := fun i : Fin n => ‖bM φ (Multiplicative.ofAdd (Pi.single i 1))‖ +
        ‖bM φ (Multiplicative.ofAdd (-Pi.single i 1))‖)
      (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
  have n1 := norm_nonneg (bM φ (Multiplicative.ofAdd (Pi.single i 1)))
  have n2 := norm_nonneg (bM φ (Multiplicative.ofAdd (-Pi.single i 1)))
  constructor <;> linarith
end P321330

open OMA.S_mo_321330 P321330 in
theorem OMA.solution : type_of% @OMA.S_mo_321330.main := by
  intro K _ _ _ n r hr
  have hs : ∀ k : ℕ, 1 ≤ r ^ k := fun k => one_le_pow₀ hr.le
  have hres : ∀ {k m : ℕ}, k ≤ m → r ^ k ≤ r ^ m := fun h => pow_le_pow_right₀ hr.le h
  refine ⟨fun k => ncrOf (hs k), fun k => nalgOf (hs k), fun k => ultra (hs k),
    fun k => compl (hs k), fun k => iota (hs k), fun {k m} h => resA (hs k) (hs m) (hres h),
    fun k f => rfl, fun k f g γ => rfl, fun k α a β => iota_single (hs k) α a β,
    fun {k m} h => ⟨res_cont (hs k) (hs m) (hres h), fun f α => rfl,
      fun p => res_iota (hs k) (hs m) (hres h) p⟩, ?_, ?_, ?_, ?_⟩
  · intro B _ _ _ _ φ
    obtain ⟨k₀, hk₀⟩ := kzero φ hr
    refine ⟨k₀, fun k hk => ?_, fun {k m} hkm Φk Φm hck hek hcm hem => ?_⟩
    · have hC : (0 : ℝ) ≤ max ‖(1 : B)‖ 1 ^ (n + 1) :=
        pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
      have hb : ∀ α, ‖bφ φ α‖ ≤ max ‖(1 : B)‖ 1 ^ (n + 1) * laurentWeight (r ^ k) α :=
        bbound (bM φ) (hs k) (fun i => (hk₀ k hk i).1) (fun i => (hk₀ k hk i).2)
      refine ⟨extA (hs k) φ _ hC hb, ⟨extA_cont (hs k) φ _ hC hb, extA_iota (hs k) φ _ hC hb⟩, ?_⟩
      rintro Ψ ⟨hΨ, heΨ⟩
      exact uniq (hs k) Ψ _ hΨ (extA_cont (hs k) φ _ hC hb)
        fun p => (AlgHom.congr_fun heΨ p).trans (AlgHom.congr_fun (extA_iota (hs k) φ _ hC hb) p).symm
    · letI : NormedCommRing (PolyannulusSeries K n (r ^ k)) := ncrOf (hs k)
      letI : NormedCommRing (PolyannulusSeries K n (r ^ m)) := ncrOf (hs m)
      letI : NormedAlgebra K (PolyannulusSeries K n (r ^ k)) := nalgOf (hs k)
      letI : NormedAlgebra K (PolyannulusSeries K n (r ^ m)) := nalgOf (hs m)
      refine uniq (hs m) (Φk.comp (resA (hs k) (hs m) (hres hkm))) Φm
        (hck.comp (res_cont (hs k) (hs m) (hres hkm))) hcm fun p => ?_
      show Φk (resA (hs k) (hs m) (hres hkm) (iota (hs m) p)) = Φm (iota (hs m) p)
      rw [res_iota (hs k) (hs m) (hres hkm)]
      exact (AlgHom.congr_fun hek p).trans (AlgHom.congr_fun hem p).symm
  · intro k φ
    constructor
    · rintro ⟨Φ, hc, he⟩ i
      have := pt_bound (hs k) φ Φ hc he i
      rw [zpow_neg, zpow_natCast]
      exact this
    · intro h
      have hC : (0 : ℝ) ≤ max ‖(1 : K)‖ 1 ^ (n + 1) :=
        pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
      have hb : ∀ α, ‖bφ φ α‖ ≤ max ‖(1 : K)‖ 1 ^ (n + 1) * laurentWeight (r ^ k) α :=
        bbound (bM φ) (hs k) (fun i => (h i).2) (fun i => by
          have h1 := (h i).1
          rw [zpow_neg, zpow_natCast] at h1
          exact inv_bd (hs k) φ i h1)
      exact ⟨extA (hs k) φ _ hC hb, extA_cont (hs k) φ _ hC hb, extA_iota (hs k) φ _ hC hb⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i : Fin n, (‖(x i : K)‖ + ‖(x i : K)‖⁻¹)) hr
    refine Set.mem_iUnion.2 ⟨k, fun i => ?_⟩
    have hi : ‖(x i : K)‖ + ‖(x i : K)‖⁻¹ ≤ ∑ i : Fin n, (‖(x i : K)‖ + ‖(x i : K)‖⁻¹) :=
      Finset.single_le_sum (f := fun i : Fin n => ‖(x i : K)‖ + ‖(x i : K)‖⁻¹)
        (fun j _ => add_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) (Finset.mem_univ i)
    have hpos : 0 < ‖(x i : K)‖ := norm_pos_iff.2 (x i).ne_zero
    have hinv := inv_nonneg.2 hpos.le
    have h1 : ‖(x i : K)‖ ≤ r ^ k := by linarith
    have h2 : ‖(x i : K)‖⁻¹ ≤ r ^ k := by linarith
    refine ⟨?_, h1⟩
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ hpos (pow_pos (by linarith) k)).1 h2
  · intro hn
    let i0 : Fin n := ⟨0, hn⟩
    have e : ∀ (x : Fin n → Kˣ) (k : ℕ), x ∈ spherePoints K n r k → ‖(x i0 : K)‖ = r ^ k := by
      intro x k hx
      obtain ⟨a, b⟩ := hx i0
      have hpos : 0 < ‖(x i0 : K)‖ := norm_pos_iff.2 (x i0).ne_zero
      rw [norm_inv, zpow_neg, zpow_natCast] at b
      exact le_antisymm a ((inv_le_inv₀ hpos (pow_pos (by linarith) k)).1 b)
    refine ⟨fun k₁ k₂ hk => Set.disjoint_left.2 fun x h1 h2 => hk ?_, ?_⟩
    · exact pow_right_injective₀ (by linarith) hr.ne' ((e x k₁ h1).symm.trans (e x k₂ h2))
    · obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
      intro hU
      have hx : (fun _ => Units.mk0 c (norm_pos_iff.1 hc0)) ∈ ⋃ k, spherePoints K n r k := by
        rw [hU]
        exact Set.mem_univ _
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      have h3 := e _ k hk
      simp only [Units.val_mk0] at h3
      have h4 := hs k
      linarith
