import OMAStatements.S_mo_155938
import Mathlib

namespace OMA.Idl

open IsDedekindDomain Topology

/-! ### Valuations of finite adeles -/

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- the local valuation of a finite adele -/
noncomputable def V (v : HeightOneSpectrum R) (y : FiniteAdeleRing R K) :
    WithZero (Multiplicative ℤ) := Valued.v (y v)

variable (v : HeightOneSpectrum R)

theorem V_mul (x y : FiniteAdeleRing R K) : V v (x * y) = V v x * V v y := Valuation.map_mul _ _ _

theorem V_add (x y : FiniteAdeleRing R K) : V v (x + y) ≤ max (V v x) (V v y) :=
  Valuation.map_add _ _ _

theorem V_sub (x y : FiniteAdeleRing R K) : V v (x - y) ≤ max (V v x) (V v y) :=
  Valuation.map_sub _ _ _

theorem V_one : V v (1 : FiniteAdeleRing R K) = 1 := Valuation.map_one _

theorem V_zero : V v (0 : FiniteAdeleRing R K) = 0 := Valuation.map_zero _

theorem V_alg (k : K) : V v (algebraMap K (FiniteAdeleRing R K) k) = v.valuation K k :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _

theorem w_le (r : R) : v.valuation K (algebraMap R K r) ≤ 1 := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one r

theorem alg_ne {r : R} (hr : r ≠ 0) : algebraMap R K r ≠ 0 :=
  fun h => hr (IsFractionRing.injective R K (h.trans (map_zero _).symm))

theorem w_ne {r : R} (hr : r ≠ 0) : v.valuation K (algebraMap R K r) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (alg_ne hr)

variable (K) in
theorem small {g : WithZero (Multiplicative ℤ)} (hg : g ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ v.valuation K (algebraMap R K c) < g := by
  obtain ⟨k, hk⟩ := v.valuation_surjective K g
  obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := R) k
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer' K
  have hd0 : algebraMap R K d ≠ 0 := alg_ne (nonZeroDivisors.ne_zero hd)
  have e1 : v.valuation K (algebraMap R K n) = g * v.valuation K (algebraMap R K d) := by
    rw [← hk, ← map_mul, ← e, div_mul_cancel₀ _ hd0]
  have hn0 : v.valuation K (algebraMap R K n) ≠ 0 := by
    rw [e1]
    exact mul_ne_zero hg ((Valuation.ne_zero_iff _).2 hd0)
  have h1 : v.valuation K (algebraMap R K n) ≤ g := by
    rw [e1]
    exact mul_le_of_le_one_right' (w_le v d)
  have hp1 : v.valuation K (algebraMap R K p) < 1 := by
    refine lt_of_eq_of_lt hp ?_
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hp0 : v.valuation K (algebraMap R K p) ≠ 0 := by
    intro h
    exact WithZero.exp_ne_zero (hp.symm.trans h)
  refine ⟨n * p, ?_, ?_⟩
  · rintro h
    have h2 : v.valuation K (algebraMap R K (n * p)) = 0 := by rw [h, map_zero, map_zero]
    rw [map_mul, map_mul] at h2
    exact mul_ne_zero hn0 hp0 h2
  · rw [map_mul, map_mul]
    exact (mul_lt_of_lt_one_right (zero_lt_iff.2 hn0) hp1).trans_le h1

theorem ball_nhds {g : WithZero (Multiplicative ℤ)} (hg : g ≠ 0) (y : v.adicCompletion K) :
    {z : v.adicCompletion K | Valued.v (z - y) < g} ∈ 𝓝 y := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective K v g
  have h : (Valued.v : Valuation (v.adicCompletion K) _).restrict a ≠ 0 := by
    intro h
    exact hg (ha.symm.trans ((Valuation.restrict_eq_zero_iff _).1 h))
  refine Valued.mem_nhds.2 ⟨Units.mk0 _ h, fun z hz => ?_⟩
  have h1 : Valued.v (z - y) < Valued.v a := (Valuation.restrict_lt_iff _).1 hz
  rwa [ha] at h1

theorem loc_nhds {t : Set (v.adicCompletionIntegers K)} (ht : t ∈ 𝓝 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ z : v.adicCompletionIntegers K,
      Valued.v (z : v.adicCompletion K) ≤ v.valuation K (algebraMap R K c) → z ∈ t := by
  obtain ⟨W, hW, hWt⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hW
  have h0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    intro h
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective
      (h.trans (map_zero _).symm))
  obtain ⟨c, hc, hlt⟩ := small K v h0
  refine ⟨c, hc, fun z hz => hWt (hγ ?_)⟩
  exact (Valuation.restrict_lt_iff_lt_embedding _).2 (hz.trans_lt hlt)

/-- the sets of adeles with bounded valuations are a basis of neighbourhoods of `0` -/
theorem nbhd {U : Set (FiniteAdeleRing R K)} (hU : U ∈ 𝓝 0) : ∃ c : R, c ≠ 0 ∧
    ∀ y : FiniteAdeleRing R K, (∀ v, V v y ≤ v.valuation K (algebraMap R K c)) → y ∈ U := by
  classical
  have h0 : 𝓝 (0 : FiniteAdeleRing R K) = Filter.map (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum R => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite) (𝓝 0) :=
    RestrictedProduct.nhds_zero_eq_map_structureMap
      (R := fun v : HeightOneSpectrum R => v.adicCompletion K)
      (B := fun v => v.adicCompletionIntegers K) (fun v => Valued.isOpen_valuationSubring _)
  rw [h0] at hU
  have hU2 : (RestrictedProduct.structureMap
      (fun v : HeightOneSpectrum R => v.adicCompletion K)
      (fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) Filter.cofinite) ⁻¹' U ∈
        𝓝 (0 : ∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) := hU
  rw [nhds_pi, Filter.mem_pi] at hU2
  obtain ⟨I, hI, t, ht, hsub⟩ := hU2
  choose c hc ht' using fun v => loc_nhds v (ht v)
  refine ⟨∏ v ∈ hI.toFinset, c v, Finset.prod_ne_zero_iff.2 fun v _ => hc v, fun y hy => ?_⟩
  have hint : ∀ v : HeightOneSpectrum R, y.1 v ∈ v.adicCompletionIntegers K := fun v => (hy v).trans (w_le v _)
  have h1 : (fun v : HeightOneSpectrum R => (⟨y.1 v, hint v⟩ : v.adicCompletionIntegers K)) ∈ I.pi t := by
    intro v hv
    refine ht' v _ ((hy v).trans ?_)
    rw [← Finset.mul_prod_erase _ _ (hI.mem_toFinset.2 hv), map_mul, map_mul]
    exact mul_le_of_le_one_right' (w_le v _)
  exact hsub h1

theorem box_open {c : K} (hc : c ≠ 0) :
    IsOpen {y : FiniteAdeleRing R K | ∀ v, V v y ≤ v.valuation K c} := by
  have h1 : Continuous fun y : FiniteAdeleRing R K => algebraMap K (FiniteAdeleRing R K) c⁻¹ * y :=
    continuous_const.mul continuous_id
  have h0 : IsOpen {y : FiniteAdeleRing R K | ∀ v, y.1 v ∈ v.adicCompletionIntegers K} :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum R => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun v => Valued.isOpen_valuationSubring _)
  have e : {y : FiniteAdeleRing R K | ∀ v, V v y ≤ v.valuation K c} =
      (fun y : FiniteAdeleRing R K => algebraMap K (FiniteAdeleRing R K) c⁻¹ * y) ⁻¹'
        {y : FiniteAdeleRing R K | ∀ v, y.1 v ∈ v.adicCompletionIntegers K} := by
    ext y
    refine forall_congr' fun v => ?_
    show V v y ≤ _ ↔ V v (algebraMap K (FiniteAdeleRing R K) c⁻¹ * y) ≤ 1
    rw [V_mul, V_alg, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc))]
  rw [e]
  exact h0.preimage h1

/-! ### Approximation -/

theorem loc_approx (y : v.adicCompletion K) (hy : Valued.v y ≤ 1)
    {g : WithZero (Multiplicative ℤ)} (hg : g ≠ 0) :
    ∃ r : R, Valued.v (y - ((algebraMap R K r : K) : v.adicCompletion K)) < g := by
  have hg' : min g 1 ≠ 0 := by
    rcases min_choice g 1 with h | h <;> rw [h]
    · exact hg
    · exact one_ne_zero
  obtain ⟨_, h1, k, rfl⟩ := mem_closure_iff_nhds.1
    (HeightOneSpectrum.denseRange_algebraMap K v y) _ (ball_nhds v hg' y)
  have h1 : Valued.v ((k : v.adicCompletion K) - y) < min g 1 := h1
  have hk : v.valuation K k ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k]
    have h2 := Valuation.map_add Valued.v ((k : v.adicCompletion K) - y) y
    rw [sub_add_cancel] at h2
    exact h2.trans (max_le (h1.le.trans (min_le_right _ _)) hy)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer v hk (Units.mk0 g hg)
  refine ⟨a, ?_⟩
  have h3 : y - ((algebraMap R K a : K) : v.adicCompletion K) =
      -(((k : v.adicCompletion K) - y) + (((algebraMap R K a - k : K)) : v.adicCompletion K)) := by
    have h4 : (((algebraMap R K a - k : K)) : v.adicCompletion K) =
        ((algebraMap R K a : K) : v.adicCompletion K) - (k : v.adicCompletion K) :=
      map_sub (algebraMap K (v.adicCompletion K)) _ _
    rw [h4]
    ring
  rw [h3, Valuation.map_neg]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt (h1.trans_le (min_le_left _ _)) ?_)
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact ha

theorem w_exp {c : R} (hc : c ≠ 0) :
    ∃ n : ℕ, v.valuation K (algebraMap R K c) = WithZero.exp (-(n : ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg _ hc]
  exact ⟨_, rfl⟩

theorem approx_int (y : FiniteAdeleRing R K) (hy : ∀ v, V v y ≤ 1) {c : R} (hc : c ≠ 0) :
    ∃ r : R, ∀ v, V v (y - algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)) ≤
      v.valuation K (algebraMap R K c) := by
  classical
  have hT := HeightOneSpectrum.Support.finite R (algebraMap R K c)⁻¹
  choose r hr using fun v => loc_approx v (y v) (hy v) (w_ne (K := K) v hc)
  choose n hn using fun v : HeightOneSpectrum R => w_exp (K := K) v hc
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := hT.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun i _ j _ hij h => hij (HeightOneSpectrum.ext h)) (fun v => r v.1)
  refine ⟨z, fun v => ?_⟩
  by_cases hv : v ∈ HeightOneSpectrum.Support R (algebraMap R K c)⁻¹
  · have h1 := hz v (hT.mem_toFinset.2 hv)
    have e : y - algebraMap K (FiniteAdeleRing R K) (algebraMap R K z) =
        (y - algebraMap K (FiniteAdeleRing R K) (algebraMap R K (r v))) -
          algebraMap K (FiniteAdeleRing R K) (algebraMap R K (z - r v)) := by
      rw [map_sub, map_sub]
      ring
    rw [e]
    refine (V_sub v _ _).trans (max_le (hr v).le ?_)
    rw [V_alg, hn v, HeightOneSpectrum.valuation_of_algebraMap]
    exact (v.intValuation_le_pow_iff_mem _ _).2 h1
  · have h1 : (1 : WithZero (Multiplicative ℤ)) ≤ v.valuation K (algebraMap R K c) := by
      have h2 : v.valuation K (algebraMap R K c)⁻¹ ≤ 1 := not_lt.1 hv
      rw [map_inv₀] at h2
      exact (inv_le_one₀ (zero_lt_iff.2 (w_ne v hc))).1 h2
    refine (V_sub v _ _).trans ((max_le (hy v) ?_).trans h1)
    rw [V_alg]
    exact w_le v z

theorem denom (y : FiniteAdeleRing R K) : ∃ d : R, d ≠ 0 ∧
    ∀ v, V v (algebraMap K (FiniteAdeleRing R K) (algebraMap R K d) * y) ≤ 1 := by
  classical
  have hS : {v : HeightOneSpectrum R | ¬ y.1 v ∈ v.adicCompletionIntegers K}.Finite := y.2
  have key : ∀ v : HeightOneSpectrum R, ∃ d : R, d ≠ 0 ∧
      v.valuation K (algebraMap R K d) * V v y ≤ 1 := by
    intro v
    by_cases h : V v y = 0
    · exact ⟨1, one_ne_zero, by rw [h, mul_zero]; exact zero_le_one⟩
    · obtain ⟨d, hd, h1⟩ := small K v (inv_ne_zero h)
      refine ⟨d, hd, ?_⟩
      calc _ ≤ (V v y)⁻¹ * V v y := mul_le_mul_left h1.le _
        _ = 1 := inv_mul_cancel₀ h
  choose d hd h1 using key
  refine ⟨∏ v ∈ hS.toFinset, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd v, fun v => ?_⟩
  rw [V_mul, V_alg]
  by_cases hv : v ∈ {v : HeightOneSpectrum R | ¬ y.1 v ∈ v.adicCompletionIntegers K}
  · rw [← Finset.mul_prod_erase _ _ (hS.mem_toFinset.2 hv), map_mul, map_mul, mul_right_comm]
    exact mul_le_one' (h1 v) (w_le v _)
  · exact mul_le_one' (w_le v _) (not_not.1 hv)

theorem approx (y : FiniteAdeleRing R K) {c : R} (hc : c ≠ 0) : ∃ k : K, ∀ v,
    V v (y - algebraMap K (FiniteAdeleRing R K) k) ≤ v.valuation K (algebraMap R K c) := by
  obtain ⟨d, hd, h1⟩ := denom y
  obtain ⟨r, hr⟩ := approx_int _ h1 (mul_ne_zero hd hc)
  refine ⟨algebraMap R K r / algebraMap R K d, fun v => ?_⟩
  have e : algebraMap K (FiniteAdeleRing R K) (algebraMap R K d) * y -
      algebraMap K (FiniteAdeleRing R K) (algebraMap R K r) =
      algebraMap K (FiniteAdeleRing R K) (algebraMap R K d) *
        (y - algebraMap K (FiniteAdeleRing R K) (algebraMap R K r / algebraMap R K d)) := by
    rw [mul_sub, ← map_mul, mul_div_cancel₀ _ (alg_ne hd)]
  have h2 := hr v
  rw [e, V_mul, V_alg, map_mul, map_mul] at h2
  exact le_of_mul_le_mul_left h2 (zero_lt_iff.2 (w_ne v hd))

end

/-! ### The closure of an order and the modules cut out by ideles -/

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem V_neg (v : HeightOneSpectrum R) (x : FiniteAdeleRing R K) : V v (-x) = V v x :=
  Valuation.map_neg _ _

/-- the closure of `L` in the finite adeles -/
noncomputable def Lh (R : Type*) {K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (L : Subring K) : Subring (FiniteAdeleRing R K) :=
  (L.map (algebraMap K (FiniteAdeleRing R K))).topologicalClosure

/-- `L` is contained in the maximal order and contains the multiples of `N` -/
structure Ord (L : Subring K) (N : R) : Prop where
  int : ∀ l ∈ L, ∃ r : R, algebraMap R K r = l
  ne : N ≠ 0
  cond : ∀ r : R, algebraMap R K (N * r) ∈ L

theorem alg_Lh {L : Subring K} {k : K} (hk : k ∈ L) :
    algebraMap K (FiniteAdeleRing R K) k ∈ Lh R L :=
  Subring.le_topologicalClosure _ (Subring.mem_map.2 ⟨k, hk, rfl⟩)

variable {L : Subring K} {N : R}

theorem mem_Lh (h : Ord L N) {y : FiniteAdeleRing R K} : y ∈ Lh R L ↔ ∃ l ∈ L, ∀ v,
    V v (y - algebraMap K (FiniteAdeleRing R K) l) ≤ v.valuation K (algebraMap R K N) := by
  constructor
  · intro hy
    have hy : y ∈ closure ((L.map (algebraMap K (FiniteAdeleRing R K)) :
      Subring (FiniteAdeleRing R K)) : Set (FiniteAdeleRing R K)) := hy
    have h1 : Continuous fun z : FiniteAdeleRing R K => y - z := continuous_const.sub continuous_id
    have h2 := ((box_open (R := R) (alg_ne (K := K) h.ne)).preimage h1).mem_nhds (x := y) (by
      intro v
      show V v (y - y) ≤ _
      rw [sub_self, V_zero]
      exact zero_le')
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 hy _ h2
    obtain ⟨l, hl, rfl⟩ := Subring.mem_map.1 hz'
    exact ⟨l, hl, hz⟩
  · rintro ⟨l, hl, hy⟩
    show y ∈ closure ((L.map (algebraMap K (FiniteAdeleRing R K)) :
      Subring (FiniteAdeleRing R K)) : Set (FiniteAdeleRing R K))
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    have h1 : Continuous fun z : FiniteAdeleRing R K => y - z := continuous_const.sub continuous_id
    have h2 : (fun z : FiniteAdeleRing R K => y - z) ⁻¹' t ∈ 𝓝 0 :=
      h1.continuousAt.preimage_mem_nhds (by
        show t ∈ 𝓝 (y - 0)
        rwa [sub_zero])
    obtain ⟨c, hc, hU⟩ := nbhd h2
    have hN := alg_ne (K := K) h.ne
    obtain ⟨r, hr⟩ := approx_int (algebraMap K (FiniteAdeleRing R K) (algebraMap R K N)⁻¹ *
      (y - algebraMap K (FiniteAdeleRing R K) l)) (fun v => by
        rw [V_mul, V_alg, map_inv₀, inv_mul_le_one₀ (zero_lt_iff.2 (w_ne v h.ne))]
        exact hy v) hc
    have e : y - algebraMap K (FiniteAdeleRing R K) (l + algebraMap R K (N * r)) =
        algebraMap K (FiniteAdeleRing R K) (algebraMap R K N) *
          (algebraMap K (FiniteAdeleRing R K) (algebraMap R K N)⁻¹ *
            (y - algebraMap K (FiniteAdeleRing R K) l) -
              algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)) := by
      rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hN, map_one, one_mul, ← map_mul,
        ← map_mul (algebraMap R K), map_add, sub_sub]
    have h3 := hU (y - algebraMap K (FiniteAdeleRing R K) (l + algebraMap R K (N * r)))
      (fun v => by
        rw [e, V_mul, V_alg]
        exact (mul_le_of_le_one_left' (w_le v N)).trans (hr v))
    have h4 : y - (y - algebraMap K (FiniteAdeleRing R K) (l + algebraMap R K (N * r))) ∈ t := h3
    rw [sub_sub_cancel] at h4
    exact ⟨_, h4, Subring.mem_map.2 ⟨_, L.add_mem hl (h.cond r), rfl⟩⟩

theorem int_of_val {k : K} {M : R} (hM : M ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, v.valuation K k ≤ v.valuation K (algebraMap R K M)) :
    ∃ r : R, k = algebraMap R K (M * r) := by
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := R) (K := K)
    (k / algebraMap R K M) (fun v => by
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (w_ne v hM))).2 (h v))
  refine ⟨r, ?_⟩
  rw [map_mul, hr, mul_div_cancel₀ _ (alg_ne hM)]

theorem mem_alg (h : Ord L N) {k : K} : algebraMap K (FiniteAdeleRing R K) k ∈ Lh R L ↔ k ∈ L := by
  refine ⟨fun hk => ?_, alg_Lh⟩
  obtain ⟨l, hl, h1⟩ := (mem_Lh h).1 hk
  obtain ⟨r, hr⟩ := int_of_val (k := k - l) h.ne (fun v => by
    have h2 := h1 v
    rwa [← map_sub, V_alg] at h2)
  have e : k = l + algebraMap R K (N * r) := by rw [← hr, add_sub_cancel]
  rw [e]
  exact L.add_mem hl (h.cond r)

theorem Lh_int (h : Ord L N) {y : FiniteAdeleRing R K} (hy : y ∈ Lh R L)
    (v : HeightOneSpectrum R) : V v y ≤ 1 := by
  obtain ⟨l, hl, h1⟩ := (mem_Lh h).1 hy
  obtain ⟨r, rfl⟩ := h.int l hl
  have h2 := V_add v (y - algebraMap K (FiniteAdeleRing R K) (algebraMap R K r))
    (algebraMap K (FiniteAdeleRing R K) (algebraMap R K r))
  rw [sub_add_cancel] at h2
  refine h2.trans (max_le ((h1 v).trans (w_le v N)) ?_)
  rw [V_alg]
  exact w_le v r

theorem Lh_N (h : Ord L N) {y : FiniteAdeleRing R K}
    (hy : ∀ v, V v y ≤ v.valuation K (algebraMap R K N)) : y ∈ Lh R L :=
  (mem_Lh h).2 ⟨0, L.zero_mem, fun v => by rw [map_zero, sub_zero]; exact hy v⟩

theorem Lh_one (h : Ord L N) {y : FiniteAdeleRing R K}
    (hy : ∀ v, V v (y - 1) ≤ v.valuation K (algebraMap R K N)) : y ∈ Lh R L :=
  (mem_Lh h).2 ⟨1, L.one_mem, fun v => by rw [map_one]; exact hy v⟩

/-- the module of field elements in `x L̂` -/
def Ph (L : Subring K) (x : (FiniteAdeleRing R K)ˣ) : Submodule L K where
  carrier := {k | ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
    algebraMap K (FiniteAdeleRing R K) k ∈ Lh R L}
  zero_mem' := by
    show _ * algebraMap K (FiniteAdeleRing R K) 0 ∈ Lh R L
    rw [map_zero, mul_zero]
    exact Subring.zero_mem _
  add_mem' {a b} ha hb := by
    show _ * algebraMap K (FiniteAdeleRing R K) (a + b) ∈ Lh R L
    rw [map_add, mul_add]
    exact Subring.add_mem _ ha hb
  smul_mem' c k hk := by
    show _ * algebraMap K (FiniteAdeleRing R K) (c.1 * k) ∈ Lh R L
    rw [map_mul, mul_left_comm]
    exact Subring.mul_mem _ (alg_Lh c.2) hk

theorem mem_Ph {x : (FiniteAdeleRing R K)ˣ} {k : K} : k ∈ Ph L x ↔
    ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
      algebraMap K (FiniteAdeleRing R K) k ∈ Lh R L := Iff.rfl

theorem Ph_mul_le (x y : (FiniteAdeleRing R K)ˣ) : Ph L x * Ph L y ≤ Ph L (x * y) := by
  refine Submodule.mul_le.2 fun m hm n hn => ?_
  rw [mem_Ph, mul_inv, Units.val_mul, map_mul, mul_mul_mul_comm]
  exact Subring.mul_mem _ hm hn

theorem Ph_one (h : Ord L N) : Ph L (1 : (FiniteAdeleRing R K)ˣ) = 1 := by
  ext k
  rw [mem_Ph, inv_one, Units.val_one, one_mul, mem_alg h, Submodule.mem_one]
  constructor
  · exact fun hk => ⟨⟨k, hk⟩, rfl⟩
  · rintro ⟨l, rfl⟩
    exact l.2

theorem app (x : (FiniteAdeleRing R K)ˣ) {M : R} (hM : M ≠ 0) : ∃ k : K,
    (∀ v, V v (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
      algebraMap K (FiniteAdeleRing R K) k - 1) ≤ v.valuation K (algebraMap R K M)) ∧
    ∀ v, V v ((x : FiniteAdeleRing R K) - algebraMap K (FiniteAdeleRing R K) k) ≤
      v.valuation K (algebraMap R K M) := by
  obtain ⟨d, hd, h1⟩ := denom ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K)
  obtain ⟨k, hk⟩ := approx (x : FiniteAdeleRing R K) (mul_ne_zero hd hM)
  refine ⟨k, fun v => ?_, fun v => (hk v).trans ?_⟩
  · have e : ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
        algebraMap K (FiniteAdeleRing R K) k - 1 =
        -(((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
          ((x : FiniteAdeleRing R K) - algebraMap K (FiniteAdeleRing R K) k)) := by
      rw [mul_sub, Units.inv_mul, neg_sub]
    rw [e, V_neg, V_mul]
    have h2 := h1 v
    rw [V_mul, V_alg] at h2
    refine (mul_le_mul_right (hk v) _).trans ?_
    rw [map_mul, map_mul, ← mul_assoc]
    refine mul_le_of_le_one_left' ?_
    rwa [mul_comm]
  · rw [map_mul, map_mul]
    exact mul_le_of_le_one_left' (w_le v d)

theorem one_le_Ph (h : Ord L N) (x : (FiniteAdeleRing R K)ˣ) : 1 ≤ Ph L x * Ph L x⁻¹ := by
  have small : ∀ x : (FiniteAdeleRing R K)ˣ, ∃ d : R, d ≠ 0 ∧ algebraMap R K (N * d) ∈ Ph L x := by
    intro x
    obtain ⟨d, hd, h1⟩ := denom ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K)
    refine ⟨d, hd, mem_Ph.2 (Lh_N h fun v => ?_)⟩
    rw [map_mul, map_mul, mul_left_comm, V_mul, V_alg]
    refine mul_le_of_le_one_right' ?_
    rw [mul_comm]
    exact h1 v
  obtain ⟨d, hd, ha⟩ := small x
  obtain ⟨d', hd', hb⟩ := small x⁻¹
  have hM : N * d * (N * d') * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h.ne hd) (mul_ne_zero h.ne hd')) h.ne
  have hP : ∀ r : R, algebraMap R K (N * d * (N * d') * N * r) ∈ Ph L x * Ph L x⁻¹ := by
    intro r
    have h1 : (⟨_, h.cond r⟩ : L) • algebraMap R K (N * d') ∈ Ph L x⁻¹ :=
      Submodule.smul_mem _ _ hb
    have h2 := Submodule.mul_mem_mul ha h1
    have e : algebraMap R K (N * d * (N * d') * N * r) =
        algebraMap R K (N * d) * ((⟨_, h.cond r⟩ : L) • algebraMap R K (N * d')) := by
      show _ = algebraMap R K (N * d) * (algebraMap R K (N * r) * algebraMap R K (N * d'))
      rw [← map_mul, ← map_mul]
      congr 1
      ring
    rw [e]
    exact h2
  set M := N * d * (N * d') * N with hMd
  obtain ⟨k, hk, -⟩ := app x (mul_ne_zero hM h.ne)
  obtain ⟨k', hk', -⟩ := app x⁻¹ (mul_ne_zero hM h.ne)
  rw [inv_inv] at hk'
  have b1 : ∀ v : HeightOneSpectrum R,
      v.valuation K (algebraMap R K (M * N)) ≤ v.valuation K (algebraMap R K M) := by
    intro v
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_right' (w_le v N)
  have b2 : ∀ v : HeightOneSpectrum R,
      v.valuation K (algebraMap R K (M * N)) ≤ v.valuation K (algebraMap R K N) := by
    intro v
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_left' (w_le v M)
  have m1 : k ∈ Ph L x := mem_Ph.2 (Lh_one h fun v => (hk v).trans (b2 v))
  have m2 : k' ∈ Ph L x⁻¹ := by
    rw [mem_Ph, inv_inv]
    exact Lh_one h fun v => (hk' v).trans (b2 v)
  obtain ⟨r, hr⟩ := int_of_val (k := k * k' - 1) hM (fun v => by
    rw [← V_alg v]
    have e : algebraMap K (FiniteAdeleRing R K) (k * k' - 1) =
        (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
          algebraMap K (FiniteAdeleRing R K) k - 1) *
        ((x : FiniteAdeleRing R K) * algebraMap K (FiniteAdeleRing R K) k' - 1) +
        ((((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
          algebraMap K (FiniteAdeleRing R K) k - 1) +
        ((x : FiniteAdeleRing R K) * algebraMap K (FiniteAdeleRing R K) k' - 1)) := by
      rw [map_sub, map_mul, map_one]
      have h0 := Units.inv_mul x
      linear_combination (-(algebraMap K (FiniteAdeleRing R K) k *
        algebraMap K (FiniteAdeleRing R K) k')) * h0
    rw [e]
    have a1 := (hk v).trans (b1 v)
    have a2 := (hk' v).trans (b1 v)
    refine (V_add v _ _).trans (max_le ?_ ((V_add v _ _).trans (max_le a1 a2)))
    rw [V_mul]
    exact (mul_le_mul' a1 (a2.trans (w_le v M))).trans (mul_one _).le)
  refine Submodule.one_le.2 ?_
  have e : (1 : K) = k * k' - algebraMap R K (M * r) := by rw [← hr, sub_sub_cancel]
  rw [e]
  exact Submodule.sub_mem _ (Submodule.mul_mem_mul m1 m2) (hP r)

theorem Ph_inv (h : Ord L N) (x : (FiniteAdeleRing R K)ˣ) : Ph L x * Ph L x⁻¹ = 1 :=
  le_antisymm ((Ph_mul_le x x⁻¹).trans (by rw [mul_inv_cancel, Ph_one h])) (one_le_Ph h x)

theorem Ph_mul (h : Ord L N) (x y : (FiniteAdeleRing R K)ˣ) :
    Ph L (x * y) = Ph L x * Ph L y := by
  refine le_antisymm ?_ (Ph_mul_le x y)
  have h1 : Ph L y⁻¹ * Ph L y = 1 := by
    have h2 := Ph_inv h y⁻¹
    rwa [inv_inv] at h2
  calc Ph L (x * y) = Ph L (x * y) * Ph L y⁻¹ * Ph L y := by rw [mul_assoc, h1, mul_one]
    _ ≤ Ph L (x * y * y⁻¹) * Ph L y := mul_le_mul' (Ph_mul_le _ _) le_rfl
    _ = Ph L x * Ph L y := by rw [mul_inv_cancel_right]

/-- ideles act as invertible modules -/
noncomputable def PhU (h : Ord L N) : (FiniteAdeleRing R K)ˣ →* (Submodule L K)ˣ :=
  MonoidHom.mk' (fun x => ⟨Ph L x, Ph L x⁻¹, Ph_inv h x, by
    have h2 := Ph_inv h x⁻¹
    rwa [inv_inv] at h2⟩) (fun x y => Units.ext (Ph_mul h x y))

theorem PhU_val (h : Ord L N) (x : (FiniteAdeleRing R K)ˣ) :
    (PhU h x : Submodule L K) = Ph L x := rfl

theorem PhU_ker (h : Ord L N) (x : (FiniteAdeleRing R K)ˣ) : PhU h x = 1 ↔
    (x : FiniteAdeleRing R K) ∈ Lh R L ∧
      ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) ∈ Lh R L := by
  have key : ∀ x : (FiniteAdeleRing R K)ˣ, Ph L x = 1 → (x : FiniteAdeleRing R K) ∈ Lh R L := by
    intro x hx
    obtain ⟨k, h1, h2⟩ := app x h.ne
    have h3 : k ∈ Ph L x := mem_Ph.2 (Lh_one h h1)
    rw [hx, Submodule.mem_one] at h3
    obtain ⟨l, rfl⟩ := h3
    have e : (x : FiniteAdeleRing R K) = ((x : FiniteAdeleRing R K) -
        algebraMap K (FiniteAdeleRing R K) (algebraMap L K l)) +
        algebraMap K (FiniteAdeleRing R K) (algebraMap L K l) := (sub_add_cancel _ _).symm
    rw [e]
    exact Subring.add_mem _ (Lh_N h h2) (alg_Lh l.2)
  constructor
  · intro hx
    refine ⟨key x (congrArg Units.val hx), key x⁻¹ ?_⟩
    have h1 : PhU h x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
    exact congrArg Units.val h1
  · rintro ⟨h1, h2⟩
    refine Units.ext ?_
    show Ph L x = 1
    rw [← Ph_one h]
    ext k
    rw [mem_Ph, mem_Ph, inv_one, Units.val_one, one_mul]
    constructor
    · intro h3
      have h4 := Subring.mul_mem _ h1 h3
      rwa [← mul_assoc, Units.mul_inv, one_mul] at h4
    · exact fun h3 => Subring.mul_mem _ h2 h3

theorem PhU_alg (h : Ord L N) (a : Kˣ) :
    PhU h (Units.map (algebraMap K (FiniteAdeleRing R K)).toMonoidHom a) =
      Units.map (Submodule.spanSingleton L).toMonoidHom a := by
  refine Units.ext ?_
  show Ph L _ = Submodule.span L {(a : K)}
  ext k
  rw [mem_Ph, ← map_inv, Submodule.mem_span_singleton]
  show algebraMap K (FiniteAdeleRing R K) ((a⁻¹ : Kˣ) : K) * _ ∈ _ ↔ _
  rw [← map_mul, mem_alg h]
  constructor
  · intro h1
    refine ⟨⟨_, h1⟩, ?_⟩
    show ((a⁻¹ : Kˣ) : K) * k * a = k
    rw [mul_right_comm, Units.inv_mul, one_mul]
  · rintro ⟨l, rfl⟩
    show ((a⁻¹ : Kˣ) : K) * (l.1 * a) ∈ L
    rw [mul_left_comm, Units.inv_mul, mul_one]
    exact l.2

end

/-! ### Every invertible module comes from an idele, up to scaling -/

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {L : Subring K} {N : R}

theorem exists_max {I : Submodule L K} (h0 : ∃ i ∈ I, i ≠ 0)
    (hI : ∀ i ∈ I, ∃ r : R, algebraMap R K r = i) (v : HeightOneSpectrum R) :
    ∃ a ∈ I, a ≠ 0 ∧ ∀ i ∈ I, v.valuation K i ≤ v.valuation K a := by
  classical
  have key : ∀ i ∈ I, i ≠ 0 → ∃ n : ℕ, v.valuation K i = WithZero.exp (-(n : ℤ)) := by
    intro i hi hi0
    obtain ⟨r, rfl⟩ := hI i hi
    exact w_exp v fun h => hi0 (by rw [h, map_zero])
  have hex : ∃ n : ℕ, ∃ i ∈ I, i ≠ 0 ∧ v.valuation K i = WithZero.exp (-(n : ℤ)) := by
    obtain ⟨i, hi, hi0⟩ := h0
    obtain ⟨n, hn⟩ := key i hi hi0
    exact ⟨n, i, hi, hi0, hn⟩
  obtain ⟨a, ha, ha0, hn⟩ := Nat.find_spec hex
  refine ⟨a, ha, ha0, fun i hi => ?_⟩
  by_cases hi0 : i = 0
  · rw [hi0, map_zero]
    exact zero_le'
  · obtain ⟨n, hn'⟩ := key i hi hi0
    have h1 : Nat.find hex ≤ n := Nat.find_min' hex ⟨i, hi, hi0, hn'⟩
    rw [hn, hn', WithZero.exp_le_exp]
    omega

theorem mem_span_of_val {I : Submodule L K} (h0 : ∃ i ∈ I, i ≠ 0)
    (hI : ∀ i ∈ I, ∃ r : R, algebraMap R K r = i) {a : HeightOneSpectrum R → K}
    (ha : ∀ v, a v ∈ I) (ha0 : ∀ v, a v ≠ 0) {e : K}
    (he : ∀ v : HeightOneSpectrum R, v.valuation K e ≤ v.valuation K (a v)) :
    e ∈ Submodule.span R (I : Set K) := by
  let c : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R K e) (Submodule.span R (I : Set K))
  have hc : ∀ r : R, r ∈ c ↔ algebraMap R K r * e ∈ Submodule.span R (I : Set K) := by
    intro r
    rw [← Algebra.smul_def]
    exact Iff.rfl
  suffices h : c = ⊤ by
    have h1 : (1 : R) ∈ c := by rw [h]; exact Submodule.mem_top
    rw [hc, map_one, one_mul] at h1
    exact h1
  by_contra hne
  obtain ⟨M, hM, hcM⟩ := Ideal.exists_le_maximal c hne
  have hM0 : M ≠ ⊥ := by
    rintro rfl
    obtain ⟨i, hi, hi0⟩ := h0
    obtain ⟨r, rfl⟩ := hI i hi
    obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) e
    have hd0 : algebraMap R K d ≠ 0 := alg_ne (nonZeroDivisors.ne_zero hd)
    have h1 : r * d ∈ c := by
      rw [hc]
      have h2 : algebraMap R K (r * d) * (algebraMap R K n / algebraMap R K d) =
          n • algebraMap R K r := by
        rw [Algebra.smul_def, map_mul]
        field_simp
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hi)
    have h3 : r * d = 0 := (Submodule.mem_bot R).1 (hcM h1)
    refine mul_ne_zero ?_ (nonZeroDivisors.ne_zero hd) h3
    rintro rfl
    exact hi0 (map_zero _)
  let v : HeightOneSpectrum R := ⟨M, hM.isPrime, hM0⟩
  have hva : v.valuation K (a v) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha0 v)
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v (e / a v) (by
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 hva)).2 (he v))
  have h1 : (d : R) ∈ c := by
    rw [hc]
    have h2 : algebraMap R K d * e = n • a v := by
      rw [Algebra.smul_def, ← hnd]
      field_simp [ha0 v]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (ha v))
  exact d.2 (hcM h1)

theorem cond_mul (h : Ord L N) {I : Submodule L K} {e : K}
    (he : e ∈ Submodule.span R (I : Set K)) : ∀ r : R, algebraMap R K (N * r) * e ∈ I := by
  induction he using Submodule.span_induction with
  | mem i hi => exact fun r => I.smul_mem ⟨_, h.cond r⟩ hi
  | zero =>
    intro r
    rw [mul_zero]
    exact I.zero_mem
  | add x y _ _ hx hy =>
    intro r
    rw [mul_add]
    exact I.add_mem (hx r) (hy r)
  | smul s x _ hx =>
    intro r
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_assoc N r s]
    exact hx (r * s)

/-- a module that is prime to the conductor comes from an idele -/
theorem idele_of_coprime (h : Ord L N) {I : Submodule L K} (h0 : ∃ i ∈ I, i ≠ 0)
    (hI1 : ∀ i ∈ I, i ∈ L) (hco : ∃ α ∈ I, ∃ β ∈ L, 1 = α + algebraMap R K N * β) :
    ∃ x : (FiniteAdeleRing R K)ˣ, Ph L x = I := by
  classical
  have hI : ∀ i ∈ I, ∃ r : R, algebraMap R K r = i := fun i hi => h.int i (hI1 i hi)
  have le1 : ∀ l ∈ L, ∀ v : HeightOneSpectrum R, v.valuation K l ≤ 1 := by
    intro l hl v
    obtain ⟨r, rfl⟩ := h.int l hl
    exact w_le v r
  choose a ha ha0 hmax using fun v => exists_max h0 hI v
  have va0 : ∀ v : HeightOneSpectrum R, v.valuation K (a v) ≠ 0 := fun v =>
    (Valuation.ne_zero_iff _).2 (ha0 v)
  have ha1 : ∀ v : HeightOneSpectrum R, v.valuation K (a v) ≤ 1 := fun v => le1 _ (hI1 _ (ha v)) v
  let f : ∀ v : HeightOneSpectrum R, v.adicCompletion K := fun v =>
    if v.valuation K (a v) = 1 then 1 else ((a v : K) : v.adicCompletion K)
  have f1 : ∀ v : HeightOneSpectrum R, v.valuation K (a v) = 1 → f v = 1 := fun v hv => if_pos hv
  have fv : ∀ v : HeightOneSpectrum R, Valued.v (f v) = v.valuation K (a v) := by
    intro v
    by_cases hv : v.valuation K (a v) = 1
    · rw [f1 v hv, hv, map_one]
    · have h1 : f v = ((a v : K) : v.adicCompletion K) := if_neg hv
      rw [h1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  obtain ⟨i₀, hi₀, hi₀0⟩ := id h0
  have hfin : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, v.valuation K (a v) = 1 := by
    have h1 : ({v : HeightOneSpectrum R | ¬ v.valuation K (a v) = 1}).Finite := by
      refine (HeightOneSpectrum.Support.finite R i₀⁻¹).subset fun v hv => ?_
      show 1 < v.valuation K i₀⁻¹
      rw [map_inv₀]
      have h2 : v.valuation K i₀ < 1 :=
        (hmax v i₀ hi₀).trans_lt (lt_of_le_of_ne (ha1 v) hv)
      exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hi₀0))).2 h2
    exact h1
  have hf : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      f v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    hfin.mono fun v hv => (fv v).le.trans hv.le
  obtain ⟨y, hy⟩ : ∃ y : FiniteAdeleRing R K, ∀ v, y v = f v := ⟨⟨f, hf⟩, fun v => rfl⟩
  have Vy : ∀ v, V v y = v.valuation K (a v) := by
    intro v
    unfold V
    rw [hy, fv]
  have hu : IsUnit y := by
    refine FiniteAdeleRing.isUnit_iff.2 ⟨fun v h1 => va0 v ?_, hfin.mono fun v hv => ?_⟩
    · rw [← Vy v]
      unfold V
      rw [h1, map_zero]
    · exact (Vy v).trans hv
  obtain ⟨x, rfl⟩ := hu
  refine ⟨x, ?_⟩
  have Vinv : ∀ v, V v ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
      v.valuation K (a v) = 1 := by
    intro v
    rw [← Vy v, ← V_mul, Units.inv_mul, V_one]
  obtain ⟨α, hα, β, hβ, hαβ⟩ := hco
  have hcop : ∀ v : HeightOneSpectrum R, ¬ v.valuation K (algebraMap R K N) = 1 →
      v.valuation K (a v) = 1 := by
    intro v hv
    by_contra h1
    have h2 : v.valuation K α < 1 := (hmax v α hα).trans_lt (lt_of_le_of_ne (ha1 v) h1)
    have h3 : v.valuation K (algebraMap R K N * β) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right' (le1 β hβ v)).trans_lt (lt_of_le_of_ne (w_le v N) hv)
    have h4 := Valuation.map_add_lt (v.valuation K) h2 h3
    rw [← hαβ, map_one] at h4
    exact lt_irrefl _ h4
  have hzero : ∀ v : HeightOneSpectrum R, ¬ v.valuation K (algebraMap R K N) = 1 → ∀ e : K,
      V v (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
        algebraMap K (FiniteAdeleRing R K) e - algebraMap K (FiniteAdeleRing R K) e) = 0 := by
    intro v hv e
    have e1 : ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
        algebraMap K (FiniteAdeleRing R K) e - algebraMap K (FiniteAdeleRing R K) e =
        ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
          (1 - (x : FiniteAdeleRing R K)) * algebraMap K (FiniteAdeleRing R K) e := by
      rw [mul_sub, mul_one, Units.inv_mul, sub_mul, one_mul]
    have e2 : V v (1 - (x : FiniteAdeleRing R K)) = 0 := by
      show Valued.v (1 - (x : FiniteAdeleRing R K) v) = 0
      rw [hy, f1 v (hcop v hv), sub_self, map_zero]
    rw [e1, V_mul, V_mul, e2, mul_zero, zero_mul]
  ext e
  rw [mem_Ph]
  constructor
  · intro he
    have h1 : ∀ v : HeightOneSpectrum R, v.valuation K e ≤ v.valuation K (a v) := by
      intro v
      have h2 := Lh_int h he v
      rw [V_mul, V_alg] at h2
      calc v.valuation K e = v.valuation K (a v) *
            (V v ((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) * v.valuation K e) := by
            rw [← mul_assoc, mul_comm (v.valuation K (a v)), Vinv v, one_mul]
        _ ≤ v.valuation K (a v) := mul_le_of_le_one_right' h2
    have hNe := cond_mul h (mem_span_of_val h0 hI ha ha0 h1) 1
    rw [mul_one] at hNe
    obtain ⟨l, hl, h3⟩ := (mem_Lh h).1 he
    obtain ⟨r, hr⟩ := int_of_val (k := e - l) h.ne (fun v => by
      by_cases hv : v.valuation K (algebraMap R K N) = 1
      · rw [hv]
        exact (Valuation.map_sub _ _ _).trans (max_le ((h1 v).trans (ha1 v)) (le1 l hl v))
      · rw [← V_alg v]
        have e3 : algebraMap K (FiniteAdeleRing R K) (e - l) =
            (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
              algebraMap K (FiniteAdeleRing R K) e - algebraMap K (FiniteAdeleRing R K) l) -
            (((x⁻¹ : (FiniteAdeleRing R K)ˣ) : FiniteAdeleRing R K) *
              algebraMap K (FiniteAdeleRing R K) e - algebraMap K (FiniteAdeleRing R K) e) := by
          rw [map_sub, sub_sub_sub_cancel_left]
        rw [e3]
        refine (V_sub v _ _).trans (max_le (h3 v) ?_)
        rw [hzero v hv e]
        exact zero_le')
    have heL : e ∈ L := by
      have e4 : e = l + algebraMap R K (N * r) := by rw [← hr, add_sub_cancel]
      rw [e4]
      exact L.add_mem hl (h.cond r)
    have e5 : e = (⟨e, heL⟩ : L) • α + (⟨β, hβ⟩ : L) • (algebraMap R K N * e) := by
      show e = e * α + β * (algebraMap R K N * e)
      calc e = e * 1 := (mul_one e).symm
        _ = e * (α + algebraMap R K N * β) := by rw [← hαβ]
        _ = _ := by ring
    rw [e5]
    exact I.add_mem (I.smul_mem _ hα) (I.smul_mem _ hNe)
  · intro he
    refine (mem_Lh h).2 ⟨e, hI1 e he, fun v => ?_⟩
    by_cases hv : v.valuation K (algebraMap R K N) = 1
    · rw [hv]
      refine (V_sub v _ _).trans (max_le ?_ ?_)
      · rw [V_mul, V_alg, ← Vinv v]
        exact mul_le_mul_right (hmax v e he) _
      · rw [V_alg]
        exact le1 e (hI1 e he) v
    · rw [hzero v hv e]
      exact zero_le'

end

/-! ### Invertible modules over an order are generated by one element modulo `N` -/

section
open TensorProduct

theorem gen_mod {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Invertible A M]
    (c : A) [Finite (A ⧸ Ideal.span {c})] :
    ∃ a : M, ∀ j : M, ∃ l : A, ∃ j' : M, j = l • a + c • j' := by
  let B := A ⧸ Ideal.span {c}
  have hfree : Module.Free B (B ⊗[A] M) := inferInstance
  obtain ⟨e⟩ := (Module.Invertible.free_iff_linearEquiv (R := B) (M := B ⊗[A] M)).1 hfree
  have hsurj : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  obtain ⟨a, ha⟩ := TensorProduct.mk_surjective A M B hsurj (e.symm 1)
  refine ⟨a, fun j => ?_⟩
  obtain ⟨l, hl⟩ := hsurj (e (TensorProduct.mk A B M 1 j))
  have h1 : TensorProduct.mk A B M 1 (j - l • a) = 0 := by
    apply e.injective
    rw [map_zero, map_sub, map_smul, ha, map_sub, ← hl]
    have h2 : e (l • e.symm 1) = algebraMap A B l := by
      rw [← algebraMap_smul B l (e.symm 1), map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul,
        mul_one]
    rw [h2, sub_self]
  have h3 : j - l • a ∈ (Ideal.span {c} : Ideal A) • (⊤ : Submodule A M) := by
    rw [← LinearMap.ker_tensorProductMk]
    exact h1
  rw [Submodule.ideal_span_singleton_smul] at h3
  obtain ⟨j', -, h4⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h3
  exact ⟨l, j', by rw [h4, add_sub_cancel]⟩

end

/-! ### Existence of ideles -/

section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {L : Subring K} {N : R}

theorem unit_ne (I : (Submodule L K)ˣ) : ∃ i ∈ (I : Submodule L K), i ≠ 0 := by
  by_contra h0
  have h1 : (I : Submodule L K) = ⊥ := (Submodule.eq_bot_iff _).2 fun i hi => by
    by_contra h2
    exact h0 ⟨i, hi, h2⟩
  have h2 := I.mul_inv
  rw [h1, Submodule.bot_mul] at h2
  have h3 : (1 : K) ∈ (1 : Submodule L K) := Submodule.one_le.1 le_rfl
  rw [← h2] at h3
  exact one_ne_zero ((Submodule.mem_bot L).1 h3)

theorem idele_exists (h : Ord L N) (hNL : algebraMap R K N ∈ L)
    [Finite (L ⧸ Ideal.span {(⟨algebraMap R K N, hNL⟩ : L)})] (I : (Submodule L K)ˣ) :
    ∃ (x : (FiniteAdeleRing R K)ˣ) (a : Kˣ),
      PhU h x = I * Units.map (Submodule.spanSingleton L).toMonoidHom a := by
  have key : ∃ a ∈ ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K), a ≠ 0 ∧
      ∀ j ∈ ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K), ∃ l : L,
        ∃ j' ∈ ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K), j = l.1 * a + algebraMap R K N * j' := by
    obtain ⟨a, ha⟩ := gen_mod (M := ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K))
      (⟨algebraMap R K N, hNL⟩ : L)
    by_cases ha0 : a.1 = 0
    · obtain ⟨b, hb, hb0⟩ := unit_ne I⁻¹
      refine ⟨b, hb, hb0, fun j hj => ?_⟩
      obtain ⟨l, j', h1⟩ := ha ⟨j, hj⟩
      refine ⟨0, j'.1, j'.2, ?_⟩
      have h2 : j = l.1 * a.1 + algebraMap R K N * j'.1 := congrArg Subtype.val h1
      rw [h2, ha0, mul_zero]
      show _ = (0 : K) * b + _
      rw [zero_mul]
    · refine ⟨a.1, a.2, ha0, fun j hj => ?_⟩
      obtain ⟨l, j', h1⟩ := ha ⟨j, hj⟩
      exact ⟨l, j'.1, j'.2, congrArg Subtype.val h1⟩
  obtain ⟨a, ha, ha0, hgen⟩ := key
  let u : Kˣ := Units.mk0 a ha0
  let I' : Submodule L K := (I : Submodule L K) * Submodule.span L {a}
  have hII : (I : Submodule L K) * ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K) = 1 := I.mul_inv
  have hsub : ∀ i ∈ (I : Submodule L K), i * a ∈ I' := fun i hi =>
    Submodule.mul_mem_mul hi (Submodule.mem_span_singleton_self a)
  have mem1 : ∀ z ∈ (1 : Submodule L K), z ∈ L := by
    intro z hz
    obtain ⟨l, rfl⟩ := Submodule.mem_one.1 hz
    exact l.2
  obtain ⟨x, hx⟩ := idele_of_coprime h (I := I') (by
    obtain ⟨i, hi, hi0⟩ := unit_ne I
    exact ⟨i * a, hsub i hi, mul_ne_zero hi0 ha0⟩) (by
    intro i hi
    refine mem1 i ?_
    rw [← hII]
    have h1 : Submodule.span L {a} ≤ ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K) :=
      (Submodule.span_singleton_le_iff_mem _ _).2 ha
    exact Submodule.mul_le.2 (fun m hm n hn => Submodule.mul_mem_mul hm (h1 hn)) hi) (by
    have h1 : (I : Submodule L K) * ((I⁻¹ : (Submodule L K)ˣ) : Submodule L K) ≤
        I' ⊔ Submodule.span L {algebraMap R K N} := by
      refine Submodule.mul_le.2 fun i hi j hj => ?_
      obtain ⟨l, j', hj', rfl⟩ := hgen j hj
      have h2 : i * j' ∈ L := mem1 _ (by rw [← hII]; exact Submodule.mul_mem_mul hi hj')
      have e : i * (l.1 * a + algebraMap R K N * j') =
          l • (i * a) + (⟨i * j', h2⟩ : L) • algebraMap R K N := by
        show _ = l.1 * (i * a) + i * j' * algebraMap R K N
        ring
      rw [e]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (hsub i hi))
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [hII] at h1
    obtain ⟨α, hα, γ, hγ, h2⟩ := Submodule.mem_sup.1 (Submodule.one_le.1 h1)
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hγ
    refine ⟨α, hα, β.1, β.2, ?_⟩
    rw [← h2, mul_comm (algebraMap R K N)]
    rfl)
  exact ⟨x, u, Units.ext hx⟩

end

/-! ### The theorem -/

section
open NumberField OMA.S_mo_155938 CommRing Submodule

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {j : E}

theorem order_int (hj : j ^ 2 = -1) (l : E) (hl : l ∈ order F E j) :
    ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = l := by
  have h1 : order F E j ≤ (algebraMap (𝓞 E) E).range := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨x, rfl⟩ | hy)
    · have h2 : IsIntegral ℤ (algebraMap F E (algebraMap (𝓞 F) F x)) :=
        x.2.map (algebraMap F E).toIntAlgHom
      exact ⟨⟨_, h2⟩, rfl⟩
    · rw [Set.mem_singleton_iff.1 hy]
      have h2 : IsIntegral ℤ j := IsIntegral.of_pow (n := 2) (by norm_num) (by
        rw [hj]
        exact isIntegral_one.neg)
      exact ⟨⟨_, h2⟩, rfl⟩
  exact h1 hl

theorem order_mul (hj : Algebra.adjoin F {j} = ⊤) (e : E) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : E) * e ∈ order F E j := by
  have he : e ∈ Algebra.adjoin F {j} := by
    rw [hj]
    exact Algebra.mem_top
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Int.cast_one, one_mul]
    exact Subring.subset_closure (Or.inr hx)
  | algebraMap f =>
    have hz : IsAlgebraic ℤ f := by
      first
      | exact (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (IsAlgebraic.of_finite ℚ f)
      | exact Algebra.IsAlgebraic.isAlgebraic f
    obtain ⟨n, hn, h1⟩ := hz.exists_integral_multiple
    refine ⟨n, hn, Subring.subset_closure (Or.inl ⟨⟨n • f, h1⟩, ?_⟩)⟩
    show algebraMap F E (n • f) = _
    rw [zsmul_eq_mul, map_mul, map_intCast]
  | add x y _ _ hx hy =>
    obtain ⟨n, hn, h1⟩ := hx
    obtain ⟨k, hk, h2⟩ := hy
    refine ⟨n * k, mul_ne_zero hn hk, ?_⟩
    have e1 : ((n * k : ℤ) : E) * (x + y) = (k : E) * ((n : E) * x) + (n : E) * ((k : E) * y) := by
      push_cast
      ring
    rw [e1]
    exact Subring.add_mem _ (Subring.mul_mem _ (intCast_mem _ k) h1)
      (Subring.mul_mem _ (intCast_mem _ n) h2)
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn, h1⟩ := hx
    obtain ⟨k, hk, h2⟩ := hy
    refine ⟨n * k, mul_ne_zero hn hk, ?_⟩
    have e1 : ((n * k : ℤ) : E) * (x * y) = ((n : E) * x) * ((k : E) * y) := by
      push_cast
      ring
    rw [e1]
    exact Subring.mul_mem _ h1 h2

theorem order_cond (hj : Algebra.adjoin F {j} = ⊤) : ∃ n : ℤ, n ≠ 0 ∧ ∀ r : 𝓞 E,
    (n : E) * algebraMap (𝓞 E) E r ∈ order F E j := by
  classical
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 E)).FG)
  choose n hn h1 using fun r : 𝓞 E => order_mul (F := F) hj (algebraMap (𝓞 E) E r)
  refine ⟨∏ r ∈ S, n r, Finset.prod_ne_zero_iff.2 fun r _ => hn r, fun r => ?_⟩
  have hr : r ∈ Submodule.span ℤ (S : Set (𝓞 E)) := by
    rw [hS]
    exact Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_coe.1 hx), Int.cast_mul, mul_right_comm, mul_comm]
    exact Subring.mul_mem _ (intCast_mem _ _) (h1 x)
  | zero =>
    rw [map_zero, mul_zero]
    exact Subring.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact Subring.add_mem _ hx hy
  | smul k x _ hx =>
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_left_comm]
    exact Subring.mul_mem _ (intCast_mem _ k) hx

theorem order_finite (hj : j ^ 2 = -1) {c : order F E j} {n : ℤ} (hn : n ≠ 0)
    (hc : c.1 = (n : E)) : Finite (order F E j ⧸ Ideal.span {c}) := by
  choose g hg using order_int (F := F) hj
  let φ : order F E j →ₗ[ℤ] 𝓞 E :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun l => g l.1 l.2
        map_zero' := by
          apply NumberField.RingOfIntegers.coe_injective
          rw [hg, map_zero]
          rfl
        map_add' := fun x y => by
          apply NumberField.RingOfIntegers.coe_injective
          rw [hg, map_add, hg, hg]
          rfl }
  have hφ : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    have h1 : g x.1 x.2 = g y.1 y.2 := hxy
    rw [← hg x.1 x.2, h1, hg]
  have h1 : Module.Finite ℤ (order F E j) := Module.Finite.of_injective φ hφ
  have h2 : Module.Finite ℤ (order F E j ⧸ Ideal.span {c}) :=
    Module.Finite.of_surjective
      (AddMonoidHom.toIntLinearMap (Ideal.Quotient.mk (Ideal.span {c})).toAddMonoidHom)
      Ideal.Quotient.mk_surjective
  refine Module.finite_of_fg_torsion _ fun x => ?_
  refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
  obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective x
  show n • Ideal.Quotient.mk (Ideal.span {c}) l = 0
  rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨l, Subtype.ext ?_⟩
  show ((n • l : order F E j) : E) = c.1 * l.1
  rw [hc, zsmul_eq_mul]
  push_cast
  rfl

theorem mem_lu {L : Subring E} (u : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    u ∈ (Units.map (localOrders E L).subtype.toMonoidHom).range ↔
      (u : FiniteAdeleRing (𝓞 E) E) ∈ Lh (𝓞 E) L ∧
        ((u⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) ∈ Lh (𝓞 E) L := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w.1.2, ?_⟩
    rw [← map_inv]
    exact (w⁻¹).1.2
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

theorem final (L : Subring E) {N : 𝓞 E} (h : Ord L N) (hNL : algebraMap (𝓞 E) E N ∈ L)
    [Finite (L ⧸ Ideal.span {(⟨algebraMap (𝓞 E) E N, hNL⟩ : L)})] :
    Nonempty ((AdeleRing (𝓞 E) E)ˣ ⧸ ringClassSubgroup E L ≃* Pic L) := by
  let sn : (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing (𝓞 E) E)ˣ :=
    Units.map (RingHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)).toMonoidHom
  let Ψ : (AdeleRing (𝓞 E) E)ˣ →* Pic L := (unitsToPic L E).comp ((PhU h).comp sn)
  have hspan : ∀ a : Eˣ, unitsToPic L E (Units.map (spanSingleton L).toMonoidHom a) = 1 := by
    intro a
    have h1 : Units.map (spanSingleton L).toMonoidHom a ∈ (unitsToPic L E).ker := by
      rw [ker_unitsToPic]
      exact ⟨a, rfl⟩
    exact h1
  have hsurj : Function.Surjective Ψ := by
    intro p
    have h1 : p ∈ (unitsToPic L E).range := by
      rw [range_unitsToPic, relPic_eq_top]
      exact Subgroup.mem_top _
    obtain ⟨I, rfl⟩ := h1
    obtain ⟨x, a, hx⟩ := idele_exists h hNL I
    let X : (AdeleRing (𝓞 E) E)ˣ :=
      ⟨((1 : InfiniteAdeleRing E), (x : FiniteAdeleRing (𝓞 E) E)),
        ((1 : InfiniteAdeleRing E), ((x⁻¹ : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E)),
        Prod.ext (one_mul _) x.mul_inv, Prod.ext (one_mul _) x.inv_mul⟩
    refine ⟨X, ?_⟩
    have h2 : sn X = x := Units.ext rfl
    show unitsToPic L E (PhU h (sn X)) = _
    rw [h2, hx, map_mul, hspan, mul_one]
  have hsn : ∀ a : Eˣ, sn (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a) =
      Units.map (algebraMap E (FiniteAdeleRing (𝓞 E) E)).toMonoidHom a := fun a => Units.ext rfl
  have hker : Ψ.ker = ringClassSubgroup E L := by
    apply le_antisymm
    · intro X hX
      have h1 : PhU h (sn X) ∈ (unitsToPic L E).ker := hX
      rw [ker_unitsToPic] at h1
      obtain ⟨a, ha⟩ := h1
      let A : (AdeleRing (𝓞 E) E)ˣ := Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom a
      have h2 : PhU h (sn (A⁻¹ * X)) = 1 := by
        rw [map_mul, map_inv, map_mul, map_inv, hsn, PhU_alg, ← ha]
        exact inv_mul_cancel _
      have h3 : A⁻¹ * X ∈ localUnits E L := (mem_lu _).2 ((PhU_ker h _).1 h2)
      have h4 : A * (A⁻¹ * X) ∈ ringClassSubgroup E L := Subgroup.mul_mem_sup ⟨a, rfl⟩ h3
      rwa [mul_inv_cancel_left] at h4
    · refine sup_le ?_ ?_
      · rintro _ ⟨a, rfl⟩
        show unitsToPic L E (PhU h (sn _)) = 1
        rw [hsn, PhU_alg, hspan]
      · intro X hX
        have h1 : PhU h (sn X) = 1 := (PhU_ker h _).2 ((mem_lu _).1 hX)
        show unitsToPic L E (PhU h (sn X)) = 1
        rw [h1, map_one]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Ψ hsurj)⟩

theorem thm (hj : j ^ 2 = -1) (hj' : Algebra.adjoin F {j} = ⊤) :
    Nonempty ((AdeleRing (𝓞 E) E)ˣ ⧸ ringClassSubgroup E (order F E j) ≃* Pic (order F E j)) := by
  obtain ⟨n, hn, h1⟩ := order_cond (F := F) hj'
  have e : algebraMap (𝓞 E) E (n : 𝓞 E) = (n : E) := map_intCast _ _
  have hN : (n : 𝓞 E) ≠ 0 := Int.cast_ne_zero.2 hn
  have h : Ord (order F E j) (n : 𝓞 E) := by
    refine ⟨order_int hj, hN, fun r => ?_⟩
    rw [map_mul, e]
    exact h1 r
  have hNL : algebraMap (𝓞 E) E (n : 𝓞 E) ∈ order F E j := by
    rw [e]
    exact intCast_mem _ n
  have : Finite (order F E j ⧸ Ideal.span {(⟨algebraMap (𝓞 E) E (n : 𝓞 E), hNL⟩ : order F E j)}) :=
    order_finite hj hn e
  exact final _ h hNL

end

end OMA.Idl

theorem OMA.solution : type_of% @OMA.S_mo_155938.main := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hj hj' => OMA.Idl.thm hj hj'
