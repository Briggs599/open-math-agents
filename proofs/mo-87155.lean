import OMAStatements.S_mo_87155

namespace OMA.D263M87155
open OMA.S_mo_87155 Polynomial Filter

noncomputable section

/-! Own proof (lane D263). Primes of `R`: either the kernel of a coordinate `s ↦ s n`
(when the idempotent `e n` is not in the prime) or they contain `ker axis` and then come
from primes of `ℚ[X]`. -/

def sn (n : ℕ) : R →+* ℚ where
  toFun r := r.val.2 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def e (n : ℕ) : R := ⟨(0, fun m => if m = n then 1 else 0), by
  show ∀ᶠ m in atTop, (if m = n then (1 : ℚ) else 0) = (0 : ℚ[X]).eval 0
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [if_neg (by omega), eval_zero]⟩

def cN (N : ℕ) : R := ⟨(0, fun m => if m < N then 1 else 0), by
  show ∀ᶠ m in atTop, (if m < N then (1 : ℚ) else 0) = (0 : ℚ[X]).eval 0
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [if_neg (by omega), eval_zero]⟩

def wn (n : ℕ) : R := ⟨(1, fun m => if m = n then 0 else 1), by
  show ∀ᶠ m in atTop, (if m = n then (0 : ℚ) else 1) = (1 : ℚ[X]).eval 0
  filter_upwards [eventually_gt_atTop n] with m hm
  rw [if_neg (by omega), eval_one]⟩

theorem axis_surj : Function.Surjective axis := fun f =>
  ⟨⟨(f, fun _ => f.eval 0), Eventually.of_forall fun _ => rfl⟩, rfl⟩

theorem origin_surj : Function.Surjective origin := fun q =>
  ⟨⟨(C q, fun _ => q), Eventually.of_forall fun _ => by simp⟩, by
    show (C q).eval 0 = q
    simp⟩

theorem sn_surj (n : ℕ) : Function.Surjective (sn n) := fun q =>
  ⟨⟨(C q, fun _ => q), Eventually.of_forall fun _ => by simp⟩, rfl⟩

theorem v_mem_y : v ∈ y.asIdeal := by
  show origin v = 0
  show (X : ℚ[X]).eval 0 = 0
  simp

theorem wn_ker (n : ℕ) : wn n ∈ RingHom.ker (sn n) := by
  show (if n = n then (0 : ℚ) else 1) = 0
  simp

theorem wn_not_y (n : ℕ) : wn n ∉ y.asIdeal := by
  show ¬ origin (wn n) = 0
  show ¬ (1 : ℚ[X]).eval 0 = 0
  simp

theorem ker_sn_not_le (n : ℕ) : ¬ RingHom.ker (sn n) ≤ y.asIdeal := fun h =>
  wn_not_y n (h (wn_ker n))

theorem lemA (p : Ideal R) [hp : p.IsPrime] (n : ℕ) (hn : e n ∉ p) :
    p = RingHom.ker (sn n) := by
  have hmax : (RingHom.ker (sn n)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (sn_surj n)
  refine (hmax.eq_of_le hp.ne_top ?_).symm
  intro r hr
  have hr' : r.val.2 n = 0 := hr
  have h0 : e n * r = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · show (0 : ℚ[X]) * r.val.1 = 0
      rw [zero_mul]
    · funext m
      show (if m = n then (1 : ℚ) else 0) * r.val.2 m = 0
      split_ifs with h
      · rw [h, hr', mul_zero]
      · rw [zero_mul]
  have hmem : e n * r ∈ p := by rw [h0]; exact p.zero_mem
  exact (hp.mem_or_mem hmem).resolve_left hn

theorem cN_mem (p : Ideal R) (h : ∀ n, e n ∈ p) : ∀ N, cN N ∈ p := by
  intro N
  induction N with
  | zero =>
    have : cN 0 = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · funext m
        show (if m < 0 then (1 : ℚ) else 0) = 0
        simp
    rw [this]
    exact p.zero_mem
  | succ N ih =>
    have : cN (N + 1) = cN N + e N := by
      apply Subtype.ext
      apply Prod.ext
      · show (0 : ℚ[X]) = 0 + 0
        rw [add_zero]
      · funext m
        show (if m < N + 1 then (1 : ℚ) else 0) =
          (if m < N then (1 : ℚ) else 0) + (if m = N then 1 else 0)
        by_cases h1 : m < N
        · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
        · by_cases h2 : m = N
          · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
          · rw [if_neg (by omega), if_neg h1, if_neg h2, add_zero]
    rw [this]
    exact p.add_mem ih (h N)

theorem lemB (p : Ideal R) (h : ∀ n, e n ∈ p) : RingHom.ker axis ≤ p := by
  intro r hr
  have hr1 : r.val.1 = 0 := hr
  have hev : ∀ᶠ m in atTop, r.val.2 m = 0 := by
    filter_upwards [r.2] with m hm
    rw [hm, hr1, eval_zero]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have : r = r * cN N := by
    apply Subtype.ext
    apply Prod.ext
    · show r.val.1 = r.val.1 * 0
      rw [mul_zero, hr1]
    · funext m
      show r.val.2 m = r.val.2 m * (if m < N then (1 : ℚ) else 0)
      split_ifs with hm
      · rw [mul_one]
      · rw [hN m (by omega), zero_mul]
  rw [this]
  exact p.mul_mem_left r (cN_mem p h N)

theorem y_eq : y.asIdeal = Ideal.comap axis (RingHom.ker (evalRingHom (0 : ℚ))) := by
  show RingHom.ker origin = _
  rw [RingHom.comap_ker]
  rfl

/-- A prime below `y` contains `ker axis`. -/
theorem lemM (p : Ideal R) [hp : p.IsPrime] (hle : p ≤ y.asIdeal) : RingHom.ker axis ≤ p := by
  apply lemB
  intro n
  by_contra hn
  have := lemA p n hn
  rw [this] at hle
  exact ker_sn_not_le n hle

/-- A prime below `y` containing an element with nonzero image under `axis` is `y`. -/
theorem lemL (p : Ideal R) [hp : p.IsPrime] (hle : p ≤ y.asIdeal) (r : R) (hr : r ∈ p)
    (hr0 : axis r ≠ 0) : p = y.asIdeal := by
  have hker := lemM p hle
  have hP : (Ideal.map axis p).IsPrime := Ideal.map_isPrime_of_surjective axis_surj hker
  have hne : Ideal.map axis p ≠ ⊥ := by
    intro h
    apply hr0
    have : axis r ∈ Ideal.map axis p := Ideal.mem_map_of_mem _ hr
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  have hmax := hP.isMaximal hne
  have hle' : Ideal.map axis p ≤ RingHom.ker (evalRingHom (0 : ℚ)) := by
    rw [Ideal.map_le_iff_le_comap, ← y_eq]
    exact hle
  have hneT : RingHom.ker (evalRingHom (0 : ℚ)) ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker]
    simp
  have heq := hmax.eq_of_le hneT hle'
  have hcm : Ideal.comap axis (Ideal.map axis p) = p := by
    rw [Ideal.comap_map_of_surjective _ axis_surj]
    refine sup_eq_left.2 ?_
    intro x hx
    exact hker hx
  rw [← hcm, heq, ← y_eq]

def p0 : PrimeSpectrum R := ⟨RingHom.ker axis, RingHom.ker_isPrime _⟩

theorem part3 : ∀ p : ClosedPart, p.val ≤ y → p.val = y := by
  intro p hle
  apply PrimeSpectrum.ext
  haveI := p.val.isPrime
  refine lemL p.val.asIdeal hle v p.2 ?_
  show (X : ℚ[X]) ≠ 0
  exact X_ne_zero

def kp (n : ℕ) : PrimeSpectrum R := ⟨RingHom.ker (sn n), RingHom.ker_isPrime _⟩

theorem mainProof :
    y.asIdeal.IsMaximal ∧
    (∃! p : PrimeSpectrum R, p < y) ∧
    (∀ p : ClosedPart, p.val ≤ y → p.val = y) ∧
    Subsingleton (Sections ClosedPart (fun p => p.val)) ∧
    Nontrivial (Sections LocalPart (fun p => p.val.val)) := by
  refine ⟨RingHom.ker_isMaximal_of_surjective _ origin_surj, ?_, part3, ?_, ?_⟩
  · refine ⟨p0, ?_, ?_⟩
    · refine lt_of_le_of_ne ?_ ?_
      · intro r hr
        show origin r = 0
        show (axis r).eval 0 = 0
        rw [show axis r = 0 from hr, eval_zero]
      · intro h
        have hv : v ∈ p0.asIdeal := by rw [h]; exact v_mem_y
        have : (X : ℚ[X]) = 0 := hv
        exact X_ne_zero this
    · intro p hp
      haveI := p.isPrime
      have hle : p.asIdeal ≤ y.asIdeal := le_of_lt hp
      apply PrimeSpectrum.ext
      apply le_antisymm
      · intro r hr
        by_contra hr0
        have := lemL p.asIdeal hle r hr hr0
        exact (ne_of_lt hp) (PrimeSpectrum.ext this)
      · exact lemM p.asIdeal hle
  · have hz : ∀ f : Sections ClosedPart (fun p => p.val), f.val = 0 := by
      intro f
      have hY : f.val ⟨y, v_mem_y⟩ = 0 := by
        obtain ⟨r, hr, hloc⟩ := f.2.1 ⟨y, v_mem_y⟩
        have hr' : (axis r).eval 0 ≠ 0 := hr
        have hev : ∀ᶠ m in atTop, r.val.2 m ≠ 0 := by
          filter_upwards [r.2] with m hm
          rw [hm]
          exact hr'
        obtain ⟨n, hn⟩ := hev.exists
        have hq : v ∈ (kp n).asIdeal := by
          show (0 : ℕ → ℚ) n = 0
          rfl
        have h1 := hloc ⟨kp n, hq⟩ hn
        have h2 : f.val ⟨kp n, hq⟩ = 0 := by
          refine f.2.2 ⟨kp n, hq⟩ ?_
          intro h
          have : RingHom.ker (sn n) = y.asIdeal := congrArg PrimeSpectrum.asIdeal h
          exact ker_sn_not_le n this.le
        rw [← h1, h2]
      funext p
      by_cases hp : p.val = y
      · have : p = ⟨y, v_mem_y⟩ := Subtype.ext hp
        rw [this, hY]
        rfl
      · exact f.2.2 p hp
    exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩
  · classical
    have hall : ∀ q : LocalPart, q.val.val = y := fun q => part3 q.val q.2
    let z : Sections LocalPart (fun p => p.val.val) :=
      ⟨fun _ => 0, fun p => ⟨1, fun h => p.val.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h),
        fun _ _ => rfl⟩,
        fun _ _ => rfl⟩
    let o : Sections LocalPart (fun p => p.val.val) :=
      ⟨fun p => if p.val.val = y then 1 else 0,
        fun p => ⟨1, fun h => p.val.val.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h),
          fun q _ => (if_pos (hall q)).trans (if_pos (hall p)).symm⟩,
        fun p hp => if_neg hp⟩
    have pt : LocalPart := ⟨⟨y, v_mem_y⟩, le_rfl⟩
    refine nontrivial_of_ne o z ?_
    intro h
    have := congrFun (congrArg Subtype.val h) pt
    simp only [o, z, if_pos (hall pt)] at this
    exact one_ne_zero this

end

end OMA.D263M87155

theorem OMA.solution : type_of% @OMA.S_mo_87155.main := OMA.D263M87155.mainProof
