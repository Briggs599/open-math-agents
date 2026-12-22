import OMAStatements.S_mo_424095

namespace OMA.S_mo_424095

open scoped ComplexConjugate

theorem d212_cm (z : ℂ) (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', hz]
  simp

theorem d212_mc (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', hz]
  simp

theorem d212_memA (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ = 1) :
    (z * conj w, w) ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, Complex.norm_conj, hw, mul_one]
  exact max_eq_right hz

theorem d212_memB (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) :
    (u, conj u * v) ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_mk, norm_mul, Complex.norm_conj, hu, one_mul]
  exact max_eq_left hv

noncomputable def d212_fA (x : D × U) : S3 :=
  ⟨(x.1.val * conj x.2.val, x.2.val),
    d212_memA _ _ (mem_closedBall_zero_iff.mp x.1.2) (mem_sphere_zero_iff_norm.mp x.2.2)⟩

noncomputable def d212_fB (y : U × D) : S3 :=
  ⟨(y.1.val, conj y.1.val * y.2.val),
    d212_memB _ _ (mem_sphere_zero_iff_norm.mp y.1.2) (mem_closedBall_zero_iff.mp y.2.2)⟩

noncomputable def d212_f : (D × U) ⊕ (U × D) → S3 := Sum.elim d212_fA d212_fB

theorem d212_contA : Continuous d212_fA := by
  unfold d212_fA
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem d212_contB : Continuous d212_fB := by
  unfold d212_fB
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))

theorem d212_cont : Continuous d212_f := d212_contA.sumElim d212_contB

theorem d212_surj : Function.Surjective d212_f := by
  rintro ⟨⟨a, b⟩, hp⟩
  have hmax : max ‖a‖ ‖b‖ = 1 := by
    have := mem_sphere_zero_iff_norm.mp hp
    rwa [Prod.norm_mk] at this
  have ha : ‖a‖ ≤ 1 := le_of_le_of_eq (le_max_left _ _) hmax
  have hb : ‖b‖ ≤ 1 := le_of_le_of_eq (le_max_right _ _) hmax
  by_cases hb1 : ‖b‖ = 1
  · refine ⟨Sum.inl (⟨a * b, ?_⟩, ⟨b, ?_⟩), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, hb1, mul_one]
      exact ha
    · exact mem_sphere_zero_iff_norm.mpr hb1
    · apply Subtype.ext
      show (a * b * conj b, b) = (a, b)
      rw [mul_assoc, d212_mc b hb1, mul_one]
  · have ha1 : ‖a‖ = 1 := by
      rcases max_choice ‖a‖ ‖b‖ with h | h
      · rw [← h]; exact hmax
      · exact absurd (h.symm.trans hmax) hb1
    refine ⟨Sum.inr (⟨a, ?_⟩, ⟨a * b, ?_⟩), ?_⟩
    · exact mem_sphere_zero_iff_norm.mpr ha1
    · rw [mem_closedBall_zero_iff, norm_mul, ha1, one_mul]
      exact hb
    · apply Subtype.ext
      show (a, conj a * (a * b)) = (a, b)
      rw [← mul_assoc, d212_cm a ha1, one_mul]

theorem d212_injA : Function.Injective (fun x => d212_f (.inl x)) := by
  rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ ⟨⟨z', hz'⟩, ⟨w', hw'⟩⟩ h
  have h' := congrArg Subtype.val h
  simp only [d212_f, Sum.elim_inl, d212_fA, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  rw [← h2] at h1
  have e : z = z' := by
    have := congrArg (· * w) h1
    simp only [mul_assoc, d212_cm w hw1, mul_one] at this
    exact this
  subst e
  subst h2
  rfl

theorem d212_injB : Function.Injective (fun y => d212_f (.inr y)) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
  have h' := congrArg Subtype.val h
  simp only [d212_f, Sum.elim_inr, d212_fB, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  rw [← h1] at h2
  have e : v = v' := by
    have := congrArg (u * ·) h2
    simp only [← mul_assoc, d212_mc u hu1, one_mul] at this
    exact this
  subst e
  subst h1
  rfl

theorem d212_glue (x : D × U) (y : U × D) :
    d212_f (.inl x) = d212_f (.inr y) ↔
      ‖x.1.val‖ = 1 ∧ y.1.val = x.1.val * conj x.2.val ∧ y.2.val = x.1.val := by
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := x
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := y
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  show d212_fA _ = d212_fB _ ↔ ‖z‖ = 1 ∧ u = z * conj w ∧ v = z
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simp only [d212_fA, d212_fB, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    refine ⟨?_, h1.symm, ?_⟩
    · have := congrArg norm h1
      rw [norm_mul, Complex.norm_conj, hw1, mul_one, hu1] at this
      exact this
    · have e : v = u * w := by
        rw [h2, ← mul_assoc, d212_mc u hu1, one_mul]
      rw [e, ← h1, mul_assoc, d212_cm w hw1, mul_one]
  · rintro ⟨hz1, h1, h2⟩
    apply Subtype.ext
    show (z * conj w, w) = (u, conj u * v)
    rw [h1, h2, map_mul, Complex.conj_conj, mul_comm (conj z) w, mul_assoc, d212_cm z hz1, mul_one]

theorem d212_all : type_of% @main :=
  ⟨d212_f, IsClosedMap.isQuotientMap d212_cont.isClosedMap d212_cont d212_surj,
    d212_injA, d212_injB, d212_glue⟩

end OMA.S_mo_424095

theorem OMA.solution : type_of% @OMA.S_mo_424095.main := OMA.S_mo_424095.d212_all
