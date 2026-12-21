import OMAStatements.S_mo_414916

namespace P414916
open OMA.S_mo_414916

theorem mk_add_lat (τ : ℂ) (w l : ℂ) (hl : l ∈ lattice τ) :
    (QuotientAddGroup.mk (w + l) : Torus τ) = QuotientAddGroup.mk w := by
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff l).2 hl, add_zero]

theorem int_mem (τ : ℂ) (m n : ℤ) : (m : ℂ) + (n : ℂ) * τ ∈ lattice τ := by
  have h1 : (1 : ℂ) ∈ lattice τ := by
    show (1 : ℂ) ∈ AddSubgroup.closure ({1, τ} : Set ℂ)
    exact AddSubgroup.subset_closure (by simp)
  have h2 : τ ∈ lattice τ := by
    show τ ∈ AddSubgroup.closure ({1, τ} : Set ℂ)
    exact AddSubgroup.subset_closure (by simp)
  have e : (m : ℂ) + (n : ℂ) * τ = m • (1 : ℂ) + n • τ := by
    simp [zsmul_eq_mul]
  rw [e]
  exact add_mem (zsmul_mem h1 m) (zsmul_mem h2 n)

theorem hol_const (τ : ℂ) (hτ : 0 < τ.im) (f : Torus τ → ℂ) (hf : IsHol τ f) (z w : ℂ) :
    f (QuotientAddGroup.mk z) = f (QuotientAddGroup.mk w) := by
  have hd : Differentiable ℂ (fun z : ℂ => f (QuotientAddGroup.mk z)) := hf
  have hc : Continuous (fun z : ℂ => f (QuotientAddGroup.mk z)) := hd.continuous
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) := by
    apply (isCompact_Icc.prod isCompact_Icc).image
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hB : Bornology.IsBounded
      (Set.range (fun z : ℂ => f (QuotientAddGroup.mk z))) := by
    apply (hK.image hc).isBounded.subset
    rintro _ ⟨z, rfl⟩
    have hne : τ.im ≠ 0 := ne_of_gt hτ
    have hz0 : z = ((z.re - z.im / τ.im * τ.re : ℝ) : ℂ) + ((z.im / τ.im : ℝ) : ℂ) * τ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, zero_add, add_zero]
        rw [div_mul_cancel₀ _ hne]
    obtain ⟨a, b, hz⟩ : ∃ a b : ℝ, z = (a : ℂ) + (b : ℂ) * τ := ⟨_, _, hz0⟩
    have hsplit : z = (((Int.fract a : ℝ) : ℂ) + ((Int.fract b : ℝ) : ℂ) * τ) +
        (((⌊a⌋ : ℤ) : ℂ) + ((⌊b⌋ : ℤ) : ℂ) * τ) := by
      rw [hz]
      unfold Int.fract
      push_cast
      ring
    refine ⟨((Int.fract a : ℝ) : ℂ) + ((Int.fract b : ℝ) : ℂ) * τ,
      Set.mem_image_of_mem (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ)
        (Set.mk_mem_prod (Set.mem_Icc.2 ⟨Int.fract_nonneg a, (Int.fract_lt_one a).le⟩)
          (Set.mem_Icc.2 ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩)), ?_⟩
    show f (QuotientAddGroup.mk (((Int.fract a : ℝ) : ℂ) + ((Int.fract b : ℝ) : ℂ) * τ)) =
      f (QuotientAddGroup.mk z)
    rw [hsplit, mk_add_lat τ _ _ (int_mem τ ⌊a⌋ ⌊b⌋)]
  exact Differentiable.apply_eq_apply_of_bounded hd hB z w

end P414916

open P414916 in
theorem OMA.solution : type_of% @OMA.S_mo_414916.main := by
  intro τ hτ
  refine ⟨⟨fun _ => 0, ?_, ?_⟩, ?_⟩
  · exact differentiable_const (0 : ℂ)
  · intro g hg hg0
    refine ⟨fun _ => 0, ?_, ?_⟩
    · exact differentiable_const (0 : ℂ)
    · funext x
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
      have h := hol_const τ hτ g hg z 0
      simp only [h, QuotientAddGroup.mk_zero, hg0, mul_zero]
  · rintro ⟨F, hF, -, hd⟩
    apply hd
    have hconst : (fun z : ℂ => F (QuotientAddGroup.mk z)) =
        fun _ => F (QuotientAddGroup.mk 0) := by
      funext z
      exact hol_const τ hτ F hF z 0
    rw [hconst]
    exact deriv_const _ _
