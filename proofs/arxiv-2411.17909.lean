import OMAStatements.S_arxiv_2411_17909

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17909.main := by
  intro I hI _
  show I.IsWF ↔ ((fun p : ℕ × ℝ ↦ ((p.1 : ℝ) - 1 + p.2) / (p.1 : ℝ)) ''
    (Set.Ici 1 ×ˢ ((AddSubmonoid.closure I : Set ℝ) ∩ Set.Icc 0 1))).IsWF
  constructor
  · intro hwf
    have hpwo : I.IsPWO := hwf.isPWO
    have hcl : (AddSubmonoid.closure I : Set ℝ).IsPWO :=
      hpwo.addSubmonoid_closure (fun x hx => (hI hx).1.le)
    have hS : ((AddSubmonoid.closure I : Set ℝ) ∩ Set.Icc 0 1).IsPWO :=
      hcl.mono Set.inter_subset_left
    have hN : (Set.Ici (1 : ℕ)).IsPWO := (Set.IsWF.of_wellFoundedLT _).isPWO
    refine ((hN.prod hS).image_of_monotoneOn ?_).isWF
    rintro ⟨n, f⟩ ⟨hn, -, hf0, hf1⟩ ⟨n', f'⟩ ⟨hn', -, hf0', hf1'⟩ hle
    obtain ⟨hnn, hff⟩ := Prod.mk_le_mk.mp hle
    show ((n : ℝ) - 1 + f) / (n : ℝ) ≤ ((n' : ℝ) - 1 + f') / (n' : ℝ)
    have hn1 : (1 : ℝ) ≤ n := by
      have := Set.mem_Ici.mp hn
      exact_mod_cast this
    have hn1' : (1 : ℝ) ≤ n' := by
      have := Set.mem_Ici.mp hn'
      exact_mod_cast this
    have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hff (show (0 : ℝ) ≤ n' by linarith),
      mul_nonneg (sub_nonneg.2 hnn') (sub_nonneg.2 hf1')]
  · intro hwf
    refine hwf.mono ?_
    intro x hx
    refine ⟨(1, x), ⟨Set.mem_Ici.2 le_rfl, AddSubmonoid.subset_closure hx, (hI hx).1.le, (hI hx).2⟩, ?_⟩
    simp
