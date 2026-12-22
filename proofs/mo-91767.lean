import OMAStatements.S_mo_91767

namespace OMA.S_mo_91767

/-- The one-dimensional DG algebra `ℚ` in degree `0` with zero differential. -/
noncomputable def d294_D : DGData 1 where
  d := 0
  d_sq := by simp
  μ := LinearMap.mul ℚ (Fin 1 → ℚ)
  μ_assoc := by
    intro x y z
    simp [mul_assoc]
  deg := fun _ => 0
  d_deg := by
    intro i k _
    simp
  leibniz := by
    intro i j
    simp

theorem d294_no_ops (ops : AInfOps d294_D) : False := by
  have hzero : ∀ (n : ℕ) (xs : Fin n → (Fin 1 → ℚ)) (i : Fin n), xs i = 0 →
      ops.mops n xs = 0 := by
    intro n xs i hi
    have h := ops.multilinear_smul n i xs 0 (xs i)
    rw [zero_smul, zero_smul, Function.update_eq_self_iff.2 hi.symm] at h
    exact h
  have h1 : ∀ xs : Fin 1 → (Fin 1 → ℚ), ops.mops 1 xs = 0 := ops.minimal
  have h1' : ∀ xs : Fin (0 + (1 + 0)) → (Fin 1 → ℚ), ops.mops (0 + (1 + 0)) xs = 0 :=
    ops.minimal
  have hz : ∀ (n1 n3 : ℕ) (a : Fin n1 → (Fin 1 → ℚ)) (c : Fin n3 → (Fin 1 → ℚ)),
      ops.mops (n1 + (1 + n3))
        (Fin.append a (Fin.append (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) c)) = 0 := by
    intro n1 n3 a c
    apply hzero _ _ (Fin.natAdd n1 (Fin.castAdd n3 (0 : Fin 1)))
    rw [Fin.append_right, Fin.append_left]
  have hAc : ∀ (a b : ℕ) (v : Fin 1 → ℚ),
      (Fin.append (fun _ : Fin a => v) (fun _ : Fin b => v)) = fun _ => v := by
    intro a b v
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have he : (Pi.single 0 1 : Fin 1 → ℚ) * Pi.single 0 1 = Pi.single 0 1 := by
    funext i
    fin_cases i
    simp
  have hm2 : ops.mops 2 (fun _ => Pi.single 0 1) = Pi.single 0 1 := by
    have h := ops.prod_homotopy 0 0
    have hd : d294_D.d = 0 := rfl
    rw [hd, LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h
    have hv : (![Pi.single 0 1, Pi.single 0 1] : Fin 2 → (Fin 1 → ℚ)) =
        fun _ => Pi.single 0 1 := by
      funext i
      fin_cases i <;> rfl
    rw [hv] at h
    rw [h]
    exact he
  have hm2a : ops.mops (0 + (1 + 1)) (fun _ => Pi.single 0 1) = Pi.single 0 1 := hm2
  have hm2b : ops.mops (1 + (1 + 0)) (fun _ => Pi.single 0 1) = Pi.single 0 1 := hm2
  have hdeg : ∀ i, d294_D.deg i = 0 := fun _ => rfl
  have hz20 : ∀ (a : Fin 2 → (Fin 1 → ℚ)) (c : Fin 0 → (Fin 1 → ℚ)),
      ops.mops 3 (Fin.append a (Fin.append (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) c)) = 0 :=
    fun a c => hz 2 0 a c
  have hz11 : ∀ (a : Fin 1 → (Fin 1 → ℚ)) (c : Fin 1 → (Fin 1 → ℚ)),
      ops.mops 3 (Fin.append a (Fin.append (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) c)) = 0 :=
    fun a c => hz 1 1 a c
  have hz02 : ∀ (a : Fin 0 → (Fin 1 → ℚ)) (c : Fin 2 → (Fin 1 → ℚ)),
      ops.mops 3 (Fin.append a (Fin.append (fun _ : Fin 1 => (0 : Fin 1 → ℚ)) c)) = 0 :=
    fun a c => hz 0 2 a c
  have hc1 : ∀ (a : Fin 1 → (Fin 1 → ℚ)) (c : Fin 0 → (Fin 1 → ℚ)), (∀ i, a i = Pi.single 0 1) →
      ops.mops 2 (Fin.append a (Fin.append (fun _ : Fin 1 => (Pi.single 0 1 : Fin 1 → ℚ)) c)) =
        Pi.single 0 1 := by
    intro a c ha
    have : (Fin.append a (Fin.append (fun _ : Fin 1 => (Pi.single 0 1 : Fin 1 → ℚ)) c) :
        Fin (1 + (1 + 0)) → (Fin 1 → ℚ)) = fun _ => Pi.single 0 1 := by
      funext i
      fin_cases i
      · exact ha 0
      · rfl
    exact (congrArg (ops.mops (1 + (1 + 0))) this).trans hm2b
  have hc2 : ∀ (a : Fin 0 → (Fin 1 → ℚ)) (c : Fin 1 → (Fin 1 → ℚ)), (∀ i, c i = Pi.single 0 1) →
      ops.mops 2 (Fin.append a (Fin.append (fun _ : Fin 1 => (Pi.single 0 1 : Fin 1 → ℚ)) c)) =
        Pi.single 0 1 := by
    intro a c hc
    have : (Fin.append a (Fin.append (fun _ : Fin 1 => (Pi.single 0 1 : Fin 1 → ℚ)) c) :
        Fin (0 + (1 + 1)) → (Fin 1 → ℚ)) = fun _ => Pi.single 0 1 := by
      funext i
      fin_cases i
      · rfl
      · exact hc 0
    exact (congrArg (ops.mops (0 + (1 + 1))) this).trans hm2a
  have hrel := ops.ainf_relations 3 (fun _ => 0)
  simp only [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrel
  simp [insertionTerm, h1, h1', hz, hz20, hz11, hz02, hm2, hm2a, hm2b, hAc, hdeg,
    Finset.filter_singleton, hc1, hc2] at hrel

end OMA.S_mo_91767

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_91767.main) := by
  intro h
  obtain ⟨ops, _⟩ := h 1 OMA.S_mo_91767.d294_D
  exact OMA.S_mo_91767.d294_no_ops ops
