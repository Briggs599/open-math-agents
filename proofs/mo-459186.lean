import OMAStatements.S_mo_459186

namespace OMA.S_mo_459186

open Matrix
open scoped TensorProduct commutatorElement

theorem d459_mulval {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : SpecialLinearGroup ι R) : (A * B).val = A.val * B.val := rfl

theorem d459_oneval {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : SpecialLinearGroup ι R).val = 1 := rfl

theorem d459_tval {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (s : R) :
    (SpecialLinearGroup.transvection hab s).val = 1 + Matrix.single a b s := rfl

theorem d459_dval {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (x : F) (hx : x ≠ 0) :
    (SpecialLinearGroup.diag2n hab x hx).val =
      diagonal (fun k => if k = a then x else if k = b then x⁻¹ else 1) := rfl

theorem d459_col {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (s : F) (M : Matrix ι ι F) (p q : ι) :
    (M * (SpecialLinearGroup.transvection hab s).val) p q =
      M p q + if q = b then M p a * s else 0 := by
  rw [d459_tval, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hq : q = b
  · subst hq
    simp
  · simp [hq, Ne.symm hq]

theorem d459_diag_inv {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (x : F) (hx : x ≠ 0) :
    (SpecialLinearGroup.diag2n hab x hx)⁻¹ =
      SpecialLinearGroup.diag2n hab x⁻¹ (inv_ne_zero hx) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [d459_mulval, d459_dval, d459_dval, diagonal_mul_diagonal, d459_oneval, ← diagonal_one]
  congr 1
  funext k
  by_cases h1 : k = a <;> by_cases h2 : k = b <;> (try simp_all [Ne.symm hab])

theorem d459_conj {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (x : F) (hx : x ≠ 0) (c : F) :
    SpecialLinearGroup.diag2n hab x hx * SpecialLinearGroup.transvection hab c *
      (SpecialLinearGroup.diag2n hab x hx)⁻¹ =
        SpecialLinearGroup.transvection hab (x * c * x) := by
  rw [d459_diag_inv]
  apply Subtype.ext
  rw [d459_mulval, d459_mulval, d459_dval, d459_dval, d459_tval, d459_tval]
  ext p q
  rw [mul_diagonal, diagonal_mul]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  simp only [@eq_comm _ a p, @eq_comm _ b q]
  by_cases hp : p = a <;> by_cases hq : q = b <;> by_cases hpq : p = q <;>
    by_cases hpb : p = b <;> by_cases hqa : q = a <;> (try simp_all [Ne.symm hab])
  all_goals first | rfl | (field_simp; ring) | field_simp | ring

theorem d459_trans_mem {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (x : F) (hx : x ≠ 0) (hx1 : x * x ≠ 1) (c : F) :
    SpecialLinearGroup.transvection hab c ∈ commutator (SpecialLinearGroup ι F) := by
  have hne : x * x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have key : ⁅SpecialLinearGroup.diag2n hab x hx,
      SpecialLinearGroup.transvection hab (c / (x * x - 1))⁆ =
        SpecialLinearGroup.transvection hab c := by
    rw [commutatorElement_def, d459_conj, SpecialLinearGroup.transvection_inv,
      ← SpecialLinearGroup.transvection_add]
    congr 1
    have e : x * (c / (x * x - 1)) * x + -(c / (x * x - 1)) =
        (x * x - 1) * (c / (x * x - 1)) := by ring
    rw [e, mul_div_cancel₀ c hne]
  rw [← key]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem d459_diag_eq {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}
    (hab : a ≠ b) (u : F) (hu : u ≠ 0) :
    SpecialLinearGroup.diag2n hab u hu =
      1 * SpecialLinearGroup.transvection hab u *
        SpecialLinearGroup.transvection (Ne.symm hab) (-u⁻¹) *
        SpecialLinearGroup.transvection hab u * SpecialLinearGroup.transvection hab (-1) *
        SpecialLinearGroup.transvection (Ne.symm hab) 1 *
        SpecialLinearGroup.transvection hab (-1) := by
  apply Subtype.ext
  ext p q
  simp only [d459_mulval, d459_col, d459_oneval, d459_dval, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases hp : p = a <;> by_cases hq : q = b <;> by_cases hpq : p = q <;>
    by_cases hpb : p = b <;> by_cases hqa : q = a <;> (try simp_all [Ne.symm hab])
  all_goals first | rfl | (field_simp; ring) | field_simp | ring

theorem d459_perfect {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (x : F) (hx : x ≠ 0) (hx1 : x * x ≠ 1) (M : SpecialLinearGroup ι F) :
    M ∈ commutator (SpecialLinearGroup ι F) := by
  refine SpecialLinearGroup.diagonal_transvection_induction'
    (fun g => g ∈ commutator (SpecialLinearGroup ι F)) M ?_ ?_ ?_
  · intro i j hij c hc
    show SpecialLinearGroup.diag2n hij c hc ∈ commutator (SpecialLinearGroup ι F)
    rw [d459_diag_eq hij c hc]
    refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (one_mem _) ?_) ?_) ?_) ?_) ?_) ?_
    · exact d459_trans_mem hij x hx hx1 _
    · exact d459_trans_mem (Ne.symm hij) x hx hx1 _
    · exact d459_trans_mem hij x hx hx1 _
    · exact d459_trans_mem hij x hx hx1 _
    · exact d459_trans_mem (Ne.symm hij) x hx hx1 _
    · exact d459_trans_mem hij x hx hx1 _
  · intro i j hij c
    exact d459_trans_mem hij x hx hx1 c
  · intro A B hA hB
    exact mul_mem hA hB

theorem d459_exists_x (L : Type*) [Field L] [IsAlgClosed L] :
    ∃ x : L, x ≠ 0 ∧ x * x ≠ 1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : L) * Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X +
      Polynomial.C (-1)) (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  have e : x * x = x + 1 := by
    have h := hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    linear_combination h
  refine ⟨x, ?_, ?_⟩
  · intro h0
    rw [h0] at e
    have : (0 : L) = 1 := by simpa using e
    exact zero_ne_one this
  · intro h1
    rw [e] at h1
    have h0 : x = 0 := by linear_combination h1
    rw [h0] at e
    have : (0 : L) = 1 := by simpa using e
    exact zero_ne_one this

theorem d459_main_eq {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]
    (r d : ℕ) (hd : 0 < d) (hrd : 1 < (r + 1) * d)
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    ⁅Subgroup.centralizer (scalarTorus (AlgebraicClosure k) r d),
      Subgroup.centralizer (scalarTorus (AlgebraicClosure k) r d)⁆ =
        (normOneBlocks (r := r) splitting).range ∧
      Function.Injective (normOneBlocks (r := r) splitting) := by
  set L := AlgebraicClosure k with hL
  set C := Subgroup.centralizer (scalarTorus L r d) with hC
  obtain ⟨x, hx0, hx1⟩ := d459_exists_x L
  -- block structure of the centralizer
  have hblk : ∀ g ∈ C, ∀ p q : Fin d × Fin (r + 1), p.2 ≠ q.2 → g.val p q = 0 := by
    intro g hg p q hpq
    let τ : Fin (r + 1) → L := fun m => if m = p.2 then x else if m = q.2 then x⁻¹ else 1
    have hτ : (∏ m, τ m) = 1 := by
      rw [Fintype.prod_eq_mul p.2 q.2 hpq]
      · simp [τ, Ne.symm hpq, mul_inv_cancel₀ hx0]
      · intro m hm
        simp [τ, hm.1, hm.2]
    have hdet : det (diagonal (fun p : Fin d × Fin (r + 1) => τ p.2)) = 1 := by
      rw [det_diagonal, Fintype.prod_prod_type]
      simp [hτ]
    let t : SpecialLinearGroup (Fin d × Fin (r + 1)) L := ⟨_, hdet⟩
    have ht : t ∈ scalarTorus L r d := ⟨τ, hτ, rfl⟩
    have hcomm := Subgroup.mem_centralizer_iff.1 hg t ht
    have e1 : (t * g).val p q = (g * t).val p q := by rw [hcomm]
    rw [d459_mulval, d459_mulval] at e1
    change (diagonal (fun p : Fin d × Fin (r + 1) => τ p.2) * g.val) p q =
      (g.val * diagonal (fun p : Fin d × Fin (r + 1) => τ p.2)) p q at e1
    rw [diagonal_mul, mul_diagonal] at e1
    have hτp : τ p.2 = x := by simp [τ]
    have hτq : τ q.2 = x⁻¹ := by simp [τ, Ne.symm hpq]
    rw [hτp, hτq] at e1
    have h2 : x * (x * g.val p q) = g.val p q := by
      rw [e1, mul_comm (g.val p q) x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    have h3 : (x * x - 1) * g.val p q = 0 := by
      rw [sub_mul, one_mul, mul_assoc, h2, sub_self]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (sub_eq_zero.mp h4) hx1
    · exact h4
  let blk : SpecialLinearGroup (Fin d × Fin (r + 1)) L → Fin (r + 1) → Matrix (Fin d) (Fin d) L :=
    fun g i a b => g.val (a, i) (b, i)
  have hblkeq : ∀ g ∈ C, g.val = blockDiagonal (blk g) := by
    intro g hg
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [blockDiagonal_apply']
    by_cases hij : i = j
    · subst hij
      simp [blk]
    · rw [if_neg hij]
      exact hblk g hg (a, i) (b, j) hij
  have hinvblk : ∀ g ∈ C, ∀ i, blk g i * blk g⁻¹ i = 1 := by
    intro g hg i
    have h1 : blockDiagonal (fun i => blk g i * blk g⁻¹ i) = blockDiagonal (1 : Fin (r + 1) → Matrix (Fin d) (Fin d) L) := by
      rw [blockDiagonal_mul, ← hblkeq g hg, ← hblkeq g⁻¹ (inv_mem hg), ← d459_mulval,
        mul_inv_cancel, d459_oneval, blockDiagonal_one]
    have h2 := congrFun (blockDiagonal_injective h1) i
    simpa using h2
  have hle : ⁅C, C⁆ ≤ (blockSpecial L r d).range := by
    rw [Subgroup.commutator_le]
    intro g hg h hh
    let A : Fin (r + 1) → SpecialLinearGroup (Fin d) L := fun i =>
      ⟨blk g i * blk h i * blk g⁻¹ i * blk h⁻¹ i, by
        have e1 := congrArg det (hinvblk g hg i)
        have e2 := congrArg det (hinvblk h hh i)
        rw [det_mul, det_one] at e1 e2
        rw [det_mul, det_mul, det_mul]
        calc det (blk g i) * det (blk h i) * det (blk g⁻¹ i) * det (blk h⁻¹ i)
            = (det (blk g i) * det (blk g⁻¹ i)) * (det (blk h i) * det (blk h⁻¹ i)) := by ring
          _ = 1 := by rw [e1, e2, one_mul]⟩
    refine ⟨A, ?_⟩
    apply Subtype.ext
    show blockDiagonal (fun i => (A i).val) =
      (⁅g, h⁆ : SpecialLinearGroup (Fin d × Fin (r + 1)) L).val
    rw [commutatorElement_def, d459_mulval, d459_mulval, d459_mulval, hblkeq g hg, hblkeq h hh,
      hblkeq g⁻¹ (inv_mem hg), hblkeq h⁻¹ (inv_mem hh), ← blockDiagonal_mul, ← blockDiagonal_mul,
      ← blockDiagonal_mul]
  have hrange : ∀ A, blockSpecial L r d A ∈ C := by
    intro A
    rw [hC, Subgroup.mem_centralizer_iff]
    rintro t ⟨τ, _, ht⟩
    apply Subtype.ext
    rw [d459_mulval, d459_mulval, ht]
    show diagonal (fun p : Fin d × Fin (r + 1) => τ p.2) * blockDiagonal (fun i => (A i).val) =
      blockDiagonal (fun i => (A i).val) * diagonal (fun p : Fin d × Fin (r + 1) => τ p.2)
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [diagonal_mul, mul_diagonal, blockDiagonal_apply']
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · simp [hij]
  have hge : (blockSpecial L r d).range ≤ ⁅C, C⁆ := by
    rintro _ ⟨A, rfl⟩
    by_cases hd1 : d = 1
    · subst hd1
      have hA : A = 1 := by
        funext i
        apply Subtype.ext
        ext p q
        have hp : p = 0 := Subsingleton.elim _ _
        have hq : q = 0 := Subsingleton.elim _ _
        subst hp hq
        have := (A i).prop
        rw [Matrix.det_unique] at this
        simpa using this
      rw [hA, map_one]
      exact one_mem _
    · haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 (by omega)
      have hi : ∀ i (M : SpecialLinearGroup (Fin d) L),
          blockSpecial L r d (Pi.mulSingle i M) ∈ ⁅C, C⁆ := by
        intro i M
        let f := (blockSpecial L r d).comp
          (MonoidHom.mulSingle (fun _ : Fin (r + 1) => SpecialLinearGroup (Fin d) L) i)
        have hM := d459_perfect x hx0 hx1 M
        have h1 : f M ∈ (commutator (SpecialLinearGroup (Fin d) L)).map f :=
          Subgroup.mem_map_of_mem f hM
        unfold commutator at h1
        rw [Subgroup.map_commutator] at h1
        have hmap : (⊤ : Subgroup (SpecialLinearGroup (Fin d) L)).map f ≤ C := by
          rintro _ ⟨y, _, rfl⟩
          exact hrange _
        exact Subgroup.commutator_mono hmap hmap h1
      have key := Finset.noncommProd_induction Finset.univ (fun i => Pi.mulSingle i (A i))
        (fun i _ j _ _ => Pi.mulSingle_apply_commute A i j)
        (fun B => blockSpecial L r d B ∈ ⁅C, C⁆)
        (fun B₁ B₂ h₁ h₂ => by rw [map_mul]; exact mul_mem h₁ h₂)
        (by rw [map_one]; exact one_mem _)
        (fun i _ => hi i (A i))
      rwa [Finset.noncommProd_mulSingle] at key
  have hrng : (normOneBlocks (r := r) splitting).range = (blockSpecial L r d).range := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨A, rfl⟩
      have hsurj : ∀ M : SpecialLinearGroup (Fin d) L,
          ∃ u : (normOnUnits splitting).ker, normOneToBlock splitting u = M := by
        intro M
        have hy : splitting.symm M.val * splitting.symm (M⁻¹).val = 1 := by
          rw [← map_mul, ← d459_mulval, mul_inv_cancel, d459_oneval, map_one]
        have hy' : splitting.symm (M⁻¹).val * splitting.symm M.val = 1 := by
          rw [← map_mul, ← d459_mulval, inv_mul_cancel, d459_oneval, map_one]
        let u : (AlgebraicClosure k ⊗[k] D)ˣ := ⟨_, _, hy, hy'⟩
        have hu : u ∈ (normOnUnits splitting).ker := by
          rw [MonoidHom.mem_ker]
          apply Units.ext
          simp [normOnUnits, u]
        refine ⟨⟨u, hu⟩, ?_⟩
        apply Subtype.ext
        show splitting (splitting.symm M.val) = M.val
        exact splitting.apply_symm_apply _
      choose v hv using hsurj
      refine ⟨fun i => v (A i), ?_⟩
      show blockSpecial L r d (fun i => normOneToBlock splitting (v (A i))) = blockSpecial L r d A
      congr 1
      funext i
      exact hv (A i)
  refine ⟨?_, ?_⟩
  · rw [hrng]
    exact le_antisymm hle hge
  · intro u w huw
    have h1 := congrArg Subtype.val huw
    have h2 : blockDiagonal (fun i => (normOneToBlock splitting (u i)).val) =
        blockDiagonal (fun i => (normOneToBlock splitting (w i)).val) := h1
    have h3 := blockDiagonal_injective h2
    funext i
    apply Subtype.ext
    apply Units.ext
    apply splitting.injective
    exact congrFun h3 i

end OMA.S_mo_459186

theorem OMA.solution : type_of% @OMA.S_mo_459186.main := by
  intro k D _ _ _ _ _ r d hd hrd splitting
  exact OMA.S_mo_459186.d459_main_eq r d hd hrd splitting
