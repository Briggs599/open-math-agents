import OMAStatements.S_arxiv_2510_02761

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_02761.main := by
  intro u f ν t x hdt hdr hdr2 heq
  have hsq : ∀ (g : Fin 3 → ℝ → ℝ) (z : ℝ), (∀ j, DifferentiableAt ℝ (g j) z) →
      HasDerivAt (fun s => ∑ j, g j s ^ 2) (∑ j, 2 * g j z * deriv (g j) z) z := by
    intro g z hg
    have h := (((hg 0).hasDerivAt.pow 2).add ((hg 1).hasDerivAt.pow 2)).add
      ((hg 2).hasDerivAt.pow 2)
    simp only [Fin.sum_univ_three]
    refine h.congr_deriv ?_
    norm_num
  have hT : deriv (fun s => OMA.S_arxiv_2510_02761.speedSq (u s x)) t =
      ∑ j, 2 * u t x j * deriv (fun s => u s x j) t := by
    unfold OMA.S_arxiv_2510_02761.speedSq
    exact (hsq (fun j s => u s x j) t hdt).deriv
  have hS : ∀ i : Fin 3,
      deriv (deriv (fun r => OMA.S_arxiv_2510_02761.speedSq (u t (Function.update x i r)))) (x i) =
      ∑ j, 2 * (deriv (fun r => u t (Function.update x i r) j) (x i) *
          deriv (fun r => u t (Function.update x i r) j) (x i) +
        u t x j * deriv (deriv (fun r => u t (Function.update x i r) j)) (x i)) := by
    intro i
    have h1 : deriv (fun r => OMA.S_arxiv_2510_02761.speedSq (u t (Function.update x i r))) =
        fun r => ∑ j, 2 * u t (Function.update x i r) j *
          deriv (fun r => u t (Function.update x i r) j) r := by
      funext r
      unfold OMA.S_arxiv_2510_02761.speedSq
      exact (hsq (fun j r => u t (Function.update x i r) j) r (fun j => hdr i j r)).deriv
    rw [h1]
    have h2 : HasDerivAt (fun r => ∑ j, 2 * u t (Function.update x i r) j *
          deriv (fun r => u t (Function.update x i r) j) r)
        (∑ j, (2 * deriv (fun r => u t (Function.update x i r) j) (x i) *
            deriv (fun r => u t (Function.update x i r) j) (x i) +
          2 * u t (Function.update x i (x i)) j *
            deriv (deriv (fun r => u t (Function.update x i r) j)) (x i))) (x i) := by
      simp only [Fin.sum_univ_three]
      exact ((((hdr i 0 (x i)).hasDerivAt.const_mul 2).mul (hdr2 i 0).hasDerivAt).add
        (((hdr i 1 (x i)).hasDerivAt.const_mul 2).mul (hdr2 i 1).hasDerivAt)).add
        (((hdr i 2 (x i)).hasDerivAt.const_mul 2).mul (hdr2 i 2).hasDerivAt)
    rw [h2.deriv, Function.update_eq_self]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hL : OMA.S_arxiv_2510_02761.laplacian (fun y => OMA.S_arxiv_2510_02761.speedSq (u t y)) x =
      ∑ i, deriv (deriv (fun r => OMA.S_arxiv_2510_02761.speedSq (u t (Function.update x i r))))
        (x i) := rfl
  have heq' : ∀ j, deriv (fun s => u s x j) t +
      OMA.S_arxiv_2510_02761.cross (OMA.S_arxiv_2510_02761.curl (u t) x) (u t x) j =
      ν * (deriv (deriv (fun r => u t (Function.update x 0 r) j)) (x 0) +
        deriv (deriv (fun r => u t (Function.update x 1 r) j)) (x 1) +
        deriv (deriv (fun r => u t (Function.update x 2 r) j)) (x 2)) + f t x j := by
    intro j
    have h := heq j
    unfold OMA.S_arxiv_2510_02761.laplacian at h
    rw [Fin.sum_univ_three] at h
    exact h
  have hcross : ∀ c b : Fin 3 → ℝ,
      OMA.S_arxiv_2510_02761.cross c b 0 * b 0 + OMA.S_arxiv_2510_02761.cross c b 1 * b 1 +
        OMA.S_arxiv_2510_02761.cross c b 2 * b 2 = 0 := by
    intro c b
    first
      | (simp only [OMA.S_arxiv_2510_02761.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
      | (simp [OMA.S_arxiv_2510_02761.cross]; ring)
      | simp [OMA.S_arxiv_2510_02761.cross]
      | (unfold OMA.S_arxiv_2510_02761.cross; norm_num; ring)
  have hc := hcross (OMA.S_arxiv_2510_02761.curl (u t) x) (u t x)
  rw [hT, hL]
  simp only [hS, OMA.S_arxiv_2510_02761.coordinateDeriv, Fin.sum_univ_three]
  linear_combination (u t x 0) * heq' 0 + (u t x 1) * heq' 1 + (u t x 2) * heq' 2 - hc
