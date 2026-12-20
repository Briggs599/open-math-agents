import OMAStatements.S_mo_270403

namespace OMA.S_mo_270403.D233M

open OMA.S_mo_270403

noncomputable section

/-- Inclusion of the first two complex coordinates. -/
def Lmap : Coord 2 →L[ℝ] Coord 3 :=
  ContinuousLinearMap.pi fun i : Fin 3 =>
    if h : i.val < 2 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ × ℝ) ⟨i.val, h⟩
    else 0

theorem Lmap_apply (x : Coord 2) (i : Fin 3) :
    Lmap x i = if h : i.val < 2 then x ⟨i.val, h⟩ else 0 := by
  unfold Lmap
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

def jmap (t : Torus 2) : Torus 3 := fun i => if h : i.val < 2 then t ⟨i.val, h⟩ else 0

theorem jmap_cont : Continuous jmap := by
  refine continuous_pi fun i => ?_
  by_cases h : i.val < 2
  · simp only [jmap, dif_pos h]
    exact continuous_apply _
  · simp only [jmap, dif_neg h]
    exact continuous_const

theorem jmap_inj : Function.Injective jmap := by
  intro s t hst
  funext k
  have h := congrFun hst ⟨k.val, by omega⟩
  simp only [jmap, show (k.val : ℕ) < 2 from k.2, dif_pos] at h
  exact h

theorem Lmap_inj : Function.Injective Lmap := by
  intro x y hxy
  funext k
  have h := congrFun hxy ⟨k.val, by omega⟩
  rw [Lmap_apply, Lmap_apply] at h
  simp only [show (k.val : ℕ) < 2 from k.2, dif_pos] at h
  exact h

theorem compat (x : Coord 2) : jmap (quotientPoint x) = quotientPoint (Lmap x) := by
  funext i
  by_cases h : i.val < 2
  · simp only [jmap, quotientPoint, Lmap_apply, dif_pos h]
  · simp only [jmap, quotientPoint, Lmap_apply, dif_neg h]
    first
    | rfl
    | exact Prod.mk_zero_zero.symm
    | (simp; done)
    | (simp; rfl)

theorem frame_val (i : Fin 4) (k : Fin 3) :
    Lmap (positiveFrame i) k =
      ![![((1 : ℝ), (0 : ℝ)), (0, 0), (0, 0)], ![(0, 1), (0, 0), (0, 0)],
        ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (0, 1), (0, 0)]] i k := by
  rw [Lmap_apply]
  fin_cases i <;> fin_cases k <;> simp [positiveFrame] <;> (try rfl)

theorem gram : (fun j k : Fin 4 => metric (Lmap (positiveFrame j)) (Lmap (positiveFrame k)))
    = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  funext j k
  simp only [metric, Fin.sum_univ_three, frame_val]
  fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply]

theorem metric_zero : metric (0 : Coord 1) 0 = 0 := by
  simp [metric]

theorem kahler_zero : kahler (0 : Coord 1) 0 = 0 := by
  simp [kahler]

theorem gram2 : (fun j k : Fin 4 =>
      metric (Lmap (positiveFrame j), (0 : Coord 1)).1 (Lmap (positiveFrame k), (0 : Coord 1)).1 +
      metric (Lmap (positiveFrame j), (0 : Coord 1)).2 (Lmap (positiveFrame k), (0 : Coord 1)).2)
    = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  funext j k
  simp only [metric_zero, add_zero]
  exact congrFun (congrFun gram j) k

theorem wedge_eq : wedgeHalfSquare kahler (fun i => Lmap (positiveFrame i)) = 1 := by
  simp only [wedgeHalfSquare, kahler, Fin.sum_univ_three, frame_val]
  simp

theorem wedge_eq2 : wedgeHalfSquare (fun u w : Coord 3 × Coord 1 => kahler u.1 w.1 + kahler u.2 w.2)
    (fun i => (Lmap (positiveFrame i), (0 : Coord 1))) = 1 := by
  simp only [wedgeHalfSquare, kahler_zero, add_zero]
  exact wedge_eq

theorem det_re_zero (M : Matrix (Fin 4) (Fin 4) ℂ) (h : ∀ j, M j 3 = 0) : (Matrix.det M).re = 0 := by
  rw [Matrix.det_eq_zero_of_column_eq_zero 3 h, Complex.zero_re]

theorem cayley_eq : cayley (fun i => (Lmap (positiveFrame i), (0 : Coord 1))) = 1 := by
  unfold cayley
  rw [wedge_eq2]
  exact add_eq_left.mpr (det_re_zero _ fun j => by
    first
    | rfl
    | (simp; done)
    | (simp [Fin.append, Fin.addCases]; done))

end

end OMA.S_mo_270403.D233M

open OMA.S_mo_270403 OMA.S_mo_270403.D233M in
theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨jmap, Lmap, jmap_cont.isClosedEmbedding jmap_inj, ?_, Lmap_inj, compat, ?_, ?_⟩
  · refine (jmap_cont.prodMk continuous_const).isClosedEmbedding ?_
    intro s t hst
    exact jmap_inj (congrArg Prod.fst hst)
  · rw [wedge_eq]
    show (1 : ℝ) = Real.sqrt (Matrix.det
      (fun j k : Fin 4 => metric (Lmap (positiveFrame j)) (Lmap (positiveFrame k))))
    rw [gram, Matrix.det_one, Real.sqrt_one]
  · rw [cayley_eq]
    show (1 : ℝ) = Real.sqrt (Matrix.det (fun j k : Fin 4 =>
      metric (Lmap (positiveFrame j), (0 : Coord 1)).1 (Lmap (positiveFrame k), (0 : Coord 1)).1 +
      metric (Lmap (positiveFrame j), (0 : Coord 1)).2 (Lmap (positiveFrame k), (0 : Coord 1)).2))
    rw [gram2, Matrix.det_one, Real.sqrt_one]
