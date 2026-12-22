import OMAStatements.S_mo_315993

namespace OMA.S_mo_315993

open MeasureTheory

theorem q1 {W : Type} [AddCommGroup W] [Module ℝ W] (a b : Amp W) (ha : physical a)
    (hb : physical b) : transv a = transv b ↔ ∃ s, shift a s = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [physical] at ha hb
  simp only [transv, shift, Prod.mk.injEq]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨b1 - a1, by abel, h2, h3, ?_⟩
    rw [← ha, ← hb]
    abel
  · rintro ⟨s, _, h2, h3, _⟩
    exact ⟨h2, h3⟩

theorem q2 {W : Type} [AddCommGroup W] [Module ℝ W] (p : W × W) :
    ∃ a : Amp W, physical a ∧ transv a = p :=
  ⟨(0, p.1, p.2, 0), rfl, rfl⟩

theorem q3 {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) (a : Amp W) (ha : physical a)
    (s : W) : physical (shift a s) ∧ square B (shift a s) = square B a := by
  have ha' : a.1 = a.2.2.2 := ha
  constructor
  · show a.1 + s = a.2.2.2 + s
    rw [ha']
  · unfold square shift
    simp only
    rw [ha']
    ring

theorem q4 {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) :
    (∀ a, physical a → 0 ≤ square B a) ↔ ∀ x, 0 ≤ B x x := by
  constructor
  · intro h x
    have := h (0, x, 0, 0) rfl
    simpa [square] using this
  · intro h a ha
    have ha' : a.1 = a.2.2.2 := ha
    unfold square
    rw [ha']
    have h1 := h a.2.1
    have h2 := h a.2.2.1
    linarith

theorem obs_of {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) (v : W)
    (hv : B v v = -1) : obstructed B := by
  have hsq : square B (0, v, 0, 0) = -1 := by simp [square, hv]
  refine ⟨(0, v, 0, 0), rfl, ?_, hsq, ?_⟩
  · intro h
    have h0 : v = 0 := congrArg Prod.fst h
    rw [h0] at hv
    simp at hv
  · intro H _ _ vac ann cre hvac hann hadj heq
    rw [hann, map_zero, sub_zero, hsq] at heq
    have e1 : inner ℂ vac (ann (cre vac)) = ((-1 : ℝ) : ℂ) := by
      rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, hvac]
      simp
    have e2 : inner ℂ (cre vac) (cre vac) = ((‖cre vac‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      first
        | norm_cast
        | simp
    have e3 := hadj vac (cre vac)
    rw [e1, e2] at e3
    have e4 := Complex.ofReal_injective e3
    have e5 := sq_nonneg ‖cre vac‖
    linarith

theorem q5 {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) (br : W → W → W)
    (hm : metric br B) (hex : ∃ h e, e ≠ 0 ∧ br h e = e) : obstructed B := by
  obtain ⟨hsym, hnd, hinv⟩ := hm
  obtain ⟨h, e, he0, he⟩ := hex
  have hee : B e e = 0 := by
    have := hinv h e e
    rw [he] at this
    linarith
  have hy : ∃ y, B e y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact he0 (hnd e hcon)
  obtain ⟨y, hy⟩ := hy
  set c := B e y with hc
  set d := B y y with hd
  set t : ℝ := -(d + 1) / (2 * c) with ht
  have hexp : B (t • e + y) (t • e + y) = t * t * B e e + t * B e y + t * B y e + B y y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have key : 2 * t * c = -(d + 1) := by
    rw [ht]
    first
      | (field_simp; ring)
      | field_simp
      | (rw [div_mul_eq_mul_div, mul_div_assoc]; field_simp)
  apply obs_of B (t • e + y)
  rw [hexp, hee, hsym y e]
  linarith

theorem q6 {W : Type} [AddCommGroup W] [Module ℝ W] (B : Form W) (f g : Event → W)
    (hs : separated f g) : causal B f g = 0 := by
  have hz : ∀ (p q : Event), |q.1 - p.1| = ‖q.2 - p.2‖ → B (f p) (g q) = 0 := by
    intro p q hq
    by_cases hf : f p = 0
    · rw [hf, map_zero, LinearMap.zero_apply]
    · by_cases hg : g q = 0
      · rw [hg, map_zero]
      · exfalso
        have := hs p q hf hg
        rw [hq] at this
        exact lt_irrefl _ this
  have hpt : ∀ (p : Event) (z : Space),
      (B (f p) (g (p.1 + ‖z‖, p.2 + z)) - B (f p) (g (p.1 - ‖z‖, p.2 + z))) / ‖z‖ = 0 := by
    intro p z
    rw [hz p (p.1 + ‖z‖, p.2 + z) (by simp), hz p (p.1 - ‖z‖, p.2 + z) (by simp)]
    simp
  unfold causal
  simp only [hpt, integral_zero]

noncomputable def trB : Form Mat :=
  LinearMap.mk₂ ℝ (fun x y : Mat => (x * y).trace)
    (fun x x' y => by simp only [add_mul, Matrix.trace_add])
    (fun c x y => by simp only [Matrix.smul_mul, Matrix.trace_smul])
    (fun x y y' => by simp only [mul_add, Matrix.trace_add])
    (fun c x y => by simp only [Matrix.mul_smul, Matrix.trace_smul])

theorem trB_apply (x y : Mat) : trB x y = (x * y).trace := rfl

theorem trB_metric : metric comm trB := by
  refine ⟨fun x y => ?_, fun x hx => ?_, fun h x y => ?_⟩
  · rw [trB_apply, trB_apply, Matrix.trace_mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j
    · have := hx !![1, 0; 0, 0]
      simpa [trB_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using this
    · have := hx !![0, 0; 1, 0]
      simpa [trB_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using this
    · have := hx !![0, 1; 0, 0]
      simpa [trB_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using this
    · have := hx !![0, 0; 0, 1]
      simpa [trB_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using this
  · rw [trB_apply, trB_apply]
    unfold comm
    have e1 : (h * x * y).trace = (x * (y * h)).trace := by
      rw [mul_assoc, Matrix.trace_mul_comm h (x * y), mul_assoc]
    have e2 : (x * h * y).trace = (x * (h * y)).trace := by rw [mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, e1, e2]
    ring

theorem gl2_obs (B : Form Mat) (hm : metric comm B) : obstructed B := by
  apply q5 B comm hm
  refine ⟨!![1 / 2, 0; 0, -1 / 2], !![0, 1; 0, 0], ?_, ?_⟩
  · intro h0
    have := congrFun (congrFun h0 0) 1
    simp at this
  · unfold comm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem solution_main : type_of% @main := by
  refine ⟨?_, ⟨trB, trB_metric, trB_apply⟩, gl2_obs⟩
  intro W _ _ B
  exact ⟨fun a b ha hb => q1 a b ha hb, q2, fun a ha s => q3 B a ha s, q4 B,
    fun br hm hex => q5 B br hm hex, fun f g hs => q6 B f g hs⟩

end OMA.S_mo_315993

theorem OMA.solution : type_of% @OMA.S_mo_315993.main :=
  OMA.S_mo_315993.solution_main
