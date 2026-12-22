import OMAStatements.S_mo_278737

namespace D266M278737
open OMA.S_mo_278737

variable {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℕ}

theorem lin_single {I : Type} [Fintype I] [DecidableEq I] (v : I → E) (j : I) :
    lin v (Pi.single j (1 : ℝ)) = v j := by
  unfold lin
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem lin_add {I : Type} [Fintype I] (v : I → E) (s t : V I) : lin v (s + t) = lin v s + lin v t := by
  unfold lin; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem lin_smul {I : Type} [Fintype I] (v : I → E) (c : ℝ) (t : V I) : lin v (c • t) = c • lin v t := by
  unfold lin; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem lin_zero {I : Type} [Fintype I] (v : I → E) : lin v (0 : V I) = 0 := by
  unfold lin; simp

theorem aff_comp {I : Type} [Fintype I] (x : E) (xv : I → E) (u : K k → V I) :
    aff x xv ∘ aff (0 : V I) u = aff x (fun l => lin xv (u l)) := by
  funext t
  simp only [Function.comp, aff, lin, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

end D266M278737

open scoped ContDiff in
open OMA.S_mo_278737 D266M278737 in
theorem OMA.solution : type_of% @OMA.S_mo_278737.main := by
  intro E _ _ _ k C w
  classical
  let θf : E → (K k → E) → ℝ := fun x v => w.val (aff x v) 0 basis
  have H2 : ∀ {I : Type} [Fintype I] (x : E) (xv : I → E) (u : K k → V I),
      θf x (fun l => lin xv (u l)) = w.val (aff x xv) 0 u := by
    intro I _ x xv u
    show w.val (aff x (fun l => lin xv (u l))) 0 basis = _
    rw [← aff_comp, ← w.slice _ (C.affine x xv)]
  let θ : E → AlternatingMap ℝ E ℝ (K k) := fun x =>
    { toFun := θf x
      map_update_add' := by
        intro _ m i a b
        let xv : K k ⊕ Fin 2 → E := Sum.elim m ![a, b]
        let u0 : K k → V (K k ⊕ Fin 2) := fun l => Pi.single (Sum.inl l) 1
        have e : ∀ c : V (K k ⊕ Fin 2), ∀ y : E, lin xv c = y →
            (fun l => lin xv (Function.update u0 i c l)) = Function.update m i y := by
          intro c y hc
          funext l
          by_cases hl : l = i
          · rw [hl, Function.update_self, Function.update_self]; exact hc
          · rw [Function.update_of_ne hl, Function.update_of_ne hl]; exact lin_single xv (Sum.inl l)
        have e0 := e (Pi.single (Sum.inr 0) 1 + Pi.single (Sum.inr 1) 1) (a + b)
          (by rw [lin_add, lin_single, lin_single] <;> rfl)
        have e1 := e (Pi.single (Sum.inr 0) 1) a (by rw [lin_single] <;> rfl)
        have e2 := e (Pi.single (Sum.inr 1) 1) b (by rw [lin_single] <;> rfl)
        rw [← e0, ← e1, ← e2, H2, H2, H2, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro _ m i c a
        let xv : K k ⊕ Fin 2 → E := Sum.elim m ![a, a]
        let u0 : K k → V (K k ⊕ Fin 2) := fun l => Pi.single (Sum.inl l) 1
        have e : ∀ s : V (K k ⊕ Fin 2), ∀ y : E, lin xv s = y →
            (fun l => lin xv (Function.update u0 i s l)) = Function.update m i y := by
          intro s y hs
          funext l
          by_cases hl : l = i
          · rw [hl, Function.update_self, Function.update_self]; exact hs
          · rw [Function.update_of_ne hl, Function.update_of_ne hl]; exact lin_single xv (Sum.inl l)
        have e0 := e (c • Pi.single (Sum.inr 0) 1) (c • a) (by rw [lin_smul, lin_single] <;> rfl)
        have e1 := e (Pi.single (Sum.inr 0) 1) a (by rw [lin_single] <;> rfl)
        rw [← e0, ← e1, H2, H2, AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        let u : K k → V (K k) := fun l => if l = j then basis i else basis l
        have e : (fun l => lin v (u l)) = v := by
          funext l
          by_cases hl : l = j
          · simp only [u, hl, if_true, basis, lin_single]; rw [hij]
          · simp only [u, hl, if_false, basis, lin_single]
        show θf x v = 0
        rw [← e, H2]
        apply AlternatingMap.map_eq_zero_of_eq _ u (i := i) (j := j)
        · simp only [u, if_neg hne, if_true]
        · exact hne }
  have hθ : ∀ x v, θ x v = w.val (aff x v) 0 basis := fun _ _ => rfl
  have famKey : ∀ {I : Type} [Fintype I] (x : V I → E) (vv : K k → V I → E) (t : V I),
      family x vv ∘ aff (Sum.elim t 0 : V (I ⊕ K k)) (fun l => Pi.single (Sum.inr l) 1) =
        aff (x t) (fun i => vv i t) := by
    intro I _ x vv t
    funext s
    have h1 : (aff (Sum.elim t 0 : V (I ⊕ K k)) (fun l => Pi.single (Sum.inr l) (1 : ℝ)) s) ∘ Sum.inl
        = t := by
      funext i
      simp [aff, lin, Pi.single_apply]
    have h2 : (aff (Sum.elim t 0 : V (I ⊕ K k)) (fun l => Pi.single (Sum.inr l) (1 : ℝ)) s) ∘ Sum.inr
        = s := by
      funext i
      simp [aff, lin, Pi.single_apply]
    simp only [Function.comp_apply, family]
    rw [h1, h2]
  have hcont : ∀ {I : Type} [Fintype I], ContDiff ℝ ∞ (fun t : V I => (Sum.elim t 0 : V (I ⊕ K k))) := by
    intro I _
    apply contDiff_pi.2
    intro j
    cases j with
    | inl i => simp only [Sum.elim_inl]; exact contDiff_apply ℝ ℝ i
    | inr i => simp only [Sum.elim_inr, Pi.zero_apply]; exact contDiff_const
  have smoothFam : ∀ {I : Type} [Fintype I] (x : V I → E) (vv : K k → V I → E), C.plot x →
      (∀ i, C.plot (vv i)) → ContDiff ℝ ∞ (fun t => θ (x t) (fun i => vv i t)) := by
    intro I _ x vv hx hv
    have hP := C.families x vv hx hv
    have e : (fun t => θ (x t) (fun i => vv i t)) =
        fun t => w.val (family x vv) (Sum.elim t 0) (fun l => Pi.single (Sum.inr l) 1) := by
      funext t
      rw [hθ, ← famKey, ← w.slice _ hP]
    rw [e]
    exact (w.smooth _ hP _).comp hcont
  refine ⟨θ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    apply C.detect
    intro I _ vv hv
    exact smoothFam (fun _ => x) vv (C.constant x) hv
  · intro I _ x vv hx hv
    exact smoothFam x vv hx hv
  · intro I _ p hp a u
    obtain ⟨r, hr, ht⟩ := C.taylor p hp a u
    have hEx := C.extendPlot (p a) (C.D p a ∘ u) r hr
    have e1 : p ∘ aff a u = extend (p a) (C.D p a ∘ u) r ∘ graph true := by
      funext t
      simp [ht, extend, graph]
    have e2 : extend (p a) (C.D p a ∘ u) r ∘ graph false = aff (p a) (C.D p a ∘ u) := by
      funext t
      simp [extend, graph]
    rw [w.slice p hp a u, e1, w.graphs _ hEx true, ← w.graphs _ hEx false, e2] <;> rfl
  · intro θ' h'
    funext x
    apply AlternatingMap.ext
    intro v
    obtain ⟨_, _, hc⟩ := h'
    have := hc (aff x v) (C.affine x v) 0 basis
    have hx : aff x v 0 = x := by simp [aff, lin_zero]
    have hD : C.D (aff x v) 0 ∘ basis = v := by
      funext i
      simp only [Function.comp_apply, C.daff, basis, lin_single]
    rw [hx, hD] at this
    exact this.symm.trans (hθ x v).symm
