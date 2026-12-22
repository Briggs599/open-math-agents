import OMAStatements.S_mo_20193

namespace OMA.mo_20193_proof

open OMA.S_mo_20193

theorem bd_lift {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (w : S → ℤ) (u : Word E) (s : S) :
    ∑ e, ∑ s', lifted p u s e s' * (w s' - w (p e s')) = w s - w (dest p u s) := by
  induction u generalizing s with
  | nil => simp [lifted, dest]
  | cons a u ih =>
    simp only [lifted, dest]
    simp only [add_mul, Finset.sum_add_distrib, ih]
    rcases a with ⟨e0, b⟩
    cases b
    · simp [step, ite_mul, Finset.sum_ite_eq', Equiv.apply_eq_iff_eq_symm_apply]
      try ring
    · simp [step, ite_mul, Finset.sum_ite_eq']
      try ring

theorem part1 : ∀ (E S : Type) [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (o : S) (r : S → Word E),
    (∀ s, dest p (r s) o = s) →
    (∀ e s, closed p (loop p (fun j => lifted p (r j) o) e s)) ∧
    (∀ z, closed p z → ∀ i j, z i j =
      ∑ e, ∑ s, z e s * loop p (fun k => lifted p (r k) o) e s i j) := by
  intro E S _ _ _ _ p o r hr
  constructor
  · intro e s
    unfold closed
    intro w
    unfold boundary loop
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, bd_lift, hr]
    simp [ite_mul, Finset.sum_ite_eq']
    try ring
  · intro z hz i j
    have hb := hz (fun k => lifted p (r k) o i j)
    unfold boundary at hb
    simp only [mul_sub, Finset.sum_sub_distrib] at hb
    unfold loop
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hb]
    simp [mul_ite, Finset.sum_ite_eq]

theorem part2 : ∀ (E S : Type) [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (u : Word E) (s : S) (w : S → ℤ),
    boundary p (lifted p u s) w = w s - w (dest p u s) := by
  intro E S _ _ _ _ p u s w
  exact bd_lift p w u s

theorem part3 : ∀ u : Word (Option Bool), ∀ i j,
    lifted mono u false i j + lifted mono u true i j = downstairs u i := by
  intro u
  induction u with
  | nil => intro i j; simp [lifted, downstairs]
  | cons a u ih =>
    intro i j
    have h := ih i j
    rcases a with ⟨e, b⟩
    rcases e with _ | e <;> cases b <;>
      simp only [lifted, downstairs, step, mono] <;>
      rcases i with _ | i <;> cases j <;> simp at h ⊢ <;> omega

theorem part4 : ∀ σ : Equiv.Perm Bool, (∀ s, σ s = s) ∨ (∀ s, mono none (σ s) = s) := by
  intro σ
  have h1 : σ true ≠ σ false := fun h => absurd (σ.injective h) (by decide)
  cases hf : σ false <;> cases ht : σ true
  · exact absurd (ht.trans hf.symm) h1
  · left
    intro s
    cases s
    · exact hf
    · exact ht
  · right
    intro s
    cases s
    · rw [hf]; rfl
    · rw [ht]; rfl
  · exact absurd (ht.trans hf.symm) h1

theorem part5 : ∀ v, closed mono (handles v) := by
  intro v
  unfold closed
  intro w
  unfold boundary
  simp [Fintype.sum_option, handles, mono]

theorem part6 : ∀ z, closed mono z → ∃! v, homologous z (handles v) := by
  intro z hz
  have hnone : z none false = z none true := by
    have := hz (fun s => if s then 0 else 1)
    unfold boundary at this
    simp [Fintype.sum_option, mono] at this
    omega
  refine ⟨fun i j => z (some i) j, ?_, ?_⟩
  · show ∃ a b : ℤ, ∀ i j, z i j = handles (fun i j => z (some i) j) i j + a * cap 1 i j +
      b * cap (-1) i j
    refine ⟨z none false, 0, ?_⟩
    intro i j
    rcases i with _ | i
    · cases j
      · simp [handles, cap]
      · simp [handles, cap, hnone]
    · simp [handles, cap]
  · intro v hv
    obtain ⟨a, b, h⟩ := hv
    funext i j
    have := h (some i) j
    simp [handles, cap] at this
    exact this.symm

theorem part7 : ∃ z, closed mono z ∧ ¬ homologous z (fun i j => z i (!j)) := by
  refine ⟨handles (fun i j => if i = true ∧ j = true then 1 else 0), part5 _, ?_⟩
  rintro ⟨a, b, h⟩
  have := h (some true) true
  simp [handles, cap] at this

end OMA.mo_20193_proof

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  exact ⟨OMA.mo_20193_proof.part1, OMA.mo_20193_proof.part2, OMA.mo_20193_proof.part3,
    OMA.mo_20193_proof.part4, OMA.mo_20193_proof.part5, OMA.mo_20193_proof.part6,
    OMA.mo_20193_proof.part7⟩
