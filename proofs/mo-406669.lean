import OMAStatements.S_mo_406669

namespace OMA.S_mo_406669.D233M

open OMA.S_mo_406669

noncomputable section

def A0 : Conic := Matrix.diagonal ![1, 0, 1]
def B0 : Conic := Matrix.diagonal ![0, 1, 1]

theorem member_eq (p : Fin 2 → ℂ) :
    member A0 B0 p = Matrix.diagonal ![p 0, p 1, p 0 + p 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [member, A0, B0, Matrix.diagonal]

theorem mv (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) :
    (member A0 B0 p).mulVec x = 0 ↔
      p 0 * x 0 = 0 ∧ p 1 * x 1 = 0 ∧ (p 0 + p 1) * x 2 = 0 := by
  rw [member_eq]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec_diagonal, h0, h1, h2]

theorem pzero {p : Fin 2 → ℂ} (h0 : p 0 = 0) (h1 : p 1 = 0) : p = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem xzero {x : Fin 3 → ℂ} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) : x = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem char (p : Fin 2 → ℂ) :
    (∃ x : Fin 3 → ℂ, x ≠ 0 ∧ (member A0 B0 p).mulVec x = 0) ↔
      p 0 = 0 ∨ p 1 = 0 ∨ p 0 + p 1 = 0 := by
  constructor
  · rintro ⟨x, hx, hm⟩
    obtain ⟨h0, h1, h2⟩ := (mv p x).mp hm
    by_contra hc
    push_neg at hc
    apply hx
    exact xzero ((mul_eq_zero.mp h0).resolve_left hc.1) ((mul_eq_zero.mp h1).resolve_left hc.2.1)
      ((mul_eq_zero.mp h2).resolve_left hc.2.2)
  · rintro (h | h | h)
    · refine ⟨![1, 0, 0], fun h' => ?_, (mv p _).mpr ⟨?_, ?_, ?_⟩⟩
      · have := congrFun h' 0
        simp at this
      · simp [h]
      · simp
      · simp
    · refine ⟨![0, 1, 0], fun h' => ?_, (mv p _).mpr ⟨?_, ?_, ?_⟩⟩
      · have := congrFun h' 1
        simp at this
      · simp
      · simp [h]
      · simp
    · refine ⟨![0, 0, 1], fun h' => ?_, (mv p _).mpr ⟨?_, ?_, ?_⟩⟩
      · have := congrFun h' 2
        simp at this
      · simp
      · simp
      · simp [h]

def v0 : Fin 2 → ℂ := ![0, 1]
def v1 : Fin 2 → ℂ := ![1, 0]
def v2 : Fin 2 → ℂ := ![1, -1]

theorem v0_ne : v0 ≠ 0 := fun h => by have := congrFun h 1; simp [v0] at this
theorem v1_ne : v1 ≠ 0 := fun h => by have := congrFun h 0; simp [v1] at this
theorem v2_ne : v2 ≠ 0 := fun h => by have := congrFun h 0; simp [v2] at this

def q0 : Parameter := Projectivization.mk ℂ v0 v0_ne
def q1 : Parameter := Projectivization.mk ℂ v1 v1_ne
def q2 : Parameter := Projectivization.mk ℂ v2 v2_ne

theorem sing_eq : singularParameters A0 B0 = {q0, q1, q2} := by
  ext q
  simp only [singularParameters, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, hp, rfl, hk⟩
    rcases (char p).mp hk with h | h | h
    · left
      unfold q0
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨p 1, ?_⟩
      funext i
      fin_cases i <;> simp [v0, h]
    · right; left
      unfold q1
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨p 0, ?_⟩
      funext i
      fin_cases i <;> simp [v1, h]
    · right; right
      unfold q2
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨p 0, ?_⟩
      have h' : p 1 = -p 0 := by linear_combination h
      funext i
      fin_cases i <;> simp [v2, h']
  · rintro (rfl | rfl | rfl)
    · exact ⟨v0, v0_ne, rfl, (char v0).mpr (Or.inl (by simp [v0]))⟩
    · exact ⟨v1, v1_ne, rfl, (char v1).mpr (Or.inr (Or.inl (by simp [v1])))⟩
    · exact ⟨v2, v2_ne, rfl, (char v2).mpr (Or.inr (Or.inr (by simp [v2])))⟩

theorem q01 : q0 ≠ q1 := by
  intro h
  unfold q0 q1 at h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have := congrFun ha 1
  simp [v0, v1] at this

theorem q02 : q0 ≠ q2 := by
  intro h
  unfold q0 q2 at h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp [v0, v2] at h0 h1
  rw [h0] at h1
  simp at h1

theorem q12 : q1 ≠ q2 := by
  intro h
  unfold q1 q2 at h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp [v1, v2] at h0 h1
  rw [h0] at h1
  simp at h1

theorem ncard3 : (singularParameters A0 B0).ncard = 3 := by
  rw [sing_eq, Set.ncard_insert_of_notMem, Set.ncard_pair q12]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨q01, q02⟩

theorem lef : IsLefschetz A0 B0 := by
  refine ⟨Matrix.isSymm_diagonal _, Matrix.isSymm_diagonal _, ?_, ?_, ?_, ?_⟩
  · intro p hp h
    rw [member_eq] at h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp at h0 h1
    exact hp (pzero h0 h1)
  · intro x hx hA hB p hp hm
    obtain ⟨e0, e1, e2⟩ := (mv p x).mp hm
    have hA' : x 0 * x 0 + x 2 * x 2 = 0 := by
      simp [A0, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal] at hA
      linear_combination hA
    have hB' : x 1 * x 1 + x 2 * x 2 = 0 := by
      simp [B0, dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal] at hB
      linear_combination hB
    by_cases hx2 : x 2 = 0
    · rw [hx2, mul_zero, add_zero] at hA' hB'
      exact hx (xzero (mul_self_eq_zero.mp hA') (mul_self_eq_zero.mp hB') hx2)
    · have hs : p 0 + p 1 = 0 := (mul_eq_zero.mp e2).resolve_right hx2
      by_cases hx0 : x 0 = 0
      · rw [hx0, mul_zero, zero_add] at hA'
        exact hx2 (mul_self_eq_zero.mp hA')
      · have hp0 : p 0 = 0 := (mul_eq_zero.mp e0).resolve_right hx0
        have hp1 : p 1 = 0 := by linear_combination hs - hp0
        exact hp (pzero hp0 hp1)
  · intro p hp hk
    rcases (char p).mp hk with h | h | h
    · have h1 : p 1 ≠ 0 := fun h1 => hp (pzero h h1)
      refine ⟨![1, 0, 0], fun h' => by have := congrFun h' 0; simp at this, fun x => ?_⟩
      rw [mv]
      constructor
      · rintro ⟨-, a1, a2⟩
        have hx1 : x 1 = 0 := (mul_eq_zero.mp a1).resolve_left h1
        have hx2 : x 2 = 0 := (mul_eq_zero.mp a2).resolve_left (by rw [h, zero_add]; exact h1)
        refine ⟨x 0, ?_⟩
        funext i
        fin_cases i <;> simp [hx1, hx2]
      · rintro ⟨c, rfl⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [h]
    · have h0 : p 0 ≠ 0 := fun h0 => hp (pzero h0 h)
      refine ⟨![0, 1, 0], fun h' => by have := congrFun h' 1; simp at this, fun x => ?_⟩
      rw [mv]
      constructor
      · rintro ⟨a0, -, a2⟩
        have hx0 : x 0 = 0 := (mul_eq_zero.mp a0).resolve_left h0
        have hx2 : x 2 = 0 := (mul_eq_zero.mp a2).resolve_left (by rw [h, add_zero]; exact h0)
        refine ⟨x 1, ?_⟩
        funext i
        fin_cases i <;> simp [hx0, hx2]
      · rintro ⟨c, rfl⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [h]
    · have h0 : p 0 ≠ 0 := by
        intro h0
        apply hp
        exact pzero h0 (by linear_combination h - h0)
      have h1 : p 1 ≠ 0 := by
        intro h1
        apply hp
        exact pzero (by linear_combination h - h1) h1
      refine ⟨![0, 0, 1], fun h' => by have := congrFun h' 2; simp at this, fun x => ?_⟩
      rw [mv]
      constructor
      · rintro ⟨a0, a1, -⟩
        have hx0 : x 0 = 0 := (mul_eq_zero.mp a0).resolve_left h0
        have hx1 : x 1 = 0 := (mul_eq_zero.mp a1).resolve_left h1
        refine ⟨x 2, ?_⟩
        funext i
        fin_cases i <;> simp [hx0, hx1]
      · rintro ⟨c, rfl⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [h]
  · rw [sing_eq]
    exact Set.toFinite _

end

end OMA.S_mo_406669.D233M

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := by
  intro h
  have := h OMA.S_mo_406669.D233M.A0 OMA.S_mo_406669.D233M.B0 OMA.S_mo_406669.D233M.lef
  rw [OMA.S_mo_406669.D233M.ncard3] at this
  exact absurd this (by decide)
