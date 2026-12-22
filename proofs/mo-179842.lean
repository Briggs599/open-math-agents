import OMAStatements.S_mo_179842
import Mathlib

/-! Own proof of mo-179842 (lane D180).
(1) For `α ≠ β` the eigenvectors `(1, -β)`, `(1, -α)` of `M = [[α + β, 1], [-αβ, 0]]` give
`P = [[1, 1], [-β, -α]]`, `Q = P⁻¹ = (β - α)⁻¹ [[-α, -1], [β, 1]]` and `Q M P = diag(α, β)`.
If `α = β` and `Q M P = D` with `P Q = Q P = 1`, then `M P = P D`; for each column `v` of `P`
the quantity `w = α v₀ + v₁` satisfies `w² = v₁ (row 0) - v₀ (row 1)` of `M v = d v`, so
`w = 0`, i.e. both columns lie on the line `v₁ = -α v₀`, so `det P = 0`, contradicting
`det P det Q = det (P Q) = 1`.
(2) Direct computation.
(3) `a² = 4 p^(2m-1)` forces `a = 2b`, `b² = p^(2m-1)`, and comparing `p`-adic valuations
gives `2 v = 2m - 1`.
(4) Special case `α = β = p^m` of (1). -/

namespace OMA.S_mo_179842.Proof

open OMA.S_mo_179842

section Mat

variable {K : Type*} [Field K]

theorem up00 (a c : K) : upMatrix a c 0 0 = a := rfl
theorem up01 (a c : K) : upMatrix a c 0 1 = 1 := rfl
theorem up10 (a c : K) : upMatrix a c 1 0 = -c := rfl
theorem up11 (a c : K) : upMatrix a c 1 1 = 0 := rfl

theorem md00 (a b : K) : matDiag a b 0 0 = a := by
  first
  | rfl
  | simp [matDiag]
theorem md01 (a b : K) : matDiag a b 0 1 = 0 := by
  first
  | rfl
  | simp [matDiag]
theorem md10 (a b : K) : matDiag a b 1 0 = 0 := by
  first
  | rfl
  | simp [matDiag]
theorem md11 (a b : K) : matDiag a b 1 1 = b := by
  first
  | rfl
  | simp [matDiag]

theorem mi00 : (matId : Fin 2 → Fin 2 → K) 0 0 = 1 := by
  first
  | rfl
  | simp [matId]
theorem mi01 : (matId : Fin 2 → Fin 2 → K) 0 1 = 0 := by
  first
  | rfl
  | simp [matId]
theorem mi10 : (matId : Fin 2 → Fin 2 → K) 1 0 = 0 := by
  first
  | rfl
  | simp [matId]
theorem mi11 : (matId : Fin 2 → Fin 2 → K) 1 1 = 1 := by
  first
  | rfl
  | simp [matId]

theorem fun2_ext {f g : Fin 2 → Fin 2 → K} (h00 : f 0 0 = g 0 0) (h01 : f 0 1 = g 0 1)
    (h10 : f 1 0 = g 1 0) (h11 : f 1 1 = g 1 1) : f = g := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem matMul_apply (A B : Fin 2 → Fin 2 → K) (i j : Fin 2) :
    matMul A B i j = A i 0 * B 0 j + A i 1 * B 1 j := rfl

theorem matMul_assoc (A B C : Fin 2 → Fin 2 → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul_apply]
  ring

theorem matMul_id_left (A : Fin 2 → Fin 2 → K) : matMul matId A = A := by
  apply fun2_ext <;> simp only [matMul_apply, mi00, mi01, mi10, mi11] <;> ring

/-- The diagonalising matrix of part 1. -/
def Pm (α β : K) : Fin 2 → Fin 2 → K := fun i j =>
  if i = 0 then 1 else (if j = 0 then -β else -α)

/-- Its inverse. -/
noncomputable def Qm (α β : K) : Fin 2 → Fin 2 → K := fun i j =>
  if i = 0 then (if j = 0 then -α / (β - α) else -1 / (β - α))
  else (if j = 0 then β / (β - α) else 1 / (β - α))

theorem Pm00 (α β : K) : Pm α β 0 0 = 1 := by
  first
  | rfl
  | simp [Pm]
theorem Pm01 (α β : K) : Pm α β 0 1 = 1 := by
  first
  | rfl
  | simp [Pm]
theorem Pm10 (α β : K) : Pm α β 1 0 = -β := by
  first
  | rfl
  | simp [Pm]
theorem Pm11 (α β : K) : Pm α β 1 1 = -α := by
  first
  | rfl
  | simp [Pm]
theorem Qm00 (α β : K) : Qm α β 0 0 = -α / (β - α) := by
  first
  | rfl
  | simp [Qm]
theorem Qm01 (α β : K) : Qm α β 0 1 = -1 / (β - α) := by
  first
  | rfl
  | simp [Qm]
theorem Qm10 (α β : K) : Qm α β 1 0 = β / (β - α) := by
  first
  | rfl
  | simp [Qm]
theorem Qm11 (α β : K) : Qm α β 1 1 = 1 / (β - α) := by
  first
  | rfl
  | simp [Qm]

theorem diag_of_ne (α β : K) (hne : α ≠ β) : IsDiagOver (upMatrix (α + β) (α * β)) := by
  have hba : β - α ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  refine ⟨Pm α β, Qm α β, α, β, ?_, ?_, ?_⟩
  · apply fun2_ext <;>
      simp only [matMul_apply, Pm00, Pm01, Pm10, Pm11, Qm00, Qm01, Qm10, Qm11,
        mi00, mi01, mi10, mi11] <;>
      field_simp <;> ring
  · apply fun2_ext <;>
      simp only [matMul_apply, Pm00, Pm01, Pm10, Pm11, Qm00, Qm01, Qm10, Qm11,
        mi00, mi01, mi10, mi11] <;>
      field_simp <;> ring
  · apply fun2_ext <;>
      simp only [matMul_apply, Pm00, Pm01, Pm10, Pm11, Qm00, Qm01, Qm10, Qm11,
        up00, up01, up10, up11, md00, md01, md10, md11] <;>
      field_simp <;> ring

theorem not_diag_of_eq (α : K) : ¬ IsDiagOver (upMatrix (α + α) (α * α)) := by
  rintro ⟨P, Q, d₁, d₂, hPQ, hQP, hD⟩
  have hMP : matMul (upMatrix (α + α) (α * α)) P = matMul P (matDiag d₁ d₂) := by
    rw [← hD, ← matMul_assoc, hPQ, matMul_id_left]
  have e00 := congrFun (congrFun hMP 0) 0
  have e01 := congrFun (congrFun hMP 0) 1
  have e10 := congrFun (congrFun hMP 1) 0
  have e11 := congrFun (congrFun hMP 1) 1
  simp only [matMul_apply, up00, up01, up10, up11, md00, md01, md10, md11] at e00 e01 e10 e11
  have f00 := congrFun (congrFun hPQ 0) 0
  have f01 := congrFun (congrFun hPQ 0) 1
  have f10 := congrFun (congrFun hPQ 1) 0
  have f11 := congrFun (congrFun hPQ 1) 1
  simp only [matMul_apply, mi00, mi01, mi10, mi11] at f00 f01 f10 f11
  have hw0 : (α * P 0 0 + P 1 0) ^ 2 = 0 := by
    linear_combination (P 1 0) * e00 - (P 0 0) * e10
  have hw1 : (α * P 0 1 + P 1 1) ^ 2 = 0 := by
    linear_combination (P 1 1) * e01 - (P 0 1) * e11
  have hw0' : α * P 0 0 + P 1 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hw0
  have hw1' : α * P 0 1 + P 1 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hw1
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = 0 := by
    linear_combination (P 0 0) * hw1' - (P 0 1) * hw0'
  have hprod : (P 0 0 * P 1 1 - P 0 1 * P 1 0) * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) = 1 := by
    linear_combination (P 1 0 * Q 0 1 + P 1 1 * Q 1 1) * f00 + f11 -
      (P 1 0 * Q 0 0 + P 1 1 * Q 1 0) * f01
  rw [hdet, zero_mul] at hprod
  exact zero_ne_one hprod

end Mat

theorem part1 : ∀ (K : Type*) [Field K] (a c α β : K),
    α + β = a → α * β = c → (IsDiagOver (upMatrix a c) ↔ α ≠ β) := by
  intro K _ a c α β hs hp
  subst hs
  subst hp
  constructor
  · intro hD heq
    subst heq
    exact not_diag_of_eq α hD
  · intro hne
    exact diag_of_ne α β hne

theorem part2 : ∀ (K : Type*) [Field K] (α : K),
    upMatrix (α + α) (α * α) ≠ matDiag α α ∧
    matMul (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j)
           (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j) =
      fun _ _ => 0 := by
  intro K _ α
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    rw [up01, md01] at this
    exact one_ne_zero this
  · apply fun2_ext <;>
      simp only [matMul_apply, up00, up01, up10, up11, md00, md01, md10, md11] <;> ring

theorem part4 : ∀ (K : Type*) [Field K] (p : K) (m : ℕ),
    ¬ IsDiagOver (upMatrix (p ^ m + p ^ m) (p ^ (2 * m))) := by
  intro K _ p m
  have h : p ^ (2 * m) = p ^ m * p ^ m := by rw [two_mul, pow_add]
  rw [h]
  exact not_diag_of_eq (p ^ m)


theorem part3 : ∀ (p m : ℕ) (a : ℤ),
    IsPrimeNat p → 1 ≤ m →
    a * a ≠ 4 * ((p ^ (2 * m - 1) : ℕ) : ℤ) := by
  intro p m a hp hm h
  have hpp : p.Prime := Nat.prime_def.2 hp
  haveI := Fact.mk hpp
  have hev : Even (a * a) := ⟨2 * ((p ^ (2 * m - 1) : ℕ) : ℤ), by rw [h]; ring⟩
  have ha : Even a := (Int.even_mul.1 hev).elim id id
  obtain ⟨b, rfl⟩ := ha
  have hb : b * b = ((p ^ (2 * m - 1) : ℕ) : ℤ) := by linarith
  have hn : b.natAbs * b.natAbs = p ^ (2 * m - 1) := by
    have h1 : ((b.natAbs * b.natAbs : ℕ) : ℤ) = b * b := Int.natAbs_mul_self
    rw [hb] at h1
    exact_mod_cast h1
  have hpos : 0 < p ^ (2 * m - 1) := pow_pos hpp.pos _
  have hb0 : b.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hn
    exact absurd hn (ne_of_lt hpos)
  have hv := congrArg (padicValNat p) hn
  rw [padicValNat.mul hb0 hb0, padicValNat.prime_pow] at hv
  omega

end OMA.S_mo_179842.Proof

open OMA.S_mo_179842.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_179842.main :=
  ⟨part1, part2, part3, part4⟩
