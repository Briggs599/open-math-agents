import OMAStatements.S_mo_306196

namespace P306196

open OMA.S_mo_306196

theorem it_mul {G : Type} [Group G] (φ : G →* G) :
    ∀ (m : ℕ) (x y : G), φ^[m] (x * y) = φ^[m] x * φ^[m] y
  | 0, _, _ => rfl
  | m + 1, x, y => by
    show φ^[m] (φ (x * y)) = φ^[m] (φ x) * φ^[m] (φ y)
    rw [map_mul, it_mul φ m]

theorem it_inv {G : Type} [Group G] (φ : G →* G) :
    ∀ (m : ℕ) (x : G), φ^[m] x⁻¹ = (φ^[m] x)⁻¹
  | 0, _ => rfl
  | m + 1, x => by
    show φ^[m] (φ x⁻¹) = (φ^[m] (φ x))⁻¹
    rw [map_inv, it_inv φ m]

theorem it_succ {G : Type} [Group G] (φ : G →* G) :
    ∀ (m : ℕ) (x : G), φ^[m + 1] x = φ (φ^[m] x)
  | 0, _ => rfl
  | m + 1, x => it_succ φ m (φ x)

theorem it_add {G : Type} [Group G] (φ : G →* G) (n : ℕ) (x : G) :
    ∀ m : ℕ, φ^[m + n] x = φ^[m] (φ^[n] x)
  | 0 => by
    show φ^[0 + n] x = φ^[n] x
    rw [Nat.zero_add]
  | m + 1 => by rw [Nat.add_right_comm m 1 n, it_succ φ (m + n), it_succ φ m, it_add φ n x m]

theorem cob {G : Type} [Group G] (φ : G →* G) (B : G) :
    IsOneCocycle φ (fun n => B⁻¹ * φ^[n] B) := by
  unfold IsOneCocycle
  intro m n
  show B⁻¹ * φ^[m + n] B = B⁻¹ * φ^[m] B * φ^[m] (B⁻¹ * φ^[n] B)
  rw [it_mul, it_inv, it_add, mul_assoc, mul_inv_cancel_left]

def sq {G : Type} [Group G] (φ : G →* G) (A : G) : ℕ → G
  | 0 => 1
  | n + 1 => A * φ (sq φ A n)

theorem sq_cocycle {G : Type} [Group G] (φ : G →* G) (A : G) :
    IsOneCocycle φ (sq φ A) := by
  unfold IsOneCocycle
  intro m n
  induction m with
  | zero =>
    rw [Nat.zero_add]
    show sq φ A n = 1 * sq φ A n
    rw [one_mul]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n]
    show A * φ (sq φ A (m + n)) = A * φ (sq φ A m) * φ^[m + 1] (sq φ A n)
    rw [ih, map_mul, it_succ, mul_assoc]

theorem sq_one {G : Type} [Group G] (φ : G →* G) (A : G) : sq φ A 1 = A := by
  show A * φ 1 = A
  rw [map_one, mul_one]

theorem coc_zero {G : Type} [Group G] (φ : G →* G) {α : ℕ → G}
    (h : IsOneCocycle φ α) : α 0 = 1 := by
  unfold IsOneCocycle at h
  have h0 : α 0 = α 0 * α 0 := h 0 0
  have h1 : α 0 * α 0 = α 0 * 1 := by rw [mul_one]; exact h0.symm
  exact mul_left_cancel h1

theorem coc_succ {G : Type} [Group G] (φ : G →* G) {α : ℕ → G}
    (h : IsOneCocycle φ α) (n : ℕ) : α (n + 1) = α 1 * φ (α n) := by
  unfold IsOneCocycle at h
  have h1 : α (1 + n) = α 1 * φ (α n) := h 1 n
  rw [Nat.add_comm 1 n] at h1
  exact h1

theorem coc_eq {G : Type} [Group G] (φ : G →* G) {α β : ℕ → G}
    (hα : IsOneCocycle φ α) (hβ : IsOneCocycle φ β) (h1 : α 1 = β 1) : α = β := by
  funext n
  induction n with
  | zero => rw [coc_zero φ hα, coc_zero φ hβ]
  | succ n ih => rw [coc_succ φ hα, coc_succ φ hβ, ih, h1]

theorem main' : type_of% @OMA.S_mo_306196.main := by
  intro G _ φ
  refine ⟨fun B => cob φ B, fun A => ?_, ?_⟩
  · refine ExistsUnique.intro (sq φ A) ⟨sq_cocycle φ A, sq_one φ A⟩ ?_
    intro β hβ
    exact coc_eq φ hβ.1 (sq_cocycle φ A) (by rw [hβ.2, sq_one])
  · intro α hα
    constructor
    · intro hc
      obtain ⟨B, hB⟩ := hc
      exact ⟨B, hB 1⟩
    · intro hc
      obtain ⟨B, hB⟩ := hc
      show ∃ B : G, ∀ n : ℕ, α n = B⁻¹ * φ^[n] B
      exact ⟨B, fun n => congrFun (coc_eq φ hα (cob φ B) hB) n⟩

end P306196

theorem OMA.solution : type_of% @OMA.S_mo_306196.main := P306196.main'
