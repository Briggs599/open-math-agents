import OMAStatements.S_mo_291249

/-! Proof of mo-291249 (own work). -/

namespace OMA.S_mo_291249

open Lean.Grind

namespace D235

theorem p1 {K : Type} [Field K] (s t q z l m : K) :
    (l*s*(m*q),l*t*(m*q),l*m*z) = (l*m*(s*q),l*m*(t*q),l*m*z) ∧
    ((l*m*1 = 1) → m*l = 1) ∧
    (l*1 = 1 → (m*q,l*m*z) = (m*q,m*z)) := by
  refine ⟨?_, fun h => by grind, fun h => ?_⟩
  · have e1 : l*s*(m*q) = l*m*(s*q) := by grind
    have e2 : l*t*(m*q) = l*m*(t*q) := by grind
    rw [e1, e2]
  · have e : l*m*z = m*z := by
      have hl : l = 1 := by grind
      rw [hl]; grind
    rw [e]

theorem p2 {K : Type} [Field K] (s t x y : K) (hst : s ≠ 0 ∨ t ≠ 0) :
    (x*t = y*s ↔ ∃ q, (s*q=x ∧ t*q=y) ∧ ∀ r, s*r=x ∧ t*r=y → r=q) := by
  constructor
  · intro h
    rcases hst with hs | ht
    · have hsi : s * s⁻¹ = 1 := Field.mul_inv_cancel hs
      refine ⟨x * s⁻¹, ⟨by grind, by grind⟩, fun r hr => ?_⟩
      have : s * r = s * (x * s⁻¹) := by grind
      grind
    · have hti : t * t⁻¹ = 1 := Field.mul_inv_cancel ht
      refine ⟨y * t⁻¹, ⟨by grind, by grind⟩, fun r hr => ?_⟩
      grind
  · rintro ⟨q, ⟨hx, hy⟩, _⟩
    rw [← hx, ← hy]; grind

theorem p3 : ¬ ∃ n k e f : Int, 0 < n ∧ 0 ≤ e ∧ 0 ≤ f ∧
      n*(deg 0 1).1 = k*e ∧ n*(deg 0 1).2 = k*f := by
  rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
  have h1' : -n = k * e := by
    have : (deg 0 1).1 = -1 := rfl
    rw [this] at h1; omega
  have h2' : n = k * f := by
    have : (deg 0 1).2 = 1 := rfl
    rw [this] at h2; omega
  rcases Int.lt_or_le 0 k with hk | hk
  · have := Int.mul_nonneg (Int.le_of_lt hk) he
    omega
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos hk) hf
    rw [Int.neg_mul] at this
    omega

theorem key :
    (∀ {K : Type} [Field K] (s t q z l m : K),
      (l*s*(m*q),l*t*(m*q),l*m*z) = (l*m*(s*q),l*m*(t*q),l*m*z) ∧
      ((l*m*1 = 1) → m*l = 1) ∧
      (l*1 = 1 → (m*q,l*m*z) = (m*q,m*z))) ∧
    (∀ {K : Type} [Field K] (s t x y : K), (s ≠ 0 ∨ t ≠ 0) →
      (x*t = y*s ↔ ∃ q, (s*q=x ∧ t*q=y) ∧
        ∀ r, s*r=x ∧ t*r=y → r=q)) ∧
    (¬ ∃ n k e f : Int, 0 < n ∧ 0 ≤ e ∧ 0 ≤ f ∧
      n*(deg 0 1).1 = k*e ∧ n*(deg 0 1).2 = k*f) ∧
    (∀ a b : Int, ∃ u v : Int, (u+v,v) = (a,b) ∧
      ∀ i j : Int, (i+j,j) = (a,b) → (i,j) = (u,v)) := by
  refine ⟨fun s t q z l m => p1 s t q z l m, fun s t x y h => p2 s t x y h, p3,
    fun a b => ⟨a - b, b, ?_, fun i j h => ?_⟩⟩
  · show (a - b + b, b) = (a, b)
    congr 1; omega
  · have h1 : i + j = a := congrArg Prod.fst h
    have h2 : j = b := congrArg Prod.snd h
    show (i, j) = (a - b, b)
    congr 1 <;> omega

end D235

end OMA.S_mo_291249

open OMA.S_mo_291249 in
theorem OMA.solution : type_of% @OMA.S_mo_291249.main := D235.key
