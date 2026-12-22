import OMAStatements.S_mo_438635

/-! Proof of mo-438635 (own work). -/

namespace OMA.S_mo_438635

open Lean.Grind

namespace D235

theorem sqnn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rw [Int.neg_mul_neg] at this; exact this

theorem sq0 (x : Int) (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

theorem p1 (x y z : Int) (h : x*x + y*y + z*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have a := sqnn x; have b := sqnn y; have c := sqnn z
  exact ⟨sq0 x (by omega), sq0 y (by omega), sq0 z (by omega)⟩

theorem fsq0 {K : Type} [Field K] (x : K) (h : x * x = 0) : x = 0 := by
  refine Classical.byContradiction (fun hx => ?_)
  have : x * x⁻¹ = 1 := Field.mul_inv_cancel hx
  have e : x * x * x⁻¹ = 0 := by rw [h]; grind
  grind

theorem p2 {K : Type} [Field K] (i x y z : K) (hi : i*i = -1) (h : x*x+y*y+z*z = 0)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : (x ≠ 0 ∨ y ≠ 0) ∧ (x+i*y)*(-x+i*y) = z*z := by
  refine ⟨?_, by grind⟩
  refine Classical.byContradiction (fun hc => ?_)
  have hx : x = 0 := Classical.byContradiction (fun h' => hc (Or.inl h'))
  have hy : y = 0 := Classical.byContradiction (fun h' => hc (Or.inr h'))
  subst hx; subst hy
  have hz : z = 0 := fsq0 z (by grind)
  rcases hne with h1 | h1 | h1 <;> exact h1 (by first | rfl | exact hz)

theorem p3 {K : Type} [Field K] (u v w : K) (h : u*v = w*w) (hne : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    (u ≠ 0 ∧ (u*u,w*w,u*w) = (u*u,u*v,u*w)) ∨
    (v ≠ 0 ∧ (w*w,v*v,w*v) = (v*u,v*v,v*w)) := by
  by_cases hu : u = 0
  · subst hu
    have hw : w = 0 := fsq0 w (by grind)
    subst hw
    have hv : v ≠ 0 := by
      rcases hne with h1 | h1 | h1
      · exact absurd rfl h1
      · exact h1
      · exact absurd rfl h1
    right
    refine ⟨hv, ?_⟩
    have e1 : (0 : K) * 0 = v * 0 := by grind
    have e2 : (0 : K) * v = v * 0 := by grind
    rw [e1, e2]
  · left
    refine ⟨hu, ?_⟩
    rw [h]

theorem p4 {G Bk BX BY : Type} (mul : G → G → G)
      (d : BX → G → Int) (cx : Bk → BX) (cy : Bk → BY) (pull : BY → BX)
      (hd : ∀ b g h, d b (mul g h) = d b g + d b h)
      (hb : ∀ b, ∃ hi lo, ∀ g, lo ≤ d b g ∧ d b g ≤ hi)
      (hc : ∀ b, (∀ g, d b g = 0) → ∃ a, cx a = b)
      (hp : ∀ a, pull (cy a) = cx a) : ∀ b, ∃ y, pull y = b := by
  intro b
  have hz : ∀ g, d b g = 0 := by
    intro g
    let gk : Nat → G := fun k => Nat.rec g (fun _ x => mul x x) k
    have hgk : ∀ k, d b (gk k) = (2 ^ k : Int) * d b g := by
      intro k
      induction k with
      | zero => show d b g = (2 ^ 0 : Int) * d b g; rw [Int.pow_zero, Int.one_mul]
      | succ k ih =>
        show d b (mul (gk k) (gk k)) = (2 ^ (k + 1) : Int) * d b g
        rw [hd, ih, Int.pow_succ]; grind
    obtain ⟨hi, lo, hbd⟩ := hb b
    refine Classical.byContradiction (fun hne => ?_)
    let k := hi.toNat + (-lo).toNat + 1
    have hk : (k : Int) < (2 ^ k : Int) := by
      have := Nat.lt_two_pow_self (n := k)
      exact_mod_cast this
    have hb2 := hbd (gk k)
    have hb3 := hgk k
    rcases Int.lt_or_gt_of_ne hne with hneg | hpos
    · have : (2 ^ k : Int) * d b g ≤ -(2 ^ k : Int) := by
        have h1 : d b g ≤ -1 := by omega
        have h2 : (0 : Int) ≤ 2 ^ k := by omega
        have := Int.mul_le_mul_of_nonneg_left h1 h2
        grind
      generalize d b (gk k) = X at *
      generalize (2 : Int) ^ k * d b g = Y at *
      generalize (2 : Int) ^ k = P at *
      omega
    · have : (2 ^ k : Int) ≤ (2 ^ k : Int) * d b g := by
        have h1 : 1 ≤ d b g := by omega
        have h2 : (0 : Int) ≤ 2 ^ k := by omega
        have := Int.mul_le_mul_of_nonneg_left h1 h2
        grind
      generalize d b (gk k) = X at *
      generalize (2 : Int) ^ k * d b g = Y at *
      generalize (2 : Int) ^ k = P at *
      omega
  obtain ⟨a, ha⟩ := hc b hz
  exact ⟨cy a, by rw [hp, ha]⟩

end D235

end OMA.S_mo_438635

open OMA.S_mo_438635 in
theorem OMA.solution : type_of% @OMA.S_mo_438635.main :=
  ⟨D235.p1, fun i x y z hi h hne => D235.p2 i x y z hi h hne,
   fun u v w h hne => D235.p3 u v w h hne,
   fun mul d cx cy pull hd hb hc hp => D235.p4 mul d cx cy pull hd hb hc hp⟩
