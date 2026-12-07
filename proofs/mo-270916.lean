import OMAStatements.S_mo_270916

namespace OMA.Y2Aux_mo_270916
open OMA.S_mo_270916

def mkAut (g h : V → V) (hg : ∀ u v, g (u + v) = g u + g v) (h1 : ∀ v, h (g v) = v)
    (h2 : ∀ v, g (h v) = v) : W ≃* W where
  toFun x := Multiplicative.ofAdd (g (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (h (Multiplicative.toAdd x))
  left_inv x := by simp [h1]
  right_inv x := by simp [h2]
  map_mul' x y := by simp [hg]

/-- generic linear map given by a function on coordinates -/
def lin (g : V → V) (hg : ∀ u v, g (u + v) = g u + g v) (hinv : ∀ v, g (g v) = v) : W ≃* W :=
  mkAut g g hg hinv hinv

def gS : V → V := fun v => ![v 0, v 1 + v 0, v 2]
def gP01 : V → V := fun v => ![v 1, v 0, v 2]
def gP12 : V → V := fun v => ![v 0, v 2, v 1]
def gT : V → V := fun v => ![v 0 + v 1, v 1, v 2]
def gU : V → V := fun v => ![v 0, v 1 + v 2, v 2]

theorem addl (g : V → V) (hg : ∀ u v i, g (u + v) i = g u i + g v i) :
    ∀ u v, g (u + v) = g u + g v := fun u v => funext (hg u v)

theorem two_eq (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

def S : W ≃* W := lin gS (addl _ (by intro u v i; fin_cases i <;> simp [gS] <;> ring))
  (by intro v; funext i; fin_cases i <;> simp [gS, two_eq])
def P01 : W ≃* W := lin gP01 (addl _ (by intro u v i; fin_cases i <;> simp [gP01]))
  (by intro v; funext i; fin_cases i <;> simp [gP01])
def P12 : W ≃* W := lin gP12 (addl _ (by intro u v i; fin_cases i <;> simp [gP12]))
  (by intro v; funext i; fin_cases i <;> simp [gP12])
def T : W ≃* W := lin gT (addl _ (by intro u v i; fin_cases i <;> simp [gT] <;> ring))
  (by intro v; funext i; fin_cases i <;> simp [gT, two_eq])
def U : W ≃* W := lin gU (addl _ (by intro u v i; fin_cases i <;> simp [gU] <;> ring))
  (by intro v; funext i; fin_cases i <;> simp [gU, two_eq])

def E (i : Fin 3) : W := Multiplicative.ofAdd (Pi.single i 1)

theorem decomp (y : W) : y =
    Multiplicative.ofAdd (Pi.single 0 (Multiplicative.toAdd y 0) : V) *
    Multiplicative.ofAdd (Pi.single 1 (Multiplicative.toAdd y 1) : V) *
    Multiplicative.ofAdd (Pi.single 2 (Multiplicative.toAdd y 2) : V) := by
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> simp

theorem trivial_of_basis (χ : CharW) (h0 : χ (E 0) = 1) (h1 : χ (E 1) = 1) (h2 : χ (E 2) = 1) :
    ∀ y, χ y = 1 := by
  have key : ∀ (i : Fin 3) (c : ZMod 2), χ (E i) = 1 →
      χ (Multiplicative.ofAdd (Pi.single i c : V)) = 1 := by
    intro i c hi
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · rw [Pi.single_zero, ofAdd_zero, map_one]
    · exact hi
  intro y
  rw [decomp y, map_mul, map_mul, key 0 _ h0, key 1 _ h1, key 2 _ h2, one_mul, one_mul]

theorem cancel {χ : CharW} {a b : W} (h : χ (a * b) = χ b) : χ a = 1 := by
  rw [map_mul] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

end OMA.Y2Aux_mo_270916

open OMA.Y2Aux_mo_270916 in
open OMA.S_mo_270916 in
theorem OMA.solution : type_of% @OMA.S_mo_270916.main := by
  rintro ⟨e, H⟩
  -- e 1 is trivial
  have H1 : ∀ (a : W ≃* W) y, e 1 (a y) = e 1 y := by
    intro a y; have := H a 1 y; rwa [map_one] at this
  have hS1 : S (E 0) = E 1 * E 0 := by decide
  have hP01 : P01 (E 1) = E 0 := by decide
  have hP12 : P12 (E 1) = E 2 := by decide
  have a1 : e 1 (E 1) = 1 := cancel (b := E 0) (by rw [← hS1, H1])
  have a0 : e 1 (E 0) = 1 := by rw [← hP01, H1, a1]
  have a2 : e 1 (E 2) = 1 := by rw [← hP12, H1, a1]
  have triv1 := trivial_of_basis (e 1) a0 a1 a2
  -- e (E 0) is trivial
  have HE : ∀ (a : W ≃* W), a (E 0) = E 0 → ∀ y, e (E 0) (a y) = e (E 0) y := by
    intro a ha y; have := H a (E 0) y; rwa [ha] at this
  have hT0 : T (E 0) = E 0 := by decide
  have hP0 : P12 (E 0) = E 0 := by decide
  have hU0 : U (E 0) = E 0 := by decide
  have hT1 : T (E 1) = E 0 * E 1 := by decide
  have hU2 : U (E 2) = E 1 * E 2 := by decide
  have b0 : e (E 0) (E 0) = 1 := cancel (b := E 1) (by rw [← hT1, HE T hT0])
  have b1 : e (E 0) (E 1) = 1 := cancel (b := E 2) (by rw [← hU2, HE U hU0])
  have b2 : e (E 0) (E 2) = 1 := by rw [← hP12, HE P12 hP0, b1]
  have triv2 := trivial_of_basis (e (E 0)) b0 b1 b2
  have heq : e 1 = e (E 0) := MonoidHom.ext fun y => by rw [triv1 y, triv2 y]
  have := e.injective heq
  exact absurd this (by decide)
