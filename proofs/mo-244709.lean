import OMAStatements.S_mo_244709
import Mathlib

/-! Own proof of mo-244709 (lane D188).
* Part 1: all Witt-vector identities are polynomial identities in the components.
* Part 2: `W₂(A × A) ≅ W₂(A) × W₂(A)` componentwise; with `E = ((1,0),(0,0))`, `F = ((0,1),(0,0))`
  every `x` equals `Δ(x_A) E + Δ(x_B) F`, so a `W₂(A)`-algebra map is determined by the idempotent
  image of `E`. Idempotents lift uniquely along square-zero surjections (`e = 3c² - 2c³`).
  For the second statement `x = (x₀, 0) + V(x₁)` and `q ∘ φ ∘ V = 0`.
* Part 3: with `2u = 1` the explicit ghost inverse and idempotents `e₀, e₁` give the adjunction;
  everything reduces to identities `≡ 0 mod (2u - 1)` (via `linear_combination`). -/

namespace OMA.S_mo_244709.Proof

open OMA.S_mo_244709

theorem W_ext {R : Type} {x y : Witt2 R} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x
  cases y
  exact congrArg₂ Witt2.mk h0 h1

theorem P_ext {R : Type} {x y : Prod2 R} (h0 : x.fst = y.fst) (h1 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  exact congrArg₂ Prod2.mk h0 h1

section Hom

variable {R S : Type} [CommRing R] [CommRing S]

theorem hzero (f : CRingHom R S) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [add_zero] at h
  linear_combination -h

theorem hsub (f : CRingHom R S) (x y : R) : f.toFun (x - y) = f.toFun x - f.toFun y := by
  have h := f.map_add (x - y) y
  rw [sub_add_cancel] at h
  linear_combination -h

theorem hneg (f : CRingHom R S) (x : R) : f.toFun (-x) = -f.toFun x := by
  have h := f.map_add (-x) x
  rw [neg_add_cancel, hzero] at h
  linear_combination -h

theorem htwo (f : CRingHom R S) : f.toFun 2 = 2 := by
  have h := f.map_add 1 1
  rw [f.map_one] at h
  norm_num at h
  exact h

theorem hthree (f : CRingHom R S) : f.toFun 3 = 3 := by
  have h := f.map_add 2 1
  rw [htwo, f.map_one] at h
  norm_num at h
  exact h

theorem wzero (α : Witt2Hom R S) : α.toFun (witt2Zero R) = 0 := by
  have h := α.map_add (witt2Zero R) (witt2Zero R)
  have e : witt2Add (witt2Zero R) (witt2Zero R) = witt2Zero R :=
    W_ext (by show (0 : R) + 0 = 0; ring) (by show (0 : R) + 0 - 0 * 0 = 0; ring)
  rw [e] at h
  linear_combination -h

end Hom

section Witt

variable {R : Type} [CommRing R]

theorem mul_one' (y : Witt2 R) : witt2Mul y (witt2One R) = y :=
  W_ext (by show y.c0 * 1 = y.c0; ring)
    (by show y.c0 * y.c0 * 0 + 1 * 1 * y.c1 + 2 * (y.c1 * 0) = y.c1; ring)

theorem mul_zero' (y : Witt2 R) : witt2Mul y (witt2Zero R) = witt2Zero R :=
  W_ext (by show y.c0 * 0 = 0; ring)
    (by show y.c0 * y.c0 * 0 + 0 * 0 * y.c1 + 2 * (y.c1 * 0) = 0; ring)

theorem add_zero' (y : Witt2 R) : witt2Add y (witt2Zero R) = y :=
  W_ext (by show y.c0 + 0 = y.c0; ring) (by show y.c1 + 0 - y.c0 * 0 = y.c1; ring)

theorem zero_add' (y : Witt2 R) : witt2Add (witt2Zero R) y = y :=
  W_ext (by show 0 + y.c0 = y.c0; ring) (by show 0 + y.c1 - 0 * y.c0 = y.c1; ring)

theorem gh_add (x y : Witt2 R) :
    witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y := by
  show (x.c0 + y.c0) * (x.c0 + y.c0) + 2 * (x.c1 + y.c1 - x.c0 * y.c0) =
    (x.c0 * x.c0 + 2 * x.c1) + (y.c0 * y.c0 + 2 * y.c1)
  ring

theorem gh_mul (x y : Witt2 R) :
    witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y := by
  show (x.c0 * y.c0) * (x.c0 * y.c0) +
      2 * (x.c0 * x.c0 * y.c1 + y.c0 * y.c0 * x.c1 + 2 * (x.c1 * y.c1)) =
    (x.c0 * x.c0 + 2 * x.c1) * (y.c0 * y.c0 + 2 * y.c1)
  ring

theorem part1 (A : Type) [CommRing A] :
      IsWitt2CommRing A ∧
      (∀ (B : Type) [CommRing B] (f : CRingHom A B),
        witt2Map f (witt2One A) = witt2One B ∧
        (∀ x y, witt2Map f (witt2Add x y) = witt2Add (witt2Map f x) (witt2Map f y)) ∧
        (∀ x y, witt2Map f (witt2Mul x y) = witt2Mul (witt2Map f x) (witt2Map f y))) ∧
      (∀ x y : Witt2 A,
        witt2Trunc (witt2Add x y) = witt2Trunc x + witt2Trunc y ∧
        witt2Trunc (witt2Mul x y) = witt2Trunc x * witt2Trunc y ∧
        witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y ∧
        witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y) ∧
      (∀ x : Witt2 A, witt2Trunc x = 0 ↔ ∃ a : A, witt2Versch a = x) ∧
      ((2 : A) = 0 → ∀ a b : A, witt2Mul (witt2Versch a) (witt2Versch b) = witt2Zero A) := by
  refine ⟨⟨fun x y z => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun x y z => ?_,
    fun x y => ?_, fun x => ?_, fun x y z => ?_⟩, fun B _ f => ⟨?_, fun x y => ?_, fun x y => ?_⟩,
    fun x y => ⟨rfl, rfl, gh_add x y, gh_mul x y⟩, fun x => ?_, ?_⟩
  all_goals try (refine W_ext ?_ ?_ <;>
    simp only [witt2Add, witt2Mul, witt2Neg, witt2Zero, witt2One] <;> ring1)
  · exact W_ext f.map_one (hzero f)
  · refine W_ext (f.map_add _ _) ?_
    show f.toFun (x.c1 + y.c1 - x.c0 * y.c0) = f.toFun x.c1 + f.toFun y.c1 - f.toFun x.c0 * f.toFun y.c0
    rw [hsub, f.map_add, f.map_mul]
  · refine W_ext (f.map_mul _ _) ?_
    show f.toFun (x.c0 * x.c0 * y.c1 + y.c0 * y.c0 * x.c1 + 2 * (x.c1 * y.c1)) =
      f.toFun x.c0 * f.toFun x.c0 * f.toFun y.c1 + f.toFun y.c0 * f.toFun y.c0 * f.toFun x.c1 +
        2 * (f.toFun x.c1 * f.toFun y.c1)
    simp only [f.map_add, f.map_mul, htwo]
  · constructor
    · intro h
      exact ⟨x.c1, W_ext h.symm rfl⟩
    · rintro ⟨a, rfl⟩
      rfl
  · intro h2 a b
    refine W_ext (by show (0 : A) * 0 = 0; ring) ?_
    show (0 : A) * 0 * b + 0 * 0 * a + 2 * (a * b) = 0
    rw [h2]
    ring

end Witt


section Prod

variable {A : Type} [CommRing A]

theorem P_sub_fst (x y : Prod2 A) : (x - y).fst = x.fst - y.fst :=
  calc (x - y).fst = (x + -y).fst := by rw [sub_eq_add_neg]
    _ = x.fst + -y.fst := rfl
    _ = x.fst - y.fst := (sub_eq_add_neg _ _).symm

theorem P_sub_snd (x y : Prod2 A) : (x - y).snd = x.snd - y.snd :=
  calc (x - y).snd = (x + -y).snd := by rw [sub_eq_add_neg]
    _ = x.snd + -y.snd := rfl
    _ = x.snd - y.snd := (sub_eq_add_neg _ _).symm

theorem P_two : (2 : Prod2 A) = ⟨2, 2⟩ := by
  have h : (2 : Prod2 A) = 1 + 1 := one_add_one_eq_two.symm
  rw [h]
  show (⟨1 + 1, 1 + 1⟩ : Prod2 A) = ⟨2, 2⟩
  rw [one_add_one_eq_two]

/-- First component of a Witt vector over `A × A`. -/
def fW (x : Witt2 (Prod2 A)) : Witt2 A := ⟨x.c0.fst, x.c1.fst⟩

/-- Second component of a Witt vector over `A × A`. -/
def sW (x : Witt2 (Prod2 A)) : Witt2 A := ⟨x.c0.snd, x.c1.snd⟩

theorem fW_c0 (x : Witt2 (Prod2 A)) : (fW x).c0 = x.c0.fst := rfl
theorem sW_c0 (x : Witt2 (Prod2 A)) : (sW x).c0 = x.c0.snd := rfl

theorem fW_add (x y : Witt2 (Prod2 A)) : fW (witt2Add x y) = witt2Add (fW x) (fW y) := by
  refine W_ext rfl ?_
  show (x.c1 + y.c1 - x.c0 * y.c0).fst = (x.c1 + y.c1).fst - (x.c0 * y.c0).fst
  exact P_sub_fst _ _

theorem sW_add (x y : Witt2 (Prod2 A)) : sW (witt2Add x y) = witt2Add (sW x) (sW y) := by
  refine W_ext rfl ?_
  show (x.c1 + y.c1 - x.c0 * y.c0).snd = (x.c1 + y.c1).snd - (x.c0 * y.c0).snd
  exact P_sub_snd _ _

theorem fW_mul (x y : Witt2 (Prod2 A)) : fW (witt2Mul x y) = witt2Mul (fW x) (fW y) := by
  refine W_ext rfl ?_
  have h2 : (2 : Prod2 A).fst = 2 := congrArg Prod2.fst P_two
  show x.c0.fst * x.c0.fst * y.c1.fst + y.c0.fst * y.c0.fst * x.c1.fst +
      (2 : Prod2 A).fst * (x.c1.fst * y.c1.fst) =
    x.c0.fst * x.c0.fst * y.c1.fst + y.c0.fst * y.c0.fst * x.c1.fst + 2 * (x.c1.fst * y.c1.fst)
  rw [h2]

theorem sW_mul (x y : Witt2 (Prod2 A)) : sW (witt2Mul x y) = witt2Mul (sW x) (sW y) := by
  refine W_ext rfl ?_
  have h2 : (2 : Prod2 A).snd = 2 := congrArg Prod2.snd P_two
  show x.c0.snd * x.c0.snd * y.c1.snd + y.c0.snd * y.c0.snd * x.c1.snd +
      (2 : Prod2 A).snd * (x.c1.snd * y.c1.snd) =
    x.c0.snd * x.c0.snd * y.c1.snd + y.c0.snd * y.c0.snd * x.c1.snd + 2 * (x.c1.snd * y.c1.snd)
  rw [h2]

theorem fW_map (x : Witt2 A) : fW (witt2Map (prod2Diag A) x) = x := W_ext rfl rfl
theorem sW_map (x : Witt2 A) : sW (witt2Map (prod2Diag A) x) = x := W_ext rfl rfl
theorem fW_one : fW (witt2One (Prod2 A)) = witt2One A := W_ext rfl rfl
theorem sW_one : sW (witt2One (Prod2 A)) = witt2One A := W_ext rfl rfl

theorem W_eq_of {x y : Witt2 (Prod2 A)} (h1 : fW x = fW y) (h2 : sW x = sW y) : x = y :=
  W_ext (P_ext (congrArg Witt2.c0 h1) (congrArg Witt2.c0 h2))
    (P_ext (congrArg Witt2.c1 h1) (congrArg Witt2.c1 h2))

/-- The idempotent `((1,0),(0,0))`. -/
def EE : Witt2 (Prod2 A) := ⟨⟨1, 0⟩, ⟨0, 0⟩⟩

/-- The idempotent `((0,1),(0,0))`. -/
def FF : Witt2 (Prod2 A) := ⟨⟨0, 1⟩, ⟨0, 0⟩⟩

theorem fW_E : fW (EE : Witt2 (Prod2 A)) = witt2One A := W_ext rfl rfl
theorem sW_E : sW (EE : Witt2 (Prod2 A)) = witt2Zero A := W_ext rfl rfl
theorem fW_F : fW (FF : Witt2 (Prod2 A)) = witt2Zero A := W_ext rfl rfl
theorem sW_F : sW (FF : Witt2 (Prod2 A)) = witt2One A := W_ext rfl rfl

theorem EF_one : witt2Add (EE : Witt2 (Prod2 A)) FF = witt2One (Prod2 A) := by
  apply W_eq_of
  · rw [fW_add, fW_E, fW_F, add_zero', fW_one]
  · rw [sW_add, sW_E, sW_F, zero_add', sW_one]

theorem EE_idem : witt2Mul (EE : Witt2 (Prod2 A)) EE = EE := by
  apply W_eq_of
  · rw [fW_mul, fW_E, mul_one']
  · rw [sW_mul, sW_E, mul_zero']

theorem decomp (x : Witt2 (Prod2 A)) :
    x = witt2Add (witt2Mul (witt2Map (prod2Diag A) (fW x)) EE)
      (witt2Mul (witt2Map (prod2Diag A) (sW x)) FF) := by
  apply W_eq_of
  · rw [fW_add, fW_mul, fW_mul, fW_map, fW_map, fW_E, fW_F, mul_one', mul_zero', add_zero']
  · rw [sW_add, sW_mul, sW_mul, sW_map, sW_map, sW_E, sW_F, mul_one', mul_zero', zero_add']

end Prod

section Lift

variable {C Cbar : Type} [CommRing C] [CommRing Cbar]

theorem idem_lift (q : CRingHom C Cbar)
    (hsq : ∀ c d : C, q.toFun c = 0 → q.toFun d = 0 → c * d = 0) (c : C)
    (hc : q.toFun c * q.toFun c = q.toFun c) :
    (3 * (c * c) - 2 * (c * c * c)) * (3 * (c * c) - 2 * (c * c * c)) =
        3 * (c * c) - 2 * (c * c * c) ∧
      q.toFun (3 * (c * c) - 2 * (c * c * c)) = q.toFun c := by
  have hq0 : q.toFun (c * c - c) = 0 := by
    rw [hsub, q.map_mul, hc, sub_self]
  have hn := hsq _ _ hq0 hq0
  refine ⟨?_, ?_⟩
  · linear_combination ((2 * c - 3) * (2 * c + 1)) * hn
  · simp only [hsub, q.map_mul, hthree, htwo]
    linear_combination (1 - 2 * q.toFun c) * hc

theorem idem_unique (q : CRingHom C Cbar)
    (hsq : ∀ c d : C, q.toFun c = 0 → q.toFun d = 0 → c * d = 0) {e1 e2 : C}
    (h1 : e1 * e1 = e1) (h2 : e2 * e2 = e2) (hq : q.toFun e1 = q.toFun e2) : e1 = e2 := by
  have hd : q.toFun (e1 - e2) = 0 := by rw [hsub, hq, sub_self]
  have h3 := hsq _ _ hd hd
  linear_combination (e1 - e2) * h3 - (e1 + 1 - 3 * e2) * h1 - (3 * e1 - e2 - 1) * h2

end Lift

theorem AH_ext {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {sB : CRingHom A B}
    {sC : CRingHom A C} {f g : AlgHom sB sC} (h : ∀ b, f.hom.toFun b = g.hom.toFun b) :
    f = g := by
  obtain ⟨⟨f1, _, _, _⟩, _⟩ := f
  obtain ⟨⟨g1, _, _, _⟩, _⟩ := g
  have e : f1 = g1 := funext h
  subst e
  rfl

theorem WAH_ext {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {sB : CRingHom A B}
    {α : Witt2Hom A C} {f g : Witt2AlgHom sB α} (h : ∀ x, f.hom.toFun x = g.hom.toFun x) :
    f = g := by
  obtain ⟨⟨f1, _, _, _⟩, _⟩ := f
  obtain ⟨⟨g1, _, _, _⟩, _⟩ := g
  have e : f1 = g1 := funext h
  subst e
  rfl

theorem etale (A : Type) [CommRing A] : IsWitt2FormallyEtale (prod2Diag A) := by
  intro C Cbar _ _ α sCbar red ψ
  have hsq := red.sq_zero
  have h10 : ψ.hom.toFun ⟨1, 0⟩ * ψ.hom.toFun ⟨1, 0⟩ = ψ.hom.toFun ⟨1, 0⟩ := by
    rw [← ψ.hom.map_mul]
    congr 1
    exact P_ext (by show (1 : A) * 1 = 1; ring) (by show (0 : A) * 0 = 0; ring)
  have h01 : ψ.hom.toFun ⟨0, 1⟩ = 1 - ψ.hom.toFun ⟨1, 0⟩ := by
    have h := ψ.hom.map_add ⟨1, 0⟩ ⟨0, 1⟩
    have e : (⟨1, 0⟩ : Prod2 A) + (⟨0, 1⟩ : Prod2 A) = 1 :=
      P_ext (by show (1 : A) + 0 = 1; ring) (by show (0 : A) + 1 = 1; ring)
    rw [e, ψ.hom.map_one] at h
    linear_combination -h
  obtain ⟨c, hc⟩ := red.q_surj (ψ.hom.toFun ⟨1, 0⟩)
  have hcc : red.q.toFun c * red.q.toFun c = red.q.toFun c := by rw [hc]; exact h10
  obtain ⟨he, hqe⟩ := idem_lift red.q hsq c hcc
  have repr : ∀ φ : Witt2AlgHom (prod2Diag A) α, ∀ x,
      φ.hom.toFun x = α.toFun (fW x) * φ.hom.toFun EE + α.toFun (sW x) * (1 - φ.hom.toFun EE) := by
    intro φ x
    have hF : φ.hom.toFun FF = 1 - φ.hom.toFun EE := by
      have h := φ.hom.map_add EE FF
      rw [EF_one, φ.hom.map_one] at h
      linear_combination -h
    calc φ.hom.toFun x = φ.hom.toFun (witt2Add (witt2Mul (witt2Map (prod2Diag A) (fW x)) EE)
          (witt2Mul (witt2Map (prod2Diag A) (sW x)) FF)) := congrArg φ.hom.toFun (decomp x)
      _ = α.toFun (fW x) * φ.hom.toFun EE + α.toFun (sW x) * (1 - φ.hom.toFun EE) := by
          rw [φ.hom.map_add, φ.hom.map_mul, φ.hom.map_mul, φ.commutes, φ.commutes, hF]
  have idemφ : ∀ φ : Witt2AlgHom (prod2Diag A) α,
      φ.hom.toFun EE * φ.hom.toFun EE = φ.hom.toFun EE := by
    intro φ
    rw [← φ.hom.map_mul, EE_idem]
  refine ⟨⟨⟨⟨fun x => α.toFun (fW x) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW x) * (1 - (3 * (c * c) - 2 * (c * c * c))), ?_, fun x y => ?_, fun x y => ?_⟩,
      fun x => ?_⟩, fun x => ?_⟩, fun φ₁ φ₂ h₁ h₂ => ?_⟩
  · show α.toFun (fW (witt2One _)) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW (witt2One _)) * (1 - (3 * (c * c) - 2 * (c * c * c))) = 1
    rw [fW_one, sW_one, α.map_one]
    ring
  · show α.toFun (fW (witt2Add x y)) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW (witt2Add x y)) * (1 - (3 * (c * c) - 2 * (c * c * c))) =
      (α.toFun (fW x) * (3 * (c * c) - 2 * (c * c * c)) +
        α.toFun (sW x) * (1 - (3 * (c * c) - 2 * (c * c * c)))) +
      (α.toFun (fW y) * (3 * (c * c) - 2 * (c * c * c)) +
        α.toFun (sW y) * (1 - (3 * (c * c) - 2 * (c * c * c))))
    rw [fW_add, sW_add, α.map_add, α.map_add]
    ring
  · show α.toFun (fW (witt2Mul x y)) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW (witt2Mul x y)) * (1 - (3 * (c * c) - 2 * (c * c * c))) =
      (α.toFun (fW x) * (3 * (c * c) - 2 * (c * c * c)) +
        α.toFun (sW x) * (1 - (3 * (c * c) - 2 * (c * c * c)))) *
      (α.toFun (fW y) * (3 * (c * c) - 2 * (c * c * c)) +
        α.toFun (sW y) * (1 - (3 * (c * c) - 2 * (c * c * c))))
    rw [fW_mul, sW_mul, α.map_mul, α.map_mul]
    linear_combination (-(α.toFun (fW x) - α.toFun (sW x)) * (α.toFun (fW y) - α.toFun (sW y))) * he
  · show α.toFun (fW (witt2Map (prod2Diag A) x)) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW (witt2Map (prod2Diag A) x)) * (1 - (3 * (c * c) - 2 * (c * c * c))) = α.toFun x
    rw [fW_map, sW_map]
    ring
  · show red.q.toFun (α.toFun (fW x) * (3 * (c * c) - 2 * (c * c * c)) +
      α.toFun (sW x) * (1 - (3 * (c * c) - 2 * (c * c * c)))) = ψ.hom.toFun x.c0
    have hx0 : x.c0 = (prod2Diag A).toFun x.c0.fst * (⟨1, 0⟩ : Prod2 A) +
        (prod2Diag A).toFun x.c0.snd * (⟨0, 1⟩ : Prod2 A) :=
      P_ext (by show x.c0.fst = x.c0.fst * 1 + x.c0.snd * 0; ring)
        (by show x.c0.snd = x.c0.fst * 0 + x.c0.snd * 1; ring)
    have hqα : ∀ y : Witt2 A, red.q.toFun (α.toFun y) = sCbar.toFun y.c0 := fun y => red.q_compat y
    rw [red.q.map_add, red.q.map_mul, red.q.map_mul, hsub red.q 1 (3 * (c * c) - 2 * (c * c * c)),
      red.q.map_one, hqα, hqα, hqe, hc,
      fW_c0, sW_c0]
    conv_rhs => rw [hx0]
    rw [ψ.hom.map_add, ψ.hom.map_mul, ψ.hom.map_mul, ψ.commutes, ψ.commutes, h01]
  · apply WAH_ext
    intro x
    have eqE : φ₁.hom.toFun EE = φ₂.hom.toFun EE :=
      idem_unique red.q hsq (idemφ φ₁) (idemφ φ₂) (by rw [h₁ EE, h₂ EE])
    rw [repr φ₁ x, repr φ₂ x, eqE]

/-- The map `φ ↦ q ∘ φ ∘ [·]` of Part 2. -/
def toR {A B C Cbar : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing Cbar]
    (sB : CRingHom A B) (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
    (red : SqZeroReduction α sCbar)
    (hV : ∀ (φ : Witt2AlgHom sB α) (b : B), red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0)
    (φ : Witt2AlgHom sB α) : AlgHom sB sCbar where
  hom :=
    { toFun := fun b => red.q.toFun (φ.hom.toFun ⟨b, 0⟩)
      map_one := by
        show red.q.toFun (φ.hom.toFun (witt2One B)) = 1
        rw [φ.hom.map_one, red.q.map_one]
      map_add := fun b b' => by
        show red.q.toFun (φ.hom.toFun ⟨b + b', 0⟩) =
          red.q.toFun (φ.hom.toFun ⟨b, 0⟩) + red.q.toFun (φ.hom.toFun ⟨b', 0⟩)
        have e : witt2Add (⟨b, 0⟩ : Witt2 B) ⟨b', 0⟩ =
            witt2Add ⟨b + b', 0⟩ (witt2Versch (-(b * b'))) :=
          W_ext (by show b + b' = b + b' + 0; ring)
            (by show (0 : B) + 0 - b * b' = 0 + -(b * b') - (b + b') * 0; ring)
        rw [← red.q.map_add, ← φ.hom.map_add, e, φ.hom.map_add, red.q.map_add, hV φ, add_zero]
      map_mul := fun b b' => by
        show red.q.toFun (φ.hom.toFun ⟨b * b', 0⟩) =
          red.q.toFun (φ.hom.toFun ⟨b, 0⟩) * red.q.toFun (φ.hom.toFun ⟨b', 0⟩)
        rw [← red.q.map_mul, ← φ.hom.map_mul]
        congr 2
        exact W_ext rfl (by show (0 : B) = b * b * 0 + b' * b' * 0 + 2 * (0 * 0); ring) }
  commutes := fun a => by
    show red.q.toFun (φ.hom.toFun ⟨sB.toFun a, 0⟩) = sCbar.toFun (witt2Trunc (⟨a, 0⟩ : Witt2 A))
    have e : (⟨sB.toFun a, 0⟩ : Witt2 B) = witt2Map sB ⟨a, 0⟩ := W_ext rfl (hzero sB).symm
    rw [e, φ.commutes, red.q_compat]

theorem partB {A B C Cbar : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing Cbar]
    (sB : CRingHom A B) (α : Witt2Hom A C) (sCbar : CRingHom A Cbar)
    (red : SqZeroReduction α sCbar) (hEt : IsWitt2FormallyEtale sB)
    (hV : ∀ (φ : Witt2AlgHom sB α) (b : B), red.q.toFun (φ.hom.toFun (witt2Versch b)) = 0) :
    ∃ (toR : Witt2AlgHom sB α → AlgHom sB sCbar),
      (∀ φ b, (toR φ).hom.toFun b = red.q.toFun (φ.hom.toFun ⟨b, 0⟩)) ∧
      (∀ ψ : AlgHom sB sCbar, ∃ φ : Witt2AlgHom sB α, toR φ = ψ) ∧
      (∀ φ₁ φ₂ : Witt2AlgHom sB α, toR φ₁ = toR φ₂ → φ₁ = φ₂) := by
  have key : ∀ (φ : Witt2AlgHom sB α) (x : Witt2 B),
      red.q.toFun (φ.hom.toFun x) = (toR sB α sCbar red hV φ).hom.toFun (witt2Trunc x) := by
    intro φ x
    have e : x = witt2Add ⟨x.c0, 0⟩ (witt2Versch x.c1) :=
      W_ext (by show x.c0 = x.c0 + 0; ring) (by show x.c1 = 0 + x.c1 - x.c0 * 0; ring)
    show _ = red.q.toFun (φ.hom.toFun ⟨x.c0, 0⟩)
    conv_lhs => rw [e]
    rw [φ.hom.map_add, red.q.map_add, hV φ, add_zero]
  refine ⟨toR sB α sCbar red hV, fun φ b => rfl, fun ψ => ?_, fun φ₁ φ₂ h => ?_⟩
  · obtain ⟨⟨φ, hφ⟩, -⟩ := hEt C Cbar α sCbar red ψ
    exact ⟨φ, AH_ext fun b => hφ ⟨b, 0⟩⟩
  · obtain ⟨-, huniq⟩ := hEt C Cbar α sCbar red (toR sB α sCbar red hV φ₁)
    refine huniq φ₁ φ₂ (key φ₁) fun x => ?_
    rw [key φ₂ x, h]


section Ghost

variable {R : Type} [CommRing R] {u : R}

theorem diag_one (hu : 2 * u = 1) : witt2Diag u (1 : R) = witt2One R :=
  W_ext rfl (by show u * (1 - 1 * 1) = 0; ring)

theorem diag_add (hu : 2 * u = 1) (a b : R) :
    witt2Diag u (a + b) = witt2Add (witt2Diag u a) (witt2Diag u b) :=
  W_ext rfl (by
    show u * (a + b - (a + b) * (a + b)) = u * (a - a * a) + u * (b - b * b) - a * b
    linear_combination (-(a * b)) * hu)

theorem diag_mul (hu : 2 * u = 1) (a b : R) :
    witt2Diag u (a * b) = witt2Mul (witt2Diag u a) (witt2Diag u b) :=
  W_ext rfl (by
    show u * (a * b - a * b * (a * b)) = a * a * (u * (b - b * b)) + b * b * (u * (a - a * a)) +
      2 * (u * (a - a * a) * (u * (b - b * b)))
    linear_combination (-(u * (a - a * a) * (b - b * b))) * hu)

theorem gh_diag (hu : 2 * u = 1) (b : R) : witt2Ghost1 (witt2Diag u b) = b := by
  show b * b + 2 * (u * (b - b * b)) = b
  linear_combination (b - b * b) * hu

theorem gh_one : witt2Ghost1 (witt2One R) = 1 := by
  show (1 : R) * 1 + 2 * 0 = 1
  ring

theorem e0e0 (hu : 2 * u = 1) : witt2Mul (witt2Idem0 u) (witt2Idem0 u) = witt2Idem0 u :=
  W_ext (by show (1 : R) * 1 = 1; ring) (by
    show 1 * 1 * -u + 1 * 1 * -u + 2 * (-u * -u) = -u
    linear_combination u * hu)

theorem e1e1 (hu : 2 * u = 1) : witt2Mul (witt2Idem1 u) (witt2Idem1 u) = witt2Idem1 u :=
  W_ext (by show (0 : R) * 0 = 0; ring) (by
    show 0 * 0 * u + 0 * 0 * u + 2 * (u * u) = u
    linear_combination u * hu)

theorem e0e1 (hu : 2 * u = 1) : witt2Mul (witt2Idem0 u) (witt2Idem1 u) = witt2Zero R :=
  W_ext (by show (1 : R) * 0 = 0; ring) (by
    show 1 * 1 * u + 0 * 0 * -u + 2 * (-u * u) = 0
    linear_combination (-u) * hu)

theorem e0_add_e1 : witt2Add (witt2Idem0 u) (witt2Idem1 u) = witt2One R :=
  W_ext (by show (1 : R) + 0 = 1; ring) (by show -u + u - 1 * 0 = 0; ring)

theorem W1 (hu : 2 * u = 1) (x : Witt2 R) :
    witt2Add (witt2Mul (witt2Idem0 u) (witt2Diag u (witt2Trunc x)))
      (witt2Mul (witt2Idem1 u) (witt2Diag u (witt2Ghost1 x))) = x := by
  refine W_ext ?_ ?_
  · show 1 * x.c0 + 0 * (x.c0 * x.c0 + 2 * x.c1) = x.c0
    ring
  · simp only [witt2Add, witt2Mul, witt2Idem0, witt2Idem1, witt2Diag, witt2Ghost1, witt2Trunc]
    linear_combination (-u * x.c0 ^ 4 - 4 * u * x.c0 ^ 2 * x.c1 + 2 * u * x.c0 ^ 2 - u * x.c0
      - 4 * u * x.c1 ^ 2 + 2 * u * x.c1 + x.c1) * hu

end Ghost

section Adj

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem hu_map (sB : CRingHom A B) {u : A} (hu : 2 * u = 1) : 2 * sB.toFun u = 1 := by
  rw [← htwo sB, ← sB.map_mul, hu, sB.map_one]

theorem map_idem0 (sB : CRingHom A B) (u : A) :
    witt2Map sB (witt2Idem0 u) = witt2Idem0 (sB.toFun u) :=
  W_ext sB.map_one (hneg sB u)

theorem map_idem1 (sB : CRingHom A B) (u : A) :
    witt2Map sB (witt2Idem1 u) = witt2Idem1 (sB.toFun u) :=
  W_ext (hzero sB) rfl

theorem map_diag (sB : CRingHom A B) (u a : A) :
    witt2Map sB (witt2Diag u a) = witt2Diag (sB.toFun u) (sB.toFun a) :=
  W_ext rfl (by
    show sB.toFun (u * (a - a * a)) = sB.toFun u * (sB.toFun a - sB.toFun a * sB.toFun a)
    rw [sB.map_mul, hsub, sB.map_mul])

theorem map_gh (sB : CRingHom A B) (x : Witt2 A) :
    sB.toFun (witt2Ghost1 x) = witt2Ghost1 (witt2Map sB x) := by
  show sB.toFun (x.c0 * x.c0 + 2 * x.c1) = sB.toFun x.c0 * sB.toFun x.c0 + 2 * sB.toFun x.c1
  rw [sB.map_add, sB.map_mul, sB.map_mul, htwo]

/-- `Δ_s = α ∘ Δ_A`. -/
def Δs {u : A} (hu : 2 * u = 1) (α : Witt2Hom A C) : CRingHom A C where
  toFun a := α.toFun (witt2Diag u a)
  map_one := by
    show α.toFun (witt2Diag u 1) = 1
    rw [diag_one hu, α.map_one]
  map_add a b := by
    show α.toFun (witt2Diag u (a + b)) = α.toFun (witt2Diag u a) + α.toFun (witt2Diag u b)
    rw [diag_add hu, α.map_add]
  map_mul a b := by
    show α.toFun (witt2Diag u (a * b)) = α.toFun (witt2Diag u a) * α.toFun (witt2Diag u b)
    rw [diag_mul hu, α.map_mul]

/-- The unit-side map of the adjunction. -/
def adjTo {u : A} (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (φ : Witt2AlgHom sB α) : AlgHom sB (Δs hu α) where
  hom :=
    { toFun := fun b => φ.hom.toFun (witt2Diag (sB.toFun u) b)
      map_one := by
        show φ.hom.toFun (witt2Diag (sB.toFun u) 1) = 1
        rw [diag_one (hu_map sB hu), φ.hom.map_one]
      map_add := fun a b => by
        show φ.hom.toFun (witt2Diag (sB.toFun u) (a + b)) =
          φ.hom.toFun (witt2Diag (sB.toFun u) a) + φ.hom.toFun (witt2Diag (sB.toFun u) b)
        rw [diag_add (hu_map sB hu), φ.hom.map_add]
      map_mul := fun a b => by
        show φ.hom.toFun (witt2Diag (sB.toFun u) (a * b)) =
          φ.hom.toFun (witt2Diag (sB.toFun u) a) * φ.hom.toFun (witt2Diag (sB.toFun u) b)
        rw [diag_mul (hu_map sB hu), φ.hom.map_mul] }
  commutes := fun a => by
    show φ.hom.toFun (witt2Diag (sB.toFun u) (sB.toFun a)) = α.toFun (witt2Diag u a)
    rw [← map_diag, φ.commutes]

theorem hsum {u : A} (α : Witt2Hom A C) :
    α.toFun (witt2Idem0 u) + α.toFun (witt2Idem1 u) = 1 := by
  rw [← α.map_add, e0_add_e1, α.map_one]

/-- The counit-side map of the adjunction. -/
def adjFrom {u : A} (hu : 2 * u = 1) (sB : CRingHom A B) (α : Witt2Hom A C)
    (ψ : AlgHom sB (Δs hu α)) : Witt2AlgHom sB α where
  hom :=
    { toFun := fun x => α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc x) +
        α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)
      map_one := by
        show α.toFun (witt2Idem0 u) * ψ.hom.toFun 1 +
          α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2One B)) = 1
        rw [gh_one, ψ.hom.map_one]
        linear_combination hsum α
      map_add := fun x y => by
        show α.toFun (witt2Idem0 u) * ψ.hom.toFun (x.c0 + y.c0) +
          α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2Add x y)) =
          (α.toFun (witt2Idem0 u) * ψ.hom.toFun x.c0 +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) +
          (α.toFun (witt2Idem0 u) * ψ.hom.toFun y.c0 +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 y))
        rw [gh_add, ψ.hom.map_add, ψ.hom.map_add]
        ring
      map_mul := fun x y => by
        show α.toFun (witt2Idem0 u) * ψ.hom.toFun (x.c0 * y.c0) +
          α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2Mul x y)) =
          (α.toFun (witt2Idem0 u) * ψ.hom.toFun x.c0 +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) *
          (α.toFun (witt2Idem0 u) * ψ.hom.toFun y.c0 +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 y))
        have h00 : α.toFun (witt2Idem0 u) * α.toFun (witt2Idem0 u) = α.toFun (witt2Idem0 u) := by
          rw [← α.map_mul, e0e0 hu]
        have h11 : α.toFun (witt2Idem1 u) * α.toFun (witt2Idem1 u) = α.toFun (witt2Idem1 u) := by
          rw [← α.map_mul, e1e1 hu]
        have h01 : α.toFun (witt2Idem0 u) * α.toFun (witt2Idem1 u) = 0 := by
          rw [← α.map_mul, e0e1 hu, wzero]
        rw [gh_mul, ψ.hom.map_mul, ψ.hom.map_mul]
        linear_combination (-(ψ.hom.toFun x.c0 * ψ.hom.toFun y.c0)) * h00
          - (ψ.hom.toFun (witt2Ghost1 x) * ψ.hom.toFun (witt2Ghost1 y)) * h11
          - (ψ.hom.toFun x.c0 * ψ.hom.toFun (witt2Ghost1 y) +
              ψ.hom.toFun (witt2Ghost1 x) * ψ.hom.toFun y.c0) * h01 }
  commutes := fun x => by
    show α.toFun (witt2Idem0 u) * ψ.hom.toFun (sB.toFun x.c0) +
      α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2Map sB x)) = α.toFun x
    rw [← map_gh, ψ.commutes, ψ.commutes]
    show α.toFun (witt2Idem0 u) * α.toFun (witt2Diag u x.c0) +
      α.toFun (witt2Idem1 u) * α.toFun (witt2Diag u (witt2Ghost1 x)) = α.toFun x
    rw [← α.map_mul, ← α.map_mul, ← α.map_add]
    exact congrArg α.toFun (W1 hu x)

end Adj

theorem partC (A : Type) [CommRing A] (u : A) (hu : (2 : A) * u = 1) :
      (∀ x : Witt2 A, witt2GhostInv u (witt2Trunc x) (witt2Ghost1 x) = x) ∧
      (∀ x y : A,
        witt2Trunc (witt2GhostInv u x y) = x ∧
        witt2Ghost1 (witt2GhostInv u x y) = y) ∧
      (∀ (B C : Type) [CommRing B] [CommRing C] (sB : CRingHom A B) (α : Witt2Hom A C),
        ∃ (Δs : CRingHom A C)
          (adjTo : Witt2AlgHom sB α → AlgHom sB Δs)
          (adjFrom : AlgHom sB Δs → Witt2AlgHom sB α),
          (∀ a, Δs.toFun a = α.toFun (witt2Diag u a)) ∧
          (∀ φ b, (adjTo φ).hom.toFun b = φ.hom.toFun (witt2Diag (sB.toFun u) b)) ∧
          (∀ ψ x, (adjFrom ψ).hom.toFun x =
            α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc x) +
            α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 x)) ∧
          (∀ φ, adjFrom (adjTo φ) = φ) ∧
          (∀ ψ, adjTo (adjFrom ψ) = ψ)) := by
  refine ⟨fun x => ?_, fun x y => ⟨rfl, ?_⟩, fun B C _ _ sB α => ?_⟩
  · refine W_ext rfl ?_
    show u * (x.c0 * x.c0 + 2 * x.c1 - x.c0 * x.c0) = x.c1
    linear_combination x.c1 * hu
  · show x * x + 2 * (u * (y - x * x)) = y
    linear_combination (y - x * x) * hu
  · refine ⟨Δs hu α, adjTo hu sB α, adjFrom hu sB α, fun a => rfl, fun φ b => rfl,
      fun ψ x => rfl, fun φ => ?_, fun ψ => ?_⟩
    · apply WAH_ext
      intro x
      show α.toFun (witt2Idem0 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Trunc x)) +
        α.toFun (witt2Idem1 u) * φ.hom.toFun (witt2Diag (sB.toFun u) (witt2Ghost1 x)) =
        φ.hom.toFun x
      rw [← φ.commutes (witt2Idem0 u), ← φ.commutes (witt2Idem1 u), map_idem0, map_idem1,
        ← φ.hom.map_mul, ← φ.hom.map_mul, ← φ.hom.map_add, W1 (hu_map sB hu) x]
    · apply AH_ext
      intro b
      show α.toFun (witt2Idem0 u) * ψ.hom.toFun (witt2Trunc (witt2Diag (sB.toFun u) b)) +
        α.toFun (witt2Idem1 u) * ψ.hom.toFun (witt2Ghost1 (witt2Diag (sB.toFun u) b)) =
        ψ.hom.toFun b
      rw [gh_diag (hu_map sB hu)]
      show α.toFun (witt2Idem0 u) * ψ.hom.toFun b + α.toFun (witt2Idem1 u) * ψ.hom.toFun b =
        ψ.hom.toFun b
      linear_combination (ψ.hom.toFun b) * hsum α

end OMA.S_mo_244709.Proof

open OMA.S_mo_244709.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_244709.main :=
  ⟨fun A _ => part1 A, fun A _ _ => ⟨etale A, fun _ _ _ _ _ _ sB α sCbar red hEt hV =>
    partB sB α sCbar red hEt hV⟩, fun A _ u hu => partC A u hu⟩
