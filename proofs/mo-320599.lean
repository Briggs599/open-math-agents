import OMAStatements.S_mo_320599
import Mathlib

namespace OMA.mo_320599_proof

open OMA.S_mo_320599

section infra

variable {G : Type} {R : Word G → Word G → Prop}

theorem invWord_nil : invWord ([] : Word G) = [] := rfl

theorem invWord_cons (g : G) (b : Bool) (w : Word G) :
    invWord ((g, b) :: w) = invWord w ++ [(g, !b)] := by
  simp [invWord]

theorem rel_inv_append (u : Word G) : WordRel R (invWord u ++ u) [] := by
  induction u with
  | nil => exact WordRel.refl _
  | cons p w ih =>
    obtain ⟨g, b⟩ := p
    rw [invWord_cons]
    have h1 : WordRel R ([(g, !b)] ++ [(g, b)]) [] := by
      cases b
      · exact WordRel.cancelPos g
      · exact WordRel.cancelNeg g
    have h2 : WordRel R (invWord w ++ (([(g, !b)] ++ [(g, b)]) ++ w)) (invWord w ++ ([] ++ w)) :=
      WordRel.congr (WordRel.refl _) (WordRel.congr h1 (WordRel.refl w))
    have h3 : invWord w ++ [(g, !b)] ++ (g, b) :: w =
        invWord w ++ (([(g, !b)] ++ [(g, b)]) ++ w) := by simp
    rw [h3]
    exact WordRel.trans h2 ih

instance presMul : Mul (PresGroup G R) := ⟨PresGroup.mul⟩
instance presOne : One (PresGroup G R) := ⟨PresGroup.one⟩
instance presInv : Inv (PresGroup G R) := ⟨PresGroup.inv⟩

def toP (u : Word G) : PresGroup G R := Quot.mk (WordRel R) u

theorem toP_ind {motive : PresGroup G R → Prop} (h : ∀ u, motive (toP u)) (x : PresGroup G R) :
    motive x :=
  Quot.ind h x

instance presGroup : Group (PresGroup G R) :=
  Group.ofLeftAxioms
    (fun a b c => by
      induction a using Quot.ind with
      | mk a =>
        induction b using Quot.ind with
        | mk b =>
          induction c using Quot.ind with
          | mk c => exact congrArg (Quot.mk (WordRel R)) (List.append_assoc a b c))
    (fun a => by
      induction a using Quot.ind
      rfl)
    (fun a => by
      induction a using Quot.ind with
      | mk u => exact Quot.sound (rel_inv_append u))

theorem toP_nil : (toP [] : PresGroup G R) = 1 := rfl

theorem toP_cons_true (g : G) (w : Word G) :
    (toP ((g, true) :: w) : PresGroup G R) = PresGroup.gen g * toP w := rfl

theorem toP_cons_false (g : G) (w : Word G) :
    (toP ((g, false) :: w) : PresGroup G R) = (PresGroup.gen g)⁻¹ * toP w := rfl

theorem rel_eq {u v : Word G} (h : R u v) : (toP u : PresGroup G R) = toP v :=
  Quot.sound (WordRel.rel h)

variable {H : Type} [Group H]

def evalW (f : G → H) : Word G → H
  | [] => 1
  | (g, b) :: w => (bif b then f g else (f g)⁻¹) * evalW f w

theorem evalW_append (f : G → H) (u v : Word G) : evalW f (u ++ v) = evalW f u * evalW f v := by
  induction u with
  | nil => simp [evalW]
  | cons p w ih =>
    obtain ⟨g, b⟩ := p
    simp only [List.cons_append, evalW, ih, mul_assoc]

theorem evalW_inv (f : G → H) (u : Word G) : evalW f (invWord u) = (evalW f u)⁻¹ := by
  induction u with
  | nil => simp [evalW, invWord]
  | cons p w ih =>
    obtain ⟨g, b⟩ := p
    rw [invWord_cons, evalW_append, ih]
    cases b <;> simp [evalW, mul_inv_rev]

theorem evalW_rel (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v) {u v : Word G}
    (h : WordRel R u v) : evalW f u = evalW f v := by
  induction h with
  | refl w => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr _ _ ih1 ih2 => rw [evalW_append, evalW_append, ih1, ih2]
  | inv _ ih => rw [evalW_inv, evalW_inv, ih]
  | cancelPos g => simp [evalW]
  | cancelNeg g => simp [evalW]
  | rel h => exact hR _ _ h

def liftP (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v) : PresGroup G R → H :=
  Quot.lift (evalW f) (fun _ _ h => evalW_rel f hR h)

def liftHom (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v) : PresGroup G R →* H where
  toFun := liftP f hR
  map_one' := rfl
  map_mul' x y := by
    induction x using Quot.ind
    induction y using Quot.ind
    exact evalW_append f _ _

theorem liftHom_gen (f : G → H) (hR : ∀ u v, R u v → evalW f u = evalW f v) (g : G) :
    liftHom f hR (PresGroup.gen g) = f g := by
  show (bif true then f g else (f g)⁻¹) * 1 = f g
  simp

def toPresHom {G₂ : Type} {R₂ : Word G₂ → Word G₂ → Prop} (f : G → PresGroup G₂ R₂)
    (hR : ∀ u v, R u v → evalW f u = evalW f v) : PresHom (R₁ := R) (R₂ := R₂) where
  toFun := liftHom f hR
  map_one := (liftHom f hR).map_one
  map_mul x y := (liftHom f hR).map_mul x y

end infra

/-! ### Generic group lemmas -/

theorem phi_rel {G : Type} [Group G] (t0 t1 t2 t3 : G)
    (R0 : t0 * t1 * t2 * t0 = t2 * t0 * t1 * t2) (R1 : t1 * t2 * t3 * t1 = t3 * t1 * t2 * t3)
    (c03 : t0 * t3 = t3 * t0) :
    t0 * t1 * (t2 * t3) * (t0 * t1) = t2 * t3 * (t0 * t1) * (t2 * t3) := by
  calc t0 * t1 * (t2 * t3) * (t0 * t1) = t0 * t1 * t2 * (t3 * t0) * t1 := by group
    _ = t0 * t1 * t2 * (t0 * t3) * t1 := by rw [← c03]
    _ = (t0 * t1 * t2 * t0) * t3 * t1 := by group
    _ = (t2 * t0 * t1 * t2) * t3 * t1 := by rw [R0]
    _ = t2 * t0 * (t1 * t2 * t3 * t1) := by group
    _ = t2 * t0 * (t3 * t1 * t2 * t3) := by rw [R1]
    _ = t2 * (t0 * t3) * t1 * t2 * t3 := by group
    _ = t2 * (t3 * t0) * t1 * t2 * t3 := by rw [c03]
    _ = t2 * t3 * (t0 * t1) * (t2 * t3) := by group

theorem psi_rel {G : Type} [Group G] (a b c d : G)
    (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c) (hcd : c * d * c = d * c * d)
    (hac : a * c = c * a) (had : a * d = d * a) (hbd : b * d = d * b) :
    b * a * (c * b) * (d * c) * (b * a) = d * c * (b * a) * (c * b) * (d * c) := by
  calc b * a * (c * b) * (d * c) * (b * a)
      = b * a * c * (b * d) * c * b * a := by group
    _ = b * a * c * (d * b) * c * b * a := by rw [hbd]
    _ = b * a * c * d * (b * c * b) * a := by group
    _ = b * a * c * d * (c * b * c) * a := by rw [hbc]
    _ = b * a * c * d * c * b * (c * a) := by group
    _ = b * a * c * d * c * b * (a * c) := by rw [← hac]
    _ = b * a * (c * d * c) * b * a * c := by group
    _ = b * a * (d * c * d) * b * a * c := by rw [hcd]
    _ = b * (a * d) * c * d * b * a * c := by group
    _ = b * (d * a) * c * d * b * a * c := by rw [had]
    _ = (b * d) * a * c * d * b * a * c := by group
    _ = (d * b) * a * c * d * b * a * c := by rw [hbd]
    _ = d * b * (a * c) * d * b * a * c := by group
    _ = d * b * (c * a) * d * b * a * c := by rw [hac]
    _ = d * (b * c * a * (d * b)) * a * c := by group
    _ = d * (b * c * a * (b * d)) * a * c := by rw [← hbd]
    _ = d * b * c * a * b * (d * a) * c := by group
    _ = d * b * c * a * b * (a * d) * c := by rw [← had]
    _ = d * b * c * (a * b * a) * d * c := by group
    _ = d * b * c * (b * a * b) * d * c := by rw [hab]
    _ = d * (b * c * b) * a * b * d * c := by group
    _ = d * (c * b * c) * a * b * d * c := by rw [hbc]
    _ = d * c * b * (c * a) * b * d * c := by group
    _ = d * c * b * (a * c) * b * d * c := by rw [← hac]
    _ = d * c * (b * a) * (c * b) * (d * c) := by group

end OMA.mo_320599_proof

namespace OMA.mo_320599_proof

open OMA.S_mo_320599

/-! ### Ternary shifted conjugation (generic) -/

def opG {G : Type} [Group G] (s : G →* G) (t : G) (a b c : G) : G :=
  a * s b * s (s c) * (t * ((s (s b))⁻¹ * (s a)⁻¹))

theorem ld_generic {G : Type} [Group G] (s : G →* G) (t : G)
    (hc : ∀ x, Commute t (s (s (s x))))
    (hR : t * s t * s (s t) * t = s (s t) * t * s t * s (s t)) (a b c d e : G) :
    opG s t a b (opG s t c d e) = opG s t (opG s t a b c) (opG s t a b d) (opG s t a b e) := by
  have k3d : t * s (s (s d)) = s (s (s d)) * t := (hc d).eq
  have k4e : t * s (s (s (s e))) = s (s (s (s e))) * t := (hc (s e)).eq
  have k4e' : s t * s (s (s (s e))) = s (s (s (s e))) * s t := by
    have h := congrArg s (hc e).eq
    simpa only [map_mul] using h
  have k4di : t * (s (s (s (s d))))⁻¹ = (s (s (s (s d))))⁻¹ * t := (hc (s d)).inv_right.eq
  have k4d'i : s t * (s (s (s (s d))))⁻¹ = (s (s (s (s d))))⁻¹ * s t := by
    have h0 := congrArg s (hc d).eq
    simp only [map_mul] at h0
    have h : Commute (s t) (s (s (s (s d)))) := h0
    exact h.inv_right.eq
  have hswap : (s (s (s c)))⁻¹ * t = t * (s (s (s c)))⁻¹ := ((hc c).inv_right.eq).symm
  have conjA : (s (s (s a)))⁻¹ * t * s (s (s a)) = t := by
    rw [mul_assoc, (hc a).eq]
    group
  have conjB : (s (s (s (s b))))⁻¹ * t * s (s (s (s b))) = t := by
    rw [mul_assoc, (hc (s b)).eq]
    group
  have conj : (s (s (s (s b))))⁻¹ * (s (s (s a)))⁻¹ * t * (s (s (s a))) * (s (s (s (s b)))) = t := by
    calc (s (s (s (s b))))⁻¹ * (s (s (s a)))⁻¹ * t * (s (s (s a))) * (s (s (s (s b))))
        = (s (s (s (s b))))⁻¹ * ((s (s (s a)))⁻¹ * t * s (s (s a))) * s (s (s (s b))) := by group
      _ = (s (s (s (s b))))⁻¹ * t * s (s (s (s b))) := by rw [conjA]
      _ = t := conjB
  have key : t * (s (s (s d))) * (s t) * (s (s (s (s e)))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (s (s (s (s d))))⁻¹ * t := by
    calc t * (s (s (s d))) * (s t) * (s (s (s (s e)))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹
        = (t * (s (s (s d)))) * (s t) * (s (s (s (s e)))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by group
      _ = ((s (s (s d))) * t) * (s t) * (s (s (s (s e)))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by rw [k3d]
      _ = (s (s (s d))) * (t * ((s t) * (s (s (s (s e)))))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by group
      _ = (s (s (s d))) * (t * ((s (s (s (s e)))) * (s t))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by rw [k4e']
      _ = (s (s (s d))) * ((t * (s (s (s (s e))))) * (s t)) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by group
      _ = (s (s (s d))) * (((s (s (s (s e)))) * t) * (s t)) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by rw [k4e]
      _ = (s (s (s d))) * (s (s (s (s e)))) * (t * (s t) * (s (s t)) * t) * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by group
      _ = (s (s (s d))) * (s (s (s (s e)))) * ((s (s t)) * t * (s t) * (s (s t))) * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ := by rw [hR]
      _ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * t * ((s t) * (s (s (s (s d))))⁻¹) * (s t)⁻¹ := by group
      _ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * t * ((s (s (s (s d))))⁻¹ * (s t)) * (s t)⁻¹ := by rw [k4d'i]
      _ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (t * (s (s (s (s d))))⁻¹) * (s t) * (s t)⁻¹ := by group
      _ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * ((s (s (s (s d))))⁻¹ * t) * (s t) * (s t)⁻¹ := by rw [k4di]
      _ = (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (s (s (s (s d))))⁻¹ * t := by group
  unfold opG
  simp only [map_mul, map_inv]
  calc _ = a * (s b) * (s (s c)) * (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (s (s (s (s d))))⁻¹ * ((s (s (s c)))⁻¹ * t) * (s (s b))⁻¹ * (s a)⁻¹ := by group
    _ = a * (s b) * (s (s c)) * (s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (s (s (s (s d))))⁻¹ * (t * (s (s (s c)))⁻¹) * (s (s b))⁻¹ * (s a)⁻¹ := by rw [hswap]
    _ = a * (s b) * (s (s c)) * ((s (s (s d))) * (s (s (s (s e)))) * (s (s t)) * (s (s (s (s d))))⁻¹ * t) * (s (s (s c)))⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by group
    _ = a * (s b) * (s (s c)) * (t * (s (s (s d))) * (s t) * (s (s (s (s e)))) * (s (s t)) * t * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹) * (s (s (s c)))⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by rw [← key]
    _ = a * (s b) * (s (s c)) * t * (s (s (s d))) * (s t) * (s (s (s (s e)))) * (s (s t)) * (t) * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ * (s (s (s c)))⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by group
    _ = a * (s b) * (s (s c)) * t * (s (s (s d))) * (s t) * (s (s (s (s e)))) * (s (s t)) * ((s (s (s (s b))))⁻¹ * (s (s (s a)))⁻¹ * t * (s (s (s a))) * (s (s (s (s b))))) * (s (s t))⁻¹ * (s (s (s (s d))))⁻¹ * (s t)⁻¹ * (s (s (s c)))⁻¹ * (s (s b))⁻¹ * (s a)⁻¹ := by rw [conj]
    _ = _ := by group

end OMA.mo_320599_proof

namespace OMA.mo_320599_proof

open OMA.S_mo_320599

/-! ### Relation helpers -/

theorem b_braid' {n : Nat} (a b : Nat) (ha : a + 1 < n) (hb : b + 1 < n) (hab : b = a + 1) :
    braidGen a ha * braidGen b hb * braidGen a ha = braidGen b hb * braidGen a ha * braidGen b hb := by
  subst hab
  exact rel_eq (BraidRel.braid a (by omega))

theorem b_comm' {n : Nat} (a b : Nat) (ha : a + 1 < n) (hb : b + 1 < n) (hsep : a + 2 ≤ b) :
    braidGen a ha * braidGen b hb = braidGen b hb * braidGen a ha :=
  rel_eq (BraidRel.comm a b ha hb hsep)

theorem tb_rel' {n : Nat} (a b c : Nat) (ha : a + 2 < n) (hb : b + 2 < n) (hc : c + 2 < n)
    (hb' : b = a + 1) (hc' : c = a + 2) :
    tbraidGen a ha * tbraidGen b hb * tbraidGen c hc * tbraidGen a ha =
      tbraidGen c hc * tbraidGen a ha * tbraidGen b hb * tbraidGen c hc := by
  subst hb' hc'
  exact rel_eq (TBraidRel.tbraid a (by omega))

theorem tb_comm' {n : Nat} (a b : Nat) (ha : a + 2 < n) (hb : b + 2 < n) (hsep : a + 3 ≤ b) :
    tbraidGen a ha * tbraidGen b hb = tbraidGen b hb * tbraidGen a ha :=
  rel_eq (TBraidRel.comm a b ha hb hsep)

/-! ### Part 1: doubling, canonical map, permutations -/

def phiF (n : Nat) : BraidGen n → TernaryBraidGroup (2 * n) := fun g =>
  tbraidGen (2 * g.1) (by have := g.2; omega) * tbraidGen (2 * g.1 + 1) (by have := g.2; omega)

theorem phiF_rel (n : Nat) : ∀ u v, BraidRel n u v → evalW (phiF n) u = evalW (phiF n) v := by
  intro u v huv
  cases huv with
  | braid i h =>
    have R0 := tb_rel' (n := 2 * n) (2 * i) (2 * i + 1) (2 * (i + 1)) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have R1 := tb_rel' (n := 2 * n) (2 * i + 1) (2 * (i + 1)) (2 * (i + 1) + 1) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have c03 := tb_comm' (n := 2 * n) (2 * i) (2 * (i + 1) + 1) (by omega) (by omega) (by omega)
    have key := phi_rel _ _ _ _ R0 R1 c03
    simp only [evalW, cond_true, mul_one, phiF]
    simpa only [mul_assoc] using key
  | comm i j hi hj hsep =>
    have c1 : Commute (tbraidGen (n := 2 * n) (2 * i) (by omega)) (tbraidGen (2 * j) (by omega)) :=
      tb_comm' _ _ _ _ (by omega)
    have c2 : Commute (tbraidGen (n := 2 * n) (2 * i) (by omega)) (tbraidGen (2 * j + 1) (by omega)) :=
      tb_comm' _ _ _ _ (by omega)
    have c3 : Commute (tbraidGen (n := 2 * n) (2 * i + 1) (by omega)) (tbraidGen (2 * j) (by omega)) :=
      tb_comm' _ _ _ _ (by omega)
    have c4 : Commute (tbraidGen (n := 2 * n) (2 * i + 1) (by omega)) (tbraidGen (2 * j + 1) (by omega)) :=
      tb_comm' _ _ _ _ (by omega)
    have key := (Commute.mul_left (Commute.mul_right c1 c2) (Commute.mul_right c3 c4)).eq
    simp only [evalW, cond_true, mul_one, phiF]
    simpa only [mul_assoc] using key

def psiF (n : Nat) : TBraidGen n → BraidGroup n := fun g =>
  braidGen (g.1 + 1) (by have := g.2; omega) * braidGen g.1 (by have := g.2; omega)

theorem psiF_rel (n : Nat) : ∀ u v, TBraidRel n u v → evalW (psiF n) u = evalW (psiF n) v := by
  intro u v huv
  cases huv with
  | tbraid i h =>
    have key := psi_rel (braidGen (n := n) i (by omega)) (braidGen (i + 1) (by omega))
      (braidGen (i + 2) (by omega)) (braidGen (i + 3) (by omega))
      (b_braid' i (i + 1) (by omega) (by omega) rfl)
      (b_braid' (i + 1) (i + 2) (by omega) (by omega) rfl)
      (b_braid' (i + 2) (i + 3) (by omega) (by omega) rfl)
      (b_comm' i (i + 2) (by omega) (by omega) (by omega))
      (b_comm' i (i + 3) (by omega) (by omega) (by omega))
      (b_comm' (i + 1) (i + 3) (by omega) (by omega) (by omega))
    simp only [evalW, cond_true, mul_one, psiF]
    simpa only [mul_assoc, Nat.add_assoc] using key
  | comm i j hi hj hsep =>
    have c1 : Commute (braidGen (n := n) (i + 1) (by omega)) (braidGen (j + 1) (by omega)) :=
      b_comm' _ _ _ _ (by omega)
    have c2 : Commute (braidGen (n := n) (i + 1) (by omega)) (braidGen j (by omega)) :=
      b_comm' _ _ _ _ (by omega)
    have c3 : Commute (braidGen (n := n) i (by omega)) (braidGen (j + 1) (by omega)) :=
      b_comm' _ _ _ _ (by omega)
    have c4 : Commute (braidGen (n := n) i (by omega)) (braidGen j (by omega)) :=
      b_comm' _ _ _ _ (by omega)
    have key := (Commute.mul_left (Commute.mul_right c1 c2) (Commute.mul_right c3 c4)).eq
    simp only [evalW, cond_true, mul_one, psiF]
    simpa only [mul_assoc] using key

def piF (m : Nat) : BraidGen m → Equiv.Perm (Fin m) := fun g =>
  Equiv.swap ⟨g.1, by have := g.2; omega⟩ ⟨g.1 + 1, g.2⟩

theorem piF_rel (m : Nat) : ∀ u v, BraidRel m u v → evalW (piF m) u = evalW (piF m) v := by
  intro u v huv
  cases huv with
  | braid i h =>
    apply Equiv.ext
    intro k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = i + 2 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2)) with
      h0 | h0 | h0 | ⟨h1, h2, h3⟩
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc, h1, h2, h3]
  | comm i j hi hj hsep =>
    apply Equiv.ext
    intro k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = j ∨ k = j + 1 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ j ∧ k ≠ j + 1)) with
      h0 | h0 | h0 | h0 | ⟨h1, h2, h3, h4⟩
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · simp (disch := omega) [evalW, piF, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc, h1, h2, h3, h4]

def phiH (n : Nat) : PresHom (R₁ := BraidRel n) (R₂ := TBraidRel (2 * n)) :=
  toPresHom (phiF n) (phiF_rel n)

def psiH (n : Nat) : PresHom (R₁ := TBraidRel n) (R₂ := BraidRel n) :=
  toPresHom (psiF n) (psiF_rel n)

def piH (m : Nat) : BraidGroup m →* Equiv.Perm (Fin m) := liftHom (piF m) (piF_rel m)

theorem phiH_gen (n i : Nat) (h : i + 1 < n) :
    (phiH n).toFun (braidGen i h) = tbraidGen (2 * i) (by omega) * tbraidGen (2 * i + 1) (by omega) :=
  liftHom_gen (phiF n) (phiF_rel n) ⟨i, h⟩

theorem psiH_gen (n i : Nat) (h : i + 2 < n) :
    (psiH n).toFun (tbraidGen i h) = braidGen (i + 1) h * braidGen i (by omega) :=
  liftHom_gen (psiF n) (psiF_rel n) ⟨i, h⟩

theorem psiH_mul (n : Nat) (x y : TernaryBraidGroup n) :
    (psiH n).toFun (x * y) = (psiH n).toFun x * (psiH n).toFun y :=
  (liftHom (psiF n) (psiF_rel n)).map_mul x y

theorem piH_gen (m i : Nat) (h : i + 1 < m) (k : Fin m) :
    piH m (braidGen i h) k = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ k := by
  show liftHom (piF m) (piF_rel m) (PresGroup.gen ⟨i, h⟩) k = _
  rw [liftHom_gen] <;> rfl

theorem comp_gen (n i : Nat) (h : i + 1 < n) :
    (psiH (2 * n)).toFun ((phiH n).toFun (braidGen i h)) =
      (braidGen (2 * i + 1) (by omega) * braidGen (2 * i) (by omega)) *
        (braidGen (2 * i + 2) (by omega) * braidGen (2 * i + 1) (by omega)) := by
  rw [phiH_gen, psiH_mul, psiH_gen, psiH_gen] <;> rfl

theorem part1 (n : Nat) :
    ∃ (φ : PresHom (R₁ := BraidRel n) (R₂ := TBraidRel (2 * n)))
        (ψ : PresHom (R₁ := TBraidRel n) (R₂ := BraidRel n))
        (ψ₂ : PresHom (R₁ := TBraidRel (2 * n)) (R₂ := BraidRel (2 * n)))
        (π : BraidGroup (2 * n) → Fin (2 * n) → Fin (2 * n)),
        (∀ i (h : i + 1 < n),
          φ.toFun (braidGen i h) =
            PresGroup.mul (tbraidGen (2 * i) (by omega)) (tbraidGen (2 * i + 1) (by omega))) ∧
        (∀ i (h : i + 2 < n),
          ψ.toFun (tbraidGen i h) =
            PresGroup.mul (braidGen (i + 1) h) (braidGen i (by omega))) ∧
        (∀ i (h : i + 1 < n),
          ψ₂.toFun (φ.toFun (braidGen i h)) =
            PresGroup.mul
              (PresGroup.mul (braidGen (2 * i + 1) (by omega)) (braidGen (2 * i) (by omega)))
              (PresGroup.mul (braidGen (2 * i + 2) (by omega)) (braidGen (2 * i + 1) (by omega)))) ∧
        (∀ x y k, π (PresGroup.mul x y) k = π x (π y k)) ∧
        (∀ k, π PresGroup.one k = k) ∧
        (∀ i (h : i + 1 < 2 * n) k, π (braidGen i h) k = adjTransp i h k) ∧
        (∀ i (h : i + 1 < n) k,
          π (ψ₂.toFun (φ.toFun (braidGen i h))) k = pairBlockSwap i h k) := by
  refine ⟨phiH n, psiH n, psiH (2 * n), fun x k => piH (2 * n) x k,
    fun i h => phiH_gen n i h, fun i h => psiH_gen n i h, fun i h => comp_gen n i h, ?_, ?_, ?_, ?_⟩
  · intro x y k
    show piH (2 * n) (x * y) k = piH (2 * n) x (piH (2 * n) y k)
    rw [map_mul, Equiv.Perm.mul_apply]
  · intro k
    show piH (2 * n) 1 k = k
    rw [map_one, Equiv.Perm.one_apply]
  · intro i h k
    show piH (2 * n) (braidGen i h) k = adjTransp i h k
    rw [piH_gen]
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨
        (k ≠ i ∧ k ≠ i + 1)) with
      h0 | h0 | ⟨h1, h2⟩
    · subst h0
      simp (disch := omega) [adjTransp, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [adjTransp, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · simp (disch := omega) [adjTransp, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc, h1, h2]
  · intro i h k
    show piH (2 * n) ((psiH (2 * n)).toFun ((phiH n).toFun (braidGen i h))) k = pairBlockSwap i h k
    simp only [comp_gen, map_mul, Equiv.Perm.mul_apply, piH_gen]
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = 2 * i ∨ k = 2 * i + 1 ∨ k = 2 * i + 2 ∨ k = 2 * i + 3 ∨
        (k ≠ 2 * i ∧ k ≠ 2 * i + 1 ∧ k ≠ 2 * i + 2 ∧ k ≠ 2 * i + 3)) with
      h0 | h0 | h0 | h0 | ⟨h1, h2, h3, h4⟩
    · subst h0
      simp (disch := omega) [pairBlockSwap, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [pairBlockSwap, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [pairBlockSwap, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [pairBlockSwap, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc]
    · simp (disch := omega) [pairBlockSwap, Equiv.swap_apply_def, if_pos, if_neg, Nat.add_assoc, h1, h2, h3, h4]

end OMA.mo_320599_proof

namespace OMA.mo_320599_proof

open OMA.S_mo_320599

/-! ### Part 2: abelianization obstruction -/

def epsF (n : Nat) : TBraidGen n → Multiplicative (Int × Int) := fun g =>
  Multiplicative.ofAdd ((((g.1 + 1) % 2 : Nat) : Int), ((g.1 % 2 : Nat) : Int))

theorem epsF_rel (n : Nat) : ∀ u v, TBraidRel n u v → evalW (epsF n) u = evalW (epsF n) v := by
  intro u v huv
  apply Multiplicative.toAdd.injective
  cases huv <;>
  simp only [evalW, cond_true, mul_one, epsF, toAdd_mul, toAdd_ofAdd] <;>
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

def epsH (n : Nat) : TernaryBraidGroup n →* Multiplicative (Int × Int) :=
  liftHom (epsF n) (epsF_rel n)

theorem epsH_mul (n : Nat) (x y : TernaryBraidGroup n) :
    Multiplicative.toAdd (epsH n (x * y)) =
      Multiplicative.toAdd (epsH n x) + Multiplicative.toAdd (epsH n y) := by
  rw [map_mul, toAdd_mul]

theorem epsH_gen0 (n : Nat) (hn : 4 ≤ n) :
    Multiplicative.toAdd (epsH n (PresGroup.gen ⟨0, by omega⟩)) = (1, 0) := by
  rw [epsH, liftHom_gen]
  simp [epsF]

theorem epsH_gen1 (n : Nat) (hn : 4 ≤ n) :
    Multiplicative.toAdd (epsH n (PresGroup.gen ⟨1, by omega⟩)) = (0, 1) := by
  rw [epsH, liftHom_gen]
  simp [epsF]

theorem no_cyclic {m : Nat} (e : BraidGroup m → Int × Int) (e_mul : ∀ x y, e (x * y) = e x + e y)
    (e_one : e 1 = 0) (x10 x01 : BraidGroup m) (h10 : e x10 = (1, 0)) (h01 : e x01 = (0, 1)) :
    False := by
  have e_inv : ∀ x, e x⁻¹ = - e x := fun x => by
    have h := e_mul x⁻¹ x
    rw [inv_mul_cancel, e_one] at h
    linear_combination (-1 : Int × Int) * h
  obtain ⟨c, hc⟩ : ∃ c : Int × Int, ∀ x : BraidGroup m, ∃ z : Int, e x = (z * c.1, z * c.2) := by
    by_cases hm : 1 < m
    · refine ⟨e (PresGroup.gen ⟨0, hm⟩), ?_⟩
      have hgen : ∀ i (hi : i + 1 < m), e (PresGroup.gen ⟨i, hi⟩) = e (PresGroup.gen ⟨0, hm⟩) := by
        intro i
        induction i with
        | zero => intro hi; rfl
        | succ i ih =>
          intro hi
          have hb := congrArg e (b_braid' (n := m) i (i + 1) (by omega) hi rfl)
          simp only [e_mul] at hb
          have h1 : e (braidGen (i + 1) hi) = e (braidGen i (by omega)) := by
            linear_combination (-1 : Int × Int) * hb
          exact h1.trans (ih (by omega))
      intro x
      induction x using toP_ind with
      | h w =>
        induction w with
        | nil =>
          refine ⟨0, ?_⟩
          rw [toP_nil, e_one]
          ext <;> simp
        | cons p w ih =>
          obtain ⟨z, hz⟩ := ih
          obtain ⟨⟨i, hi⟩, b⟩ := p
          have hg : e (PresGroup.gen ⟨i, hi⟩) = e (PresGroup.gen ⟨0, hm⟩) := hgen i hi
          cases b
          · refine ⟨z - 1, ?_⟩
            rw [toP_cons_false, e_mul, e_inv, hg, hz]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> ring
          · refine ⟨z + 1, ?_⟩
            rw [toP_cons_true, e_mul, hg, hz]
            ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
    · refine ⟨0, ?_⟩
      intro x
      induction x using toP_ind with
      | h w =>
        cases w with
        | nil =>
          refine ⟨0, ?_⟩
          rw [toP_nil, e_one]
          ext <;> simp
        | cons p w =>
          exfalso
          have := p.1.2
          omega
  obtain ⟨z1, hz1⟩ := hc x10
  obtain ⟨z2, hz2⟩ := hc x01
  rw [h10] at hz1
  rw [h01] at hz2
  have a1 : z1 * c.1 = 1 := (congrArg Prod.fst hz1).symm
  have a2 : z2 * c.1 = 0 := (congrArg Prod.fst hz2).symm
  have a3 : z2 * c.2 = 1 := (congrArg Prod.snd hz2).symm
  have hz : z2 = 0 := by linear_combination z1 * a2 - z2 * a1
  rw [hz, zero_mul] at a3
  exact absurd a3 (by norm_num)

/-! ### Part 3: shift and ternary shifted conjugation -/

def shF : Nat → InfTernaryBraidGroup := fun i => PresGroup.gen (i + 1)

theorem shF_rel : ∀ u v, InfTBraidRel u v → evalW shF u = evalW shF v := by
  intro u v huv
  cases huv with
  | tbraid i => exact rel_eq (InfTBraidRel.tbraid (i + 1))
  | comm i j hsep => exact rel_eq (InfTBraidRel.comm (i + 1) (j + 1) (by omega))

def shH : InfTernaryBraidGroup →* InfTernaryBraidGroup := liftHom shF shF_rel

theorem shH_gen (g : Nat) : shH (PresGroup.gen g) = PresGroup.gen (g + 1) :=
  liftHom_gen shF shF_rel g

theorem sh_comm : ∀ x : InfTernaryBraidGroup,
    Commute (infTBraidGen 0) (shH (shH (shH x))) := by
  intro x
  induction x using toP_ind with
  | h w =>
    induction w with
    | nil =>
      rw [toP_nil, map_one, map_one, map_one]
      exact Commute.one_right _
    | cons p w ih =>
      obtain ⟨g, b⟩ := p
      have hg : Commute (infTBraidGen 0) (PresGroup.gen (g + 1 + 1 + 1) : InfTernaryBraidGroup) :=
        rel_eq (InfTBraidRel.comm 0 (g + 1 + 1 + 1) (by omega))
      cases b
      · rw [toP_cons_false]
        simp only [map_mul, map_inv, shH_gen]
        exact Commute.mul_right hg.inv_right ih
      · rw [toP_cons_true]
        simp only [map_mul, shH_gen]
        exact Commute.mul_right hg ih

theorem sh_rel : infTBraidGen 0 * shH (infTBraidGen 0) * shH (shH (infTBraidGen 0)) * infTBraidGen 0 =
    shH (shH (infTBraidGen 0)) * infTBraidGen 0 * shH (infTBraidGen 0) * shH (shH (infTBraidGen 0)) := by
  simp only [infTBraidGen, shH_gen]
  exact rel_eq (InfTBraidRel.tbraid 0)

/-! ### Part 4: ternary rack action -/

def invStep {X : Type} (R : TernaryRack X) {n : Nat} (i : Nat) (h : i + 2 < n) (w : Fin n → X) :
    Fin n → X :=
  fun k =>
    if k.val = i then R.invOp (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) (w ⟨i + 2, h⟩)
    else if k.val = i + 1 then w ⟨i, by omega⟩
    else if k.val = i + 2 then w ⟨i + 1, by omega⟩
    else w k

def stepE {X : Type} (R : TernaryRack X) {n : Nat} (i : Nat) (h : i + 2 < n) :
    Equiv.Perm (Fin n → X) where
  toFun := ternaryRackStep R i h
  invFun := invStep R i h
  left_inv v := by
    funext k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = i + 2 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2)) with
      h0 | h0 | h0 | ⟨h1, h2, h3⟩
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.invOp_op]
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.invOp_op]
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.invOp_op]
    · simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.invOp_op, h1, h2, h3]
  right_inv w := by
    funext k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = i + 2 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2)) with
      h0 | h0 | h0 | ⟨h1, h2, h3⟩
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.op_invOp]
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.op_invOp]
    · subst h0
      simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.op_invOp]
    · simp (disch := omega) [invStep, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, R.op_invOp, h1, h2, h3]

theorem stepE_apply {X : Type} (R : TernaryRack X) {n : Nat} (i : Nat) (h : i + 2 < n)
    (v : Fin n → X) : stepE R i h v = ternaryRackStep R i h v := rfl

def stepF {X : Type} (R : TernaryRack X) (n : Nat) : TBraidGen n → Equiv.Perm (Fin n → X) :=
  fun g => stepE R g.1 g.2

theorem stepF_rel {X : Type} (R : TernaryRack X) (n : Nat) :
    ∀ u v, TBraidRel n u v → evalW (stepF R n) u = evalW (stepF R n) v := by
  intro u v huv
  cases huv with
  | tbraid i h =>
    apply Equiv.ext
    intro w
    funext k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 ∨ k = i + 4 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2 ∧ k ≠ i + 3 ∧ k ≠ i + 4)) with
      h0 | h0 | h0 | h0 | h0 | ⟨h1, h2, h3, h4, h5⟩
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
      exact R.left_sd _ _ _ _ _
    · simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, h1, h2, h3, h4, h5]
  | comm i j hi hj hsep =>
    apply Equiv.ext
    intro w
    funext k
    obtain ⟨k, hk⟩ := k
    rcases (by omega : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = j ∨ k = j + 1 ∨ k = j + 2 ∨
        (k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 2 ∧ k ≠ j ∧ k ≠ j + 1 ∧ k ≠ j + 2)) with
      h0 | h0 | h0 | h0 | h0 | h0 | ⟨h1, h2, h3, h4, h5, h6⟩
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · subst h0
      simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc]
    · simp (disch := omega) [evalW, stepF, stepE_apply, ternaryRackStep, if_pos, if_neg, Nat.add_assoc, h1, h2, h3, h4, h5, h6]

end OMA.mo_320599_proof

theorem OMA.solution : type_of% @OMA.S_mo_320599.main := by
  refine ⟨fun n => OMA.mo_320599_proof.part1 n, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨⟨fun x => Multiplicative.toAdd (OMA.mo_320599_proof.epsH n x), ?_, ?_, ?_⟩, ?_⟩
    · show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n 1) = (0, 0)
      rw [map_one] <;> rfl
    · intro x y
      show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (x * y)) = _
      rw [OMA.mo_320599_proof.epsH_mul] <;> rfl
    · intro a b
      refine ⟨(OMA.S_mo_320599.PresGroup.gen ⟨0, by omega⟩ : OMA.S_mo_320599.TernaryBraidGroup n) ^ a *
        (OMA.S_mo_320599.PresGroup.gen ⟨1, by omega⟩ : OMA.S_mo_320599.TernaryBraidGroup n) ^ b, ?_⟩
      show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (_ * _)) = _
      rw [OMA.mo_320599_proof.epsH_mul, map_zpow (OMA.mo_320599_proof.epsH n),
        map_zpow (OMA.mo_320599_proof.epsH n), toAdd_zpow, toAdd_zpow,
        OMA.mo_320599_proof.epsH_gen0 n hn, OMA.mo_320599_proof.epsH_gen1 n hn]
      ext <;> simp
    · intro m f hsurj
      obtain ⟨x10, hx10⟩ := hsurj (OMA.S_mo_320599.PresGroup.gen ⟨0, by omega⟩)
      obtain ⟨x01, hx01⟩ := hsurj (OMA.S_mo_320599.PresGroup.gen ⟨1, by omega⟩)
      refine OMA.mo_320599_proof.no_cyclic
        (fun x => Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (f.toFun x))) ?_ ?_ x10 x01 ?_ ?_
      · intro x y
        show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (f.toFun (OMA.S_mo_320599.PresGroup.mul x y))) = _
        rw [f.map_mul]
        exact OMA.mo_320599_proof.epsH_mul n _ _
      · show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (f.toFun OMA.S_mo_320599.PresGroup.one)) = 0
        rw [f.map_one]
        show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n 1) = 0
        rw [map_one] <;> rfl
      · show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (f.toFun x10)) = _
        rw [hx10]
        exact OMA.mo_320599_proof.epsH_gen0 n hn
      · show Multiplicative.toAdd (OMA.mo_320599_proof.epsH n (f.toFun x01)) = _
        rw [hx01]
        exact OMA.mo_320599_proof.epsH_gen1 n hn
  · refine ⟨OMA.mo_320599_proof.toPresHom OMA.mo_320599_proof.shF OMA.mo_320599_proof.shF_rel,
      fun i => OMA.mo_320599_proof.shH_gen i, ?_⟩
    exact fun a b c d e => OMA.mo_320599_proof.ld_generic OMA.mo_320599_proof.shH
      (OMA.S_mo_320599.infTBraidGen 0) OMA.mo_320599_proof.sh_comm OMA.mo_320599_proof.sh_rel a b c d e
  · intro X R n
    refine ⟨fun x w => OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
      (OMA.mo_320599_proof.stepF_rel R n) x w, ?_, ?_, ?_⟩
    · intro w
      show OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
        (OMA.mo_320599_proof.stepF_rel R n) 1 w = w
      rw [map_one, Equiv.Perm.one_apply]
    · intro x y w
      show OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
          (OMA.mo_320599_proof.stepF_rel R n) (x * y) w =
        OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
          (OMA.mo_320599_proof.stepF_rel R n) x
          (OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
            (OMA.mo_320599_proof.stepF_rel R n) y w)
      rw [map_mul, Equiv.Perm.mul_apply]
    · intro i h w
      show OMA.mo_320599_proof.liftHom (OMA.mo_320599_proof.stepF R n)
        (OMA.mo_320599_proof.stepF_rel R n) (OMA.S_mo_320599.PresGroup.gen ⟨i, h⟩) w = _
      rw [OMA.mo_320599_proof.liftHom_gen] <;> rfl
