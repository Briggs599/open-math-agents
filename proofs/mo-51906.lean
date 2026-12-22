import OMAStatements.S_mo_51906
import Mathlib.Algebra.Ring.Int.Defs

open OMA.S_mo_51906

namespace D219M519

section G
variable {R : Type} [CommRing R] (M : RMod R)

theorem m_cancel {a : M.carrier} (h : M.add a a = a) : a = M.zero := by
  have e : M.add (M.add a a) (M.neg a) = M.add a (M.neg a) := congrArg (fun t => M.add t (M.neg a)) h
  rw [M.add_assoc, M.add_neg_cancel, M.add_zero] at e
  exact e

theorem m_neg_unique {x y : M.carrier} (h : M.add x y = M.zero) : y = M.neg x := by
  have e : M.add (M.neg x) (M.add x y) = M.add (M.neg x) M.zero := by rw [h]
  rw [← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg_cancel, M.zero_add, M.add_zero] at e
  exact e

theorem m_smul_zero (r : R) : M.smul r M.zero = M.zero := by
  apply m_cancel
  rw [← M.smul_add, M.zero_add]

theorem m_add4 (a b c d : M.carrier) : M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

theorem m_neg_zero : M.neg M.zero = M.zero := by
  have := M.add_neg_cancel M.zero
  rw [M.zero_add] at this; exact this

end G

section L
variable {R : Type} [CommRing R] {M N : RMod R}

theorem lin_zero {f : M.carrier → N.carrier} (hf : IsRLinear M N f) : f M.zero = N.zero := by
  apply m_cancel
  rw [← hf.1, M.zero_add]

theorem lin_neg {f : M.carrier → N.carrier} (hf : IsRLinear M N f) (a : M.carrier) : f (M.neg a) = N.neg (f a) := by
  apply m_neg_unique
  rw [← hf.1, M.add_neg_cancel, lin_zero hf]

end L

section P1
variable {R : Type} [CommRing R] (B : BigradedAlg R)

theorem modSum_append (l1 l2 : List B.alg.toMod.carrier) :
    modSum B.alg.toMod (l1 ++ l2) = B.alg.toMod.add (modSum B.alg.toMod l1) (modSum B.alg.toMod l2) := by
  induction l1 with
  | nil => exact (B.alg.toMod.zero_add _).symm
  | cons a l ih =>
    show B.alg.toMod.add a (modSum B.alg.toMod (l ++ l2)) = B.alg.toMod.add (B.alg.toMod.add a (modSum B.alg.toMod l)) _
    rw [ih, B.alg.toMod.add_assoc]

theorem d_add (x y : B.alg.toMod.carrier) (hx : Decomp11 B x) (hy : Decomp11 B y) :
    Decomp11 B (B.alg.toMod.add x y) := by
  obtain ⟨l1, h1, e1⟩ := hx
  obtain ⟨l2, h2, e2⟩ := hy
  refine ⟨l1 ++ l2, fun p hp => ?_, ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact h1 p h
    · exact h2 p h
  · rw [List.map_append, modSum_append, e1, e2]

theorem smul_sum (r : R) : ∀ (l : List (B.alg.toMod.carrier × B.alg.toMod.carrier)),
    B.alg.toMod.smul r (modSum B.alg.toMod (l.map (fun p => B.alg.mul p.1 p.2))) =
      modSum B.alg.toMod ((l.map (fun p => (B.alg.toMod.smul r p.1, p.2))).map (fun p => B.alg.mul p.1 p.2))
  | [] => m_smul_zero _ r
  | p :: l => by
    show B.alg.toMod.smul r (B.alg.toMod.add (B.alg.mul p.1 p.2) _) =
      B.alg.toMod.add (B.alg.mul (B.alg.toMod.smul r p.1) p.2) _
    rw [B.alg.toMod.smul_add, smul_sum r l, B.alg.smul_mul_assoc]

theorem d_smul (r : R) (x : B.alg.toMod.carrier) (hx : Decomp11 B x) : Decomp11 B (B.alg.toMod.smul r x) := by
  obtain ⟨l, h, e⟩ := hx
  refine ⟨l.map (fun p => (B.alg.toMod.smul r p.1, p.2)), fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨B.H_smul 1 0 r q.1 (h q hq).1, (h q hq).2⟩
  · rw [e, smul_sum]

theorem p1 (C : RMod R) (π : B.alg.toMod.carrier → C.carrier) (hπ : IsCoreProj B C π) :
      (∀ x y, Decomp11 B x → Decomp11 B y → Decomp11 B (B.alg.toMod.add x y)) ∧
      (∀ r x, Decomp11 B x → Decomp11 B (B.alg.toMod.smul r x)) ∧
      (∀ s1 s2, IsCoreSection B C π s1 → IsCoreSection B C π s2 →
        ∀ c, B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) ∧
             Decomp11 B (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c)))) ∧
      (∀ s d, IsCoreSection B C π s → IsRLinear C B.alg.toMod d →
        (∀ c, B.H 1 1 (d c) ∧ Decomp11 B (d c)) →
        IsCoreSection B C π (fun c => B.alg.toMod.add (s c) (d c))) := by
  refine ⟨d_add B, d_smul B, fun s1 s2 h1 h2 c => ?_, fun s d hs hd hdd => ?_⟩
  · have hH : B.H 1 1 (B.alg.toMod.add (s2 c) (B.alg.toMod.neg (s1 c))) :=
      B.H_add 1 1 _ _ (h2.2.1 c) (B.H_neg 1 1 _ (h1.2.1 c))
    refine ⟨hH, (hπ.2 _ hH).mp ?_⟩
    rw [hπ.1.1, lin_neg hπ.1, h1.2.2 c, h2.2.2 c, C.add_neg_cancel]
  · refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => B.H_add 1 1 _ _ (hs.2.1 c) (hdd c).1, fun c => ?_⟩
    · show B.alg.toMod.add (s (C.add a b)) (d (C.add a b)) = _
      rw [hs.1.1, hd.1, m_add4]
    · show B.alg.toMod.add (s (C.smul r a)) (d (C.smul r a)) = _
      rw [hs.1.2, hd.2, ← B.alg.toMod.smul_add]
    · show π (B.alg.toMod.add (s c) (d c)) = c
      rw [hπ.1.1, hs.2.2 c, (hπ.2 _ (hdd c).1).mpr (hdd c).2, C.add_zero]

end P1

section P2
variable {R : Type} [CommRing R] (A B C : RMod R)

theorem p2 :
      (∀ x y z w, x.1 = y.1 → z.1 = w.1 → x.2.1 = z.2.1 → y.2.1 = w.2.1 →
        hAdd A B C (vAdd A B C x y) (vAdd A B C z w) =
          vAdd A B C (hAdd A B C x z) (hAdd A B C y w)) ∧
      (∀ t s x, biScale A B C t s x = hSmul A B C t (vSmul A B C s x) ∧
                biScale A B C t s x = vSmul A B C s (hSmul A B C t x)) := by
  refine ⟨fun x y z w _ _ _ _ => ?_, fun t s x => ⟨?_, ?_⟩⟩
  · show (A.add x.1 z.1, B.add x.2.1 y.2.1, C.add (C.add x.2.2 y.2.2) (C.add z.2.2 w.2.2)) =
      (A.add x.1 z.1, B.add x.2.1 y.2.1, C.add (C.add x.2.2 z.2.2) (C.add y.2.2 w.2.2))
    rw [m_add4]
  · show (A.smul t x.1, B.smul s x.2.1, C.smul (t * s) x.2.2) = (A.smul t x.1, B.smul s x.2.1, C.smul t (C.smul s x.2.2))
    rw [C.mul_smul]
  · show (A.smul t x.1, B.smul s x.2.1, C.smul (t * s) x.2.2) = (A.smul t x.1, B.smul s x.2.1, C.smul s (C.smul t x.2.2))
    rw [mul_comm, C.mul_smul]

end P2

section P3
variable {R : Type} [CommRing R] (A1 B1 C1 A2 B2 C2 : RMod R)

theorem p3 (fA : A1.carrier → A2.carrier) (fB : B1.carrier → B2.carrier)
    (F : A1.carrier × B1.carrier × C1.carrier → A2.carrier × B2.carrier × C2.carrier) :
    IsDVBMorph A1 B1 C1 A2 B2 C2 fA fB F ↔
      ∃ d : DVBMorphData A1 B1 C1 A2 B2 C2, d.fA = fA ∧ d.fB = fB ∧ (∀ x, F x = evalDVBMorph d x) := by
  constructor
  · rintro ⟨h1, h2, hvz, hva, hvs, hhz, hha, hhs⟩
    -- linearity of fA, fB
    have fA_lin : IsRLinear A1 A2 fA := by
      refine ⟨fun a b => ?_, fun r a => ?_⟩
      · have e := congrArg Prod.fst (hha (a, B1.zero, C1.zero) (b, B1.zero, C1.zero) rfl)
        rw [h1] at e
        show fA (A1.add a b) = A2.add (fA a) (fA b)
        rw [← h1 (a, B1.zero, C1.zero), ← h1 (b, B1.zero, C1.zero)]
        exact e
      · have e := congrArg Prod.fst (hhs r (a, B1.zero, C1.zero))
        rw [h1] at e
        rw [← h1 (a, B1.zero, C1.zero)]
        exact e
    have fB_lin : IsRLinear B1 B2 fB := by
      refine ⟨fun a b => ?_, fun r a => ?_⟩
      · have e := congrArg (fun t => t.2.1) (hva (A1.zero, a, C1.zero) (A1.zero, b, C1.zero) rfl)
        rw [h2] at e
        rw [← h2 (A1.zero, a, C1.zero), ← h2 (A1.zero, b, C1.zero)]
        exact e
      · have e := congrArg (fun t => t.2.1) (hvs r (A1.zero, a, C1.zero))
        rw [h2] at e
        rw [← h2 (A1.zero, a, C1.zero)]
        exact e
    let fC : C1.carrier → C2.carrier := fun c => (F (A1.zero, B1.zero, c)).2.2
    let tw : A1.carrier → B1.carrier → C2.carrier := fun a b => (F (a, b, C1.zero)).2.2
    have hz3 : ∀ b, (F (A1.zero, b, C1.zero)).2.2 = C2.zero := fun b => congrArg (fun t => t.2.2) (hhz b)
    have hz3' : ∀ a, (F (a, B1.zero, C1.zero)).2.2 = C2.zero := fun a => congrArg (fun t => t.2.2) (hvz a)
    have hF : ∀ x, F x = (fA x.1, fB x.2.1, C2.add (fC x.2.2) (tw x.1 x.2.1)) := by
      intro x
      obtain ⟨a, b, c⟩ := x
      have e1 := hha (a, b, C1.zero) (A1.zero, b, c) rfl
      have ex1 : hAdd A1 B1 C1 (a, b, C1.zero) (A1.zero, b, c) = (a, b, c) := by
        show (A1.add a A1.zero, b, C1.add C1.zero c) = (a, b, c)
        rw [A1.add_zero, C1.zero_add]
      rw [ex1] at e1
      have e2 := hva (A1.zero, b, C1.zero) (A1.zero, B1.zero, c) rfl
      have ex2 : vAdd A1 B1 C1 (A1.zero, b, C1.zero) (A1.zero, B1.zero, c) = (A1.zero, b, c) := by
        show (A1.zero, B1.add b B1.zero, C1.add C1.zero c) = (A1.zero, b, c)
        rw [B1.add_zero, C1.zero_add]
      rw [ex2] at e2
      have e3 : (F (a, b, c)).2.2 = C2.add (fC c) (tw a b) := by
        rw [e1]
        show C2.add (F (a, b, C1.zero)).2.2 (F (A1.zero, b, c)).2.2 = _
        rw [e2]
        show C2.add (tw a b) (C2.add (F (A1.zero, b, C1.zero)).2.2 (F (A1.zero, B1.zero, c)).2.2) = _
        rw [hz3, C2.zero_add, C2.add_comm]
      show F (a, b, c) = (fA a, fB b, C2.add (fC c) (tw a b))
      rw [← e3, ← h1 (a, b, c), ← h2 (a, b, c)]
    have fC_lin : IsRLinear C1 C2 fC := by
      refine ⟨fun c1 c2 => ?_, fun r c => ?_⟩
      · have e := congrArg (fun t => t.2.2) (hva (A1.zero, B1.zero, c1) (A1.zero, B1.zero, c2) rfl)
        have ex : vAdd A1 B1 C1 (A1.zero, B1.zero, c1) (A1.zero, B1.zero, c2) = (A1.zero, B1.add B1.zero B1.zero, C1.add c1 c2) := rfl
        rw [ex, B1.zero_add] at e
        exact e
      · have e := congrArg (fun t => t.2.2) (hvs r (A1.zero, B1.zero, c))
        have ex : vSmul A1 B1 C1 r (A1.zero, B1.zero, c) = (A1.zero, B1.smul r B1.zero, C1.smul r c) := rfl
        rw [ex, m_smul_zero] at e
        exact e
    have tw_bil : IsRBilinear A1 B1 C2 tw := by
      refine ⟨fun a1 a2 b => ?_, fun r a b => ?_, fun a b1 b2 => ?_, fun r a b => ?_⟩
      · have e := congrArg (fun t => t.2.2) (hha (a1, b, C1.zero) (a2, b, C1.zero) rfl)
        have ex : hAdd A1 B1 C1 (a1, b, C1.zero) (a2, b, C1.zero) = (A1.add a1 a2, b, C1.add C1.zero C1.zero) := rfl
        rw [ex, C1.zero_add] at e
        exact e
      · have e := congrArg (fun t => t.2.2) (hhs r (a, b, C1.zero))
        have ex : hSmul A1 B1 C1 r (a, b, C1.zero) = (A1.smul r a, b, C1.smul r C1.zero) := rfl
        rw [ex, m_smul_zero] at e
        exact e
      · have e := congrArg (fun t => t.2.2) (hva (a, b1, C1.zero) (a, b2, C1.zero) rfl)
        have ex : vAdd A1 B1 C1 (a, b1, C1.zero) (a, b2, C1.zero) = (a, B1.add b1 b2, C1.add C1.zero C1.zero) := rfl
        rw [ex, C1.zero_add] at e
        exact e
      · have e := congrArg (fun t => t.2.2) (hvs r (a, b, C1.zero))
        have ex : vSmul A1 B1 C1 r (a, b, C1.zero) = (a, B1.smul r b, C1.smul r C1.zero) := rfl
        rw [ex, m_smul_zero] at e
        exact e
    exact ⟨⟨fA, fB, fC, tw, fA_lin, fB_lin, fC_lin, tw_bil⟩, rfl, rfl, hF⟩
  · rintro ⟨d, rfl, rfl, hF⟩
    have hz : ∀ a, d.twist a B1.zero = C2.zero := fun a => by
      apply m_cancel
      rw [← d.twist_bilin.2.2.1, B1.zero_add]
    have hz' : ∀ b, d.twist A1.zero b = C2.zero := fun b => by
      apply m_cancel
      rw [← d.twist_bilin.1, A1.zero_add]
    refine ⟨fun x => by rw [hF]; rfl, fun x => by rw [hF]; rfl, fun a => ?_, fun x y hxy => ?_, fun r x => ?_,
      fun b => ?_, fun x y hxy => ?_, fun r x => ?_⟩
    · rw [hF]
      show (d.fA a, d.fB B1.zero, C2.add (d.fC C1.zero) (d.twist a B1.zero)) = (a |> d.fA, B2.zero, C2.zero)
      rw [lin_zero d.fB_lin, lin_zero d.fC_lin, hz, C2.zero_add]
    · rw [hF, hF, hF]
      obtain ⟨a, b, c⟩ := x
      obtain ⟨a', b', c'⟩ := y
      have e : a = a' := hxy
      subst e
      show (d.fA a, d.fB (B1.add b b'), C2.add (d.fC (C1.add c c')) (d.twist a (B1.add b b'))) =
        (d.fA a, B2.add (d.fB b) (d.fB b'), C2.add (C2.add (d.fC c) (d.twist a b)) (C2.add (d.fC c') (d.twist a b')))
      rw [d.fB_lin.1, d.fC_lin.1, d.twist_bilin.2.2.1, m_add4]
    · rw [hF, hF]
      obtain ⟨a, b, c⟩ := x
      show (d.fA a, d.fB (B1.smul r b), C2.add (d.fC (C1.smul r c)) (d.twist a (B1.smul r b))) =
        (d.fA a, B2.smul r (d.fB b), C2.smul r (C2.add (d.fC c) (d.twist a b)))
      rw [d.fB_lin.2, d.fC_lin.2, d.twist_bilin.2.2.2, C2.smul_add]
    · rw [hF]
      show (d.fA A1.zero, d.fB b, C2.add (d.fC C1.zero) (d.twist A1.zero b)) = (A2.zero, d.fB b, C2.zero)
      rw [lin_zero d.fA_lin, lin_zero d.fC_lin, hz', C2.zero_add]
    · rw [hF, hF, hF]
      obtain ⟨a, b, c⟩ := x
      obtain ⟨a', b', c'⟩ := y
      have e : b = b' := hxy
      subst e
      show (d.fA (A1.add a a'), d.fB b, C2.add (d.fC (C1.add c c')) (d.twist (A1.add a a') b)) =
        (A2.add (d.fA a) (d.fA a'), d.fB b, C2.add (C2.add (d.fC c) (d.twist a b)) (C2.add (d.fC c') (d.twist a' b)))
      rw [d.fA_lin.1, d.fC_lin.1, d.twist_bilin.1, m_add4]
    · rw [hF, hF]
      obtain ⟨a, b, c⟩ := x
      show (d.fA (A1.smul r a), d.fB b, C2.add (d.fC (C1.smul r c)) (d.twist (A1.smul r a) b)) =
        (A2.smul r (d.fA a), d.fB b, C2.smul r (C2.add (d.fC c) (d.twist a b)))
      rw [d.fA_lin.2, d.fC_lin.2, d.twist_bilin.2.1, C2.smul_add]

end P3

section P4
variable {R : Type} [CommRing R]

theorem p4 (A1 B1 C1 A2 B2 C2 A3 B3 C3 : RMod R)
    (f : DVBMorphData A1 B1 C1 A2 B2 C2) (g : DVBMorphData A2 B2 C2 A3 B3 C3) x :
    evalDVBMorph (compDVBMorph g f) x = evalDVBMorph g (evalDVBMorph f x) := by
  show (g.fA (f.fA x.1), g.fB (f.fB x.2.1),
      C3.add (g.fC (f.fC x.2.2)) (C3.add (g.fC (f.twist x.1 x.2.1)) (g.twist (f.fA x.1) (f.fB x.2.1)))) =
    (g.fA (f.fA x.1), g.fB (f.fB x.2.1),
      C3.add (g.fC (C2.add (f.fC x.2.2) (f.twist x.1 x.2.1))) (g.twist (f.fA x.1) (f.fB x.2.1)))
  rw [g.fC_lin.1, C3.add_assoc]

theorem p6 (MA MB MC : RMod R)
    (PA : MA.carrier → MA.carrier) (PB : MB.carrier → MB.carrier) (PC : MC.carrier → MC.carrier)
    (_ : IsRLinear MA MA PA) (_ : IsRLinear MB MB PB) (hC : IsRLinear MC MC PC)
    (_ : ∀ a, PA (PA a) = PA a) (_ : ∀ b, PB (PB b) = PB b) (_ : ∀ c, PC (PC c) = PC c)
    (d : DVBMorphData MA MB MC MA MB MC)
    (hA : ∀ a, PA (d.fA a) = d.fA (PA a)) (hB : ∀ b, PB (d.fB b) = d.fB (PB b))
    (hCC : ∀ c, PC (d.fC c) = d.fC (PC c)) (hT : ∀ a b, PC (d.twist a b) = d.twist (PA a) (PB b))
    (x : MA.carrier × MB.carrier × MC.carrier) (h1 : PA x.1 = x.1) (h2 : PB x.2.1 = x.2.1) (h3 : PC x.2.2 = x.2.2) :
    PA (evalDVBMorph d x).1 = (evalDVBMorph d x).1 ∧
      PB (evalDVBMorph d x).2.1 = (evalDVBMorph d x).2.1 ∧
      PC (evalDVBMorph d x).2.2 = (evalDVBMorph d x).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · show PA (d.fA x.1) = d.fA x.1
    rw [hA, h1]
  · show PB (d.fB x.2.1) = d.fB x.2.1
    rw [hB, h2]
  · show PC (MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)) = MC.add (d.fC x.2.2) (d.twist x.1 x.2.1)
    rw [hC.1, hCC, hT, h1, h2, h3]

end P4

/-! concrete model: Z-span of 1, x, y, xy, z -/
abbrev V5 := Int × Int × Int × Int × Int

def v5Mod : RMod Int where
  carrier := V5
  zero := (0, 0, 0, 0, 0)
  add := fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
  neg := fun a => (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)
  smul := fun r a => (r * a.1, r * a.2.1, r * a.2.2.1, r * a.2.2.2.1, r * a.2.2.2.2)
  add_assoc := fun a b c => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  add_comm := fun a b => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  zero_add := fun a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  add_zero := fun a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  add_neg_cancel := fun a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  smul_add := fun r a b => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  add_smul := fun r s a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  mul_smul := fun r s a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  one_smul := fun a => by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind

def v5mul (a b : V5) : V5 :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2.1 + a.2.2.1 * b.1,
    a.1 * b.2.2.2.1 + a.2.2.2.1 * b.1 + a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1,
    a.1 * b.2.2.2.2 + a.2.2.2.2 * b.1)

def v5Alg : CAlg Int where
  toMod := v5Mod
  one := (1, 0, 0, 0, 0)
  mul := v5mul
  mul_assoc := fun a b c => by
    show v5mul (v5mul a b) c = v5mul a (v5mul b c)
    unfold v5mul; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  mul_comm := fun a b => by
    show v5mul a b = v5mul b a
    unfold v5mul; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  one_mul := fun a => by
    show v5mul (1, 0, 0, 0, 0) a = a
    unfold v5mul; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  left_distrib := fun a b c => by
    show v5mul a (v5Mod.add b c) = v5Mod.add (v5mul a b) (v5mul a c)
    unfold v5mul v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  smul_mul_assoc := fun r a b => by
    show v5mul (v5Mod.smul r a) b = v5Mod.smul r (v5mul a b)
    unfold v5mul v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind

def vE1 (v : V5) : V5 := (0, v.2.1, 0, v.2.2.2.1, v.2.2.2.2)
def vE2 (v : V5) : V5 := (0, 0, v.2.2.1, v.2.2.2.1, v.2.2.2.2)
def vH (p q : Nat) (v : V5) : Prop :=
  (¬(p = 0 ∧ q = 0) → v.1 = 0) ∧ (¬(p = 1 ∧ q = 0) → v.2.1 = 0) ∧ (¬(p = 0 ∧ q = 1) → v.2.2.1 = 0) ∧
    (¬(p = 1 ∧ q = 1) → v.2.2.2.1 = 0) ∧ (¬(p = 1 ∧ q = 1) → v.2.2.2.2 = 0)

theorem term0 {u w : Int} {p1 q1 p2 q2 i1 j1 i2 j2 : Nat} (hu : ¬(p1 = i1 ∧ q1 = j1) → u = 0)
    (hw : ¬(p2 = i2 ∧ q2 = j2) → w = 0) (h : ¬(p1 + p2 = i1 + i2 ∧ q1 + q2 = j1 + j2)) : u * w = 0 := by
  by_cases hp : p1 = i1 ∧ q1 = j1
  · have : ¬(p2 = i2 ∧ q2 = j2) := by omega
    rw [hw this]; grind
  · rw [hu hp]; grind

theorem cast0 : ((0 : Nat) : Int) = 0 := rfl
theorem cast1 : ((1 : Nat) : Int) = 1 := rfl

theorem vE_der1 : IsAlgDer v5Alg vE1 := by
  refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩
  · show vE1 (v5Mod.add a b) = v5Mod.add (vE1 a) (vE1 b)
    unfold vE1 v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  · show vE1 (v5Mod.smul r a) = v5Mod.smul r (vE1 a)
    unfold vE1 v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  · show vE1 (v5mul a b) = v5Mod.add (v5mul (vE1 a) b) (v5mul a (vE1 b))
    unfold vE1 v5mul v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind

theorem vE_der2 : IsAlgDer v5Alg vE2 := by
  refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun a b => ?_⟩
  · show vE2 (v5Mod.add a b) = v5Mod.add (vE2 a) (vE2 b)
    unfold vE2 v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  · show vE2 (v5Mod.smul r a) = v5Mod.smul r (vE2 a)
    unfold vE2 v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  · show vE2 (v5mul a b) = v5Mod.add (v5mul (vE2 a) b) (v5mul a (vE2 b))
    unfold vE2 v5mul v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind

theorem vH_mul (p1 q1 p2 q2 : Nat) (x y : V5) (hx : vH p1 q1 x) (hy : vH p2 q2 y) :
    vH (p1 + p2) (q1 + q2) (v5mul x y) := by
  obtain ⟨x1, xx, xy, xxy, xz⟩ := hx
  obtain ⟨y1, yx, yy, yxy, yz⟩ := hy
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · show x.1 * y.1 = 0
    exact term0 x1 y1 (by omega)
  · show x.1 * y.2.1 + x.2.1 * y.1 = 0
    rw [term0 x1 yx (by omega), term0 xx y1 (by omega)]; grind
  · show x.1 * y.2.2.1 + x.2.2.1 * y.1 = 0
    rw [term0 x1 yy (by omega), term0 xy y1 (by omega)]; grind
  · show x.1 * y.2.2.2.1 + x.2.2.2.1 * y.1 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 = 0
    rw [term0 x1 yxy (by omega), term0 xxy y1 (by omega), term0 xx yy (by omega), term0 xy yx (by omega)]; grind
  · show x.1 * y.2.2.2.2 + x.2.2.2.2 * y.1 = 0
    rw [term0 x1 yz (by omega), term0 xz y1 (by omega)]; grind

theorem vH_E1 (p q : Nat) (x : V5) (hx : vH p q x) : vE1 x = v5Mod.smul (p : Int) x := by
  obtain ⟨x1, xx, xy, xxy, xz⟩ := hx
  unfold vE1 v5Mod
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only)
  · by_cases hp : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast0]; grind) | (simp only [Nat.cast_zero]; grind) | grind
    · rw [x1 hp]; grind
  · by_cases hp : p = 1 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xx hp]; grind
  · by_cases hp : p = 0 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast0]; grind) | (simp only [Nat.cast_zero]; grind) | grind
    · rw [xy hp]; grind
  · by_cases hp : p = 1 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xxy hp]; grind
  · by_cases hp : p = 1 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xz hp]; grind

theorem vH_E2 (p q : Nat) (x : V5) (hx : vH p q x) : vE2 x = v5Mod.smul (q : Int) x := by
  obtain ⟨x1, xx, xy, xxy, xz⟩ := hx
  unfold vE2 v5Mod
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only)
  · by_cases hp : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast0]; grind) | (simp only [Nat.cast_zero]; grind) | grind
    · rw [x1 hp]; grind
  · by_cases hp : p = 1 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast0]; grind) | (simp only [Nat.cast_zero]; grind) | grind
    · rw [xx hp]; grind
  · by_cases hp : p = 0 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xy hp]; grind
  · by_cases hp : p = 1 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xxy hp]; grind
  · by_cases hp : p = 1 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := hp; first | (rw [cast1]; grind) | (simp only [Nat.cast_one]; grind) | grind
    · rw [xz hp]; grind

def v5B : BigradedAlg Int where
  alg := v5Alg
  E1 := vE1
  E2 := vE2
  H := vH
  E1_der := vE_der1
  E2_der := vE_der2
  E1_E2_comm := fun x => by
    show vE1 (vE2 x) = vE2 (vE1 x)
    unfold vE1 vE2; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  H_zero := fun p q => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  H_add := fun p q x y hx hy => ⟨fun h => by show x.1 + y.1 = 0; rw [hx.1 h, hy.1 h]; rfl,
    fun h => by show x.2.1 + y.2.1 = 0; rw [hx.2.1 h, hy.2.1 h]; rfl,
    fun h => by show x.2.2.1 + y.2.2.1 = 0; rw [hx.2.2.1 h, hy.2.2.1 h]; rfl,
    fun h => by show x.2.2.2.1 + y.2.2.2.1 = 0; rw [hx.2.2.2.1 h, hy.2.2.2.1 h]; rfl,
    fun h => by show x.2.2.2.2 + y.2.2.2.2 = 0; rw [hx.2.2.2.2 h, hy.2.2.2.2 h]; rfl⟩
  H_neg := fun p q x hx => ⟨fun h => by show -x.1 = 0; rw [hx.1 h]; rfl,
    fun h => by show -x.2.1 = 0; rw [hx.2.1 h]; rfl,
    fun h => by show -x.2.2.1 = 0; rw [hx.2.2.1 h]; rfl,
    fun h => by show -x.2.2.2.1 = 0; rw [hx.2.2.2.1 h]; rfl,
    fun h => by show -x.2.2.2.2 = 0; rw [hx.2.2.2.2 h]; rfl⟩
  H_smul := fun p q r x hx => ⟨fun h => by show r * x.1 = 0; rw [hx.1 h]; grind,
    fun h => by show r * x.2.1 = 0; rw [hx.2.1 h]; grind,
    fun h => by show r * x.2.2.1 = 0; rw [hx.2.2.1 h]; grind,
    fun h => by show r * x.2.2.2.1 = 0; rw [hx.2.2.2.1 h]; grind,
    fun h => by show r * x.2.2.2.2 = 0; rw [hx.2.2.2.2 h]; grind⟩
  H_one := ⟨fun h => absurd ⟨rfl, rfl⟩ h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  H_mul := vH_mul
  H_E1 := vH_E1
  H_E2 := vH_E2

def vπ (v : V5) : Int := v.2.2.2.2
def vs0 (c : Int) : V5 := (0, 0, 0, 0, c)
def vs1 (c : Int) : V5 := (0, 0, 0, c, c)

theorem pi_zero_of_decomp : ∀ (l : List (V5 × V5)), (∀ p, p ∈ l → vH 1 0 p.1 ∧ vH 0 1 p.2) →
    vπ (modSum v5Mod (l.map (fun p => v5mul p.1 p.2))) = 0
  | [], _ => rfl
  | p :: l, h => by
    have hp := h p (List.mem_cons_self ..)
    have ih := pi_zero_of_decomp l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    show (p.1.1 * p.2.2.2.2.2 + p.1.2.2.2.2 * p.2.1) + vπ (modSum v5Mod (l.map (fun p => v5mul p.1 p.2))) = 0
    rw [ih, hp.1.1 (by omega), hp.1.2.2.2.2 (by omega)]; grind

theorem p5 : ∃ (B : BigradedAlg Int) (π : B.alg.toMod.carrier → Int) (s0 s1 : Int → B.alg.toMod.carrier),
      IsCoreProj B intMod π ∧
      IsCoreSection B intMod π s0 ∧
      IsCoreSection B intMod π s1 ∧
      s1 1 ≠ s0 1 ∧
      Decomp11 B (B.alg.toMod.add (s1 1) (B.alg.toMod.neg (s0 1))) := by
  have hlin : IsRLinear v5B.alg.toMod intMod vπ := ⟨fun a b => rfl, fun r a => rfl⟩
  have hx10 : vH 1 0 ((0, 1, 0, 0, 0) : V5) := ⟨fun _ => rfl, fun h => absurd ⟨rfl, rfl⟩ h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hy01 : ∀ t : Int, vH 0 1 ((0, 0, t, 0, 0) : V5) := fun t =>
    ⟨fun _ => rfl, fun _ => rfl, fun h => absurd ⟨rfl, rfl⟩ h, fun _ => rfl, fun _ => rfl⟩
  have hdec : ∀ t : Int, Decomp11 v5B ((0, 0, 0, t, 0) : V5) := fun t => by
    refine ⟨[(((0, 1, 0, 0, 0) : V5), ((0, 0, t, 0, 0) : V5))], fun p hp => ?_, ?_⟩
    · rw [List.mem_singleton] at hp; subst hp; exact ⟨hx10, hy01 t⟩
    · show ((0, 0, 0, t, 0) : V5) = v5Mod.add (v5mul (0, 1, 0, 0, 0) (0, 0, t, 0, 0)) v5Mod.zero
      unfold v5mul v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
  have hsec : ∀ s : Int → V5, (s = vs0 ∨ s = vs1) → IsCoreSection v5B intMod vπ s := by
    rintro s (rfl | rfl)
    · refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => ?_, fun c => rfl⟩
      · show vs0 (intMod.add a b) = v5Mod.add (vs0 a) (vs0 b)
        unfold vs0 v5Mod intMod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
      · show vs0 (intMod.smul r a) = v5Mod.smul r (vs0 a)
        unfold vs0 v5Mod intMod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
      · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd ⟨rfl, rfl⟩ h⟩
    · refine ⟨⟨fun a b => ?_, fun r a => ?_⟩, fun c => ?_, fun c => rfl⟩
      · show vs1 (intMod.add a b) = v5Mod.add (vs1 a) (vs1 b)
        unfold vs1 v5Mod intMod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
      · show vs1 (intMod.smul r a) = v5Mod.smul r (vs1 a)
        unfold vs1 v5Mod intMod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
      · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => absurd ⟨rfl, rfl⟩ h, fun h => absurd ⟨rfl, rfl⟩ h⟩
  refine ⟨v5B, vπ, vs0, vs1, ⟨hlin, fun x hx => ⟨fun h0 => ?_, fun hd => ?_⟩⟩, hsec _ (Or.inl rfl), hsec _ (Or.inr rfl), ?_, ?_⟩
  · have e : x = ((0, 0, 0, x.2.2.2.1, 0) : V5) := by
      have h1 : x.1 = 0 := hx.1 (by omega)
      have h2 : x.2.1 = 0 := hx.2.1 (by omega)
      have h3 : x.2.2.1 = 0 := hx.2.2.1 (by omega)
      have h5 : x.2.2.2.2 = 0 := h0
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
    rw [e]; exact hdec _
  · obtain ⟨l, hl, e⟩ := hd
    rw [e]; exact pi_zero_of_decomp l hl
  · intro h
    have := congrArg (fun v : V5 => v.2.2.2.1) h
    exact absurd this (by decide)
  · have e : v5Mod.add (vs1 1) (v5Mod.neg (vs0 1)) = ((0, 0, 0, 1, 0) : V5) := by
      unfold vs1 vs0 v5Mod; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> (try dsimp only) <;> grind
    show Decomp11 v5B (v5Mod.add (vs1 1) (v5Mod.neg (vs0 1)))
    rw [e]; exact hdec 1

end D219M519

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨fun R _ B C π hπ => D219M519.p1 B C π hπ, fun R _ A B C => D219M519.p2 A B C,
    fun R _ A1 B1 C1 A2 B2 C2 fA fB F => D219M519.p3 A1 B1 C1 A2 B2 C2 fA fB F,
    fun R _ A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x => D219M519.p4 A1 B1 C1 A2 B2 C2 A3 B3 C3 f g x,
    D219M519.p5, ?_⟩
  intro R _ MA MB MC PA PB PC hA hB hC iA iB iC d h1 h2 h3 h4 x hx1 hx2 hx3
  exact D219M519.p6 MA MB MC PA PB PC hA hB hC iA iB iC d h1 h2 h3 h4 x hx1 hx2 hx3
