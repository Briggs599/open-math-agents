import OMAStatements.S_mo_245414

/-! Own proof of mo-245414 (lane D135), using only group/field lemmas available from
`Mathlib.Algebra.Field.Defs`.
Parts 1-2: left translations compose (`lAct g ∘ lAct h = lAct (g h)`), `B`-stable sets are stable
under `b⁻¹` too, and the non-empty locus is parametrized by coset representatives
(`gᵢ = x yᵢ⁻¹`). Part 3: choose the Bruhat cells containing the point; uniqueness by
`cell_disjoint`. Part 4: with `L = {z = 0}`: translates `{z=0}, {x=0}, {y=0}` (empty),
`{z=0}, {y=0}, {y+z=0}` (exactly `(1:0:0)`), and three copies of `L` (`(1:0:0) ≠ (0:1:0)`,
separated by the well-defined predicate `x = 0`). -/

namespace OMA.S_mo_245414.Proof
open OMA.S_mo_245414

/-! ### Parts 1–3: cosets -/

section Cosets
variable {G : Type} [Group G] {P : SubgroupData G}

theorem inv_one_G : (1 : G)⁻¹ = 1 := by
  have h := inv_mul_cancel (1 : G)
  rw [mul_one] at h
  exact h

theorem lAct_q (g h : G) : lAct g (qCoset P h) = qCoset P (g * h) := rfl

theorem lAct_lAct (g h : G) (x : CosetSpace P) : lAct g (lAct h x) = lAct (g * h) x := by
  induction x using Quot.ind with
  | mk a =>
    show qCoset P (g * (h * a)) = qCoset P (g * h * a)
    rw [mul_assoc]

theorem lAct_one (x : CosetSpace P) : lAct (1 : G) x = x := by
  induction x using Quot.ind with
  | mk a =>
    show qCoset P (1 * a) = Quot.mk _ a
    rw [one_mul]; rfl

theorem lAct_inv_cancel (g : G) (x : CosetSpace P) : lAct g (lAct g⁻¹ x) = x := by
  rw [lAct_lAct, mul_inv_cancel, lAct_one]

/-- `B`-stable sets are stable in both directions -/
theorem bstable_iff {B : SubgroupData G} {X : CosetSpace P → Prop} (hX : BStable B P X) {b : G}
    (hb : B.mem b) (y : CosetSpace P) : X (lAct b y) ↔ X y := by
  constructor
  · intro h
    have := hX b⁻¹ (B.inv_mem hb) _ h
    rw [lAct_lAct, inv_mul_cancel, lAct_one] at this
    exact this
  · exact hX b hb y

theorem translate_point {B : SubgroupData G} {X : CosetSpace P → Prop} (hX : BStable B P X)
    (g h b : G) (hb : B.mem b) (x : CosetSpace P) :
    X (lAct (h * g * b)⁻¹ (lAct h x)) ↔ X (lAct g⁻¹ x) := by
  rw [lAct_lAct]
  have e : (h * g * b)⁻¹ * h = b⁻¹ * g⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  rw [e, ← lAct_lAct]
  exact bstable_iff hX (B.inv_mem hb) _

theorem part1 (B : SubgroupData G) (P : SubgroupData G) (X1 X2 X3 : CosetSpace P → Prop)
    (h1 : BStable B P X1) (h2 : BStable B P X2) (h3 : BStable B P X3)
    (g1 g2 g3 h b1 b2 b3 : G) (hb1 : B.mem b1) (hb2 : B.mem b2) (hb3 : B.mem b3) :
    (∀ x : CosetSpace P,
      TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
        TripleInter X1 X2 X3 g1 g2 g3 x) ∧
    (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
      NonEmptyLocus X1 X2 X3 g1 g2 g3) ∧
    (NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔
      NonEmptyLocus X1 X2 X3 1 (g1⁻¹ * g2) (g1⁻¹ * g3)) := by
  have key : ∀ (g1 g2 g3 h b1 b2 b3 : G), B.mem b1 → B.mem b2 → B.mem b3 → ∀ x : CosetSpace P,
      TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
        TripleInter X1 X2 X3 g1 g2 g3 x := by
    intro g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 x
    show X1 _ ∧ X2 _ ∧ X3 _ ↔ X1 _ ∧ X2 _ ∧ X3 _
    rw [translate_point h1 g1 h b1 hb1, translate_point h2 g2 h b2 hb2, translate_point h3 g3 h b3 hb3]
  have keyN : ∀ (g1 g2 g3 h b1 b2 b3 : G), B.mem b1 → B.mem b2 → B.mem b3 →
      (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
        NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
    intro g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨lAct h⁻¹ y, (key g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 _).1 ?_⟩
      rw [lAct_inv_cancel]; exact hy
    · rintro ⟨x, hx⟩
      exact ⟨lAct h x, (key g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 x).2 hx⟩
  refine ⟨key g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3, keyN g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3, ?_⟩
  have := keyN g1 g2 g3 g1⁻¹ 1 1 1 B.one_mem B.one_mem B.one_mem
  rw [mul_one, mul_one, mul_one, inv_mul_cancel] at this
  exact this.symm

theorem part2 (P : SubgroupData G) (X1 X2 X3 : CosetSpace P → Prop) :
    (∀ g1 g2 g3 : G, NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔ IncidenceImage X1 X2 X3 g1 g2 g3) ∧
    ((∃ x1, X1 x1) → (∃ x2, X2 x2) → (∃ x3, X3 x3) →
      ∃ g1 g2 g3 : G, NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
  have qq : ∀ (g a : G), lAct g⁻¹ (qCoset P a) = qCoset P (g⁻¹ * a) := fun _ _ => rfl
  refine ⟨fun g1 g2 g3 => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx1, hx2, hx3⟩
    induction x using Quot.ind with
    | mk a =>
      refine ⟨a, g1⁻¹ * a, g2⁻¹ * a, g3⁻¹ * a, hx1, hx2, hx3, ?_, ?_, ?_⟩ <;>
        rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · rintro ⟨a, y1, y2, y3, hy1, hy2, hy3, e1, e2, e3⟩
    refine ⟨qCoset P a, ?_, ?_, ?_⟩
    · show X1 (qCoset P (g1⁻¹ * a)); rw [e1, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; exact hy1
    · show X2 (qCoset P (g2⁻¹ * a)); rw [e2, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; exact hy2
    · show X3 (qCoset P (g3⁻¹ * a)); rw [e3, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]; exact hy3
  · rintro ⟨x1, h1⟩ ⟨x2, h2⟩ ⟨x3, h3⟩
    induction x1 using Quot.ind with
    | mk a1 =>
    induction x2 using Quot.ind with
    | mk a2 =>
    induction x3 using Quot.ind with
    | mk a3 =>
    refine ⟨a1⁻¹, a2⁻¹, a3⁻¹, qCoset P 1, ?_, ?_, ?_⟩
    · show X1 (qCoset P (a1⁻¹⁻¹ * 1)); rw [inv_inv, mul_one]; exact h1
    · show X2 (qCoset P (a2⁻¹⁻¹ * 1)); rw [inv_inv, mul_one]; exact h2
    · show X3 (qCoset P (a3⁻¹⁻¹ * 1)); rw [inv_inv, mul_one]; exact h3

theorem part3 {W : Type} (P : SubgroupData G) (D : BruhatDecomp P W)
    (w1 w2 w3 : W) (g1 g2 g3 : G) (x : CosetSpace P)
    (h : TripleInter (schubertVar D w1) (schubertVar D w2) (schubertVar D w3) g1 g2 g3 x) :
    ∃ v1 v2 v3 : W,
      D.le v1 w1 ∧ D.le v2 w2 ∧ D.le v3 w3 ∧
      TripleInter (D.cell v1) (D.cell v2) (D.cell v3) g1 g2 g3 x ∧
      ∀ u1 u2 u3 : W,
        TripleInter (D.cell u1) (D.cell u2) (D.cell u3) g1 g2 g3 x →
        u1 = v1 ∧ u2 = v2 ∧ u3 = v3 := by
  obtain ⟨⟨v1, hv1, c1⟩, ⟨v2, hv2, c2⟩, ⟨v3, hv3, c3⟩⟩ := h
  refine ⟨v1, v2, v3, hv1, hv2, hv3, ⟨c1, c2, c3⟩, fun u1 u2 u3 ⟨d1, d2, d3⟩ => ?_⟩
  exact ⟨D.cell_disjoint d1 c1, D.cell_disjoint d2 c2, D.cell_disjoint d3 c3⟩

end Cosets


/-! ### Part 4: lines in `ℙ²(K)` -/

section P4
variable {K : Type} [Field K]

theorem add_left_comm' (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem one_ne_zero' : (1 : K) ≠ 0 := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  apply hxy
  have hx : x = 0 := by rw [← mul_one x, h, mul_zero]
  have hy : y = 0 := by rw [← mul_one y, h, mul_zero]
  rw [hx, hy]

theorem inv_ne_zero' {a : K} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have := mul_inv_cancel₀ ha
  rw [h, mul_zero] at this
  exact one_ne_zero' this.symm

theorem cancel_left' {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  rw [← one_mul b, ← mul_inv_cancel₀ ha, mul_comm a, mul_assoc, h, mul_zero]

def idG : GL3 K where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_smul _ _ := rfl
  map_add _ _ := rfl

def swXZ : GL3 K where
  toFun v := (v.2.2, v.2.1, v.1)
  invFun v := (v.2.2, v.2.1, v.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_smul _ _ := rfl
  map_add _ _ := rfl

def swYZ : GL3 K where
  toFun v := (v.1, v.2.2, v.2.1)
  invFun v := (v.1, v.2.2, v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_zero := rfl
  map_smul _ _ := rfl
  map_add _ _ := rfl

/-- `g⁻¹ (x, y, z) = (x, y, y + z)` -/
def shearG : GL3 K where
  toFun v := (v.1, v.2.1, v.2.2 + -v.2.1)
  invFun v := (v.1, v.2.1, v.2.1 + v.2.2)
  left_inv v := by
    show (v.1, v.2.1, v.2.1 + (v.2.2 + -v.2.1)) = v
    rw [add_comm v.2.2, ← add_assoc, add_neg_cancel, zero_add]
  right_inv v := by
    show (v.1, v.2.1, v.2.1 + v.2.2 + -v.2.1) = v
    rw [add_comm v.2.1 v.2.2, add_assoc, add_neg_cancel, add_zero]
  map_zero := by
    show ((0 : K), (0 : K), (0 : K) + -0) = (0, 0, 0)
    rw [add_neg_cancel]
  map_smul c v := by
    show (c * v.1, c * v.2.1, c * v.2.2 + -(c * v.2.1)) = (c * v.1, c * v.2.1, c * (v.2.2 + -v.2.1))
    rw [mul_add, mul_neg]
  map_add u v := by
    show (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2 + -(u.2.1 + v.2.1)) =
      (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + -u.2.1 + (v.2.2 + -v.2.1))
    rw [neg_add_rev]
    simp only [add_assoc, add_comm, add_left_comm']

theorem act_mk (g : GL3 K) (v : NonzeroVec3 K) :
    actP2Inv g (mkP2 v) = mkP2 ⟨g.invFun v.1, fun h0 => v.2 (by
      calc
        v.1 = g.toFun (g.invFun v.1) := (g.right_inv v.1).symm
        _ = g.toFun (0, 0, 0) := by rw [h0]
        _ = (0, 0, 0) := g.map_zero)⟩ := rfl

theorem line_mk (v : NonzeroVec3 K) : schubertLine K (mkP2 v) ↔ v.1.2.2 = 0 := Iff.rfl

theorem vec_ne (v : NonzeroVec3 K) (h1 : v.1.1 = 0) (h2 : v.1.2.1 = 0) (h3 : v.1.2.2 = 0) : False := by
  apply v.2
  rcases v with ⟨⟨x, y, z⟩, _⟩
  have h1' : x = 0 := h1
  have h2' : y = 0 := h2
  have h3' : z = 0 := h3
  show (x, y, z) = ((0 : K), (0 : K), (0 : K))
  rw [h1', h2', h3']

/-- the first coordinate vanishes (well defined on `ℙ²`) -/
def xZero : ProjPlane K → Prop :=
  Quot.lift (fun v : NonzeroVec3 K => v.1.1 = 0) fun u v ⟨c, hc, h1, _, _⟩ =>
    propext ⟨fun hu => by rw [h1, hu, mul_zero], fun hv => by
      rw [hv] at h1
      exact cancel_left' hc h1.symm⟩

def e1 : NonzeroVec3 K := ⟨(1, 0, 0), fun h => one_ne_zero' (congrArg Prod.fst h)⟩
def e2 : NonzeroVec3 K := ⟨(0, 1, 0), fun h => one_ne_zero' (congrArg (fun t => t.2.1) h)⟩

theorem part4 :
    (∃ g1 g2 g3 : GL3 K, ∀ p : ProjPlane K, ¬ lineTripleInter g1 g2 g3 p) ∧
    (∃ g1 g2 g3 : GL3 K, ∃ p0 : ProjPlane K,
      lineTripleInter g1 g2 g3 p0 ∧ ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p → p = p0) ∧
    (∃ g1 g2 g3 : GL3 K, ∃ p1 p2 : ProjPlane K,
      p1 ≠ p2 ∧ lineTripleInter g1 g2 g3 p1 ∧ lineTripleInter g1 g2 g3 p2 ∧
      ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p ↔ schubertLine K p) := by
  refine ⟨⟨idG, swXZ, swYZ, fun p => ?_⟩, ⟨idG, swYZ, shearG, mkP2 e1, ?_, fun p => ?_⟩,
    ⟨idG, idG, idG, mkP2 e1, mkP2 e2, ?_, ?_, ?_, fun p => ?_⟩⟩
  · induction p using Quot.ind with
    | mk v =>
      rintro ⟨h1, h2, h3⟩
      exact vec_ne v h2 h3 h1
  · refine ⟨rfl, rfl, ?_⟩
    show (0 : K) + 0 = 0
    exact zero_add 0
  · induction p using Quot.ind with
    | mk v =>
      rintro ⟨h1, h2, _⟩
      have hz : v.1.2.2 = 0 := h1
      have hy : v.1.2.1 = 0 := h2
      have hx : v.1.1 ≠ 0 := fun hx => vec_ne v hx hy hz
      apply Quot.sound
      refine ⟨(v.1.1)⁻¹, inv_ne_zero' hx, ?_, ?_, ?_⟩
      · show (1 : K) = (v.1.1)⁻¹ * v.1.1
        rw [mul_comm, mul_inv_cancel₀ hx]
      · show (0 : K) = (v.1.1)⁻¹ * v.1.2.1
        rw [hy, mul_zero]
      · show (0 : K) = (v.1.1)⁻¹ * v.1.2.2
        rw [hz, mul_zero]
  · intro h
    have : xZero (mkP2 (e1 (K := K))) = xZero (mkP2 (e2 (K := K))) := by rw [h]
    have h2 : xZero (mkP2 (e2 (K := K))) := (rfl : (0 : K) = 0)
    rw [← this] at h2
    exact one_ne_zero' h2
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · induction p using Quot.ind with
    | mk v =>
      exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩

end P4

end OMA.S_mo_245414.Proof

open OMA.S_mo_245414 OMA.S_mo_245414.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_245414.main :=
  ⟨fun B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 =>
      part1 B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3,
   fun P X1 X2 X3 => part2 P X1 X2 X3,
   fun P D w1 w2 w3 g1 g2 g3 x h => part3 P D w1 w2 w3 g1 g2 g3 x h,
   fun _ _ => part4⟩
