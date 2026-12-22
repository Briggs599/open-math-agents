import OMAStatements.S_mo_334734

namespace OMA.PG
open OMA.S_mo_334734

/-- Homogeneous coordinates of a point. -/
def X : P1 → Rat
  | .fin z => z
  | .infty => 1

def Y : P1 → Rat
  | .fin _ => 1
  | .infty => 0

/-- The point with homogeneous coordinates `[u : v]`. -/
def tp (u v : Rat) : P1 := if v = 0 then .infty else .fin (u / v)

def NZ (u v : Rat) : Prop := u ≠ 0 ∨ v ≠ 0

theorem tpXY (p : P1) : tp (X p) (Y p) = p := by
  cases p with
  | fin z =>
    have h : z / 1 = z := by grind
    simp [tp, X, Y, h]
  | infty => simp [tp, Y]

theorem nzXY (p : P1) : NZ (X p) (Y p) := by
  cases p with
  | fin z => exact .inr (by simp [Y])
  | infty => exact .inl (by simp [X])

/-- Equality of points is vanishing of the determinant of coordinates. -/
theorem tpeq {u v u' v' : Rat} (h : NZ u v) (h' : NZ u' v') :
    tp u v = tp u' v' ↔ u * v' = u' * v := by
  unfold tp NZ at *
  by_cases a : v = 0 <;> by_cases b : v' = 0
  · simp [a, b]
  · simp only [a, b, if_true, if_false]
    constructor
    · intro h; cases h
    · intro h; grind
  · simp only [a, b, if_true, if_false]
    constructor
    · intro h; cases h
    · intro h; grind
  · simp only [a, b, if_false, P1.fin.injEq]
    constructor <;> intro h <;> grind

theorem pr {u v u' v' : Rat} (h : NZ u v) (h' : NZ u' v') (e : u * v' = u' * v) :
    ∃ l : Rat, l ≠ 0 ∧ u = l * u' ∧ v = l * v' := by
  unfold NZ at *
  by_cases a : u' = 0
  · exact ⟨v / v', by grind, by grind, by grind⟩
  · exact ⟨u / u', by grind, by grind, by grind⟩

theorem nzM (M : GL2) {u v : Rat} (h : NZ u v) :
    NZ (M.a * u + M.b * v) (M.c * u + M.d * v) := by
  have hM := M.det_ne
  unfold NZ at *
  by_cases a : M.a * u + M.b * v = 0
  · refine .inr fun b => ?_
    have e₁ : (M.a * M.d - M.b * M.c) * u = 0 := by grind
    have e₂ : (M.a * M.d - M.b * M.c) * v = 0 := by grind
    grind
  · exact .inl a

theorem act (M : GL2) {u v : Rat} (h : NZ u v) :
    pgl2Act M (tp u v) = tp (M.a * u + M.b * v) (M.c * u + M.d * v) := by
  unfold NZ at h
  by_cases a : v = 0
  · have hu : u ≠ 0 := by grind
    by_cases c : M.c = 0
    · simp only [tp, a, pgl2Act, c, if_true]
      rw [if_pos (by grind)]
    · have : M.c * u + M.d * v ≠ 0 := by grind
      simp only [tp, a, pgl2Act, c, if_true, if_false]
      rw [if_neg (by grind)]
      congr 1; grind
  · simp only [tp, a, pgl2Act, if_false]
    by_cases c : M.c * u + M.d * v = 0
    · rw [if_pos (by grind), if_pos c]
    · rw [if_neg (by grind), if_neg c]
      congr 1; grind

theorem actp (M : GL2) (p : P1) :
    pgl2Act M p = tp (M.a * X p + M.b * Y p) (M.c * X p + M.d * Y p) := by
  have := act M (nzXY p)
  rwa [tpXY] at this

theorem acteq (M N : GL2) (p : P1) : pgl2Act M p = pgl2Act N p ↔
    (M.a * X p + M.b * Y p) * (N.c * X p + N.d * Y p) =
      (N.a * X p + N.b * Y p) * (M.c * X p + M.d * Y p) := by
  rw [actp, actp, tpeq (nzM M (nzXY p)) (nzM N (nzXY p))]

theorem mulact (M N : GL2) (p : P1) :
    pgl2Act (gl2Mul M N) p = pgl2Act M (pgl2Act N p) := by
  rw [actp N, act M (nzM N (nzXY p)), actp]
  unfold gl2Mul
  congr 1 <;> grind

theorem oneact (p : P1) : pgl2Act gl2One p = p := by
  rw [actp]
  have a : gl2One.a * X p + gl2One.b * Y p = X p := by simp only [gl2One]; grind
  have b : gl2One.c * X p + gl2One.d * Y p = Y p := by simp only [gl2One]; grind
  rw [a, b, tpXY]

theorem eqact {M N : GL2} (h : pgl2Eq M N) (p : P1) : pgl2Act M p = pgl2Act N p := by
  obtain ⟨l, _, a, b, c, d⟩ := h
  rw [acteq, a, b, c, d]; grind

/-- Two matrices that agree at `0, 1, ∞` are proportional. -/
theorem rig {M N : GL2} (h0 : pgl2Act M (.fin 0) = pgl2Act N (.fin 0))
    (h1 : pgl2Act M (.fin 1) = pgl2Act N (.fin 1))
    (h2 : pgl2Act M .infty = pgl2Act N .infty) : pgl2Eq M N := by
  rw [acteq] at h0 h1 h2
  simp only [X, Y] at h0 h1 h2
  have hM := M.det_ne
  have hN := N.det_ne
  have na : NZ M.a M.c := by unfold NZ; grind
  have na' : NZ N.a N.c := by unfold NZ; grind
  have nb : NZ M.b M.d := by unfold NZ; grind
  have nb' : NZ N.b N.d := by unfold NZ; grind
  obtain ⟨l, hl, a, c⟩ := pr na na' (by grind)
  obtain ⟨m, hm, b, d⟩ := pr nb nb' (by grind)
  have e : (l - m) * (N.a * N.d - N.b * N.c) = 0 := by grind
  have e' : l = m := by grind
  subst e'
  exact ⟨l, hl, a, b, c, d⟩

theorem ne {p q : P1} (h : p ≠ q) : X p * Y q - X q * Y p ≠ 0 := by
  intro e
  apply h
  rw [← tpXY p, ← tpXY q, tpeq (nzXY p) (nzXY q)]
  grind

theorem ex {p q r : P1} (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) : ∃ M : GL2,
    pgl2Act M p = .fin 0 ∧ pgl2Act M q = .fin 1 ∧ pgl2Act M r = .infty := by
  have a := ne a
  have b := ne b
  have c := ne c
  generalize hA : X q * Y r - X r * Y q = A at c
  generalize hB : X p * Y q - X q * Y p = B at a
  generalize hD : X p * Y r - X r * Y p = D at b
  have hd : Y p * A * (X r * B) - -(X p * A) * -(Y r * B) = -(A * B * D) := by grind
  have hn : A * B ≠ 0 := by grind
  have hn' : A * B * D ≠ 0 := by grind
  refine ⟨⟨Y p * A, -(X p * A), -(Y r * B), X r * B, by grind⟩, ?_, ?_, ?_⟩
  · rw [actp, show P1.fin 0 = tp 0 1 by simp [tp]; grind, tpeq (nzM _ (nzXY p)) (.inr (by grind))]
    grind
  · rw [actp, show P1.fin 1 = tp 1 1 by simp [tp]; grind, tpeq (nzM _ (nzXY q)) (.inr (by grind))]
    grind
  · rw [actp, show P1.infty = tp 1 0 by simp [tp], tpeq (nzM _ (nzXY r)) (.inl (by grind))]
    grind

def inv (M : GL2) : GL2 := ⟨M.d, -M.b, -M.c, M.a, by have := M.det_ne; grind⟩

theorem invact (M : GL2) (p : P1) : pgl2Act (inv M) (pgl2Act M p) = p := by
  have hM := M.det_ne
  rw [← mulact, actp]
  have a : (gl2Mul (inv M) M).a * X p + (gl2Mul (inv M) M).b * Y p =
    (M.a * M.d - M.b * M.c) * X p := by simp only [gl2Mul, inv]; grind
  have b : (gl2Mul (inv M) M).c * X p + (gl2Mul (inv M) M).d * Y p =
    (M.a * M.d - M.b * M.c) * Y p := by simp only [gl2Mul, inv]; grind
  rw [a, b]
  have := nzXY p
  conv => rhs; rw [← tpXY p]
  rw [tpeq (by unfold NZ at *; grind) this]
  grind

theorem uni {p q r : P1} (a : p ≠ q) (b : p ≠ r) (c : q ≠ r) {M N : GL2}
    (h0 : pgl2Act M p = pgl2Act N p) (h1 : pgl2Act M q = pgl2Act N q)
    (h2 : pgl2Act M r = pgl2Act N r) : pgl2Eq M N := by
  obtain ⟨T, t0, t1, t2⟩ := ex a b c
  have s0 := invact T p
  have s1 := invact T q
  have s2 := invact T r
  rw [t0] at s0; rw [t1] at s1; rw [t2] at s2
  have k : pgl2Eq (gl2Mul M (inv T)) (gl2Mul N (inv T)) :=
    rig (by rw [mulact, mulact, s0, h0]) (by rw [mulact, mulact, s1, h1])
      (by rw [mulact, mulact, s2, h2])
  have all : ∀ x, pgl2Act M x = pgl2Act N x := fun x => by
    have := eqact k (pgl2Act T x)
    rwa [mulact, mulact, invact] at this
  exact rig (all _) (all _) (all _)

/-! cross-ratio -/

def cr (x1 y1 x2 y2 x3 y3 x4 y4 : Rat) : Rat :=
  ((x4 * y1 - x1 * y4) * (x2 * y3 - x3 * y2)) / ((x4 * y3 - x3 * y4) * (x2 * y1 - x1 * y2))

theorem crXY {p1 p2 p3 p4 : P1} (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3)
    (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) : crossRatio p1 p2 p3 p4 =
      cr (X p1) (Y p1) (X p2) (Y p2) (X p3) (Y p3) (X p4) (Y p4) := by
  have a := ne h12
  have b := ne h34
  cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;>
    first
    | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h14
    | exact absurd rfl h23 | exact absurd rfl h24 | exact absurd rfl h34
    | (simp only [crossRatio, cr, X, Y] at *; grind)

theorem co (u v : Rat) (h : NZ u v) : ∃ k : Rat, k ≠ 0 ∧ X (tp u v) = k * u ∧ Y (tp u v) = k * v :=
  pr (nzXY _) h ((tpeq (nzXY _) h).1 (tpXY _))

theorem crsc {A B C D : Rat} (k1 k2 k3 k4 d : Rat) (h1 : k1 ≠ 0) (h2 : k2 ≠ 0) (h3 : k3 ≠ 0)
    (h4 : k4 ≠ 0) (hd : d ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
    (k4 * k1 * d * A) * (k2 * k3 * d * B) / ((k4 * k3 * d * C) * (k2 * k1 * d * D)) =
      A * B / (C * D) := by
  have e : (k4 * k1 * d * A) * (k2 * k3 * d * B) = (k1 * k2 * k3 * k4 * d * d) * (A * B) := by grind
  have e' : (k4 * k3 * d * C) * (k2 * k1 * d * D) = (k1 * k2 * k3 * k4 * d * d) * (C * D) := by grind
  have n : k1 * k2 * k3 * k4 * d * d ≠ 0 := by simp [Rat.mul_eq_zero, *]
  have m : C * D ≠ 0 := by simp [Rat.mul_eq_zero, *]
  rw [e, e']
  generalize k1 * k2 * k3 * k4 * d * d = K at *
  generalize C * D = L at *
  grind

theorem inj (M : GL2) {p q : P1} (h : p ≠ q) : pgl2Act M p ≠ pgl2Act M q := fun e =>
  h (by rw [← invact M p, e, invact])

theorem crinv (M : GL2) (p1 p2 p3 p4 : P1) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) :
    crossRatio (pgl2Act M p1) (pgl2Act M p2) (pgl2Act M p3) (pgl2Act M p4) =
      crossRatio p1 p2 p3 p4 := by
  rw [crXY (inj M h12) (inj M h13) (inj M h14) (inj M h23) (inj M h24) (inj M h34),
    crXY h12 h13 h14 h23 h24 h34, actp M p1, actp M p2, actp M p3, actp M p4]
  obtain ⟨k1, n1, a1, b1⟩ := co _ _ (nzM M (nzXY p1))
  obtain ⟨k2, n2, a2, b2⟩ := co _ _ (nzM M (nzXY p2))
  obtain ⟨k3, n3, a3, b3⟩ := co _ _ (nzM M (nzXY p3))
  obtain ⟨k4, n4, a4, b4⟩ := co _ _ (nzM M (nzXY p4))
  rw [a1, b1, a2, b2, a3, b3, a4, b4]
  have key : ∀ x y x' y' k k' : Rat,
      k * (M.a * x + M.b * y) * (k' * (M.c * x' + M.d * y')) -
        k' * (M.a * x' + M.b * y') * (k * (M.c * x + M.d * y)) =
      k * k' * (M.a * M.d - M.b * M.c) * (x * y' - x' * y) := by intros; grind
  unfold cr
  rw [key, key, key, key]
  exact crsc k1 k2 k3 k4 _ n1 n2 n3 n4 M.det_ne (by have := ne h34; grind) (by have := ne h12; grind)

theorem sq (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem conic (x y z : Rat) (h : x * x + y * y + z * z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have a := sq x
  have b := sq y
  have c := sq z
  have a' : x * x = 0 := by grind
  have b' : y * y = 0 := by grind
  have c' : z * z = 0 := by grind
  exact ⟨by grind, by grind, by grind⟩

theorem p01 : P1.fin 0 ≠ P1.fin 1 := fun h => by injection h with h; revert h; decide
theorem p0i : P1.fin 0 ≠ P1.infty := fun h => by cases h
theorem p1i : P1.fin 1 ≠ P1.infty := fun h => by cases h

theorem fix (M : GL2) : (pgl2Act M (.fin 0) = .fin 0 ∧ pgl2Act M (.fin 1) = .fin 1 ∧
    pgl2Act M .infty = .infty) ↔ pgl2Eq M gl2One :=
  ⟨fun ⟨a, b, c⟩ => rig (by rw [a, oneact]) (by rw [b, oneact]) (by rw [c, oneact]),
    fun h => ⟨by rw [eqact h, oneact], by rw [eqact h, oneact], by rw [eqact h, oneact]⟩⟩

theorem coc (I : Type) (n : Nat) (hn : n ≥ 3) (g : I → I → GL2) (s : Fin n → I → P1)
    (hs : ∀ (i j : Fin n) (α : I), i ≠ j → s i α ≠ s j α)
    (hg : ∀ (i : Fin n) (α β : I), pgl2Act (g α β) (s i β) = s i α) :
    ∃ h : I → GL2,
      (∀ α β : I, pgl2Eq (gl2Mul (h α) (g α β)) (h β)) ∧
      (∀ α : I,
        pgl2Act (h α) (s ⟨0, by omega⟩ α) = P1.fin 0 ∧
        pgl2Act (h α) (s ⟨1, by omega⟩ α) = P1.fin 1 ∧
        pgl2Act (h α) (s ⟨2, by omega⟩ α) = P1.infty) := by
  have d : ∀ α, s ⟨0, by omega⟩ α ≠ s ⟨1, by omega⟩ α ∧ s ⟨0, by omega⟩ α ≠ s ⟨2, by omega⟩ α ∧
      s ⟨1, by omega⟩ α ≠ s ⟨2, by omega⟩ α := fun α =>
    ⟨hs _ _ α (by simp), hs _ _ α (by simp), hs _ _ α (by simp)⟩
  have e := fun α => ex (d α).1 (d α).2.1 (d α).2.2
  refine ⟨fun α => Classical.choose (e α), fun α β => ?_, fun α => Classical.choose_spec (e α)⟩
  have x := Classical.choose_spec (e α)
  have y := Classical.choose_spec (e β)
  exact uni (d β).1 (d β).2.1 (d β).2.2 (by rw [mulact, hg, x.1, y.1])
    (by rw [mulact, hg, x.2.1, y.2.1]) (by rw [mulact, hg, x.2.2, y.2.2])

theorem no3 : ¬ ∃ M : GL2, pgl2Act M (.fin 0) = .fin 0 ∧ pgl2Act M (.fin 1) = .fin 1 ∧
    pgl2Act M .infty = .infty ∧ pgl2Act M (.fin 2) = .fin 3 := by
  rintro ⟨M, a, b, c, d⟩
  rw [eqact ((fix M).1 ⟨a, b, c⟩), oneact] at d
  injection d with d
  revert d; decide

theorem two : ∃ M : GL2, ¬ pgl2Eq M gl2One ∧ pgl2Act M (.fin 0) = .fin 0 ∧
    pgl2Act M .infty = .infty := by
  refine ⟨⟨2, 0, 0, 1, by grind⟩, ?_, ?_, ?_⟩
  · rintro ⟨l, _, a, _, _, d⟩
    simp only [gl2One] at a d
    grind
  · simp only [pgl2Act]
    rw [if_neg (by grind)]
    congr 1; grind
  · simp [pgl2Act]
end OMA.PG

open OMA.PG OMA.S_mo_334734 in
theorem OMA.solution : type_of% @OMA.S_mo_334734.main :=
  ⟨⟨fun _ _ => ⟨eqact, fun h => rig (h _) (h _) (h _)⟩, mulact, oneact, fix⟩,
    fun _ _ _ a b c => ⟨ex a b c, fun _ _ h0 h1 h2 => uni a b c h0 h1 h2⟩,
    coc,
    ⟨crinv, by simp only [crossRatio]; grind, by simp only [crossRatio]; grind, no3⟩,
    two, conic⟩
