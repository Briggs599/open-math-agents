import OMAStatements.S_mo_308750

/-! Own proof of mo-308750 (lane D128). The axioms of `OrdField` give a commutative ring
structure (`Lean.Grind.CommRing`), so polynomial identities are discharged by `grind`; order facts
reduce to `0 ≤ b - a`, closed under sums and products. Every geometric statement then follows from
one convexity lemma: a point `(1 - t) a + t b` with `0 ≤ t ≤ 1` lies between any common lower
and upper bounds of `a` and `b`. The guards `(0, 0), (4, 4)` cover the four strips `x ≤ 1`,
`y ≤ 1`, `x ≥ 3`, `y ≥ 3`; the point `(2, 1)` is hidden from `(0, 2)` and `(4, 2)` by the hole
points at parameter `t = 3/4`. -/

namespace OMA.S_mo_308750.Proof
open OMA.S_mo_308750

/-! ### Ring structure -/

/-- Numerals: `0 ↦ zero`, `1 ↦ one`, otherwise `F.ofNat`. -/
def ofN (F : OrdField) : Nat → F.carrier
  | 0 => F.zero
  | 1 => F.one
  | n + 2 => F.ofNat (n + 2)

def npowF (F : OrdField) (a : F.carrier) : Nat → F.carrier
  | 0 => F.one
  | n + 1 => F.mul (npowF F a n) a

def intC (F : OrdField) : Int → F.carrier
  | Int.ofNat n => ofN F n
  | Int.negSucc n => F.neg (ofN F (n + 1))

instance instAdd (F : OrdField) : Add F.carrier := ⟨F.add⟩
instance instMul (F : OrdField) : Mul F.carrier := ⟨F.mul⟩
instance instNeg (F : OrdField) : Neg F.carrier := ⟨F.neg⟩
instance instSub (F : OrdField) : Sub F.carrier := ⟨fun a b => F.add a (F.neg b)⟩
instance instNatCast (F : OrdField) : NatCast F.carrier := ⟨ofN F⟩
instance instOfNat (F : OrdField) (n : Nat) : OfNat F.carrier n := ⟨ofN F n⟩
instance instPow (F : OrdField) : HPow F.carrier Nat F.carrier := ⟨npowF F⟩
instance instSMulN (F : OrdField) : SMul Nat F.carrier := ⟨fun n a => F.mul (ofN F n) a⟩
instance instIntCast (F : OrdField) : IntCast F.carrier := ⟨intC F⟩
instance instSMulI (F : OrdField) : SMul Int F.carrier := ⟨fun i a => F.mul (intC F i) a⟩
instance instLE (F : OrdField) : LE F.carrier := ⟨F.le⟩

section Ring
variable {F : OrdField}

theorem ag_add_zero (a : F.carrier) : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]

theorem ofN_succ (n : Nat) : ofN F (n + 1) = F.add (ofN F n) F.one := by
  match n with
  | 0 => show F.one = F.add F.zero F.one; rw [F.zero_add]
  | 1 => show F.add (F.add F.zero F.one) F.one = F.add F.one F.one; rw [F.zero_add]
  | _ + 2 => rfl

theorem ag_mul_zero (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  simp only [F.add_neg, F.add_assoc] at h2
  rw [ag_add_zero] at h2
  exact h2.symm

theorem ag_neg_unique {a b : F.carrier} (h : F.add a b = F.zero) : b = F.neg a := by
  have := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add, ag_add_zero] at this
  exact this

theorem ag_neg_neg (a : F.carrier) : F.neg (F.neg a) = a :=
  (ag_neg_unique (by rw [F.add_comm, F.add_neg])).symm

theorem ag_neg_zero : F.neg F.zero = F.zero := (ag_neg_unique (F.zero_add F.zero)).symm

theorem ag_neg_mul (a b : F.carrier) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply ag_neg_unique
  rw [F.mul_comm a b, F.mul_comm (F.neg a) b, ← F.left_distrib, F.add_neg, ag_mul_zero]

theorem intC_neg (i : Int) : intC F (-i) = F.neg (intC F i) := by
  match i with
  | Int.ofNat 0 => show F.zero = F.neg F.zero; rw [ag_neg_zero]
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => show ofN F (n + 1) = F.neg (F.neg (ofN F (n + 1))); rw [ag_neg_neg]

instance instCommRing (F : OrdField) : Lean.Grind.CommRing F.carrier where
  add_zero := ag_add_zero
  add_comm := F.add_comm
  add_assoc := F.add_assoc
  mul_assoc := F.mul_assoc
  mul_one := fun a => by show F.mul a F.one = a; rw [F.mul_comm, F.one_mul]
  one_mul := F.one_mul
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c, F.mul_comm c]
  zero_mul := fun a => by show F.mul F.zero a = F.zero; rw [F.mul_comm, ag_mul_zero]
  mul_zero := ag_mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => ofN_succ n
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun a => by show F.add (F.neg a) a = F.zero; rw [F.add_comm, F.add_neg]
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show F.mul (intC F (-i)) a = F.neg (F.mul (intC F i) a)
    rw [intC_neg, ag_neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => intC_neg i
  mul_comm := F.mul_comm

end Ring

/-! ### Order lemmas -/

section Order
variable {F : OrdField}

theorem ag_le_of_sub_nn {a b : F.carrier} (h : (0 : F.carrier) ≤ b - a) : a ≤ b := by
  have h1 := F.add_le_add_left _ _ a h
  have e1 : F.add a (0 : F.carrier) = a := ag_add_zero a
  have e2 : F.add a (b - a) = b := by show a + (b - a) = b; grind
  rw [e1, e2] at h1
  exact h1

theorem ag_sub_nn {a b : F.carrier} (h : a ≤ b) : (0 : F.carrier) ≤ b - a := by
  have h1 := F.add_le_add_left _ _ (-a) h
  have e1 : F.add (-a) a = (0 : F.carrier) := by show -a + a = 0; grind
  have e2 : F.add (-a) b = b - a := by show -a + b = b - a; grind
  rw [e1, e2] at h1
  exact h1

theorem ag_nn_add {a b : F.carrier} (ha : (0 : F.carrier) ≤ a) (hb : (0 : F.carrier) ≤ b) :
    (0 : F.carrier) ≤ a + b := by
  have h1 := F.add_le_add_left _ _ a hb
  have e : F.add a (0 : F.carrier) = a := ag_add_zero a
  rw [e] at h1
  exact F.le_trans _ _ _ ha h1

theorem ag_nn_mul {a b : F.carrier} (ha : (0 : F.carrier) ≤ a) (hb : (0 : F.carrier) ≤ b) :
    (0 : F.carrier) ≤ a * b := F.mul_nonneg a b ha hb

theorem ag_le_of_eq_nn {a b c : F.carrier} (e : b - a = c) (hc : (0 : F.carrier) ≤ c) : a ≤ b :=
  ag_le_of_sub_nn (by rw [e]; exact hc)

theorem ag_zero_le_one : (0 : F.carrier) ≤ 1 := by
  rcases F.le_total (0 : F.carrier) 1 with h | h
  · exact h
  · have h1 := ag_sub_nn h
    have h2 := ag_nn_mul h1 h1
    have e : ((0 : F.carrier) - 1) * (0 - 1) = 1 := by grind
    rw [e] at h2
    exact h2

theorem nn (n : Nat) : (0 : F.carrier) ≤ ofN F n := by
  induction n with
  | zero => exact F.le_refl _
  | succ n ih => rw [ofN_succ]; exact ag_nn_add ih ag_zero_le_one

theorem ag_antisymm {a b : F.carrier} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2

/-- Strictly positive. -/
def Pos (a : F.carrier) : Prop := (0 : F.carrier) ≤ a ∧ a ≠ 0

theorem ag_pos_add {a b : F.carrier} (ha : Pos a) (hb : (0 : F.carrier) ≤ b) : Pos (a + b) := by
  refine ⟨ag_nn_add ha.1 hb, fun h => ha.2 ?_⟩
  have e : (0 : F.carrier) - a = b := by grind
  have h2 : a ≤ 0 := ag_le_of_eq_nn e hb
  exact ag_antisymm h2 ha.1

theorem ag_lt_of_eq_pos {a b c : F.carrier} (e : b - a = c) (hc : Pos c) : F.lt a b := by
  refine ⟨ag_le_of_eq_nn e hc.1, fun h => hc.2 ?_⟩
  rw [← e, h]
  grind

theorem ag_nlt_of_le {a b : F.carrier} (h : b ≤ a) : ¬ F.lt a b :=
  fun h' => h'.2 (ag_antisymm h'.1 h)

theorem ag_le_of_nlt {a b : F.carrier} (h : ¬ F.lt a b) : b ≤ a := by
  rcases F.le_total a b with h1 | h1
  · have : a = b := Classical.byContradiction fun hne => h ⟨h1, hne⟩
    rw [this]
    exact F.le_refl _
  · exact h1

theorem ag_pos_one : Pos (1 : F.carrier) := ⟨ag_zero_le_one, fun h => F.zero_ne_one h.symm⟩

/-- Convex combinations stay above common lower bounds. -/
theorem lerp_lo {t a b lo : F.carrier} (h0 : (0 : F.carrier) ≤ t) (h1 : t ≤ 1) (ha : lo ≤ a)
    (hb : lo ≤ b) : lo ≤ (1 - t) * a + t * b := by
  have e : (1 - t) * a + t * b - lo = (1 - t) * (a - lo) + t * (b - lo) := by grind
  exact ag_le_of_eq_nn e (ag_nn_add (ag_nn_mul (ag_sub_nn h1) (ag_sub_nn ha))
    (ag_nn_mul h0 (ag_sub_nn hb)))

/-- Convex combinations stay below common upper bounds. -/
theorem lerp_hi {t a b hi : F.carrier} (h0 : (0 : F.carrier) ≤ t) (h1 : t ≤ 1) (ha : a ≤ hi)
    (hb : b ≤ hi) : (1 - t) * a + t * b ≤ hi := by
  have e : hi - ((1 - t) * a + t * b) = (1 - t) * (hi - a) + t * (hi - b) := by grind
  exact ag_le_of_eq_nn e (ag_nn_add (ag_nn_mul (ag_sub_nn h1) (ag_sub_nn ha))
    (ag_nn_mul h0 (ag_sub_nn hb)))

theorem ag_refl (a : F.carrier) : a ≤ a := F.le_refl a

/-- Numeral comparisons `m ≤ n`. -/
theorem num_le (m n : Nat) (h : m ≤ n) : ofN F m ≤ ofN F n := by
  have e : ofN F n - ofN F m = ofN F (n - m) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => show ofN F m - ofN F m = 0; grind
    | succ k ih =>
      rw [← Nat.add_assoc, ofN_succ, ofN_succ]
      show ofN F (m + k) + 1 - ofN F m = ofN F k + 1
      have ih' : ofN F (m + k) - ofN F m = ofN F k := ih (Nat.le_add_right m k)
      grind
  exact ag_le_of_eq_nn e (nn _)

end Order

/-! ### Part 1: visibility and convexity -/

section Geo
variable {F : OrdField}

theorem pt_ext {p q : Pt F} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p; cases q; cases hx; cases hy; rfl

theorem lerp_symm (p q : Pt F) (t : F.carrier) : lerp F p q (1 - t) = lerp F q p t := by
  apply pt_ext
  · show (1 - (1 - t)) * p.x + (1 - t) * q.x = (1 - t) * q.x + t * p.x; grind
  · show (1 - (1 - t)) * p.y + (1 - t) * q.y = (1 - t) * q.y + t * p.y; grind

theorem unit_symm {t : F.carrier} (h0 : (0 : F.carrier) ≤ t) (h1 : t ≤ 1) :
    (0 : F.carrier) ≤ 1 - t ∧ 1 - t ≤ 1 :=
  ⟨ag_sub_nn h1, ag_le_of_eq_nn (by grind : (1 : F.carrier) - (1 - t) = t) h0⟩

theorem sees_symm (P : Pt F → Prop) (p q : Pt F) (h : Sees F P p q) : Sees F P q p := by
  intro t h0 h1
  have u := unit_symm h0 h1
  have := h (1 - t) u.1 u.2
  rw [lerp_symm] at this
  exact this

theorem lerp_lerp (g q : Pt F) (t s : F.carrier) :
    lerp F g (lerp F g q t) s = lerp F g q (s * t) := by
  apply pt_ext
  · show (1 - s) * g.x + s * ((1 - t) * g.x + t * q.x) = (1 - s * t) * g.x + s * t * q.x; grind
  · show (1 - s) * g.y + s * ((1 - t) * g.y + t * q.y) = (1 - s * t) * g.y + s * t * q.y; grind

theorem star (P : Pt F → Prop) (g q : Pt F) (h : VisRegion F P g q) (t : F.carrier)
    (h0 : F.le F.zero t) (h1 : F.le t F.one) : VisRegion F P g (lerp F g q t) := by
  intro s s0 s1
  rw [lerp_lerp]
  apply h
  · exact ag_nn_mul s0 h0
  · have e : (1 : F.carrier) - s * t = (1 - s) + s * (1 - t) := by grind
    exact ag_le_of_eq_nn e (ag_nn_add (ag_sub_nn s1) (ag_nn_mul s0 (ag_sub_nn h1)))

theorem convex_poly (H : List (HalfPlane F)) : IsConvex F (ConvexPoly F H) := by
  intro p q hp hq t h0 h1 h hh
  have a1 : h.a * p.x + h.b * p.y ≤ h.c := hp h hh
  have a2 : h.a * q.x + h.b * q.y ≤ h.c := hq h hh
  show h.a * ((1 - t) * p.x + t * q.x) + h.b * ((1 - t) * p.y + t * q.y) ≤ h.c
  have e : h.a * ((1 - t) * p.x + t * q.x) + h.b * ((1 - t) * p.y + t * q.y) =
      (1 - t) * (h.a * p.x + h.b * p.y) + t * (h.a * q.x + h.b * q.y) := by grind
  rw [e]
  exact lerp_hi h0 h1 a1 a2

theorem lerp_zero (p q : Pt F) : lerp F p q 0 = p := by
  apply pt_ext
  · show (1 - 0) * p.x + 0 * q.x = p.x; grind
  · show (1 - 0) * p.y + 0 * q.y = p.y; grind

theorem lerp_one (p q : Pt F) : lerp F p q 1 = q := by
  apply pt_ext
  · show (1 - 1) * p.x + 1 * q.x = q.x; grind
  · show (1 - 1) * p.y + 1 * q.y = q.y; grind

theorem part1 :
    (∀ (P : Pt F → Prop) (p q : Pt F), Sees F P p q ↔ Sees F P q p) ∧
    (∀ (P : Pt F → Prop) (g q : Pt F), VisRegion F P g q →
      ∀ t : F.carrier, F.le F.zero t → F.le t F.one → VisRegion F P g (lerp F g q t)) ∧
    (∀ (H : List (HalfPlane F)),
      IsConvex F (ConvexPoly F H) ∧
      ∀ g : Pt F, ConvexPoly F H g → IsGuardedBy F (ConvexPoly F H) [g]) ∧
    (∀ (outer : Pt F → Prop) (holes : List (Pt F → Prop)),
      IsConvex F outer →
      ∀ p q : Pt F,
        Sees F (PolyWithHoles F outer holes) p q ↔
          outer p ∧ outer q ∧
          ∀ H, H ∈ holes → ∀ t : F.carrier, F.le F.zero t → F.le t F.one →
            ¬ H (lerp F p q t)) := by
  refine ⟨fun P p q => ⟨sees_symm P p q, sees_symm P q p⟩, star, fun H => ⟨convex_poly H, ?_⟩, ?_⟩
  · intro g hg q hq
    exact ⟨g, List.mem_singleton_self g, fun t h0 h1 => convex_poly H g q hg hq t h0 h1⟩
  · intro outer holes hconv p q
    constructor
    · intro h
      have hp := h 0 (ag_refl _) ag_zero_le_one
      have hq := h 1 ag_zero_le_one (ag_refl _)
      rw [lerp_zero] at hp
      rw [lerp_one] at hq
      exact ⟨hp.1, hq.1, fun H hH t h0 h1 => (h t h0 h1).2 H hH⟩
    · rintro ⟨hp, hq, hh⟩ t h0 h1
      exact ⟨hconv p q hp hq t h0 h1, fun H hH => hh H hH t h0 h1⟩

end Geo

/-! ### Part 2: the cell checker and arrangement counts -/

theorem checker {F : OrdField} (P : Pt F → Prop) (G : List (Pt F)) (cells : List (Cell F))
    (visOracle : Pt F → Pt F → Bool) (hc : CoversRegion F P cells)
    (hu : IsVisUniform F P G cells)
    (ho : ∀ g, g ∈ G → ∀ c, c ∈ cells → (visOracle g c.witness = true ↔ Sees F P g c.witness)) :
    checkGuarding F G cells visOracle = true ↔ IsGuardedBy F P G := by
  unfold checkGuarding
  rw [List.all_eq_true]
  constructor
  · intro h q hq
    obtain ⟨c, hcm, hcq⟩ := hc.2 q hq
    have := h c hcm
    rw [List.any_eq_true] at this
    obtain ⟨g, hg, hv⟩ := this
    exact ⟨g, hg, hu c hcm g hg ((ho g hg c hcm).mp hv) q hcq⟩
  · intro h c hcm
    rw [List.any_eq_true]
    obtain ⟨g, hg, hs⟩ := h c.witness (hc.1 c hcm)
    exact ⟨g, hg, (ho g hg c hcm).mpr hs⟩

theorem arr_succ (L : Nat) : arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1) := by
  unfold arrMaxFaces
  have e : (L + 1) * (L + 1 + 1) = L * (L + 1) + 2 * (L + 1) := by grind
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

theorem arr_two (M : Nat) : 2 * arrMaxFaces M = M * M + M + 2 ∧ arrMaxFaces M ≤ M * M + 1 := by
  unfold arrMaxFaces
  have h2 : M * (M + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one M with h | h
    · rw [Nat.mul_mod, h, Nat.zero_mul]
    · rw [Nat.mul_mod, Nat.add_mod, h]
  have e : M * (M + 1) = M * M + M := Nat.mul_succ M M
  have hm : M ≤ M * M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]; exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_left M h
  rw [e] at h2 ⊢
  generalize M * M = Q at h2 hm ⊢
  omega

theorem part2 {F : OrdField} :
    (∀ (P : Pt F → Prop) (G : List (Pt F)) (cells : List (Cell F))
      (visOracle : Pt F → Pt F → Bool),
      CoversRegion F P cells →
      IsVisUniform F P G cells →
      (∀ g, g ∈ G → ∀ c, c ∈ cells → (visOracle g c.witness = true ↔ Sees F P g c.witness)) →
      (checkGuarding F G cells visOracle = true ↔ IsGuardedBy F P G)) ∧
    ((∀ L : Nat, arrMaxFaces (L + 1) = arrMaxFaces L + (L + 1)) ∧
      ∀ k n : Nat,
        2 * arrMaxFaces ((k + 1) * n) =
          ((k + 1) * n) * ((k + 1) * n) + (k + 1) * n + 2 ∧
        arrMaxFaces ((k + 1) * n) ≤ (k + 1) * (k + 1) * n * n + 1) := by
  refine ⟨checker, arr_succ, fun k n => ⟨(arr_two _).1, ?_⟩⟩
  have e : (k + 1) * (k + 1) * n * n = ((k + 1) * n) * ((k + 1) * n) := by grind
  rw [e]
  exact (arr_two _).2

/-! ### Part 3: the square with a square hole -/

section Hole
variable {F : OrdField}

theorem n0 : (0 : F.carrier) ≤ 0 := ag_refl _

theorem lerp_x (p q : Pt F) (t : F.carrier) : (lerp F p q t).x = (1 - t) * p.x + t * q.x := rfl
theorem lerp_y (p q : Pt F) (t : F.carrier) : (lerp F p q t).y = (1 - t) * p.y + t * q.y := rfl

/-- A point of the outer square that avoids one of the four hole strips is in `HoleSquare`. -/
theorem notHole_x1 {p : Pt F} (h : p.x ≤ 1) : ¬ HoleSquareHole F p :=
  fun hh => ag_nlt_of_le h hh.1
theorem notHole_x3 {p : Pt F} (h : (3 : F.carrier) ≤ p.x) : ¬ HoleSquareHole F p :=
  fun hh => ag_nlt_of_le h hh.2.1
theorem notHole_y1 {p : Pt F} (h : p.y ≤ 1) : ¬ HoleSquareHole F p :=
  fun hh => ag_nlt_of_le h hh.2.2.1
theorem notHole_y3 {p : Pt F} (h : (3 : F.carrier) ≤ p.y) : ¬ HoleSquareHole F p :=
  fun hh => ag_nlt_of_le h hh.2.2.2

theorem mem_hs {p : Pt F} (ho : HoleSquareOuter F p) (hh : ¬ HoleSquareHole F p) :
    HoleSquare F p :=
  ⟨ho, fun H hH => by
    rw [List.mem_singleton] at hH
    rw [hH]
    exact hh⟩

/-- Outer-square membership of a segment point whose endpoints are in the outer square. -/
theorem outer_lerp {p q : Pt F} {t : F.carrier} (h0 : (0 : F.carrier) ≤ t) (h1 : t ≤ 1)
    (hp : HoleSquareOuter F p) (hq : HoleSquareOuter F q) : HoleSquareOuter F (lerp F p q t) :=
  ⟨lerp_lo h0 h1 hp.1 hq.1, lerp_hi h0 h1 hp.2.1 hq.2.1,
   lerp_lo h0 h1 hp.2.2.1 hq.2.2.1, lerp_hi h0 h1 hp.2.2.2 hq.2.2.2⟩

theorem l01 : (0 : F.carrier) ≤ 1 := ag_zero_le_one
theorem l02 : (0 : F.carrier) ≤ 2 := num_le 0 2 (by decide)
theorem l03 : (0 : F.carrier) ≤ 3 := num_le 0 3 (by decide)
theorem l04 : (0 : F.carrier) ≤ 4 := num_le 0 4 (by decide)
theorem l14 : (1 : F.carrier) ≤ 4 := num_le 1 4 (by decide)
theorem l24 : (2 : F.carrier) ≤ 4 := num_le 2 4 (by decide)
theorem l34 : (3 : F.carrier) ≤ 4 := num_le 3 4 (by decide)
theorem l33 : (3 : F.carrier) ≤ 3 := ag_refl _
theorem l44 : (4 : F.carrier) ≤ 4 := ag_refl _
theorem l11 : (1 : F.carrier) ≤ 1 := ag_refl _
theorem l00 : (0 : F.carrier) ≤ 0 := ag_refl _
theorem l12 : (1 : F.carrier) ≤ 2 := num_le 1 2 (by decide)
theorem l13 : (1 : F.carrier) ≤ 3 := num_le 1 3 (by decide)
theorem l23 : (2 : F.carrier) ≤ 3 := num_le 2 3 (by decide)
theorem l10 : ¬ ((1 : F.carrier) ≤ 0) := fun h => F.zero_ne_one (ag_antisymm ag_zero_le_one h)

theorem good_guards : IsGuardedBy F (HoleSquare F) (goodGuards F) := by
  intro q hq
  obtain ⟨ho, hh⟩ := hq
  have hnh : ¬ HoleSquareHole F q := hh _ (List.mem_singleton_self _)
  have cases4 : q.x ≤ 1 ∨ q.y ≤ 1 ∨ (3 : F.carrier) ≤ q.x ∨ (3 : F.carrier) ≤ q.y := by
    apply Classical.byContradiction
    intro hn
    apply hnh
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Classical.byContradiction fun h => hn (Or.inl (ag_le_of_nlt h))
    · exact Classical.byContradiction fun h => hn (Or.inr (Or.inr (Or.inl (ag_le_of_nlt h))))
    · exact Classical.byContradiction fun h => hn (Or.inr (Or.inl (ag_le_of_nlt h)))
    · exact Classical.byContradiction fun h => hn (Or.inr (Or.inr (Or.inr (ag_le_of_nlt h))))
  have o00 : HoleSquareOuter F (⟨F.zero, F.zero⟩ : Pt F) := ⟨l00, l04, l00, l04⟩
  have o44 : HoleSquareOuter F (⟨F.ofNat 4, F.ofNat 4⟩ : Pt F) := ⟨l04, l44, l04, l44⟩
  rcases cases4 with h | h | h | h
  · refine ⟨⟨F.zero, F.zero⟩, List.Mem.head _, fun t h0 h1 => mem_hs (outer_lerp h0 h1 o00 ho) ?_⟩
    exact notHole_x1 (lerp_hi h0 h1 l01 h)
  · refine ⟨⟨F.zero, F.zero⟩, List.Mem.head _, fun t h0 h1 => mem_hs (outer_lerp h0 h1 o00 ho) ?_⟩
    exact notHole_y1 (lerp_hi h0 h1 l01 h)
  · refine ⟨⟨F.ofNat 4, F.ofNat 4⟩, List.Mem.tail _ (List.Mem.head _),
      fun t h0 h1 => mem_hs (outer_lerp h0 h1 o44 ho) ?_⟩
    exact notHole_x3 (lerp_lo h0 h1 l34 h)
  · refine ⟨⟨F.ofNat 4, F.ofNat 4⟩, List.Mem.tail _ (List.Mem.head _),
      fun t h0 h1 => mem_hs (outer_lerp h0 h1 o44 ho) ?_⟩
    exact notHole_y3 (lerp_lo h0 h1 l34 h)

theorem bad_sees_vertices :
    ∀ v, v ∈ HoleSquareVertices F → ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v := by
  have o02 : HoleSquareOuter F (⟨F.zero, F.ofNat 2⟩ : Pt F) := ⟨l00, l04, l02, l24⟩
  have o42 : HoleSquareOuter F (⟨F.ofNat 4, F.ofNat 2⟩ : Pt F) := ⟨l04, l44, l02, l24⟩
  have mg1 : (⟨F.zero, F.ofNat 2⟩ : Pt F) ∈ badGuards F := List.Mem.head _
  have mg2 : (⟨F.ofNat 4, F.ofNat 2⟩ : Pt F) ∈ badGuards F := List.Mem.tail _ (List.Mem.head _)
  -- guard (0, 2) for vertices with x ≤ 1, guard (4, 2) for vertices with x ≥ 3
  have left : ∀ v : Pt F, HoleSquareOuter F v → v.x ≤ 1 →
      ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v := fun v hv hx =>
    ⟨_, mg1, fun t h0 h1 => mem_hs (outer_lerp h0 h1 o02 hv) (notHole_x1 (lerp_hi h0 h1 l01 hx))⟩
  have right : ∀ v : Pt F, HoleSquareOuter F v → (3 : F.carrier) ≤ v.x →
      ∃ g, g ∈ badGuards F ∧ Sees F (HoleSquare F) g v := fun v hv hx =>
    ⟨_, mg2, fun t h0 h1 => mem_hs (outer_lerp h0 h1 o42 hv) (notHole_x3 (lerp_lo h0 h1 l34 hx))⟩
  intro v hv
  simp only [HoleSquareVertices, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact left _ ⟨l00, l04, l00, l04⟩ l01
  · exact left _ ⟨l00, l04, l04, l44⟩ l01
  · exact right _ ⟨l04, l44, l00, l04⟩ l34
  · exact right _ ⟨l04, l44, l04, l44⟩ l34
  · exact left _ ⟨l01, l14, l01, l14⟩ l11
  · exact left _ ⟨l01, l14, l03, l34⟩ l11
  · exact right _ ⟨l03, l34, l01, l14⟩ l33
  · exact right _ ⟨l03, l34, l03, l34⟩ l33

theorem four_ne : (4 : F.carrier) ≠ 0 := by
  have h : Pos ((1 : F.carrier) + 3) := ag_pos_add ag_pos_one l03
  have e : (1 : F.carrier) + 3 = 4 := by grind
  rw [e] at h
  exact h.2

theorem bad_not_guard : ¬ IsGuardedBy F (HoleSquare F) (badGuards F) := by
  intro hg
  -- the inverse of 4 and the parameter t = 3/4
  have hw : (4 : F.carrier) * F.inv 4 = 1 := F.mul_inv_cancel _ four_ne
  have w0 : (0 : F.carrier) ≤ F.inv 4 := by
    rcases F.le_total (0 : F.carrier) (F.inv 4) with h | h
    · exact h
    · exfalso
      have h1 := ag_nn_mul l04 (ag_sub_nn h)
      have e : (4 : F.carrier) * (0 - F.inv 4) = 0 - 1 := by grind
      rw [e] at h1
      exact l10 (ag_le_of_sub_nn h1)
  have wp : Pos (F.inv 4) := ⟨w0, fun h => by
    rw [h] at hw
    have e : (4 : F.carrier) * 0 = 0 := by grind
    rw [e] at hw
    exact F.zero_ne_one hw⟩
  generalize F.inv 4 = w at hw w0 wp
  have pw : ∀ c : F.carrier, (0 : F.carrier) ≤ c → Pos (w + c * w) := fun c hc =>
    ag_pos_add wp (ag_nn_mul hc w0)
  let q : Pt F := ⟨2, 1⟩
  have hq : HoleSquare F q := mem_hs ⟨l02, l24, l01, l14⟩ (notHole_y1 l11)
  have t0 : (0 : F.carrier) ≤ 3 * w := ag_nn_mul l03 w0
  have t1 : 3 * w ≤ 1 := ag_le_of_eq_nn (by grind : (1 : F.carrier) - 3 * w = w) w0
  obtain ⟨g, hgm, hs⟩ := hg q hq
  have hl := (hs (3 * w) t0 t1).2 _ (List.mem_singleton_self _)
  apply hl
  simp only [badGuards, List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with rfl | rfl
  · -- lerp (0,2) (2,1) (3w) = (6w, 2 - 3w)
    refine ⟨ag_lt_of_eq_pos (c := w + 1 * w) ?_ (pw 1 l01), ag_lt_of_eq_pos (c := w + 5 * w) ?_ (pw 5 (nn 5)),
      ag_lt_of_eq_pos (c := w + 0 * w) ?_ (pw 0 l00), ag_lt_of_eq_pos (c := w + 6 * w) ?_ (pw 6 (nn 6))⟩
    · show (1 - 3 * w) * 0 + 3 * w * 2 - 1 = w + 1 * w; grind
    · show 3 - ((1 - 3 * w) * 0 + 3 * w * 2) = w + 5 * w; grind
    · show (1 - 3 * w) * 2 + 3 * w * 1 - 1 = w + 0 * w; grind
    · show 3 - ((1 - 3 * w) * 2 + 3 * w * 1) = w + 6 * w; grind
  · -- lerp (4,2) (2,1) (3w) = (4 - 6w, 2 - 3w)
    refine ⟨ag_lt_of_eq_pos (c := w + 5 * w) ?_ (pw 5 (nn 5)), ag_lt_of_eq_pos (c := w + 1 * w) ?_ (pw 1 l01),
      ag_lt_of_eq_pos (c := w + 0 * w) ?_ (pw 0 l00), ag_lt_of_eq_pos (c := w + 6 * w) ?_ (pw 6 (nn 6))⟩
    · show (1 - 3 * w) * 4 + 3 * w * 2 - 1 = w + 5 * w; grind
    · show 3 - ((1 - 3 * w) * 4 + 3 * w * 2) = w + 1 * w; grind
    · show (1 - 3 * w) * 2 + 3 * w * 1 - 1 = w + 0 * w; grind
    · show 3 - ((1 - 3 * w) * 2 + 3 * w * 1) = w + 6 * w; grind

end Hole

end OMA.S_mo_308750.Proof

open OMA.S_mo_308750 OMA.S_mo_308750.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_308750.main := fun F =>
  ⟨(part1 (F := F)).1, (part1 (F := F)).2.1, (part1 (F := F)).2.2.1, (part1 (F := F)).2.2.2,
   (part2 (F := F)).1, (part2 (F := F)).2, good_guards, bad_sees_vertices, bad_not_guard⟩
