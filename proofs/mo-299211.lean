import OMAStatements.S_mo_299211

namespace OMA.S_mo_299211

section LP
variable (A : QGradedAlg) (L : A.H 2)

theorem a_add_neg (k : Nat) (x : A.H k) : A.add x (A.neg x) = A.zero k := by
  rw [A.add_comm, A.add_left_neg]

theorem a_add_zero (k : Nat) (x : A.H k) : A.add x (A.zero k) = x := by
  rw [A.add_comm, A.zero_add]

theorem a_cancel (k : Nat) (a b c : A.H k) (h : A.add a b = A.add a c) : b = c := by
  have := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at this

theorem a_neg_eq (k : Nat) (a b : A.H k) (h : A.add a b = A.zero k) : b = A.neg a := by
  apply a_cancel A k a; rw [h, a_add_neg]

theorem a_sub_eq_zero (k : Nat) (a b : A.H k) (h : A.add a (A.neg b) = A.zero k) : a = b := by
  have h2 := a_neg_eq A k a (A.neg b) h
  have h3 : A.neg (A.neg b) = b := (a_neg_eq A k (A.neg b) b (A.add_left_neg b)).symm
  have : A.add a (A.add (A.neg b) b) = A.add a (A.zero k) := by rw [A.add_left_neg]
  rw [← A.add_assoc, h, A.zero_add, a_add_zero] at this
  exact this.symm

theorem cast_add {j j' : Nat} (e : j = j') (x y : A.H j) :
    cast (congrArg A.H e) (A.add x y) = A.add (cast (congrArg A.H e) x) (cast (congrArg A.H e) y) := by
  subst e; rfl

theorem cast_neg {j j' : Nat} (e : j = j') (x : A.H j) :
    cast (congrArg A.H e) (A.neg x) = A.neg (cast (congrArg A.H e) x) := by
  subst e; rfl

theorem cast_zero {j j' : Nat} (e : j = j') : cast (congrArg A.H e) (A.zero j) = A.zero j' := by
  subst e; rfl

theorem cup_neg_left (p q : Nat) (x : A.H p) (z : A.H q) : A.cup (A.neg x) z = A.neg (A.cup x z) := by
  apply a_neg_eq; rw [← A.cup_add_left, a_add_neg]
  have h := A.cup_add_left (A.zero p) (A.zero p) z
  rw [A.zero_add] at h
  have h2 : A.add (A.cup (A.zero p) z) (A.zero (p + q)) = A.add (A.cup (A.zero p) z) (A.cup (A.zero p) z) := by
    rw [a_add_zero]; exact h
  exact (a_cancel A _ _ _ _ h2).symm

theorem lp_add (m : Nat) : ∀ {k : Nat} (x y : A.H k),
    lefschetzPow A L m (A.add x y) = A.add (lefschetzPow A L m x) (lefschetzPow A L m y) := by
  induction m with
  | zero => intro k x y; rfl
  | succ m ih =>
    intro k x y
    simp only [lefschetzPow]
    rw [ih, A.cup_add_left, cast_add]; omega

theorem lp_zero (m : Nat) : ∀ {k : Nat}, lefschetzPow A L m (A.zero k) = A.zero (k + 2 * m) := by
  intro k
  have h := lp_add A L m (A.zero k) (A.zero k)
  rw [A.zero_add] at h
  have h2 : A.add (lefschetzPow A L m (A.zero k)) (A.zero _) = A.add (lefschetzPow A L m (A.zero k)) (lefschetzPow A L m (A.zero k)) := by
    rw [a_add_zero]; exact h
  exact (a_cancel A _ _ _ _ h2).symm

theorem lp_neg (m : Nat) {k : Nat} (x : A.H k) : lefschetzPow A L m (A.neg x) = A.neg (lefschetzPow A L m x) := by
  apply a_neg_eq; rw [← lp_add, a_add_neg, lp_zero]

theorem heq_cup {j j' : Nat} (e : j = j') (x : A.H j) (y : A.H j') (h : HEq x y) {q : Nat} (z : A.H q) :
    HEq (A.cup x z) (A.cup y z) := by
  subst e; cases h; rfl

theorem lp_shift (a_deg : Nat) (a : A.H a_deg) : ∀ m,
    HEq (lefschetzPow A L m (A.cup a L)) (lefschetzPow A L (m + 1) a) := by
  intro m
  induction m with
  | zero =>
    show HEq (A.cup a L) (cast _ (A.cup (lefschetzPow A L 0 a) L))
    exact (cast_heq _ _).symm
  | succ m ih =>
    show HEq (cast _ (A.cup (lefschetzPow A L m (A.cup a L)) L)) (cast _ (A.cup (lefschetzPow A L (m + 1) a) L))
    apply HEq.trans (cast_heq _ _)
    apply HEq.trans _ (cast_heq _ _).symm
    exact heq_cup A (by omega) _ _ ih L

end LP

theorem shiftN (A : QGradedAlg) (L : A.H 2) (N k : Nat) (hk : k + 2 ≤ N) (a : A.H k) :
    HEq (lefschetzPow A L (N - k - 1) (A.cup a L)) (lefschetzPow A L (N - k) a) := by
  have hm : N - k = (N - k - 1) + 1 := by omega
  have h1 := lp_shift A L k a (N - k - 1)
  apply HEq.trans h1
  rw [← hm]

theorem prim_iff (A : QGradedAlg) (L : A.H 2) (N k : Nat) (hk : k + 2 ≤ N) (b : A.H (k + 2)) :
    IsPrimitive A N L (k + 2) b ↔ lefschetzPow A L (N - k - 1) b = A.zero (k + 2 + 2 * (N - k - 1)) := by
  unfold IsPrimitive
  have e : N - (k + 2) + 1 = N - k - 1 := by omega
  rw [e]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hk, h⟩

theorem part1a (A : QGradedAlg) (N : Nat) (L : A.H 2) (hHL : SatisfiesHardLefschetz A N L) :
    ∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
        ∃ b : A.H (k + 2), ∃ a : A.H k,
          IsPrimitive A N L (k + 2) b ∧
          x = A.add b (A.cup a L) ∧
          ∀ b' : A.H (k + 2), ∀ a' : A.H k,
            IsPrimitive A N L (k + 2) b' →
            x = A.add b' (A.cup a' L) →
            b' = b ∧ a' = a := by
  intro k hk x
  obtain ⟨hinj, hsurj⟩ := hHL k (by omega)
  let m := N - k - 1
  have e1 : k + 2 + 2 * m = k + 2 * (N - k) := by omega
  obtain ⟨a, ha⟩ := hsurj (cast (congrArg A.H e1) (lefschetzPow A L m x))
  have key : ∀ a' : A.H k, HEq (lefschetzPow A L (N - k) a') (lefschetzPow A L m x) →
      lefschetzPow A L m (A.cup a' L) = lefschetzPow A L m x := by
    intro a' h
    exact eq_of_heq ((shiftN A L N k hk a').trans h)
  have hax : lefschetzPow A L m (A.cup a L) = lefschetzPow A L m x :=
    key a (by rw [ha]; exact cast_heq _ _)
  refine ⟨A.add x (A.neg (A.cup a L)), a, ?_, ?_, ?_⟩
  · rw [prim_iff A L N k hk]
    show lefschetzPow A L m _ = _
    rw [lp_add, lp_neg, hax, a_add_neg]
  · rw [A.add_assoc, A.add_left_neg, a_add_zero]
  · intro b' a' hb' hx
    rw [prim_iff A L N k hk] at hb'
    have h1 : lefschetzPow A L m x = lefschetzPow A L m (A.cup a' L) := by
      rw [hx, lp_add]
      show A.add (lefschetzPow A L m b') _ = _
      rw [hb', A.zero_add]
    have haa : a' = a := by
      apply hinj
      have h2 : HEq (lefschetzPow A L (N - k) a') (lefschetzPow A L m x) := by
        rw [h1]; exact (shiftN A L N k hk a').symm
      have h3 : HEq (lefschetzPow A L (N - k) a) (lefschetzPow A L m x) := by
        rw [ha]; exact cast_heq _ _
      exact eq_of_heq (h2.trans h3.symm)
    subst haa
    refine ⟨?_, rfl⟩
    rw [hx, A.add_assoc, a_add_neg, a_add_zero]

theorem cup_zero_left (A : QGradedAlg) (p q : Nat) (z : A.H q) : A.cup (A.zero p) z = A.zero (p + q) := by
  have h := A.cup_add_left (A.zero p) (A.zero p) z
  rw [A.zero_add] at h
  have h2 : A.add (A.cup (A.zero p) z) (A.zero (p + q)) = A.add (A.cup (A.zero p) z) (A.cup (A.zero p) z) := by
    rw [a_add_zero]; exact h
  exact (a_cancel A _ _ _ _ h2).symm

theorem heq_zero (A : QGradedAlg) {i i' : Nat} (e : i = i') : HEq (A.zero i) (A.zero i') := by
  subst e; rfl

theorem part1b (A : QGradedAlg) (N : Nat) (L : A.H 2) (hHL : SatisfiesHardLefschetz A N L) :
    ∀ (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
         (iPull : ∀ k, A.H k → Y_H k)
         (iPush : ∀ k, Y_H k → A.H (k + 2))
         (jPull : ∀ k, A.H k → U_H k),
        (∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k) →
        (∀ k (x : A.H (k + 2)), jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x) →
        (∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L) →
        (∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) →
        ∀ k, k ≤ N → ∀ b : A.H k,
          IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k := by
  intro Y_H U_H zeroU iPull iPush jPull h1 h2 h3 h4 k hk b hb hj
  by_cases hk2 : k < 2
  · exact h1 k hk2 b hj
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨y, hy⟩ := (h2 j b).1 hj
  obtain ⟨a, ha⟩ := h4 j hk y
  have hba : b = A.cup a L := by rw [← hy, ← ha, h3]
  rw [prim_iff A L N j hk] at hb
  obtain ⟨hinj, _⟩ := hHL j (by omega)
  have hz : lefschetzPow A L (N - j) a = lefschetzPow A L (N - j) (A.zero j) := by
    rw [lp_zero]
    have := shiftN A L N j hk a
    rw [← hba, hb] at this
    exact eq_of_heq (this.symm.trans (heq_zero A (by omega)))
  have := hinj _ _ hz
  rw [hba, this, cup_zero_left]

theorem p2a : ∀ x : Fin 6 → Rat, onQ4 x → ∃ i : Fin 6, q4Grad x i ≠ 0 := by
  intro x ⟨⟨i, hi⟩, _⟩
  match i with
  | ⟨0, _⟩ => exact ⟨⟨5, by decide⟩, hi⟩
  | ⟨1, _⟩ => exact ⟨⟨4, by decide⟩, hi⟩
  | ⟨2, _⟩ => exact ⟨⟨3, by decide⟩, hi⟩
  | ⟨3, _⟩ => exact ⟨⟨2, by decide⟩, hi⟩
  | ⟨4, _⟩ => exact ⟨⟨1, by decide⟩, hi⟩
  | ⟨5, _⟩ => exact ⟨⟨0, by decide⟩, hi⟩

theorem p2b : onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0 := by
  refine ⟨⟨⟨⟨⟨0, by decide⟩, show (1 : Rat) ≠ 0 by decide⟩, show (1 : Rat) * 0 + 0 * 0 + 0 * 0 = 0 by grind⟩, rfl⟩, ?_⟩
  intro i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

theorem fin6_ext (x y : Fin 6 → Rat) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

theorem p2d : (∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧ uToAffine (affineToU u) = u) ∧
      (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x) := by
  refine ⟨fun u => ⟨⟨⟨⟨⟨5, by decide⟩, show (1 : Rat) ≠ 0 by decide⟩, ?_⟩, show (1 : Rat) ≠ 0 by decide⟩, rfl, ?_⟩, ?_⟩
  · show -(u 0 * u 3 + u 1 * u 2) * 1 + u 0 * u 3 + u 1 * u 2 = 0
    grind
  · funext i
    match i with
    | ⟨0, _⟩ => show u 0 * (1 : Rat)⁻¹ = u 0; grind
    | ⟨1, _⟩ => show u 1 * (1 : Rat)⁻¹ = u 1; grind
    | ⟨2, _⟩ => show u 2 * (1 : Rat)⁻¹ = u 2; grind
    | ⟨3, _⟩ => show u 3 * (1 : Rat)⁻¹ = u 3; grind
  · intro x ⟨⟨_, hq⟩, _⟩ h5
    have hq' : x 0 * x 5 + x 1 * x 4 + x 2 * x 3 = 0 := hq
    apply fin6_ext
    · show -(x 1 * (x 5)⁻¹ * (x 4 * (x 5)⁻¹) + x 2 * (x 5)⁻¹ * (x 3 * (x 5)⁻¹)) = x 0
      rw [h5] at hq' ⊢; grind
    · show x 1 * (x 5)⁻¹ = x 1; rw [h5]; grind
    · show x 2 * (x 5)⁻¹ = x 2; rw [h5]; grind
    · show x 3 * (x 5)⁻¹ = x 3; rw [h5]; grind
    · show x 4 * (x 5)⁻¹ = x 4; rw [h5]; grind
    · show (1 : Rat) = x 5; rw [h5]

theorem all_zero_absurd (x : Fin 6 → Rat) (h : ∃ i : Fin 6, x i ≠ 0)
    (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) (h4 : x 4 = 0) (h5 : x 5 = 0) : False := by
  obtain ⟨i, hi⟩ := h
  match i with
  | ⟨0, _⟩ => exact hi h0
  | ⟨1, _⟩ => exact hi h1
  | ⟨2, _⟩ => exact hi h2
  | ⟨3, _⟩ => exact hi h3
  | ⟨4, _⟩ => exact hi h4
  | ⟨5, _⟩ => exact hi h5

theorem p2e : (∀ x, onP1 x → onY x) ∧
      (∀ x, onP2 x → onY x) ∧
      (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
      (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
      (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
      (∀ x, ¬ (onP2 x ∧ onP1Dual x)) := by
  refine ⟨fun x h => ⟨h.1, h.2.2.2⟩, fun x h => ⟨h.1, h.2.2.2⟩, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨hq, h1, h2, h5⟩, ⟨_, h0, _, h4⟩⟩
    refine ⟨x 3, fun e => all_zero_absurd x hq.1 h0 h1 h2 e h4 h5, ?_⟩
    apply fin6_ext
    · show x 0 = (if (0 : Nat) = 3 then x 3 else 0); simp; exact h0
    · show x 1 = (if (1 : Nat) = 3 then x 3 else 0); simp; exact h1
    · show x 2 = (if (2 : Nat) = 3 then x 3 else 0); simp; exact h2
    · show x 3 = (if (3 : Nat) = 3 then x 3 else 0); simp
    · show x 4 = (if (4 : Nat) = 3 then x 3 else 0); simp; exact h4
    · show x 5 = (if (5 : Nat) = 3 then x 3 else 0); simp; exact h5
  · rintro ⟨t, ht, rfl⟩
    have hq : onQ4 (fun i : Fin 6 => if i.val = 3 then t else 0) :=
      ⟨⟨⟨3, by decide⟩, by simpa using ht⟩, by show (0 : Rat) * 0 + 0 * 0 + 0 * t = 0; grind⟩
    exact ⟨⟨hq, rfl, rfl, rfl⟩, ⟨hq, rfl, rfl, rfl⟩⟩
  · rintro ⟨⟨hq, h1, h3, h5⟩, ⟨_, h0, _, h4⟩⟩
    refine ⟨x 2, fun e => all_zero_absurd x hq.1 h0 h1 e h3 h4 h5, ?_⟩
    apply fin6_ext
    · show x 0 = (if (0 : Nat) = 2 then x 2 else 0); simp; exact h0
    · show x 1 = (if (1 : Nat) = 2 then x 2 else 0); simp; exact h1
    · show x 2 = (if (2 : Nat) = 2 then x 2 else 0); simp
    · show x 3 = (if (3 : Nat) = 2 then x 2 else 0); simp; exact h3
    · show x 4 = (if (4 : Nat) = 2 then x 2 else 0); simp; exact h4
    · show x 5 = (if (5 : Nat) = 2 then x 2 else 0); simp; exact h5
  · rintro ⟨t, ht, rfl⟩
    have hq : onQ4 (fun i : Fin 6 => if i.val = 2 then t else 0) :=
      ⟨⟨⟨2, by decide⟩, by simpa using ht⟩, by show (0 : Rat) * 0 + 0 * 0 + t * 0 = 0; grind⟩
    exact ⟨⟨hq, rfl, rfl, rfl⟩, ⟨hq, rfl, rfl, rfl⟩⟩
  · rintro x ⟨⟨hq, h1, h2, h5⟩, ⟨_, h0, h3, h4⟩⟩
    exact all_zero_absurd x hq.1 h0 h1 h2 h3 h4 h5
  · rintro x ⟨⟨hq, h1, h3, h5⟩, ⟨_, h0, h2, h4⟩⟩
    exact all_zero_absurd x hq.1 h0 h1 h2 h3 h4 h5

structure W6 where
  c0 : Rat
  c2 : Rat
  c4a : Rat
  c4b : Rat
  c6 : Rat
  c8 : Rat

def w0 : W6 := ⟨0, 0, 0, 0, 0, 0⟩
def w1 : W6 := ⟨1, 0, 0, 0, 0, 0⟩
def wadd (w v : W6) : W6 := ⟨w.c0 + v.c0, w.c2 + v.c2, w.c4a + v.c4a, w.c4b + v.c4b, w.c6 + v.c6, w.c8 + v.c8⟩
def wsmul (c : Rat) (w : W6) : W6 := ⟨c * w.c0, c * w.c2, c * w.c4a, c * w.c4b, c * w.c6, c * w.c8⟩
def wmul (w v : W6) : W6 :=
  ⟨w.c0 * v.c0,
   w.c0 * v.c2 + w.c2 * v.c0,
   w.c0 * v.c4a + w.c4a * v.c0 + w.c2 * v.c2,
   w.c0 * v.c4b + w.c4b * v.c0 + w.c2 * v.c2,
   w.c0 * v.c6 + w.c6 * v.c0 + w.c2 * (v.c4a + v.c4b) + (w.c4a + w.c4b) * v.c2,
   w.c0 * v.c8 + w.c8 * v.c0 + w.c2 * v.c6 + w.c6 * v.c2 + w.c4a * v.c4a + w.c4b * v.c4b⟩

theorem w_ext (w v : W6) (h0 : w.c0 = v.c0) (h2 : w.c2 = v.c2) (h4a : w.c4a = v.c4a) (h4b : w.c4b = v.c4b)
    (h6 : w.c6 = v.c6) (h8 : w.c8 = v.c8) : w = v := by
  cases w; cases v; simp_all

theorem wmul_assoc (a b c : W6) : wmul (wmul a b) c = wmul a (wmul b c) := by
  apply w_ext <;> simp only [wmul] <;> grind

theorem wmul_add_left (a b c : W6) : wmul (wadd a b) c = wadd (wmul a c) (wmul b c) := by
  apply w_ext <;> simp only [wmul, wadd] <;> grind

theorem wmul_add_right (a b c : W6) : wmul a (wadd b c) = wadd (wmul a b) (wmul a c) := by
  apply w_ext <;> simp only [wmul, wadd] <;> grind

theorem wmul_smul_left (r : Rat) (a b : W6) : wmul (wsmul r a) b = wsmul r (wmul a b) := by
  apply w_ext <;> simp only [wmul, wsmul] <;> grind

theorem wmul_smul_right (r : Rat) (a b : W6) : wmul a (wsmul r b) = wsmul r (wmul a b) := by
  apply w_ext <;> simp only [wmul, wsmul] <;> grind

theorem wmul_one_left (a : W6) : wmul w1 a = a := by
  apply w_ext <;> simp only [wmul, w1] <;> grind

theorem wmul_one_right (a : W6) : wmul a w1 = a := by
  apply w_ext <;> simp only [wmul, w1] <;> grind

theorem wmul_zero_left (a : W6) : wmul w0 a = w0 := by
  apply w_ext <;> simp only [wmul, w0] <;> grind

theorem wmul_zero_right (a : W6) : wmul a w0 = w0 := by
  apply w_ext <;> simp only [wmul, w0] <;> grind

def encH : (k : Nat) → q4CohomType k → W6
  | 0, x => ⟨x, 0, 0, 0, 0, 0⟩
  | 1, _ => w0
  | 2, x => ⟨0, x, 0, 0, 0, 0⟩
  | 3, _ => w0
  | 4, x => ⟨0, 0, x.1, x.2, 0, 0⟩
  | 5, _ => w0
  | 6, x => ⟨0, 0, 0, 0, x, 0⟩
  | 7, _ => w0
  | 8, x => ⟨0, 0, 0, 0, 0, x⟩
  | _ + 9, _ => w0

def decH : (k : Nat) → W6 → q4CohomType k
  | 0, w => w.c0
  | 1, _ => ()
  | 2, w => w.c2
  | 3, _ => ()
  | 4, w => (w.c4a, w.c4b)
  | 5, _ => ()
  | 6, w => w.c6
  | 7, _ => ()
  | 8, w => w.c8
  | _ + 9, _ => ()

theorem dec_enc : ∀ (k : Nat) (x : q4CohomType k), decH k (encH k x) = x
  | 0, _ => rfl
  | 1, () => rfl
  | 2, _ => rfl
  | 3, () => rfl
  | 4, (_, _) => rfl
  | 5, () => rfl
  | 6, _ => rfl
  | 7, () => rfl
  | 8, _ => rfl
  | _ + 9, () => rfl

theorem enc_dec_zero : ∀ k : Nat, encH k (decH k w0) = w0
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | _ + 9 => rfl

theorem dec_add : ∀ (k : Nat) (w v : W6), decH k (wadd w v) = decH k (wadd w v) := fun _ _ _ => rfl

theorem enc_zero_cases (k : Nat) (x : q4CohomType k) (h : encH k x = w0) (q : Nat) (y : q4CohomType q) :
    encH (k + q) (decH (k + q) (wmul (encH k x) (encH q y))) = wmul (encH k x) (encH q y) := by
  rw [h, wmul_zero_left, enc_dec_zero]

theorem enc_zero_cases' (k : Nat) (x : q4CohomType k) (q : Nat) (y : q4CohomType q) (h : encH q y = w0) :
    encH (k + q) (decH (k + q) (wmul (encH k x) (encH q y))) = wmul (encH k x) (encH q y) := by
  rw [h, wmul_zero_right, enc_dec_zero]

theorem hom_mul : ∀ (p q : Nat) (x : q4CohomType p) (y : q4CohomType q),
    encH (p + q) (decH (p + q) (wmul (encH p x) (encH q y))) = wmul (encH p x) (encH q y)
  | 1, q, x, y => enc_zero_cases _ x rfl q y
  | 3, q, x, y => enc_zero_cases _ x rfl q y
  | 5, q, x, y => enc_zero_cases _ x rfl q y
  | 7, q, x, y => enc_zero_cases _ x rfl q y
  | _ + 9, q, x, y => enc_zero_cases _ x rfl q y
  | 0, 1, x, y => enc_zero_cases' 0 x _ y rfl
  | 0, 3, x, y => enc_zero_cases' 0 x _ y rfl
  | 0, 5, x, y => enc_zero_cases' 0 x _ y rfl
  | 0, 7, x, y => enc_zero_cases' 0 x _ y rfl
  | 0, _ + 9, x, y => enc_zero_cases' 0 x _ y rfl
  | 0, 0, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 0, 2, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 0, 4, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 0, 6, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 0, 8, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 2, 1, x, y => enc_zero_cases' 2 x _ y rfl
  | 2, 3, x, y => enc_zero_cases' 2 x _ y rfl
  | 2, 5, x, y => enc_zero_cases' 2 x _ y rfl
  | 2, 7, x, y => enc_zero_cases' 2 x _ y rfl
  | 2, _ + 9, x, y => enc_zero_cases' 2 x _ y rfl
  | 2, 0, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 2, 2, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 2, 4, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 2, 6, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 2, 8, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 4, 1, x, y => enc_zero_cases' 4 x _ y rfl
  | 4, 3, x, y => enc_zero_cases' 4 x _ y rfl
  | 4, 5, x, y => enc_zero_cases' 4 x _ y rfl
  | 4, 7, x, y => enc_zero_cases' 4 x _ y rfl
  | 4, _ + 9, x, y => enc_zero_cases' 4 x _ y rfl
  | 4, 0, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 4, 2, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 4, 4, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 4, 6, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 4, 8, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 6, 1, x, y => enc_zero_cases' 6 x _ y rfl
  | 6, 3, x, y => enc_zero_cases' 6 x _ y rfl
  | 6, 5, x, y => enc_zero_cases' 6 x _ y rfl
  | 6, 7, x, y => enc_zero_cases' 6 x _ y rfl
  | 6, _ + 9, x, y => enc_zero_cases' 6 x _ y rfl
  | 6, 0, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 6, 2, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 6, 4, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 6, 6, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 6, 8, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 8, 1, x, y => enc_zero_cases' 8 x _ y rfl
  | 8, 3, x, y => enc_zero_cases' 8 x _ y rfl
  | 8, 5, x, y => enc_zero_cases' 8 x _ y rfl
  | 8, 7, x, y => enc_zero_cases' 8 x _ y rfl
  | 8, _ + 9, x, y => enc_zero_cases' 8 x _ y rfl
  | 8, 0, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 8, 2, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 8, 4, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 8, 6, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind
  | 8, 8, x, y => by apply w_ext <;> simp [encH, decH, wmul, w0] <;> grind

theorem wadd_zero_left (w : W6) : wadd w0 w = w := by apply w_ext <;> simp only [wadd, w0] <;> grind
theorem wadd_comm (w v : W6) : wadd w v = wadd v w := by apply w_ext <;> simp only [wadd] <;> grind
theorem wadd_assoc (a b c : W6) : wadd (wadd a b) c = wadd a (wadd b c) := by apply w_ext <;> simp only [wadd] <;> grind
theorem wsmul_zero (c : Rat) : wsmul c w0 = w0 := by apply w_ext <;> simp only [wsmul, w0] <;> grind
theorem wneg_add (w : W6) : wadd (wsmul (-1) w) w = w0 := by apply w_ext <;> simp only [wadd, wsmul, w0] <;> grind
theorem wsmul_add (c : Rat) (a b : W6) : wsmul c (wadd a b) = wadd (wsmul c a) (wsmul c b) := by
  apply w_ext <;> simp only [wadd, wsmul] <;> grind
theorem wadd_smul (c d : Rat) (a : W6) : wsmul (c + d) a = wadd (wsmul c a) (wsmul d a) := by
  apply w_ext <;> simp only [wadd, wsmul] <;> grind
theorem wsmul_mul (c d : Rat) (a : W6) : wsmul (c * d) a = wsmul c (wsmul d a) := by
  apply w_ext <;> simp only [wsmul] <;> grind
theorem wone_smul (a : W6) : wsmul 1 a = a := by apply w_ext <;> simp only [wsmul] <;> grind

theorem ed_add : ∀ (k : Nat) (x y : q4CohomType k), encH k (decH k (wadd (encH k x) (encH k y))) = wadd (encH k x) (encH k y)
  | 0, x, y => by apply w_ext <;> simp [encH, decH, wadd] <;> grind
  | 1, x, y => by show encH _ (decH _ (wadd w0 w0)) = wadd w0 w0; rw [wadd_zero_left, enc_dec_zero]
  | 2, x, y => by apply w_ext <;> simp [encH, decH, wadd] <;> grind
  | 3, x, y => by show encH _ (decH _ (wadd w0 w0)) = wadd w0 w0; rw [wadd_zero_left, enc_dec_zero]
  | 4, x, y => by apply w_ext <;> simp [encH, decH, wadd] <;> grind
  | 5, x, y => by show encH _ (decH _ (wadd w0 w0)) = wadd w0 w0; rw [wadd_zero_left, enc_dec_zero]
  | 6, x, y => by apply w_ext <;> simp [encH, decH, wadd] <;> grind
  | 7, x, y => by show encH _ (decH _ (wadd w0 w0)) = wadd w0 w0; rw [wadd_zero_left, enc_dec_zero]
  | 8, x, y => by apply w_ext <;> simp [encH, decH, wadd] <;> grind
  | _ + 9, x, y => by show encH _ (decH _ (wadd w0 w0)) = wadd w0 w0; rw [wadd_zero_left, enc_dec_zero]

theorem ed_smul : ∀ (k : Nat) (c : Rat) (x : q4CohomType k), encH k (decH k (wsmul c (encH k x))) = wsmul c (encH k x)
  | 0, c, x => by apply w_ext <;> simp [encH, decH, wsmul] <;> grind
  | 1, c, x => by show encH _ (decH _ (wsmul c w0)) = wsmul c w0; rw [wsmul_zero, enc_dec_zero]
  | 2, c, x => by apply w_ext <;> simp [encH, decH, wsmul] <;> grind
  | 3, c, x => by show encH _ (decH _ (wsmul c w0)) = wsmul c w0; rw [wsmul_zero, enc_dec_zero]
  | 4, c, x => by apply w_ext <;> simp [encH, decH, wsmul] <;> grind
  | 5, c, x => by show encH _ (decH _ (wsmul c w0)) = wsmul c w0; rw [wsmul_zero, enc_dec_zero]
  | 6, c, x => by apply w_ext <;> simp [encH, decH, wsmul] <;> grind
  | 7, c, x => by show encH _ (decH _ (wsmul c w0)) = wsmul c w0; rw [wsmul_zero, enc_dec_zero]
  | 8, c, x => by apply w_ext <;> simp [encH, decH, wsmul] <;> grind
  | _ + 9, c, x => by show encH _ (decH _ (wsmul c w0)) = wsmul c w0; rw [wsmul_zero, enc_dec_zero]

theorem cast_dec {i i' : Nat} (e : i = i') (w : W6) : cast (congrArg q4CohomType e) (decH i w) = decH i' w := by
  subst e; rfl

abbrev q4Alg : QGradedAlg where
  H := q4CohomType
  zero := fun k => decH k w0
  add := fun {k} x y => decH k (wadd (encH k x) (encH k y))
  neg := fun {k} x => decH k (wsmul (-1) (encH k x))
  smul := fun {k} c x => decH k (wsmul c (encH k x))
  one := (1 : Rat)
  cup := fun {p q} x y => decH (p + q) (wmul (encH p x) (encH q y))
  add_assoc := fun {k} x y z => by
    show decH k (wadd (encH k (decH k (wadd (encH k x) (encH k y)))) (encH k z))
      = decH k (wadd (encH k x) (encH k (decH k (wadd (encH k y) (encH k z)))))
    rw [ed_add, ed_add, wadd_assoc]
  zero_add := fun {k} x => by
    show decH k (wadd (encH k (decH k w0)) (encH k x)) = x
    rw [enc_dec_zero, wadd_zero_left, dec_enc]
  add_comm := fun {k} x y => by
    show decH k (wadd (encH k x) (encH k y)) = decH k (wadd (encH k y) (encH k x))
    rw [wadd_comm]
  add_left_neg := fun {k} x => by
    show decH k (wadd (encH k (decH k (wsmul (-1) (encH k x)))) (encH k x)) = decH k w0
    rw [ed_smul, wneg_add]
  smul_add := fun {k} c x y => by
    show decH k (wsmul c (encH k (decH k (wadd (encH k x) (encH k y)))))
      = decH k (wadd (encH k (decH k (wsmul c (encH k x)))) (encH k (decH k (wsmul c (encH k y)))))
    rw [ed_add, ed_smul, ed_smul, wsmul_add]
  add_smul := fun {k} c d x => by
    show decH k (wsmul (c + d) (encH k x))
      = decH k (wadd (encH k (decH k (wsmul c (encH k x)))) (encH k (decH k (wsmul d (encH k x)))))
    rw [ed_smul, ed_smul, wadd_smul]
  smul_mul := fun {k} c d x => by
    show decH k (wsmul (c * d) (encH k x)) = decH k (wsmul c (encH k (decH k (wsmul d (encH k x)))))
    rw [ed_smul, wsmul_mul]
  one_smul := fun {k} x => by
    show decH k (wsmul 1 (encH k x)) = x
    rw [wone_smul, dec_enc]
  cup_add_left := fun {p q} x y z => by
    show decH (p + q) (wmul (encH p (decH p (wadd (encH p x) (encH p y)))) (encH q z))
      = decH (p + q) (wadd (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q z))))
          (encH (p + q) (decH (p + q) (wmul (encH p y) (encH q z)))))
    rw [ed_add, hom_mul, hom_mul, wmul_add_left]
  cup_add_right := fun {p q} x y z => by
    show decH (p + q) (wmul (encH p x) (encH q (decH q (wadd (encH q y) (encH q z)))))
      = decH (p + q) (wadd (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q y))))
          (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q z)))))
    rw [ed_add, hom_mul, hom_mul, wmul_add_right]
  cup_smul_left := fun {p q} c x y => by
    show decH (p + q) (wmul (encH p (decH p (wsmul c (encH p x)))) (encH q y))
      = decH (p + q) (wsmul c (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q y)))))
    rw [ed_smul, hom_mul, wmul_smul_left]
  cup_smul_right := fun {p q} c x y => by
    show decH (p + q) (wmul (encH p x) (encH q (decH q (wsmul c (encH q y)))))
      = decH (p + q) (wsmul c (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q y)))))
    rw [ed_smul, hom_mul, wmul_smul_right]
  cup_one_left := fun {q} x => by
    show cast _ (decH (0 + q) (wmul (encH 0 (1 : Rat)) (encH q x))) = x
    rw [cast_dec (Nat.zero_add q), show encH 0 (1 : Rat) = w1 from rfl, wmul_one_left, dec_enc]
  cup_one_right := fun {p} x => by
    show decH (p + 0) (wmul (encH p x) (encH 0 (1 : Rat))) = x
    rw [show encH 0 (1 : Rat) = w1 from rfl, wmul_one_right]; exact dec_enc p x
  cup_assoc := fun {p q r} x y z => by
    show cast _ (decH (p + q + r) (wmul (encH (p + q) (decH (p + q) (wmul (encH p x) (encH q y)))) (encH r z)))
      = decH (p + (q + r)) (wmul (encH p x) (encH (q + r) (decH (q + r) (wmul (encH q y) (encH r z)))))
    rw [cast_dec (Nat.add_assoc p q r), hom_mul, hom_mul, wmul_assoc]

def Lw : W6 := ⟨0, 1, 0, 0, 0, 0⟩
def lw : Nat → W6
  | 0 => w1
  | m + 1 => wmul (lw m) Lw

theorem lw5 : ∀ m, lw (m + 5) = w0 := by
  intro m
  induction m with
  | zero => apply w_ext <;> simp [lw, wmul, Lw, w1, w0] <;> grind
  | succ m ih => show wmul (lw (m + 5)) Lw = w0; rw [ih, wmul_zero_left]

theorem lw_hom : ∀ m, encH (2 * m) (decH (2 * m) (lw m)) = lw m
  | 0 => by apply w_ext <;> simp [lw, encH, decH, w1]
  | 1 => by apply w_ext <;> simp [lw, encH, decH, wmul, Lw, w1] <;> grind
  | 2 => by apply w_ext <;> simp [lw, encH, decH, wmul, Lw, w1] <;> grind
  | 3 => by apply w_ext <;> simp [lw, encH, decH, wmul, Lw, w1] <;> grind
  | 4 => by apply w_ext <;> simp [lw, encH, decH, wmul, Lw, w1] <;> grind
  | m + 5 => by rw [lw5, enc_dec_zero]

def Lq : q4Alg.H 2 := (1 : Rat)

theorem lp_formula : ∀ (m : Nat) {k : Nat} (x : q4Alg.H k),
    lefschetzPow q4Alg Lq m x = decH (k + 2 * m) (wmul (encH k x) (lw m)) := by
  intro m
  induction m with
  | zero => intro k x; show x = decH k (wmul (encH k x) w1); rw [wmul_one_right, dec_enc]
  | succ m ih =>
    intro k x
    show cast _ (q4Alg.cup (lefschetzPow q4Alg Lq m x) Lq) = _
    rw [ih]
    show cast _ (decH (k + 2 * m + 2) (wmul (encH (k + 2 * m) (decH (k + 2 * m) (wmul (encH k x) (lw m)))) Lw)) = _
    have hh : wmul (encH k x) (lw m) = wmul (encH k x) (encH (2 * m) (decH (2 * m) (lw m))) := by rw [lw_hom]
    rw [hh, hom_mul, ← hh, wmul_assoc, cast_dec (by omega)]
    rfl

theorem cast_decA {i i' : Nat} (e : i = i') (w : W6) : cast (congrArg q4Alg.H e) (decH i w) = decH i' w := by
  subst e; rfl

theorem hl0 : (∀ x y : q4Alg.H 0, lefschetzPow q4Alg Lq 4 x = lefschetzPow q4Alg Lq 4 y → x = y) ∧
    ∀ z : q4Alg.H 8, ∃ x : q4Alg.H 0, lefschetzPow q4Alg Lq 4 x = z := by
  refine ⟨fun x y h => ?_, fun z => ⟨(show Rat from z) * (1 / 2 : Rat), ?_⟩⟩
  · rw [lp_formula, lp_formula] at h
    have h' : (wmul (encH 0 x) (lw 4)).c8 = (wmul (encH 0 y) (lw 4)).c8 := h
    simp [wmul, encH, lw, Lw, w1] at h'
    show (show Rat from x) = (show Rat from y)
    grind
  · refine (lp_formula 4 _).trans ?_
    show (wmul (encH 0 ((show Rat from z) * (1 / 2 : Rat))) (lw 4)).c8 = (show Rat from z)
    simp [wmul, encH, lw, Lw, w1]
    grind

theorem hl2 : (∀ x y : q4Alg.H 2, lefschetzPow q4Alg Lq 2 x = lefschetzPow q4Alg Lq 2 y → x = y) ∧
    ∀ z : q4Alg.H 6, ∃ x : q4Alg.H 2, lefschetzPow q4Alg Lq 2 x = z := by
  refine ⟨fun x y h => ?_, fun z => ⟨(show Rat from z) * (1 / 2 : Rat), ?_⟩⟩
  · rw [lp_formula, lp_formula] at h
    have h' : (wmul (encH 2 x) (lw 2)).c6 = (wmul (encH 2 y) (lw 2)).c6 := h
    simp [wmul, encH, lw, Lw, w1] at h'
    show (show Rat from x) = (show Rat from y)
    grind
  · refine (lp_formula 2 _).trans ?_
    show (wmul (encH 2 ((show Rat from z) * (1 / 2 : Rat))) (lw 2)).c6 = (show Rat from z)
    simp [wmul, encH, lw, Lw, w1]
    grind

theorem q4_HL : SatisfiesHardLefschetz q4Alg 4 Lq := by
  intro k hk
  match k, hk with
  | 0, _ => exact hl0
  | 1, _ => exact ⟨fun x y _ => rfl, fun z => ⟨(), rfl⟩⟩
  | 2, _ => exact hl2
  | 3, _ => exact ⟨fun x y _ => rfl, fun z => ⟨(), rfl⟩⟩
  | 4, _ => exact ⟨fun x y h => h, fun z => ⟨z, rfl⟩⟩

theorem q4_PD : SatisfiesPoincareDuality q4Alg 4 := by
  refine ⟨fun k hk x => ?_, fun x => (x : Rat), fun x y => rfl, fun c x => rfl, fun k hk x hx => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 9 := ⟨k - 9, by omega⟩
    rfl
  · have hx' : ∀ y : q4Alg.H (2 * 4 - k), (wmul (encH k x) (encH (2 * 4 - k) y)).c8 = 0 := by
      intro y
      have := hx y
      have e : cast (congrArg q4Alg.H (show k + (2 * 4 - k) = 2 * 4 by omega)) (q4Alg.cup x y)
          = decH (2 * 4) (wmul (encH k x) (encH (2 * 4 - k) y)) := cast_decA (by omega) _
      rw [e] at this
      exact this
    match k, hk, x, hx' with
    | 0, _, x, hx' =>
      have := hx' (1 : Rat)
      simp [wmul, encH] at this
      show (show Rat from x) = (0 : Rat); grind
    | 1, _, (), _ => rfl
    | 2, _, x, hx' =>
      have := hx' (1 : Rat)
      simp [wmul, encH] at this
      show (show Rat from x) = (0 : Rat); grind
    | 3, _, (), _ => rfl
    | 4, _, (a, b), hx' =>
      have h1 := hx' ((1 : Rat), (0 : Rat))
      have h2 := hx' ((0 : Rat), (1 : Rat))
      simp [wmul, encH] at h1 h2
      show ((a, b) : Rat × Rat) = (decH 4 w0 : Rat × Rat)
      simp [decH, w0]
      exact ⟨by grind, by grind⟩
    | 5, _, (), _ => rfl
    | 6, _, x, hx' =>
      have := hx' (1 : Rat)
      simp [wmul, encH] at this
      show (show Rat from x) = (0 : Rat); grind
    | 7, _, (), _ => rfl
    | 8, _, x, hx' =>
      have := hx' (1 : Rat)
      simp [wmul, encH] at this
      show (show Rat from x) = (0 : Rat); grind

theorem p2f : ∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
        A.H = q4CohomType ∧
        pt ≠ A.zero 8 ∧
        A.cup L L = A.add P1 P2 ∧
        A.cup P1 P1 = pt ∧
        A.cup P2 P2 = pt ∧
        A.cup P1 P2 = A.zero 8 ∧
        A.cup P1 L = ell ∧
        A.cup P2 L = ell ∧
        A.cup ell L = pt ∧
        SatisfiesHardLefschetz A 4 L ∧
        SatisfiesPoincareDuality A 4 ∧
        ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
          iPush4 (1, 0) = P1 ∧
          iPush4 (0, 1) = P2 ∧
          (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
          let b := A.add P1 (A.neg P2)
          b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = () := by
  refine ⟨q4Alg, Lq, (show Rat × Rat from ((1 : Rat), (0 : Rat))), (show Rat × Rat from ((0 : Rat), (1 : Rat))),
    (show Rat from (1 : Rat)), (show Rat from (1 : Rat)), rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, q4_HL, q4_PD,
    fun p => (show Rat × Rat from p), fun _ => (), rfl, rfl, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩, ?_⟩
  · show (1 : Rat) ≠ (decH 8 w0 : Rat)
    simp [decH, w0]
  · show (decH 4 (wmul (encH 2 (1 : Rat)) (encH 2 (1 : Rat))) : Rat × Rat)
      = decH 4 (wadd (encH 4 ((1 : Rat), (0 : Rat))) (encH 4 ((0 : Rat), (1 : Rat))))
    simp [decH, encH, wmul, wadd]
    apply Prod.ext <;> grind
  · show (show Rat from decH 8 (wmul (encH 4 ((1 : Rat), (0 : Rat))) (encH 4 ((1 : Rat), (0 : Rat))))) = (1 : Rat)
    simp [decH, encH, wmul]; grind
  · show (show Rat from decH 8 (wmul (encH 4 ((0 : Rat), (1 : Rat))) (encH 4 ((0 : Rat), (1 : Rat))))) = (1 : Rat)
    simp [decH, encH, wmul]; grind
  · show (show Rat from decH 8 (wmul (encH 4 ((1 : Rat), (0 : Rat))) (encH 4 ((0 : Rat), (1 : Rat))))) = (show Rat from decH 8 w0)
    simp [decH, encH, wmul, w0]; grind
  · show (show Rat from decH 6 (wmul (encH 4 ((1 : Rat), (0 : Rat))) (encH 2 (1 : Rat)))) = (1 : Rat)
    simp [decH, encH, wmul]; grind
  · show (show Rat from decH 6 (wmul (encH 4 ((0 : Rat), (1 : Rat))) (encH 2 (1 : Rat)))) = (1 : Rat)
    simp [decH, encH, wmul]; grind
  · show (show Rat from decH 8 (wmul (encH 6 (1 : Rat)) (encH 2 (1 : Rat)))) = (1 : Rat)
    simp [decH, encH, wmul]; grind
  · refine ⟨?_, ⟨Nat.le_refl 4, ?_⟩, rfl⟩
    · show (decH 4 (wadd (encH 4 ((1 : Rat), (0 : Rat))) (encH 4 (decH 4 (wsmul (-1) (encH 4 ((0 : Rat), (1 : Rat)))))))
        : Rat × Rat) ≠ decH 4 w0
      intro h
      have := congrArg Prod.fst h
      simp [decH, encH, wadd, wsmul, w0] at this
      grind
    · show lefschetzPow q4Alg Lq 1 _ = q4Alg.zero 6
      refine (lp_formula 1 _).trans ?_
      show (show Rat from decH 6 (wmul (encH 4 (decH 4 (wadd (encH 4 ((1 : Rat), (0 : Rat)))
          (encH 4 (decH 4 (wsmul (-1) (encH 4 ((0 : Rat), (1 : Rat))))))))) (lw 1))) = (show Rat from decH 6 w0)
      simp [decH, encH, wadd, wsmul, wmul, lw, Lw, w1, w0]; grind

structure M5 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def madd (m n : M5) : M5 := ⟨m.a + n.a, m.b + n.b, m.c + n.c, m.d + n.d, m.e + n.e⟩

def mlt (m n : M5) : Prop :=
  m.a < n.a ∨ (m.a = n.a ∧ (m.b < n.b ∨ (m.b = n.b ∧ (m.c < n.c ∨ (m.c = n.c ∧
    (m.d < n.d ∨ (m.d = n.d ∧ m.e < n.e)))))))

theorem m_ext (m n : M5) (h1 : m.a = n.a) (h2 : m.b = n.b) (h3 : m.c = n.c) (h4 : m.d = n.d) (h5 : m.e = n.e) :
    m = n := by cases m; cases n; simp_all

theorem mlt_tri (m n : M5) : mlt m n ∨ m = n ∨ mlt n m := by
  by_cases h : m.a = n.a ∧ m.b = n.b ∧ m.c = n.c ∧ m.d = n.d ∧ m.e = n.e
  · exact Or.inr (Or.inl (m_ext m n h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  · unfold mlt; omega

theorem mlt_irrefl (m : M5) : ¬ mlt m m := by unfold mlt; omega
theorem mlt_trans (m n k : M5) (h1 : mlt m n) (h2 : mlt n k) : mlt m k := by unfold mlt at *; omega
theorem mlt_add (m n k : M5) (h : mlt m n) : mlt (madd m k) (madd n k) := by unfold mlt madd at *; simp only; omega
theorem mlt_add' (m n k : M5) (h : mlt m n) : mlt (madd k m) (madd k n) := by unfold mlt madd at *; simp only; omega

def mle (m n : M5) : Prop := mlt m n ∨ m = n

theorem mle_add (m n m' n' : M5) (h1 : mle m m') (h2 : mle n n') : mle (madd m n) (madd m' n') := by
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · left; exact mlt_trans _ _ _ (mlt_add _ _ _ h1) (mlt_add' _ _ _ h2)
  · left; exact mlt_add _ _ _ h1
  · left; exact mlt_add' _ _ _ h2
  · right; rfl

/-- Bounded maximum of a nonempty bounded predicate on Nat. -/
theorem nat_max (p : Nat → Prop) (B : Nat) (hne : ∃ n, p n) (hb : ∀ n, p n → n ≤ B) :
    ∃ n, p n ∧ ∀ k, p k → k ≤ n := by
  induction B with
  | zero =>
    obtain ⟨n, hn⟩ := hne
    have := hb n hn
    exact ⟨n, hn, fun k hk => by have := hb k hk; omega⟩
  | succ B ih =>
    by_cases h : p (B + 1)
    · exact ⟨B + 1, h, fun k hk => hb k hk⟩
    · apply ih
      intro n hn
      have := hb n hn
      have : n ≠ B + 1 := fun e => h (e ▸ hn)
      omega

theorem exists_mlt_max (S : M5 → Prop) (B : Nat) (hne : ∃ m, S m)
    (hb : ∀ m, S m → m.a ≤ B ∧ m.b ≤ B ∧ m.c ≤ B ∧ m.d ≤ B ∧ m.e ≤ B) :
    ∃ m, S m ∧ ∀ n, S n → mle n m := by
  obtain ⟨A, ⟨m1, hm1, rfl⟩, hA⟩ := nat_max (fun x => ∃ m, S m ∧ m.a = x) B
    (by obtain ⟨m, hm⟩ := hne; exact ⟨m.a, m, hm, rfl⟩) (fun x ⟨m, hm, e⟩ => e ▸ (hb m hm).1)
  obtain ⟨Bb, ⟨m2, ⟨hm2, ha2⟩, rfl⟩, hB⟩ := nat_max (fun x => ∃ m, (S m ∧ m.a = m1.a) ∧ m.b = x) B
    ⟨m1.b, m1, ⟨hm1, rfl⟩, rfl⟩ (fun x ⟨m, ⟨hm, _⟩, e⟩ => e ▸ (hb m hm).2.1)
  obtain ⟨C, ⟨m3, ⟨hm3, ha3, hb3⟩, rfl⟩, hC⟩ := nat_max (fun x => ∃ m, (S m ∧ m.a = m1.a ∧ m.b = m2.b) ∧ m.c = x) B
    ⟨m2.c, m2, ⟨hm2, ha2, rfl⟩, rfl⟩ (fun x ⟨m, ⟨hm, _⟩, e⟩ => e ▸ (hb m hm).2.2.1)
  obtain ⟨D, ⟨m4, ⟨hm4, ha4, hb4, hc4⟩, rfl⟩, hD⟩ := nat_max
    (fun x => ∃ m, (S m ∧ m.a = m1.a ∧ m.b = m2.b ∧ m.c = m3.c) ∧ m.d = x) B
    ⟨m3.d, m3, ⟨hm3, ha3, hb3, rfl⟩, rfl⟩ (fun x ⟨m, ⟨hm, _⟩, e⟩ => e ▸ (hb m hm).2.2.2.1)
  obtain ⟨E, ⟨m5, ⟨hm5, ha5, hb5, hc5, hd5⟩, rfl⟩, hE⟩ := nat_max
    (fun x => ∃ m, (S m ∧ m.a = m1.a ∧ m.b = m2.b ∧ m.c = m3.c ∧ m.d = m4.d) ∧ m.e = x) B
    ⟨m4.e, m4, ⟨hm4, ha4, hb4, hc4, rfl⟩, rfl⟩ (fun x ⟨m, ⟨hm, _⟩, e⟩ => e ▸ (hb m hm).2.2.2.2)
  refine ⟨m5, hm5, fun n hn => ?_⟩
  have h1 := hA n.a ⟨n, hn, rfl⟩
  by_cases e1 : n.a = m1.a
  · have h2 := hB n.b ⟨n, ⟨hn, e1⟩, rfl⟩
    by_cases e2 : n.b = m2.b
    · have h3 := hC n.c ⟨n, ⟨hn, e1, e2⟩, rfl⟩
      by_cases e3 : n.c = m3.c
      · have h4 := hD n.d ⟨n, ⟨hn, e1, e2, e3⟩, rfl⟩
        by_cases e4 : n.d = m4.d
        · have h5 := hE n.e ⟨n, ⟨hn, e1, e2, e3, e4⟩, rfl⟩
          by_cases e5 : n.e = m5.e
          · right; exact m_ext _ _ (by omega) (by omega) (by omega) (by omega) e5
          · left; unfold mlt; omega
        · left; unfold mlt; omega
      · left; unfold mlt; omega
    · left; unfold mlt; omega
  · left; unfold mlt; omega

theorem sumR_zero (f : Nat → Rat) (n : Nat) (h : ∀ k, k ≤ n → f k = 0) : sumRange f n = 0 := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih => show sumRange f n + f (n + 1) = 0; rw [ih (fun k hk => h k (by omega)), h (n + 1) (Nat.le_refl _)]; grind

theorem sumR_single (f : Nat → Rat) (n j : Nat) (hj : j ≤ n) (h : ∀ k, k ≤ n → k ≠ j → f k = 0) :
    sumRange f n = f j := by
  induction n with
  | zero => have : j = 0 := by omega
            subst this; rfl
  | succ n ih =>
    show sumRange f n + f (n + 1) = f j
    by_cases hj' : j = n + 1
    · subst hj'
      rw [sumR_zero f n (fun k hk => h k (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun k hk hk' => h k (by omega) hk'), h (n + 1) (Nat.le_refl _) (fun e => hj' e.symm)]
      grind

theorem sumR_ne (f : Nat → Rat) (n : Nat) (h : sumRange f n ≠ 0) : ∃ k, k ≤ n ∧ f k ≠ 0 := by
  apply Classical.byContradiction; intro hno; apply h
  apply sumR_zero; intro k hk
  apply Classical.byContradiction; intro hk2; exact hno ⟨k, hk, hk2⟩

def Pc (P : Poly5) (m : M5) : Rat := P.coeff m.a m.b m.c m.d m.e

def msub (m n : M5) : M5 := ⟨m.a - n.a, m.b - n.b, m.c - n.c, m.d - n.d, m.e - n.e⟩
def mleC (n m : M5) : Prop := n.a ≤ m.a ∧ n.b ≤ m.b ∧ n.c ≤ m.c ∧ n.d ≤ m.d ∧ n.e ≤ m.e

theorem mul_coeff_nz (P Q : Poly5) (m : M5) (h : Pc (poly5Mul P Q) m ≠ 0) :
    ∃ n, mleC n m ∧ Pc P n ≠ 0 ∧ Pc Q (msub m n) ≠ 0 := by
  obtain ⟨a1, ha1, h1⟩ := sumR_ne _ _ h
  obtain ⟨b1, hb1, h2⟩ := sumR_ne _ _ h1
  obtain ⟨c1, hc1, h3⟩ := sumR_ne _ _ h2
  obtain ⟨d1, hd1, h4⟩ := sumR_ne _ _ h3
  obtain ⟨e1, he1, h5⟩ := sumR_ne _ _ h4
  refine ⟨⟨a1, b1, c1, d1, e1⟩, ⟨ha1, hb1, hc1, hd1, he1⟩, ?_, ?_⟩
  · intro hp; apply h5; show P.coeff a1 b1 c1 d1 e1 * _ = 0; rw [show P.coeff a1 b1 c1 d1 e1 = 0 from hp]; grind
  · intro hq; apply h5; show _ * Q.coeff (m.a - a1) (m.b - b1) (m.c - c1) (m.d - d1) (m.e - e1) = 0
    rw [show Q.coeff (m.a - a1) (m.b - b1) (m.c - c1) (m.d - d1) (m.e - e1) = 0 from hq]; grind

theorem mul_coeff_single (P Q : Poly5) (m n0 : M5) (hn0 : mleC n0 m)
    (huniq : ∀ n, mleC n m → Pc P n ≠ 0 → Pc Q (msub m n) ≠ 0 → n = n0) :
    Pc (poly5Mul P Q) m = Pc P n0 * Pc Q (msub m n0) := by
  have key : ∀ a1 b1 c1 d1 e1, a1 ≤ m.a → b1 ≤ m.b → c1 ≤ m.c → d1 ≤ m.d → e1 ≤ m.e →
      (a1 ≠ n0.a ∨ b1 ≠ n0.b ∨ c1 ≠ n0.c ∨ d1 ≠ n0.d ∨ e1 ≠ n0.e) →
      P.coeff a1 b1 c1 d1 e1 * Q.coeff (m.a - a1) (m.b - b1) (m.c - c1) (m.d - d1) (m.e - e1) = 0 := by
    intro a1 b1 c1 d1 e1 h1 h2 h3 h4 h5 hne
    apply Classical.byContradiction; intro hnz
    have hp : Pc P ⟨a1, b1, c1, d1, e1⟩ ≠ 0 := fun e => hnz (by show _ * _ = 0; rw [show P.coeff a1 b1 c1 d1 e1 = 0 from e]; grind)
    have hq : Pc Q (msub m ⟨a1, b1, c1, d1, e1⟩) ≠ 0 := fun e => hnz (by
      show _ * _ = 0; rw [show Q.coeff (m.a - a1) (m.b - b1) (m.c - c1) (m.d - d1) (m.e - e1) = 0 from e]; grind)
    have := huniq _ ⟨h1, h2, h3, h4, h5⟩ hp hq
    subst this; simp at hne
  show sumRange _ m.a = _
  rw [sumR_single _ m.a n0.a hn0.1 (fun a1 ha1 hne => by
    apply sumR_zero; intro b1 hb1; apply sumR_zero; intro c1 hc1; apply sumR_zero; intro d1 hd1
    apply sumR_zero; intro e1 he1; exact key _ _ _ _ _ ha1 hb1 hc1 hd1 he1 (Or.inl hne))]
  rw [sumR_single _ m.b n0.b hn0.2.1 (fun b1 hb1 hne => by
    apply sumR_zero; intro c1 hc1; apply sumR_zero; intro d1 hd1
    apply sumR_zero; intro e1 he1; exact key _ _ _ _ _ hn0.1 hb1 hc1 hd1 he1 (Or.inr (Or.inl hne)))]
  rw [sumR_single _ m.c n0.c hn0.2.2.1 (fun c1 hc1 hne => by
    apply sumR_zero; intro d1 hd1
    apply sumR_zero; intro e1 he1; exact key _ _ _ _ _ hn0.1 hn0.2.1 hc1 hd1 he1 (Or.inr (Or.inr (Or.inl hne))))]
  rw [sumR_single _ m.d n0.d hn0.2.2.2.1 (fun d1 hd1 hne => by
    apply sumR_zero; intro e1 he1
    exact key _ _ _ _ _ hn0.1 hn0.2.1 hn0.2.2.1 hd1 he1 (Or.inr (Or.inr (Or.inr (Or.inl hne)))))]
  rw [sumR_single _ m.e n0.e hn0.2.2.2.2 (fun e1 he1 hne =>
    key _ _ _ _ _ hn0.1 hn0.2.1 hn0.2.2.1 hn0.2.2.2.1 he1 (Or.inr (Or.inr (Or.inr (Or.inr hne)))))]
  rfl

theorem mlt_mle_add (a b c d : M5) (h1 : mlt a b) (h2 : mle c d) : mlt (madd a c) (madd b d) := by
  rcases h2 with h2 | rfl
  · exact mlt_trans _ _ _ (mlt_add _ _ _ h1) (mlt_add' _ _ _ h2)
  · exact mlt_add _ _ _ h1

theorem pc_bound (P : Poly5) (n : M5) (h : Pc P n ≠ 0) : n.a + n.b + n.c + n.d + n.e ≤ P.degBound := by
  apply Classical.byContradiction; intro hc
  exact h (P.vanish _ _ _ _ _ (by omega))

section K
variable (κ : M5 → M5) (hadd : ∀ m n, κ (madd m n) = madd (κ m) (κ n)) (hinj : ∀ m n, κ m = κ n → m = n)
  (hb : ∀ n, (κ n).a ≤ n.a + n.b + n.c + n.d + n.e ∧ (κ n).b ≤ n.a + n.b + n.c + n.d + n.e ∧
    (κ n).c ≤ n.a + n.b + n.c + n.d + n.e ∧ (κ n).d ≤ n.a + n.b + n.c + n.d + n.e ∧
    (κ n).e ≤ n.a + n.b + n.c + n.d + n.e)

include hb in
theorem exists_kmax (P : Poly5) (hne : ∃ n, Pc P n ≠ 0) :
    ∃ m, Pc P m ≠ 0 ∧ ∀ n, Pc P n ≠ 0 → mle (κ n) (κ m) := by
  obtain ⟨k, ⟨m, rfl, hm⟩, hk⟩ := exists_mlt_max (fun k => ∃ n, κ n = k ∧ Pc P n ≠ 0) P.degBound
    (by obtain ⟨n, hn⟩ := hne; exact ⟨κ n, n, rfl, hn⟩)
    (fun k ⟨n, e, hn⟩ => by
      subst e; have := pc_bound P n hn; have := hb n
      omega)
  exact ⟨m, hm, fun n hn => hk (κ n) ⟨n, rfl, hn⟩⟩

include hadd hinj in
theorem lead_mul (P Q : Poly5) (mP mQ : M5) (hP : Pc P mP ≠ 0) (hPm : ∀ n, Pc P n ≠ 0 → mle (κ n) (κ mP))
    (hQ : Pc Q mQ ≠ 0) (hQm : ∀ n, Pc Q n ≠ 0 → mle (κ n) (κ mQ)) :
    Pc (poly5Mul P Q) (madd mP mQ) ≠ 0 ∧
    ∀ m, Pc (poly5Mul P Q) m ≠ 0 → mle (κ m) (κ (madd mP mQ)) := by
  have hsplit : ∀ m n, mleC n m → madd n (msub m n) = m := by
    intro m n h; obtain ⟨h1, h2, h3, h4, h5⟩ := h; apply m_ext <;> simp only [madd, msub] <;> omega
  constructor
  · have hsub : msub (madd mP mQ) mP = mQ := by apply m_ext <;> simp only [madd, msub] <;> omega
    rw [mul_coeff_single P Q (madd mP mQ) mP (by simp only [mleC, madd]; omega) ?_, hsub]
    · intro e
      rcases Rat.mul_eq_zero.1 e with e | e
      · exact hP e
      · exact hQ e
    · intro n hn hpn hqn
      apply Classical.byContradiction; intro hne
      have h1 := hPm n hpn
      have h2 := hQm _ hqn
      have hlt : mlt (κ n) (κ mP) := by
        rcases h1 with h1 | h1
        · exact h1
        · exact absurd (hinj _ _ h1) hne
      have := mlt_mle_add _ _ _ _ hlt h2
      rw [← hadd, ← hadd, hsplit _ _ hn] at this
      exact mlt_irrefl _ this
  · intro m hm
    obtain ⟨n, hn, hpn, hqn⟩ := mul_coeff_nz P Q m hm
    have := mle_add _ _ _ _ (hPm n hpn) (hQm _ hqn)
    rw [← hadd, ← hadd, hsplit _ _ hn] at this
    exact this

end K

def k1 (m : M5) : M5 := m
def k2 (m : M5) : M5 := ⟨m.c, m.a, m.b, m.d, m.e⟩

theorem mle_f (m n : M5) (h : mle m n) :
    m.a < n.a ∨ (m.a = n.a ∧ (m.b < n.b ∨ (m.b = n.b ∧ (m.c < n.c ∨ (m.c = n.c ∧
    (m.d < n.d ∨ (m.d = n.d ∧ m.e ≤ n.e))))))) := by
  rcases h with h | rfl
  · unfold mlt at h; omega
  · omega

theorem pcY (m : M5) (h : Pc poly5Y m ≠ 0) :
    (m.a = 0 ∧ m.b = 1 ∧ m.c = 0 ∧ m.d = 0 ∧ m.e = 1) ∨ (m.a = 0 ∧ m.b = 0 ∧ m.c = 1 ∧ m.d = 1 ∧ m.e = 0) := by
  apply Classical.byContradiction; intro hn
  apply h
  show (if (m.a = 0 ∧ m.b = 1 ∧ m.c = 0 ∧ m.d = 0 ∧ m.e = 1) ∨ (m.a = 0 ∧ m.b = 0 ∧ m.c = 1 ∧ m.d = 1 ∧ m.e = 0)
    then (1 : Rat) else 0) = 0
  rw [if_neg hn]

theorem pcY14 : Pc poly5Y ⟨0, 1, 0, 0, 1⟩ ≠ 0 := by
  unfold Pc poly5Y; simp

theorem pcY23 : Pc poly5Y ⟨0, 0, 1, 1, 0⟩ ≠ 0 := by
  unfold Pc poly5Y; simp

theorem nonconst_wit (P : Poly5) (h : ¬ IsConstPoly5 P) : ∃ m : M5, 0 < m.a + m.b + m.c + m.d + m.e ∧ Pc P m ≠ 0 := by
  apply Classical.byContradiction; intro hn; apply h
  intro a b c d e hpos
  apply Classical.byContradiction; intro hc
  exact hn ⟨⟨a, b, c, d, e⟩, hpos, hc⟩

theorem p2c : ∀ P Q : Poly5, poly5Eq (poly5Mul P Q) poly5Y → IsConstPoly5 P ∨ IsConstPoly5 Q := by
  intro P Q hPQ
  apply Classical.byContradiction; intro hno
  have hnP : ¬ IsConstPoly5 P := fun h => hno (Or.inl h)
  have hnQ : ¬ IsConstPoly5 Q := fun h => hno (Or.inr h)
  obtain ⟨wP, hwP, hwP'⟩ := nonconst_wit P hnP
  obtain ⟨wQ, hwQ, hwQ'⟩ := nonconst_wit Q hnQ
  have hE : ∀ m, Pc (poly5Mul P Q) m = Pc poly5Y m := fun m => hPQ _ _ _ _ _
  have ha1 : ∀ m n, k1 (madd m n) = madd (k1 m) (k1 n) := fun _ _ => rfl
  have hi1 : ∀ m n, k1 m = k1 n → m = n := fun _ _ h => h
  have hb1 : ∀ n : M5, (k1 n).a ≤ n.a + n.b + n.c + n.d + n.e ∧ (k1 n).b ≤ n.a + n.b + n.c + n.d + n.e ∧
      (k1 n).c ≤ n.a + n.b + n.c + n.d + n.e ∧ (k1 n).d ≤ n.a + n.b + n.c + n.d + n.e ∧
      (k1 n).e ≤ n.a + n.b + n.c + n.d + n.e := fun n => by simp only [k1]; omega
  have ha2 : ∀ m n, k2 (madd m n) = madd (k2 m) (k2 n) := fun _ _ => rfl
  have hi2 : ∀ m n, k2 m = k2 n → m = n := by
    intro m n h
    have e1 := congrArg M5.a h; have e2 := congrArg M5.b h; have e3 := congrArg M5.c h
    have e4 := congrArg M5.d h; have e5 := congrArg M5.e h
    simp only [k2] at e1 e2 e3 e4 e5
    exact m_ext _ _ e2 e3 e1 e4 e5
  have hb2 : ∀ n : M5, (k2 n).a ≤ n.a + n.b + n.c + n.d + n.e ∧ (k2 n).b ≤ n.a + n.b + n.c + n.d + n.e ∧
      (k2 n).c ≤ n.a + n.b + n.c + n.d + n.e ∧ (k2 n).d ≤ n.a + n.b + n.c + n.d + n.e ∧
      (k2 n).e ≤ n.a + n.b + n.c + n.d + n.e := fun n => by simp only [k2]; omega
  obtain ⟨mP1, hP1, hP1m⟩ := exists_kmax k1 hb1 P ⟨wP, hwP'⟩
  obtain ⟨mQ1, hQ1, hQ1m⟩ := exists_kmax k1 hb1 Q ⟨wQ, hwQ'⟩
  obtain ⟨mP2, hP2, hP2m⟩ := exists_kmax k2 hb2 P ⟨wP, hwP'⟩
  obtain ⟨mQ2, hQ2, hQ2m⟩ := exists_kmax k2 hb2 Q ⟨wQ, hwQ'⟩
  have posP1 := mle_f _ _ (hP1m wP hwP'); have posQ1 := mle_f _ _ (hQ1m wQ hwQ')
  have posP2 := mle_f _ _ (hP2m wP hwP'); have posQ2 := mle_f _ _ (hQ2m wQ hwQ')
  simp only [k1, k2] at posP1 posQ1 posP2 posQ2
  obtain ⟨l1, l1m⟩ := lead_mul k1 ha1 hi1 P Q mP1 mQ1 hP1 hP1m hQ1 hQ1m
  obtain ⟨l2, l2m⟩ := lead_mul k2 ha2 hi2 P Q mP2 mQ2 hP2 hP2m hQ2 hQ2m
  rw [hE] at l1 l2
  have c1 := pcY _ l1
  have c2 := pcY _ l2
  have d1 := mle_f _ _ (l1m ⟨0, 1, 0, 0, 1⟩ (by rw [hE]; exact pcY14))
  have d2 := mle_f _ _ (l2m ⟨0, 0, 1, 1, 0⟩ (by rw [hE]; exact pcY23))
  simp only [k1, k2, madd] at c1 c2 d1 d2
  by_cases hq4 : mQ1.a = 0 ∧ mQ1.b = 0 ∧ mQ1.c = 0 ∧ mQ1.d = 0
  · have h := mle_f _ _ (hQ1m mQ2 hQ2)
    simp only [k1] at h
    omega
  · have h := mle_f _ _ (hP1m mP2 hP2)
    simp only [k1] at h
    omega

theorem mainProof :
    (∀ (A : QGradedAlg) (N : Nat) (L : A.H 2),
      SatisfiesHardLefschetz A N L →
      (∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
        ∃ b : A.H (k + 2), ∃ a : A.H k,
          IsPrimitive A N L (k + 2) b ∧
          x = A.add b (A.cup a L) ∧
          ∀ b' : A.H (k + 2), ∀ a' : A.H k,
            IsPrimitive A N L (k + 2) b' →
            x = A.add b' (A.cup a' L) →
            b' = b ∧ a' = a) ∧
      (∀ (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
         (iPull : ∀ k, A.H k → Y_H k)
         (iPush : ∀ k, Y_H k → A.H (k + 2))
         (jPull : ∀ k, A.H k → U_H k),
        (∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k) →
        (∀ k (x : A.H (k + 2)), jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x) →
        (∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L) →
        (∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) →
        ∀ k, k ≤ N → ∀ b : A.H k,
          IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k)) ∧
    (-- (2a) Smoothness of Q_4
     (∀ x : Fin 6 → Rat, onQ4 x → ∃ i : Fin 6, q4Grad x i ≠ 0) ∧
     (onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0) ∧
     (∀ P Q : Poly5, poly5Eq (poly5Mul P Q) poly5Y → IsConstPoly5 P ∨ IsConstPoly5 Q) ∧
     ((∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧ uToAffine (affineToU u) = u) ∧
      (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x)) ∧
     ((∀ x, onP1 x → onY x) ∧
      (∀ x, onP2 x → onY x) ∧
      (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
      (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
      (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
      (∀ x, ¬ (onP2 x ∧ onP1Dual x))) ∧
     (∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
        A.H = q4CohomType ∧
        pt ≠ A.zero 8 ∧
        A.cup L L = A.add P1 P2 ∧
        A.cup P1 P1 = pt ∧
        A.cup P2 P2 = pt ∧
        A.cup P1 P2 = A.zero 8 ∧
        A.cup P1 L = ell ∧
        A.cup P2 L = ell ∧
        A.cup ell L = pt ∧
        SatisfiesHardLefschetz A 4 L ∧
        SatisfiesPoincareDuality A 4 ∧
        ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
          iPush4 (1, 0) = P1 ∧
          iPush4 (0, 1) = P2 ∧
          (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
          let b := A.add P1 (A.neg P2)
          b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = ())) :=
  ⟨fun A N L hHL => ⟨part1a A N L hHL, part1b A N L hHL⟩, p2a, p2b, p2c, p2d, p2e, p2f⟩

end OMA.S_mo_299211

theorem OMA.solution : type_of% @OMA.S_mo_299211.main := OMA.S_mo_299211.mainProof
