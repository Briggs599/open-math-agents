import OMAStatements.S_mo_156092

namespace OMA.S_mo_156092

section
variable (R : CommRing)

theorem negAddC (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm]; exact R.add_neg_cancel a

theorem addLeftCancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, negAddC, R.zero_add, R.zero_add] at this
  exact this

theorem mulZero (x : R.Carrier) : R.mul x R.zero = R.zero := by
  have h : R.add (R.mul x R.zero) (R.mul x R.zero) = R.add (R.mul x R.zero) R.zero := by
    rw [← R.left_distrib, R.add_zero, R.add_zero]
  exact addLeftCancel R h

theorem zeroMul (x : R.Carrier) : R.mul R.zero x = R.zero := by
  rw [R.mul_comm]; exact mulZero R x

theorem mulOne (x : R.Carrier) : R.mul x R.one = x := by
  rw [R.mul_comm]; exact R.one_mul x

theorem rightDistrib (x y z : R.Carrier) : R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z x, R.mul_comm z y]

theorem negUnique {a b : R.Carrier} (h : R.add a b = R.zero) : b = R.neg a := by
  have : R.add a b = R.add a (R.neg a) := by rw [h, R.add_neg_cancel]
  exact addLeftCancel R this

theorem negNeg (a : R.Carrier) : R.neg (R.neg a) = a :=
  (negUnique R (negAddC R a)).symm

theorem negZero : R.neg R.zero = R.zero :=
  (negUnique R (R.add_zero R.zero)).symm

theorem addComm4 (a b c d : R.Carrier) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

theorem negAdd (a b : R.Carrier) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  refine (negUnique R ?_).symm
  rw [addComm4, R.add_neg_cancel, R.add_neg_cancel, R.add_zero]

theorem mulNeg (x a : R.Carrier) : R.mul x (R.neg a) = R.neg (R.mul x a) := by
  refine negUnique R ?_
  rw [← R.left_distrib, R.add_neg_cancel, mulZero]

theorem negMul (a x : R.Carrier) : R.mul (R.neg a) x = R.neg (R.mul a x) := by
  rw [R.mul_comm, mulNeg, R.mul_comm]

theorem negNegMul (a b : R.Carrier) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [negMul, mulNeg, negNeg]

theorem sqDiff (u v : R.Carrier) :
    R.mul (R.add u v) (R.add u (R.neg v)) = R.add (R.mul u u) (R.neg (R.mul v v)) := by
  rw [R.left_distrib, rightDistrib, rightDistrib, mulNeg, mulNeg, R.mul_comm v u,
    R.add_assoc, ← R.add_assoc (R.mul u v), R.add_neg_cancel, R.zero_add]

theorem addSelf (x : R.Carrier) : R.add x x = R.mul (R.add R.one R.one) x := by
  rw [rightDistrib, R.one_mul]

theorem diffSq (half : R.Carrier) (hh : R.mul (R.add R.one R.one) half = R.one) (x : R.Carrier) :
    ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v)) := by
  refine ⟨R.mul half (R.add x R.one), R.mul half (R.add x (R.neg R.one)), ?_⟩
  have hs : R.add (R.mul half (R.add x R.one)) (R.mul half (R.add x (R.neg R.one))) = x := by
    rw [← R.left_distrib, addComm4, R.add_neg_cancel, R.add_zero, addSelf, ← R.mul_assoc,
      R.mul_comm half, hh, R.one_mul]
  have hd : R.add (R.mul half (R.add x R.one)) (R.neg (R.mul half (R.add x (R.neg R.one)))) = R.one := by
    rw [← mulNeg, ← R.left_distrib, negAdd, negNeg, addComm4, R.add_neg_cancel, R.zero_add,
      R.mul_comm, hh]
  rw [← sqDiff, hs, hd, mulOne]

theorem sosMul {x y : R.Carrier} (hx : InSOS R x) (hy : InSOS R y) : InSOS R (R.mul x y) := by
  induction hx with
  | zero => rw [zeroMul]; exact InSOS.zero
  | sq a =>
    induction hy with
    | zero => rw [mulZero]; exact InSOS.zero
    | sq b =>
      have e1 : R.mul a (R.mul b b) = R.mul b (R.mul a b) := by
        rw [← R.mul_assoc, R.mul_comm (R.mul a b) b]
      have : R.mul (R.mul a a) (R.mul b b) = R.mul (R.mul a b) (R.mul a b) := by
        rw [R.mul_assoc, e1, ← R.mul_assoc a b (R.mul a b)]
      rw [this]; exact InSOS.sq _
    | add p q _ _ ihp ihq => rw [R.left_distrib]; exact InSOS.add _ _ ihp ihq
  | add p q _ _ ihp ihq => rw [rightDistrib]; exact InSOS.add _ _ ihp ihq

theorem part1 : IsPreordering R (InSOS R) ∧
    (∀ T : R.Carrier → Prop, IsPreordering R T → ∀ x : R.Carrier, InSOS R x → T x) := by
  refine ⟨⟨InSOS.zero, ?_, fun x y hx hy => InSOS.add x y hx hy, fun x y hx hy => sosMul R hx hy,
    fun x => InSOS.sq x⟩, ?_⟩
  · have := InSOS.sq (R := R) R.one
    rw [R.one_mul] at this; exact this
  · intro T hT x hx
    obtain ⟨h0, _, hadd, _, hsq⟩ := hT
    induction hx with
    | zero => exact h0
    | sq a => exact hsq a
    | add p q _ _ ihp ihq => exact hadd _ _ ihp ihq

theorem part2 (hh : ∃ half : R.Carrier, R.mul (R.add R.one R.one) half = R.one) :
    (∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v))) ∧
      (∀ T : R.Carrier → Prop, IsPreordering R T →
        Support R T R.zero ∧
        (∀ a b : R.Carrier, Support R T a → Support R T b → Support R T (R.add a b)) ∧
        (∀ a : R.Carrier, Support R T a → Support R T (R.neg a)) ∧
        (∀ x a : R.Carrier, Support R T a → Support R T (R.mul x a)) ∧
        (T (R.neg R.one) → ∀ x : R.Carrier, T x)) := by
  obtain ⟨half, hh⟩ := hh
  refine ⟨diffSq R half hh, fun T hT => ?_⟩
  obtain ⟨h0, h1, hadd, hmul, hsq⟩ := hT
  refine ⟨⟨h0, by rw [negZero]; exact h0⟩, fun a b ha hb => ⟨hadd _ _ ha.1 hb.1, ?_⟩,
    fun a ha => ⟨ha.2, by rw [negNeg]; exact ha.1⟩, fun x a ha => ?_, fun hm x => ?_⟩
  · rw [negAdd]; exact hadd _ _ ha.2 hb.2
  · obtain ⟨u, v, e⟩ := diffSq R half hh x
    subst e
    refine ⟨?_, ?_⟩
    · rw [rightDistrib, negMul, ← mulNeg]
      exact hadd _ _ (hmul _ _ (hsq u) ha.1) (hmul _ _ (hsq v) ha.2)
    · rw [rightDistrib, negAdd, negMul, negNeg, ← mulNeg]
      exact hadd _ _ (hmul _ _ (hsq u) ha.2) (hmul _ _ (hsq v) ha.1)
  · obtain ⟨u, v, e⟩ := diffSq R half hh x
    rw [e, ← mulOne R (R.mul v v), ← mulNeg]
    exact hadd _ _ (hsq u) (hmul _ _ (hsq v) hm)

theorem part3 (P : R.Carrier → Prop) (hP : IsPrimeCone R P) :
    (∀ a : R.Carrier, P a ∨ P (R.neg a)) ∧ ¬ Support R P R.one ∧
      (∀ a b : R.Carrier, Support R P (R.mul a b) → Support R P a ∨ Support R P b) := by
  obtain ⟨⟨_, _, _, _, hsq⟩, hn1, hpr⟩ := hP
  have tot : ∀ a, P a ∨ P (R.neg a) := fun a => hpr a a (hsq a)
  refine ⟨tot, fun h => hn1 h.2, fun a b ⟨hab, hnab⟩ => ?_⟩
  have h1 : P a ∨ P (R.neg b) := hpr a b hab
  have h2 : P (R.neg a) ∨ P b := by
    have := hpr (R.neg a) (R.neg b) (by rw [negNegMul]; exact hab)
    rw [negNeg] at this; exact this
  have h3 : P (R.neg a) ∨ P (R.neg b) := hpr (R.neg a) b (by rw [negMul]; exact hnab)
  have h4 : P a ∨ P b := by
    have := hpr a (R.neg b) (by rw [mulNeg]; exact hnab)
    rw [negNeg] at this; exact this
  rcases tot a with ha | ha <;> rcases tot b with hb | hb
  · by_cases hna : P (R.neg a)
    · exact Or.inl ⟨ha, hna⟩
    · by_cases hnb : P (R.neg b)
      · exact Or.inr ⟨hb, hnb⟩
      · exact absurd h3 (fun h => h.elim hna hnb)
  · by_cases hna : P (R.neg a)
    · exact Or.inl ⟨ha, hna⟩
    · by_cases hpb : P b
      · exact Or.inr ⟨hpb, hb⟩
      · exact absurd h2 (fun h => h.elim hna hpb)
  · by_cases hpa : P a
    · exact Or.inl ⟨hpa, ha⟩
    · by_cases hnb : P (R.neg b)
      · exact Or.inr ⟨hb, hnb⟩
      · exact absurd h1 (fun h => h.elim hpa hnb)
  · by_cases hpa : P a
    · exact Or.inl ⟨hpa, ha⟩
    · by_cases hpb : P b
      · exact Or.inr ⟨hpb, hb⟩
      · exact absurd h4 (fun h => h.elim hpa hpb)

end

theorem part4 (A B : CommRing) (φ : RingHom A B) :
    (∀ a : A.Carrier, InSOS A a → InSOS B (φ.toFun a)) ∧
      (∀ T : B.Carrier → Prop, IsPreordering B T → IsPreordering A (fun a => T (φ.toFun a))) ∧
      (∀ P : B.Carrier → Prop, IsPrimeCone B P → IsPrimeCone A (fun a => P (φ.toFun a))) := by
  have pre : ∀ T : B.Carrier → Prop, IsPreordering B T → IsPreordering A (fun a => T (φ.toFun a)) := by
    intro T ⟨h0, h1, hadd, hmul, hsq⟩
    refine ⟨by show T _; rw [φ.map_zero]; exact h0, by show T _; rw [φ.map_one]; exact h1,
      fun x y hx hy => ?_, fun x y hx hy => ?_, fun x => ?_⟩
    · show T _; rw [φ.map_add]; exact hadd _ _ hx hy
    · show T _; rw [φ.map_mul]; exact hmul _ _ hx hy
    · show T _; rw [φ.map_mul]; exact hsq _
  refine ⟨fun a ha => ?_, pre, fun P ⟨hpre, hn1, hpr⟩ => ⟨pre P hpre, ?_, fun a b hab => ?_⟩⟩
  · induction ha with
    | zero => rw [φ.map_zero]; exact InSOS.zero
    | sq x => rw [φ.map_mul]; exact InSOS.sq _
    | add p q _ _ ihp ihq => rw [φ.map_add]; exact InSOS.add _ _ ihp ihq
  · show ¬ P _; rw [φ.map_neg, φ.map_one]; exact hn1
  · have hab' : P (B.mul (φ.toFun a) (φ.toFun b)) := by rw [← φ.map_mul]; exact hab
    have := hpr _ _ hab'
    show P _ ∨ P _
    rw [φ.map_neg]; exact this

end OMA.S_mo_156092

theorem OMA.solution : type_of% @OMA.S_mo_156092.main :=
  ⟨OMA.S_mo_156092.part1, OMA.S_mo_156092.part2, OMA.S_mo_156092.part3, OMA.S_mo_156092.part4⟩
