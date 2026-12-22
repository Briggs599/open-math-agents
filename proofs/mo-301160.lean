import OMAStatements.S_mo_301160

namespace OMA.S_mo_301160

theorem d301_add {r s : ℕ} (A : Mat r s) (x y : Vec r) :
    act A (x + y) = act A x + act A y := by
  funext i
  simp only [act, Pi.add_apply, Int.mul_add, Finset.sum_add_distrib]

theorem d301_zero {r s : ℕ} (A : Mat r s) : act A 0 = 0 := by
  funext i
  simp only [act, Pi.zero_apply, Int.mul_zero, Finset.sum_const_zero]

theorem d301_sub {r s : ℕ} (A : Mat r s) (x y : Vec r) :
    act A (x - y) = act A x - act A y := by
  have h := d301_add A (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

def psub {a b : ℕ} (x y : PairV a b) : PairV a b := (x.1 - y.1, x.2 - y.2)

def padd {a b : ℕ} (x y : PairV a b) : PairV a b := (x.1 + y.1, x.2 + y.2)

theorem d301_psp {a b : ℕ} (y u v : PairV a b) : psub y (padd u v) = psub (psub y u) v :=
  Prod.ext (sub_sub _ _ _).symm (sub_sub _ _ _).symm

theorem d301_pss {a b : ℕ} (y s : PairV a b) : psub y (psub y s) = s :=
  Prod.ext (sub_sub_cancel _ _) (sub_sub_cancel _ _)

theorem d301_stepsub {a b c d : ℕ} (B : Mat a c) (Dl : Mat b c) (De : Mat b d)
    (x x' : PairV a b) : step B Dl De (psub x x') = psub (step B Dl De x) (step B Dl De x') := by
  apply Prod.ext
  · show act Dl (x.2 - x'.2) - act B (x.1 - x'.1) =
      (act Dl x.2 - act B x.1) - (act Dl x'.2 - act B x'.1)
    rw [d301_sub, d301_sub]
    abel
  · show act De (x.2 - x'.2) = act De x.2 - act De x'.2
    rw [d301_sub]

theorem d301_stepadd {a b c d : ℕ} (B : Mat a c) (Dl : Mat b c) (De : Mat b d)
    (x x' : PairV a b) : step B Dl De (padd x x') = padd (step B Dl De x) (step B Dl De x') := by
  apply Prod.ext
  · show act Dl (x.2 + x'.2) - act B (x.1 + x'.1) =
      (act Dl x.2 - act B x.1) + (act Dl x'.2 - act B x'.1)
    rw [d301_add, d301_add]
    abel
  · show act De (x.2 + x'.2) = act De x.2 + act De x'.2
    rw [d301_add]

theorem d301_step {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d)
    (K : Layers k e g) (f : PairV a b → PairV c d) (h : PairV c d → PairV e g)
    (hsub : ∀ y y', h (psub y y') = psub (h y) (h y'))
    (LD : LocalData I J K f h) (i : ℕ) (hik : i < k) (y' : PairV c d)
    (hb : Below J i y') (h0 : h y' = (0, 0)) :
    ∃ x', Below J (i + 1) (psub y' (f (sliceAt I i x'))) := by
  have hr : Below J (i + 1) (psub y' (sliceAt J i y')) := by
    constructor
    · intro j hj
      show y'.1 j - (if (J.first j).val = i then y'.1 j else 0) = 0
      by_cases h1 : (J.first j).val = i
      · rw [if_pos h1, sub_self]
      · rw [if_neg h1, sub_zero]
        exact hb.1 j (by omega)
    · intro j hj
      show y'.2 j - (if (J.second j).val = i then y'.2 j else 0) = 0
      by_cases h1 : (J.second j).val = i
      · rw [if_pos h1, sub_self]
      · rw [if_neg h1, sub_zero]
        exact hb.2 j (by omega)
  have hhr := LD.2.1 (i + 1) _ hr
  have e1 : h (sliceAt J i y') = psub (h y') (h (psub y' (sliceAt J i y'))) := by
    rw [← hsub, d301_pss]
  have hloc : sliceAt K i (h (sliceAt J i y')) = (0, 0) := by
    rw [e1, h0]
    apply Prod.ext
    · funext j
      show (if (K.first j).val = i then (0 : Vec e) j - (h (psub y' (sliceAt J i y'))).1 j
        else 0) = (0 : Vec e) j
      by_cases h1 : (K.first j).val = i
      · rw [if_pos h1, hhr.1 j (by omega)]
        simp
      · rw [if_neg h1]
        simp
    · funext j
      show (if (K.second j).val = i then (0 : Vec g) j - (h (psub y' (sliceAt J i y'))).2 j
        else 0) = (0 : Vec g) j
      by_cases h1 : (K.second j).val = i
      · rw [if_pos h1, hhr.2 j (by omega)]
        simp
      · rw [if_neg h1]
        simp
  obtain ⟨x', hx'⟩ := LD.2.2 i hik y' hloc
  refine ⟨x', ?_⟩
  have hs : Below I i (sliceAt I i x') := by
    constructor
    · intro j hj
      show (if (I.first j).val = i then x'.1 j else 0) = 0
      rw [if_neg (show ¬ ((I.first j).val = i) by omega)]
    · intro j hj
      show (if (I.second j).val = i then x'.2 j else 0) = 0
      rw [if_neg (show ¬ ((I.second j).val = i) by omega)]
  have hfs := LD.1 i _ hs
  constructor
  · intro j hj
    show y'.1 j - (f (sliceAt I i x')).1 j = 0
    by_cases h1 : (J.first j).val = i
    · have h4 : (if (J.first j).val = i then (f (sliceAt I i x')).1 j else 0) =
          (if (J.first j).val = i then y'.1 j else 0) := congrArg (fun p : PairV c d => p.1 j) hx'
      rw [if_pos h1, if_pos h1] at h4
      rw [h4, sub_self]
    · rw [hb.1 j (by omega), hfs.1 j (by omega), sub_zero]
  · intro j hj
    show y'.2 j - (f (sliceAt I i x')).2 j = 0
    by_cases h1 : (J.second j).val = i
    · have h4 : (if (J.second j).val = i then (f (sliceAt I i x')).2 j else 0) =
          (if (J.second j).val = i then y'.2 j else 0) := congrArg (fun p : PairV c d => p.2 j) hx'
      rw [if_pos h1, if_pos h1] at h4
      rw [h4, sub_self]
    · rw [hb.2 j (by omega), hfs.2 j (by omega), sub_zero]

theorem d301_exact {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d)
    (K : Layers k e g) (f : PairV a b → PairV c d) (h : PairV c d → PairV e g)
    (fadd : ∀ x x', f (padd x x') = padd (f x) (f x'))
    (hsub : ∀ y y', h (psub y y') = psub (h y) (h y'))
    (hf : ∀ x, h (f x) = (0, 0)) (LD : LocalData I J K f h) :
    ∀ y, h y = (0, 0) → ∃ x, f x = y := by
  intro y hy
  have key : ∀ i, i ≤ k → ∃ x, Below J i (psub y (f x)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨(0, 0), fun j hj => absurd hj (Nat.not_lt_zero _),
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨x, hx⟩ := ih (by omega)
      have h0 : h (psub y (f x)) = (0, 0) := by
        rw [hsub, hy, hf]
        apply Prod.ext
        · exact sub_self _
        · exact sub_self _
      obtain ⟨x', hx'⟩ := d301_step I J K f h hsub LD i (by omega) _ hx h0
      refine ⟨padd x (sliceAt I i x'), ?_⟩
      rw [fadd, d301_psp]
      exact hx'
  obtain ⟨x, hx⟩ := key k (Nat.le_refl k)
  refine ⟨x, ?_⟩
  apply Prod.ext
  · funext j
    have h5 : y.1 j - (f x).1 j = 0 := hx.1 j (J.first j).isLt
    exact (sub_eq_zero.mp h5).symm
  · funext j
    have h5 : y.2 j - (f x).2 j = 0 := hx.2 j (J.second j).isLt
    exact (sub_eq_zero.mp h5).symm

theorem d301_surj {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A)
    (c : Vec V.size) (hc : Cycle V c) :
    ∃ u b, act U.outgoing u = 0 ∧ act A.now u = c + act V.incoming b := by
  have hf : ∀ x, step V.outgoing A.nextMat o.after (step V.incoming A.now U.outgoing x) =
      (0, 0) := by
    intro x
    apply Prod.ext
    · show act A.nextMat (act U.outgoing x.2) -
        act V.outgoing (act A.now x.2 - act V.incoming x.1) = 0
      rw [d301_sub, A.right, V.sq, sub_zero, sub_self]
    · show act o.after (act U.outgoing x.2) = 0
      rw [o.after_sq]
  have hy : step V.outgoing A.nextMat o.after (c, 0) = (0, 0) := by
    apply Prod.ext
    · show act A.nextMat 0 - act V.outgoing c = 0
      rw [d301_zero, show act V.outgoing c = 0 from hc, sub_self]
    · show act o.after 0 = 0
      rw [d301_zero]
  obtain ⟨x, hx⟩ := d301_exact o.I o.J o.K (step V.incoming A.now U.outgoing)
    (step V.outgoing A.nextMat o.after) (d301_stepadd V.incoming A.now U.outgoing)
    (d301_stepsub V.outgoing A.nextMat o.after) hf o.second (c, 0) hy
  refine ⟨x.2, x.1, ?_, ?_⟩
  · exact congrArg Prod.snd hx
  · have h1 : act A.now x.2 - act V.incoming x.1 = c := congrArg Prod.fst hx
    rw [← h1, sub_add_cancel]

theorem d301_inj {U V : Block} (A : ChainMatrix U V) (o : LocalOrientation A)
    (u v : Vec U.size) (hu : Cycle U u) (hv : Cycle U v)
    (huv : Equivalent V (act A.now u) (act A.now v)) : Equivalent U u v := by
  obtain ⟨b, hb⟩ := huv
  have hf : ∀ x, step V.incoming A.now U.outgoing (step o.before A.prev U.incoming x) =
      (0, 0) := by
    intro x
    apply Prod.ext
    · show act A.now (act U.incoming x.2) -
        act V.incoming (act A.prev x.2 - act o.before x.1) = 0
      rw [d301_sub, A.left, o.before_sq, sub_zero, sub_self]
    · show act U.outgoing (act U.incoming x.2) = 0
      rw [U.sq]
  have hy : step V.incoming A.now U.outgoing (b, u - v) = (0, 0) := by
    apply Prod.ext
    · show act A.now (u - v) - act V.incoming b = 0
      rw [d301_sub, hb]
      abel
    · show act U.outgoing (u - v) = 0
      rw [d301_sub, show act U.outgoing u = 0 from hu, show act U.outgoing v = 0 from hv,
        sub_self]
  obtain ⟨x, hx⟩ := d301_exact o.L o.I o.J (step o.before A.prev U.incoming)
    (step V.incoming A.now U.outgoing) (d301_stepadd o.before A.prev U.incoming)
    (d301_stepsub V.incoming A.now U.outgoing) hf o.first (b, u - v) hy
  show ∃ p, u = v + act U.incoming p
  refine ⟨x.2, ?_⟩
  have h1 : act U.incoming x.2 = u - v := congrArg Prod.snd hx
  rw [h1]
  abel

theorem d301_trial (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ)
    (u : Vec U.size) (h : trial U V A c k = some u) :
    ∃ b, act U.outgoing u = 0 ∧ act A u = c + act V.incoming b := by
  cases hd : (Encodable.decode k : Option (Vec U.size × Vec V.prev)) with
  | none =>
    simp [trial, hd] at h
  | some p =>
    obtain ⟨u', b⟩ := p
    simp only [trial, hd] at h
    by_cases hc : act U.outgoing u' = 0 ∧ act A u' = c + act V.incoming b
    · rw [if_pos hc] at h
      have e : u' = u := Option.some.inj h
      subst e
      exact ⟨b, hc.1, hc.2⟩
    · rw [if_neg hc] at h
      exact absurd h (by simp)

theorem d301_search (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) :
    ∀ (k : ℕ) (u : Vec U.size), search U V A c k = some u →
      ∃ b, act U.outgoing u = 0 ∧ act A u = c + act V.incoming b := by
  intro k
  induction k with
  | zero =>
    intro u h
    simp [search] at h
  | succ k ih =>
    intro u h
    simp only [search] at h
    cases hs : search U V A c k with
    | none =>
      rw [hs, Option.none_or] at h
      exact d301_trial U V A c k u h
    | some u0 =>
      rw [hs, Option.some_or] at h
      have e : u0 = u := Option.some.inj h
      subst e
      exact ih u0 hs

theorem d301_mono (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ)
    (h : ∃ u, search U V A c k = some u) : ∃ u, search U V A c (k + 1) = some u := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  simp only [search]
  rw [hu, Option.some_or]

end OMA.S_mo_301160

theorem OMA.solution : type_of% @OMA.S_mo_301160.main := by
  intro U V T S A P D o c hc
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, b, hu, hb⟩ := OMA.S_mo_301160.d301_surj A o c hc
    have ht : OMA.S_mo_301160.trial U V A.now c (Encodable.encode (u, b)) = some u := by
      simp [OMA.S_mo_301160.trial, Encodable.encodek, hu, hb]
    have hk : ∃ u', OMA.S_mo_301160.search U V A.now c (Encodable.encode (u, b) + 1) = some u' := by
      simp only [OMA.S_mo_301160.search]
      cases hs : OMA.S_mo_301160.search U V A.now c (Encodable.encode (u, b)) with
      | none => exact ⟨u, by rw [Option.none_or, ht]⟩
      | some u0 => exact ⟨u0, by rw [Option.some_or]⟩
    refine ⟨Encodable.encode (u, b) + 1, ?_⟩
    intro j hj
    have hj2 : ∃ u', OMA.S_mo_301160.search U V A.now c j = some u' := by
      induction j, hj using Nat.le_induction with
      | base => exact hk
      | succ n _ ih => exact OMA.S_mo_301160.d301_mono U V A.now c n ih
    obtain ⟨u', hu'⟩ := hj2
    exact ⟨OMA.S_mo_301160.act D.now (OMA.S_mo_301160.act P.now u'),
      by simp [OMA.S_mo_301160.run, hu']⟩
  · intro k d hrun
    rw [OMA.S_mo_301160.run] at hrun
    cases hs : OMA.S_mo_301160.search U V A.now c k with
    | none =>
      rw [hs] at hrun
      exact absurd hrun (by simp)
    | some u =>
      rw [hs] at hrun
      have hd : OMA.S_mo_301160.act D.now (OMA.S_mo_301160.act P.now u) = d :=
        Option.some.inj hrun
      obtain ⟨b, hu, hb⟩ := OMA.S_mo_301160.d301_search U V A.now c k u hs
      refine ⟨?_, ⟨u, hu, Exists.intro b hb, hd.symm⟩, ?_⟩
      · show OMA.S_mo_301160.act S.outgoing d = 0
        rw [← hd, D.right, P.right, hu, OMA.S_mo_301160.d301_zero,
          OMA.S_mo_301160.d301_zero]
      · intro c' u' hc' hu' hau'
        obtain ⟨b1, hb1⟩ := hc'
        obtain ⟨b2, hb2⟩ := hau'
        have e : OMA.S_mo_301160.act A.now u =
            OMA.S_mo_301160.act A.now u' + OMA.S_mo_301160.act V.incoming (b - b1 - b2) := by
          rw [OMA.S_mo_301160.d301_sub, OMA.S_mo_301160.d301_sub, hb, hb2, hb1]
          abel
        obtain ⟨p, hp⟩ := OMA.S_mo_301160.d301_inj A o u u' hu hu' (Exists.intro _ e)
        show ∃ s, d = OMA.S_mo_301160.act D.now (OMA.S_mo_301160.act P.now u') +
          OMA.S_mo_301160.act S.incoming s
        refine ⟨OMA.S_mo_301160.act D.prev (OMA.S_mo_301160.act P.prev p), ?_⟩
        rw [← hd, hp, OMA.S_mo_301160.d301_add, OMA.S_mo_301160.d301_add, P.left, D.left]
  · intro u v hu hv huv
    exact OMA.S_mo_301160.d301_inj A o u v hu hv huv
