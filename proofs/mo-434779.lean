import OMAStatements.S_mo_434779

namespace OMA.S_mo_434779.Proof
open OMA.S_mo_434779

theorem nl {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x : A) : G.add (G.neg x) x = G.zero := by
  rw [h.2.2.2.1]; exact h.2.2.2.2 x

theorem seq {A : Type} (G : AbGroupData A) (h : IsAbGroup G) {x y : A}
    (e : G.add x (G.neg y) = G.zero) : x = y := by
  have : G.add (G.add x (G.neg y)) y = G.add G.zero y := by rw [e]
  rw [h.1, nl G h, h.2.2.1, h.2.1] at this; exact this

theorem invu {A : Type} (G : AbGroupData A) (h : IsAbGroup G) {a b : A}
    (e : G.add a b = G.zero) : b = G.neg a :=
  calc b = G.add G.zero b := (h.2.1 b).symm
  _ = G.add (G.add (G.neg a) a) b := by rw [nl G h]
  _ = G.add (G.neg a) (G.add a b) := h.1 _ _ _
  _ = G.neg a := by rw [e, h.2.2.1]

theorem lc {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (a b c : A) :
    G.add a (G.add b c) = G.add b (G.add a c) := by
  rw [← h.1, h.2.2.2.1 a b, h.1]

theorem negadd {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (a b : A) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  symm; apply invu G h
  rw [h.1, lc G h b, h.2.2.2.2, h.2.2.1, h.2.2.2.2]

theorem add4 {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (a b c d : A) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [h.1, lc G h b, ← h.1]

theorem canc {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x y z : A) :
    G.add (G.add x (G.neg y)) (G.add y z) = G.add x z := by
  rw [h.1, ← h.1 (G.neg y), nl G h, h.2.1]

theorem canc1 {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x y : A) :
    G.add (G.add x (G.neg y)) y = x := by
  rw [h.1, nl G h, h.2.2.1]

theorem canc2 {A : Type} (G : AbGroupData A) (h : IsAbGroup G) (x y : A) :
    G.add (G.add x y) (G.neg y) = x := by
  rw [h.1, h.2.2.2.2, h.2.2.1]

theorem neg0 {A : Type} (G : AbGroupData A) (h : IsAbGroup G) : G.neg G.zero = G.zero := by
  have := h.2.2.2.2 G.zero
  rw [h.2.1] at this; exact this

theorem part1 : ∀ {A B C AU BU CU : Type}
      (GA : AbGroupData A) (GB : AbGroupData B) (GC : AbGroupData C)
      (GAU : AbGroupData AU) (GBU : AbGroupData BU) (GCU : AbGroupData CU)
      (i : A → B) (p : B → C) (iU : AU → BU) (pU : BU → CU)
      (rA : A → AU) (rB : B → BU) (rC : C → CU),
      IsAbGroup GA → IsAbGroup GB → IsAbGroup GC →
      IsAbGroup GAU → IsAbGroup GBU → IsAbGroup GCU →
      IsGroupHom GA GB i → IsGroupHom GB GC p →
      IsGroupHom GAU GBU iU → IsGroupHom GBU GCU pU →
      IsGroupHom GA GAU rA → IsGroupHom GB GBU rB → IsGroupHom GC GCU rC →
      (∀ c : C, ∃ b : B, p b = c) →
      (∀ b : B, p b = GC.zero ↔ ∃ a : A, i a = b) →
      (∀ a1 a2 : AU, iU a1 = iU a2 → a1 = a2) →
      (∀ bU : BU, pU bU = GCU.zero ↔ ∃ aU : AU, iU aU = bU) →
      (∀ a : A, rB (i a) = iU (rA a)) →
      (∀ b : B, rC (p b) = pU (rB b)) →
      (∀ a1 a2 : A, rA a1 = rA a2 → a1 = a2) →
      (∀ aU : AU, ∃ a : A, rA a = aU) →
      (∀ c1 c2 : C, rC c1 = rC c2 → c1 = c2) →
      (∀ cU : CU, ∃ c : C, rC c = cU) →
      (∀ b1 b2 : B, rB b1 = rB b2 → b1 = b2) ∧ (∀ bU : BU, ∃ b : B, rB b = bU) := by
  intro A B C AU BU CU GA GB GC GAU GBU GCU i p iU pU rA rB rC hA hB hC hAU hBU hCU hi hp hiU
    hpU hrA hrB hrC psurj ex iUi exU c1 c2 rAi rAs rCi rCs
  refine ⟨fun b1 b2 e => ?_, fun bU => ?_⟩
  · have e1 : rB (GB.add b1 (GB.neg b2)) = GBU.zero := by
      rw [hrB.2.1, hrB.2.2, e, hBU.2.2.2.2]
    have e2 : p (GB.add b1 (GB.neg b2)) = GC.zero := by
      apply rCi; rw [c2, e1, hpU.1, hrC.1]
    obtain ⟨a, ha⟩ := (ex _).1 e2
    have e3 : rA a = GAU.zero := iUi _ _ (by rw [← c1, ha, e1, hiU.1])
    have e4 : a = GA.zero := rAi _ _ (by rw [e3, hrA.1])
    have : GB.add b1 (GB.neg b2) = GB.zero := by rw [← ha, e4, hi.1]
    exact seq GB hB this
  · obtain ⟨c, hc⟩ := rCs (pU bU)
    obtain ⟨b, hb⟩ := psurj c
    have e1 : pU (GBU.add bU (GBU.neg (rB b))) = GCU.zero := by
      rw [hpU.2.1, hpU.2.2, ← c2, hb, hc, hCU.2.2.2.2]
    obtain ⟨aU, haU⟩ := (exU _).1 e1
    obtain ⟨a, ha⟩ := rAs aU
    refine ⟨GB.add b (i a), ?_⟩
    rw [hrB.2.1, c1, ha, haU, lc GBU hBU, hBU.2.2.2.2, hBU.2.2.1]

theorem part2 : ∀ {R M : Type} (Rg : RingData R) (GM : AbGroupData M)
      (smul : R → M → M) (D : R → R),
      IsCommRing Rg → IsModule Rg GM smul → IsDerivation Rg D →
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.mul r s) p = p1Smul GM smul D r (p1Smul GM smul D s p)) ∧
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.add r s) p =
          (GM.add (p1Smul GM smul D r p).1 (p1Smul GM smul D s p).1,
           GM.add (p1Smul GM smul D r p).2 (p1Smul GM smul D s p).2)) ∧
      (∀ r : R, ∀ m : M, p1Smul GM smul D r (GM.zero, m) = (GM.zero, smul r m)) ∧
      (∀ r : R, ∀ p : M × M, (p1Smul GM smul D r p).1 = smul r p.1) ∧
      (∀ p : M × M, p.1 = GM.zero ↔ ∃ m : M, (GM.zero, m) = p) ∧
      (∀ r : R, ∀ p : R × R,
        p1Triv Rg D (p1Smul ⟨Rg.zero, Rg.add, Rg.neg⟩ Rg.mul D r p) =
          (Rg.mul r (p1Triv Rg D p).1, Rg.mul r (p1Triv Rg D p).2)) ∧
      (∀ q : R × R, ∃ p : R × R, p1Triv Rg D p = q ∧ ∀ p' : R × R, p1Triv Rg D p' = q → p' = p) := by
  intro R M Rg GM smul D hR hM hD
  have hG := hM.1
  have s0 : ∀ r, smul r GM.zero = GM.zero := by
    intro r
    have e : GM.add (smul r GM.zero) (smul r GM.zero) = smul r GM.zero := by
      rw [← hM.2.2.2.2, hG.2.1]
    calc smul r GM.zero
        = GM.add (smul r GM.zero) (GM.add (smul r GM.zero) (GM.neg (smul r GM.zero))) := by
          rw [hG.2.2.2.2, hG.2.2.1]
      _ = GM.add (GM.add (smul r GM.zero) (smul r GM.zero)) (GM.neg (smul r GM.zero)) :=
          (hG.1 _ _ _).symm
      _ = GM.zero := by rw [e, hG.2.2.2.2]
  have sn : ∀ r x, smul r (GM.neg x) = GM.neg (smul r x) := fun r x =>
    invu GM hG (by rw [← hM.2.2.2.2, hG.2.2.2.2, s0])
  let RG : AbGroupData R := ⟨Rg.zero, Rg.add, Rg.neg⟩
  have hRG : IsAbGroup RG := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1⟩
  have ld : ∀ r a b, Rg.mul r (Rg.add a b) = Rg.add (Rg.mul r a) (Rg.mul r b) := by
    intro r a b
    rw [hR.2.2.2.2.2.2.2.1 r, hR.2.2.2.2.2.2.2.2, hR.2.2.2.2.2.2.2.1 a, hR.2.2.2.2.2.2.2.1 b]
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro r s p
    unfold p1Smul
    simp only [hD.2, hM.2.2.2.1, hM.2.2.1]
    rw [hM.2.2.2.2, sn, negadd GM hG, hG.1, hG.2.2.2.1 (GM.neg _) (GM.neg _)]
  · intro r s p
    unfold p1Smul
    simp only [hD.1, hM.2.2.2.1]
    rw [negadd GM hG, add4 GM hG]
  · intro r m
    unfold p1Smul
    simp only [s0]
    rw [neg0 GM hG, hG.2.2.1]
  · intro p
    obtain ⟨p1, p2⟩ := p
    constructor
    · intro e
      exact ⟨p2, by simp only at e; subst e; rfl⟩
    · rintro ⟨m, e⟩
      cases e; rfl
  · intro r p
    refine Prod.ext rfl ?_
    show Rg.add (Rg.add (Rg.mul r p.2) (Rg.neg (Rg.mul (D r) p.1))) (D (Rg.mul r p.1)) =
      Rg.mul r (Rg.add p.2 (D p.1))
    rw [hD.2, ld]
    exact canc RG hRG _ _ _
  · intro q
    refine ⟨(q.1, Rg.add q.2 (Rg.neg (D q.1))), ?_, ?_⟩
    · show (q.1, Rg.add (Rg.add q.2 (Rg.neg (D q.1))) (D q.1)) = q
      rw [show Rg.add (Rg.add q.2 (Rg.neg (D q.1))) (D q.1) = q.2 from canc1 RG hRG _ _]
    · intro p' e
      subst e
      show p' = (p'.1, Rg.add (Rg.add p'.2 (D p'.1)) (Rg.neg (D p'.1)))
      rw [show Rg.add (Rg.add p'.2 (D p'.1)) (Rg.neg (D p'.1)) = p'.2 from canc2 RG hRG _ _]

theorem xy : mulY (mulX psOne) = mulX (mulY psOne) := by
  funext i j; cases i <;> cases j <;> rfl

theorem mzX : mulX psZero = psZero := by
  funext i j; cases i <;> rfl

theorem mzY : mulY psZero = psZero := by
  funext i j; cases j <;> rfl

theorem divX (g h : PS2) (e : mulY g = mulX h) (j : Nat) : g 0 j = 0 := by
  have := congrFun (congrFun e 0) (j+1)
  exact this

theorem recon (g : PS2) (hg : ∀ j, g 0 j = 0) : mulX (shiftX g) = g := by
  funext i j
  cases i
  · exact (hg j).symm
  · rfl

theorem p1ne : psOne 0 0 ≠ 0 := by simp [psOne]

theorem part3 :
    ((∀ phi : PS2 → PS2,
        (∀ f : PS2, InMax f → phi (mulX f) = mulX (phi f)) →
        (∀ f : PS2, InMax f → phi (mulY f) = mulY (phi f)) →
        mulX (shiftX (phi (mulX psOne))) = phi (mulX psOne)) ∧
      shiftX (mulX psOne) = psOne ∧
      (∀ m : PS2, InMax m → m ≠ psOne)) ∧
      ((∀ psi : PS2 × PS2 × PS2 → PS2,
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulX t.1, mulX t.2.1, mulX t.2.2) = mulX (psi t)) →
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulY t.1, mulY t.2.1, mulY t.2.2) = mulY (psi t)) →
        mulX (mulX (shiftX2 (psi (mulX (mulX psOne), psZero, psZero)))) =
          psi (mulX (mulX psOne), psZero, psZero)) ∧
      shiftX2 (Prod.fst (mulX (mulX psOne), psZero, psZero)) = psOne ∧
      (∀ t : PS2 × PS2 × PS2, InP1Max t → Prod.fst t ≠ psOne)) := by
  refine ⟨⟨?_, rfl, ?_⟩, ?_, rfl, ?_⟩
  · intro phi hx hy
    have e : mulY (phi (mulX psOne)) = mulX (phi (mulY psOne)) := by
      rw [← hy (mulX psOne) rfl, xy, hx (mulY psOne) rfl]
    exact recon _ (divX _ _ e)
  · intro m hm e
    unfold InMax at hm; rw [e] at hm; exact p1ne hm
  · intro psi hx hy
    have e1 : psi (mulX (mulX psOne), psZero, psZero) = mulX (psi (mulX psOne, psZero, psZero)) :=
      calc psi (mulX (mulX psOne), psZero, psZero)
          = psi (mulX (mulX psOne), mulX psZero, mulX psZero) := by rw [mzX]
        _ = mulX (psi (mulX psOne, psZero, psZero)) := hx (mulX psOne, psZero, psZero) rfl
    have e2 : mulY (psi (mulX psOne, psZero, psZero)) = mulX (psi (mulY psOne, psZero, psZero)) :=
      calc mulY (psi (mulX psOne, psZero, psZero))
          = psi (mulY (mulX psOne), mulY psZero, mulY psZero) :=
            (hy (mulX psOne, psZero, psZero) rfl).symm
        _ = psi (mulX (mulY psOne), mulX psZero, mulX psZero) := by rw [xy, mzY, mzX]
        _ = mulX (psi (mulY psOne, psZero, psZero)) := hx (mulY psOne, psZero, psZero) rfl
    rw [e1]
    exact congrArg mulX (recon _ (divX _ _ e2))
  · intro t ht e
    unfold InP1Max at ht; rw [e] at ht; exact p1ne ht

theorem main_proof : type_of% @OMA.S_mo_434779.main :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_434779.Proof

theorem OMA.solution : type_of% @OMA.S_mo_434779.main := OMA.S_mo_434779.Proof.main_proof
