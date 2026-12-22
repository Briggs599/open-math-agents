import OMAStatements.S_mo_473188

/-! Own proof of mo-473188 (lane D231). -/

namespace OMA.S_mo_473188.P231
open OMA.S_mo_473188

/-! ## Part 1 and Part 4: cohomology -/

theorem cohomMap_zero {A B : CochainComplex} (φ : CochainMap A B) (n : Int) :
    cohomMap φ n (cohomZero A n) = cohomZero B n :=
  congrArg (Quot.mk (CoboundaryRel B n)) (Subtype.ext (φ.f n).map_zero)

theorem part1 (A B : CochainComplex) (φ : CochainMap A B) (hA : SupportedNonNeg A) (hB : SupportedNonPos B)
    (n : Int) (hn : n ≠ 0) (c : Cohom A n) : cohomMap φ n c = cohomZero B n := by
  rcases Int.lt_or_gt_of_ne hn with h | h
  · rw [hA n h c]; exact cohomMap_zero φ n
  · exact hB n h _

theorem single_vanish (k n : Int) (h : n ≠ k) : CohomVanishesAt (singleDegComplex k) n := by
  intro c
  induction c using Quot.ind with
  | mk x =>
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    have : ∀ a b : ((singleDegComplex k).obj n).Carrier, a = b := by
      show ∀ a b : (if n = k then intAbGroup else zeroAbGroup).Carrier, a = b
      rw [if_neg h]
      intro a b; rfl
    exact this _ _

def cm1 : Cohom (singleDegComplex (-1)) (-1) :=
  Quot.mk _ ⟨(1 : Int), rfl⟩

def inv1 : Cohom (singleDegComplex (-1)) (-1) → Int :=
  Quot.lift (fun x => (show Int from x.1)) (fun x y ⟨w, hw⟩ => by
    obtain ⟨a, _⟩ := x
    obtain ⟨b, _⟩ := y
    change Int at a b
    have h' : (0 : Int) = a + -b := hw
    show a = b
    omega)

def cp1 : Cohom (singleDegComplex 1) 1 :=
  Quot.mk _ ⟨(1 : Int), rfl⟩

def invp1 : Cohom (singleDegComplex 1) 1 → Int :=
  Quot.lift (fun x => (show Int from x.1)) (fun x y ⟨w, hw⟩ => by
    obtain ⟨a, _⟩ := x
    obtain ⟨b, _⟩ := y
    change Int at a b
    have h' : (0 : Int) = a + -b := hw
    show a = b
    omega)

theorem part4 :
    ((SupportedNonPos (singleDegComplex (-1)) ∧
        ∃ c : Cohom (singleDegComplex (-1)) (-1),
          cohomMap (idCochainMap (singleDegComplex (-1))) (-1) c ≠
            cohomZero (singleDegComplex (-1)) (-1)) ∧
      (SupportedNonNeg (singleDegComplex 1) ∧
        ∃ c : Cohom (singleDegComplex 1) 1,
          cohomMap (idCochainMap (singleDegComplex 1)) 1 c ≠
            cohomZero (singleDegComplex 1) 1)) :=
  ⟨⟨fun n hn => single_vanish (-1) n (by omega), cm1, fun h => by
      have := congrArg inv1 h
      exact absurd this (by decide)⟩,
   ⟨fun n hn => single_vanish 1 n (by omega), cp1, fun h => by
      have := congrArg invp1 h
      exact absurd this (by decide)⟩⟩
/-! ## Part 2: Hattori-Stallings trace -/

section HS
variable (R : RingStruct)

theorem r_add4 (a b c d : R.Carrier) : R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b, R.add_comm b c, R.add_assoc c, ← R.add_assoc]

theorem r_add_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at this

theorem r_mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply r_add_cancel R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

theorem rs_add (n : Nat) (F G : Fin n → R.Carrier) :
    ringFinSum R n (fun i => R.add (F i) (G i)) = R.add (ringFinSum R n F) (ringFinSum R n G) := by
  induction n with
  | zero => exact (R.zero_add R.zero).symm
  | succ n ih =>
    show R.add (ringFinSum R n (fun i => R.add (F i.castSucc) (G i.castSucc))) (R.add (F (Fin.last n)) (G (Fin.last n))) =
      R.add (R.add (ringFinSum R n (fun i => F i.castSucc)) (F (Fin.last n)))
        (R.add (ringFinSum R n (fun i => G i.castSucc)) (G (Fin.last n)))
    rw [ih, r_add4]

theorem rs_zero (n : Nat) : ringFinSum R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show R.add (ringFinSum R n (fun _ => R.zero)) R.zero = R.zero
    rw [ih, R.add_zero]

theorem rs_congr (n : Nat) (F G : Fin n → R.Carrier) (h : ∀ i, F i = G i) :
    ringFinSum R n F = ringFinSum R n G := by
  rw [show F = G from funext h]

theorem rs_swap (n m : Nat) (F : Fin n → Fin m → R.Carrier) :
    ringFinSum R n (fun i => ringFinSum R m (F i)) = ringFinSum R m (fun j => ringFinSum R n (fun i => F i j)) := by
  induction n with
  | zero => exact (rs_zero R m).symm
  | succ n ih =>
    show R.add (ringFinSum R n (fun i => ringFinSum R m (F i.castSucc))) (ringFinSum R m (F (Fin.last n))) = _
    rw [ih (fun i => F i.castSucc), ← rs_add]
    rfl

theorem rs_rel (n : Nat) (F G : Fin n → R.Carrier) (h : ∀ i, HH0Rel R (F i) (G i)) :
    HH0Rel R (ringFinSum R n F) (ringFinSum R n G) := by
  induction n with
  | zero => exact HH0Rel.refl _
  | succ n ih => exact HH0Rel.add_congr (ih _ _ (fun i => h _)) (h _)

theorem mfs_reg (n : Nat) (F : Fin n → R.Carrier) : modFinSum R (regLeftMod R) n F = ringFinSum R n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show R.add (modFinSum R (regLeftMod R) n (fun i => F i.castSucc)) (F (Fin.last n)) = _
    rw [ih]; rfl

theorem modhom_zero {M N : LeftMod R} (θ : ModHom R M N) : θ.toFun M.zero = N.zero := by
  have h := θ.map_add M.zero M.zero
  rw [M.add_zero] at h
  have := congrArg (N.add (N.neg (θ.toFun M.zero))) h
  rwa [← N.add_assoc, N.add_left_neg, N.zero_add, eq_comm] at this

theorem modhom_sum {M N : LeftMod R} (θ : ModHom R M N) (n : Nat) (v : Fin n → M.Carrier) :
    θ.toFun (modFinSum R M n v) = modFinSum R N n (fun i => θ.toFun (v i)) := by
  induction n with
  | zero => exact modhom_zero R θ
  | succ n ih =>
    show θ.toFun (M.add (modFinSum R M n (fun i => v i.castSucc)) (v (Fin.last n))) = _
    rw [θ.map_add, ih]; rfl

/-- a functional is determined by a dual basis -/
theorem expandL {M : LeftMod R} (B : DualBasis R M) (θ : ModHom R M (regLeftMod R)) (x : M.Carrier) :
    θ.toFun x = ringFinSum R B.rank (fun i => R.mul ((B.coord i).toFun x) (θ.toFun (B.basis i))) := by
  conv => lhs; rw [← B.recon x]
  rw [modhom_sum]
  exact (mfs_reg R _ _).trans (rs_congr R _ _ _ (fun i => θ.map_smul _ _))

theorem cyclic (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N) (f : ModHom R M N) (g : ModHom R N M) :
    hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f) := by
  apply Quot.sound
  show HH0Rel R (ringFinSum R BN.rank (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))))
    (ringFinSum R BM.rank (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i)))))
  have e1 : ∀ j, (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j))) =
      ringFinSum R BM.rank (fun i => R.mul ((BM.coord i).toFun (g.toFun (BN.basis j)))
        ((BN.coord j).toFun (f.toFun (BM.basis i)))) :=
    fun j => expandL R BM (modHomComp R (BN.coord j) f) (g.toFun (BN.basis j))
  have e2 : ∀ i, (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i))) =
      ringFinSum R BN.rank (fun j => R.mul ((BN.coord j).toFun (f.toFun (BM.basis i)))
        ((BM.coord i).toFun (g.toFun (BN.basis j)))) :=
    fun i => expandL R BN (modHomComp R (BM.coord i) g) (f.toFun (BM.basis i))
  rw [rs_congr R _ _ _ e1, rs_congr R _ _ _ e2, rs_swap R BM.rank BN.rank]
  exact rs_rel R _ _ _ (fun j => rs_rel R _ _ _ (fun i => HH0Rel.comm _ _))

theorem part2a (M : LeftMod R) (B B' : DualBasis R M) (f g : ModHom R M M) :
    hsTrace R M B (modHomZero R M M) = hh0Zero R ∧
      hsTrace R M B (modHomAdd R f g) = hh0Add R (hsTrace R M B f) (hsTrace R M B g) ∧
      hsTrace R M B f = hsTrace R M B' f := by
  refine ⟨?_, ?_, cyclic R M M B' B f (modHomId R M)⟩
  · show hh0Mk R (ringFinSum R B.rank (fun i => (B.coord i).toFun M.zero)) = hh0Mk R R.zero
    exact congrArg (hh0Mk R) ((rs_congr R _ _ _ (fun i => modhom_zero R (B.coord i))).trans (rs_zero R _))
  · show hh0Mk R (ringFinSum R B.rank (fun i => (B.coord i).toFun (M.add (f.toFun (B.basis i)) (g.toFun (B.basis i))))) =
      hh0Mk R (R.add (ringFinSum R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i))))
        (ringFinSum R B.rank (fun i => (B.coord i).toFun (g.toFun (B.basis i)))))
    exact congrArg (hh0Mk R) ((rs_congr R _ _ _ (fun i => (B.coord i).map_add _ _)).trans (rs_add R _ _ _))

end HS

/-! ## Part 3: `M₂(ℤ)` -/

def trI (m : Mat2) : Int := m.a + m.d

theorem trI_rel {x y : mat2Ring.Carrier} (h : HH0Rel mat2Ring x y) : trI x = trI y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 =>
    show (_ + _) + (_ + _) = (_ + _) + (_ + _)
    unfold trI at ih1 ih2
    omega
  | comm a b =>
    show (a.a * b.a + a.b * b.c) + (a.c * b.b + a.d * b.d) = (b.a * a.a + b.b * a.c) + (b.c * a.b + b.d * a.d)
    rw [Int.mul_comm b.a a.a, Int.mul_comm b.b a.c, Int.mul_comm b.c a.b, Int.mul_comm b.d a.d]
    omega

def trHH : HH0 mat2Ring → Int := Quot.lift trI (fun _ _ h => trI_rel h)

theorem part3 : (∃ x y : mat2Ring.Carrier, mat2Ring.mul x y ≠ mat2Ring.mul y x) ∧
    hsTrace mat2Ring (regLeftMod mat2Ring) mat2RegDualBasis
      (modHomId mat2Ring (regLeftMod mat2Ring)) ≠ hh0Zero mat2Ring := by
  refine ⟨⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h => ?_⟩, fun h => ?_⟩
  · have := congrArg Mat2.a h
    exact absurd this (by decide)
  · have := congrArg trHH h
    exact absurd this (by decide)

theorem full : type_of% @OMA.S_mo_473188.main :=
  ⟨fun A B φ hA hB n hn c => part1 A B φ hA hB n hn c, fun R M B B' f g => part2a R M B B' f g,
    fun R M N BM BN f g => cyclic R M N BM BN f g, part3, part4⟩

end OMA.S_mo_473188.P231

theorem OMA.solution : type_of% @OMA.S_mo_473188.main := OMA.S_mo_473188.P231.full
