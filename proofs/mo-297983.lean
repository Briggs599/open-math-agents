import OMAStatements.S_mo_297983

/-! Own proof of mo-297983 (lane D190). -/

namespace OMA.S_mo_297983.P190

open OMA.S_mo_297983

/-! ### Abelian group and `ℤ`-module algebra -/

section
variable (A : AbGroupData)

theorem neg_zero' : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

theorem add_right_neg' (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem neg_unique' {a b : A.carrier} (h : A.add a b = A.zero) : A.neg a = b := by
  calc A.neg a = A.add (A.neg a) A.zero := (A.add_zero _).symm
    _ = A.add (A.neg a) (A.add a b) := by rw [h]
    _ = A.add (A.add (A.neg a) a) b := (A.add_assoc _ _ _).symm
    _ = b := by rw [A.add_left_neg, A.zero_add]

theorem neg_neg' (a : A.carrier) : A.neg (A.neg a) = a :=
  neg_unique' A (A.add_left_neg a)

theorem add4 (a b c d : A.carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc a c]

theorem neg_add' (a b : A.carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply neg_unique'
  rw [add4, add_right_neg', add_right_neg', A.add_zero]

theorem natSmul_zero' : ∀ n, natSmul A n A.zero = A.zero
  | 0 => rfl
  | n + 1 => by
    show A.add A.zero (natSmul A n A.zero) = A.zero
    rw [natSmul_zero' n, A.add_zero]

theorem natSmul_add_left : ∀ m n (a : A.carrier),
    natSmul A (m + n) a = A.add (natSmul A m a) (natSmul A n a)
  | 0, n, a => by
    rw [Nat.zero_add]
    exact (A.zero_add _).symm
  | m + 1, n, a => by
    rw [Nat.add_right_comm]
    show A.add a (natSmul A (m + n) a) = A.add (A.add a (natSmul A m a)) (natSmul A n a)
    rw [natSmul_add_left m n a, A.add_assoc]

theorem natSmul_add_right : ∀ n (a b : A.carrier),
    natSmul A n (A.add a b) = A.add (natSmul A n a) (natSmul A n b)
  | 0, _, _ => (A.add_zero _).symm
  | n + 1, a, b => by
    show A.add (A.add a b) (natSmul A n (A.add a b)) =
      A.add (A.add a (natSmul A n a)) (A.add b (natSmul A n b))
    rw [natSmul_add_right n, add4]

theorem natSmul_neg : ∀ n (a : A.carrier), natSmul A n (A.neg a) = A.neg (natSmul A n a)
  | 0, _ => (neg_zero' A).symm
  | n + 1, a => by
    show A.add (A.neg a) (natSmul A n (A.neg a)) = A.neg (A.add a (natSmul A n a))
    rw [natSmul_neg n, neg_add']

theorem natSmul_mul : ∀ m n (a : A.carrier), natSmul A (m * n) a = natSmul A m (natSmul A n a)
  | 0, n, a => by
    rw [Nat.zero_mul]
    rfl
  | m + 1, n, a => by
    rw [Nat.add_mul, Nat.one_mul, natSmul_add_left, natSmul_mul m n a, A.add_comm]
    rfl

theorem intSmul_negOfNat : ∀ k (a : A.carrier), intSmul A (Int.negOfNat k) a = A.neg (natSmul A k a)
  | 0, _ => (neg_zero' A).symm
  | _ + 1, _ => rfl

theorem intSmul_mul (m n : Int) (a : A.carrier) :
    intSmul A (m * n) a = intSmul A m (intSmul A n a) := by
  cases m with
  | ofNat m =>
    cases n with
    | ofNat n => exact natSmul_mul A m n a
    | negSucc n =>
      show intSmul A (Int.negOfNat (m * (n + 1))) a = natSmul A m (A.neg (natSmul A (n + 1) a))
      rw [intSmul_negOfNat, natSmul_neg, natSmul_mul]
  | negSucc m =>
    cases n with
    | ofNat n =>
      show intSmul A (Int.negOfNat ((m + 1) * n)) a = A.neg (natSmul A (m + 1) (natSmul A n a))
      rw [intSmul_negOfNat, natSmul_mul]
    | negSucc n =>
      show natSmul A ((m + 1) * (n + 1)) a = A.neg (natSmul A (m + 1) (A.neg (natSmul A (n + 1) a)))
      rw [natSmul_neg, neg_neg', natSmul_mul]

theorem intSmul_add (m : Int) (a b : A.carrier) :
    intSmul A m (A.add a b) = A.add (intSmul A m a) (intSmul A m b) := by
  cases m with
  | ofNat m => exact natSmul_add_right A m a b
  | negSucc m =>
    show A.neg (natSmul A (m + 1) (A.add a b)) =
      A.add (A.neg (natSmul A (m + 1) a)) (A.neg (natSmul A (m + 1) b))
    rw [natSmul_add_right, neg_add']

theorem intSmul_zero (m : Int) : intSmul A m A.zero = A.zero := by
  cases m with
  | ofNat m => exact natSmul_zero' A m
  | negSucc m =>
    show A.neg (natSmul A (m + 1) A.zero) = A.zero
    rw [natSmul_zero', neg_zero']

theorem intSmul_neg_coeff (m : Int) (a : A.carrier) :
    intSmul A (-m) a = A.neg (intSmul A m a) := by
  cases m with
  | ofNat m => exact intSmul_negOfNat A m a
  | negSucc m =>
    show natSmul A (m + 1) a = A.neg (A.neg (natSmul A (m + 1) a))
    rw [neg_neg']

theorem intSmul_one (a : A.carrier) : intSmul A 1 a = a := A.add_zero a

theorem intSmul_negone (a : A.carrier) : intSmul A (-1) a = A.neg a := by
  show A.neg (A.add a A.zero) = A.neg a
  rw [A.add_zero]

/-! ### Chain evaluation -/

theorem eval_append {X : Type} (α : X → A.carrier) :
    ∀ c₁ c₂ : Chain X, evalChain A α (c₁ ++ c₂) = A.add (evalChain A α c₁) (evalChain A α c₂)
  | [], c₂ => (A.zero_add _).symm
  | (m, x) :: rest, c₂ => by
    show A.add (intSmul A m (α x)) (evalChain A α (rest ++ c₂)) =
      A.add (A.add (intSmul A m (α x)) (evalChain A α rest)) (evalChain A α c₂)
    rw [eval_append α rest c₂, A.add_assoc]

theorem eval_scale {X : Type} (α : X → A.carrier) (m : Int) :
    ∀ L : Chain X, evalChain A α (L.map (fun p => (m * p.1, p.2))) = intSmul A m (evalChain A α L)
  | [] => (intSmul_zero A m).symm
  | (n, x) :: rest => by
    show A.add (intSmul A (m * n) (α x)) (evalChain A α (rest.map (fun p => (m * p.1, p.2)))) =
      intSmul A m (A.add (intSmul A n (α x)) (evalChain A α rest))
    rw [eval_scale α m rest, intSmul_add, intSmul_mul]

theorem eval_bind {X Y : Type} (f : X → Chain Y) (α : Y → A.carrier) :
    ∀ c : Chain X, evalChain A α (chainBind f c) = evalChain A (fun x => evalChain A α (f x)) c
  | [] => rfl
  | (m, x) :: rest => by
    show evalChain A α ((f x).map (fun p => (m * p.1, p.2)) ++ chainBind f rest) =
      A.add (intSmul A m (evalChain A α (f x))) (evalChain A (fun x => evalChain A α (f x)) rest)
    rw [eval_append, eval_scale, eval_bind f α rest]

theorem eval_neg {X : Type} (α : X → A.carrier) :
    ∀ c : Chain X, evalChain A α (chainNeg c) = A.neg (evalChain A α c)
  | [] => (neg_zero' A).symm
  | (m, x) :: rest => by
    show A.add (intSmul A (-m) (α x)) (evalChain A α (chainNeg rest)) =
      A.neg (A.add (intSmul A m (α x)) (evalChain A α rest))
    rw [eval_neg α rest, intSmul_neg_coeff, neg_add']

theorem eval_zero_fun {X : Type} : ∀ c : Chain X, evalChain A (fun _ => A.zero) c = A.zero
  | [] => rfl
  | (m, _) :: rest => by
    show A.add (intSmul A m A.zero) (evalChain A (fun _ => A.zero) rest) = A.zero
    rw [intSmul_zero, eval_zero_fun rest, A.add_zero]

end

/-! ### Parts 1 and 2 -/

theorem part1 (M : HandleComplex) (G : GroupData) (A : AbGroupData)
    (f : BarChainMap M G) (k : Nat) :
    (∀ ω : BarTuple G k → A.carrier,
      IsGroupCocycle G A k ω → IsMorseCocycle M A k (pullbackCochain A f k ω)) ∧
    (∀ ω : BarTuple G (k + 1) → A.carrier,
      IsGroupCoboundary G A k ω → IsMorseCoboundary M A k (pullbackCochain A f (k + 1) ω)) := by
  constructor
  · intro ω hω c
    show evalChain A (fun c' => evalChain A ω (f.map k c')) (M.bdry k c) = A.zero
    rw [← eval_bind A (f.map k) ω (M.bdry k c), ← f.comm k c A ω,
      eval_bind A (barBoundary G k) ω (f.map (k + 1) c)]
    have hz : (fun t => evalChain A ω (barBoundary G k t)) = fun _ => A.zero :=
      funext fun t => hω t
    rw [hz, eval_zero_fun]
  · intro ω hω
    obtain ⟨η, hη⟩ := hω
    refine ⟨pullbackCochain A f k η, fun c => ?_⟩
    show evalChain A ω (f.map (k + 1) c) =
      evalChain A (fun c' => evalChain A η (f.map k c')) (M.bdry k c)
    have hω' : ω = fun t => evalChain A η (barBoundary G k t) := funext hη
    rw [hω', ← eval_bind A (barBoundary G k) η (f.map (k + 1) c), f.comm k c A η,
      eval_bind A (f.map k) η (M.bdry k c)]

theorem part2 (M : HandleComplex) (G : GroupData) (A : AbGroupData)
    (f f' : BarChainMap M G) (s : BarChainHomotopy f f')
    (k : Nat) (ω : BarTuple G (k + 1) → A.carrier) (hω : IsGroupCocycle G A (k + 1) ω) :
    IsMorseCoboundary M A k
      (fun c => A.add (pullbackCochain A f' (k + 1) ω c)
                      (A.neg (pullbackCochain A f (k + 1) ω c))) := by
  refine ⟨fun c => evalChain A ω (s.hom k c), fun c => ?_⟩
  have h := s.cond_succ k c A ω
  have h1 : evalChain A ω (chainSub (f'.map (k + 1) c) (f.map (k + 1) c)) =
      A.add (evalChain A ω (f'.map (k + 1) c)) (A.neg (evalChain A ω (f.map (k + 1) c))) := by
    show evalChain A ω (f'.map (k + 1) c ++ chainNeg (f.map (k + 1) c)) = _
    rw [eval_append, eval_neg]
  have h2 : evalChain A ω (chainAdd (chainBind (barBoundary G (k + 1)) (s.hom (k + 1) c))
        (chainBind (s.hom k) (M.bdry k c))) =
      evalChain A (fun c' => evalChain A ω (s.hom k c')) (M.bdry k c) := by
    show evalChain A ω (chainBind (barBoundary G (k + 1)) (s.hom (k + 1) c) ++
      chainBind (s.hom k) (M.bdry k c)) = _
    rw [eval_append, eval_bind, eval_bind]
    have hz : (fun t => evalChain A ω (barBoundary G (k + 1) t)) = fun _ => A.zero :=
      funext fun t => hω t
    rw [hz, eval_zero_fun, A.zero_add]
  show A.add (evalChain A ω (f'.map (k + 1) c)) (A.neg (evalChain A ω (f.map (k + 1) c))) =
    evalChain A (fun c' => evalChain A ω (s.hom k c')) (M.bdry k c)
  rw [← h1, h, h2]

/-! ### Part 3: the explicit 2-handle filling -/

section
variable (A : AbGroupData)

theorem add_left_comm' (a b c : A.carrier) : A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

theorem ac_core (X Y Z W R : A.carrier) :
    A.add (A.add X (A.add (A.neg Y) Z)) (A.add (A.add Y (A.neg W)) R) =
      A.add (A.add X (A.neg W)) (A.add Z R) := by
  rw [A.add_assoc X, A.add_assoc X]
  congr 1
  rw [A.add_comm (A.neg Y) Z, A.add_assoc Z, ← A.add_assoc (A.neg Y),
    ← A.add_assoc (A.neg Y) Y, A.add_left_neg, A.zero_add, ← A.add_assoc Z,
    A.add_comm Z (A.neg W), A.add_assoc]

end

section
variable (G : GroupData)

theorem face0 (a b : G.carrier) (h : 0 < 1 + 2) :
    barFace G (k := 1) ⟨0, h⟩ (pair2 a b) = single1 b := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, hj⟩ => exact absurd hj (by omega)

theorem face1 (a b : G.carrier) (h : 1 < 1 + 2) :
    barFace G (k := 1) ⟨1, h⟩ (pair2 a b) = single1 (G.mul a b) := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, hj⟩ => exact absurd hj (by omega)

theorem face2 (a b : G.carrier) (h : 2 < 1 + 2) :
    barFace G (k := 1) ⟨2, h⟩ (pair2 a b) = single1 a := by
  funext j
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, hj⟩ => exact absurd hj (by omega)

theorem bd_pair (a b : G.carrier) :
    barBoundary G 1 (pair2 a b) =
      [((1 : Int), single1 a), ((-1 : Int), single1 (G.mul a b)), ((1 : Int), single1 b)] := by
  show [(altSign 2, barFace G (k := 1) ⟨2, by decide⟩ (pair2 a b)),
    (altSign 1, barFace G (k := 1) ⟨1, by decide⟩ (pair2 a b)),
    (altSign 0, barFace G (k := 1) ⟨0, by decide⟩ (pair2 a b))] = _
  rw [face2, face1, face0]
  rfl

theorem eval_bd (A : AbGroupData) (α : BarTuple G 1 → A.carrier) (a b : G.carrier) :
    evalChain A α (barBoundary G 1 (pair2 a b)) =
      A.add (α (single1 a)) (A.add (A.neg (α (single1 (G.mul a b))))
        (A.add (α (single1 b)) A.zero)) := by
  rw [bd_pair]
  show A.add (intSmul A 1 (α (single1 a))) (A.add (intSmul A (-1) (α (single1 (G.mul a b))))
    (A.add (intSmul A 1 (α (single1 b))) A.zero)) = _
  rw [intSmul_one, intSmul_negone, intSmul_one]

theorem mul_inv_mul' (a x : G.carrier) : G.mul (G.mul a (G.inv x)) x = a := by
  rw [G.mul_assoc, G.mul_left_inv, G.mul_one]

theorem fill_eval (A : AbGroupData) {H₁ : Type} (φ : H₁ → G.carrier)
    (α : BarTuple G 1 → A.carrier) :
    ∀ (w : List (Bool × H₁)) (acc : G.carrier),
      evalChain A α (chainBind (barBoundary G 1) (fill2Aux G φ acc w)) =
        A.add (A.add (α (single1 acc)) (A.neg (α (single1 (G.mul acc (wordHolonomy G φ w))))))
          (evalChain A α (chainBind (fun e => [((1 : Int), single1 (φ e))]) (wordToChain w)))
  | [], acc => by
    show A.zero = A.add (A.add (α (single1 acc)) (A.neg (α (single1 (G.mul acc G.one))))) A.zero
    rw [G.mul_one, add_right_neg', A.add_zero]
  | (true, e) :: rest, acc => by
    show evalChain A α ((barBoundary G 1 (pair2 acc (φ e))).map (fun p => (1 * p.1, p.2)) ++
        chainBind (barBoundary G 1) (fill2Aux G φ (G.mul acc (φ e)) rest)) =
      A.add (A.add (α (single1 acc))
          (A.neg (α (single1 (G.mul acc (G.mul (φ e) (wordHolonomy G φ rest)))))))
        (evalChain A α ([((1 : Int) * 1, single1 (φ e))] ++
          chainBind (fun e => [((1 : Int), single1 (φ e))]) (wordToChain rest)))
    rw [eval_append, eval_scale, intSmul_one, eval_bd, fill_eval A φ α rest, eval_append,
      ← G.mul_assoc]
    have e1 : evalChain A α [((1 : Int) * 1, single1 (φ e))] = α (single1 (φ e)) := by
      show A.add (intSmul A 1 (α (single1 (φ e)))) A.zero = _
      rw [A.add_zero, intSmul_one]
    rw [e1, A.add_zero]
    exact ac_core A _ _ _ _ _
  | (false, e) :: rest, acc => by
    show evalChain A α ((barBoundary G 1 (pair2 (G.mul acc (G.inv (φ e))) (φ e))).map
          (fun p => (-1 * p.1, p.2)) ++
        chainBind (barBoundary G 1) (fill2Aux G φ (G.mul acc (G.inv (φ e))) rest)) =
      A.add (A.add (α (single1 acc))
          (A.neg (α (single1 (G.mul acc (G.mul (G.inv (φ e)) (wordHolonomy G φ rest)))))))
        (evalChain A α ([((-1 : Int) * 1, single1 (φ e))] ++
          chainBind (fun e => [((1 : Int), single1 (φ e))]) (wordToChain rest)))
    rw [eval_append, eval_scale, intSmul_negone, eval_bd, fill_eval A φ α rest, eval_append,
      mul_inv_mul', ← G.mul_assoc]
    have e1 : evalChain A α [((-1 : Int) * 1, single1 (φ e))] = A.neg (α (single1 (φ e))) := by
      show A.add (intSmul A (-1) (α (single1 (φ e)))) A.zero = _
      rw [A.add_zero, intSmul_negone]
    rw [e1, A.add_zero, neg_add', neg_add', neg_neg', add_left_comm' A (A.neg _)]
    exact ac_core A _ _ _ _ _

theorem fill2_chainEq {H₁ : Type} (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) :
    ChainEq (chainBind (barBoundary G 1) (fill2 G φ w))
      (chainBind (fun e => [((1 : Int), single1 (φ e))]) (wordToChain w)) := by
  intro A α
  show evalChain A α (chainBind (barBoundary G 1) (fill2Aux G φ G.one w)) = _
  rw [fill_eval, hw, G.mul_one, add_right_neg', A.zero_add]

theorem part3b {H₁ : Type} (φ : H₁ → G.carrier) (w : List (Bool × H₁))
    (hw : wordHolonomy G φ w = G.one) (A : AbGroupData) (η : BarTuple G 1 → A.carrier) :
    pullback2Handle G A φ (barCoboundary G A 1 η) w =
      evalChain A (fun e => η (single1 (φ e))) (wordToChain w) := by
  show evalChain A (fun t => evalChain A η (barBoundary G 1 t)) (fill2 G φ w) = _
  rw [← eval_bind A (barBoundary G 1) η, fill2_chainEq G φ w hw A η, eval_bind]
  congr 1
  funext e
  show A.add (intSmul A 1 (η (single1 (φ e)))) A.zero = η (single1 (φ e))
  rw [A.add_zero, intSmul_one]

end

/-! ### Part 4: the torus witness -/

theorem cup_aux : ∀ x0 x1 x2 : Bool × Bool,
    barCoboundary v4Group z2AbGroup 2 v4CupCocycle
      (fun j => if j.val = 0 then x0 else if j.val = 1 then x1 else x2) = false := by
  intro x0 x1 x2
  rcases x0 with ⟨a0, b0⟩
  rcases x1 with ⟨a1, b1⟩
  rcases x2 with ⟨a2, b2⟩
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl

theorem cup_cocycle : IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle := by
  intro t
  have ht : t = fun j => if j.val = 0 then t ⟨0, by decide⟩ else
      if j.val = 1 then t ⟨1, by decide⟩ else t ⟨2, by decide⟩ := by
    funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨_ + 3, hj⟩ => exact absurd hj (by omega)
  rw [ht]
  exact cup_aux _ _ _

theorem bd0 (G : GroupData) (A : AbGroupData) (α : BarTuple G 0 → A.carrier)
    (t : BarTuple G 1) : evalChain A α (barBoundary G 0 t) = A.zero := by
  have hf : ∀ u v : BarTuple G 0, u = v := fun u v => funext fun i => Fin.elim0 i
  show A.add (intSmul A (-1) (α (barFace G (k := 0) ⟨1, by decide⟩ t)))
    (A.add (intSmul A 1 (α (barFace G (k := 0) ⟨0, by decide⟩ t))) A.zero) = A.zero
  rw [hf (barFace G (k := 0) ⟨1, by decide⟩ t) (barFace G (k := 0) ⟨0, by decide⟩ t),
    intSmul_negone, intSmul_one, A.add_zero, A.add_left_neg]

def torusMap : (k : Nat) → torusHandleComplex.cell k → Chain (BarTuple v4Group k)
  | 0, _ => [(1, fun i => Fin.elim0 i)]
  | 1, e => [(1, single1 (torusPhi e))]
  | 2, _ => fill2 v4Group torusPhi torusWord
  | _ + 3, c => Empty.elim c

def torusBCM : BarChainMap torusHandleComplex v4Group where
  map := torusMap
  comm := fun k c => by
    match k, c with
    | 0, c =>
      intro A α
      show evalChain A α (chainBind (barBoundary v4Group 0) [(1, single1 (torusPhi c))]) =
        evalChain A α []
      rw [eval_bind]
      show A.add (intSmul A 1 (evalChain A α (barBoundary v4Group 0 (single1 (torusPhi c)))))
        A.zero = A.zero
      rw [bd0, intSmul_zero, A.add_zero]
    | 1, _ =>
      exact fill2_chainEq v4Group torusPhi torusWord rfl
    | _ + 2, c => exact Empty.elim c

theorem torus_eval (β : Bool → Bool) :
    evalChain z2AbGroup β (wordToChain torusWord) = false := by
  show z2AbGroup.add (intSmul z2AbGroup 1 (β false))
    (z2AbGroup.add (intSmul z2AbGroup 1 (β true))
      (z2AbGroup.add (intSmul z2AbGroup (-1) (β false))
        (z2AbGroup.add (intSmul z2AbGroup (-1) (β true)) z2AbGroup.zero))) = false
  generalize β false = b0
  generalize β true = b1
  cases b0 <;> cases b1 <;> rfl

theorem part4 :
    wordHolonomy v4Group torusPhi torusWord = v4Group.one ∧
    IsGroupCocycle v4Group z2AbGroup 2 v4CupCocycle ∧
    ∃ f : BarChainMap torusHandleComplex v4Group,
      (∀ e : Bool, f.map 1 e = [(1, single1 (torusPhi e))]) ∧
      pullbackCochain z2AbGroup f 2 v4CupCocycle () = true ∧
      ¬ IsMorseCoboundary torusHandleComplex z2AbGroup 1
          (pullbackCochain z2AbGroup f 2 v4CupCocycle) := by
  refine ⟨rfl, cup_cocycle, torusBCM, fun _ => rfl, rfl, fun hcb => ?_⟩
  obtain ⟨β, hβ⟩ := hcb
  have h : true = evalChain z2AbGroup β (wordToChain torusWord) := hβ ()
  exact Bool.noConfusion (h.trans (torus_eval β))

end OMA.S_mo_297983.P190

open OMA.S_mo_297983 OMA.S_mo_297983.P190 in
theorem OMA.solution : type_of% @OMA.S_mo_297983.main := by
  refine ⟨fun M G A f k => part1 M G A f k, fun M G A f f' s k ω hω => part2 M G A f f' s k ω hω,
    fun G H₁ φ w hw => ⟨fill2_chainEq G φ w hw, fun A η => part3b G φ w hw A η⟩, part4⟩
