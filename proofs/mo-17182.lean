import OMAStatements.S_mo_17182

/-!
# Proof of mo-17182 (D168, own work)

A local `Lean.Grind.CommRing` instance on the carrier of `FieldCharNe23` lets `grind` do the
scalar algebra. Part 2: `End = Alt + Sym` via `u, v |-> (1/2)(s(u, f v) -+ s(v, f u))` with inverse
through `sharp`; cubic forms via `alpha(u, v) = sharp(-C(u, v, .))` and cyclic symmetrisation
`(1/3)(T + T + T)`. Part 3: `sl_2` with the trace form; Vogel criteria from the `ad h` eigenvalue
equations (using `2 != 0`). Parts 5-7: an injective linear map `K^m -> K^k` forces `m <= k`
(elimination induction), applied to the split injections and equivalences. Part 4 by `decide`.
-/

namespace OMA.mo_17182_proof

open OMA.S_mo_17182

section Ring

variable (K : FieldCharNe23)

def natC : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (natC n) K.one

def intC : Int → K.carrier
  | Int.ofNat n => natC K n
  | Int.negSucc n => K.neg (natC K (n + 1))

def pw (a : K.carrier) : Nat → K.carrier
  | 0 => K.one
  | n + 1 => K.mul (pw a n) a

theorem k_add_zero (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem k_add_neg (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

theorem k_mul_one (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem k_right_distrib (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem k_cancel {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have h2 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h2
  exact h2

theorem k_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero := by
  apply k_cancel K (a := K.mul K.zero a)
  rw [← k_right_distrib, K.zero_add, k_add_zero]

theorem k_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm, k_zero_mul]

theorem k_neg_unique {a b : K.carrier} (h : K.add a b = K.zero) : b = K.neg a := by
  apply k_cancel K (a := a)
  rw [h, k_add_neg]

theorem k_neg_neg (a : K.carrier) : K.neg (K.neg a) = a :=
  (k_neg_unique K (K.add_left_neg a)).symm

theorem k_neg_zero : K.neg K.zero = K.zero :=
  (k_neg_unique K (K.zero_add K.zero)).symm

theorem k_neg_mul (a b : K.carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  apply k_neg_unique
  rw [← k_right_distrib, k_add_neg, k_zero_mul]

instance instAddK : Add K.carrier := ⟨K.add⟩
instance instMulK : Mul K.carrier := ⟨K.mul⟩
instance instNegK : Neg K.carrier := ⟨K.neg⟩
instance instSubK : Sub K.carrier := ⟨fun a b => K.add a (K.neg b)⟩
instance instNatCastK : NatCast K.carrier := ⟨natC K⟩
instance instIntCastK : IntCast K.carrier := ⟨intC K⟩
instance instOfNatK (n : Nat) : OfNat K.carrier n := ⟨natC K n⟩
instance instNSMulK : SMul Nat K.carrier := ⟨fun n a => K.mul (natC K n) a⟩
instance instZSMulK : SMul Int K.carrier := ⟨fun i a => K.mul (intC K i) a⟩
instance instPowK : HPow K.carrier Nat K.carrier := ⟨pw K⟩

theorem natC_one : natC K 1 = K.one := K.zero_add K.one

theorem intC_neg (i : Int) : intC K (-i) = K.neg (intC K i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact (k_neg_zero K).symm
    | succ n => rfl
  | negSucc n => exact (k_neg_neg K _).symm

instance instCommRingK : Lean.Grind.CommRing K.carrier where
  add_zero := fun a => k_add_zero K a
  add_comm := fun a b => K.add_comm a b
  add_assoc := fun a b c => K.add_assoc a b c
  mul_assoc := fun a b c => K.mul_assoc a b c
  mul_one := fun a => by
    show K.mul a (natC K 1) = a
    rw [natC_one, k_mul_one]
  one_mul := fun a => by
    show K.mul (natC K 1) a = a
    rw [natC_one, K.one_mul]
  left_distrib := fun a b c => K.left_distrib a b c
  right_distrib := fun a b c => k_right_distrib K a b c
  zero_mul := fun a => k_zero_mul K a
  mul_zero := fun a => k_mul_zero K a
  pow_zero := fun a => by
    show K.one = natC K 1
    rw [natC_one]
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => by
    show natC K (n + 1) = K.add (natC K n) (natC K 1)
    rw [natC_one]
    rfl
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun a => K.add_left_neg a
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show K.mul (intC K (-i)) a = K.neg (K.mul (intC K i) a)
    rw [intC_neg, k_neg_mul]
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => intC_neg K i
  mul_comm := fun a b => K.mul_comm a b

theorem eK_add (a b : K.carrier) : K.add a b = a + b := rfl
theorem eK_mul (a b : K.carrier) : K.mul a b = a * b := rfl
theorem eK_neg (a : K.carrier) : K.neg a = -a := rfl
theorem eK_zero : K.zero = (0 : K.carrier) := rfl
theorem eK_one : K.one = (1 : K.carrier) := (natC_one K).symm

end Ring

end OMA.mo_17182_proof
namespace OMA.mo_17182_proof

open OMA.S_mo_17182

section Lin

variable {K : FieldCharNe23}

def zeroV (K : FieldCharNe23) (n : Nat) : Vec K n := fun _ => K.zero

theorem smul_zeroK (n : Nat) (u : Vec K n) : vecSmul K K.zero u = zeroV K n := by
  funext i
  exact k_zero_mul K (u i)

theorem lin_zero {m n : Nat} (T : LinMap K m n) : T.toFun (zeroV K m) = zeroV K n := by
  have h := T.map_smul K.zero (zeroV K m)
  rw [smul_zeroK, smul_zeroK] at h
  exact h

theorem lin_comb {m n : Nat} (T : LinMap K m n) (u v : Vec K m) (c : K.carrier) :
    T.toFun (vecAdd K u (vecSmul K c v)) = vecAdd K (T.toFun u) (vecSmul K c (T.toFun v)) := by
  rw [T.map_add, T.map_smul]

def skipF {k : Nat} (j : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

def incF {m : Nat} (v : Vec K m) : Vec K (m + 1) :=
  fun i => if h : i.val < m then v ⟨i.val, h⟩ else K.zero

def basisLast (K : FieldCharNe23) (m : Nat) : Vec K (m + 1) :=
  fun i => if i.val = m then K.one else K.zero

theorem incF_add {m : Nat} (u v : Vec K m) : incF (vecAdd K u v) = vecAdd K (incF u) (incF v) := by
  funext i
  show (if h : i.val < m then K.add (u ⟨i.val, h⟩) (v ⟨i.val, h⟩) else K.zero) =
    K.add (if h : i.val < m then u ⟨i.val, h⟩ else K.zero) (if h : i.val < m then v ⟨i.val, h⟩ else K.zero)
  by_cases h : i.val < m
  · rw [dif_pos h, dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, dif_neg h, K.zero_add]

theorem incF_smul {m : Nat} (c : K.carrier) (u : Vec K m) :
    incF (vecSmul K c u) = vecSmul K c (incF u) := by
  funext i
  show (if h : i.val < m then K.mul c (u ⟨i.val, h⟩) else K.zero) =
    K.mul c (if h : i.val < m then u ⟨i.val, h⟩ else K.zero)
  by_cases h : i.val < m
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h, k_mul_zero]

/-- The eliminated map used in the dimension argument. -/
def elimMap {m k : Nat} (T : LinMap K (m + 1) (k + 1)) (j : Fin (k + 1)) : LinMap K m k where
  toFun := fun v i =>
    K.add (T.toFun (incF v) (skipF j i))
      (K.neg (K.mul (K.mul (T.toFun (incF v) j) (K.inv (T.toFun (basisLast K m) j)))
        (T.toFun (basisLast K m) (skipF j i))))
  map_add := fun u v => by
    funext i
    rw [incF_add, T.map_add]
    show K.add (K.add _ _) (K.neg (K.mul (K.mul (K.add _ _) _) _)) =
      K.add (K.add _ (K.neg _)) (K.add _ (K.neg _))
    simp only [eK_add, eK_mul, eK_neg]
    grind
  map_smul := fun c u => by
    funext i
    rw [incF_smul, T.map_smul]
    show K.add (K.mul c _) (K.neg (K.mul (K.mul (K.mul c _) _) _)) =
      K.mul c (K.add _ (K.neg _))
    simp only [eK_add, eK_mul, eK_neg]
    grind

theorem inj_le : ∀ (m k : Nat) (T : LinMap K m k),
    (∀ u, T.toFun u = zeroV K k → u = zeroV K m) → m ≤ k := by
  intro m
  induction m with
  | zero => intro k _ _; exact Nat.zero_le k
  | succ m ih =>
    intro k T hT
    have hw : T.toFun (basisLast K m) ≠ zeroV K k := by
      intro h
      have h2 := congrFun (hT _ h) ⟨m, Nat.lt_succ_self m⟩
      have h3 : basisLast K m ⟨m, Nat.lt_succ_self m⟩ = K.one := if_pos rfl
      rw [h3] at h2
      exact K.zero_ne_one h2.symm
    have hj : ∃ j : Fin k, T.toFun (basisLast K m) j ≠ K.zero := by
      apply Classical.byContradiction
      intro hn
      apply hw
      funext j
      apply Classical.byContradiction
      intro hj
      exact hn ⟨j, hj⟩
    obtain ⟨j, hjne⟩ := hj
    cases k with
    | zero => exact absurd j.isLt (Nat.not_lt_zero _)
    | succ k =>
      have hinv : K.mul (T.toFun (basisLast K m) j) (K.inv (T.toFun (basisLast K m) j)) = K.one :=
        K.mul_inv_cancel _ hjne
      have hle := ih k (elimMap T j) (fun v hv => by
        -- c := y_j / w_j ; show T(incF v - c e) = 0
        have hz : vecAdd K (incF v) (vecSmul K (K.neg (K.mul (T.toFun (incF v) j)
            (K.inv (T.toFun (basisLast K m) j)))) (basisLast K m)) = zeroV K (m + 1) := by
          apply hT
          rw [lin_comb]
          funext i
          show K.add (T.toFun (incF v) i) (K.mul (K.neg (K.mul (T.toFun (incF v) j)
            (K.inv (T.toFun (basisLast K m) j)))) (T.toFun (basisLast K m) i)) = K.zero
          by_cases hij : i.val = j.val
          · have e : i = j := Fin.ext hij
            subst e
            simp only [eK_add, eK_mul, eK_neg, eK_zero, eK_one] at hinv ⊢
            grind
          · have hi' : ∃ i' : Fin k, skipF j i' = i := by
              by_cases hlt : i.val < j.val
              · refine ⟨⟨i.val, by omega⟩, ?_⟩
                apply Fin.ext
                show (if i.val < j.val then (⟨i.val, _⟩ : Fin (k + 1)) else ⟨i.val + 1, _⟩).val = i.val
                rw [if_pos hlt]
              · refine ⟨⟨i.val - 1, by have := i.isLt; have := j.isLt; omega⟩, ?_⟩
                apply Fin.ext
                show (if i.val - 1 < j.val then (⟨i.val - 1, _⟩ : Fin (k + 1)) else ⟨i.val - 1 + 1, _⟩).val = i.val
                rw [if_neg (by omega)]
                show i.val - 1 + 1 = i.val
                omega
            obtain ⟨i', hi'⟩ := hi'
            have h1 := congrFun hv i'
            have h2 : K.add (T.toFun (incF v) (skipF j i')) (K.neg (K.mul (K.mul (T.toFun (incF v) j)
                (K.inv (T.toFun (basisLast K m) j))) (T.toFun (basisLast K m) (skipF j i')))) = K.zero := h1
            rw [hi'] at h2
            simp only [eK_add, eK_mul, eK_neg, eK_zero] at h2 ⊢
            grind
        have hm := congrFun hz ⟨m, Nat.lt_succ_self m⟩
        have e1 : incF v ⟨m, Nat.lt_succ_self m⟩ = K.zero := dif_neg (Nat.lt_irrefl m)
        have e2 : basisLast K m ⟨m, Nat.lt_succ_self m⟩ = K.one := if_pos rfl
        have hm2 : K.add (incF v ⟨m, Nat.lt_succ_self m⟩) (K.mul (K.neg (K.mul (T.toFun (incF v) j)
            (K.inv (T.toFun (basisLast K m) j)))) (basisLast K m ⟨m, Nat.lt_succ_self m⟩)) = K.zero := hm
        rw [e1, e2] at hm2
        funext i
        have hi := congrFun hz ⟨i.val, by have := i.isLt; omega⟩
        have e3 : incF v ⟨i.val, by have := i.isLt; omega⟩ = v i := dif_pos i.isLt
        have e4 : basisLast K m ⟨i.val, by have := i.isLt; omega⟩ = K.zero :=
          if_neg (by have := i.isLt; show i.val ≠ m; omega)
        have hi2 : K.add (incF v ⟨i.val, by have := i.isLt; omega⟩) (K.mul (K.neg (K.mul (T.toFun (incF v) j)
            (K.inv (T.toFun (basisLast K m) j)))) (basisLast K m ⟨i.val, by have := i.isLt; omega⟩)) = K.zero := hi
        rw [e3, e4] at hi2
        show v i = K.zero
        simp only [eK_add, eK_mul, eK_neg, eK_zero, eK_one] at hm2 hi2 ⊢
        grind)
      omega

def lcomp {a b c : Nat} (g : LinMap K b c) (f : LinMap K a b) : LinMap K a c where
  toFun := fun u => g.toFun (f.toFun u)
  map_add := fun u v => by rw [f.map_add, g.map_add]
  map_smul := fun c u => by rw [f.map_smul, g.map_smul]

theorem split_inj {m k : Nat} (s : LinSplitInj K m k) (u : Vec K m)
    (h : s.incl.toFun u = zeroV K k) : u = zeroV K m := by
  have h2 := s.retr_incl u
  rw [h, lin_zero] at h2
  exact h2.symm

theorem equiv_inv_inj {a b : Nat} (e : LinEquiv K a b) (v : Vec K b)
    (h : e.invMap.toFun v = zeroV K a) : v = zeroV K b := by
  have h2 := e.right_inv v
  rw [h, lin_zero] at h2
  exact h2.symm

theorem split_le {m k : Nat} (s : LinSplitInj K m k) : m ≤ k :=
  inj_le m k s.incl (split_inj s)

theorem split_equiv_le {m a b : Nat} (s : LinSplitInj K m b) (e : LinEquiv K a b) : m ≤ a :=
  inj_le m a (lcomp e.invMap s.incl) (fun u h => split_inj s u (equiv_inv_inj e _ h))

end Lin

/-! ## Concrete parts -/

def ratField : FieldCharNe23 where
  carrier := Rat
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a⁻¹
  decEq := inferInstance
  add_assoc := fun a b c => by grind
  zero_add := fun a => by grind
  add_comm := fun a b => by grind
  add_left_neg := fun a => by grind
  mul_assoc := fun a b c => by grind
  one_mul := fun a => by grind
  mul_comm := fun a b => by grind
  left_distrib := fun a b c => by grind
  zero_ne_one := by decide
  mul_inv_cancel := fun (a : Rat) (h : a ≠ 0) => by
    show a * a⁻¹ = 1
    grind
  two_ne_zero := by show (1 : Rat) + 1 ≠ 0; grind
  three_ne_zero := by show (1 : Rat) + 1 + 1 ≠ 0; grind

theorem part4 :
    (hilb2Hodge K3Hodge).dim 0 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 1 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 2 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 3 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 4 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 2 = 232 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem part5 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : D.hodge.dim 0 2 < D.hodge.dim 2 2) : ¬ VogelDerivedSimple1 D := by
  intro hv
  obtain ⟨e⟩ := hv 2
  have := split_equiv_le (D.omega2Summand 2) e
  omega

theorem part6 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (hD : D.hodge = hilb2Hodge K3Hodge) : 232 ≤ D.extTT 2 ∧ ¬ VogelDerivedSimple1 D := by
  have h22 : D.hodge.dim 2 2 = 232 := by rw [hD]; decide
  have h02 : D.hodge.dim 0 2 = 1 := by rw [hD]; decide
  refine ⟨?_, part5 K D (by omega)⟩
  have := split_le (D.omega2Summand 2)
  omega

theorem part7 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : 2 ≤ D.h1S3T) : ¬ VogelDerivedSimple2 D := by
  intro hv
  obtain ⟨e⟩ := hv
  have := split_equiv_le D.sym3Summand e
  omega

end OMA.mo_17182_proof
namespace OMA.mo_17182_proof

open OMA.S_mo_17182

section Split

variable {K : FieldCharNe23} {n : Nat}

theorem bilin_ext {B₁ B₂ : BilinForm K n} (h : ∀ u v, B₁.eval u v = B₂.eval u v) : B₁ = B₂ := by
  cases B₁ with
  | mk e₁ a₁ s₁ a₂ s₂ =>
    cases B₂ with
    | mk e₂ b₁ t₁ b₂ t₂ =>
      have e : e₁ = e₂ := funext fun u => funext fun v => h u v
      subst e
      rfl

theorem alt2_ext {A₁ A₂ : Alt2Form K n} (h : ∀ u v, A₁.toBilin.eval u v = A₂.toBilin.eval u v) :
    A₁ = A₂ := by
  cases A₁ with
  | mk b₁ p₁ =>
    cases A₂ with
    | mk b₂ p₂ =>
      have e : b₁ = b₂ := bilin_ext h
      subst e
      rfl

theorem sym2_ext {A₁ A₂ : Sym2Form K n} (h : ∀ u v, A₁.toBilin.eval u v = A₂.toBilin.eval u v) :
    A₁ = A₂ := by
  cases A₁ with
  | mk b₁ p₁ =>
    cases A₂ with
    | mk b₂ p₂ =>
      have e : b₁ = b₂ := bilin_ext h
      subst e
      rfl

theorem sym3_ext {C₁ C₂ : Sym3Form K n} (h : ∀ u v w, C₁.eval u v w = C₂.eval u v w) : C₁ = C₂ := by
  cases C₁ with
  | mk e₁ a₁ s₁ y₁ z₁ =>
    cases C₂ with
    | mk e₂ a₂ s₂ y₂ z₂ =>
      have e : e₁ = e₂ := funext fun u => funext fun v => funext fun w => h u v w
      subst e
      rfl

theorem linmap_ext {m k : Nat} {f g : LinMap K m k} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f with
  | mk f₁ a₁ s₁ =>
    cases g with
    | mk g₁ a₂ s₂ =>
      have e : f₁ = g₁ := funext h
      subst e
      rfl

variable (S : SymplecticSpace K n)

theorem sig_skew (u v : Vec K n) : S.form.eval u v = K.neg (S.form.eval v u) := by
  have h := S.alt (vecAdd K u v)
  rw [S.form.add_left, S.form.add_right, S.form.add_right, S.alt u, S.alt v] at h
  have h2 : K.add (S.form.eval u v) (S.form.eval v u) = K.zero := by
    simp only [eK_add, eK_zero] at h ⊢
    grind
  apply k_neg_unique K
  rw [K.add_comm]
  exact h2

/-- `sharp` applied to a linear functional, with its defining property. -/
theorem form_sharp' (α : Vec K n → K.carrier)
    (ha : ∀ u v, α (vecAdd K u v) = K.add (α u) (α v))
    (hs : ∀ c u, α (vecSmul K c u) = K.mul c (α u)) (u : Vec K n) :
    S.form.eval u (S.sharp α) = α u := S.form_sharp α ha hs u

def halfK (K : FieldCharNe23) : K.carrier := K.inv (K.add K.one K.one)
def thirdK (K : FieldCharNe23) : K.carrier := K.inv (K.add (K.add K.one K.one) K.one)

theorem half_spec : (1 + 1 : K.carrier) * halfK K = 1 := by
  have h : K.mul (K.add K.one K.one) (halfK K) = K.one := K.mul_inv_cancel _ K.two_ne_zero
  simp only [eK_add, eK_mul, eK_one] at h
  exact h

theorem third_spec : (1 + 1 + 1 : K.carrier) * thirdK K = 1 := by
  have h : K.mul (K.add (K.add K.one K.one) K.one) (thirdK K) = K.one :=
    K.mul_inv_cancel _ K.three_ne_zero
  simp only [eK_add, eK_mul, eK_one] at h
  exact h

/-! ### End splitting -/

def toAltF (f : LinMap K n n) : Alt2Form K n where
  toBilin := {
    eval := fun u v => K.mul (halfK K)
      (K.add (S.form.eval u (f.toFun v)) (K.neg (S.form.eval v (f.toFun u))))
    add_left := fun u₁ u₂ v => by
      rw [S.form.add_left, f.map_add, S.form.add_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    smul_left := fun c u v => by
      rw [S.form.smul_left, f.map_smul, S.form.smul_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    add_right := fun u v₁ v₂ => by
      rw [S.form.add_left, f.map_add, S.form.add_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    smul_right := fun c u v => by
      rw [S.form.smul_left, f.map_smul, S.form.smul_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind }
  isAlt := fun u v => by
    show K.mul _ _ = K.neg (K.mul _ _)
    simp only [eK_add, eK_mul, eK_neg]
    grind

def toSymF (f : LinMap K n n) : Sym2Form K n where
  toBilin := {
    eval := fun u v => K.mul (halfK K)
      (K.add (S.form.eval u (f.toFun v)) (S.form.eval v (f.toFun u)))
    add_left := fun u₁ u₂ v => by
      rw [S.form.add_left, f.map_add, S.form.add_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    smul_left := fun c u v => by
      rw [S.form.smul_left, f.map_smul, S.form.smul_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    add_right := fun u v₁ v₂ => by
      rw [S.form.add_left, f.map_add, S.form.add_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind
    smul_right := fun c u v => by
      rw [S.form.smul_left, f.map_smul, S.form.smul_right]
      simp only [eK_add, eK_mul, eK_neg]
      grind }
  isSym := fun u v => by
    show K.mul _ _ = K.mul _ _
    simp only [eK_add, eK_mul, eK_neg]
    grind

/-- The functional `u ↦ A(u, v) + B(u, v)`. -/
def pairFun (A : Alt2Form K n) (B : Sym2Form K n) (v : Vec K n) : Vec K n → K.carrier :=
  fun u => K.add (A.toBilin.eval u v) (B.toBilin.eval u v)

theorem pairFun_add (A : Alt2Form K n) (B : Sym2Form K n) (v : Vec K n) (u₁ u₂ : Vec K n) :
    pairFun A B v (vecAdd K u₁ u₂) = K.add (pairFun A B v u₁) (pairFun A B v u₂) := by
  unfold pairFun
  rw [A.toBilin.add_left, B.toBilin.add_left]
  simp only [eK_add]
  grind

theorem pairFun_smul (A : Alt2Form K n) (B : Sym2Form K n) (v : Vec K n) (c : K.carrier)
    (u : Vec K n) : pairFun A B v (vecSmul K c u) = K.mul c (pairFun A B v u) := by
  unfold pairFun
  rw [A.toBilin.smul_left, B.toBilin.smul_left]
  simp only [eK_add, eK_mul]
  grind

theorem sharp_pair (A : Alt2Form K n) (B : Sym2Form K n) (v u : Vec K n) :
    S.form.eval u (S.sharp (pairFun A B v)) = K.add (A.toBilin.eval u v) (B.toBilin.eval u v) :=
  S.form_sharp _ (pairFun_add A B v) (pairFun_smul A B v) u

def fromPairF (A : Alt2Form K n) (B : Sym2Form K n) : LinMap K n n where
  toFun := fun v => S.sharp (pairFun A B v)
  map_add := fun v₁ v₂ => by
    apply S.sharp_unique
    intro u
    rw [S.form.add_right, sharp_pair, sharp_pair, sharp_pair, A.toBilin.add_right,
      B.toBilin.add_right]
    simp only [eK_add]
    grind
  map_smul := fun c v => by
    apply S.sharp_unique
    intro u
    rw [S.form.smul_right, sharp_pair, sharp_pair, A.toBilin.smul_right, B.toBilin.smul_right]
    simp only [eK_add, eK_mul]
    grind

theorem end_splitting : HasSymplecticEndSplitting K n S := by
  have hh := half_spec (K := K)
  refine ⟨toAltF S, toSymF S, fromPairF S, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply linmap_ext
    intro v
    apply S.sharp_unique
    intro u
    show S.form.eval u (S.sharp (pairFun (toAltF S f) (toSymF S f) v)) = _
    rw [sharp_pair]
    show K.add (K.mul (halfK K) (K.add (S.form.eval u (f.toFun v)) (K.neg (S.form.eval v (f.toFun u)))))
      (K.mul (halfK K) (K.add (S.form.eval u (f.toFun v)) (S.form.eval v (f.toFun u)))) = _
    simp only [eK_add, eK_mul, eK_neg]
    grind
  · intro A B
    apply alt2_ext
    intro u v
    show K.mul (halfK K) (K.add (S.form.eval u (S.sharp (pairFun A B v)))
      (K.neg (S.form.eval v (S.sharp (pairFun A B u))))) = _
    rw [sharp_pair, sharp_pair, A.isAlt v u, B.isSym v u]
    simp only [eK_add, eK_mul, eK_neg]
    grind
  · intro A B
    apply sym2_ext
    intro u v
    show K.mul (halfK K) (K.add (S.form.eval u (S.sharp (pairFun A B v)))
      (S.form.eval v (S.sharp (pairFun A B u)))) = _
    rw [sharp_pair, sharp_pair, A.isAlt v u, B.isSym v u]
    simp only [eK_add, eK_mul, eK_neg]
    grind
  · intro u v
    show K.mul (halfK K) (K.add (S.form.eval u v) (K.neg (S.form.eval v u))) = _
    rw [sig_skew S v u]
    simp only [eK_add, eK_mul, eK_neg]
    grind
  · apply sym2_ext
    intro u v
    show K.mul (halfK K) (K.add (S.form.eval u v) (S.form.eval v u)) = K.zero
    rw [sig_skew S v u]
    simp only [eK_add, eK_mul, eK_neg, eK_zero]
    grind

/-! ### Cubic splitting -/

theorem c3_rot (C : Sym3Form K n) (u v w : Vec K n) : C.eval u v w = C.eval w u v := by
  rw [C.sym23, C.sym12]

theorem c3_add_third (C : Sym3Form K n) (u v w₁ w₂ : Vec K n) :
    C.eval u v (vecAdd K w₁ w₂) = K.add (C.eval u v w₁) (C.eval u v w₂) := by
  rw [c3_rot C u v, C.add_first, ← c3_rot C u v, ← c3_rot C u v]

theorem c3_smul_third (C : Sym3Form K n) (u v w : Vec K n) (c : K.carrier) :
    C.eval u v (vecSmul K c w) = K.mul c (C.eval u v w) := by
  rw [c3_rot C u v, C.smul_first, ← c3_rot C u v]

def negC (C : Sym3Form K n) (u v : Vec K n) : Vec K n → K.carrier := fun w => K.neg (C.eval u v w)

theorem negC_add (C : Sym3Form K n) (u v w₁ w₂ : Vec K n) :
    negC C u v (vecAdd K w₁ w₂) = K.add (negC C u v w₁) (negC C u v w₂) := by
  unfold negC
  rw [c3_add_third]
  simp only [eK_add, eK_neg]
  grind

theorem negC_smul (C : Sym3Form K n) (u v : Vec K n) (c : K.carrier) (w : Vec K n) :
    negC C u v (vecSmul K c w) = K.mul c (negC C u v w) := by
  unfold negC
  rw [c3_smul_third]
  simp only [eK_mul, eK_neg]
  grind

theorem sharp_negC (C : Sym3Form K n) (u v x : Vec K n) :
    S.form.eval x (S.sharp (negC C u v)) = K.neg (C.eval u v x) :=
  S.form_sharp _ (negC_add C u v) (negC_smul C u v) x

def inclC (C : Sym3Form K n) : Sym2ToVec K n where
  eval := fun u v => S.sharp (negC C u v)
  add_left := fun u₁ u₂ v => by
    apply S.sharp_unique
    intro x
    rw [S.form.add_right, sharp_negC, sharp_negC, sharp_negC, C.add_first]
    simp only [eK_add, eK_neg]
    grind
  smul_left := fun c u v => by
    apply S.sharp_unique
    intro x
    rw [S.form.smul_right, sharp_negC, sharp_negC, C.smul_first]
    simp only [eK_mul, eK_neg]
    grind
  sym := fun u v => by
    have e : negC C u v = negC C v u := by
      funext w
      unfold negC
      rw [C.sym12]
    show S.sharp (negC C u v) = S.sharp (negC C v u)
    rw [e]

theorem alpha_add_right (α : Sym2ToVec K n) (u v₁ v₂ : Vec K n) :
    α.eval u (vecAdd K v₁ v₂) = vecAdd K (α.eval u v₁) (α.eval u v₂) := by
  rw [α.sym, α.add_left, α.sym v₁, α.sym v₂]

theorem alpha_smul_right (α : Sym2ToVec K n) (c : K.carrier) (u v : Vec K n) :
    α.eval u (vecSmul K c v) = vecSmul K c (α.eval u v) := by
  rw [α.sym, α.smul_left, α.sym v]

/-- `T(u, v, w) = σ(α(u, v), w)`. -/
def Tα (α : Sym2ToVec K n) (u v w : Vec K n) : K.carrier := S.form.eval (α.eval u v) w

def projC (α : Sym2ToVec K n) : Sym3Form K n where
  eval := fun u v w => K.mul (thirdK K)
    (K.add (K.add (Tα S α u v w) (Tα S α v w u)) (Tα S α w u v))
  add_first := fun u₁ u₂ v w => by
    unfold Tα
    rw [α.add_left, S.form.add_left, S.form.add_right, alpha_add_right, S.form.add_left]
    simp only [eK_add, eK_mul]
    grind
  smul_first := fun c u v w => by
    unfold Tα
    rw [α.smul_left, S.form.smul_left, S.form.smul_right, alpha_smul_right, S.form.smul_left]
    simp only [eK_add, eK_mul]
    grind
  sym12 := fun u v w => by
    show K.mul _ _ = K.mul _ _
    unfold Tα
    rw [α.sym v u, α.sym u w, α.sym w v]
    simp only [eK_add, eK_mul]
    grind
  sym23 := fun u v w => by
    show K.mul _ _ = K.mul _ _
    unfold Tα
    rw [α.sym w u, α.sym v w, α.sym u v]
    simp only [eK_add, eK_mul]
    grind

theorem cubic_splitting : HasCubicSymmetrySplitting K n S := by
  have ht := third_spec (K := K)
  refine ⟨inclC S, projC S, ?_, ?_⟩
  · intro C
    apply sym3_ext
    intro u v w
    have key : ∀ a b c, Tα S (inclC S C) a b c = C.eval a b c := by
      intro a b c
      show S.form.eval (S.sharp (negC C a b)) c = _
      rw [sig_skew S, sharp_negC, k_neg_neg]
    show K.mul (thirdK K) (K.add (K.add (Tα S (inclC S C) u v w) (Tα S (inclC S C) v w u))
      (Tα S (inclC S C) w u v)) = _
    rw [key, key, key]
    have e1 := c3_rot C v w u
    have e2 := (c3_rot C u v w).symm
    rw [e1, e2]
    simp only [eK_add, eK_mul]
    grind
  · intro α
    constructor
    · intro H u v w
      show K.mul (thirdK K) (K.add (K.add (Tα S α u v w) (Tα S α v w u)) (Tα S α w u v)) =
        Tα S α u v w
      have h1 : Tα S α v w u = Tα S α u v w := by
        unfold Tα
        rw [α.sym v w, H w v u, α.sym w u, ← H u v w]
      have h2 : Tα S α w u v = Tα S α u v w := by
        unfold Tα
        rw [α.sym w u, ← H u v w]
      rw [h1, h2]
      simp only [eK_add, eK_mul]
      grind
    · intro H u v w
      have h1 := H u v w
      have h2 := H u w v
      have h3 := (projC S α).sym23 u v w
      show S.form.eval (α.eval u v) w = S.form.eval (α.eval u w) v
      rw [← h1, ← h2]
      exact h3

end Split

end OMA.mo_17182_proof
namespace OMA.mo_17182_proof

open OMA.S_mo_17182

section SL2

variable {K : FieldCharNe23}

def i0 : Fin 3 := ⟨0, by decide⟩
def i1 : Fin 3 := ⟨1, by decide⟩
def i2 : Fin 3 := ⟨2, by decide⟩

theorem vec3_ext {u v : Vec K 3} (h0 : u i0 = v i0) (h1 : u i1 = v i1) (h2 : u i2 = v i2) :
    u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

theorem br0 (u v : Vec K 3) : sl2Bracket K u v i0 =
    K.add (K.mul (u i1) (v i2)) (K.neg (K.mul (u i2) (v i1))) := rfl
theorem br1 (u v : Vec K 3) : sl2Bracket K u v i1 =
    K.mul (K.add K.one K.one) (K.add (K.mul (u i0) (v i1)) (K.neg (K.mul (u i1) (v i0)))) := rfl
theorem br2 (u v : Vec K 3) : sl2Bracket K u v i2 =
    K.mul (K.add K.one K.one) (K.add (K.mul (u i2) (v i0)) (K.neg (K.mul (u i0) (v i2)))) := rfl
theorem fe (u v : Vec K 3) : sl2FormEval K u v =
    K.add (K.mul (K.add K.one K.one) (K.mul (u i0) (v i0)))
      (K.add (K.mul (u i1) (v i2)) (K.mul (u i2) (v i1))) := rfl

def vb (K : FieldCharNe23) (a b c : K.carrier) : Vec K 3 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

theorem vb0 (a b c : K.carrier) : vb K a b c i0 = a := rfl
theorem vb1 (a b c : K.carrier) : vb K a b c i1 = b := rfl
theorem vb2 (a b c : K.carrier) : vb K a b c i2 = c := rfl

theorem vadd_apply {n : Nat} (u v : Vec K n) (i : Fin n) : vecAdd K u v i = K.add (u i) (v i) := rfl
theorem vsmul_apply {n : Nat} (c : K.carrier) (u : Vec K n) (i : Fin n) :
    vecSmul K c u i = K.mul c (u i) := rfl
theorem const_apply {n : Nat} (i : Fin n) : (fun _ : Fin n => K.zero) i = K.zero := rfl

theorem two_cancel {a : K.carrier} (h : (1 + 1 : K.carrier) * a = 0) : a = 0 := by
  have hh := half_spec (K := K)
  have e : ((1 + 1 : K.carrier) * halfK K) * a = halfK K * ((1 + 1 : K.carrier) * a) := by grind
  rw [hh, h] at e
  grind

theorem four_cancel {a : K.carrier} (h : (1 + 1 : K.carrier) * ((1 + 1 : K.carrier) * a) = 0) :
    a = 0 := two_cancel (two_cancel h)

def sl2L (K : FieldCharNe23) : QuadraticLieAlg K 3 where
  br := sl2Bracket K
  br_add_left := fun u₁ u₂ v => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, vadd_apply, eK_add, eK_mul, eK_neg] <;> grind
  br_smul_left := fun c u v => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, vsmul_apply, eK_add, eK_mul, eK_neg] <;> grind
  br_add_right := fun u v₁ v₂ => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, vadd_apply, eK_add, eK_mul, eK_neg] <;> grind
  br_smul_right := fun c u v => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, vsmul_apply, eK_add, eK_mul, eK_neg] <;> grind
  br_alt := fun u => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, const_apply, eK_add, eK_mul, eK_neg, eK_zero] <;> grind
  jacobi := fun u v w => by
    apply vec3_ext <;>
      simp only [br0, br1, br2, vadd_apply, const_apply, eK_add, eK_mul, eK_neg, eK_zero] <;>
      grind
  form := {
    eval := sl2FormEval K
    add_left := fun u₁ u₂ v => by
      simp only [fe, vadd_apply, eK_add, eK_mul]
      grind
    smul_left := fun c u v => by
      simp only [fe, vsmul_apply, eK_add, eK_mul]
      grind
    add_right := fun u v₁ v₂ => by
      simp only [fe, vadd_apply, eK_add, eK_mul]
      grind
    smul_right := fun c u v => by
      simp only [fe, vsmul_apply, eK_add, eK_mul]
      grind }
  form_sym := fun u v => by
    show sl2FormEval K u v = sl2FormEval K v u
    simp only [fe, eK_add, eK_mul]
    grind
  form_nondeg := fun u h => by
    have hh := half_spec (K := K)
    have h0 := h (vb K K.one K.zero K.zero)
    have h1 := h (vb K K.zero K.zero K.one)
    have h2 := h (vb K K.zero K.one K.zero)
    change sl2FormEval K u _ = K.zero at h0 h1 h2
    simp only [fe, vb0, vb1, vb2, eK_add, eK_mul, eK_zero, eK_one] at h0 h1 h2
    have z0 : u i0 = 0 := two_cancel (by grind)
    apply vec3_ext <;> simp only [const_apply, eK_zero] <;> grind
  form_inv := fun u v w => by
    show sl2FormEval K (sl2Bracket K u v) w = sl2FormEval K u (sl2Bracket K v w)
    simp only [fe, br0, br1, br2, eK_add, eK_mul, eK_neg]
    grind

def Hb (K : FieldCharNe23) : Vec K 3 := vb K K.one K.zero K.zero
def Eb (K : FieldCharNe23) : Vec K 3 := vb K K.zero K.one K.zero
def Fb (K : FieldCharNe23) : Vec K 3 := vb K K.zero K.zero K.one

theorem hb0 : Hb K i0 = K.one := rfl
theorem hb1 : Hb K i1 = K.zero := rfl
theorem hb2 : Hb K i2 = K.zero := rfl
theorem eb0 : Eb K i0 = K.zero := rfl
theorem eb1 : Eb K i1 = K.one := rfl
theorem eb2 : Eb K i2 = K.zero := rfl
theorem fb0 : Fb K i0 = K.zero := rfl
theorem fb1 : Fb K i1 = K.zero := rfl
theorem fb2 : Fb K i2 = K.one := rfl

def comb (K : FieldCharNe23) (a b c : K.carrier) : Vec K 3 :=
  vecAdd K (vecSmul K a (Hb K)) (vecAdd K (vecSmul K b (Eb K)) (vecSmul K c (Fb K)))

theorem comb_eq (x : Vec K 3) : x = comb K (x i0) (x i1) (x i2) := by
  apply vec3_ext <;>
    simp only [comb, vadd_apply, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_zero, eK_one] <;>
    grind

theorem brHH : sl2Bracket K (Hb K) (Hb K) = vecSmul K K.zero (Hb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brEE : sl2Bracket K (Eb K) (Eb K) = vecSmul K K.zero (Eb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brFF : sl2Bracket K (Fb K) (Fb K) = vecSmul K K.zero (Fb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brHE : sl2Bracket K (Hb K) (Eb K) = vecSmul K (K.add K.one K.one) (Eb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brEH : sl2Bracket K (Eb K) (Hb K) = vecSmul K (K.neg (K.add K.one K.one)) (Eb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brHF : sl2Bracket K (Hb K) (Fb K) = vecSmul K (K.neg (K.add K.one K.one)) (Fb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brFH : sl2Bracket K (Fb K) (Hb K) = vecSmul K (K.add K.one K.one) (Fb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brEF : sl2Bracket K (Eb K) (Fb K) = vecSmul K K.one (Hb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind
theorem brFE : sl2Bracket K (Fb K) (Eb K) = vecSmul K (K.neg K.one) (Hb K) := by
  apply vec3_ext <;> simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg,
    eK_zero, eK_one] <;> grind

theorem lin_comb3 (f : LinMap K 3 3) (a b c : K.carrier) :
    f.toFun (comb K a b c) = vecAdd K (vecSmul K a (f.toFun (Hb K)))
      (vecAdd K (vecSmul K b (f.toFun (Eb K))) (vecSmul K c (f.toFun (Fb K)))) := by
  unfold comb
  rw [f.map_add, f.map_add, f.map_smul, f.map_smul, f.map_smul]

theorem vogel1 : VogelSimple1 (sl2L K) := by
  intro f hf
  have hh := half_spec (K := K)
  have e1 := hf (Hb K) (Hb K)
  have e2 := hf (Hb K) (Eb K)
  have e3 := hf (Hb K) (Fb K)
  have e4 := hf (Eb K) (Fb K)
  have e5 := hf (Fb K) (Eb K)
  change f.toFun (sl2Bracket K _ _) = sl2Bracket K _ _ at e1 e2 e3 e4 e5
  rw [brHH, f.map_smul] at e1
  rw [brHE, f.map_smul] at e2
  rw [brHF, f.map_smul] at e3
  rw [brEF, f.map_smul] at e4
  rw [brFE, f.map_smul] at e5
  have c10 := congrFun e1 i0
  have c11 := congrFun e1 i1
  have c12 := congrFun e1 i2
  have c20 := congrFun e2 i0
  have c21 := congrFun e2 i1
  have c22 := congrFun e2 i2
  have c30 := congrFun e3 i0
  have c31 := congrFun e3 i1
  have c32 := congrFun e3 i2
  have c40 := congrFun e4 i0
  have c41 := congrFun e4 i1
  have c42 := congrFun e4 i2
  have c50 := congrFun e5 i0
  have c51 := congrFun e5 i1
  have c52 := congrFun e5 i2
  simp only [br0, br1, br2, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_neg, eK_zero, eK_one]
    at c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 c50 c51 c52
  have p1 : f.toFun (Hb K) i1 = 0 := two_cancel (by grind)
  have p2 : f.toFun (Hb K) i2 = 0 := two_cancel (by grind)
  have q0 : f.toFun (Eb K) i0 = 0 := two_cancel (by grind)
  have q2 : f.toFun (Eb K) i2 = 0 := four_cancel (by grind)
  have r0 : f.toFun (Fb K) i0 = 0 := two_cancel (by grind)
  have r1 : f.toFun (Fb K) i1 = 0 := four_cancel (by grind)
  clear c10 c11 c12 c20 c21 c22 c30 c31 c32 c41 c42 c51 c52 e1 e2 e3 e4 e5 hf
  refine ⟨f.toFun (Hb K) i0, fun x => ?_⟩
  rw [comb_eq x, lin_comb3]
  apply vec3_ext <;>
    simp only [comb, vadd_apply, vsmul_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul, eK_zero, eK_one] <;>
    grind

theorem phi_anti (φ : LieAlt2Map (sl2L K)) (y z : Vec K 3) (k : Fin 3) :
    φ.eval z y k = K.neg (φ.eval y z k) := by
  have h := φ.alt (vecAdd K y z)
  rw [φ.add_left, φ.add_right, φ.add_right, φ.alt y, φ.alt z] at h
  have h2 := congrFun h k
  simp only [vadd_apply, const_apply, eK_add, eK_neg, eK_zero] at h2 ⊢
  grind

theorem phi_comb (φ : LieAlt2Map (sl2L K)) (a b c a' b' c' : K.carrier) (k : Fin 3) :
    φ.eval (comb K a b c) (comb K a' b' c') k =
      K.add (K.add
        (K.mul a (K.add (K.add (K.mul a' (φ.eval (Hb K) (Hb K) k)) (K.mul b' (φ.eval (Hb K) (Eb K) k)))
          (K.mul c' (φ.eval (Hb K) (Fb K) k))))
        (K.mul b (K.add (K.add (K.mul a' (φ.eval (Eb K) (Hb K) k)) (K.mul b' (φ.eval (Eb K) (Eb K) k)))
          (K.mul c' (φ.eval (Eb K) (Fb K) k)))))
        (K.mul c (K.add (K.add (K.mul a' (φ.eval (Fb K) (Hb K) k)) (K.mul b' (φ.eval (Fb K) (Eb K) k)))
          (K.mul c' (φ.eval (Fb K) (Fb K) k)))) := by
  unfold comb
  rw [φ.add_left, φ.add_left, φ.smul_left, φ.smul_left, φ.smul_left]
  simp only [φ.add_right, φ.smul_right, vadd_apply, vsmul_apply, eK_add, eK_mul]
  grind

theorem vogel2 : VogelSimple2 (sl2L K) := by
  intro φ
  have hh := half_spec (K := K)
  have e1 := φ.equivariant (Hb K) (Eb K) (Fb K)
  have e2 := φ.equivariant (Hb K) (Hb K) (Eb K)
  have e3 := φ.equivariant (Hb K) (Hb K) (Fb K)
  have e4 := φ.equivariant (Eb K) (Hb K) (Fb K)
  have e5 := φ.equivariant (Fb K) (Hb K) (Eb K)
  change sl2Bracket K _ _ = vecAdd K (φ.eval (sl2Bracket K _ _) _) (φ.eval _ (sl2Bracket K _ _))
    at e1 e2 e3 e4 e5
  rw [brHE, brHF, φ.smul_left, φ.smul_right] at e1
  rw [brHH, brHE, φ.smul_left, φ.smul_right] at e2
  rw [brHH, brHF, φ.smul_left, φ.smul_right] at e3
  rw [brEH, brEF, φ.smul_left, φ.smul_right, φ.alt] at e4
  rw [brFH, brFE, φ.smul_left, φ.smul_right, φ.alt] at e5
  have aFE0 := phi_anti φ (Eb K) (Fb K) i0
  have aFE1 := phi_anti φ (Eb K) (Fb K) i1
  have aFE2 := phi_anti φ (Eb K) (Fb K) i2
  have c10 := congrFun e1 i0
  have c11 := congrFun e1 i1
  have c12 := congrFun e1 i2
  have c20 := congrFun e2 i0
  have c21 := congrFun e2 i1
  have c22 := congrFun e2 i2
  have c30 := congrFun e3 i0
  have c31 := congrFun e3 i1
  have c32 := congrFun e3 i2
  have c40 := congrFun e4 i0
  have c41 := congrFun e4 i1
  have c42 := congrFun e4 i2
  have c50 := congrFun e5 i0
  have c51 := congrFun e5 i1
  have c52 := congrFun e5 i2
  simp only [br0, br1, br2, vsmul_apply, vadd_apply, const_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add, eK_mul,
    eK_neg, eK_zero, eK_one]
    at c10 c11 c12 c20 c21 c22 c30 c31 c32 c40 c41 c42 c50 c51 c52 aFE0 aFE1 aFE2
  have a1 : φ.eval (Eb K) (Fb K) i1 = 0 := two_cancel (by grind)
  have a2 : φ.eval (Eb K) (Fb K) i2 = 0 := two_cancel (by grind)
  have b0 : φ.eval (Hb K) (Eb K) i0 = 0 := two_cancel (by grind)
  have b2 : φ.eval (Hb K) (Eb K) i2 = 0 := four_cancel (by grind)
  have g0 : φ.eval (Hb K) (Fb K) i0 = 0 := two_cancel (by grind)
  have g1 : φ.eval (Hb K) (Fb K) i1 = 0 := four_cancel (by grind)
  clear c10 c11 c12 c20 c21 c22 c30 c31 c32 c41 c42 c51 c52 aFE1 aFE2 e1 e2 e3 e4 e5
  refine ⟨φ.eval (Eb K) (Fb K) i0, fun x y => ?_⟩
  show φ.eval x y = vecSmul K _ (sl2Bracket K x y)
  rw [comb_eq x, comb_eq y]
  apply vec3_ext
  all_goals
    rw [phi_comb, φ.alt (Hb K), φ.alt (Eb K), φ.alt (Fb K), phi_anti φ (Hb K) (Eb K),
      phi_anti φ (Hb K) (Fb K), phi_anti φ (Eb K) (Fb K)]
    simp only [br0, br1, br2, comb, vsmul_apply, vadd_apply, const_apply, vb0, vb1, vb2, hb0, hb1, hb2, eb0, eb1, eb2, fb0, fb1, fb2, eK_add,
      eK_mul, eK_neg, eK_zero, eK_one]
    grind

theorem part3 (K : FieldCharNe23) : ∃ L : QuadraticLieAlg K 3,
    L.br = sl2Bracket K ∧ L.form.eval = sl2FormEval K ∧ VogelSimple1 L ∧ VogelSimple2 L :=
  ⟨sl2L K, rfl, rfl, vogel1, vogel2⟩

end SL2

end OMA.mo_17182_proof
theorem OMA.solution : type_of% @OMA.S_mo_17182.main :=
  ⟨⟨OMA.mo_17182_proof.ratField⟩,
    fun _ _ S => ⟨OMA.mo_17182_proof.end_splitting S, OMA.mo_17182_proof.cubic_splitting S⟩,
    OMA.mo_17182_proof.part3,
    OMA.mo_17182_proof.part4,
    OMA.mo_17182_proof.part5,
    OMA.mo_17182_proof.part6,
    OMA.mo_17182_proof.part7⟩
