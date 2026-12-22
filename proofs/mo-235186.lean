import OMAStatements.S_mo_235186

namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

instance instAssoc (M : AbGrp) : Std.Associative M.add := ⟨M.add_assoc⟩
instance instComm (M : AbGrp) : Std.Commutative M.add := ⟨M.add_comm⟩

section Ab
variable (A : AbGrp)

theorem add_zero' (a : A.Carrier) : A.add a A.zero = a := by rw [A.add_comm, A.zero_add]
theorem add_neg' (a : A.Carrier) : A.add a (A.neg a) = A.zero := by rw [A.add_comm, A.add_left_neg]

theorem add_left_cancel' {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (A.add (A.neg a)) h
  rwa [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2

theorem add_right_cancel' {a b c : A.Carrier} (h : A.add b a = A.add c a) : b = c := by
  rw [A.add_comm b, A.add_comm c] at h; exact add_left_cancel' A h

theorem neg_zero' : A.neg A.zero = A.zero := by
  have := A.add_left_neg A.zero; rwa [add_zero'] at this

theorem neg_neg' (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply add_left_cancel' A (a := A.neg a)
  rw [add_neg', A.add_left_neg]

theorem neg_add' (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply add_left_cancel' A (a := A.add a b)
  rw [add_neg']
  have : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by
    ac_rfl
  rw [this, add_neg', add_neg', A.zero_add]

/-- `a = b` from `a + (-b) = 0`. -/
theorem eq_of_sub' {a b : A.Carrier} (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 := congrArg (fun t => A.add t b) h
  rwa [A.add_assoc, A.add_left_neg, add_zero', A.zero_add] at h2

/-- move a term: `a = b + c` iff `a + (-c) = b`. -/
theorem eq_add_iff (a b c : A.Carrier) : a = A.add b c ↔ A.add a (A.neg c) = b := by
  constructor
  · intro h; rw [h, A.add_assoc, add_neg', add_zero']
  · intro h; rw [← h, A.add_assoc, A.add_left_neg, add_zero']

theorem nsmul_zero' (n : Nat) : A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ k ih => show A.add A.zero (A.nsmul k A.zero) = A.zero; rw [ih, A.zero_add]

theorem nsmul_add_n (m n : Nat) (x : A.Carrier) :
    A.nsmul (m + n) x = A.add (A.nsmul m x) (A.nsmul n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (A.zero_add _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    show A.add x (A.nsmul (k + n) x) = A.add (A.add x (A.nsmul k x)) (A.nsmul n x)
    rw [ih, A.add_assoc]

theorem nsmul_mul' (m n : Nat) (x : A.Carrier) :
    A.nsmul (m * n) x = A.nsmul m (A.nsmul n x) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, nsmul_add_n, ih]
    show _ = A.add (A.nsmul n x) (A.nsmul k (A.nsmul n x))
    rw [A.add_comm]

theorem nsmul_one' (x : A.Carrier) : A.nsmul 1 x = x := add_zero' A x

theorem nsmul_add_x (n : Nat) (x y : A.Carrier) :
    A.nsmul n (A.add x y) = A.add (A.nsmul n x) (A.nsmul n y) := by
  induction n with
  | zero => exact (A.zero_add _).symm
  | succ k ih =>
    show A.add (A.add x y) (A.nsmul k (A.add x y)) =
      A.add (A.add x (A.nsmul k x)) (A.add y (A.nsmul k y))
    rw [ih]; ac_rfl

end Ab

section Hom
variable {A B : AbGrp} (f : AbHom A B)

theorem hom_zero' : f.toFun A.zero = B.zero := by
  apply add_left_cancel' B (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, add_zero']

theorem hom_neg' (x : A.Carrier) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply add_left_cancel' B (a := f.toFun x)
  rw [← f.map_add, add_neg', add_neg', hom_zero']

theorem hom_nsmul' (n : Nat) (x : A.Carrier) : f.toFun (A.nsmul n x) = B.nsmul n (f.toFun x) := by
  induction n with
  | zero => exact hom_zero' f
  | succ k ih => show f.toFun (A.add x (A.nsmul k x)) = B.add (f.toFun x) (B.nsmul k (f.toFun x)); rw [f.map_add, ih]

end Hom

/-! ## Part 1 -/

theorem pdiv_pow {p : Nat} (G : PDivisibleGroup p) (k : Nat) (x : G.G.Carrier) :
    ∃ y, G.G.nsmul (p ^ k) y = x := by
  induction k generalizing x with
  | zero => exact ⟨x, nsmul_one' G.G x⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := G.divisible y
    exact ⟨z, by rw [Nat.pow_succ, nsmul_mul', hz, hy]⟩

theorem part1_gen {p : Nat} (G : PDivisibleGroup p) (M : AbGrp) (n : Nat)
    (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) (f : AbHom G.G M) (x : G.G.Carrier) :
    f.toFun x = M.zero := by
  obtain ⟨y, rfl⟩ := pdiv_pow G n x
  rw [hom_nsmul', hM]

end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section Coc
variable {G M : AbGrp}

theorem coc_ext {c1 c2 : SymCocycle2 G M} (h : ∀ x y, c1.f x y = c2.f x y) : c1 = c2 := by
  cases c1; cases c2
  have : (fun x y => _) = _ := funext fun x => funext fun y => h x y
  cases this; rfl

theorem rel_refl (c : SymCocycle2 G M) : CohomExt1Rel G M c c :=
  ⟨fun _ => M.zero, rfl, fun x y => by
    show M.add (c.f x y) (M.neg (c.f x y)) = M.add (M.add M.zero M.zero) (M.neg M.zero)
    rw [add_neg', neg_zero', M.zero_add, M.zero_add]⟩

theorem rel_symm {c1 c2 : SymCocycle2 G M} (h : CohomExt1Rel G M c1 c2) : CohomExt1Rel G M c2 c1 := by
  obtain ⟨h, h0, hh⟩ := h
  refine ⟨fun x => M.neg (h x), by simp only; rw [h0, neg_zero'], fun x y => ?_⟩
  have e := congrArg M.neg (hh x y)
  show M.add (c2.f x y) (M.neg (c1.f x y)) =
    M.add (M.add (M.neg (h x)) (M.neg (h y))) (M.neg (M.neg (h (G.add x y))))
  simp only [symCocycle2Add, symCocycle2Neg] at e
  rw [neg_add', neg_neg', neg_add', neg_add', neg_neg'] at e
  rw [M.add_comm, neg_neg']; exact e

theorem rel_trans {c1 c2 c3 : SymCocycle2 G M} (h1 : CohomExt1Rel G M c1 c2)
    (h2 : CohomExt1Rel G M c2 c3) : CohomExt1Rel G M c1 c3 := by
  obtain ⟨h, h0, hh⟩ := h1
  obtain ⟨k, k0, kk⟩ := h2
  refine ⟨fun x => M.add (h x) (k x), by simp only; rw [h0, k0, M.zero_add], fun x y => ?_⟩
  have e1 := hh x y
  have e2 := kk x y
  simp only [symCocycle2Add, symCocycle2Neg] at e1 e2
  show M.add (c1.f x y) (M.neg (c3.f x y)) =
    M.add (M.add (M.add (h x) (k x)) (M.add (h y) (k y))) (M.neg (M.add (h (G.add x y)) (k (G.add x y))))
  have : M.add (c1.f x y) (M.neg (c3.f x y)) =
      M.add (M.add (c1.f x y) (M.neg (c2.f x y))) (M.add (c2.f x y) (M.neg (c3.f x y))) := by
    have : M.add (M.add (c1.f x y) (M.neg (c2.f x y))) (M.add (c2.f x y) (M.neg (c3.f x y))) =
        M.add (M.add (c1.f x y) (M.neg (c3.f x y))) (M.add (c2.f x y) (M.neg (c2.f x y))) := by ac_rfl
    rw [this, add_neg', add_zero']
  rw [this, e1, e2, neg_add']
  ac_rfl

theorem rel_of_eq {c1 c2 : SymCocycle2 G M} (h : (cohomExt1Mk c1 : CohomExt1 G M) = cohomExt1Mk c2) :
    CohomExt1Rel G M c1 c2 := by
  let s : Setoid (SymCocycle2 G M) := ⟨CohomExt1Rel G M, ⟨rel_refl, rel_symm, rel_trans⟩⟩
  exact Quotient.exact (s := s) h

/-- `n` times a cocycle. -/
def nsmulCoc (n : Nat) (c : SymCocycle2 G M) : SymCocycle2 G M :=
  match n with
  | 0 => symCocycle2Zero G M
  | k + 1 => symCocycle2Add G M c (nsmulCoc k c)

theorem nsmulCoc_f (n : Nat) (c : SymCocycle2 G M) (x y : G.Carrier) :
    (nsmulCoc n c).f x y = M.nsmul n (c.f x y) := by
  induction n with
  | zero => rfl
  | succ k ih => show M.add (c.f x y) ((nsmulCoc k c).f x y) = _; rw [ih]; rfl

theorem nsmul_mk (n : Nat) (c : SymCocycle2 G M) :
    (cohomExt1AbGrp G M).nsmul n (cohomExt1Mk c) = cohomExt1Mk (nsmulCoc n c) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show cohomExt1Add G M (cohomExt1Mk c) ((cohomExt1AbGrp G M).nsmul k (cohomExt1Mk c)) = _
    rw [ih]; rfl

/-- the correction `h_n x = sum_{k<n} c(x, k x)`. -/
def hn (c : SymCocycle2 G M) (x : G.Carrier) : Nat → M.Carrier
  | 0 => M.zero
  | k + 1 => M.add (hn c x k) (c.f x (G.nsmul k x))

theorem hn_zero (c : SymCocycle2 G M) (n : Nat) : hn c G.zero n = M.zero := by
  induction n with
  | zero => rfl
  | succ k ih => show M.add (hn c G.zero k) (c.f G.zero _) = _; rw [ih, c.norm_zero, M.zero_add]

theorem four_term (c : SymCocycle2 G M) (a b u v : G.Carrier) :
    M.add (M.add (c.f (G.add a b) (G.add u v)) (c.f a b)) (c.f u v) =
    M.add (M.add (c.f (G.add a u) (G.add b v)) (c.f a u)) (c.f b v) := by
  -- both sides equal f(a+b+u, v) + f(b,u) + f(a, b+u) (resp. with b,u swapped)
  have s1 : M.add (M.add (c.f (G.add a b) (G.add u v)) (c.f a b)) (c.f u v) =
      M.add (M.add (c.f (G.add (G.add a b) u) v) (c.f b u)) (c.f a (G.add b u)) := by
    have e1 := c.cocycle (G.add a b) u v
    have e2 := c.cocycle a b u
    calc M.add (M.add (c.f (G.add a b) (G.add u v)) (c.f a b)) (c.f u v)
        = M.add (M.add (c.f u v) (c.f (G.add a b) (G.add u v))) (c.f a b) := by ac_rfl
      _ = M.add (M.add (c.f (G.add (G.add a b) u) v) (c.f (G.add a b) u)) (c.f a b) := by rw [e1]
      _ = M.add (c.f (G.add (G.add a b) u) v) (M.add (c.f (G.add a b) u) (c.f a b)) := by ac_rfl
      _ = M.add (c.f (G.add (G.add a b) u) v) (M.add (c.f b u) (c.f a (G.add b u))) := by rw [e2]
      _ = _ := by ac_rfl
  have s2 : M.add (M.add (c.f (G.add a u) (G.add b v)) (c.f a u)) (c.f b v) =
      M.add (M.add (c.f (G.add (G.add a u) b) v) (c.f u b)) (c.f a (G.add u b)) := by
    have e1 := c.cocycle (G.add a u) b v
    have e2 := c.cocycle a u b
    calc M.add (M.add (c.f (G.add a u) (G.add b v)) (c.f a u)) (c.f b v)
        = M.add (M.add (c.f b v) (c.f (G.add a u) (G.add b v))) (c.f a u) := by ac_rfl
      _ = M.add (M.add (c.f (G.add (G.add a u) b) v) (c.f (G.add a u) b)) (c.f a u) := by rw [e1]
      _ = M.add (c.f (G.add (G.add a u) b) v) (M.add (c.f (G.add a u) b) (c.f a u)) := by ac_rfl
      _ = M.add (c.f (G.add (G.add a u) b) v) (M.add (c.f u b) (c.f a (G.add u b))) := by rw [e2]
      _ = _ := by ac_rfl
  rw [s1, s2, c.sym u b, G.add_comm u b]
  have : G.add (G.add a u) b = G.add (G.add a b) u := by
    rw [G.add_assoc, G.add_comm u b, ← G.add_assoc]
  rw [this]

theorem key_identity (c : SymCocycle2 G M) (x y : G.Carrier) (n : Nat) :
    M.add (M.add (c.f (G.nsmul n x) (G.nsmul n y)) (hn c x n)) (hn c y n) =
    M.add (M.nsmul n (c.f x y)) (hn c (G.add x y) n) := by
  induction n with
  | zero =>
    show M.add (M.add (c.f G.zero G.zero) M.zero) M.zero = M.add M.zero M.zero
    rw [c.norm_zero, M.zero_add, M.zero_add]
  | succ k ih =>
    show M.add (M.add (c.f (G.add x (G.nsmul k x)) (G.add y (G.nsmul k y)))
        (M.add (hn c x k) (c.f x (G.nsmul k x)))) (M.add (hn c y k) (c.f y (G.nsmul k y))) =
      M.add (M.add (c.f x y) (M.nsmul k (c.f x y)))
        (M.add (hn c (G.add x y) k) (c.f (G.add x y) (G.nsmul k (G.add x y))))
    have e4 := four_term c x (G.nsmul k x) y (G.nsmul k y)
    rw [nsmul_add_x]
    calc M.add (M.add (c.f (G.add x (G.nsmul k x)) (G.add y (G.nsmul k y)))
          (M.add (hn c x k) (c.f x (G.nsmul k x)))) (M.add (hn c y k) (c.f y (G.nsmul k y)))
        = M.add (M.add (M.add (c.f (G.add x (G.nsmul k x)) (G.add y (G.nsmul k y)))
            (c.f x (G.nsmul k x))) (c.f y (G.nsmul k y))) (M.add (hn c x k) (hn c y k)) := by ac_rfl
      _ = M.add (M.add (M.add (c.f (G.add x y) (G.add (G.nsmul k x) (G.nsmul k y)))
            (c.f x y)) (c.f (G.nsmul k x) (G.nsmul k y))) (M.add (hn c x k) (hn c y k)) := by rw [e4]
      _ = M.add (M.add (c.f (G.add x y) (G.add (G.nsmul k x) (G.nsmul k y))) (c.f x y))
            (M.add (M.add (c.f (G.nsmul k x) (G.nsmul k y)) (hn c x k)) (hn c y k)) := by ac_rfl
      _ = M.add (M.add (c.f (G.add x y) (G.add (G.nsmul k x) (G.nsmul k y))) (c.f x y))
            (M.add (M.nsmul k (c.f x y)) (hn c (G.add x y) k)) := by rw [ih]
      _ = _ := by ac_rfl

/-- pullback cocycle along a homomorphism. -/
theorem pull_mk {G1 G2 : AbGrp} (φ : AbHom G1 G2) (c : SymCocycle2 G2 M) :
    (cohomExt1Pullback φ M).toFun (cohomExt1Mk c) =
      cohomExt1Mk ⟨fun x y => c.f (φ.toFun x) (φ.toFun y), fun x y => c.sym _ _,
        fun x => by rw [hom_zero', c.norm_zero],
        fun x y z => by rw [φ.map_add, φ.map_add, c.cocycle]⟩ := rfl

theorem pull_nsmul (n : Nat) (c : SymCocycle2 G M) :
    (cohomExt1Pullback (abHomNsmul G n) M).toFun (cohomExt1Mk c) =
      (cohomExt1AbGrp G M).nsmul n (cohomExt1Mk c) := by
  rw [nsmul_mk, pull_mk]
  apply Quot.sound
  refine ⟨fun x => M.neg (hn c x n), by simp only; rw [hn_zero, neg_zero'], fun x y => ?_⟩
  show M.add (c.f (G.nsmul n x) (G.nsmul n y)) (M.neg ((nsmulCoc n c).f x y)) =
    M.add (M.add (M.neg (hn c x n)) (M.neg (hn c y n))) (M.neg (M.neg (hn c (G.add x y) n)))
  rw [nsmulCoc_f]
  have e := key_identity c x y n
  -- target: c(nx,ny) - n c = (-hx) + (-hy) - (-h(x+y))
  rw [neg_neg']
  apply add_right_cancel' M (a := M.add (M.add (hn c x n) (hn c y n)) (M.nsmul n (c.f x y)))
  calc M.add (M.add (c.f (G.nsmul n x) (G.nsmul n y)) (M.neg (M.nsmul n (c.f x y))))
          (M.add (M.add (hn c x n) (hn c y n)) (M.nsmul n (c.f x y)))
      = M.add (M.add (M.add (c.f (G.nsmul n x) (G.nsmul n y)) (hn c x n)) (hn c y n))
          (M.add (M.nsmul n (c.f x y)) (M.neg (M.nsmul n (c.f x y)))) := by ac_rfl
    _ = M.add (M.nsmul n (c.f x y)) (hn c (G.add x y) n) := by rw [e, add_neg', add_zero']
    _ = M.add (M.add (M.add (M.add (M.neg (hn c x n)) (hn c x n)) (M.add (M.neg (hn c y n)) (hn c y n)))
          (hn c (G.add x y) n)) (M.nsmul n (c.f x y)) := by
        rw [M.add_left_neg, M.add_left_neg, M.zero_add, M.zero_add, M.add_comm]
    _ = _ := by ac_rfl

end Coc

theorem cohom_nsmul_level (p : Nat) (G : PDivisibleGroup p) (k : Nat) (ξ : DieudonneMod p G) (n : Nat) :
    ((dieudonneAbGrp p G).nsmul k ξ).level n =
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).nsmul k (ξ.level n) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    show (cohomExt1AbGrp G.G _).add (ξ.level n) (((dieudonneAbGrp p G).nsmul j ξ).level n) = _
    rw [ih]; rfl

theorem dmod_ext {p : Nat} {G : PDivisibleGroup p} {u v : DieudonneMod p G}
    (h : ∀ n, u.level n = v.level n) : u = v := by
  cases u; cases v
  have : (fun n => _) = _ := funext h
  cases this; rfl

/-- pulling back twice along `ψ` then `φ` with `ψ ∘ φ = n`. -/
theorem pull_pull_nsmul {G : AbGrp} (M : AbGrp) (φ ψ : AbHom G G) (n : Nat)
    (hcomp : ∀ x, ψ.toFun (φ.toFun x) = G.nsmul n x) (q : CohomExt1 G M) :
    (cohomExt1Pullback φ M).toFun ((cohomExt1Pullback ψ M).toFun q) =
      (cohomExt1AbGrp G M).nsmul n q := by
  induction q using Quot.ind with
  | mk c =>
    show _ = (cohomExt1AbGrp G M).nsmul n (cohomExt1Mk c)
    rw [← pull_nsmul]
    show cohomExt1Mk _ = cohomExt1Mk _
    apply congrArg
    apply coc_ext
    intro x y
    show c.f (ψ.toFun (φ.toFun x)) (ψ.toFun (φ.toFun y)) = c.f (G.nsmul n x) (G.nsmul n y)
    rw [hcomp, hcomp]

theorem part2_gen (p : Nat) (G : PDivisibleGroup p) (ξ : DieudonneMod p G) :
    (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun ξ) = (dieudonneAbGrp p G).nsmul p ξ ∧
    (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun ξ) = (dieudonneAbGrp p G).nsmul p ξ := by
  constructor
  · apply dmod_ext; intro n
    rw [cohom_nsmul_level]
    exact pull_pull_nsmul _ G.Frob G.Versch p G.versch_frob _
  · apply dmod_ext; intro n
    rw [cohom_nsmul_level]
    exact pull_pull_nsmul _ G.Versch G.Frob p G.frob_versch _

end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section P3
variable {p : Nat} {A B C : PDivisibleGroup p} (f : AbHom A.G B.G) (g : AbHom B.G C.G)
  (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
  (M : AbGrp) (n : Nat) (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero)

include hex in
theorem gf0 (a : A.G.Carrier) : g.toFun (f.toFun a) = C.G.zero :=
  (hex.2.2 (f.toFun a)).2 ⟨a, rfl⟩

include hex in
theorem ker_mem (b : B.G.Carrier) (hb : g.toFun b = C.G.zero) : ∃ a, f.toFun a = b :=
  (hex.2.2 b).1 hb

include hex hs in
theorem ex_diff (b : B.G.Carrier) : ∃ a, f.toFun a = B.G.add b (B.G.neg (s (g.toFun b))) := by
  apply ker_mem f g hex
  rw [g.map_add, hom_neg', hs, add_neg']

include hM in
/-- the M-valued map `h ∘ f` is additive and hence zero. -/
theorem hf_zero (d : SymCocycle2 C.G M) (h : B.G.Carrier → M.Carrier)
    (hD : ∀ b1 b2, M.add (d.f (g.toFun b1) (g.toFun b2)) (h (B.G.add b1 b2)) = M.add (h b1) (h b2))
    (hgf : ∀ a, g.toFun (f.toFun a) = C.G.zero) (a : A.G.Carrier) :
    h (f.toFun a) = M.zero := by
  let φ : AbHom A.G M := ⟨fun a => h (f.toFun a), fun x y => by
    have e := hD (f.toFun x) (f.toFun y)
    rw [hgf, hgf, d.norm_zero, M.zero_add, ← f.map_add] at e
    exact e⟩
  exact part1_gen A M n hM φ a

theorem sum_rearr (x y : M.Carrier) {u v : M.Carrier} (h : M.add x u = M.add y v) :
    M.add x (M.neg v) = M.add y (M.neg u) := by
  apply add_right_cancel' M (a := M.add u v)
  calc M.add (M.add x (M.neg v)) (M.add u v) = M.add (M.add x u) (M.add v (M.neg v)) := by ac_rfl
    _ = M.add (M.add y v) (M.add u (M.neg u)) := by rw [h, add_neg', add_neg']
    _ = _ := by ac_rfl

include hex hs hM in
theorem part3a (x y : CohomExt1 C.G M)
    (hxy : (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y) : x = y := by
  induction x using Quot.ind with | mk c1 =>
  induction y using Quot.ind with | mk c2 =>
  have hr := rel_of_eq hxy
  obtain ⟨h, _, hh⟩ := hr
  let d : SymCocycle2 C.G M := symCocycle2Add C.G M c1 (symCocycle2Neg C.G M c2)
  have hD : ∀ b1 b2, M.add (d.f (g.toFun b1) (g.toFun b2)) (h (B.G.add b1 b2)) = M.add (h b1) (h b2) := by
    intro b1 b2
    have e := hh b1 b2
    show M.add (M.add (c1.f _ _) (M.neg (c2.f _ _))) _ = _
    have e' : M.add (c1.f (g.toFun b1) (g.toFun b2)) (M.neg (c2.f (g.toFun b1) (g.toFun b2))) =
        M.add (M.add (h b1) (h b2)) (M.neg (h (B.G.add b1 b2))) := e
    rw [e', M.add_assoc, M.add_left_neg, add_zero']
  have hgf := gf0 f g hex
  have hZ := hf_zero f g M n hM d h hD hgf
  have hT : ∀ b a, h (B.G.add b (f.toFun a)) = h b := by
    intro b a
    have e := hD b (f.toFun a)
    rw [hgf, d.sym, d.norm_zero, M.zero_add, hZ, add_zero'] at e
    exact e
  apply Quot.sound
  refine ⟨fun z => h (s z), ?_, fun z w => ?_⟩
  · obtain ⟨a0, ha0⟩ := ker_mem f g hex (s C.G.zero) (hs _)
    show h (s C.G.zero) = M.zero
    rw [← ha0, hZ]
  · obtain ⟨a, ha⟩ := ex_diff f g hex s hs (B.G.add (s z) (s w))
    have hsw : B.G.add (s z) (s w) = B.G.add (s (C.G.add z w)) (f.toFun a) := by
      rw [ha, g.map_add, hs, hs]
      rw [B.G.add_comm (B.G.add (s z) (s w)), ← B.G.add_assoc, add_neg', B.G.zero_add]
    have e := hD (s z) (s w)
    rw [hs, hs, hsw, hT] at e
    show d.f z w = M.add (M.add (h (s z)) (h (s w))) (M.neg (h (s (C.G.add z w))))
    rw [← e, M.add_assoc, add_neg', add_zero']

include hex in
theorem part3b_back (c : SymCocycle2 C.G M) :
    (cohomExt1Pullback f M).toFun ((cohomExt1Pullback g M).toFun (cohomExt1Mk c)) =
      cohomExt1Zero A.G M := by
  show cohomExt1Mk _ = cohomExt1Mk _
  apply congrArg
  apply coc_ext
  intro x y
  show c.f (g.toFun (f.toFun x)) (g.toFun (f.toFun y)) = M.zero
  rw [gf0 f g hex, gf0 f g hex, c.norm_zero]

end P3
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section P3b
variable {p : Nat} {A B C : PDivisibleGroup p} (f : AbHom A.G B.G) (g : AbHom B.G C.G)
  (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
  (M : AbGrp) (d : SymCocycle2 B.G M) (k : A.G.Carrier → M.Carrier)
  (hk : ∀ a a', M.add (d.f (f.toFun a) (f.toFun a')) (k (A.G.add a a')) = M.add (k a) (k a'))

noncomputable def aOf (b : B.G.Carrier) : A.G.Carrier :=
  Classical.choose (ex_diff f g hex s hs b)

theorem aOf_spec (b : B.G.Carrier) :
    B.G.add (f.toFun (aOf f g hex s hs b)) (s (g.toFun b)) = b := by
  have h := Classical.choose_spec (ex_diff f g hex s hs b)
  show B.G.add (f.toFun (Classical.choose (ex_diff f g hex s hs b))) _ = _
  rw [h, B.G.add_assoc, B.G.add_left_neg, add_zero']

noncomputable def Kr (b : B.G.Carrier) : M.Carrier :=
  M.add (k (aOf f g hex s hs b)) (M.neg (d.f (s (g.toFun b)) (f.toFun (aOf f g hex s hs b))))

theorem Kr_pos (b : B.G.Carrier) :
    M.add (Kr f g hex s hs M d k b) (d.f (s (g.toFun b)) (f.toFun (aOf f g hex s hs b))) =
      k (aOf f g hex s hs b) := by
  show M.add (M.add _ (M.neg _)) _ = _
  rw [M.add_assoc, M.add_left_neg, add_zero']

include hk in
theorem S1 (b : B.G.Carrier) (a : A.G.Carrier) :
    M.add (Kr f g hex s hs M d k (B.G.add b (f.toFun a))) (d.f b (f.toFun a)) =
      M.add (Kr f g hex s hs M d k b) (k a) := by
  have hg : g.toFun (B.G.add b (f.toFun a)) = g.toFun b := by
    rw [g.map_add, gf0 f g hex, add_zero']
  have ha : aOf f g hex s hs (B.G.add b (f.toFun a)) = A.G.add (aOf f g hex s hs b) a := by
    apply hex.1
    have e1 := aOf_spec f g hex s hs (B.G.add b (f.toFun a))
    have e2 := aOf_spec f g hex s hs b
    rw [hg] at e1
    rw [f.map_add]
    apply add_right_cancel' B.G (a := s (g.toFun b))
    rw [e1]
    calc B.G.add b (f.toFun a) = B.G.add (B.G.add (f.toFun (aOf f g hex s hs b)) (s (g.toFun b))) (f.toFun a) := by
          rw [e2]
      _ = _ := by ac_rfl
  -- notation
  have e1 := Kr_pos f g hex s hs M d k (B.G.add b (f.toFun a))
  have e2 := Kr_pos f g hex s hs M d k b
  rw [hg, ha] at e1
  generalize hσ : s (g.toFun b) = σ at e1 e2
  generalize ha1 : aOf f g hex s hs b = a1 at e1 e2 ha
  have hb : B.G.add (f.toFun a1) σ = b := by rw [← ha1, ← hσ]; exact aOf_spec f g hex s hs b
  have ek := hk a1 a
  have ecoc := d.cocycle σ (f.toFun a1) (f.toFun a)
  rw [f.map_add] at e1
  -- e1 : Kr b' + d(σ, fa1 + fa) = k(a1 + a); e2 : Kr b + d(σ, fa1) = k a1
  -- ek : d(fa1, fa) + k(a1+a) = k a1 + k a ; ecoc : d(fa1,fa) + d(σ, fa1+fa) = d(σ+fa1, fa) + d(σ, fa1)
  have hb' : B.G.add σ (f.toFun a1) = b := by rw [B.G.add_comm]; exact hb
  rw [hb'] at ecoc
  generalize Kr f g hex s hs M d k (B.G.add b (f.toFun a)) = X at e1 ⊢
  generalize Kr f g hex s hs M d k b = Y at e2 ⊢
  apply add_right_cancel' M (a := M.add (M.add (d.f σ (B.G.add (f.toFun a1) (f.toFun a))) (d.f (f.toFun a1) (f.toFun a))) (d.f σ (f.toFun a1)))
  calc M.add (M.add X (d.f b (f.toFun a)))
        (M.add (M.add (d.f σ (B.G.add (f.toFun a1) (f.toFun a))) (d.f (f.toFun a1) (f.toFun a))) (d.f σ (f.toFun a1)))
      = M.add (M.add (M.add X (d.f σ (B.G.add (f.toFun a1) (f.toFun a))))
          (M.add (d.f b (f.toFun a)) (d.f σ (f.toFun a1)))) (d.f (f.toFun a1) (f.toFun a)) := by ac_rfl
    _ = M.add (M.add (k (A.G.add a1 a))
          (M.add (d.f (f.toFun a1) (f.toFun a)) (d.f σ (B.G.add (f.toFun a1) (f.toFun a))))) (d.f (f.toFun a1) (f.toFun a)) := by
        rw [e1, ← ecoc]
    _ = M.add (M.add (M.add (d.f (f.toFun a1) (f.toFun a)) (k (A.G.add a1 a)))
          (d.f σ (B.G.add (f.toFun a1) (f.toFun a)))) (d.f (f.toFun a1) (f.toFun a)) := by ac_rfl
    _ = M.add (M.add (M.add (k a1) (k a))
          (d.f σ (B.G.add (f.toFun a1) (f.toFun a)))) (d.f (f.toFun a1) (f.toFun a)) := by rw [ek]
    _ = M.add (M.add (M.add (M.add Y (d.f σ (f.toFun a1))) (k a))
          (d.f σ (B.G.add (f.toFun a1) (f.toFun a)))) (d.f (f.toFun a1) (f.toFun a)) := by rw [e2]
    _ = _ := by ac_rfl

end P3b
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section P3c
variable {p : Nat} {A B C : PDivisibleGroup p} (f : AbHom A.G B.G) (g : AbHom B.G C.G)
  (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
  (M : AbGrp) (d : SymCocycle2 B.G M) (k : A.G.Carrier → M.Carrier)
  (hk : ∀ a a', M.add (d.f (f.toFun a) (f.toFun a')) (k (A.G.add a a')) = M.add (k a) (k a'))

/-- the corrected cocycle `d' = d - δ Kr` (normalized). -/
noncomputable def dp (b1 b2 : B.G.Carrier) : M.Carrier :=
  M.add (M.add (M.add (d.f b1 b2) (Kr f g hex s hs M d k (B.G.add b1 b2))) (Kr f g hex s hs M d k B.G.zero))
    (M.neg (M.add (Kr f g hex s hs M d k b1) (Kr f g hex s hs M d k b2)))

theorem dp_pos (b1 b2 : B.G.Carrier) :
    M.add (dp f g hex s hs M d k b1 b2) (M.add (Kr f g hex s hs M d k b1) (Kr f g hex s hs M d k b2)) =
      M.add (M.add (d.f b1 b2) (Kr f g hex s hs M d k (B.G.add b1 b2))) (Kr f g hex s hs M d k B.G.zero) := by
  show M.add (M.add _ (M.neg _)) _ = _
  rw [M.add_assoc, M.add_left_neg, add_zero']

include hk in
theorem L1 (b1 b2 : B.G.Carrier) (a : A.G.Carrier) :
    dp f g hex s hs M d k (B.G.add b1 (f.toFun a)) b2 = dp f g hex s hs M d k b1 b2 := by
  have eP := dp_pos f g hex s hs M d k (B.G.add b1 (f.toFun a)) b2
  have eQ := dp_pos f g hex s hs M d k b1 b2
  have s1 := S1 f g hex s hs M d k hk b1 a
  have s2 := S1 f g hex s hs M d k hk (B.G.add b1 b2) a
  have c1 := d.cocycle b1 (f.toFun a) b2
  have c2 := d.cocycle b1 b2 (f.toFun a)
  have hsym : d.f (f.toFun a) b2 = d.f b2 (f.toFun a) := d.sym _ _
  have hcomm : B.G.add (f.toFun a) b2 = B.G.add b2 (f.toFun a) := B.G.add_comm _ _
  have hassoc : B.G.add (B.G.add b1 (f.toFun a)) b2 = B.G.add (B.G.add b1 b2) (f.toFun a) := by
    rw [B.G.add_assoc, hcomm, ← B.G.add_assoc]
  rw [hsym, hcomm] at c1
  rw [hassoc] at eP
  generalize dp f g hex s hs M d k (B.G.add b1 (f.toFun a)) b2 = P at eP ⊢
  generalize dp f g hex s hs M d k b1 b2 = Q at eQ ⊢
  generalize Kr f g hex s hs M d k (B.G.add b1 (f.toFun a)) = K1a at eP s1
  generalize Kr f g hex s hs M d k (B.G.add (B.G.add b1 b2) (f.toFun a)) = K12a at eP s2
  generalize Kr f g hex s hs M d k b1 = K1 at eQ s1
  generalize Kr f g hex s hs M d k b2 = K2 at eP eQ
  generalize Kr f g hex s hs M d k (B.G.add b1 b2) = K12 at eQ s2
  generalize Kr f g hex s hs M d k B.G.zero = K0 at eP eQ
  generalize d.f (B.G.add b1 (f.toFun a)) b2 = D1 at eP c1
  generalize d.f b1 (f.toFun a) = D2 at s1 c1
  generalize d.f (B.G.add b1 b2) (f.toFun a) = D3 at s2 c2
  generalize d.f b2 (f.toFun a) = D4 at c1 c2
  generalize d.f b1 (B.G.add b2 (f.toFun a)) = D5 at c1 c2
  generalize d.f b1 b2 = D6 at eQ c2
  generalize k a = Ka at s1 s2
  -- eP : P + (K1a + K2) = D1 + K12a + K0 ; eQ : Q + (K1 + K2) = D6 + K12 + K0
  -- s1 : K1a + D2 = K1 + Ka ; s2 : K12a + D3 = K12 + Ka
  -- c1 : D4 + D5 = D1 + D2 ; c2 : D4 + D5 = D3 + D6
  apply add_right_cancel' M (a := M.add (M.add (M.add K1 Ka) K2) D3)
  calc M.add P (M.add (M.add (M.add K1 Ka) K2) D3)
      = M.add (M.add P (M.add (M.add K1a D2) K2)) D3 := by rw [← s1]; ac_rfl
    _ = M.add (M.add (M.add P (M.add K1a K2)) D2) D3 := by ac_rfl
    _ = M.add (M.add (M.add (M.add D1 K12a) K0) D2) D3 := by rw [eP]
    _ = M.add (M.add (M.add D1 D2) (M.add K12a D3)) K0 := by ac_rfl
    _ = M.add (M.add (M.add D3 D6) (M.add K12 Ka)) K0 := by rw [← c1, c2, s2]
    _ = M.add (M.add (M.add (M.add D6 K12) K0) Ka) D3 := by ac_rfl
    _ = M.add (M.add (M.add Q (M.add K1 K2)) Ka) D3 := by rw [eQ]
    _ = _ := by ac_rfl

end P3c
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section P3d
variable {p : Nat} {A B C : PDivisibleGroup p} (f : AbHom A.G B.G) (g : AbHom B.G C.G)
  (hex : IsShortExact f g) (s : C.G.Carrier → B.G.Carrier) (hs : ∀ c, g.toFun (s c) = c)
  (M : AbGrp) (d : SymCocycle2 B.G M) (k : A.G.Carrier → M.Carrier)
  (hk : ∀ a a', M.add (d.f (f.toFun a) (f.toFun a')) (k (A.G.add a a')) = M.add (k a) (k a'))

theorem dp_sym (b1 b2 : B.G.Carrier) : dp f g hex s hs M d k b1 b2 = dp f g hex s hs M d k b2 b1 := by
  unfold dp
  rw [d.sym, B.G.add_comm b1 b2, M.add_comm (Kr f g hex s hs M d k b1)]

theorem dp_coc (u v w : B.G.Carrier) :
    M.add (dp f g hex s hs M d k v w) (dp f g hex s hs M d k u (B.G.add v w)) =
      M.add (dp f g hex s hs M d k (B.G.add u v) w) (dp f g hex s hs M d k u v) := by
  have E1 := dp_pos f g hex s hs M d k v w
  have E2 := dp_pos f g hex s hs M d k u (B.G.add v w)
  have E3 := dp_pos f g hex s hs M d k (B.G.add u v) w
  have E4 := dp_pos f g hex s hs M d k u v
  have Cc := d.cocycle u v w
  rw [← B.G.add_assoc] at E2
  generalize dp f g hex s hs M d k v w = X1 at E1 ⊢
  generalize dp f g hex s hs M d k u (B.G.add v w) = X2 at E2 ⊢
  generalize dp f g hex s hs M d k (B.G.add u v) w = X3 at E3 ⊢
  generalize dp f g hex s hs M d k u v = X4 at E4 ⊢
  generalize Kr f g hex s hs M d k u = Ku at E2 E4
  generalize Kr f g hex s hs M d k v = Kv at E1 E4
  generalize Kr f g hex s hs M d k w = Kw at E1 E3
  generalize Kr f g hex s hs M d k (B.G.add v w) = Kvw at E1 E2
  generalize Kr f g hex s hs M d k (B.G.add u v) = Kuv at E3 E4
  generalize Kr f g hex s hs M d k (B.G.add (B.G.add u v) w) = Kuvw at E2 E3
  generalize Kr f g hex s hs M d k B.G.zero = K0 at E1 E2 E3 E4
  generalize d.f v w = Dvw at E1 Cc
  generalize d.f u (B.G.add v w) = Du at E2 Cc
  generalize d.f (B.G.add u v) w = Duv at E3 Cc
  generalize d.f u v = D4 at E4 Cc
  apply add_right_cancel' M (a := M.add (M.add (M.add (M.add Kv Kw) Ku) Kvw) Kuv)
  calc M.add (M.add X1 X2) (M.add (M.add (M.add (M.add Kv Kw) Ku) Kvw) Kuv)
      = M.add (M.add (M.add X1 (M.add Kv Kw)) (M.add X2 (M.add Ku Kvw))) Kuv := by ac_rfl
    _ = M.add (M.add (M.add (M.add Dvw Kvw) K0) (M.add (M.add Du Kuvw) K0)) Kuv := by rw [E1, E2]
    _ = M.add (M.add (M.add Dvw Du) (M.add Kuvw K0)) (M.add (M.add Kvw K0) Kuv) := by ac_rfl
    _ = M.add (M.add (M.add Duv D4) (M.add Kuvw K0)) (M.add (M.add Kvw K0) Kuv) := by rw [Cc]
    _ = M.add (M.add (M.add (M.add Duv Kuvw) K0) (M.add (M.add D4 Kuv) K0)) Kvw := by ac_rfl
    _ = M.add (M.add (M.add X3 (M.add Kuv Kw)) (M.add X4 (M.add Ku Kv))) Kvw := by rw [E3, E4]
    _ = _ := by ac_rfl

theorem dp_zero (b : B.G.Carrier) : dp f g hex s hs M d k B.G.zero b = M.zero := by
  have E := dp_pos f g hex s hs M d k B.G.zero b
  rw [B.G.zero_add, d.norm_zero, M.zero_add] at E
  apply add_right_cancel' M (a := M.add (Kr f g hex s hs M d k B.G.zero) (Kr f g hex s hs M d k b))
  rw [E, M.zero_add, M.add_comm]

include hk in
theorem L1' (b1 b2 : B.G.Carrier) (a : A.G.Carrier) :
    dp f g hex s hs M d k b1 (B.G.add b2 (f.toFun a)) = dp f g hex s hs M d k b1 b2 := by
  rw [dp_sym, L1 f g hex s hs M d k hk, dp_sym]

include hk in
theorem dp_g (b1 b2 : B.G.Carrier) :
    dp f g hex s hs M d k b1 b2 = dp f g hex s hs M d k (s (g.toFun b1)) (s (g.toFun b2)) := by
  have e1 := aOf_spec f g hex s hs b1
  have e2 := aOf_spec f g hex s hs b2
  rw [B.G.add_comm] at e1 e2
  conv => lhs; rw [← e1, ← e2]
  rw [L1 f g hex s hs M d k hk, L1' f g hex s hs M d k hk]

/-- the descended cocycle on `C`. -/
noncomputable def descCoc (hk : ∀ a a', M.add (d.f (f.toFun a) (f.toFun a')) (k (A.G.add a a')) = M.add (k a) (k a')) :
    SymCocycle2 C.G M where
  f z w := dp f g hex s hs M d k (s z) (s w)
  sym z w := dp_sym f g hex s hs M d k _ _
  norm_zero w := by
    obtain ⟨a0, ha0⟩ := ker_mem f g hex (s C.G.zero) (hs _)
    show dp f g hex s hs M d k (s C.G.zero) (s w) = M.zero
    rw [← ha0, ← B.G.zero_add (f.toFun a0), L1 f g hex s hs M d k hk, dp_zero]
  cocycle x y z := by
    show M.add (dp f g hex s hs M d k (s y) (s z)) (dp f g hex s hs M d k (s x) (s (C.G.add y z))) =
      M.add (dp f g hex s hs M d k (s (C.G.add x y)) (s z)) (dp f g hex s hs M d k (s x) (s y))
    have h1 : dp f g hex s hs M d k (s x) (s (C.G.add y z)) = dp f g hex s hs M d k (s x) (B.G.add (s y) (s z)) := by
      rw [dp_g f g hex s hs M d k hk (s x) (B.G.add (s y) (s z)), g.map_add, hs, hs, hs]
    have h2 : dp f g hex s hs M d k (s (C.G.add x y)) (s z) = dp f g hex s hs M d k (B.G.add (s x) (s y)) (s z) := by
      rw [dp_g f g hex s hs M d k hk (B.G.add (s x) (s y)) (s z), g.map_add, hs, hs, hs]
    rw [h1, h2, dp_coc]

theorem descCoc_rel :
    CohomExt1Rel B.G M
      ⟨fun x y => (descCoc f g hex s hs M d k hk).f (g.toFun x) (g.toFun y), fun x y => (descCoc f g hex s hs M d k hk).sym _ _,
        fun x => by rw [hom_zero', (descCoc f g hex s hs M d k hk).norm_zero],
        fun x y z => by rw [g.map_add, g.map_add, (descCoc f g hex s hs M d k hk).cocycle]⟩ d := by
  refine ⟨fun b => M.add (Kr f g hex s hs M d k B.G.zero) (M.neg (Kr f g hex s hs M d k b)), ?_, fun b1 b2 => ?_⟩
  · show M.add _ (M.neg _) = _; rw [add_neg']
  show M.add (dp f g hex s hs M d k (s (g.toFun b1)) (s (g.toFun b2))) (M.neg (d.f b1 b2)) =
    M.add (M.add (M.add (Kr f g hex s hs M d k B.G.zero) (M.neg (Kr f g hex s hs M d k b1)))
      (M.add (Kr f g hex s hs M d k B.G.zero) (M.neg (Kr f g hex s hs M d k b2))))
      (M.neg (M.add (Kr f g hex s hs M d k B.G.zero) (M.neg (Kr f g hex s hs M d k (B.G.add b1 b2)))))
  rw [← dp_g f g hex s hs M d k hk]
  have E := dp_pos f g hex s hs M d k b1 b2
  rw [neg_add', neg_neg']
  generalize dp f g hex s hs M d k b1 b2 = X at E ⊢
  generalize Kr f g hex s hs M d k b1 = K1 at E ⊢
  generalize Kr f g hex s hs M d k b2 = K2 at E ⊢
  generalize Kr f g hex s hs M d k (B.G.add b1 b2) = K12 at E ⊢
  generalize Kr f g hex s hs M d k B.G.zero = K0 at E ⊢
  generalize d.f b1 b2 = D at E ⊢
  apply add_right_cancel' M (a := M.add (M.add D K1) K2)
  calc M.add (M.add X (M.neg D)) (M.add (M.add D K1) K2)
      = M.add (M.add X (M.add K1 K2)) (M.add D (M.neg D)) := by ac_rfl
    _ = M.add (M.add (M.add D K12) K0) (M.add (M.neg K0) K0) := by rw [E, add_neg', add_zero', M.add_left_neg, add_zero']
    _ = M.add (M.add (M.add (M.add K0 (M.add (M.neg K1) K1)) (M.add K0 (M.add (M.neg K2) K2)))
          (M.add (M.neg K0) K12)) D := by
        rw [M.add_left_neg K1, M.add_left_neg K2]; simp only [add_zero']; ac_rfl
    _ = _ := by ac_rfl

end P3d
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

theorem add_of_eq_sub (M : AbGrp) {x y z : M.Carrier} (h : x = M.add y (M.neg z)) : M.add x z = y := by
  rw [h, M.add_assoc, M.add_left_neg, add_zero']

theorem part3_gen (p : Nat) (A B C : PDivisibleGroup p)
      (f : AbHom A.G B.G) (g : AbHom B.G C.G) (hex : IsShortExact f g)
      (hsec : ∃ s : C.G.Carrier → B.G.Carrier, ∀ c, g.toFun (s c) = c)
      (M : AbGrp) (n : Nat) (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) :
      (∀ x y : CohomExt1 C.G M,
        (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y → x = y) ∧
      (∀ y : CohomExt1 B.G M,
        (cohomExt1Pullback f M).toFun y = cohomExt1Zero A.G M ↔
        ∃ x : CohomExt1 C.G M, (cohomExt1Pullback g M).toFun x = y) := by
  obtain ⟨s, hs⟩ := hsec
  refine ⟨part3a f g hex s hs M n hM, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · induction y using Quot.ind with | mk d =>
    have hy' : cohomExt1Mk (⟨fun x y => d.f (f.toFun x) (f.toFun y), fun x y => d.sym _ _,
        fun x => by rw [hom_zero', d.norm_zero],
        fun x y z => by rw [f.map_add, f.map_add, d.cocycle]⟩ : SymCocycle2 A.G M) =
        cohomExt1Mk (symCocycle2Zero A.G M) := hy
    obtain ⟨k, _, kk⟩ := rel_of_eq hy'
    have hk : ∀ a a', M.add (d.f (f.toFun a) (f.toFun a')) (k (A.G.add a a')) = M.add (k a) (k a') := by
      intro a a'
      have e : M.add (d.f (f.toFun a) (f.toFun a')) (M.neg M.zero) =
          M.add (M.add (k a) (k a')) (M.neg (k (A.G.add a a'))) := kk a a'
      rw [neg_zero', add_zero'] at e
      exact add_of_eq_sub M e
    exact ⟨cohomExt1Mk (descCoc f g hex s hs M d k hk), Quot.sound (descCoc_rel f g hex s hs M d k hk)⟩
  · obtain ⟨x, rfl⟩ := hy
    induction x using Quot.ind with | mk c =>
    exact part3b_back f g hex M c

end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section Q
variable (p : Nat) (hp : 0 < p)

def qmk (a k : Nat) : QpModZp p := Quot.mk (qpRel p) (a, k)

theorem q_nsmul (m a k : Nat) :
    (qpModZpAbGrp p hp).nsmul m (qmk p a k) = qmk p (m * a) k := by
  induction m with
  | zero =>
    exact Quot.sound (by
      show (0 * p ^ k) % p ^ (0 + k) = (0 * a * p ^ 0) % p ^ (0 + k)
      simp only [Nat.zero_mul])
  | succ j ih =>
    show (qpModZpAbGrp p hp).add (qmk p a k) ((qpModZpAbGrp p hp).nsmul j (qmk p a k)) = _
    rw [ih]
    exact Quot.sound (by
      show ((a * p ^ k + j * a * p ^ k) * p ^ k) % p ^ (k + k + k) =
           ((j + 1) * a * p ^ (k + k)) % p ^ (k + k + k)
      rw [Nat.add_mul j 1 a, Nat.one_mul, Nat.add_comm (j * a) a,
          Nat.add_mul, Nat.add_mul,
          Nat.mul_assoc a (p ^ k) (p ^ k), ← Nat.pow_add,
          Nat.mul_assoc (j * a) (p ^ k) (p ^ k), ← Nat.pow_add])

theorem q_scale (a k m : Nat) : qmk p a k = qmk p (a * p ^ m) (k + m) :=
  Quot.sound (by
    show (a * p ^ (k + m)) % p ^ (k + (k + m)) = (a * p ^ m * p ^ k) % p ^ (k + (k + m))
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm m k])

theorem q_zero_of_dvd (a k : Nat) (h : p ^ k ∣ a) : qmk p a k = (qpModZpAbGrp p hp).zero :=
  Quot.sound (by
    show (a * p ^ 0) % p ^ (k + 0) = (0 * p ^ k) % p ^ (k + 0)
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd h)

include hp in
theorem zeroP_wd (x y : Nat × Nat) (h : qpRel p x y) : (p ^ x.2 ∣ x.1) = (p ^ y.2 ∣ y.1) := by
  have h' : (x.1 * p ^ y.2) % p ^ (x.2 + y.2) = (y.1 * p ^ x.2) % p ^ (x.2 + y.2) := h
  have hpx : 0 < p ^ x.2 := Nat.pow_pos hp
  have hpy : 0 < p ^ y.2 := Nat.pow_pos hp
  apply propext
  constructor
  · intro hd
    have h1 : (x.1 * p ^ y.2) % p ^ (x.2 + y.2) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [Nat.pow_add]; exact Nat.mul_dvd_mul hd (Nat.dvd_refl _)
    rw [h1] at h'
    have h2 : p ^ x.2 * p ^ y.2 ∣ p ^ x.2 * y.1 := by
      rw [← Nat.pow_add, Nat.mul_comm]; exact Nat.dvd_of_mod_eq_zero h'.symm
    exact Nat.dvd_of_mul_dvd_mul_left hpx h2
  · intro hd
    have h1 : (y.1 * p ^ x.2) % p ^ (x.2 + y.2) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      rw [Nat.add_comm, Nat.pow_add]; exact Nat.mul_dvd_mul hd (Nat.dvd_refl _)
    rw [← h'] at h1
    have h2 : p ^ y.2 * p ^ x.2 ∣ p ^ y.2 * x.1 := by
      rw [← Nat.pow_add, Nat.mul_comm, Nat.add_comm]; exact Nat.dvd_of_mod_eq_zero h1
    exact Nat.dvd_of_mul_dvd_mul_left hpy h2

def zeroP : QpModZp p → Prop := Quot.lift (fun x : Nat × Nat => p ^ x.2 ∣ x.1) (zeroP_wd p hp)

theorem dvd_of_q_zero (a k : Nat) (h : qmk p a k = (qpModZpAbGrp p hp).zero) : p ^ k ∣ a := by
  have e : (p ^ k ∣ a) = (p ^ 0 ∣ 0) := congrArg (zeroP p hp) h
  rw [e]; exact Nat.dvd_zero _

theorem kerN_cyclic (n : Nat) (t : QpModZp p)
    (ht : (qpModZpAbGrp p hp).nsmul (p ^ n) t = (qpModZpAbGrp p hp).zero) :
    ∃ j, t = qmk p j n := by
  induction t using Quot.ind with | mk x =>
  obtain ⟨a, k⟩ := x
  have h1 : qmk p (p ^ n * a) k = (qpModZpAbGrp p hp).zero := by rw [← q_nsmul]; exact ht
  have hd := dvd_of_q_zero p hp _ _ h1
  by_cases hkn : k ≤ n
  · refine ⟨a * p ^ (n - k), ?_⟩
    show qmk p a k = _
    rw [q_scale p a k (n - k), Nat.add_sub_cancel' hkn]
  · have hk : k = n + (k - n) := by omega
    rw [hk, Nat.pow_add] at hd
    have hd2 : p ^ (k - n) ∣ a := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp) hd
    obtain ⟨j, hj⟩ := hd2
    refine ⟨j, ?_⟩
    show qmk p a k = _
    rw [q_scale p j n (k - n), ← hk, hj, Nat.mul_comm]

include hp in
/-- `⌊p^n x⌋ mod p^n`, well defined on `Q_p/Z_p`. -/
theorem iota_val (n a k : Nat) : (a * p ^ n / p ^ k) % p ^ n = (a % p ^ k) * p ^ n / p ^ k := by
  have hk : 0 < p ^ k := Nat.pow_pos hp
  have hn : 0 < p ^ n := Nat.pow_pos hp
  have hdm := Nat.div_add_mod a (p ^ k)
  have e : a * p ^ n = p ^ k * (a / p ^ k * p ^ n) + (a % p ^ k) * p ^ n := by
    conv => lhs; rw [← hdm]
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_right]
  apply Nat.mod_eq_of_lt
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hk) hn

include hp in
theorem iota_wd (n : Nat) (x y : Nat × Nat) (h : qpRel p x y) :
    (x.1 * p ^ n / p ^ x.2) % p ^ n = (y.1 * p ^ n / p ^ y.2) % p ^ n := by
  have h' : (x.1 * p ^ y.2) % p ^ (x.2 + y.2) = (y.1 * p ^ x.2) % p ^ (x.2 + y.2) := h
  have hpx : 0 < p ^ x.2 := Nat.pow_pos hp
  have hpy : 0 < p ^ y.2 := Nat.pow_pos hp
  rw [Nat.pow_add, Nat.mul_mod_mul_right] at h'
  rw [Nat.mul_comm (p ^ x.2), Nat.mul_mod_mul_right] at h'
  -- h' : x.1 % p^x2 * p^y2 = y.1 % p^y2 * p^x2
  rw [iota_val p hp, iota_val p hp]
  rw [← Nat.mul_div_mul_right _ _ hpy, ← Nat.mul_div_mul_left (y.1 % p ^ y.2 * p ^ n) (p ^ y.2) hpx]
  have : x.1 % p ^ x.2 * p ^ n * p ^ y.2 = p ^ x.2 * (y.1 % p ^ y.2 * p ^ n) := by
    rw [Nat.mul_right_comm, h']; ac_rfl
  rw [this]

def iotaQ (n : Nat) : (qpModZpAbGrp p hp).Carrier → (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).Carrier :=
  Quot.lift (fun x : Nat × Nat => ⟨(x.1 * p ^ n / p ^ x.2) % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩)
    (fun x y h => Fin.ext (iota_wd p hp n x y h))

theorem iota_mk (n j : Nat) : (iotaQ p hp n (qmk p j n)).val = j % p ^ n := by
  show (j * p ^ n / p ^ n) % p ^ n = _
  rw [Nat.mul_div_cancel _ (Nat.pow_pos hp)]

theorem iota_add (n : Nat) (t1 t2 : (qpModZpAbGrp p hp).Carrier)
    (h1 : (qpModZpAbGrp p hp).nsmul (p ^ n) t1 = (qpModZpAbGrp p hp).zero)
    (h2 : (qpModZpAbGrp p hp).nsmul (p ^ n) t2 = (qpModZpAbGrp p hp).zero) :
    iotaQ p hp n ((qpModZpAbGrp p hp).add t1 t2) =
      (zmodAbGrp (p ^ n) (Nat.pow_pos hp)).add (iotaQ p hp n t1) (iotaQ p hp n t2) := by
  obtain ⟨j1, rfl⟩ := kerN_cyclic p hp n t1 h1
  obtain ⟨j2, rfl⟩ := kerN_cyclic p hp n t2 h2
  apply Fin.ext
  show ((j1 * p ^ n + j2 * p ^ n) * p ^ n / p ^ (n + n)) % p ^ n =
    ((iotaQ p hp n (qmk p j1 n)).val + (iotaQ p hp n (qmk p j2 n)).val) % p ^ n
  rw [iota_mk, iota_mk, ← Nat.add_mul, Nat.pow_add, Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos hp) (Nat.pow_pos hp)), Nat.add_mod]

end Q
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section HnGen
variable {G M : AbGrp}

theorem hn_cocAdd (c1 c2 : SymCocycle2 G M) (x : G.Carrier) (m : Nat) :
    hn (symCocycle2Add G M c1 c2) x m = M.add (hn c1 x m) (hn c2 x m) := by
  induction m with
  | zero => exact (M.zero_add _).symm
  | succ k ih =>
    show M.add (hn (symCocycle2Add G M c1 c2) x k) (M.add (c1.f _ _) (c2.f _ _)) =
      M.add (M.add (hn c1 x k) (c1.f _ _)) (M.add (hn c2 x k) (c2.f _ _))
    rw [ih]; ac_rfl

theorem hn_cocNeg (c : SymCocycle2 G M) (x : G.Carrier) (m : Nat) :
    hn (symCocycle2Neg G M c) x m = M.neg (hn c x m) := by
  induction m with
  | zero => exact (neg_zero' M).symm
  | succ k ih =>
    show M.add (hn (symCocycle2Neg G M c) x k) (M.neg (c.f _ _)) = M.neg (M.add (hn c x k) (c.f _ _))
    rw [ih, neg_add']

theorem hn_nsmulCoc (a : Nat) (c : SymCocycle2 G M) (x : G.Carrier) (m : Nat) :
    hn (nsmulCoc a c) x m = M.nsmul a (hn c x m) := by
  induction a with
  | zero =>
    show hn (symCocycle2Zero G M) x m = M.zero
    induction m with
    | zero => rfl
    | succ k ih => show M.add (hn (symCocycle2Zero G M) x k) M.zero = M.zero; rw [ih, M.zero_add]
  | succ j ih =>
    show hn (symCocycle2Add G M c (nsmulCoc j c)) x m = M.add (hn c x m) (M.nsmul j (hn c x m))
    rw [hn_cocAdd, ih]

theorem hn_cob (c : SymCocycle2 G M) (h : G.Carrier → M.Carrier) (h0 : h G.zero = M.zero)
    (hc : ∀ x y, c.f x y = M.add (M.add (h x) (h y)) (M.neg (h (G.add x y)))) (x : G.Carrier) (m : Nat) :
    M.add (hn c x m) (h (G.nsmul m x)) = M.nsmul m (h x) := by
  induction m with
  | zero => show M.add M.zero (h G.zero) = M.zero; rw [h0, M.zero_add]
  | succ k ih =>
    show M.add (M.add (hn c x k) (c.f x (G.nsmul k x))) (h (G.add x (G.nsmul k x))) =
      M.add (h x) (M.nsmul k (h x))
    rw [hc, ← ih]
    calc M.add (M.add (hn c x k) (M.add (M.add (h x) (h (G.nsmul k x))) (M.neg (h (G.add x (G.nsmul k x))))))
          (h (G.add x (G.nsmul k x)))
        = M.add (M.add (h x) (M.add (hn c x k) (h (G.nsmul k x))))
            (M.add (M.neg (h (G.add x (G.nsmul k x)))) (h (G.add x (G.nsmul k x)))) := by ac_rfl
      _ = _ := by rw [M.add_left_neg, add_zero']

theorem hn_add_n (c : SymCocycle2 G M) (x : G.Carrier) (m k : Nat) :
    hn c x (m + k) = M.add (M.add (hn c x m) (hn c x k)) (c.f (G.nsmul m x) (G.nsmul k x)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    show hn c x k = M.add (M.add M.zero (hn c x k)) (c.f G.zero (G.nsmul k x))
    rw [c.norm_zero, M.zero_add, add_zero']
  | succ j ih =>
    rw [Nat.succ_add]
    show M.add (hn c x (j + k)) (c.f x (G.nsmul (j + k) x)) =
      M.add (M.add (M.add (hn c x j) (c.f x (G.nsmul j x))) (hn c x k))
        (c.f (G.add x (G.nsmul j x)) (G.nsmul k x))
    rw [ih, nsmul_add_n]
    have e := c.cocycle x (G.nsmul j x) (G.nsmul k x)
    calc M.add (M.add (M.add (hn c x j) (hn c x k)) (c.f (G.nsmul j x) (G.nsmul k x)))
          (c.f x (G.add (G.nsmul j x) (G.nsmul k x)))
        = M.add (M.add (hn c x j) (hn c x k))
            (M.add (c.f (G.nsmul j x) (G.nsmul k x)) (c.f x (G.add (G.nsmul j x) (G.nsmul k x)))) := by ac_rfl
      _ = M.add (M.add (hn c x j) (hn c x k))
            (M.add (c.f (G.add x (G.nsmul j x)) (G.nsmul k x)) (c.f x (G.nsmul j x))) := by rw [e]
      _ = _ := by ac_rfl

theorem hn_mul (c : SymCocycle2 G M) (x : G.Carrier) (a b : Nat) :
    hn c x (a * b) = M.add (M.nsmul a (hn c x b)) (hn c (G.nsmul b x) a) := by
  induction a with
  | zero => rw [Nat.zero_mul]; exact (M.zero_add _).symm
  | succ j ih =>
    rw [Nat.succ_mul, hn_add_n, ih]
    show _ = M.add (M.add (hn c x b) (M.nsmul j (hn c x b)))
      (M.add (hn c (G.nsmul b x) j) (c.f (G.nsmul b x) (G.nsmul j (G.nsmul b x))))
    rw [← nsmul_mul', c.sym (G.nsmul (j * b) x)]
    ac_rfl

/-- pushforward of a cocycle along a coefficient homomorphism. -/
theorem hn_push {M' : AbGrp} (ψ : AbHom M M') (c : SymCocycle2 G M) (c' : SymCocycle2 G M')
    (hc : ∀ x y, c'.f x y = ψ.toFun (c.f x y)) (x : G.Carrier) (m : Nat) :
    hn c' x m = ψ.toFun (hn c x m) := by
  induction m with
  | zero => exact (hom_zero' ψ).symm
  | succ k ih =>
    show M'.add (hn c' x k) (c'.f _ _) = ψ.toFun (M.add (hn c x k) (c.f _ _))
    rw [ih, hc, ψ.map_add]

end HnGen

theorem nsmul_neg' (A : AbGrp) (m : Nat) (x : A.Carrier) : A.nsmul m (A.neg x) = A.neg (A.nsmul m x) :=
  hom_neg' (abHomNsmul A m) x

theorem nsmul_comm' (A : AbGrp) (m k : Nat) (x : A.Carrier) :
    A.nsmul m (A.nsmul k x) = A.nsmul k (A.nsmul m x) := by
  rw [← nsmul_mul', ← nsmul_mul', Nat.mul_comm]

theorem zmod_nsmul (N : Nat) (hN : 0 < N) (j : Nat) (m : (zmodAbGrp N hN).Carrier) :
    ((zmodAbGrp N hN).nsmul j m).val = (j * m.val) % N := by
  induction j with
  | zero => show 0 = (0 * m.val) % N; rw [Nat.zero_mul, Nat.zero_mod]
  | succ k ih =>
    show (m.val + ((zmodAbGrp N hN).nsmul k m).val) % N = _
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

theorem zmod_torsion (N : Nat) (hN : 0 < N) (m : (zmodAbGrp N hN).Carrier) :
    (zmodAbGrp N hN).nsmul N m = (zmodAbGrp N hN).zero := by
  apply Fin.ext
  rw [zmod_nsmul]
  show (N * m.val) % N = 0
  exact Nat.mul_mod_right _ _

theorem nsmul_mod_of_torsion (A : AbGrp) (N : Nat) (q : A.Carrier) (hq : A.nsmul N q = A.zero) (m : Nat) :
    A.nsmul (m % N) q = A.nsmul m q := by
  conv => rhs; rw [← Nat.mod_add_div m N]
  rw [nsmul_add_n, Nat.mul_comm, nsmul_mul', hq, nsmul_zero', add_zero']

end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section Level
variable (p : Nat) (hp : 0 < p) (n : Nat)

abbrev QQ := qpModZpAbGrp p hp
abbrev MM := zmodAbGrp (p ^ n) (Nat.pow_pos hp)

def xn : (QQ p hp).Carrier := qmk p 1 n

theorem N_xn : (QQ p hp).nsmul (p ^ n) (xn p hp n) = (QQ p hp).zero := by
  show (QQ p hp).nsmul (p ^ n) (qmk p 1 n) = _
  rw [q_nsmul, Nat.mul_one]
  exact q_zero_of_dvd p hp _ _ (Nat.dvd_refl _)

def phiFun (c : SymCocycle2 (QQ p hp) (MM p hp n)) : (MM p hp n).Carrier := hn c (xn p hp n) (p ^ n)

theorem phi_cob (c : SymCocycle2 (QQ p hp) (MM p hp n)) (hc : IsCoboundary2 (QQ p hp) (MM p hp n) c) :
    phiFun p hp n c = (MM p hp n).zero := by
  obtain ⟨h, h0, hh⟩ := hc
  have e := hn_cob c h h0 hh (xn p hp n) (p ^ n)
  rw [N_xn, h0, add_zero', zmod_torsion] at e
  exact e

theorem phi_wd (c1 c2 : SymCocycle2 (QQ p hp) (MM p hp n)) (h : CohomExt1Rel _ _ c1 c2) :
    phiFun p hp n c1 = phiFun p hp n c2 := by
  have e := phi_cob p hp n _ h
  unfold phiFun at e ⊢
  rw [hn_cocAdd, hn_cocNeg] at e
  exact eq_of_sub' _ e

def phiMap : AbHom (cohomExt1AbGrp (QQ p hp) (MM p hp n)) (MM p hp n) where
  toFun := Quot.lift (phiFun p hp n) (phi_wd p hp n)
  map_add a b := by
    induction a using Quot.ind with | mk c1 =>
    induction b using Quot.ind with | mk c2 =>
    exact hn_cocAdd c1 c2 _ _

theorem phiMap_mk (c : SymCocycle2 (QQ p hp) (MM p hp n)) :
    (phiMap p hp n).toFun (cohomExt1Mk c) = phiFun p hp n c := rfl

noncomputable def qdiv (x : (QQ p hp).Carrier) : (QQ p hp).Carrier := by
  classical
  exact if x = (QQ p hp).zero then (QQ p hp).zero else Classical.choose (pdiv_pow (qpModZpPDiv p hp) n x)

theorem qdiv_spec (x : (QQ p hp).Carrier) : (QQ p hp).nsmul (p ^ n) (qdiv p hp n x) = x := by
  unfold qdiv
  by_cases hx : x = (QQ p hp).zero
  · rw [if_pos hx, hx]; exact nsmul_zero' _ _
  · rw [if_neg hx]; exact Classical.choose_spec (pdiv_pow (qpModZpPDiv p hp) n x)

theorem qdiv_zero : qdiv p hp n (QQ p hp).zero = (QQ p hp).zero := by
  unfold qdiv; exact if_pos rfl

theorem kerN_of (t : (QQ p hp).Carrier) (ht : (QQ p hp).nsmul (p ^ n) t = (QQ p hp).zero) :
    ∃ j, t = (QQ p hp).nsmul j (xn p hp n) := by
  obtain ⟨j, rfl⟩ := kerN_cyclic p hp n t ht
  exact ⟨j, by show _ = (QQ p hp).nsmul j (qmk p 1 n); rw [q_nsmul, Nat.mul_one]⟩

theorem ker_nsmul_xn (j : Nat) : (QQ p hp).nsmul (p ^ n) ((QQ p hp).nsmul j (xn p hp n)) = (QQ p hp).zero := by
  rw [nsmul_comm', N_xn, nsmul_zero']

theorem delta_ker (x y : (QQ p hp).Carrier) :
    (QQ p hp).nsmul (p ^ n) ((QQ p hp).add ((QQ p hp).add (qdiv p hp n x) (qdiv p hp n y))
      ((QQ p hp).neg (qdiv p hp n ((QQ p hp).add x y)))) = (QQ p hp).zero := by
  rw [nsmul_add_x, nsmul_add_x, nsmul_neg', qdiv_spec, qdiv_spec, qdiv_spec, add_neg']

/-- the vanishing theorem: a cocycle with `phi = 0` is a coboundary. -/
theorem vanish (d : SymCocycle2 (QQ p hp) (MM p hp n)) (h0 : phiFun p hp n d = (MM p hp n).zero) :
    IsCoboundary2 (QQ p hp) (MM p hp n) d := by
  have hM := zmod_torsion (p ^ n) (Nat.pow_pos hp)
  have hadd : ∀ u t, (QQ p hp).nsmul (p ^ n) t = (QQ p hp).zero →
      hn d ((QQ p hp).add u t) (p ^ n) = (MM p hp n).add (hn d u (p ^ n)) (hn d t (p ^ n)) := by
    intro u t ht
    have e := key_identity d u t (p ^ n)
    rw [ht, d.sym, d.norm_zero, hM, (MM p hp n).zero_add, (MM p hp n).zero_add] at e
    exact e.symm
  have hker : ∀ t, (QQ p hp).nsmul (p ^ n) t = (QQ p hp).zero → hn d t (p ^ n) = (MM p hp n).zero := by
    intro t ht
    obtain ⟨j, rfl⟩ := kerN_of p hp n t ht
    induction j with
    | zero => exact hn_zero d _
    | succ k ih =>
      show hn d ((QQ p hp).add (xn p hp n) ((QQ p hp).nsmul k (xn p hp n))) (p ^ n) = _
      rw [hadd _ _ (ker_nsmul_xn p hp n k), ih (ker_nsmul_xn p hp n k)]
      unfold phiFun at h0
      rw [h0, (MM p hp n).zero_add]
  refine ⟨fun x => (MM p hp n).neg (hn d (qdiv p hp n x) (p ^ n)), ?_, fun x y => ?_⟩
  · show (MM p hp n).neg (hn d (qdiv p hp n (QQ p hp).zero) (p ^ n)) = _
    rw [qdiv_zero, hn_zero, neg_zero']
  · -- qdiv x + qdiv y = qdiv (x+y) + t with t in ker N
    have ht := delta_ker p hp n x y
    have hsplit : (QQ p hp).add (qdiv p hp n x) (qdiv p hp n y) =
        (QQ p hp).add (qdiv p hp n ((QQ p hp).add x y))
          ((QQ p hp).add ((QQ p hp).add (qdiv p hp n x) (qdiv p hp n y))
            ((QQ p hp).neg (qdiv p hp n ((QQ p hp).add x y)))) := by
      rw [(QQ p hp).add_comm _ ((QQ p hp).neg _), ← (QQ p hp).add_assoc, add_neg', (QQ p hp).zero_add]
    have e := key_identity d (qdiv p hp n x) (qdiv p hp n y) (p ^ n)
    rw [qdiv_spec, qdiv_spec, hM, (MM p hp n).zero_add, hsplit, hadd _ _ ht, hker _ ht, add_zero'] at e
    show d.f x y = (MM p hp n).add ((MM p hp n).add ((MM p hp n).neg (hn d (qdiv p hp n x) (p ^ n)))
      ((MM p hp n).neg (hn d (qdiv p hp n y) (p ^ n))))
      ((MM p hp n).neg ((MM p hp n).neg (hn d (qdiv p hp n ((QQ p hp).add x y)) (p ^ n))))
    rw [neg_neg', ← e]
    generalize hn d (qdiv p hp n x) (p ^ n) = A1
    generalize hn d (qdiv p hp n y) (p ^ n) = A2
    calc d.f x y = (MM p hp n).add (d.f x y)
          ((MM p hp n).add ((MM p hp n).add ((MM p hp n).neg A1) A1) ((MM p hp n).add ((MM p hp n).neg A2) A2)) := by
          rw [(MM p hp n).add_left_neg, (MM p hp n).add_left_neg, (MM p hp n).zero_add, add_zero']
      _ = _ := by ac_rfl

end Level
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section Level2
variable (p : Nat) (hp : 0 < p) (n : Nat)

noncomputable def qdelta (x y : (QQ p hp).Carrier) : (QQ p hp).Carrier :=
  (QQ p hp).add ((QQ p hp).add (qdiv p hp n x) (qdiv p hp n y)) ((QQ p hp).neg (qdiv p hp n ((QQ p hp).add x y)))

theorem qdelta_ker (x y : (QQ p hp).Carrier) :
    (QQ p hp).nsmul (p ^ n) (qdelta p hp n x y) = (QQ p hp).zero := delta_ker p hp n x y

theorem iota_zero : iotaQ p hp n (QQ p hp).zero = (MM p hp n).zero := by
  apply Fin.ext
  show (0 * p ^ n / p ^ 0) % p ^ n = 0
  rw [Nat.zero_mul, Nat.zero_div, Nat.zero_mod]

theorem qdelta_comm (x y : (QQ p hp).Carrier) : qdelta p hp n x y = qdelta p hp n y x := by
  unfold qdelta; rw [(QQ p hp).add_comm (qdiv p hp n x), (QQ p hp).add_comm x]

theorem qdelta_coc (x y z : (QQ p hp).Carrier) :
    (QQ p hp).add (qdelta p hp n y z) (qdelta p hp n x ((QQ p hp).add y z)) =
      (QQ p hp).add (qdelta p hp n ((QQ p hp).add x y) z) (qdelta p hp n x y) := by
  unfold qdelta
  rw [← (QQ p hp).add_assoc x y z]
  generalize qdiv p hp n x = X
  generalize qdiv p hp n y = Y
  generalize qdiv p hp n z = Z
  generalize qdiv p hp n ((QQ p hp).add y z) = YZ
  generalize qdiv p hp n ((QQ p hp).add x y) = XY
  generalize qdiv p hp n ((QQ p hp).add ((QQ p hp).add x y) z) = XYZ
  calc (QQ p hp).add ((QQ p hp).add ((QQ p hp).add Y Z) ((QQ p hp).neg YZ))
        ((QQ p hp).add ((QQ p hp).add X YZ) ((QQ p hp).neg XYZ))
      = (QQ p hp).add ((QQ p hp).add ((QQ p hp).add ((QQ p hp).add X Y) Z) ((QQ p hp).neg XYZ))
          ((QQ p hp).add YZ ((QQ p hp).neg YZ)) := by ac_rfl
    _ = (QQ p hp).add ((QQ p hp).add ((QQ p hp).add ((QQ p hp).add X Y) Z) ((QQ p hp).neg XYZ))
          ((QQ p hp).add XY ((QQ p hp).neg XY)) := by rw [add_neg', add_neg']
    _ = _ := by ac_rfl

/-- the generator cocycle `c0 = iota ∘ δ(qdiv)`. -/
noncomputable def c0 : SymCocycle2 (QQ p hp) (MM p hp n) where
  f x y := iotaQ p hp n (qdelta p hp n x y)
  sym x y := by rw [qdelta_comm]
  norm_zero y := by
    show iotaQ p hp n (qdelta p hp n (QQ p hp).zero y) = _
    unfold qdelta
    rw [qdiv_zero, (QQ p hp).zero_add, (QQ p hp).zero_add, add_neg']
    exact iota_zero p hp n
  cocycle x y z := by
    show (MM p hp n).add (iotaQ p hp n (qdelta p hp n y z)) (iotaQ p hp n (qdelta p hp n x ((QQ p hp).add y z))) =
      (MM p hp n).add (iotaQ p hp n (qdelta p hp n ((QQ p hp).add x y) z)) (iotaQ p hp n (qdelta p hp n x y))
    rw [← iota_add p hp n _ _ (qdelta_ker p hp n _ _) (qdelta_ker p hp n _ _),
      ← iota_add p hp n _ _ (qdelta_ker p hp n _ _) (qdelta_ker p hp n _ _), qdelta_coc]

theorem T_ker (x : (QQ p hp).Carrier) (m : Nat) :
    (QQ p hp).nsmul (p ^ n) ((QQ p hp).add ((QQ p hp).nsmul m (qdiv p hp n x))
      ((QQ p hp).neg (qdiv p hp n ((QQ p hp).nsmul m x)))) = (QQ p hp).zero := by
  rw [nsmul_add_x, nsmul_neg', nsmul_comm', qdiv_spec, qdiv_spec, add_neg']

theorem hn_c0 (x : (QQ p hp).Carrier) (m : Nat) :
    hn (c0 p hp n) x m = iotaQ p hp n ((QQ p hp).add ((QQ p hp).nsmul m (qdiv p hp n x))
      ((QQ p hp).neg (qdiv p hp n ((QQ p hp).nsmul m x)))) := by
  induction m with
  | zero =>
    show (MM p hp n).zero = iotaQ p hp n ((QQ p hp).add (QQ p hp).zero ((QQ p hp).neg (qdiv p hp n (QQ p hp).zero)))
    rw [qdiv_zero, neg_zero', (QQ p hp).zero_add, iota_zero]
  | succ k ih =>
    show (MM p hp n).add (hn (c0 p hp n) x k) (iotaQ p hp n (qdelta p hp n x ((QQ p hp).nsmul k x))) =
      iotaQ p hp n ((QQ p hp).add ((QQ p hp).add (qdiv p hp n x) ((QQ p hp).nsmul k (qdiv p hp n x)))
        ((QQ p hp).neg (qdiv p hp n ((QQ p hp).add x ((QQ p hp).nsmul k x)))))
    rw [ih, ← iota_add p hp n _ _ (T_ker p hp n x k) (qdelta_ker p hp n _ _)]
    apply congrArg
    unfold qdelta
    generalize (QQ p hp).nsmul k (qdiv p hp n x) = A
    generalize qdiv p hp n ((QQ p hp).nsmul k x) = B
    generalize qdiv p hp n x = X
    generalize qdiv p hp n ((QQ p hp).add x ((QQ p hp).nsmul k x)) = C
    calc (QQ p hp).add ((QQ p hp).add A ((QQ p hp).neg B)) ((QQ p hp).add ((QQ p hp).add X B) ((QQ p hp).neg C))
        = (QQ p hp).add ((QQ p hp).add ((QQ p hp).add X A) ((QQ p hp).neg C)) ((QQ p hp).add B ((QQ p hp).neg B)) := by
          ac_rfl
      _ = _ := by rw [add_neg', add_zero']

theorem phi_c0 : (phiFun p hp n (c0 p hp n)).val = 1 % p ^ n := by
  unfold phiFun
  rw [hn_c0, qdiv_spec, N_xn, qdiv_zero, neg_zero', add_zero']
  exact iota_mk p hp n 1

theorem ext_torsion (c : SymCocycle2 (QQ p hp) (MM p hp n)) :
    (cohomExt1AbGrp (QQ p hp) (MM p hp n)).nsmul (p ^ n) (cohomExt1Mk c) = cohomExt1Zero _ _ := by
  rw [nsmul_mk]
  apply congrArg
  apply coc_ext
  intro x y
  rw [nsmulCoc_f, zmod_torsion]
  rfl

noncomputable def psiMap : AbHom (MM p hp n) (cohomExt1AbGrp (QQ p hp) (MM p hp n)) where
  toFun a := (cohomExt1AbGrp (QQ p hp) (MM p hp n)).nsmul a.val (cohomExt1Mk (c0 p hp n))
  map_add a b := by
    show (cohomExt1AbGrp (QQ p hp) (MM p hp n)).nsmul ((a.val + b.val) % p ^ n) _ = _
    rw [nsmul_mod_of_torsion _ (p ^ n) _ (ext_torsion p hp n _)]
    exact nsmul_add_n _ _ _ _

theorem phi_psi (a : (MM p hp n).Carrier) : (phiMap p hp n).toFun ((psiMap p hp n).toFun a) = a := by
  show (phiMap p hp n).toFun ((cohomExt1AbGrp (QQ p hp) (MM p hp n)).nsmul a.val (cohomExt1Mk (c0 p hp n))) = a
  refine (hom_nsmul' (phiMap p hp n) a.val _).trans ?_
  apply Fin.ext
  rw [zmod_nsmul]
  show (a.val * (phiFun p hp n (c0 p hp n)).val) % p ^ n = a.val
  rw [phi_c0, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
  exact Nat.mod_eq_of_lt a.isLt

theorem psi_phi (q : (cohomExt1AbGrp (QQ p hp) (MM p hp n)).Carrier) :
    (psiMap p hp n).toFun ((phiMap p hp n).toFun q) = q := by
  induction q using Quot.ind with | mk c =>
  show (cohomExt1AbGrp (QQ p hp) (MM p hp n)).nsmul (phiFun p hp n c).val (cohomExt1Mk (c0 p hp n)) =
    cohomExt1Mk c
  rw [nsmul_mk]
  apply Quot.sound
  apply vanish
  unfold phiFun
  rw [hn_cocAdd, hn_cocNeg, hn_nsmulCoc]
  have : (MM p hp n).nsmul (hn c (xn p hp n) (p ^ n)).val (hn (c0 p hp n) (xn p hp n) (p ^ n)) =
      hn c (xn p hp n) (p ^ n) := by
    apply Fin.ext
    rw [zmod_nsmul]
    show ((phiFun p hp n c).val * (phiFun p hp n (c0 p hp n)).val) % p ^ n = (phiFun p hp n c).val
    rw [phi_c0, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one]
    exact Nat.mod_eq_of_lt (phiFun p hp n c).isLt
  rw [this]
  exact add_neg' _ _

end Level2
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

section Lim
variable (p : Nat) (hp : 0 < p)

theorem p_xn (n : Nat) : (QQ p hp).nsmul p (xn p hp (n + 1)) = xn p hp n := by
  show (QQ p hp).nsmul p (qmk p 1 (n + 1)) = qmk p 1 n
  rw [q_nsmul, q_scale p 1 n 1, Nat.pow_one, Nat.one_mul, Nat.mul_one]

theorem phi_push (n : Nat) (q : (cohomExt1AbGrp (QQ p hp) (MM p hp (n + 1))).Carrier) :
    (phiMap p hp n).toFun ((cohomExt1Pushforward (QQ p hp) (zmodStepProj p hp n)).toFun q) =
      (zmodStepProj p hp n).toFun ((phiMap p hp (n + 1)).toFun q) := by
  induction q using Quot.ind with | mk c =>
  let e : SymCocycle2 (QQ p hp) (MM p hp n) :=
    ⟨fun x y => (zmodStepProj p hp n).toFun (c.f x y), fun x y => congrArg _ (c.sym x y),
      fun x => by rw [c.norm_zero]; exact hom_zero' (zmodStepProj p hp n),
      fun x y z => by rw [← (zmodStepProj p hp n).map_add, ← (zmodStepProj p hp n).map_add, c.cocycle]⟩
  show hn e (xn p hp n) (p ^ n) = (zmodStepProj p hp n).toFun (hn c (xn p hp (n + 1)) (p ^ (n + 1)))
  rw [← hn_push (zmodStepProj p hp n) c e (fun _ _ => rfl), Nat.pow_succ, hn_mul, p_xn,
    zmod_torsion, (MM p hp n).zero_add]

end Lim
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

theorem padic_ext {p : Nat} {hp : 0 < p} {u v : PadicInt p hp} (h : ∀ n, u.seq n = v.seq n) : u = v := by
  cases u; cases v
  have : (fun n => _) = _ := funext h
  cases this; rfl

section DQ
variable (p : Nat) (hp : 0 < p)

noncomputable def PhiDQ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp)) (padicIntAbGrp p hp) where
  toFun ξ := ⟨fun n => (phiMap p hp n).toFun (ξ.level n), fun n => by
    exact (phi_push p hp n _).symm.trans (congrArg (phiMap p hp n).toFun (ξ.compat n))⟩
  map_add x y := by
    apply padic_ext; intro n
    exact (phiMap p hp n).map_add (x.level n) (y.level n)

theorem psi_compatQ (z : PadicInt p hp) (n : Nat) :
    (cohomExt1Pushforward (qpModZpPDiv p hp).G (zmodStepProj p (qpModZpPDiv p hp).p_pos n)).toFun
      ((psiMap p hp (n + 1)).toFun (z.seq (n + 1))) = (psiMap p hp n).toFun (z.seq n) := by
  have h1 := psi_phi p hp n ((cohomExt1Pushforward (QQ p hp) (zmodStepProj p hp n)).toFun
      ((psiMap p hp (n + 1)).toFun (z.seq (n + 1))))
  rw [phi_push, phi_psi, z.compat n] at h1
  exact h1.symm

noncomputable def PsiDQ : AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p (qpModZpPDiv p hp)) where
  toFun z := ⟨fun n => (psiMap p hp n).toFun (z.seq n), psi_compatQ p hp z⟩
  map_add x y := by
    apply dmod_ext; intro n
    exact (psiMap p hp n).map_add (x.seq n) (y.seq n)

theorem PsiPhiQ (x : (dieudonneAbGrp p (qpModZpPDiv p hp)).Carrier) :
    (PsiDQ p hp).toFun ((PhiDQ p hp).toFun x) = x := by
  apply dmod_ext; intro n
  exact psi_phi p hp n (x.level n)

theorem PhiPsiQ (z : (padicIntAbGrp p hp).Carrier) :
    (PhiDQ p hp).toFun ((PsiDQ p hp).toFun z) = z := by
  apply padic_ext; intro n
  exact phi_psi p hp n (z.seq n)

end DQ
section DMu
variable (p : Nat) (hp : 0 < p)

noncomputable def PhiDMu : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp)) (padicIntAbGrp p hp) where
  toFun ξ := ⟨fun n => (phiMap p hp n).toFun (ξ.level n), fun n => by
    exact (phi_push p hp n _).symm.trans (congrArg (phiMap p hp n).toFun (ξ.compat n))⟩
  map_add x y := by
    apply padic_ext; intro n
    exact (phiMap p hp n).map_add (x.level n) (y.level n)

theorem psi_compatMu (z : PadicInt p hp) (n : Nat) :
    (cohomExt1Pushforward (muPInftyPDiv p hp).G (zmodStepProj p (muPInftyPDiv p hp).p_pos n)).toFun
      ((psiMap p hp (n + 1)).toFun (z.seq (n + 1))) = (psiMap p hp n).toFun (z.seq n) := by
  have h1 := psi_phi p hp n ((cohomExt1Pushforward (QQ p hp) (zmodStepProj p hp n)).toFun
      ((psiMap p hp (n + 1)).toFun (z.seq (n + 1))))
  rw [phi_push, phi_psi, z.compat n] at h1
  exact h1.symm

noncomputable def PsiDMu : AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p (muPInftyPDiv p hp)) where
  toFun z := ⟨fun n => (psiMap p hp n).toFun (z.seq n), psi_compatMu p hp z⟩
  map_add x y := by
    apply dmod_ext; intro n
    exact (psiMap p hp n).map_add (x.seq n) (y.seq n)

theorem PsiPhiMu (x : (dieudonneAbGrp p (muPInftyPDiv p hp)).Carrier) :
    (PsiDMu p hp).toFun ((PhiDMu p hp).toFun x) = x := by
  apply dmod_ext; intro n
  exact psi_phi p hp n (x.level n)

theorem PhiPsiMu (z : (padicIntAbGrp p hp).Carrier) :
    (PhiDMu p hp).toFun ((PsiDMu p hp).toFun z) = z := by
  apply padic_ext; intro n
  exact phi_psi p hp n (z.seq n)

end DMu
end OMA.S_mo_235186.P
namespace OMA.S_mo_235186.P
open OMA.S_mo_235186

theorem pull_id {G M : AbGrp} (q : (cohomExt1AbGrp G M).Carrier) :
    (cohomExt1Pullback (abHomId G) M).toFun q = q := by
  induction q using Quot.ind with | mk c =>
  show cohomExt1Mk _ = cohomExt1Mk c
  apply congrArg
  exact coc_ext (fun _ _ => rfl)

theorem pull_nsmulq {G M : AbGrp} (k : Nat) (q : (cohomExt1AbGrp G M).Carrier) :
    (cohomExt1Pullback (abHomNsmul G k) M).toFun q = (cohomExt1AbGrp G M).nsmul k q := by
  induction q using Quot.ind with | mk c =>
  exact pull_nsmul k c

section FV
variable (p : Nat) (hp : 0 < p)

theorem frob_Q (x : (dieudonneAbGrp p (qpModZpPDiv p hp)).Carrier) :
    (dieudonneFrob p (qpModZpPDiv p hp)).toFun x = x := by
  apply dmod_ext; intro n
  exact pull_id (x.level n)

theorem versch_Q (x : (dieudonneAbGrp p (qpModZpPDiv p hp)).Carrier) :
    (dieudonneVersch p (qpModZpPDiv p hp)).toFun x = (dieudonneAbGrp p (qpModZpPDiv p hp)).nsmul p x := by
  apply dmod_ext; intro n
  exact (pull_nsmulq p (x.level n)).trans (cohom_nsmul_level p _ p x n).symm

theorem frob_Mu (x : (dieudonneAbGrp p (muPInftyPDiv p hp)).Carrier) :
    (dieudonneFrob p (muPInftyPDiv p hp)).toFun x = (dieudonneAbGrp p (muPInftyPDiv p hp)).nsmul p x := by
  apply dmod_ext; intro n
  exact (pull_nsmulq p (x.level n)).trans (cohom_nsmul_level p _ p x n).symm

theorem versch_Mu (x : (dieudonneAbGrp p (muPInftyPDiv p hp)).Carrier) :
    (dieudonneVersch p (muPInftyPDiv p hp)).toFun x = x := by
  apply dmod_ext; intro n
  exact pull_id (x.level n)

def oneP : PadicInt p hp :=
  ⟨fun n => ⟨1 % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp)⟩, fun n => Fin.ext (by
    show (1 % p ^ (n + 1)) % p ^ n = 1 % p ^ n
    exact Nat.mod_mod_of_dvd _ ⟨p, Nat.pow_succ p n⟩)⟩

end FV

theorem part4 :
    (∀ (p : Nat) (hp : 2 ≤ p),
      let hp0 : 0 < p := by omega
      (∀ n : Nat,
        ∃ (φ : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
                     (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
          (ψ : AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp0))
                     (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))),
          (∀ x, ψ.toFun (φ.toFun x) = x) ∧ (∀ y, φ.toFun (ψ.toFun y) = y)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (qpModZpPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (qpModZpPDiv p hp0)).toFun x = x) ∧
        (∀ x, (dieudonneVersch p (qpModZpPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (qpModZpPDiv p hp0)).nsmul p x)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (muPInftyPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (muPInftyPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (muPInftyPDiv p hp0)).nsmul p x) ∧
        (∀ x, (dieudonneVersch p (muPInftyPDiv p hp0)).toFun x = x)) ∧
      (∃ z : PadicInt p hp0, z ≠ (padicIntAbGrp p hp0).zero)) := by
  intro p hp hp0
  refine ⟨fun n => ⟨phiMap p hp0 n, psiMap p hp0 n, psi_phi p hp0 n, phi_psi p hp0 n⟩,
    ⟨PhiDQ p hp0, PsiDQ p hp0, PsiPhiQ p hp0, PhiPsiQ p hp0, frob_Q p hp0, versch_Q p hp0⟩,
    ⟨PhiDMu p hp0, PsiDMu p hp0, PsiPhiMu p hp0, PhiPsiMu p hp0, frob_Mu p hp0, versch_Mu p hp0⟩,
    ⟨oneP p hp0, fun h => ?_⟩⟩
  have e := congrArg (fun z : PadicInt p hp0 => (z.seq 1).val) h
  have e' : 1 % p ^ 1 = 0 := e
  rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega)] at e'
  exact absurd e' (by decide)

end OMA.S_mo_235186.P

open OMA.S_mo_235186 OMA.S_mo_235186.P in
theorem OMA.solution : type_of% @OMA.S_mo_235186.main :=
  ⟨fun _ G M n hM f x => part1_gen G M n hM f x, fun p G ξ => part2_gen p G ξ,
    fun p A B C f g hex hsec M n hM => part3_gen p A B C f g hex hsec M n hM, part4⟩
