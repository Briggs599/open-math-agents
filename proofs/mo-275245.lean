import OMAStatements.S_mo_275245
import Mathlib

/-! Own proof of mo-275245 (lane D188).
`K0Rel` is the universal relation `equal under every cone-additive map`, so every identity in
`K₀` reduces (via `Quot.sound`) to an identity of the evaluations `evalFree φ`.
* `ev_*`: algebra of `evalFree` (append, negation, `ℤ`-scaling, pointwise sums).
* `prodList op a b` (all products of terms) with `ev_prod`, giving the bilinear maps
  `act` and `k0Comp` (`liftOp`).
* A generic coordinate theorem identifies `K₀` of a free commutative cone structure with
  `ι → ℤ` (used for `Perf(k^r)`).
* Part 5: `Ob = Unit` with every triple a cone kills `K₀`, while `FunCone = False` keeps `[id]`. -/

namespace OMA.S_mo_275245.Proof

open OMA.S_mo_275245

section Ev

variable {Ob G : Type} [AddCommGroup G]

theorem nsmulGroup_eq (n : ℕ) (g : G) : nsmulGroup n g = n • g := by
  induction n with
  | zero =>
    show (0 : G) = 0 • g
    rw [zero_nsmul]
  | succ n ih =>
    show nsmulGroup n g + g = (n + 1) • g
    rw [succ_nsmul, ih]

theorem zsmulGroup_eq (c : ℤ) (g : G) : zsmulGroup c g = c • g := by
  cases c with
  | ofNat n =>
    show nsmulGroup n g = Int.ofNat n • g
    rw [nsmulGroup_eq, Int.ofNat_eq_coe, natCast_zsmul]
  | negSucc n =>
    show -(nsmulGroup (n + 1) g) = Int.negSucc n • g
    rw [nsmulGroup_eq, negSucc_zsmul]

theorem ev_nil (φ : Ob → G) : evalFree φ [] = 0 := rfl

theorem ev_cons (φ : Ob → G) (c : ℤ) (x : Ob) (l : List (ℤ × Ob)) :
    evalFree φ ((c, x) :: l) = c • φ x + evalFree φ l := by
  show zsmulGroup c (φ x) + evalFree φ l = _
  rw [zsmulGroup_eq]

theorem ev_append (φ : Ob → G) (l1 l2 : List (ℤ × Ob)) :
    evalFree φ (l1 ++ l2) = evalFree φ l1 + evalFree φ l2 := by
  induction l1 with
  | nil =>
    show evalFree φ l2 = 0 + evalFree φ l2
    rw [zero_add]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    show evalFree φ ((c, x) :: (l ++ l2)) = evalFree φ ((c, x) :: l) + evalFree φ l2
    rw [ev_cons, ev_cons, ih, add_assoc]

theorem ev_neg (φ : Ob → G) (l : List (ℤ × Ob)) : evalFree φ (negFree l) = -evalFree φ l := by
  induction l with
  | nil =>
    show (0 : G) = -0
    rw [neg_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    show evalFree φ ((-c, x) :: negFree l) = -evalFree φ ((c, x) :: l)
    rw [ev_cons, ev_cons, ih, neg_zsmul, neg_add]

theorem ev_add_fun (φ ψ : Ob → G) (l : List (ℤ × Ob)) :
    evalFree (fun x => φ x + ψ x) l = evalFree φ l + evalFree ψ l := by
  induction l with
  | nil =>
    show (0 : G) = 0 + 0
    rw [add_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [ev_cons, ih, zsmul_add]
    abel

theorem ev_neg_fun (φ : Ob → G) (l : List (ℤ × Ob)) :
    evalFree (fun x => -φ x) l = -evalFree φ l := by
  induction l with
  | nil =>
    show (0 : G) = -0
    rw [neg_zero]
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [ev_cons, ih, zsmul_neg, neg_add]

theorem ev_zero_fun (l : List (ℤ × Ob)) : evalFree (fun _ : Ob => (0 : G)) l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, x⟩ := p
    simp only [ev_cons, ih, zsmul_zero, add_zero]

theorem ev_congr {φ ψ : Ob → G} (h : ∀ x, φ x = ψ x) (l : List (ℤ × Ob)) :
    evalFree φ l = evalFree ψ l := by
  have e : φ = ψ := funext h
  rw [e]

theorem ev_map {A B : Type} (op : A → B → Ob) (φ : Ob → G) (c : ℤ) (F : A)
    (b : List (ℤ × B)) :
    evalFree φ (b.map (fun q => (c * q.1, op F q.2))) = c • evalFree (fun X => φ (op F X)) b := by
  induction b with
  | nil =>
    show (0 : G) = c • 0
    rw [zsmul_zero]
  | cons q b ih =>
    obtain ⟨d, X⟩ := q
    show evalFree φ ((c * d, op F X) :: b.map (fun q => (c * q.1, op F q.2))) =
      c • evalFree (fun X => φ (op F X)) ((d, X) :: b)
    rw [ev_cons, ev_cons, ih, mul_zsmul, zsmul_add]

end Ev

/-- All products of the terms of two formal sums. -/
def prodList {A B C : Type} (op : A → B → C) (a : List (ℤ × A)) (b : List (ℤ × B)) :
    List (ℤ × C) :=
  a.flatMap (fun p => b.map (fun q => (p.1 * q.1, op p.2 q.2)))

theorem ev_prod {A B C G : Type} [AddCommGroup G] (op : A → B → C) (φ : C → G)
    (a : List (ℤ × A)) (b : List (ℤ × B)) :
    evalFree φ (prodList op a b) = evalFree (fun F => evalFree (fun X => φ (op F X)) b) a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    obtain ⟨c, F⟩ := p
    show evalFree φ (b.map (fun q => (c * q.1, op F q.2)) ++ prodList op a b) =
      evalFree (fun F => evalFree (fun X => φ (op F X)) b) ((c, F) :: a)
    rw [ev_append, ev_map op φ c F b, ih, ev_cons]

theorem wdR {A B C : Type} (ConeB : B → B → B → Prop) (ConeC : C → C → C → Prop)
    (op : A → B → C)
    (hop : ∀ F x y z, ConeB x y z → ConeC (op F x) (op F y) (op F z))
    (a : List (ℤ × A)) (l1 l2 : List (ℤ × B)) (h : K0Rel B ConeB l1 l2) :
    K0Rel C ConeC (prodList op a l1) (prodList op a l2) := by
  intro G _ φ hφ
  rw [ev_prod, ev_prod]
  exact ev_congr (fun F => h G (fun X => φ (op F X))
    (fun x y z hc => hφ _ _ _ (hop F x y z hc))) a

theorem wdL {A B C : Type} (ConeA : A → A → A → Prop) (ConeC : C → C → C → Prop)
    (op : A → B → C)
    (hop : ∀ F1 F2 F3, ConeA F1 F2 F3 → ∀ x, ConeC (op F1 x) (op F2 x) (op F3 x))
    (a1 a2 : List (ℤ × A)) (l : List (ℤ × B)) (h : K0Rel A ConeA a1 a2) :
    K0Rel C ConeC (prodList op a1 l) (prodList op a2 l) := by
  intro G _ φ hφ
  rw [ev_prod, ev_prod]
  refine h G (fun F => evalFree (fun X => φ (op F X)) l) (fun F1 F2 F3 hc => ?_)
  rw [← ev_add_fun]
  exact ev_congr (fun X => hφ _ _ _ (hop F1 F2 F3 hc X)) l

/-- The bilinear map on `K₀` induced by a cone-bilinear operation. -/
def liftOp {A B C : Type} (ConeA : A → A → A → Prop) (ConeB : B → B → B → Prop)
    (ConeC : C → C → C → Prop) (op : A → B → C)
    (hR : ∀ F x y z, ConeB x y z → ConeC (op F x) (op F y) (op F z))
    (hL : ∀ F1 F2 F3, ConeA F1 F2 F3 → ∀ x, ConeC (op F1 x) (op F2 x) (op F3 x)) :
    K0 A ConeA → K0 B ConeB → K0 C ConeC :=
  Quot.lift
    (fun a => Quot.lift (fun l => (Quot.mk (K0Rel C ConeC) (prodList op a l) : K0 C ConeC))
      (fun l1 l2 h => Quot.sound (wdR ConeB ConeC op hR a l1 l2 h)))
    (fun a1 a2 h => funext (Quot.ind fun l => Quot.sound (wdL ConeA ConeC op hL a1 a2 l h)))


section K

variable {Ob : Type} {Cone : Ob → Ob → Ob → Prop}

theorem zero_of_double {G : Type} [AddCommGroup G] {a : G} (h : a = a + a) : a = 0 := by
  calc a = a + a - a := by abel
    _ = a - a := by rw [← h]
    _ = 0 := sub_self a

theorem map_zero_of_add {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {g : X → Y}
    (hg : ∀ x y, g (x + y) = g x + g y) : g 0 = 0 := by
  have h := hg 0 0
  rw [add_zero] at h
  exact zero_of_double h

end K

theorem part1 :
    ((∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
        (dA : A → A) (dB : B → B) (f : A → B),
        (∀ x y, dA (x + y) = dA x + dA y) →
        (∀ x y, dB (x + y) = dB x + dB y) →
        (∀ x y, f (x + y) = f x + f y) →
        ((∀ p : A × B, coneDiff dA dB f (coneDiff dA dB f p) = (0, 0)) ↔
          ((∀ a, dA (dA a) = 0) ∧ (∀ b, dB (dB b) = 0) ∧ (∀ a, f (dA a) + dB (f a) = 0)))) ∧
     (∀ (A : Type) [AddCommGroup A] (dA : A → A),
        (∀ x y, dA (x + y) = dA x + dA y) →
        ∀ p : A × A,
          let δ := coneDiff (fun a => -dA a) dA (fun a => a)
          (δ (coneIdHomotopy p)).1 + (coneIdHomotopy (δ p)).1 = p.1 ∧
          (δ (coneIdHomotopy p)).2 + (coneIdHomotopy (δ p)).2 = p.2)) := by
  refine ⟨fun A B _ _ dA dB f hA hB hf => ⟨fun h => ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩,
    fun ⟨h1, h2, h3⟩ p => ?_⟩, fun A _ dA hA p => ?_⟩
  · exact congrArg Prod.fst (h (a, 0))
  · have e : f (dA 0) + dB (f 0 + dB b) = 0 := congrArg Prod.snd (h (0, b))
    rw [map_zero_of_add hA, map_zero_of_add hf, zero_add, zero_add] at e
    exact e
  · have e : f (dA a) + dB (f a + dB 0) = 0 := congrArg Prod.snd (h (a, 0))
    rw [map_zero_of_add hB, add_zero] at e
    exact e
  · refine Prod.ext (h1 p.1) ?_
    show f (dA p.1) + dB (f p.1 + dB p.2) = 0
    rw [hB, h2, add_zero, h3]
  · dsimp only
    refine ⟨?_, ?_⟩
    · show -dA p.2 + (p.1 + dA p.2) = p.1
      abel
    · show p.2 + dA 0 + 0 = p.2
      rw [map_zero_of_add hA, add_zero, add_zero]

theorem part2 (Ob : Type) (Cone : Ob → Ob → Ob → Prop) :
      (∀ x y z : K0 Ob Cone, k0Add (k0Add x y) z = k0Add x (k0Add y z)) ∧
      (∀ x y : K0 Ob Cone, k0Add x y = k0Add y x) ∧
      (∀ x : K0 Ob Cone, k0Add k0Zero x = x ∧ k0Add (k0Neg x) x = k0Zero) ∧
      (∀ A B C : Ob, Cone A B C → k0Class (Cone := Cone) C = k0Add (k0Class A) (k0Class B)) ∧
      (∀ (shift : Ob → Ob) (Z : Ob),
        Cone Z Z Z → (∀ A, Cone A (shift A) Z) →
        ∀ A, k0Class (Cone := Cone) (shift A) = k0Neg (k0Class A)) ∧
      (∀ (G : Type) [AddCommGroup G] (φ : Ob → G)
        (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B),
        (∀ x : Ob, k0Lift φ hφ (k0Class x) = φ x) ∧
        (∀ x y : K0 Ob Cone, k0Lift φ hφ (k0Add x y) = k0Lift φ hφ x + k0Lift φ hφ y) ∧
        (∀ (ψ : K0 Ob Cone → G),
          (∀ x : Ob, ψ (k0Class x) = φ x) →
          (∀ x y, ψ (k0Add x y) = ψ x + ψ y) →
          (∀ x, ψ (k0Neg x) = -ψ x) →
          ψ k0Zero = 0 →
          ∀ u, ψ u = k0Lift φ hφ u)) := by
  refine ⟨?_, ?_, ?_, fun A B C hc => ?_, fun shift Z hZ hs A => ?_, fun G _ φ hφ => ⟨fun x => ?_, ?_, ?_⟩⟩
  · refine Quot.ind fun l1 => Quot.ind fun l2 => Quot.ind fun l3 => ?_
    show (Quot.mk (K0Rel Ob Cone) (l1 ++ l2 ++ l3) : K0 Ob Cone) = Quot.mk _ (l1 ++ (l2 ++ l3))
    rw [List.append_assoc]
  · refine Quot.ind fun l1 => Quot.ind fun l2 => ?_
    show (Quot.mk (K0Rel Ob Cone) (l1 ++ l2) : K0 Ob Cone) = Quot.mk _ (l2 ++ l1)
    exact Quot.sound fun G _ φ _ => by rw [ev_append, ev_append, add_comm]
  · refine Quot.ind fun l => ⟨rfl, ?_⟩
    show (Quot.mk (K0Rel Ob Cone) (negFree l ++ l) : K0 Ob Cone) = Quot.mk _ []
    exact Quot.sound fun G _ φ _ => by
      rw [ev_append, ev_neg, ev_nil]
      exact neg_add_cancel _
  · show (Quot.mk (K0Rel Ob Cone) [(1, C)] : K0 Ob Cone) = Quot.mk _ ([(1, A)] ++ [(1, B)])
    exact Quot.sound fun G _ φ hφ => by
      rw [ev_append, ev_cons, ev_cons, ev_cons, ev_nil, one_zsmul, one_zsmul, one_zsmul,
        add_zero, add_zero, add_zero]
      exact hφ A B C hc
  · show (Quot.mk (K0Rel Ob Cone) [(1, shift A)] : K0 Ob Cone) = Quot.mk _ (negFree [(1, A)])
    exact Quot.sound fun G _ φ hφ => by
      have hz : φ Z = 0 := zero_of_double (hφ Z Z Z hZ)
      have hA := hφ _ _ _ (hs A)
      rw [hz] at hA
      rw [ev_neg, ev_cons, ev_cons, ev_nil, one_zsmul, one_zsmul, add_zero, add_zero]
      exact (neg_eq_of_add_eq_zero_right hA.symm).symm
  · show evalFree φ [(1, x)] = φ x
    rw [ev_cons, ev_nil, one_zsmul, add_zero]
  · refine Quot.ind fun l1 => Quot.ind fun l2 => ?_
    exact ev_append φ l1 l2
  · intro ψ h1 h2 h3 h4
    have hsingle : ∀ (X : Ob) (c : ℤ), ψ (Quot.mk (K0Rel Ob Cone) [(c, X)]) = c • φ X := by
      intro X c
      induction c using Int.induction_on with
      | zero =>
        have e : (Quot.mk (K0Rel Ob Cone) [((0 : ℤ), X)] : K0 Ob Cone) = k0Zero :=
          Quot.sound fun G _ φ _ => by rw [ev_cons, ev_nil, zero_zsmul, add_zero]
        rw [e, h4, zero_zsmul]
      | succ i ih =>
        have e : (Quot.mk (K0Rel Ob Cone) [((i : ℤ) + 1, X)] : K0 Ob Cone) =
            k0Add (Quot.mk (K0Rel Ob Cone) [((i : ℤ), X)]) (k0Class X) :=
          Quot.sound fun G _ φ _ => by
            show evalFree φ [((i : ℤ) + 1, X)] = evalFree φ ([((i : ℤ), X)] ++ [(1, X)])
            rw [ev_append, ev_cons, ev_cons, ev_cons, ev_nil, add_zsmul, one_zsmul, add_zero,
              add_zero, add_zero]
        exact (congrArg ψ e).trans ((h2 _ _).trans (by rw [ih, h1, add_zsmul, one_zsmul]))
      | pred i ih =>
        have e : (Quot.mk (K0Rel Ob Cone) [(-(i : ℤ) - 1, X)] : K0 Ob Cone) =
            k0Add (Quot.mk (K0Rel Ob Cone) [(-(i : ℤ), X)]) (k0Neg (k0Class X)) :=
          Quot.sound fun G _ φ _ => by
            show evalFree φ [(-(i : ℤ) - 1, X)] = evalFree φ ([(-(i : ℤ), X)] ++ negFree [(1, X)])
            rw [ev_append, ev_neg, ev_cons, ev_cons, ev_cons, ev_nil,
              show (-(i : ℤ) - 1) • φ X = (-(i : ℤ)) • φ X + -φ X by rw [sub_zsmul, one_zsmul],
              one_zsmul]
            simp only [add_zero]
        refine (congrArg ψ e).trans ((h2 _ _).trans ?_)
        rw [ih, h3, h1, show (-(i : ℤ) - 1) • φ X = (-(i : ℤ)) • φ X + -φ X by
          rw [sub_zsmul, one_zsmul]]
    refine Quot.ind fun l => ?_
    show ψ (Quot.mk (K0Rel Ob Cone) l) = evalFree φ l
    induction l with
    | nil => exact h4
    | cons p l ih =>
      obtain ⟨c, X⟩ := p
      have e : (Quot.mk (K0Rel Ob Cone) ((c, X) :: l) : K0 Ob Cone) =
          k0Add (Quot.mk (K0Rel Ob Cone) [(c, X)]) (Quot.mk (K0Rel Ob Cone) l) := rfl
      exact (congrArg ψ e).trans ((h2 _ _).trans (by rw [ih, hsingle, ev_cons]))


theorem part3 (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop)
    (FunCone : FunOb → FunOb → FunOb → Prop)
    (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb)
    (hE : IsExactEndoSystem Cone FunCone apply idFun comp) :
      ∃ (act : K0 FunOb FunCone → K0 Ob Cone → K0 Ob Cone)
        (k0Comp : K0 FunOb FunCone → K0 FunOb FunCone → K0 FunOb FunCone),
        (∀ F X, act (k0Class F) (k0Class X) = k0Class (apply F X)) ∧
        (∀ F G, k0Comp (k0Class F) (k0Class G) = k0Class (comp F G)) ∧
        (∀ α x y, act α (k0Add x y) = k0Add (act α x) (act α y)) ∧
        (∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x)) ∧
        (∀ x, act (k0Class idFun) x = x) ∧
        (∀ α β x, act (k0Comp α β) x = act α (act β x)) ∧
        (∀ (shiftFun : FunOb) (Z : Ob),
          Cone Z Z Z → (∀ X, Cone X (apply shiftFun X) Z) →
          ∀ x, act (k0Class shiftFun) x = k0Neg x) ∧
        (∀ x : K0 Ob Cone,
          (∀ n : Nat, n ≥ 1 → k0Nsmul n x ≠ k0Zero) →
          ∀ n : Nat, n ≥ 1 → k0Nsmul n (k0Class idFun : K0 FunOb FunCone) ≠ k0Zero) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE
  let act := liftOp FunCone Cone Cone apply h1 h2
  let cmp := liftOp FunCone FunCone FunCone comp h6 (fun F1 F2 F3 hc G => h5 F1 F2 F3 G hc)
  have act_add_left : ∀ α β x, act (k0Add α β) x = k0Add (act α x) (act β x) := by
    refine Quot.ind fun a => Quot.ind fun b => Quot.ind fun l => ?_
    show (Quot.mk (K0Rel Ob Cone) (prodList apply (a ++ b) l) : K0 Ob Cone) =
      Quot.mk _ (prodList apply a l ++ prodList apply b l)
    exact Quot.sound fun G _ φ _ => by
      rw [ev_append, ev_prod, ev_prod, ev_prod, ev_append]
  have act_zero : ∀ x, act k0Zero x = k0Zero := by
    refine Quot.ind fun l => ?_
    rfl
  have act_id : ∀ x, act (k0Class idFun) x = x := by
    refine Quot.ind fun l => ?_
    show (Quot.mk (K0Rel Ob Cone) (prodList apply [(1, idFun)] l) : K0 Ob Cone) = Quot.mk _ l
    exact Quot.sound fun G _ φ _ => by
      rw [ev_prod, ev_cons, ev_nil, one_zsmul, add_zero]
      exact ev_congr (fun X => by rw [h3]) l
  refine ⟨act, cmp, fun F X => ?_, fun F G => ?_, ?_, act_add_left, act_id, ?_, ?_, ?_⟩
  · show (Quot.mk (K0Rel Ob Cone) (prodList apply [(1, F)] [(1, X)]) : K0 Ob Cone) =
      Quot.mk _ [(1, apply F X)]
    exact Quot.sound fun G _ φ _ => by
      rw [ev_prod]
      simp only [ev_cons, ev_nil, one_zsmul, add_zero]
  · show (Quot.mk (K0Rel FunOb FunCone) (prodList comp [(1, F)] [(1, G)]) : K0 FunOb FunCone) =
      Quot.mk _ [(1, comp F G)]
    exact Quot.sound fun H _ φ _ => by
      rw [ev_prod]
      simp only [ev_cons, ev_nil, one_zsmul, add_zero]
  · refine Quot.ind fun a => Quot.ind fun l1 => Quot.ind fun l2 => ?_
    show (Quot.mk (K0Rel Ob Cone) (prodList apply a (l1 ++ l2)) : K0 Ob Cone) =
      Quot.mk _ (prodList apply a l1 ++ prodList apply a l2)
    exact Quot.sound fun G _ φ _ => by
      rw [ev_append, ev_prod, ev_prod, ev_prod, ← ev_add_fun]
      exact ev_congr (fun F => ev_append _ _ _) a
  · refine Quot.ind fun a => Quot.ind fun b => Quot.ind fun l => ?_
    show (Quot.mk (K0Rel Ob Cone) (prodList apply (prodList comp a b) l) : K0 Ob Cone) =
      Quot.mk _ (prodList apply a (prodList apply b l))
    exact Quot.sound fun G _ φ _ => by
      simp only [ev_prod, h4]
  · intro shiftFun Z hZ hs
    refine Quot.ind fun l => ?_
    show (Quot.mk (K0Rel Ob Cone) (prodList apply [(1, shiftFun)] l) : K0 Ob Cone) =
      Quot.mk _ (negFree l)
    exact Quot.sound fun G _ φ hφ => by
      have hz : φ Z = 0 := zero_of_double (hφ Z Z Z hZ)
      have hsh : ∀ X, φ (apply shiftFun X) = -φ X := by
        intro X
        have hX := hφ _ _ _ (hs X)
        rw [hz] at hX
        exact (neg_eq_of_add_eq_zero_right hX.symm).symm
      rw [ev_prod, ev_neg, ev_cons, ev_nil, one_zsmul, add_zero, ← ev_neg_fun]
      exact ev_congr hsh l
  · intro x hx n hn hcontra
    have key : ∀ m : ℕ, act (k0Nsmul m (k0Class idFun)) x = k0Nsmul m x := by
      intro m
      induction m with
      | zero => exact act_zero x
      | succ m ih =>
        show act (k0Add (k0Nsmul m (k0Class idFun)) (k0Class idFun)) x =
          k0Add (k0Nsmul m x) x
        rw [act_add_left, ih, act_id]
    have := key n
    rw [hcontra, act_zero] at this
    exact hx n hn this.symm

theorem part5 :
    ∃ (Ob FunOb : Type) (Cone : Ob → Ob → Ob → Prop) (FunCone : FunOb → FunOb → FunOb → Prop)
      (apply : FunOb → Ob → Ob) (idFun : FunOb) (comp : FunOb → FunOb → FunOb),
      IsExactEndoSystem Cone FunCone apply idFun comp ∧
      (∀ x : K0 Ob Cone, x = k0Zero) ∧
      (k0Class (Cone := FunCone) idFun ≠ k0Zero) := by
  refine ⟨Unit, Unit, fun _ _ _ => True, fun _ _ _ => False, fun _ X => X, (), fun _ _ => (),
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ h _ => h.elim, fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim⟩, ?_, ?_⟩
  · refine Quot.ind fun l => ?_
    exact Quot.sound fun G _ φ hφ => by
      have h0 : φ () = 0 := zero_of_double (hφ () () () trivial)
      have e : φ = fun _ => 0 := funext fun u => by cases u; exact h0
      calc evalFree φ l = evalFree (fun _ : Unit => (0 : G)) l := by rw [e]
        _ = 0 := ev_zero_fun l
        _ = evalFree φ [] := rfl
  · intro h
    have h' := congrArg (k0Lift (Cone := fun (_ _ _ : Unit) => False) (G := ℤ) (fun _ => (1 : ℤ))
      (fun _ _ _ hc => hc.elim)) h
    change evalFree (fun _ : Unit => (1 : ℤ)) [(1, ())] = evalFree (fun _ : Unit => (1 : ℤ)) [] at h'
    rw [ev_cons, ev_nil, one_zsmul, add_zero] at h'
    exact one_ne_zero h'


section Coord

variable {V ι : Type} [Fintype ι] [DecidableEq ι] (Cone : V → V → V → Prop)
  (coord : V → ι → ℕ) (e : ι → V)

/-- Coordinates of a formal sum. -/
def toG (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i) :
    K0 V Cone → (ι → ℤ) :=
  k0Lift (fun v i => (coord v i : ℤ)) (fun A B C h => funext fun i => by
    show (coord C i : ℤ) = (coord A i : ℤ) + (coord B i : ℤ)
    rw [(hc A B C).1 h i, Nat.cast_add])

/-- The formal sum `∑ wᵢ [eᵢ]`. -/
noncomputable def fromG (w : ι → ℤ) : K0 V Cone :=
  Quot.mk (K0Rel V Cone) (Finset.univ.toList.map (fun i => (w i, e i)))

theorem ev_map_list {G : Type} [AddCommGroup G] (φ : V → G) (w : ι → ℤ) (l : List ι) :
    evalFree φ (l.map (fun i => (w i, e i))) = (l.map (fun i => w i • φ (e i))).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ev_cons, ih]

theorem ev_fromG {G : Type} [AddCommGroup G] (φ : V → G) (w : ι → ℤ) :
    evalFree φ (Finset.univ.toList.map (fun i => (w i, e i))) = ∑ i, w i • φ (e i) := by
  rw [ev_map_list, Finset.sum_map_toList]

variable {Cone coord e}

theorem decomp (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i)
    (hinj : ∀ v w, coord v = coord w → v = w)
    (he : ∀ i, coord (e i) = Pi.single i 1)
    (hsurj : ∀ n : ι → ℕ, ∃ v, coord v = n)
    {G : Type} [AddCommGroup G] (φ : V → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B)
    (v : V) : φ v = ∑ i, (coord v i : ℤ) • φ (e i) := by
  choose vOf hvOf using hsurj
  have hadd : ∀ a b : ι → ℕ, φ (vOf (a + b)) = φ (vOf a) + φ (vOf b) := fun a b =>
    hφ _ _ _ ((hc _ _ _).2 fun i => by simp only [hvOf, Pi.add_apply])
  have hzero : φ (vOf 0) = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact zero_of_double h
  let Ψ : (ι → ℕ) →+ G :=
    { toFun := fun n => φ (vOf n)
      map_zero' := hzero
      map_add' := hadd }
  have hΨ : ∀ n, Ψ n = φ (vOf n) := fun n => rfl
  have hv : vOf (coord v) = v := hinj _ _ (hvOf _)
  have hei : ∀ i, vOf (Pi.single i 1) = e i := fun i => hinj _ _ (by rw [hvOf, he])
  have hsingle : ∀ (i : ι) (k : ℕ), Ψ (Pi.single i k) = k • φ (e i) := by
    intro i k
    induction k with
    | zero => rw [Pi.single_zero, map_zero, zero_nsmul]
    | succ k ih =>
      have hs : (Pi.single i (k + 1) : ι → ℕ) = Pi.single i k + Pi.single i 1 := by
        funext j
        by_cases h : j = i <;> simp [Pi.single_apply, h]
      rw [hs, map_add, ih, hΨ, hei, succ_nsmul]
  calc φ v = Ψ (coord v) := by rw [hΨ, hv]
    _ = Ψ (∑ i, Pi.single i (coord v i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, Ψ (Pi.single i (coord v i)) := map_sum Ψ _ _
    _ = ∑ i, (coord v i : ℤ) • φ (e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsingle, natCast_zsmul]

theorem ev_coord (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i)
    (hinj : ∀ v w, coord v = coord w → v = w)
    (he : ∀ i, coord (e i) = Pi.single i 1)
    (hsurj : ∀ n : ι → ℕ, ∃ v, coord v = n)
    {G : Type} [AddCommGroup G] (φ : V → G) (hφ : ∀ A B C, Cone A B C → φ C = φ A + φ B)
    (l : List (ℤ × V)) :
    evalFree φ l = ∑ i, (evalFree (fun v j => (coord v j : ℤ)) l i) • φ (e i) := by
  induction l with
  | nil =>
    show (0 : G) = ∑ i, (0 : ι → ℤ) i • φ (e i)
    simp
  | cons p l ih =>
    obtain ⟨c, v⟩ := p
    rw [ev_cons, ev_cons, ih, decomp hc hinj he hsurj φ hφ v, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zsmul, mul_zsmul]

theorem toG_class (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i) (v : V) :
    toG Cone coord hc (k0Class v) = fun i => (coord v i : ℤ) := by
  show evalFree (fun v i => (coord v i : ℤ)) [(1, v)] = _
  rw [ev_cons, ev_nil, one_zsmul, add_zero]

theorem toG_fromG (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i)
    (he : ∀ i, coord (e i) = Pi.single i 1) (w : ι → ℤ) :
    toG Cone coord hc (fromG Cone e w) = w := by
  show evalFree (fun v i => (coord v i : ℤ)) (Finset.univ.toList.map (fun i => (w i, e i))) = w
  rw [ev_fromG]
  funext j
  simp [Finset.sum_apply, he, Pi.single_apply]

theorem fromG_toG (hc : ∀ A B C, Cone A B C ↔ ∀ i, coord C i = coord A i + coord B i)
    (hinj : ∀ v w, coord v = coord w → v = w)
    (he : ∀ i, coord (e i) = Pi.single i 1)
    (hsurj : ∀ n : ι → ℕ, ∃ v, coord v = n) (x : K0 V Cone) :
    fromG Cone e (toG Cone coord hc x) = x := by
  revert x
  refine Quot.ind fun l => ?_
  exact Quot.sound fun G _ φ hφ => by
    rw [ev_fromG, ev_coord hc hinj he hsurj φ hφ l]
    rfl

end Coord

theorem sumFinNat_eq : ∀ (n : ℕ) (f : Fin n → ℕ), sumFinNat n f = ∑ i, f i
  | 0, f => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFinNat_eq n]
    rfl

theorem sumFinInt_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumFinInt n f = ∑ i, f i
  | 0, f => by rw [Fin.sum_univ_zero]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← sumFinInt_eq n]
    rfl

theorem cast_sumFin (n : ℕ) (f : Fin n → ℕ) :
    ((sumFinNat n f : ℕ) : ℤ) = sumFinInt n (fun i => (f i : ℤ)) := by
  rw [sumFinNat_eq, sumFinInt_eq, Nat.cast_sum]

theorem part4 (r : Nat) :
      IsExactEndoSystem (VecCone r) (MatCone r) (matApply r) (matId r) (matComp r) ∧
      ∃ (toVec : K0 (Fin r → Nat) (VecCone r) → (Fin r → Int))
        (fromVec : (Fin r → Int) → K0 (Fin r → Nat) (VecCone r))
        (toMat : K0 (Fin r → Fin r → Nat) (MatCone r) → (Fin r → Fin r → Int))
        (fromMat : (Fin r → Fin r → Int) → K0 (Fin r → Fin r → Nat) (MatCone r)),
        (∀ x, fromVec (toVec x) = x) ∧
        (∀ v, toVec (fromVec v) = v) ∧
        (∀ α, fromMat (toMat α) = α) ∧
        (∀ M, toMat (fromMat M) = M) ∧
        (∀ (M : Fin r → Fin r → Nat) (v : Fin r → Nat),
          toVec (k0Class (Cone := VecCone r) (matApply r M v)) =
            matVecInt r (toMat (k0Class (Cone := MatCone r) M))
              (toVec (k0Class (Cone := VecCone r) v))) ∧
        (∀ (M N : Fin r → Fin r → Nat),
          toMat (k0Class (Cone := MatCone r) (matComp r M N)) =
            matMulInt r (toMat (k0Class (Cone := MatCone r) M))
              (toMat (k0Class (Cone := MatCone r) N))) := by
  have hA : ∀ (M : Fin r → Fin r → ℕ) (v : Fin r → ℕ) (i : Fin r),
      matApply r M v i = ∑ j, M i j * v j := fun M v i => sumFinNat_eq r _
  have hC : ∀ (M N : Fin r → Fin r → ℕ) (i j : Fin r),
      matComp r M N i j = ∑ l, M i l * N l j := fun M N i j => sumFinNat_eq r _
  refine ⟨⟨fun F A B C h i => ?_, fun F G H h X i => ?_, fun X => ?_, fun F G X => ?_,
    fun F1 F2 F3 G h i j => ?_, fun F G1 G2 G3 h i j => ?_⟩, ?_⟩
  · rw [hA, hA, hA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h j, mul_add]
  · rw [hA, hA, hA, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h i j, add_mul]
  · funext i
    rw [hA]
    simp [matId]
  · funext i
    rw [hA, hA]
    simp only [hC, hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · rw [hC, hC, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h i l, add_mul]
  · rw [hC, hC, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h l j, mul_add]
  · -- vectors
    have hcV : ∀ A B C : Fin r → ℕ, VecCone r A B C ↔ ∀ i, C i = A i + B i := fun _ _ _ => Iff.rfl
    have hinjV : ∀ v w : Fin r → ℕ, v = w → v = w := fun _ _ h => h
    have heV : ∀ i : Fin r, (Pi.single i 1 : Fin r → ℕ) = Pi.single i 1 := fun _ => rfl
    have hsurjV : ∀ n : Fin r → ℕ, ∃ v : Fin r → ℕ, v = n := fun n => ⟨n, rfl⟩
    -- matrices
    let cM : (Fin r → Fin r → ℕ) → Fin r × Fin r → ℕ := fun M p => M p.1 p.2
    let eM : Fin r × Fin r → Fin r → Fin r → ℕ := fun p a b => (Pi.single p 1 : Fin r × Fin r → ℕ) (a, b)
    have hcM : ∀ A B C : Fin r → Fin r → ℕ, MatCone r A B C ↔ ∀ p, cM C p = cM A p + cM B p :=
      fun A B C => ⟨fun h p => h p.1 p.2, fun h i j => h (i, j)⟩
    have hinjM : ∀ v w : Fin r → Fin r → ℕ, cM v = cM w → v = w := fun v w h =>
      funext fun i => funext fun j => congrFun h (i, j)
    have heM : ∀ p, cM (eM p) = Pi.single p 1 := fun p => rfl
    have hsurjM : ∀ n : Fin r × Fin r → ℕ, ∃ v, cM v = n := fun n => ⟨fun a b => n (a, b), rfl⟩
    refine ⟨toG (VecCone r) (fun v => v) hcV, fromG (VecCone r) (fun i => Pi.single i 1),
      fun x i j => toG (MatCone r) cM hcM x (i, j),
      fun M => fromG (MatCone r) eM (fun p => M p.1 p.2),
      fromG_toG (Cone := VecCone r) (coord := fun v => v) (e := fun i => Pi.single i 1)
        hcV hinjV heV hsurjV,
      toG_fromG (Cone := VecCone r) (coord := fun v => v) (e := fun i => Pi.single i 1) hcV heV,
      fun x => ?_, fun M => ?_,
      fun M v => ?_, fun M N => ?_⟩
    · exact fromG_toG (Cone := MatCone r) (coord := cM) (e := eM) hcM hinjM heM hsurjM x
    · funext i j
      show toG (MatCone r) cM hcM (fromG (MatCone r) eM (fun p => M p.1 p.2)) (i, j) = M i j
      rw [toG_fromG (Cone := MatCone r) (coord := cM) (e := eM) hcM heM]
    · funext i
      rw [toG_class (Cone := VecCone r) (coord := fun v => v) hcV,
        toG_class (Cone := VecCone r) (coord := fun v => v) hcV]
      show ((matApply r M v i : ℕ) : ℤ) =
        sumFinInt r (fun j => toG (MatCone r) cM hcM (k0Class M) (i, j) * (v j : ℤ))
      rw [toG_class (Cone := MatCone r) (coord := cM) hcM]
      show ((sumFinNat r (fun j => M i j * v j) : ℕ) : ℤ) =
        sumFinInt r (fun j => (M i j : ℤ) * (v j : ℤ))
      rw [cast_sumFin]
      simp only [Nat.cast_mul]
    · funext i j
      show toG (MatCone r) cM hcM (k0Class (matComp r M N)) (i, j) =
        sumFinInt r (fun l => toG (MatCone r) cM hcM (k0Class M) (i, l) *
          toG (MatCone r) cM hcM (k0Class N) (l, j))
      rw [toG_class (Cone := MatCone r) (coord := cM) hcM,
        toG_class (Cone := MatCone r) (coord := cM) hcM,
        toG_class (Cone := MatCone r) (coord := cM) hcM]
      show ((sumFinNat r (fun l => M i l * N l j) : ℕ) : ℤ) =
        sumFinInt r (fun l => (M i l : ℤ) * (N l j : ℤ))
      rw [cast_sumFin]
      simp only [Nat.cast_mul]

end OMA.S_mo_275245.Proof

open OMA.S_mo_275245.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_275245.main :=
  ⟨part1, part2, part3, part4, part5⟩
