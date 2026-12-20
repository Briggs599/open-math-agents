import OMAStatements.S_mo_241628

/-! Own proof of mo-241628 (lane D188).
A small library: finite sums over the custom additive structures (additivity, Fubini swap,
delta sums), the eight mixed associativity laws and the bilinearity of the four products
derived from the supercommutative-ring axioms, hence associativity and unit laws for even
supermatrix multiplication and `topBlock (M g) = topBlock M · g`.
(1) `M = [[1, ΞQ⁻¹], [0, 1]] · diag(S, Q) · [[1, 0], [Q⁻¹Θ, 1]]` with `S = P - Ξ Q⁻¹ Θ`, each factor
invertible. (2) `M · T⁻¹` (`T` the top block) is canonical; two canonical representatives of
one frame differ by `g` with top block `1`, so `g = 1`. (3) With zero odd part, frames and
group elements are block diagonal. (4) From (2). (5) A canonical frame with one odd entry
`θ ≠ 0` cannot be equivalent to a block-diagonal frame: the top rows force `g` block diagonal
and then `Ξ · g_Q = 0` with `g_Q` invertible. (6) `ℤ ⊕ ℤ` with zero odd products. -/

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

/-! ## Generic finite sums -/

def AddLaws {α : Type} (z : α) (add : α → α → α) : Prop :=
  (∀ a b c, add (add a b) c = add a (add b c)) ∧ (∀ a b, add a b = add b a) ∧ (∀ a, add z a = a)

theorem sumFin_congr {α : Type} (z : α) (add : α → α → α) (n : Nat) (f g : Fin n → α)
    (h : ∀ i, f i = g i) : sumFin z add n f = sumFin z add n g := by
  have e : f = g := funext h
  rw [e]

theorem sumFin_zero {α : Type} (z : α) (add : α → α → α) (hz : AddLaws z add) :
    ∀ n, sumFin z add n (fun _ => z) = z
  | 0 => rfl
  | n + 1 => by
    simp only [sumFin]
    rw [sumFin_zero z add hz n, hz.2.2]

theorem add4 {α : Type} (z : α) (add : α → α → α) (h : AddLaws z add) (a b c d : α) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [h.1 a b (add c d), ← h.1 b c d, h.2.1 b c, h.1 c b d, ← h.1 a c (add b d)]

theorem sumFin_add {α : Type} (z : α) (add : α → α → α) (h : AddLaws z add) :
    ∀ n (f g : Fin n → α),
      sumFin z add n (fun i => add (f i) (g i)) = add (sumFin z add n f) (sumFin z add n g)
  | 0, f, g => by
    simp only [sumFin]
    rw [h.2.2]
  | n + 1, f, g => by
    simp only [sumFin]
    rw [sumFin_add z add h n, add4 z add h]

theorem sumFin_swap {α : Type} (z : α) (add : α → α → α) (h : AddLaws z add) :
    ∀ n m (f : Fin n → Fin m → α),
      sumFin z add n (fun i => sumFin z add m (fun j => f i j)) =
        sumFin z add m (fun j => sumFin z add n (fun i => f i j))
  | 0, m, f => by
    simp only [sumFin]
    exact (sumFin_zero z add h m).symm
  | n + 1, m, f => by
    simp only [sumFin]
    rw [sumFin_swap z add h n m, ← sumFin_add z add h]

theorem sumFin_map {α β : Type} (z : α) (add : α → α → α) (z' : β) (add' : β → β → β)
    (φ : α → β) (h0 : φ z = z') (hadd : ∀ a b, φ (add a b) = add' (φ a) (φ b)) :
    ∀ n (f : Fin n → α), φ (sumFin z add n f) = sumFin z' add' n (fun i => φ (f i))
  | 0, f => h0
  | n + 1, f => by
    simp only [sumFin]
    rw [hadd, sumFin_map z add z' add' φ h0 hadd n]

theorem sumFin_single {α : Type} (z : α) (add : α → α → α) (h : AddLaws z add) :
    ∀ n (g : Fin n → α) (i : Fin n), (∀ t, t ≠ i → g t = z) → sumFin z add n g = g i
  | 0, g, i, _ => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, g, i, hg => by
    simp only [sumFin]
    induction i using Fin.lastCases with
    | last =>
      have e : sumFin z add n (fun t => g t.castSucc) = z := by
        rw [sumFin_congr z add n _ (fun _ => z) (fun t => hg _ (Fin.ne_of_lt (Fin.castSucc_lt_last t)))]
        exact sumFin_zero z add h n
      rw [e, h.2.2]
    | cast i' =>
      have e : sumFin z add n (fun t => g t.castSucc) = g i'.castSucc :=
        sumFin_single z add h n (fun t => g t.castSucc) i' (fun t ht => hg _ (fun he => ht (Fin.castSucc_inj.mp he)))
      rw [e, hg (Fin.last n) (fun he => absurd he.symm (Fin.ne_of_lt (Fin.castSucc_lt_last i'))), h.2.1, h.2.2]

/-! ## Generic matrix products -/

def gmul {α β γ : Type} (zc : γ) (addc : γ → γ → γ) (μ : α → β → γ) {m k n : Nat}
    (A : Fin m → Fin k → α) (B : Fin k → Fin n → β) : Fin m → Fin n → γ :=
  fun i j => sumFin zc addc k (fun t => μ (A i t) (B t j))

theorem gmul_assoc {α β γ δ ε φ : Type} (zδ : δ) (addδ : δ → δ → δ) (zε : ε) (addε : ε → ε → ε)
    (zφ : φ) (addφ : φ → φ → φ) (μ1 : α → β → δ) (μ2 : δ → γ → ε) (ν1 : β → γ → φ)
    (ν2 : α → φ → ε) (hε : AddLaws zε addε)
    (h2z : ∀ c, μ2 zδ c = zε) (h2add : ∀ x y c, μ2 (addδ x y) c = addε (μ2 x c) (μ2 y c))
    (hν0 : ∀ a, ν2 a zφ = zε) (hνadd : ∀ a x y, ν2 a (addφ x y) = addε (ν2 a x) (ν2 a y))
    (hassoc : ∀ a b c, μ2 (μ1 a b) c = ν2 a (ν1 b c)) {m k l n : Nat}
    (A : Fin m → Fin k → α) (B : Fin k → Fin l → β) (C : Fin l → Fin n → γ) :
    gmul zε addε μ2 (gmul zδ addδ μ1 A B) C = gmul zε addε ν2 A (gmul zφ addφ ν1 B C) := by
  funext i j
  unfold gmul
  rw [sumFin_congr zε addε l _ (fun t => sumFin zε addε k (fun s => ν2 (A i s) (ν1 (B s t) (C t j))))
    (fun t => by
      rw [sumFin_map zδ addδ zε addε (fun x => μ2 x (C t j)) (h2z _) (fun x y => h2add x y _)]
      exact sumFin_congr zε addε k _ _ (fun s => hassoc _ _ _))]
  rw [sumFin_swap zε addε hε l k]
  exact sumFin_congr zε addε k _ _ (fun s =>
    (sumFin_map zφ addφ zε addε (ν2 (A i s)) (hν0 _) (hνadd _) l _).symm)

theorem gmul_add_left {α β γ : Type} (adda : α → α → α) (zc : γ) (addc : γ → γ → γ)
    (μ : α → β → γ) (hc : AddLaws zc addc) (hμ : ∀ x y b, μ (adda x y) b = addc (μ x b) (μ y b))
    {m k n : Nat} (A A' : Fin m → Fin k → α) (B : Fin k → Fin n → β) :
    gmul zc addc μ (fun i t => adda (A i t) (A' i t)) B =
      fun i j => addc (gmul zc addc μ A B i j) (gmul zc addc μ A' B i j) := by
  funext i j
  unfold gmul
  rw [sumFin_congr zc addc k _ _ (fun t => hμ _ _ _), sumFin_add zc addc hc]

theorem gmul_add_right {α β γ : Type} (addb : β → β → β) (zc : γ) (addc : γ → γ → γ)
    (μ : α → β → γ) (hc : AddLaws zc addc) (hμ : ∀ a x y, μ a (addb x y) = addc (μ a x) (μ a y))
    {m k n : Nat} (A : Fin m → Fin k → α) (B B' : Fin k → Fin n → β) :
    gmul zc addc μ A (fun t j => addb (B t j) (B' t j)) =
      fun i j => addc (gmul zc addc μ A B i j) (gmul zc addc μ A B' i j) := by
  funext i j
  unfold gmul
  rw [sumFin_congr zc addc k _ _ (fun t => hμ _ _ _), sumFin_add zc addc hc]

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

/-! ## Laws of a supercommutative ring -/

variable (R : SuperCommRing)

theorem laws0 : AddLaws R.zero0 R.add0 := ⟨R.add0_assoc, R.add0_comm, R.zero0_add⟩
theorem laws1 : AddLaws R.zero1 R.add1 := ⟨R.add1_assoc, R.add1_comm, R.zero1_add⟩

theorem add0_zero (a : R.E0) : R.add0 a R.zero0 = a := by rw [R.add0_comm, R.zero0_add]
theorem add1_zero (x : R.E1) : R.add1 x R.zero1 = x := by rw [R.add1_comm, R.zero1_add]
theorem add0_neg (a : R.E0) : R.add0 a (R.neg0 a) = R.zero0 := by
  rw [R.add0_comm, R.add0_left_neg]
theorem add1_neg (x : R.E1) : R.add1 x (R.neg1 x) = R.zero1 := by
  rw [R.add1_comm, R.add1_left_neg]

theorem cancel0 {a b c : R.E0} (h : R.add0 a b = R.add0 a c) : b = c := by
  have e := congrArg (R.add0 (R.neg0 a)) h
  rw [← R.add0_assoc, ← R.add0_assoc, R.add0_left_neg, R.zero0_add, R.zero0_add] at e
  exact e

theorem cancel1 {x y w : R.E1} (h : R.add1 x y = R.add1 x w) : y = w := by
  have e := congrArg (R.add1 (R.neg1 x)) h
  rw [← R.add1_assoc, ← R.add1_assoc, R.add1_left_neg, R.zero1_add, R.zero1_add] at e
  exact e

theorem neg0_unique {a b : R.E0} (h : R.add0 a b = R.zero0) : b = R.neg0 a :=
  cancel0 R (h.trans (add0_neg R a).symm)

theorem neg1_unique {x y : R.E1} (h : R.add1 x y = R.zero1) : y = R.neg1 x :=
  cancel1 R (h.trans (add1_neg R x).symm)

theorem zero0_of_double {a : R.E0} (h : R.add0 a a = a) : a = R.zero0 :=
  cancel0 R (h.trans (add0_zero R a).symm)

theorem zero1_of_double {x : R.E1} (h : R.add1 x x = x) : x = R.zero1 :=
  cancel1 R (h.trans (add1_zero R x).symm)

/-! Products with zero -/

theorem mul00_zero (a : R.E0) : R.mul00 a R.zero0 = R.zero0 :=
  zero0_of_double R (by rw [← R.mul00_add, R.zero0_add])
theorem zero_mul00 (a : R.E0) : R.mul00 R.zero0 a = R.zero0 := by
  rw [R.mul00_comm, mul00_zero]
theorem mul01_zero (a : R.E0) : R.mul01 a R.zero1 = R.zero1 :=
  zero1_of_double R (by rw [← R.mul01_add1, R.zero1_add])
theorem zero_mul01 (x : R.E1) : R.mul01 R.zero0 x = R.zero1 :=
  zero1_of_double R (by rw [← R.mul01_add0, R.zero0_add])
theorem mul11_zero (x : R.E1) : R.mul11 x R.zero1 = R.zero0 :=
  zero0_of_double R (by rw [← R.mul11_add_right, R.zero1_add])
theorem zero_mul11 (x : R.E1) : R.mul11 R.zero1 x = R.zero0 :=
  zero0_of_double R (by rw [← R.mul11_add_left, R.zero1_add])

/-! Products with negatives -/

theorem neg_mul11 (x y : R.E1) : R.mul11 (R.neg1 x) y = R.neg0 (R.mul11 x y) :=
  neg0_unique R (by rw [← R.mul11_add_left, add1_neg, zero_mul11])
theorem mul11_neg (x y : R.E1) : R.mul11 x (R.neg1 y) = R.neg0 (R.mul11 x y) :=
  neg0_unique R (by rw [← R.mul11_add_right, add1_neg, mul11_zero])
theorem neg_mul00 (a b : R.E0) : R.mul00 (R.neg0 a) b = R.neg0 (R.mul00 a b) :=
  neg0_unique R (by rw [R.mul00_comm a, R.mul00_comm (R.neg0 a), ← R.mul00_add, add0_neg,
    mul00_zero])
theorem mul00_neg (a b : R.E0) : R.mul00 a (R.neg0 b) = R.neg0 (R.mul00 a b) :=
  neg0_unique R (by rw [← R.mul00_add, add0_neg, mul00_zero])
theorem neg_mul01 (a : R.E0) (x : R.E1) : R.mul01 (R.neg0 a) x = R.neg1 (R.mul01 a x) :=
  neg1_unique R (by rw [← R.mul01_add0, add0_neg, zero_mul01])
theorem mul01_neg (a : R.E0) (x : R.E1) : R.mul01 a (R.neg1 x) = R.neg1 (R.mul01 a x) :=
  neg1_unique R (by rw [← R.mul01_add1, add1_neg, mul01_zero])

theorem neg0_neg0 (a : R.E0) : R.neg0 (R.neg0 a) = a :=
  (neg0_unique R (R.add0_left_neg a)).symm

theorem neg1_neg1 (x : R.E1) : R.neg1 (R.neg1 x) = x :=
  (neg1_unique R (R.add1_left_neg x)).symm

/-! Mixed associativity -/

theorem mul01_comm_assoc (a b : R.E0) (x : R.E1) :
    R.mul01 a (R.mul01 b x) = R.mul01 b (R.mul01 a x) := by
  rw [← R.mul01_assoc, ← R.mul01_assoc, R.mul00_comm]

theorem mul11_mul01_right (a : R.E0) (x y : R.E1) :
    R.mul11 x (R.mul01 a y) = R.mul00 a (R.mul11 x y) := by
  rw [R.mul11_anticomm, ← R.mul00_mul11, R.mul11_anticomm y x, mul00_neg, neg0_neg0]

-- the eight associativity patterns `(a b) c = a (b c)`
theorem as000 (a b c : R.E0) : R.mul00 (R.mul00 a b) c = R.mul00 a (R.mul00 b c) :=
  R.mul00_assoc a b c
theorem as001 (a b : R.E0) (x : R.E1) : R.mul01 (R.mul00 a b) x = R.mul01 a (R.mul01 b x) :=
  R.mul01_assoc a b x
theorem as010 (a : R.E0) (x : R.E1) (b : R.E0) :
    R.mul10 (R.mul01 a x) b = R.mul01 a (R.mul10 x b) := by
  rw [R.mul10_eq, R.mul10_eq, mul01_comm_assoc]
theorem as011 (a : R.E0) (x y : R.E1) : R.mul11 (R.mul01 a x) y = R.mul00 a (R.mul11 x y) :=
  (R.mul00_mul11 a x y).symm
theorem as100 (x : R.E1) (a b : R.E0) : R.mul10 (R.mul10 x a) b = R.mul10 x (R.mul00 a b) := by
  rw [R.mul10_eq, R.mul10_eq, R.mul10_eq, ← R.mul01_assoc, R.mul00_comm]
theorem as101 (x : R.E1) (a : R.E0) (y : R.E1) :
    R.mul11 (R.mul10 x a) y = R.mul11 x (R.mul01 a y) := by
  rw [R.mul10_eq, as011, mul11_mul01_right]
theorem as110 (x y : R.E1) (a : R.E0) : R.mul00 (R.mul11 x y) a = R.mul11 x (R.mul10 y a) := by
  rw [R.mul10_eq, mul11_mul01_right, R.mul00_comm]
theorem as111 (x y w : R.E1) : R.mul01 (R.mul11 x y) w = R.mul10 x (R.mul11 y w) :=
  R.mul10_mul11 x y w

/-! Additivity of the four products -/

theorem add_mul00 (a b c : R.E0) : R.mul00 (R.add0 a b) c = R.add0 (R.mul00 a c) (R.mul00 b c) := by
  rw [R.mul00_comm, R.mul00_add, R.mul00_comm c, R.mul00_comm c]
theorem add_mul10 (x y : R.E1) (a : R.E0) :
    R.mul10 (R.add1 x y) a = R.add1 (R.mul10 x a) (R.mul10 y a) := by
  rw [R.mul10_eq, R.mul10_eq, R.mul10_eq, R.mul01_add1]
theorem mul10_add (x : R.E1) (a b : R.E0) :
    R.mul10 x (R.add0 a b) = R.add1 (R.mul10 x a) (R.mul10 x b) := by
  rw [R.mul10_eq, R.mul10_eq, R.mul10_eq, R.mul01_add0]
theorem zero_mul10 (a : R.E0) : R.mul10 R.zero1 a = R.zero1 := by
  rw [R.mul10_eq, mul01_zero]
theorem mul10_zero (x : R.E1) : R.mul10 x R.zero0 = R.zero1 := by
  rw [R.mul10_eq, zero_mul01]

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

variable {R : SuperCommRing}

/-! ## Matrix-level associativity -/

theorem A000 {m k l n : Nat} (A : Mat0 R m k) (B : Mat0 R k l) (C : Mat0 R l n) :
    mat00Mul R (mat00Mul R A B) C = mat00Mul R A (mat00Mul R B C) :=
  gmul_assoc R.zero0 R.add0 R.zero0 R.add0 R.zero0 R.add0 R.mul00 R.mul00 R.mul00 R.mul00
    (laws0 R) (zero_mul00 R) (add_mul00 R) (mul00_zero R) R.mul00_add (as000 R) A B C

theorem A001 {m k l n : Nat} (A : Mat0 R m k) (B : Mat0 R k l) (C : Mat1 R l n) :
    mat01Mul R (mat00Mul R A B) C = mat01Mul R A (mat01Mul R B C) :=
  gmul_assoc R.zero0 R.add0 R.zero1 R.add1 R.zero1 R.add1 R.mul00 R.mul01 R.mul01 R.mul01
    (laws1 R) (zero_mul01 R) R.mul01_add0 (mul01_zero R) R.mul01_add1 (as001 R) A B C

theorem A010 {m k l n : Nat} (A : Mat0 R m k) (B : Mat1 R k l) (C : Mat0 R l n) :
    mat10Mul R (mat01Mul R A B) C = mat01Mul R A (mat10Mul R B C) :=
  gmul_assoc R.zero1 R.add1 R.zero1 R.add1 R.zero1 R.add1 R.mul01 R.mul10 R.mul10 R.mul01
    (laws1 R) (zero_mul10 R) (add_mul10 R) (mul01_zero R) R.mul01_add1 (as010 R) A B C

theorem A011 {m k l n : Nat} (A : Mat0 R m k) (B : Mat1 R k l) (C : Mat1 R l n) :
    mat11Mul R (mat01Mul R A B) C = mat00Mul R A (mat11Mul R B C) :=
  gmul_assoc R.zero1 R.add1 R.zero0 R.add0 R.zero0 R.add0 R.mul01 R.mul11 R.mul11 R.mul00
    (laws0 R) (zero_mul11 R) R.mul11_add_left (mul00_zero R) R.mul00_add (as011 R) A B C

theorem A100 {m k l n : Nat} (A : Mat1 R m k) (B : Mat0 R k l) (C : Mat0 R l n) :
    mat10Mul R (mat10Mul R A B) C = mat10Mul R A (mat00Mul R B C) :=
  gmul_assoc R.zero1 R.add1 R.zero1 R.add1 R.zero0 R.add0 R.mul10 R.mul10 R.mul00 R.mul10
    (laws1 R) (zero_mul10 R) (add_mul10 R) (mul10_zero R) (mul10_add R) (as100 R) A B C

theorem A101 {m k l n : Nat} (A : Mat1 R m k) (B : Mat0 R k l) (C : Mat1 R l n) :
    mat11Mul R (mat10Mul R A B) C = mat11Mul R A (mat01Mul R B C) :=
  gmul_assoc R.zero1 R.add1 R.zero0 R.add0 R.zero1 R.add1 R.mul10 R.mul11 R.mul01 R.mul11
    (laws0 R) (zero_mul11 R) R.mul11_add_left (mul11_zero R) R.mul11_add_right (as101 R) A B C

theorem A110 {m k l n : Nat} (A : Mat1 R m k) (B : Mat1 R k l) (C : Mat0 R l n) :
    mat00Mul R (mat11Mul R A B) C = mat11Mul R A (mat10Mul R B C) :=
  gmul_assoc R.zero0 R.add0 R.zero0 R.add0 R.zero1 R.add1 R.mul11 R.mul00 R.mul10 R.mul11
    (laws0 R) (zero_mul00 R) (add_mul00 R) (mul11_zero R) R.mul11_add_right (as110 R) A B C

theorem A111 {m k l n : Nat} (A : Mat1 R m k) (B : Mat1 R k l) (C : Mat1 R l n) :
    mat01Mul R (mat11Mul R A B) C = mat10Mul R A (mat11Mul R B C) :=
  gmul_assoc R.zero0 R.add0 R.zero1 R.add1 R.zero0 R.add0 R.mul11 R.mul01 R.mul11 R.mul10
    (laws1 R) (zero_mul01 R) R.mul01_add0 (mul10_zero R) (mul10_add R) (as111 R) A B C

/-! ## Additivity -/

theorem D00l {m k n : Nat} (A A' : Mat0 R m k) (B : Mat0 R k n) :
    mat00Mul R (mat0Add R A A') B = mat0Add R (mat00Mul R A B) (mat00Mul R A' B) :=
  gmul_add_left R.add0 R.zero0 R.add0 R.mul00 (laws0 R) (add_mul00 R) A A' B
theorem D00r {m k n : Nat} (A : Mat0 R m k) (B B' : Mat0 R k n) :
    mat00Mul R A (mat0Add R B B') = mat0Add R (mat00Mul R A B) (mat00Mul R A B') :=
  gmul_add_right R.add0 R.zero0 R.add0 R.mul00 (laws0 R) R.mul00_add A B B'
theorem D01l {m k n : Nat} (A A' : Mat0 R m k) (B : Mat1 R k n) :
    mat01Mul R (mat0Add R A A') B = mat1Add R (mat01Mul R A B) (mat01Mul R A' B) :=
  gmul_add_left R.add0 R.zero1 R.add1 R.mul01 (laws1 R) R.mul01_add0 A A' B
theorem D01r {m k n : Nat} (A : Mat0 R m k) (B B' : Mat1 R k n) :
    mat01Mul R A (mat1Add R B B') = mat1Add R (mat01Mul R A B) (mat01Mul R A B') :=
  gmul_add_right R.add1 R.zero1 R.add1 R.mul01 (laws1 R) R.mul01_add1 A B B'
theorem D10l {m k n : Nat} (A A' : Mat1 R m k) (B : Mat0 R k n) :
    mat10Mul R (mat1Add R A A') B = mat1Add R (mat10Mul R A B) (mat10Mul R A' B) :=
  gmul_add_left R.add1 R.zero1 R.add1 R.mul10 (laws1 R) (add_mul10 R) A A' B
theorem D10r {m k n : Nat} (A : Mat1 R m k) (B B' : Mat0 R k n) :
    mat10Mul R A (mat0Add R B B') = mat1Add R (mat10Mul R A B) (mat10Mul R A B') :=
  gmul_add_right R.add0 R.zero1 R.add1 R.mul10 (laws1 R) (mul10_add R) A B B'
theorem D11l {m k n : Nat} (A A' : Mat1 R m k) (B : Mat1 R k n) :
    mat11Mul R (mat1Add R A A') B = mat0Add R (mat11Mul R A B) (mat11Mul R A' B) :=
  gmul_add_left R.add1 R.zero0 R.add0 R.mul11 (laws0 R) R.mul11_add_left A A' B
theorem D11r {m k n : Nat} (A : Mat1 R m k) (B B' : Mat1 R k n) :
    mat11Mul R A (mat1Add R B B') = mat0Add R (mat11Mul R A B) (mat11Mul R A B') :=
  gmul_add_right R.add1 R.zero0 R.add0 R.mul11 (laws0 R) R.mul11_add_right A B B'

/-! ## Identities and zeros -/

theorem Id00l {m n : Nat} (A : Mat0 R m n) : mat00Mul R (mat0Id R m) A = A := by
  funext i j
  show sumFin R.zero0 R.add0 m (fun t => R.mul00 (if i = t then R.one0 else R.zero0) (A t j)) = A i j
  rw [sumFin_single R.zero0 R.add0 (laws0 R) m _ i (fun t ht => by
    rw [if_neg (fun h => ht h.symm), zero_mul00])]
  rw [if_pos rfl, R.one0_mul00]

theorem Id00r {m n : Nat} (A : Mat0 R m n) : mat00Mul R A (mat0Id R n) = A := by
  funext i j
  show sumFin R.zero0 R.add0 n (fun t => R.mul00 (A i t) (if t = j then R.one0 else R.zero0)) = A i j
  rw [sumFin_single R.zero0 R.add0 (laws0 R) n _ j (fun t ht => by
    rw [if_neg ht, mul00_zero])]
  rw [if_pos rfl, R.mul00_comm, R.one0_mul00]

theorem Id01l {m n : Nat} (A : Mat1 R m n) : mat01Mul R (mat0Id R m) A = A := by
  funext i j
  show sumFin R.zero1 R.add1 m (fun t => R.mul01 (if i = t then R.one0 else R.zero0) (A t j)) = A i j
  rw [sumFin_single R.zero1 R.add1 (laws1 R) m _ i (fun t ht => by
    rw [if_neg (fun h => ht h.symm), zero_mul01])]
  rw [if_pos rfl, R.one0_mul01]

theorem Id10r {m n : Nat} (A : Mat1 R m n) : mat10Mul R A (mat0Id R n) = A := by
  funext i j
  show sumFin R.zero1 R.add1 n (fun t => R.mul10 (A i t) (if t = j then R.one0 else R.zero0)) = A i j
  rw [sumFin_single R.zero1 R.add1 (laws1 R) n _ j (fun t ht => by
    rw [if_neg ht, mul10_zero])]
  rw [if_pos rfl, R.mul10_eq, R.one0_mul01]

theorem Z11l {m k n : Nat} (B : Mat1 R k n) : mat11Mul R (mat1Zero R m k) B = fun _ _ => R.zero0 := by
  funext i j
  show sumFin R.zero0 R.add0 k (fun t => R.mul11 R.zero1 (B t j)) = R.zero0
  rw [sumFin_congr R.zero0 R.add0 k _ (fun _ => R.zero0) (fun t => zero_mul11 R _)]
  exact sumFin_zero R.zero0 R.add0 (laws0 R) k

theorem Z11r {m k n : Nat} (A : Mat1 R m k) : mat11Mul R A (mat1Zero R k n) = fun _ _ => R.zero0 := by
  funext i j
  show sumFin R.zero0 R.add0 k (fun t => R.mul11 (A i t) R.zero1) = R.zero0
  rw [sumFin_congr R.zero0 R.add0 k _ (fun _ => R.zero0) (fun t => mul11_zero R _)]
  exact sumFin_zero R.zero0 R.add0 (laws0 R) k

theorem Z01r {m k n : Nat} (A : Mat0 R m k) : mat01Mul R A (mat1Zero R k n) = mat1Zero R m n := by
  funext i j
  show sumFin R.zero1 R.add1 k (fun t => R.mul01 (A i t) R.zero1) = R.zero1
  rw [sumFin_congr R.zero1 R.add1 k _ (fun _ => R.zero1) (fun t => mul01_zero R _)]
  exact sumFin_zero R.zero1 R.add1 (laws1 R) k

theorem Z10l {m k n : Nat} (B : Mat0 R k n) : mat10Mul R (mat1Zero R m k) B = mat1Zero R m n := by
  funext i j
  show sumFin R.zero1 R.add1 k (fun t => R.mul10 R.zero1 (B t j)) = R.zero1
  rw [sumFin_congr R.zero1 R.add1 k _ (fun _ => R.zero1) (fun t => zero_mul10 R _)]
  exact sumFin_zero R.zero1 R.add1 (laws1 R) k

theorem Z10r {m k n : Nat} (A : Mat1 R m k) : mat10Mul R A (fun _ _ => R.zero0 : Mat0 R k n) = mat1Zero R m n := by
  funext i j
  show sumFin R.zero1 R.add1 k (fun t => R.mul10 (A i t) R.zero0) = R.zero1
  rw [sumFin_congr R.zero1 R.add1 k _ (fun _ => R.zero1) (fun t => mul10_zero R _)]
  exact sumFin_zero R.zero1 R.add1 (laws1 R) k

theorem Z01l {m k n : Nat} (B : Mat1 R k n) : mat01Mul R (fun _ _ => R.zero0 : Mat0 R m k) B = mat1Zero R m n := by
  funext i j
  show sumFin R.zero1 R.add1 k (fun t => R.mul01 R.zero0 (B t j)) = R.zero1
  rw [sumFin_congr R.zero1 R.add1 k _ (fun _ => R.zero1) (fun t => zero_mul01 R _)]
  exact sumFin_zero R.zero1 R.add1 (laws1 R) k

theorem add0Z {m n : Nat} (A : Mat0 R m n) : mat0Add R A (fun _ _ => R.zero0) = A := by
  funext i j
  exact add0_zero R _

theorem addZ0 {m n : Nat} (A : Mat0 R m n) : mat0Add R (fun _ _ => R.zero0) A = A := by
  funext i j
  exact R.zero0_add _

theorem add1Z {m n : Nat} (A : Mat1 R m n) : mat1Add R A (mat1Zero R m n) = A := by
  funext i j
  exact add1_zero R _

theorem addZ1 {m n : Nat} (A : Mat1 R m n) : mat1Add R (mat1Zero R m n) A = A := by
  funext i j
  exact R.zero1_add _

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

variable {R : SuperCommRing}

theorem smat_ext {m n k l : Nat} (M N : EvenSuperMat R m n k l) (h1 : M.P = N.P)
    (h2 : M.Xi = N.Xi) (h3 : M.Theta = N.Theta) (h4 : M.Q = N.Q) : M = N := by
  cases M
  cases N
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem smatMul_assoc {m n k l r s a b : Nat} (M : EvenSuperMat R m n k l)
    (N : EvenSuperMat R k l r s) (K : EvenSuperMat R r s a b) :
    smatMul (smatMul M N) K = smatMul M (smatMul N K) := by
  apply smat_ext
  · simp only [smatMul]
    rw [D00l, D11l, D00r, D11r, A000, A110, A011, A101]
    funext i j
    exact add4 R.zero0 R.add0 (laws0 R) _ _ _ _
  · simp only [smatMul]
    rw [D01l, D10l, D01r, D10r, A001, A111, A010, A100]
    funext i j
    exact add4 R.zero1 R.add1 (laws1 R) _ _ _ _
  · simp only [smatMul]
    rw [D10l, D01l, D10r, D01r, A100, A010, A111, A001]
    funext i j
    exact add4 R.zero1 R.add1 (laws1 R) _ _ _ _
  · simp only [smatMul]
    rw [D11l, D00l, D11r, D00r, A101, A011, A110, A000]
    funext i j
    exact add4 R.zero0 R.add0 (laws0 R) _ _ _ _

theorem smatId_mul {m n k l : Nat} (M : EvenSuperMat R k l m n) :
    smatMul (smatId R k l) M = M := by
  apply smat_ext
  · show mat0Add R (mat00Mul R (mat0Id R k) M.P) (mat11Mul R (mat1Zero R k l) M.Theta) = M.P
    rw [Id00l, Z11l, add0Z]
  · show mat1Add R (mat01Mul R (mat0Id R k) M.Xi) (mat10Mul R (mat1Zero R k l) M.Q) = M.Xi
    rw [Id01l, Z10l, add1Z]
  · show mat1Add R (mat10Mul R (mat1Zero R l k) M.P) (mat01Mul R (mat0Id R l) M.Theta) = M.Theta
    rw [Z10l, Id01l, addZ1]
  · show mat0Add R (mat11Mul R (mat1Zero R l k) M.Xi) (mat00Mul R (mat0Id R l) M.Q) = M.Q
    rw [Z11l, Id00l, addZ0]

theorem smatMul_id {m n k l : Nat} (M : EvenSuperMat R m n k l) :
    smatMul M (smatId R k l) = M := by
  apply smat_ext
  · show mat0Add R (mat00Mul R M.P (mat0Id R k)) (mat11Mul R M.Xi (mat1Zero R l k)) = M.P
    rw [Id00r, Z11r, add0Z]
  · show mat1Add R (mat01Mul R M.P (mat1Zero R k l)) (mat10Mul R M.Xi (mat0Id R l)) = M.Xi
    rw [Z01r, Id10r, addZ1]
  · show mat1Add R (mat10Mul R M.Theta (mat0Id R k)) (mat01Mul R M.Q (mat1Zero R l k)) = M.Theta
    rw [Id10r, Z01r, add1Z]
  · show mat0Add R (mat11Mul R M.Theta (mat1Zero R k l)) (mat00Mul R M.Q (mat0Id R l)) = M.Q
    rw [Z11r, Id00r, addZ0]

theorem topBlock_mul {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l)
    (g : EvenSuperMat R k l k l) : topBlock (smatMul M g) = smatMul (topBlock M) g := rfl

def glInv {k l : Nat} (g : GLSuper R k l) : GLSuper R k l :=
  ⟨g.inv, g.mat, g.inv_mul, g.mul_inv⟩

def glOne (k l : Nat) : GLSuper R k l :=
  ⟨smatId R k l, smatId R k l, smatId_mul _, smatId_mul _⟩

def glMul {k l : Nat} (g h : GLSuper R k l) : GLSuper R k l :=
  ⟨smatMul g.mat h.mat, smatMul h.inv g.inv, by
    rw [smatMul_assoc, ← smatMul_assoc h.mat, h.mul_inv, smatId_mul, g.mul_inv], by
    rw [smatMul_assoc, ← smatMul_assoc g.inv, g.inv_mul, smatId_mul, h.inv_mul]⟩

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

variable {R : SuperCommRing}

/-! ## Canonical big-cell representatives -/

def botP {k l p q : Nat} (C : EvenSuperMat R (k + p) (l + q) k l) : Mat0 R p k :=
  fun i j => C.P ⟨k + i.val, by omega⟩ j
def botXi {k l p q : Nat} (C : EvenSuperMat R (k + p) (l + q) k l) : Mat1 R p l :=
  fun i j => C.Xi ⟨k + i.val, by omega⟩ j
def botTh {k l p q : Nat} (C : EvenSuperMat R (k + p) (l + q) k l) : Mat1 R q k :=
  fun i j => C.Theta ⟨l + i.val, by omega⟩ j
def botQ {k l p q : Nat} (C : EvenSuperMat R (k + p) (l + q) k l) : Mat0 R q l :=
  fun i j => C.Q ⟨l + i.val, by omega⟩ j

theorem top_canon {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l)
    (Th : Mat1 R q k) : topBlock (canonicalBigCell X Y Xi Th) = smatId R k l := by
  apply smat_ext
  · funext i j
    show (if h : i.val < k then mat0Id R k ⟨i.val, h⟩ j else X ⟨i.val - k, by omega⟩ j) =
      mat0Id R k i j
    rw [dif_pos i.isLt]
  · funext i j
    show (if h : i.val < k then R.zero1 else Xi ⟨i.val - k, by omega⟩ j) = R.zero1
    rw [dif_pos i.isLt]
  · funext i j
    show (if h : i.val < l then R.zero1 else Th ⟨i.val - l, by omega⟩ j) = R.zero1
    rw [dif_pos i.isLt]
  · funext i j
    show (if h : i.val < l then mat0Id R l ⟨i.val, h⟩ j else Y ⟨i.val - l, by omega⟩ j) =
      mat0Id R l i j
    rw [dif_pos i.isLt]

theorem canon_of_top {k l p q : Nat} (C : EvenSuperMat R (k + p) (l + q) k l)
    (h : topBlock C = smatId R k l) : C = canonicalBigCell (botP C) (botQ C) (botXi C) (botTh C) := by
  apply smat_ext
  · funext i j
    show C.P i j = (if h' : i.val < k then mat0Id R k ⟨i.val, h'⟩ j
      else C.P ⟨k + (i.val - k), by omega⟩ j)
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      exact congrArg (fun T : EvenSuperMat R k l k l => T.P ⟨i.val, hi⟩ j) h
    · rw [dif_neg hi]
      congr 1
      exact Fin.ext (by show i.val = k + (i.val - k); omega)
  · funext i j
    show C.Xi i j = (if h' : i.val < k then R.zero1 else C.Xi ⟨k + (i.val - k), by omega⟩ j)
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      exact congrArg (fun T : EvenSuperMat R k l k l => T.Xi ⟨i.val, hi⟩ j) h
    · rw [dif_neg hi]
      congr 1
      exact Fin.ext (by show i.val = k + (i.val - k); omega)
  · funext i j
    show C.Theta i j = (if h' : i.val < l then R.zero1
      else C.Theta ⟨l + (i.val - l), by omega⟩ j)
    by_cases hi : i.val < l
    · rw [dif_pos hi]
      exact congrArg (fun T : EvenSuperMat R k l k l => T.Theta ⟨i.val, hi⟩ j) h
    · rw [dif_neg hi]
      congr 1
      exact Fin.ext (by show i.val = l + (i.val - l); omega)
  · funext i j
    show C.Q i j = (if h' : i.val < l then mat0Id R l ⟨i.val, h'⟩ j
      else C.Q ⟨l + (i.val - l), by omega⟩ j)
    by_cases hi : i.val < l
    · rw [dif_pos hi]
      exact congrArg (fun T : EvenSuperMat R k l k l => T.Q ⟨i.val, hi⟩ j) h
    · rw [dif_neg hi]
      congr 1
      exact Fin.ext (by show i.val = l + (i.val - l); omega)

theorem cP_bot {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l)
    (Th : Mat1 R q k) (i : Fin p) (j : Fin k) :
    (canonicalBigCell X Y Xi Th).P ⟨k + i.val, by omega⟩ j = X i j := by
  show (if h : k + i.val < k then mat0Id R k ⟨k + i.val, h⟩ j
    else X ⟨k + i.val - k, by omega⟩ j) = X i j
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by show k + i.val - k = i.val; omega)

theorem cXi_bot {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l)
    (Th : Mat1 R q k) (i : Fin p) (j : Fin l) :
    (canonicalBigCell X Y Xi Th).Xi ⟨k + i.val, by omega⟩ j = Xi i j := by
  show (if h : k + i.val < k then R.zero1 else Xi ⟨k + i.val - k, by omega⟩ j) = Xi i j
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by show k + i.val - k = i.val; omega)

theorem cTh_bot {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l)
    (Th : Mat1 R q k) (i : Fin q) (j : Fin k) :
    (canonicalBigCell X Y Xi Th).Theta ⟨l + i.val, by omega⟩ j = Th i j := by
  show (if h : l + i.val < l then R.zero1 else Th ⟨l + i.val - l, by omega⟩ j) = Th i j
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by show l + i.val - l = i.val; omega)

theorem cQ_bot {k l p q : Nat} (X : Mat0 R p k) (Y : Mat0 R q l) (Xi : Mat1 R p l)
    (Th : Mat1 R q k) (i : Fin q) (j : Fin l) :
    (canonicalBigCell X Y Xi Th).Q ⟨l + i.val, by omega⟩ j = Y i j := by
  show (if h : l + i.val < l then mat0Id R l ⟨l + i.val, h⟩ j
    else Y ⟨l + i.val - l, by omega⟩ j) = Y i j
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by show l + i.val - l = i.val; omega)

theorem canon_inj {k l p q : Nat} {X X' : Mat0 R p k} {Y Y' : Mat0 R q l} {Xi Xi' : Mat1 R p l}
    {Th Th' : Mat1 R q k}
    (h : canonicalBigCell X Y Xi Th = canonicalBigCell X' Y' Xi' Th') :
    X = X' ∧ Y = Y' ∧ Xi = Xi' ∧ Th = Th' := by
  refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_,
    funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
  · have e := congrArg (fun T : EvenSuperMat R (k + p) (l + q) k l =>
      T.P ⟨k + i.val, by omega⟩ j) h
    rwa [cP_bot, cP_bot] at e
  · have e := congrArg (fun T : EvenSuperMat R (k + p) (l + q) k l =>
      T.Q ⟨l + i.val, by omega⟩ j) h
    rwa [cQ_bot, cQ_bot] at e
  · have e := congrArg (fun T : EvenSuperMat R (k + p) (l + q) k l =>
      T.Xi ⟨k + i.val, by omega⟩ j) h
    rwa [cXi_bot, cXi_bot] at e
  · have e := congrArg (fun T : EvenSuperMat R (k + p) (l + q) k l =>
      T.Theta ⟨l + i.val, by omega⟩ j) h
    rwa [cTh_bot, cTh_bot] at e

theorem part2 (k l p q : Nat) (M : EvenSuperMat R (k + p) (l + q) k l) (hM : InBigCell M) :
    ∃ X Y Xi Theta,
      SuperFrameEquiv M (canonicalBigCell X Y Xi Theta) ∧
      ∀ X' Y' Xi' Theta',
        SuperFrameEquiv M (canonicalBigCell X' Y' Xi' Theta') →
        X' = X ∧ Y' = Y ∧ Xi' = Xi ∧ Theta' = Theta := by
  obtain ⟨g, hg⟩ := hM
  obtain ⟨C, hCdef⟩ : ∃ C, C = smatMul M g.inv := ⟨_, rfl⟩
  have hC : topBlock C = smatId R k l := by
    rw [hCdef, topBlock_mul, ← hg, g.mul_inv]
  have hCc := canon_of_top C hC
  refine ⟨botP C, botQ C, botXi C, botTh C, ⟨glInv g, ?_⟩, ?_⟩
  · show smatMul M g.inv = _
    rw [← hCdef]
    exact hCc
  · intro X' Y' Xi' Th' hE
    obtain ⟨h, hh⟩ := hE
    have hMC : M = smatMul C g.mat := by
      rw [hCdef, smatMul_assoc, g.inv_mul, smatMul_id]
    have e1 : smatMul C (smatMul g.mat h.mat) = canonicalBigCell X' Y' Xi' Th' := by
      rw [← smatMul_assoc, ← hMC]
      exact hh
    have e2 : smatMul g.mat h.mat = smatId R k l := by
      have e3 := congrArg topBlock e1
      rw [topBlock_mul, hC, smatId_mul, top_canon] at e3
      exact e3
    rw [e2, smatMul_id, hCc] at e1
    obtain ⟨a, b, c, d⟩ := canon_inj e1
    exact ⟨a.symm, b.symm, c.symm, d.symm⟩

theorem part4 (k l p q : Nat) (X₁ X₂ : Mat0 R p k) (Y₁ Y₂ : Mat0 R q l) :
    SuperFrameEquiv
        (canonicalBigCell X₁ Y₁ (mat1Zero R p l) (mat1Zero R q k))
        (canonicalBigCell X₂ Y₂ (mat1Zero R p l) (mat1Zero R q k)) ↔
      X₁ = X₂ ∧ Y₁ = Y₂ := by
  constructor
  · rintro ⟨g, hg⟩
    have e2 : g.mat = smatId R k l := by
      have e3 := congrArg topBlock hg
      rw [topBlock_mul, top_canon, top_canon, smatId_mul] at e3
      exact e3
    rw [e2, smatMul_id] at hg
    obtain ⟨a, b, _, _⟩ := canon_inj hg
    exact ⟨a, b⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨glOne k l, smatMul_id _⟩

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

variable {R : SuperCommRing}

/-! ## Odd-trivial rings and block-diagonal groups -/

def glDiag {k l : Nat} (g0 : GL0 R k) (g1 : GL0 R l) : GLSuper R k l :=
  ⟨⟨g0.mat, mat1Zero R k l, mat1Zero R l k, g1.mat⟩,
    ⟨g0.inv, mat1Zero R k l, mat1Zero R l k, g1.inv⟩, by
    apply smat_ext
    · show mat0Add R (mat00Mul R g0.mat g0.inv) (mat11Mul R (mat1Zero R k l) (mat1Zero R l k)) =
        mat0Id R k
      rw [g0.mul_inv, Z11l, add0Z]
    · show mat1Add R (mat01Mul R g0.mat (mat1Zero R k l)) (mat10Mul R (mat1Zero R k l) g1.inv) =
        mat1Zero R k l
      rw [Z01r, Z10l, add1Z]
    · show mat1Add R (mat10Mul R (mat1Zero R l k) g0.inv) (mat01Mul R g1.mat (mat1Zero R l k)) =
        mat1Zero R l k
      rw [Z01r, Z10l, add1Z]
    · show mat0Add R (mat11Mul R (mat1Zero R l k) (mat1Zero R k l)) (mat00Mul R g1.mat g1.inv) =
        mat0Id R l
      rw [g1.mul_inv, Z11l, addZ0], by
    apply smat_ext
    · show mat0Add R (mat00Mul R g0.inv g0.mat) (mat11Mul R (mat1Zero R k l) (mat1Zero R l k)) =
        mat0Id R k
      rw [g0.inv_mul, Z11l, add0Z]
    · show mat1Add R (mat01Mul R g0.inv (mat1Zero R k l)) (mat10Mul R (mat1Zero R k l) g1.mat) =
        mat1Zero R k l
      rw [Z01r, Z10l, add1Z]
    · show mat1Add R (mat10Mul R (mat1Zero R l k) g0.mat) (mat01Mul R g1.inv (mat1Zero R l k)) =
        mat1Zero R l k
      rw [Z01r, Z10l, add1Z]
    · show mat0Add R (mat11Mul R (mat1Zero R l k) (mat1Zero R k l)) (mat00Mul R g1.inv g1.mat) =
        mat0Id R l
      rw [g1.inv_mul, Z11l, addZ0]⟩

theorem part3 (m n k l : Nat) (hz : ∀ x : R.E1, x = R.zero1) :
    (∀ M : EvenSuperMat R m n k l, M = embedPair M.P M.Q) ∧
    (∀ M₁ M₂ : EvenSuperMat R m n k l,
      SuperFrameEquiv M₁ M₂ ↔ PairFrameEquiv M₁.P M₁.Q M₂.P M₂.Q) := by
  have z1 : ∀ {a b : Nat} (A : Mat1 R a b), A = mat1Zero R a b :=
    fun A => funext fun _ => funext fun _ => hz _
  refine ⟨fun M => smat_ext _ _ rfl (z1 _) (z1 _) rfl, fun M₁ M₂ => ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg⟩
    have gXi := z1 g.mat.Xi
    have gTh := z1 g.mat.Theta
    have iXi := z1 g.inv.Xi
    have iTh := z1 g.inv.Theta
    have mXi := z1 M₁.Xi
    have mTh := z1 M₁.Theta
    have hP1 : mat00Mul R g.mat.P g.inv.P = mat0Id R k := by
      have e := congrArg EvenSuperMat.P g.mul_inv
      simp only [smatMul, smatId] at e
      rw [gXi, Z11l, add0Z] at e
      exact e
    have hP2 : mat00Mul R g.inv.P g.mat.P = mat0Id R k := by
      have e := congrArg EvenSuperMat.P g.inv_mul
      simp only [smatMul, smatId] at e
      rw [iXi, Z11l, add0Z] at e
      exact e
    have hQ1 : mat00Mul R g.mat.Q g.inv.Q = mat0Id R l := by
      have e := congrArg EvenSuperMat.Q g.mul_inv
      simp only [smatMul, smatId] at e
      rw [gTh, Z11l, addZ0] at e
      exact e
    have hQ2 : mat00Mul R g.inv.Q g.mat.Q = mat0Id R l := by
      have e := congrArg EvenSuperMat.Q g.inv_mul
      simp only [smatMul, smatId] at e
      rw [iTh, Z11l, addZ0] at e
      exact e
    refine ⟨⟨g.mat.P, g.inv.P, hP1, hP2⟩, ⟨g.mat.Q, g.inv.Q, hQ1, hQ2⟩, ?_, ?_⟩
    · have e := congrArg EvenSuperMat.P hg
      simp only [smatMul] at e
      rw [mXi, Z11l, add0Z] at e
      exact e
    · have e := congrArg EvenSuperMat.Q hg
      simp only [smatMul] at e
      rw [mTh, Z11l, addZ0] at e
      exact e
  · rintro ⟨g0, g1, hP, hQ⟩
    refine ⟨glDiag g0 g1, ?_⟩
    apply smat_ext
    · show mat0Add R (mat00Mul R M₁.P g0.mat) (mat11Mul R M₁.Xi (mat1Zero R l k)) = M₂.P
      rw [Z11r, add0Z, hP]
    · show mat1Add R (mat01Mul R M₁.P (mat1Zero R k l)) (mat10Mul R M₁.Xi g1.mat) = M₂.Xi
      rw [Z01r, z1 M₁.Xi, Z10l, add1Z, z1 M₂.Xi]
    · show mat1Add R (mat10Mul R M₁.Theta g0.mat) (mat01Mul R M₁.Q (mat1Zero R l k)) = M₂.Theta
      rw [Z01r, z1 M₁.Theta, Z10l, add1Z, z1 M₂.Theta]
    · show mat0Add R (mat11Mul R M₁.Theta (mat1Zero R k l)) (mat00Mul R M₁.Q g1.mat) = M₂.Q
      rw [Z11r, addZ0, hQ]

/-! ## Non-representable big-cell points -/

theorem gform {k l p q : Nat} (M : EvenSuperMat R (k + p) (l + q) k l)
    (hM : topBlock M = smatId R k l) (P : Mat0 R (k + p) k) (Q : Mat0 R (l + q) l)
    (g : GLSuper R k l) (hg : smatMul M g.mat = embedPair P Q) :
    g.mat.Xi = mat1Zero R k l ∧ g.mat.Theta = mat1Zero R l k := by
  have e := congrArg topBlock hg
  rw [topBlock_mul, hM, smatId_mul] at e
  exact ⟨congrArg EvenSuperMat.Xi e, congrArg EvenSuperMat.Theta e⟩

theorem part5 (k l p q : Nat) (hθ : ∃ θ : R.E1, θ ≠ R.zero1) (hpos : 0 < p * l + q * k) :
    ∃ M : EvenSuperMat R (k + p) (l + q) k l,
      InBigCell M ∧
      ∀ (P : Mat0 R (k + p) k) (Q : Mat0 R (l + q) l),
        ¬ SuperFrameEquiv M (embedPair P Q) := by
  obtain ⟨θ, hθ⟩ := hθ
  by_cases h1 : 0 < p * l
  · have hp : 0 < p := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at h1; exact Nat.lt_irrefl 0 h1)
    have hl : 0 < l := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at h1; exact Nat.lt_irrefl 0 h1)
    let Xi0 : Mat1 R p l := fun i j => if i.val = 0 ∧ j.val = 0 then θ else R.zero1
    refine ⟨canonicalBigCell (fun _ _ => R.zero0) (fun _ _ => R.zero0) Xi0 (mat1Zero R q k),
      ⟨glOne k l, (top_canon _ _ _ _).symm⟩, fun P Q hE => ?_⟩
    obtain ⟨g, hg⟩ := hE
    obtain ⟨gX, gT⟩ := gform _ (top_canon _ _ _ _) P Q g hg
    have hXi := congrArg EvenSuperMat.Xi hg
    simp only [smatMul] at hXi
    rw [gX, Z01r, addZ1] at hXi
    have hQ : mat00Mul R g.mat.Q g.inv.Q = mat0Id R l := by
      have e := congrArg EvenSuperMat.Q g.mul_inv
      simp only [smatMul, smatId] at e
      rw [gT, Z11l, addZ0] at e
      exact e
    have h2 := congrArg (fun A => mat10Mul R A g.inv.Q) hXi
    rw [A100, hQ, Id10r, show (embedPair P Q).Xi = mat1Zero R (k + p) l from rfl, Z10l] at h2
    have h3 := congrArg (fun A : Mat1 R (k + p) l => A ⟨k + (⟨0, hp⟩ : Fin p).val, by show k + 0 < k + p; omega⟩ ⟨0, hl⟩) h2
    rw [cXi_bot] at h3
    apply hθ
    have h4 : Xi0 ⟨0, hp⟩ ⟨0, hl⟩ = θ := if_pos ⟨rfl, rfl⟩
    rw [← h4]
    exact h3
  · have h2 : 0 < q * k := by omega
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at h2; exact Nat.lt_irrefl 0 h2)
    have hk : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at h2; exact Nat.lt_irrefl 0 h2)
    let Th0 : Mat1 R q k := fun i j => if i.val = 0 ∧ j.val = 0 then θ else R.zero1
    refine ⟨canonicalBigCell (fun _ _ => R.zero0) (fun _ _ => R.zero0) (mat1Zero R p l) Th0,
      ⟨glOne k l, (top_canon _ _ _ _).symm⟩, fun P Q hE => ?_⟩
    obtain ⟨g, hg⟩ := hE
    obtain ⟨gX, gT⟩ := gform _ (top_canon _ _ _ _) P Q g hg
    have hTh := congrArg EvenSuperMat.Theta hg
    simp only [smatMul] at hTh
    rw [gT, Z01r, add1Z] at hTh
    have hP : mat00Mul R g.mat.P g.inv.P = mat0Id R k := by
      have e := congrArg EvenSuperMat.P g.mul_inv
      simp only [smatMul, smatId] at e
      rw [gX, Z11l, add0Z] at e
      exact e
    have h5 := congrArg (fun A => mat10Mul R A g.inv.P) hTh
    rw [A100, hP, Id10r, show (embedPair P Q).Theta = mat1Zero R (l + q) k from rfl, Z10l] at h5
    have h3 := congrArg (fun A : Mat1 R (l + q) k => A ⟨l + (⟨0, hq⟩ : Fin q).val, by show l + 0 < l + q; omega⟩ ⟨0, hk⟩) h5
    rw [cTh_bot] at h3
    apply hθ
    have h4 : Th0 ⟨0, hq⟩ ⟨0, hk⟩ = θ := if_pos ⟨rfl, rfl⟩
    rw [← h4]
    exact h3

/-- A supercommutative ring with odd part `ℤ` and zero odd products. -/
def intSR : SuperCommRing where
  E0 := Int
  E1 := Int
  zero0 := 0
  one0 := 1
  add0 := (· + ·)
  neg0 := (- ·)
  zero1 := 0
  add1 := (· + ·)
  neg1 := (- ·)
  mul00 := (· * ·)
  mul01 := (· * ·)
  mul10 := fun x a => a * x
  mul11 := fun _ _ => 0
  add0_assoc := Int.add_assoc
  add0_comm := Int.add_comm
  zero0_add := Int.zero_add
  add0_left_neg := fun a => by show -a + a = 0; omega
  add1_assoc := Int.add_assoc
  add1_comm := Int.add_comm
  zero1_add := Int.zero_add
  add1_left_neg := fun a => by show -a + a = 0; omega
  mul00_assoc := Int.mul_assoc
  mul00_comm := Int.mul_comm
  one0_mul00 := Int.one_mul
  mul00_add := Int.mul_add
  mul01_assoc := Int.mul_assoc
  one0_mul01 := Int.one_mul
  mul01_add0 := Int.add_mul
  mul01_add1 := Int.mul_add
  mul10_eq := fun _ _ => rfl
  mul11_anticomm := fun _ _ => by show (0 : Int) = -0; rfl
  mul11_add_left := fun _ _ _ => by show (0 : Int) = 0 + 0; rfl
  mul11_add_right := fun _ _ _ => by show (0 : Int) = 0 + 0; rfl
  mul00_mul11 := fun a _ _ => by show a * 0 = 0; exact Int.mul_zero a
  mul10_mul11 := fun x _ z => by show 0 * z = 0 * x; rw [Int.zero_mul, Int.zero_mul]

theorem part6 : ∃ (R : SuperCommRing) (M : EvenSuperMat R (1 + 1) (1 + 1) 1 1),
      InBigCell M ∧
      ∀ (P : Mat0 R (1 + 1) 1) (Q : Mat0 R (1 + 1) 1),
        ¬ SuperFrameEquiv M (embedPair P Q) := by
  obtain ⟨M, hM⟩ := part5 (R := intSR) 1 1 1 1 ⟨(1 : Int), by show (1 : Int) ≠ 0; decide⟩
    (by decide)
  exact ⟨intSR, M, hM⟩

end OMA.S_mo_241628.Proof

namespace OMA.S_mo_241628.Proof
open OMA.S_mo_241628

variable {R : SuperCommRing}

/-! ## Part 1: the Schur complement criterion via `M = L · diag(S, Q) · U` -/

def neg1M {m n : Nat} (A : Mat1 R m n) : Mat1 R m n := fun i j => R.neg1 (A i j)

theorem addNeg1 {m n : Nat} (A : Mat1 R m n) : mat1Add R A (neg1M A) = mat1Zero R m n := by
  funext i j
  exact add1_neg R _

theorem negAdd1 {m n : Nat} (A : Mat1 R m n) : mat1Add R (neg1M A) A = mat1Zero R m n := by
  funext i j
  exact R.add1_left_neg _

def glUpper {k l : Nat} (Y : Mat1 R k l) : GLSuper R k l :=
  ⟨⟨mat0Id R k, Y, mat1Zero R l k, mat0Id R l⟩,
    ⟨mat0Id R k, neg1M Y, mat1Zero R l k, mat0Id R l⟩, by
    apply smat_ext
    · show mat0Add R (mat00Mul R (mat0Id R k) (mat0Id R k)) (mat11Mul R Y (mat1Zero R l k)) =
        mat0Id R k
      rw [Id00l, Z11r, add0Z]
    · show mat1Add R (mat01Mul R (mat0Id R k) (neg1M Y)) (mat10Mul R Y (mat0Id R l)) =
        mat1Zero R k l
      rw [Id01l, Id10r, negAdd1]
    · show mat1Add R (mat10Mul R (mat1Zero R l k) (mat0Id R k))
        (mat01Mul R (mat0Id R l) (mat1Zero R l k)) = mat1Zero R l k
      rw [Z10l, Id01l, add1Z]
    · show mat0Add R (mat11Mul R (mat1Zero R l k) (neg1M Y)) (mat00Mul R (mat0Id R l) (mat0Id R l)) =
        mat0Id R l
      rw [Z11l, Id00l, addZ0], by
    apply smat_ext
    · show mat0Add R (mat00Mul R (mat0Id R k) (mat0Id R k)) (mat11Mul R (neg1M Y) (mat1Zero R l k)) =
        mat0Id R k
      rw [Id00l, Z11r, add0Z]
    · show mat1Add R (mat01Mul R (mat0Id R k) Y) (mat10Mul R (neg1M Y) (mat0Id R l)) =
        mat1Zero R k l
      rw [Id01l, Id10r, addNeg1]
    · show mat1Add R (mat10Mul R (mat1Zero R l k) (mat0Id R k))
        (mat01Mul R (mat0Id R l) (mat1Zero R l k)) = mat1Zero R l k
      rw [Z10l, Id01l, add1Z]
    · show mat0Add R (mat11Mul R (mat1Zero R l k) Y) (mat00Mul R (mat0Id R l) (mat0Id R l)) =
        mat0Id R l
      rw [Z11l, Id00l, addZ0]⟩

def glLower {k l : Nat} (Z : Mat1 R l k) : GLSuper R k l :=
  ⟨⟨mat0Id R k, mat1Zero R k l, Z, mat0Id R l⟩,
    ⟨mat0Id R k, mat1Zero R k l, neg1M Z, mat0Id R l⟩, by
    apply smat_ext
    · show mat0Add R (mat00Mul R (mat0Id R k) (mat0Id R k))
        (mat11Mul R (mat1Zero R k l) (neg1M Z)) = mat0Id R k
      rw [Id00l, Z11l, add0Z]
    · show mat1Add R (mat01Mul R (mat0Id R k) (mat1Zero R k l))
        (mat10Mul R (mat1Zero R k l) (mat0Id R l)) = mat1Zero R k l
      rw [Id01l, Z10l, add1Z]
    · show mat1Add R (mat10Mul R Z (mat0Id R k)) (mat01Mul R (mat0Id R l) (neg1M Z)) =
        mat1Zero R l k
      rw [Id10r, Id01l, addNeg1]
    · show mat0Add R (mat11Mul R Z (mat1Zero R k l)) (mat00Mul R (mat0Id R l) (mat0Id R l)) =
        mat0Id R l
      rw [Z11r, Id00l, addZ0], by
    apply smat_ext
    · show mat0Add R (mat00Mul R (mat0Id R k) (mat0Id R k))
        (mat11Mul R (mat1Zero R k l) Z) = mat0Id R k
      rw [Id00l, Z11l, add0Z]
    · show mat1Add R (mat01Mul R (mat0Id R k) (mat1Zero R k l))
        (mat10Mul R (mat1Zero R k l) (mat0Id R l)) = mat1Zero R k l
      rw [Id01l, Z10l, add1Z]
    · show mat1Add R (mat10Mul R (neg1M Z) (mat0Id R k)) (mat01Mul R (mat0Id R l) Z) =
        mat1Zero R l k
      rw [Id10r, Id01l, negAdd1]
    · show mat0Add R (mat11Mul R (neg1M Z) (mat1Zero R k l)) (mat00Mul R (mat0Id R l) (mat0Id R l)) =
        mat0Id R l
      rw [Z11r, Id00l, addZ0]⟩

theorem part1 (k l : Nat) (M : EvenSuperMat R k l k l) (Dinv : GL0 R l) (hD : Dinv.mat = M.Q)
    (hS : ∃ Sinv : GL0 R k, Sinv.mat = mat0Add R M.P (mat0Neg R (mat11Mul R M.Xi
      (mat01Mul R Dinv.inv M.Theta)))) :
    ∃ g : GLSuper R k l, g.mat = M := by
  obtain ⟨Sinv, hSd⟩ := hS
  refine ⟨glMul (glMul (glUpper (mat10Mul R M.Xi Dinv.inv)) (glDiag Sinv Dinv))
    (glLower (mat01Mul R Dinv.inv M.Theta)), ?_⟩
  have hLD : smatMul (glUpper (mat10Mul R M.Xi Dinv.inv)).mat (glDiag Sinv Dinv).mat =
      ⟨Sinv.mat, M.Xi, mat1Zero R l k, M.Q⟩ := by
    apply smat_ext
    · show mat0Add R (mat00Mul R (mat0Id R k) Sinv.mat)
        (mat11Mul R (mat10Mul R M.Xi Dinv.inv) (mat1Zero R l k)) = Sinv.mat
      rw [Id00l, Z11r, add0Z]
    · show mat1Add R (mat01Mul R (mat0Id R k) (mat1Zero R k l))
        (mat10Mul R (mat10Mul R M.Xi Dinv.inv) Dinv.mat) = M.Xi
      rw [Z01r, addZ1, A100, Dinv.inv_mul, Id10r]
    · show mat1Add R (mat10Mul R (mat1Zero R l k) Sinv.mat)
        (mat01Mul R (mat0Id R l) (mat1Zero R l k)) = mat1Zero R l k
      rw [Z10l, Z01r, add1Z]
    · show mat0Add R (mat11Mul R (mat1Zero R l k) (mat1Zero R k l))
        (mat00Mul R (mat0Id R l) Dinv.mat) = M.Q
      rw [Z11l, Id00l, addZ0, hD]
  show smatMul (smatMul (glUpper (mat10Mul R M.Xi Dinv.inv)).mat (glDiag Sinv Dinv).mat)
    (glLower (mat01Mul R Dinv.inv M.Theta)).mat = M
  rw [hLD]
  apply smat_ext
  · show mat0Add R (mat00Mul R Sinv.mat (mat0Id R k))
      (mat11Mul R M.Xi (mat01Mul R Dinv.inv M.Theta)) = M.P
    rw [Id00r, hSd]
    funext i j
    show R.add0 (R.add0 (M.P i j) (R.neg0 _)) _ = M.P i j
    rw [R.add0_assoc, R.add0_left_neg, add0_zero]
  · show mat1Add R (mat01Mul R Sinv.mat (mat1Zero R k l)) (mat10Mul R M.Xi (mat0Id R l)) = M.Xi
    rw [Z01r, Id10r, addZ1]
  · show mat1Add R (mat10Mul R (mat1Zero R l k) (mat0Id R k))
      (mat01Mul R M.Q (mat01Mul R Dinv.inv M.Theta)) = M.Theta
    rw [Z10l, addZ1, ← A001, ← hD, Dinv.mul_inv, Id01l]
  · show mat0Add R (mat11Mul R (mat1Zero R l k) (mat1Zero R k l)) (mat00Mul R M.Q (mat0Id R l)) =
      M.Q
    rw [Z11l, Id00r, addZ0]

end OMA.S_mo_241628.Proof

open OMA.S_mo_241628.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_241628.main :=
  ⟨fun _ k l M Dinv hD hS => part1 k l M Dinv hD hS,
    fun _ k l p q M hM => part2 k l p q M hM,
    fun _ m n k l hz => part3 m n k l hz,
    fun _ k l p q X₁ X₂ Y₁ Y₂ => part4 k l p q X₁ X₂ Y₁ Y₂,
    fun _ k l p q hθ hpos => part5 k l p q hθ hpos,
    part6⟩
