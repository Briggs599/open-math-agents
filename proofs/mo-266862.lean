import OMAStatements.S_mo_266862

namespace OMA.S_mo_266862
open Classical (byContradiction)
open FGAb (inSupport zero tensor directSum)
theorem q1a {n : Nat} (C : TruncSpectrumCat n) (X : C.Obj) (h : C.conn 1 X) :
  ∀ k : Nat, C.conn (k + 1) (iterTensor C (k + 1) X)
 | 0 => h
 | k + 1 => by
  have ih := q1a C X h k
  show C.conn (k + 1 + 1) (C.tensor (iterTensor C (k + 1) X) X)
  exact C.conn_tensor (k + 1) 1 _ _ ih h
theorem q34 {n : Nat} (C : TruncSpectrumCat n) (X : C.Obj) (h : C.conn 1 X) :
  C.IsZero (iterTensor C (n + 1) X) :=
 C.trunc_vanish _ (q1a C X h n)
theorem q33 {n : Nat} (C : TruncSpectrumCat n) (I : C.Obj → Prop)
  (hI : IsThickTensorIdeal C I) (hR : IsRadical C I) :
  (∀ X, C.conn 1 X → I X) ∧ (∀ X, I X ↔ I (C.EM (C.pi0 X))) := by
 have hconn : ∀ X, C.conn 1 X → I X := fun X h =>
  hR X (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (hI.1 _ (q34 C X h))
 refine ⟨hconn, fun X => ?_⟩
 obtain ⟨Y, hY, hseq⟩ := C.postnikov_zero X
 constructor
 ·intro hX
  exact hI.2.2.2.1 Y X _ hseq (hconn Y hY) hX
 ·intro hE
  exact hI.2.2.1 Y X _ hseq (hconn Y hY) hE
theorem q4 (A : FGAb) (h : FGAb.IsZero A) (q : SpecZ) :
  ¬ inSupport A q := by
 cases q with
 | zero =>
  intro hs
  show False
  have : 0 < A.rank := hs
  rw [h.1] at this
  exact Nat.lt_irrefl 0 this
 | prime p hp =>
  intro hs
  rcases hs with hs | ⟨m, hm, hdvd⟩
  ·rw [h.1] at hs
   exact Nat.lt_irrefl 0 hs
  ·rw [h.2 m hm] at hdvd
   have := Nat.le_of_dvd Nat.one_pos hdvd
   have := hp.1
   omega
theorem q10 {n : Nat} (C : TruncSpectrumCat n) (q : SpecZ) :
  IsPrimeThickTensorIdeal C (primeIdeal C q) := by
 refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
 ·intro X hX
  exact q4 _ (C.isZero_pi0 X hX) q
 ·intro X Y hXY hY hX
  exact hY (C.pi0_retract X Y q hXY hX)
 ·intro X Y Z hs hX hZ hY
  rcases C.pi0_cofiber_ext X Y Z q hs hY with h | h
  ·exact hX h
  ·exact hZ h
 ·intro X Y Z hs _ hY hZ
  exact hY (C.pi0_cofiber_surj X Y Z q hs hZ)
 ·intro X Y hX hXY
  exact hX ((C.pi0_tensor X Y q).mp hXY).1
 ·intro X Y hY hXY
  exact hY ((C.pi0_tensor X Y q).mp hXY).2
 ·intro h
  apply h
  rw [C.unit_pi0]
  cases q with
  | zero => exact Nat.one_pos
  | prime p hp => exact Or.inl Nat.one_pos
 ·intro X Y h
  apply byContradiction
  intro hn
  have h1 : inSupport (C.pi0 X) q := byContradiction fun hx => hn (Or.inl hx)
  have h2 : inSupport (C.pi0 Y) q := byContradiction fun hy => hn (Or.inr hy)
  exact h ((C.pi0_tensor X Y q).mpr ⟨h1, h2⟩)
def q5a (p : Nat) (hp : 0 < p) : FGAb := ⟨0, [p], fun m hm => by
 cases hm with
 | head => exact hp
 | tail _ h => cases h⟩
theorem q1d (p : Nat) (hp : 0 < p) (q : SpecZ) :
  inSupport (q5a p hp) q ↔
   (match q with
   | SpecZ.zero => False
   | SpecZ.prime r _ => r ∣ p) := by
 cases q with
 | zero =>
  show 0 < 0 ↔ False
  exact ⟨fun h => Nat.lt_irrefl 0 h, fun h => h.elim⟩
 | prime r hr =>
  show (0 < 0 ∨ ∃ m ∈ [p], r ∣ m) ↔ r ∣ p
  constructor
  ·intro h
   rcases h with h | ⟨m, hm, hd⟩
   ·exact (Nat.lt_irrefl 0 h).elim
   ·cases hm with
    | head => exact hd
    | tail _ h => cases h
  ·intro h
   exact Or.inr ⟨p, List.Mem.head _, h⟩
theorem q15 {r p : Nat} (hr : IsPrime r) (hp : IsPrime p) (h : r ∣ p) : r = p := by
 rcases hp.2 r h with h1 | h1
 ·have := hr.1
  omega
 ·exact h1
theorem q50 {n : Nat} (C : TruncSpectrumCat n) (p : Nat) (hp : IsPrime p) (q : SpecZ) :
  primeIdeal C q (C.EM (q5a p (Nat.lt_of_lt_of_le (by decide) hp.1))) ↔
   q ≠ SpecZ.prime p hp := by
 unfold primeIdeal
 rw [C.pi0_EM, q1d]
 cases q with
 | zero =>
  exact ⟨fun _ h => SpecZ.noConfusion h, fun _ h => h⟩
 | prime r hr =>
  show ¬ r ∣ p ↔ SpecZ.prime r hr ≠ SpecZ.prime p hp
  constructor
  ·intro h he
   cases he
   exact h (Nat.dvd_refl _)
  ·intro h hd
   have e := q15 hr hp hd
   subst e
   exact h rfl
theorem q58 {n : Nat} (C : TruncSpectrumCat n) (q₁ q₂ : SpecZ)
  (h : ∀ X, primeIdeal C q₁ X ↔ primeIdeal C q₂ X) : q₁ = q₂ := by
 cases q₁ with
 | zero =>
  cases q₂ with
  | zero => rfl
  | prime p hp =>
   exfalso
   have h1 := (q50 C p hp SpecZ.zero).mpr (fun e => SpecZ.noConfusion e)
   exact ((q50 C p hp (SpecZ.prime p hp)).mp ((h _).mp h1)) rfl
 | prime p hp =>
  cases q₂ with
  | zero =>
   exfalso
   have h1 := (q50 C p hp SpecZ.zero).mpr (fun e => SpecZ.noConfusion e)
   exact ((q50 C p hp (SpecZ.prime p hp)).mp ((h _).mpr h1)) rfl
  | prime r hr =>
   apply byContradiction
   intro hne
   have h1 := (q50 C p hp (SpecZ.prime r hr)).mpr (fun e => hne e.symm)
   exact ((q50 C p hp (SpecZ.prime p hp)).mp ((h _).mpr h1)) rfl
theorem q4f {n : Nat} (C : TruncSpectrumCat n) (q₁ q₂ : SpecZ) :
  (∀ X, primeIdeal C q₁ X → primeIdeal C q₂ X) ↔ SpecZ.specializes q₂ q₁ := by
 constructor
 ·intro h
  cases q₂ with
  | zero => exact Or.inr rfl
  | prime p hp =>
   apply byContradiction
   intro hne
   have hne' : q₁ ≠ SpecZ.prime p hp := fun e => hne (Or.inl e.symm)
   have h1 := (q50 C p hp q₁).mpr hne'
   exact ((q50 C p hp (SpecZ.prime p hp)).mp (h _ h1)) rfl
 ·intro hs X hX
  rcases hs with e | e
  ·rw [e]
   exact hX
  ·rw [e]
   intro h0
   apply hX
   cases q₁ with
   | zero => exact h0
   | prime p hp => exact Or.inl h0
theorem q0 (A : FGAb) : FGAb.IsZero (tensor A zero) := by
 constructor
 ·show A.rank * 0 = 0
  exact Nat.mul_zero _
 ·intro m hm
  exfalso
  have e : (tensor A zero).tors = [] := by
   show (List.replicate A.rank ([] : List Nat)).flatten ++
    (List.replicate 0 A.tors).flatten ++
    (A.tors.flatMap fun a => ([] : List Nat).map fun b => Nat.gcd a b) = []
   have e1 : ∀ r : Nat, (List.replicate r ([] : List Nat)).flatten = [] := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]
   have e3 : ∀ l : List Nat, (l.flatMap fun a => ([] : List Nat).map fun b => Nat.gcd a b) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
   rw [e1, e3]
   rfl
  rw [e] at hm
  cases hm
theorem q1 (A B : FGAb) (hA : FGAb.IsZero A) (hB : FGAb.IsZero B) :
  FGAb.IsZero (directSum A B) := by
 constructor
 ·show A.rank + B.rank = 0
  rw [hA.1, hB.1]
 ·intro m hm
  rcases List.mem_append.mp hm with h | h
  ·exact hA.2 m h
  ·exact hB.2 m h
theorem qa (f : Int → FGAb) :
  ∀ (l : List Int) (acc : FGAb), (∀ i, i ∈ l → FGAb.IsZero (f i)) → FGAb.IsZero acc →
   FGAb.IsZero (l.foldl (fun acc i => directSum acc (f i)) acc)
 | [], acc, _, h => h
 | i :: l, acc, hf, h =>
  qa f l _ (fun j hj => hf j (List.Mem.tail _ hj))
   (q1 _ _ h (hf i (List.Mem.head _)))
theorem q6 (f : Int → FGAb) :
  ∀ (l : List Int) (acc : FGAb),
   acc.rank ≤ (l.foldl (fun acc i => directSum acc (f i)) acc).rank
 | [], _ => Nat.le_refl _
 | i :: l, acc => by
  have := q6 f l (directSum acc (f i))
  have h2 : acc.rank ≤ (directSum acc (f i)).rank := Nat.le_add_right _ _
  exact Nat.le_trans h2 this
theorem q5 (f : Int → FGAb) :
  ∀ (l : List Int) (acc : FGAb) (j : Int), j ∈ l →
   (f j).rank ≤ (l.foldl (fun acc i => directSum acc (f i)) acc).rank
 | [], _, _, h => by cases h
 | i :: l, acc, j, h => by
  rcases List.mem_cons.mp h with e | h'
  ·subst e
   have := q6 f l (directSum acc (f j))
   have h2 : (f j).rank ≤ (directSum acc (f j)).rank := Nat.le_add_left _ _
   exact Nat.le_trans h2 this
  ·exact q5 f l _ j h'
theorem q16 (n : Nat) (j : Int) (h1 : -(n : Int) ≤ j) (h2 : j ≤ (n : Int)) :
  j ∈ finRangeInt n := by
 unfold finRangeInt
 rw [List.mem_map]
 refine ⟨(j + n).toNat, ?_, ?_⟩
 ·rw [List.mem_range]
  omega
 ·omega
theorem q27 (n : Nat) (i : Int) (h : i ∈ finRangeInt n) : i ≤ (n : Int) := by
 unfold finRangeInt at h
 rw [List.mem_map] at h
 obtain ⟨j, hj, e⟩ := h
 rw [List.mem_range] at hj
 omega
theorem q54 (n : Nat) (A B : NonConnObj) (k : Int) (hk : -(n : Int) ≤ k ∧ k ≤ (n : Int)) :
  tensorNC n A B k = ((finRangeInt n).filter fun i => -(n : Int) ≤ k - i ∧ k - i ≤ (n : Int)).foldl
    (fun acc i => directSum acc (tensor (A i) (B (k - i)))) zero := by
 unfold tensorNC
 rw [if_pos hk]
theorem q12 (n : Nat) (k j : Int) (h1 : -(n : Int) ≤ j) (h2 : j ≤ (n : Int))
  (h3 : -(n : Int) ≤ k - j) (h4 : k - j ≤ (n : Int)) :
  j ∈ (finRangeInt n).filter fun i => -(n : Int) ≤ k - i ∧ k - i ≤ (n : Int) := by
 rw [List.mem_filter]
 exact ⟨q16 n j h1 h2, decide_eq_true ⟨h3, h4⟩⟩
theorem q46 (n : Nat) (hn : 1 ≤ n) :
  let X := shiftNC n FGAb.int
  let Z := shiftNC (-(n : Int)) FGAb.int
  FGAb.IsZero ((tensorNC n (tensorNC n X X) Z) (n : Int)) ∧
  ¬ FGAb.IsZero ((tensorNC n X (tensorNC n X Z)) (n : Int)) := by
 intro X Z
 constructor
 ·rw [q54 n _ _ (n : Int) ⟨by omega, by omega⟩]
  apply qa
  ·intro i hi
   rw [List.mem_filter] at hi
   have hle := q27 n i hi.1
   have hZ : Z ((n : Int) - i) = zero := by
    show (if (n : Int) - i = -(n : Int) then FGAb.int else zero) = zero
    rw [if_neg (by omega)]
   rw [hZ]
   exact q0 _
  ·exact ⟨rfl, fun m hm => by cases hm⟩
 ·intro h
  have hXn : X (n : Int) = FGAb.int := by
   show (if (n : Int) = (n : Int) then FGAb.int else zero) = FGAb.int
   rw [if_pos rfl]
  have hZn : Z (0 - (n : Int)) = FGAb.int := by
   show (if (0 : Int) - (n : Int) = -(n : Int) then FGAb.int else zero) = FGAb.int
   rw [if_pos (by omega)]
  have hin : 1 ≤ (tensorNC n X Z ((n : Int) - (n : Int))).rank := by
   rw [q54 n _ _ ((n : Int) - (n : Int)) ⟨by omega, by omega⟩]
   have := q5 (fun i => tensor (X i) (Z ((n : Int) - (n : Int) - i)))
    _ zero (n : Int)
    (q12 n ((n : Int) - (n : Int)) (n : Int) (by omega) (by omega) (by omega)
     (by omega))
   have e : (tensor (X (n : Int)) (Z ((n : Int) - (n : Int) - (n : Int)))).rank = 1 := by
    have e0 : (n : Int) - (n : Int) - (n : Int) = 0 - (n : Int) := by omega
    rw [e0, hXn, hZn]
    rfl
   rw [e] at this
   exact this
  have hout := q5
   (fun i => tensor (X i) (tensorNC n X Z ((n : Int) - i)))
   _ zero (n : Int)
   (q12 n (n : Int) (n : Int) (by omega) (by omega) (by omega) (by omega))
  have e : (tensor (X (n : Int)) (tensorNC n X Z ((n : Int) - (n : Int)))).rank
    = (tensorNC n X Z ((n : Int) - (n : Int))).rank := by
   rw [hXn]
   show 1 * _ = _
   exact Nat.one_mul _
  rw [e] at hout
  rw [q54 n _ _ (n : Int) ⟨by omega, by omega⟩] at h
  have h0 := h.1
  omega
theorem q25 (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
 rw [A.add_comm]
 exact A.zero_add x
theorem q31 (A : AbGrp) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
 rw [A.add_comm]
 exact A.neg_add_cancel x
theorem q3b (A : AbGrp) {a x y : A.Carrier} (h : A.add a x = A.add a y) : x = y := by
 have h2 := congrArg (A.add (A.neg a)) h
 rw [← A.add_assoc, ← A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h2
 exact h2
theorem q29 {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
  f.toFun (A.neg x) = B.neg (f.toFun x) := by
 apply q3b B (a := f.toFun x)
 rw [← f.map_add, q31, q31, f.map_zero]
def q61 (T A : AbGrp) : Prop := ∃ h : AbHom A T, ∃ x, h.toFun x ≠ T.zero
theorem q3a {T A B C : AbGrp} (hex : AbGrp.IsExactSeq A B C) :
  q61 T C → q61 T B := by
 obtain ⟨_, g, _, gsurj, _⟩ := hex
 rintro ⟨h, c, hc⟩
 obtain ⟨b, hb⟩ := gsurj c
 refine ⟨⟨fun b => h.toFun (g.toFun b), by rw [g.map_zero, h.map_zero],
  fun x y => by rw [g.map_add, h.map_add]⟩, b, ?_⟩
 show h.toFun (g.toFun b) ≠ T.zero
 rw [hb]
 exact hc
theorem q4d {T A B C : AbGrp} (hex : AbGrp.IsExactSeq A B C) :
  q61 T B → q61 T A ∨ q61 T C := by
 obtain ⟨f, g, _, gsurj, gex⟩ := hex
 rintro ⟨h, b0, hb0⟩
 by_cases hA : ∃ a, h.toFun (f.toFun a) ≠ T.zero
 ·obtain ⟨a, ha⟩ := hA
  left
  exact ⟨⟨fun a => h.toFun (f.toFun a), by rw [f.map_zero, h.map_zero],
   fun x y => by rw [f.map_add, h.map_add]⟩, a, ha⟩
 ·right
  have hk : ∀ a, h.toFun (f.toFun a) = T.zero := fun a =>
   byContradiction fun hn => hA ⟨a, hn⟩
  have key : ∀ b1 b2, g.toFun b1 = g.toFun b2 → h.toFun b1 = h.toFun b2 := by
   intro b1 b2 e
   have h0 : g.toFun (B.add b1 (B.neg b2)) = C.zero := by
    rw [g.map_add, q29, e, q31]
   obtain ⟨a, ha⟩ := (gex _).mp h0
   have e2 : b1 = B.add (f.toFun a) b2 := by
    rw [ha, B.add_assoc, B.neg_add_cancel, q25]
   rw [e2, h.map_add, hk, T.zero_add]
  have hs : ∀ c, g.toFun (Classical.choose (gsurj c)) = c := fun c =>
   Classical.choose_spec (gsurj c)
  refine ⟨⟨fun c => h.toFun (Classical.choose (gsurj c)), ?_, ?_⟩, g.toFun b0, ?_⟩
  ·rw [key _ B.zero (by rw [hs, g.map_zero]), h.map_zero]
  ·intro x y
   rw [← h.map_add]
   apply key
   rw [hs, g.map_add, hs, hs]
  ·show h.toFun (Classical.choose (gsurj (g.toFun b0))) ≠ T.zero
   rw [key _ b0 (hs _)]
   exact hb0
theorem q17 {T A B : AbGrp} (hr : AbGrp.IsRetract A B) :
  q61 T A → q61 T B := by
 obtain ⟨i, r, hir⟩ := hr
 rintro ⟨h, x, hx⟩
 refine ⟨⟨fun b => h.toFun (r.toFun b), by rw [r.map_zero, h.map_zero],
  fun x y => by rw [r.map_add, h.map_add]⟩, i.toFun x, ?_⟩
 show h.toFun (r.toFun (i.toFun x)) ≠ T.zero
 rw [hir]
 exact hx
abbrev q5c : AbGrp where
 Carrier := Int
 zero := 0
 add := fun x y => x + y
 neg := fun x => -x
 add_assoc := Int.add_assoc
 add_comm := Int.add_comm
 zero_add := Int.zero_add
 neg_add_cancel := Int.add_left_neg
def q52 (A : AbGrp) : Nat → A.Carrier → A.Carrier
 | 0, _ => A.zero
 | k + 1, x => A.add (q52 A k x) x
theorem q2a {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
  ∀ k, f.toFun (q52 A k x) = q52 B k (f.toFun x)
 | 0 => f.map_zero
 | k + 1 => by
  show f.toFun (A.add (q52 A k x) x) = B.add (q52 B k (f.toFun x)) (f.toFun x)
  rw [f.map_add, q2a f x k]
theorem q40 (v : Int) : ∀ k : Nat, q52 q5c k v = (k : Int) * v
 | 0 => by
  show (0 : Int) = ((0 : Nat) : Int) * v
  rw [Int.ofNat_zero, Int.zero_mul]
 | k + 1 => by
  show q5c.add (q52 q5c k v) v = ((k + 1 : Nat) : Int) * v
  rw [q40 v k]
  show (k : Int) * v + v = ((k + 1 : Nat) : Int) * v
  have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [e, Int.add_mul, Int.one_mul]
theorem q2f (p : Nat) (hp : 0 < p) (v : (cyclicMod p hp).Carrier) :
  ∀ k : Nat, (q52 (cyclicMod p hp) k v).val = (k * v.val) % p
 | 0 => by
  show 0 = (0 * v.val) % p
  rw [Nat.zero_mul, Nat.zero_mod]
 | k + 1 => by
  show ((q52 (cyclicMod p hp) k v).val + v.val) % p = ((k + 1) * v.val) % p
  rw [q2f p hp v k, Nat.mod_add_mod, Nat.succ_mul]
theorem q28 (A : FGAb) (x : A.toAbGrp.Carrier) :
  ∀ k : Nat, ∀ j, (q52 A.toAbGrp k x).1 j = (k : Int) * x.1 j
 | 0, j => by
  show (0 : Int) = ((0 : Nat) : Int) * x.1 j
  rw [Int.ofNat_zero, Int.zero_mul]
 | k + 1, j => by
  show (q52 A.toAbGrp k x).1 j + x.1 j = ((k + 1 : Nat) : Int) * x.1 j
  rw [q28 A x k j]
  have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
  rw [e, Int.add_mul, Int.one_mul]
theorem q2d (A : FGAb) (x : A.toAbGrp.Carrier) :
  ∀ k : Nat, ∀ i, ((q52 A.toAbGrp k x).2 i).val = (k * (x.2 i).val) % A.tors[i]
 | 0, i => by
  show 0 = (0 * (x.2 i).val) % A.tors[i]
  rw [Nat.zero_mul, Nat.zero_mod]
 | k + 1, i => by
  show (((q52 A.toAbGrp k x).2 i).val + (x.2 i).val) % A.tors[i]
   = ((k + 1) * (x.2 i).val) % A.tors[i]
  rw [q2d A x k i, Nat.mod_add_mod, Nat.succ_mul]
def q51 : List Nat → Nat
 | [] => 1
 | m :: l => m * q51 l
theorem q22 : ∀ (l : List Nat), (∀ m, m ∈ l → 0 < m) → 0 < q51 l
 | [], _ => Nat.one_pos
 | m :: l, h => Nat.mul_pos (h m (List.Mem.head _))
   (q22 l fun k hk => h k (List.Mem.tail _ hk))
theorem q20 : ∀ (l : List Nat) (m : Nat), m ∈ l → m ∣ q51 l
 | [], _, h => by cases h
 | a :: l, m, h => by
  rcases List.mem_cons.mp h with e | h'
  ·subst e
   exact Nat.dvd_mul_right _ _
  ·exact Nat.dvd_trans (q20 l m h') (Nat.dvd_mul_left _ _)
theorem q2 {p a : Nat} (hp : IsPrime p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
 rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with e | e
 ·exact e
 ·exfalso
  apply h
  have := Nat.gcd_dvd_right p a
  rw [e] at this
  exact this
theorem q8 {p : Nat} (hp : IsPrime p) :
  ∀ l : List Nat, p ∣ q51 l → ∃ m, m ∈ l ∧ p ∣ m
 | [], h => by
  exfalso
  have := Nat.le_of_dvd Nat.one_pos h
  have := hp.1
  omega
 | m :: l, h => by
  by_cases hm : p ∣ m
  ·exact ⟨m, List.Mem.head _, hm⟩
  ·have h2 := Nat.Coprime.dvd_of_dvd_mul_left (q2 hp hm) h
   obtain ⟨k, hk, hpk⟩ := q8 hp l h2
   exact ⟨k, List.Mem.tail _ hk, hpk⟩
theorem q30 (A : FGAb) (h0 : A.rank = 0) (x : A.toAbGrp.Carrier) :
  q52 A.toAbGrp (q51 A.tors) x = A.toAbGrp.zero := by
 apply Prod.ext
 ·funext j
  exact absurd j.isLt (by omega)
 ·funext i
  apply Fin.ext
  rw [q2d]
  show (q51 A.tors * (x.2 i).val) % A.tors[i] = 0
  apply Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_trans (q20 A.tors _ (List.getElem_mem i.isLt)) (Nat.dvd_mul_right _ _)
theorem q21 (A : FGAb) : 0 < A.rank ↔ q61 q5c A.toAbGrp := by
 constructor
 ·intro hr
  refine ⟨⟨fun x => x.1 ⟨0, hr⟩, rfl, fun x y => rfl⟩,
   (fun _ => 1, fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩), ?_⟩
  show (1 : Int) ≠ 0
  decide
 ·rintro ⟨h, x, hx⟩
  apply byContradiction
  intro hr
  have h0 : A.rank = 0 := by omega
  have e := congrArg h.toFun (q30 A h0 x)
  rw [q2a, h.map_zero] at e
  have e' : ((q51 A.tors : Nat) : Int) * (h.toFun x : Int) = 0 :=
   (q40 (h.toFun x) (q51 A.tors)).symm.trans e
  rcases Int.mul_eq_zero.mp e' with e1 | e1
  ·have := q22 A.tors A.tors_pos
   omega
  ·exact hx e1
theorem q1f (A : FGAb) (p : Nat) (hp : IsPrime p) :
  (0 < A.rank ∨ ∃ m ∈ A.tors, p ∣ m) ↔
   (q61 q5c A.toAbGrp ∨
    q61 (cyclicMod p (Nat.lt_of_lt_of_le (by decide) hp.1)) A.toAbGrp) := by
 have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
 constructor
 ·intro h
  rcases h with h | ⟨m, hm, hpm⟩
  ·exact Or.inl ((q21 A).mp h)
  ·right
   obtain ⟨i, hi, hmi⟩ := List.mem_iff_getElem.mp hm
   let ii : Fin A.tors.length := ⟨i, hi⟩
   have hdvd : p ∣ A.tors[ii] := by
    show p ∣ A.tors[i]
    rw [hmi]
    exact hpm
   refine ⟨⟨fun x => ⟨(x.2 ii).val % p, Nat.mod_lt _ hp0⟩, ?_, ?_⟩,
    (fun _ => 0, fun j => ⟨1 % A.tors[j], Nat.mod_lt _ (A.tors_pos _ (List.getElem_mem j.isLt))⟩), ?_⟩
   ·apply Fin.ext
    show 0 % p = 0
    exact Nat.zero_mod p
   ·intro x y
    apply Fin.ext
    show (((x.2 ii).val + (y.2 ii).val) % A.tors[ii]) % p
     = ((x.2 ii).val % p + (y.2 ii).val % p) % p
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
   ·intro e
    have e2 := congrArg Fin.val e
    have e3 : (1 % A.tors[ii]) % p = 0 := e2
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_eq_of_lt (by have := hp.1; omega)] at e3
    exact Nat.one_ne_zero e3
 ·intro h
  rcases h with h | ⟨h, x, hx⟩
  ·exact Or.inl ((q21 A).mpr h)
  ·apply byContradiction
   intro hn
   have hr : A.rank = 0 := byContradiction fun hr => hn (Or.inl (by omega))
   have e := congrArg h.toFun (q30 A hr x)
   rw [q2a, h.map_zero] at e
   have e2 := congrArg Fin.val e
   rw [q2f] at e2
   have e3 : p ∣ q51 A.tors * (h.toFun x).val := Nat.dvd_of_mod_eq_zero e2
   by_cases hpd : p ∣ q51 A.tors
   ·obtain ⟨m, hm, hpm⟩ := q8 hp A.tors hpd
    exact hn (Or.inr ⟨m, hm, hpm⟩)
   ·have e4 := Nat.Coprime.dvd_of_dvd_mul_left (q2 hp hpd) e3
    have e5 : (h.toFun x).val = 0 := by
     have := (h.toFun x).isLt
     rcases e4 with ⟨c, hc⟩
     cases c with
     | zero => rw [hc, Nat.mul_zero]
     | succ c =>
      exfalso
      rw [Nat.mul_succ] at hc
      omega
    exact hx (Fin.ext e5)
def q5f (A : FGAb) : Prop := ∀ q, ¬ inSupport A q
theorem q36 : q5f zero := q4 _ ⟨rfl, fun m hm => by cases hm⟩
theorem qc (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
 by_cases h : IsPrime m
 ·exact ⟨m, h, Nat.dvd_refl m⟩
 ·have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
   apply byContradiction
   intro hn
   apply h
   refine ⟨hm, fun d hd => ?_⟩
   apply byContradiction
   intro hd2
   exact hn ⟨d, hd, fun e => hd2 (Or.inl e), fun e => hd2 (Or.inr e)⟩
  obtain ⟨d, hd, hd1, hdm⟩ := hex
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hdle : d ≤ m := Nat.le_of_dvd (by omega) hd
  obtain ⟨p, hp, hpd⟩ := qc d (by omega)
  exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
termination_by m
decreasing_by omega
theorem q1c (A : FGAb) (h : q5f A) : FGAb.IsZero A := by
 constructor
 ·have h0 := h SpecZ.zero
  have : ¬ 0 < A.rank := h0
  omega
 ·intro m hm
  have hpos := A.tors_pos m hm
  apply byContradiction
  intro hne
  obtain ⟨p, hp, hpm⟩ := qc m (by omega)
  exact h (SpecZ.prime p hp) (Or.inr ⟨m, hm, hpm⟩)
theorem q1b (A B : FGAb) (q : SpecZ) :
  inSupport (directSum A B) q ↔ inSupport A q ∨ inSupport B q := by
 cases q with
 | zero =>
  show 0 < A.rank + B.rank ↔ 0 < A.rank ∨ 0 < B.rank
  omega
 | prime p hp =>
  show (0 < A.rank + B.rank ∨ ∃ m ∈ A.tors ++ B.tors, p ∣ m) ↔
   (0 < A.rank ∨ ∃ m ∈ A.tors, p ∣ m) ∨ (0 < B.rank ∨ ∃ m ∈ B.tors, p ∣ m)
  constructor
  ·rintro (h | ⟨m, hm, hpm⟩)
   ·by_cases hA : 0 < A.rank
    ·exact Or.inl (Or.inl hA)
    ·exact Or.inr (Or.inl (by omega))
   ·rcases List.mem_append.mp hm with h | h
    ·exact Or.inl (Or.inr ⟨m, h, hpm⟩)
    ·exact Or.inr (Or.inr ⟨m, h, hpm⟩)
  ·rintro ((h | ⟨m, hm, hpm⟩) | (h | ⟨m, hm, hpm⟩))
   ·exact Or.inl (by omega)
   ·exact Or.inr ⟨m, List.mem_append.mpr (Or.inl hm), hpm⟩
   ·exact Or.inl (by omega)
   ·exact Or.inr ⟨m, List.mem_append.mpr (Or.inr hm), hpm⟩
theorem q3 (A B : FGAb) (m : Nat) :
  m ∈ (tensor A B).tors ↔
   (A.rank ≠ 0 ∧ m ∈ B.tors) ∨ (B.rank ≠ 0 ∧ m ∈ A.tors) ∨
    ∃ a, a ∈ A.tors ∧ ∃ b, b ∈ B.tors ∧ m = Nat.gcd a b := by
 show m ∈ (List.replicate A.rank B.tors).flatten ++ (List.replicate B.rank A.tors).flatten ++
   (A.tors.flatMap fun a => B.tors.map fun b => Nat.gcd a b) ↔ _
 rw [List.mem_append, List.mem_append, List.mem_flatten, List.mem_flatten, List.mem_flatMap]
 constructor
 ·rintro ((⟨l, hl, hml⟩ | ⟨l, hl, hml⟩) | ⟨a, ha, hm⟩)
  ·rw [List.mem_replicate] at hl
   obtain ⟨h1, h2⟩ := hl
   subst h2
   exact Or.inl ⟨h1, hml⟩
  ·rw [List.mem_replicate] at hl
   obtain ⟨h1, h2⟩ := hl
   subst h2
   exact Or.inr (Or.inl ⟨h1, hml⟩)
  ·rw [List.mem_map] at hm
   obtain ⟨b, hb, e⟩ := hm
   exact Or.inr (Or.inr ⟨a, ha, b, hb, e.symm⟩)
 ·rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, ha, b, hb, e⟩)
  ·exact Or.inl (Or.inl ⟨B.tors, List.mem_replicate.mpr ⟨h1, rfl⟩, h2⟩)
  ·exact Or.inl (Or.inr ⟨A.tors, List.mem_replicate.mpr ⟨h1, rfl⟩, h2⟩)
  ·exact Or.inr ⟨a, ha, List.mem_map.mpr ⟨b, hb, e.symm⟩⟩
theorem qd (A B : FGAb) (q : SpecZ) :
  inSupport (tensor A B) q ↔ inSupport A q ∧ inSupport B q := by
 have hr : (tensor A B).rank = A.rank * B.rank := rfl
 have hpos : 0 < A.rank * B.rank ↔ 0 < A.rank ∧ 0 < B.rank := by
  constructor
  ·intro h
   constructor
   ·apply byContradiction
    intro h1
    have : A.rank = 0 := by omega
    rw [this, Nat.zero_mul] at h
    exact Nat.lt_irrefl 0 h
   ·apply byContradiction
    intro h1
    have : B.rank = 0 := by omega
    rw [this, Nat.mul_zero] at h
    exact Nat.lt_irrefl 0 h
  ·intro ⟨h1, h2⟩
   exact Nat.mul_pos h1 h2
 cases q with
 | zero =>
  show 0 < (tensor A B).rank ↔ 0 < A.rank ∧ 0 < B.rank
  rw [hr]
  exact hpos
 | prime p hp =>
  show (0 < (tensor A B).rank ∨ ∃ m ∈ (tensor A B).tors, p ∣ m) ↔
   (0 < A.rank ∨ ∃ m ∈ A.tors, p ∣ m) ∧ (0 < B.rank ∨ ∃ m ∈ B.tors, p ∣ m)
  rw [hr, hpos]
  constructor
  ·rintro (⟨h1, h2⟩ | ⟨m, hm, hpm⟩)
   ·exact ⟨Or.inl h1, Or.inl h2⟩
   ·rcases (q3 A B m).mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, ha, b, hb, e⟩
    ·exact ⟨Or.inl (by omega), Or.inr ⟨m, h2, hpm⟩⟩
    ·exact ⟨Or.inr ⟨m, h2, hpm⟩, Or.inl (by omega)⟩
    ·subst e
     have := Nat.dvd_gcd_iff.mp hpm
     exact ⟨Or.inr ⟨a, ha, this.1⟩, Or.inr ⟨b, hb, this.2⟩⟩
  ·rintro ⟨h1 | ⟨a, ha, hpa⟩, h2 | ⟨b, hb, hpb⟩⟩
   ·exact Or.inl ⟨h1, h2⟩
   ·exact Or.inr ⟨b, (q3 A B b).mpr (Or.inl ⟨by omega, hb⟩), hpb⟩
   ·exact Or.inr ⟨a, (q3 A B a).mpr (Or.inr (Or.inl ⟨by omega, ha⟩)), hpa⟩
   ·exact Or.inr ⟨Nat.gcd a b, (q3 A B _).mpr
     (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)), Nat.dvd_gcd_iff.mpr ⟨hpa, hpb⟩⟩
theorem q1e (A : FGAb) (q : SpecZ) :
  inSupport A q ↔
   (q61 q5c A.toAbGrp ∨
    match q with
    | SpecZ.zero => False
    | SpecZ.prime p hp => q61 (cyclicMod p (Nat.lt_of_lt_of_le (by decide) hp.1)) A.toAbGrp) := by
 cases q with
 | zero =>
  show 0 < A.rank ↔ q61 q5c A.toAbGrp ∨ False
  rw [q21]
  exact ⟨Or.inl, fun h => h.elim id False.elim⟩
 | prime p hp => exact q1f A p hp
theorem q14 {A B C : FGAb} (hex : AbGrp.IsExactSeq A.toAbGrp B.toAbGrp C.toAbGrp)
  (q : SpecZ) :
  (inSupport C q → inSupport B q) ∧
   (inSupport B q → inSupport A q ∨ inSupport C q) := by
 rw [q1e A q, q1e B q, q1e C q]
 cases q with
 | zero =>
  constructor
  ·rintro (h | h)
   ·exact Or.inl (q3a hex h)
   ·exact h.elim
  ·rintro (h | h)
   ·rcases q4d hex h with h' | h'
    ·exact Or.inl (Or.inl h')
    ·exact Or.inr (Or.inl h')
   ·exact h.elim
 | prime p hp =>
  constructor
  ·rintro (h | h)
   ·exact Or.inl (q3a hex h)
   ·exact Or.inr (q3a hex h)
  ·rintro (h | h)
   ·rcases q4d hex h with h' | h'
    ·exact Or.inl (Or.inl h')
    ·exact Or.inr (Or.inl h')
   ·rcases q4d hex h with h' | h'
    ·exact Or.inl (Or.inr h')
    ·exact Or.inr (Or.inr h')
theorem qb {A B : FGAb} (hr : AbGrp.IsRetract A.toAbGrp B.toAbGrp) (q : SpecZ) :
  inSupport A q → inSupport B q := by
 rw [q1e A q, q1e B q]
 cases q with
 | zero =>
  rintro (h | h)
  ·exact Or.inl (q17 hr h)
  ·exact h.elim
 | prime p hp =>
  rintro (h | h)
  ·exact Or.inl (q17 hr h)
  ·exact Or.inr (q17 hr h)
def q53 (A : FGAb) : Nat → FGAb := fun i => if i = 0 then A else zero
def q56 (X Y : Nat → FGAb) : Nat → FGAb :=
 fun i => if i = 0 then tensor (X 0) (Y 0) else zero
theorem q13 (X Y : Nat → FGAb) (h : q5f (X 0)) (i : Nat) :
  q5f (q56 X Y i) := by
 unfold q56
 by_cases hi : i = 0
 ·rw [if_pos hi]
  intro q hq
  exact h q ((qd _ _ q).mp hq).1
 ·rw [if_neg hi]
  exact q36
theorem qe (X Y : Nat → FGAb) (h : q5f (Y 0)) (i : Nat) :
  q5f (q56 X Y i) := by
 unfold q56
 by_cases hi : i = 0
 ·rw [if_pos hi]
  intro q hq
  exact h q ((qd _ _ q).mp hq).2
 ·rw [if_neg hi]
  exact q36
def q4a (n : Nat) : TruncSpectrumCat n where
 Obj := Nat → FGAb
 zero := fun _ => zero
 unit := q53 FGAb.int
 tensor := q56
 oplus X Y := fun i => directSum (X i) (Y i)
 IsZero X := ∀ i, i ≤ n → q5f (X i)
 IsRetract X Y := ∀ i q, inSupport (X i) q → inSupport (Y i) q
 IsCofiberSeq X Y Z := ∀ i q, (inSupport (Z i) q → inSupport (Y i) q) ∧
  (inSupport (Y i) q → inSupport (X i) q ∨ inSupport (Z i) q)
 pi0 X := X 0
 EM := q53
 conn k X := ∀ i, i < k → q5f (X i)
 zero_isZero := fun _ _ => q36
 isZero_pi0 := fun X h => q1c _ (h 0 (Nat.zero_le _))
 unit_pi0 := rfl
 pi0_retract := fun _ _ q h hx => h 0 q hx
 pi0_cofiber_surj := fun _ _ _ q h hz => (h 0 q).1 hz
 pi0_cofiber_ext := fun _ _ _ q h hy => (h 0 q).2 hy
 pi0_tensor := fun X Y q => qd (X 0) (Y 0) q
 pi0_oplus := fun X Y q => q1b (X 0) (Y 0) q
 pi0_EM := fun _ => rfl
 EM_zero := by
  intro A hA i _
  show q5f (if i = 0 then A else zero)
  by_cases hi : i = 0
  ·rw [if_pos hi]
   exact q4 A hA
  ·rw [if_neg hi]
   exact q36
 EM_exact_cofiber := by
  intro A B C hex i q
  show (inSupport (if i = 0 then C else zero) q →
    inSupport (if i = 0 then B else zero) q) ∧
   (inSupport (if i = 0 then B else zero) q →
    inSupport (if i = 0 then A else zero) q ∨
     inSupport (if i = 0 then C else zero) q)
  by_cases hi : i = 0
  ·rw [if_pos hi, if_pos hi, if_pos hi]
   exact q14 hex q
  ·rw [if_neg hi, if_neg hi, if_neg hi]
   exact ⟨fun h => (q36 q h).elim, fun h => (q36 q h).elim⟩
 EM_retract := by
  intro A B hr i q
  show inSupport (if i = 0 then A else zero) q →
   inSupport (if i = 0 then B else zero) q
  by_cases hi : i = 0
  ·rw [if_pos hi, if_pos hi]
   exact qb hr q
  ·rw [if_neg hi, if_neg hi]
   exact id
 EM_tensor := by
  intro A B
  constructor
  ·intro i q
   show inSupport (if i = 0 then tensor A B else zero) q →
    inSupport (if i = 0 then tensor (q53 A 0) (q53 B 0) else zero) q
   exact id
  ·intro i q
   exact id
 postnikov_zero := by
  intro X
  refine ⟨fun i => if i = 0 then zero else X i, ?_, ?_⟩
  ·intro i hi
   have : i = 0 := by omega
   show q5f (if i = 0 then zero else X i)
   rw [if_pos this]
   exact q36
  ·intro i q
   show (inSupport (if i = 0 then X 0 else zero) q → inSupport (X i) q) ∧
    (inSupport (X i) q → inSupport (if i = 0 then zero else X i) q ∨
     inSupport (if i = 0 then X 0 else zero) q)
   by_cases hi : i = 0
   ·rw [if_pos hi, if_pos hi]
    subst hi
    exact ⟨id, Or.inr⟩
   ·rw [if_neg hi, if_neg hi]
    exact ⟨fun h => (q36 q h).elim, Or.inl⟩
 conn_tensor := by
  intro a b X Y hX hY i hi
  by_cases ha : 0 < a
  ·exact q13 X Y (hX 0 ha) i
  ·exact qe X Y (hY 0 (by omega)) i
 trunc_vanish := fun _ h i hi => h i (Nat.lt_succ_of_le hi)
def q5e (k : Nat) : Nat → FGAb := fun i => if i = k then FGAb.int else zero
theorem q24 : inSupport FGAb.int SpecZ.zero := Nat.one_pos
theorem q42 (n : Nat) : ∃ C : TruncSpectrumCat n,
   (∀ k : Nat, 1 ≤ k → k ≤ n + 1 → IsThickTensorIdeal C (fun X => C.conn k X)) ∧
   (∀ k : Nat, 1 ≤ k → k ≤ n →
    ∃ X : C.Obj, C.conn k X ∧ ¬ C.conn (k + 1) X) ∧
   (∀ k : Nat, 2 ≤ k → k ≤ n + 1 → ¬ IsRadical C (fun X => C.conn k X)) ∧
   (1 ≤ n → ∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P → ¬ IsFiberClosed C P) := by
 refine ⟨q4a n, ?_, ?_, ?_, ?_⟩
 ·intro k hk1 hk2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  ·intro X hX i hi
   exact hX i (by omega)
  ·intro X Y hXY hY i hi q hq
   exact hY i hi q (hXY i q hq)
  ·intro X Y Z hs hX hZ i hi q hq
   rcases (hs i q).2 hq with h | h
   ·exact hX i hi q h
   ·exact hZ i hi q h
  ·intro X Y Z hs _ hY i hi q hq
   exact hY i hi q ((hs i q).1 hq)
  ·intro X Y hX i _
   exact q13 X Y (hX 0 (by omega)) i
  ·intro X Y hY i _
   exact qe X Y (hY 0 (by omega)) i
 ·intro k hk1 _
  refine ⟨q5e k, ?_, ?_⟩
  ·intro i hi
   show q5f (if i = k then FGAb.int else zero)
   rw [if_neg (by omega)]
   exact q36
  ·intro h
   have h2 := h k (Nat.lt_succ_self k)
   apply h2 SpecZ.zero
   show inSupport (if k = k then FGAb.int else zero) SpecZ.zero
   rw [if_pos rfl]
   exact q24
 ·intro k hk _ hR
  have h1 : (q4a n).conn k (q5e 1) := by
   apply hR (q5e 1) 2 (by decide)
   intro i _
   apply q13
   show q5f (if (0 : Nat) = 1 then FGAb.int else zero)
   rw [if_neg (by decide)]
   exact q36
  apply h1 1 (by omega) SpecZ.zero
  show inSupport (if (1 : Nat) = 1 then FGAb.int else zero) SpecZ.zero
  rw [if_pos rfl]
  exact q24
 ·intro _ P hP hF
  apply hP.2.1
  apply hF (q4a n).unit (q4a n).zero (q4a n).zero
  ·intro i q
   exact ⟨fun h => (q36 q h).elim, fun h => (q36 q h).elim⟩
  ·exact hP.1.1 _ (fun _ _ => q36)
  ·exact hP.1.1 _ (fun _ _ => q36)
def q5d (m : Nat) (hm : 0 < m) (v : Fin m) : (q5a m hm).toAbGrp.Carrier :=
 (fun j => Fin.elim0 j, fun i => match i with
  | ⟨0, _⟩ => v
  | ⟨k + 1, h⟩ => absurd h (by show ¬ k + 1 < 1; omega))
def q57 (m : Nat) (hm : 0 < m) (x : (q5a m hm).toAbGrp.Carrier) : Fin m :=
 x.2 ⟨0, Nat.one_pos⟩
theorem q3c (m : Nat) (hm : 0 < m) (x : (q5a m hm).toAbGrp.Carrier) :
  q5d m hm (q57 m hm x) = x := by
 apply Prod.ext
 ·exact funext (·.elim0)
 ·funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, h⟩ => exact absurd h (by show ¬ k + 1 < 1; omega)
theorem q2c (m : Nat) (hm : 0 < m) (x y : (q5a m hm).toAbGrp.Carrier)
  (h : q57 m hm x = q57 m hm y) : x = y := by
 rw [← q3c m hm x, ← q3c m hm y, h]
def q37 (a b : Nat) (ha : 0 < a) (hb : 0 < b) (φ : Fin a → Fin b)
  (h0 : φ ⟨0, ha⟩ = ⟨0, hb⟩)
  (hadd : ∀ u v : Fin a, φ ⟨(u.val + v.val) % a, Nat.mod_lt _ ha⟩
   = ⟨((φ u).val + (φ v).val) % b, Nat.mod_lt _ hb⟩) :
  AbHom (q5a a ha).toAbGrp (q5a b hb).toAbGrp where
 toFun x := q5d b hb (φ (q57 a ha x))
 map_zero := by
  apply q2c
  show φ ⟨0, ha⟩ = ⟨0, hb⟩
  exact h0
 map_add := by
  intro x y
  apply q2c
  show φ ⟨((q57 a ha x).val + (q57 a ha y).val) % a, _⟩ = _
  rw [hadd]
  rfl
theorem q18 (k p : Nat) (hk : 0 < k) (hp : 0 < p) :
  AbGrp.IsExactSeq (q5a p hp).toAbGrp (q5a (k * p) (Nat.mul_pos hk hp)).toAbGrp
   (q5a k hk).toAbGrp := by
 have hkp : 0 < k * p := Nat.mul_pos hk hp
 let φ : Fin p → Fin (k * p) := fun u => ⟨k * u.val, Nat.mul_lt_mul_of_pos_left u.isLt hk⟩
 let ψ : Fin (k * p) → Fin k := fun y => ⟨y.val % k, Nat.mod_lt _ hk⟩
 have hφ0 : φ ⟨0, hp⟩ = ⟨0, hkp⟩ := Fin.ext (Nat.mul_zero k)
 have hφadd : ∀ u v : Fin p, φ ⟨(u.val + v.val) % p, Nat.mod_lt _ hp⟩
   = ⟨((φ u).val + (φ v).val) % (k * p), Nat.mod_lt _ hkp⟩ := by
  intro u v
  apply Fin.ext
  show k * ((u.val + v.val) % p) = (k * u.val + k * v.val) % (k * p)
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]
 have hψ0 : ψ ⟨0, hkp⟩ = ⟨0, hk⟩ := Fin.ext (Nat.zero_mod k)
 have hψadd : ∀ u v : Fin (k * p), ψ ⟨(u.val + v.val) % (k * p), Nat.mod_lt _ hkp⟩
   = ⟨((ψ u).val + (ψ v).val) % k, Nat.mod_lt _ hk⟩ := by
  intro u v
  apply Fin.ext
  show ((u.val + v.val) % (k * p)) % k = (u.val % k + v.val % k) % k
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right k p), Nat.add_mod]
 refine ⟨q37 p (k * p) hp hkp φ hφ0 hφadd, q37 (k * p) k hkp hk ψ hψ0 hψadd,
  ?_, ?_, ?_⟩
 ·intro x y hxy
  apply q2c
  have e := congrArg (q57 (k * p) hkp) hxy
  have e2 : k * (q57 p hp x).val = k * (q57 p hp y).val := congrArg Fin.val e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk e2)
 ·intro c
  have hc : (q57 k hk c).val < k * p := by
   have := (q57 k hk c).isLt
   have : k ≤ k * p := Nat.le_mul_of_pos_right k hp
   omega
  refine ⟨q5d (k * p) hkp ⟨(q57 k hk c).val, hc⟩, ?_⟩
  apply q2c
  apply Fin.ext
  show (q57 k hk c).val % k = (q57 k hk c).val
  exact Nat.mod_eq_of_lt (q57 k hk c).isLt
 ·intro b
  constructor
  ·intro hb
   have e := congrArg Fin.val (congrArg (q57 k hk) hb)
   have e2 : (q57 (k * p) hkp b).val % k = 0 := e
   have hdiv : (q57 (k * p) hkp b).val / k < p := by
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    have := (q57 (k * p) hkp b).isLt
    rw [Nat.mul_comm p k]
    exact this
   refine ⟨q5d p hp ⟨(q57 (k * p) hkp b).val / k, hdiv⟩, ?_⟩
   apply q2c
   apply Fin.ext
   show k * ((q57 (k * p) hkp b).val / k) = (q57 (k * p) hkp b).val
   exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e2)
  ·rintro ⟨a, rfl⟩
   apply q2c
   apply Fin.ext
   show (k * (q57 p hp a).val) % k = 0
   exact Nat.mul_mod_right k _
theorem q5b (m : Nat) (ms : List Nat) (hT : ∀ x ∈ m :: ms, 0 < x) : 0 < m :=
 hT m (List.Mem.head _)
section Split
variable (m : Nat) (ms : List Nat) (hT : ∀ x ∈ m :: ms, 0 < x)
def q62 : FGAb := ⟨0, m :: ms, hT⟩
def q60 : FGAb := ⟨0, ms, fun x hx => hT x (List.Mem.tail _ hx)⟩
def q4e (v : (q5a m (q5b m ms hT)).toAbGrp.Carrier) :
  (q62 m ms hT).toAbGrp.Carrier :=
 (fun j => Fin.elim0 j, fun j => match j with
  | ⟨0, _⟩ => q57 m (q5b m ms hT) v
  | ⟨k + 1, hk⟩ => ⟨0, hT _ (List.getElem_mem hk)⟩)
def q45 (x : (q62 m ms hT).toAbGrp.Carrier) :
  (q5a m (q5b m ms hT)).toAbGrp.Carrier :=
 q5d m (q5b m ms hT) (x.2 ⟨0, Nat.zero_lt_succ _⟩)
def q41 (x : (q62 m ms hT).toAbGrp.Carrier) : (q60 m ms hT).toAbGrp.Carrier :=
 (fun j => Fin.elim0 j, fun j => x.2 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
def q4b (y : (q60 m ms hT).toAbGrp.Carrier) : (q62 m ms hT).toAbGrp.Carrier :=
 (fun j => Fin.elim0 j, fun j => match j with
  | ⟨0, _⟩ => ⟨0, q5b m ms hT⟩
  | ⟨k + 1, hk⟩ => y.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
def q47 : AbHom (q5a m (q5b m ms hT)).toAbGrp (q62 m ms hT).toAbGrp where
 toFun := q4e m ms hT
 map_zero := by
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   match j with
   | ⟨0, _⟩ => rfl
   | ⟨k + 1, hk⟩ => rfl
 map_add := by
  intro x y
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   match j with
   | ⟨0, _⟩ => rfl
   | ⟨k + 1, hk⟩ =>
    apply Fin.ext
    show 0 = (0 + 0) % (m :: ms)[k + 1]
    rw [Nat.zero_add, Nat.zero_mod]
def q3f : AbHom (q62 m ms hT).toAbGrp (q5a m (q5b m ms hT)).toAbGrp where
 toFun := q45 m ms hT
 map_zero := by
  apply q2c
  rfl
 map_add := by
  intro x y
  apply q2c
  rfl
def q3d : AbHom (q62 m ms hT).toAbGrp (q60 m ms hT).toAbGrp where
 toFun := q41 m ms hT
 map_zero := by
  apply Prod.ext
  ·exact funext (·.elim0)
  ·rfl
 map_add := by
  intro x y
  apply Prod.ext
  ·exact funext (·.elim0)
  ·rfl
def q3e : AbHom (q60 m ms hT).toAbGrp (q62 m ms hT).toAbGrp where
 toFun := q4b m ms hT
 map_zero := by
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   match j with
   | ⟨0, _⟩ => rfl
   | ⟨k + 1, hk⟩ => rfl
 map_add := by
  intro x y
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   match j with
   | ⟨0, _⟩ =>
    apply Fin.ext
    show 0 = (0 + 0) % m
    rw [Nat.zero_add, Nat.zero_mod]
   | ⟨k + 1, hk⟩ => rfl
theorem q2e : AbGrp.IsRetract (q5a m (q5b m ms hT)).toAbGrp
  (q62 m ms hT).toAbGrp :=
 ⟨q47 m ms hT, q3f m ms hT, fun a => by
  apply q2c
  rfl⟩
theorem q44 : AbGrp.IsRetract (q60 m ms hT).toAbGrp (q62 m ms hT).toAbGrp :=
 ⟨q3e m ms hT, q3d m ms hT, fun a => by
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   rfl⟩
theorem qf : AbGrp.IsExactSeq (q5a m (q5b m ms hT)).toAbGrp
  (q62 m ms hT).toAbGrp (q60 m ms hT).toAbGrp := by
 refine ⟨q47 m ms hT, q3d m ms hT, ?_, ?_, ?_⟩
 ·intro x y hxy
  apply q2c
  have := congrArg (fun z => z.2 ⟨0, Nat.zero_lt_succ _⟩) hxy
  exact this
 ·intro c
  refine ⟨q4b m ms hT c, ?_⟩
  apply Prod.ext
  ·exact funext (·.elim0)
  ·funext j
   rfl
 ·intro b
  constructor
  ·intro hb
   refine ⟨q45 m ms hT b, ?_⟩
   apply Prod.ext
   ·exact funext (·.elim0)
   ·funext j
    match j with
    | ⟨0, _⟩ => rfl
    | ⟨k + 1, hk⟩ =>
     have e := congrFun (congrArg Prod.snd hb) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
     exact e.symm
  ·rintro ⟨a, rfl⟩
   apply Prod.ext
   ·exact funext (·.elim0)
   ·funext j
    rfl
end Split
theorem q2b (A : FGAb) (hr : 0 < A.rank) :
  AbGrp.IsRetract FGAb.int.toAbGrp A.toAbGrp := by
 refine ⟨⟨fun v => (fun j => if j.val = 0 then v.1 ⟨0, Nat.one_pos⟩ else 0,
   fun i => ⟨0, A.tors_pos _ (List.getElem_mem i.isLt)⟩), ?_, ?_⟩,
  ⟨fun x => (fun _ => x.1 ⟨0, hr⟩, fun i => Fin.elim0 i), ?_, ?_⟩, ?_⟩
 ·apply Prod.ext
  ·funext j
   show (if j.val = 0 then (0 : Int) else 0) = 0
   by_cases h : j.val = 0
   ·rw [if_pos h]
   ·rw [if_neg h]
  ·rfl
 ·intro x y
  apply Prod.ext
  ·funext j
   show (if j.val = 0 then x.1 ⟨0, Nat.one_pos⟩ + y.1 ⟨0, Nat.one_pos⟩ else 0)
    = (if j.val = 0 then x.1 ⟨0, Nat.one_pos⟩ else 0) + (if j.val = 0 then y.1 ⟨0, Nat.one_pos⟩ else 0)
   by_cases h : j.val = 0
   ·rw [if_pos h, if_pos h, if_pos h]
   ·rw [if_neg h, if_neg h, if_neg h]
    rfl
  ·funext i
   apply Fin.ext
   show 0 = (0 + 0) % A.tors[i]
   rw [Nat.zero_add, Nat.zero_mod]
 ·apply Prod.ext
  ·rfl
  ·exact funext (·.elim0)
 ·intro x y
  apply Prod.ext
  ·rfl
  ·exact funext (·.elim0)
 ·intro a
  apply Prod.ext
  ·funext j
   match j with
   | ⟨0, _⟩ =>
    show (if (0 : Nat) = 0 then a.1 ⟨0, Nat.one_pos⟩ else 0) = a.1 ⟨0, Nat.one_pos⟩
    rw [if_pos rfl]
  ·exact funext (·.elim0)
theorem q19 {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
  q5a a ha = q5a b hb := by
 subst h
 rfl
theorem q11 (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
  tensor (q5a a ha) (q5a b hb) =
   q5a (Nat.gcd a b) (Nat.gcd_pos_of_pos_left b ha) := rfl
theorem q7 (g : Nat) (hg : 0 < g) (h : g = 1) : FGAb.IsZero (q5a g hg) := by
 refine ⟨rfl, fun x hx => ?_⟩
 cases hx with
 | head => exact h
 | tail _ h' => cases h'
section Classify
variable {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
theorem q9 (hP : IsPrimeThickTensorIdeal C P) : IsRadical C P := by
 have key : ∀ (X : C.Obj) (k : Nat), P (iterTensor C (k + 1) X) → P X := by
  intro X k
  induction k with
  | zero => exact id
  | succ k ih =>
   intro h
   rcases hP.2.2 _ _ h with h1 | h1
   ·exact ih h1
   ·exact h1
 intro X k hk h
 obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
 exact key X j h
variable (hP : IsPrimeThickTensorIdeal C P)
include hP
theorem q49 (X : C.Obj) : P X ↔ P (C.EM (C.pi0 X)) :=
 (q33 C P hP.1 (q9 C P hP)).2 X
theorem q35 (A : FGAb) (h : FGAb.IsZero A) : P (C.EM A) :=
 hP.1.1 _ (C.EM_zero A h)
theorem q43 {A B : FGAb} (h : AbGrp.IsRetract A.toAbGrp B.toAbGrp) :
  P (C.EM B) → P (C.EM A) :=
 hP.1.2.1 _ _ (C.EM_retract A B h)
theorem q48 {A B D : FGAb} (h : AbGrp.IsExactSeq A.toAbGrp B.toAbGrp D.toAbGrp) :
  P (C.EM A) → P (C.EM D) → P (C.EM B) :=
 hP.1.2.2.1 _ _ _ (C.EM_exact_cofiber A B D h)
theorem q26 (A B : FGAb) :
  P (C.EM (tensor A B)) ↔ P (C.EM A) ∨ P (C.EM B) := by
 constructor
 ·intro h
  exact hP.2.2 _ _ (hP.1.2.1 _ _ (C.EM_tensor A B).2 h)
 ·intro h
  apply hP.1.2.1 _ _ (C.EM_tensor A B).1
  rcases h with h | h
  ·exact hP.1.2.2.2.2.1 _ _ h
  ·exact hP.1.2.2.2.2.2 _ _ h
theorem q4c : ¬ P (C.EM FGAb.int) := by
 intro h
 apply hP.2.1
 rw [q49 C P hP, C.unit_pi0]
 exact h
theorem q39 (A : FGAb) (hr : 0 < A.rank) : ¬ P (C.EM A) := fun h =>
 q4c C P hP (q43 C P hP (q2b A hr) h)
theorem q38 : ∀ (ms : List Nat) (h : ∀ x ∈ ms, 0 < x),
  P (C.EM ⟨0, ms, h⟩) ↔ ∀ m (hm : m ∈ ms), P (C.EM (q5a m (h m hm)))
 | [], h => ⟨fun _ m hm => (by cases hm),
   fun _ => q35 C P hP _ ⟨rfl, fun x hx => by cases hx⟩⟩
 | m :: ms, h => by
  have ih := q38 ms (fun x hx => h x (List.Mem.tail _ hx))
  constructor
  ·intro hT k hk
   rcases List.mem_cons.mp hk with e | hk'
   ·subst e
    exact q43 C P hP (q2e k ms h) hT
   ·exact ih.mp (q43 C P hP (q44 m ms h) hT) k hk'
  ·intro hall
   exact q48 C P hP (qf m ms h) (hall m (List.Mem.head _))
    (ih.mpr fun k hk => hall k (List.Mem.tail _ hk))
theorem q55 (A : FGAb) :
  P (C.EM A) ↔ A.rank = 0 ∧ ∀ m (hm : m ∈ A.tors), P (C.EM (q5a m (A.tors_pos m hm))) := by
 by_cases hr : 0 < A.rank
 ·constructor
  ·intro h
   exact absurd h (q39 C P hP A hr)
  ·intro h
   exact absurd h.1 (by omega)
 ·have hr0 : A.rank = 0 := by omega
  cases A with
  | mk r tors tp =>
   have e : r = 0 := hr0
   subst e
   rw [q38 C P hP tors tp]
   exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
theorem q32 (hall : ∀ p (hp : IsPrime p), P (C.EM (q5a p (Nat.lt_of_lt_of_le (by decide) hp.1)))) :
  ∀ m (hm : 0 < m), P (C.EM (q5a m hm)) := by
 intro m hm
 by_cases h1 : m = 1
 ·exact q35 C P hP _ (q7 m hm h1)
 ·obtain ⟨p, hp, hpm⟩ := qc m (by omega)
  have hp2 := hp.1
  obtain ⟨k, hk⟩ := hpm
  have hk0 : 0 < k := by
   apply byContradiction
   intro h0
   have : k = 0 := by omega
   rw [this, Nat.mul_zero] at hk
   omega
  have hklt : k < m := by
   rw [hk]
   have : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
   omega
  have ihk := q32 hall k hk0
  have hex := q18 k p hk0 (by omega)
  have h3 := q48 C P hP hex (hall p hp) ihk
  have e : q5a (k * p) (Nat.mul_pos hk0 (by omega)) = q5a m hm :=
   q19 _ _ (by rw [hk, Nat.mul_comm])
  rw [← e]
  exact h3
termination_by m => m
decreasing_by omega
theorem q23 : ∃ q : SpecZ, (∀ X, P X ↔ primeIdeal C q X) ∧
  ∀ q' : SpecZ, (∀ X, P X ↔ primeIdeal C q' X) → q' = q := by
 have hq : ∃ q : SpecZ, ∀ X, P X ↔ primeIdeal C q X := by
  by_cases hex : ∃ p, ∃ hp : IsPrime p, ¬ P (C.EM (q5a p (Nat.lt_of_lt_of_le (by decide) hp.1)))
  ·obtain ⟨p, hp, hnp⟩ := hex
   have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
   have hcyc : ∀ m (hm : 0 < m), P (C.EM (q5a m hm)) ↔ ¬ p ∣ m := by
    intro m hm
    constructor
    ·intro h hpm
     apply hnp
     have h2 : P (C.EM (tensor (q5a m hm) (q5a p hp0))) :=
      (q26 C P hP _ _).mpr (Or.inl h)
     rw [q11] at h2
     have e : Nat.gcd m p = p := Nat.gcd_eq_right hpm
     rw [q19 _ hp0 e] at h2
     exact h2
    ·intro hpm
     have hcop := q2 hp hpm
     have h2 : P (C.EM (tensor (q5a p hp0) (q5a m hm))) := by
      rw [q11]
      exact q35 C P hP _ (q7 _ _ hcop)
     rcases (q26 C P hP _ _).mp h2 with h3 | h3
     ·exact absurd h3 hnp
     ·exact h3
   refine ⟨SpecZ.prime p hp, fun X => ?_⟩
   rw [q49 C P hP X, q55 C P hP]
   show _ ↔ ¬ (0 < (C.pi0 X).rank ∨ ∃ m ∈ (C.pi0 X).tors, p ∣ m)
   constructor
   ·rintro ⟨h0, hall⟩ (h | ⟨m, hm, hpm⟩)
    ·omega
    ·exact (hcyc m _).mp (hall m hm) hpm
   ·intro h
    refine ⟨by apply byContradiction; intro h0; exact h (Or.inl (by omega)),
     fun m hm => (hcyc m _).mpr fun hpm => h (Or.inr ⟨m, hm, hpm⟩)⟩
  ·have hall : ∀ p (hp : IsPrime p), P (C.EM (q5a p (Nat.lt_of_lt_of_le (by decide) hp.1))) :=
    fun p hp => byContradiction fun h => hex ⟨p, hp, h⟩
   refine ⟨SpecZ.zero, fun X => ?_⟩
   rw [q49 C P hP X, q55 C P hP]
   show _ ↔ ¬ (0 < (C.pi0 X).rank)
   constructor
   ·rintro ⟨h0, _⟩ h
    omega
   ·intro h
    exact ⟨by omega, fun m hm => q32 C P hP hall m _⟩
 obtain ⟨q, hq⟩ := hq
 exact ⟨q, hq, fun q' hq' => q58 C q' q fun X => (hq' X).symm.trans (hq X)⟩
end Classify
theorem d193_all : type_of% @main :=
 ⟨fun _ C X h => q34 C X h,
  fun _ C I hI hR => q33 C I hI hR,
  fun _ C => ⟨fun q => q10 C q, q58 C,
   fun P hP => q23 C P hP, q4f C⟩,
  q42, q46⟩
end OMA.S_mo_266862
theorem OMA.solution : type_of% @OMA.S_mo_266862.main := OMA.S_mo_266862.d193_all
