import OMAStatements.S_oeis_a171110
import Mathlib

/-! Own proof (D53). The definition of `a171110` runs the Caporaso-Harris recursion, so the
claim is a finite computation.  We evaluate it in the kernel efficiently:
* `relC2` is a copy of `relative` whose argument is a numeral code of the relative input;
  every recursive call goes through `bindNat`, which normalises the code to a numeral first,
  so equal subproblems become syntactically equal terms and are shared by the kernel;
  the inner sums over the new free contacts of the line terms are shared the same way (`gVal`).
  `relC2_eq` proves `relC2 r c = relative r (decode c)`; codes are only used after checking
  `decS (encS s) = s` via `decS_encS`.
* the totals for degrees at most 9 (one declaration per degree) and for degree 10 at 31 points
  are checked against the table `tabT2`; the irreducible counts are then checked against the
  table `tabT` by strong induction on the number of points, following `irreducible`. -/

namespace D53A171110

open OMA.S_oeis_a171110

/-! ## A faster but equal version of `relativeTerms`
`freeChoices (d - 1) 1 w` is read from a precomputed table (equal by construction). -/

def fcTab : List (List (List Contacts)) :=
  (List.range 10).map fun n => (List.range 10).map fun w => freeChoices n 1 w

def fcT (n w : Nat) : List Contacts :=
  if n < 10 ∧ w < 10 then (fcTab.getD n []).getD w [] else freeChoices n 1 w

theorem fcT_eq (n w : Nat) : fcT n w = freeChoices n 1 w := by
  unfold fcT
  split
  · rename_i h
    simp only [fcTab, List.getD_eq_getElem?_getD, List.length_map, List.length_range, h.1,
      getElem?_pos, List.getElem_map, List.getElem_range, Option.getD_some, h.2]
  · rfl

theorem descF_succ (n : Nat) : ∀ k : Nat,
    Nat.descFactorial (n + 1) (k + 1) = (n + 1) * Nat.descFactorial n k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show (n + 1 - (k + 1)) * Nat.descFactorial (n + 1) (k + 1) =
      (n + 1) * ((n - k) * Nat.descFactorial n k)
    rw [ih, Nat.add_sub_add_right, Nat.mul_left_comm]

theorem descF_self : ∀ n : Nat, Nat.descFactorial n n = Nat.factorial n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [descF_succ, ih]
    rfl

theorem choose_self (b : Nat) : choose b b = 1 := by
  unfold choose
  rw [descF_self]
  apply Nat.div_self
  induction b with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def ffac (k : Nat) : Contacts → Contacts → Nat
  | b :: bs, g :: gs =>
    match g with
    | 0 => ffac (k + 1) bs gs
    | g' + 1 => k ^ (g' + 1) * choose (b + (g' + 1)) b * ffac (k + 1) bs gs
  | _, _ => 1

theorem ffac_eq : ∀ (b g : Contacts) (k : Nat), ffac k b g = freeFactor k b g := by
  intro b
  induction b with
  | nil => intro g k; cases g <;> rfl
  | cons x xs ih =>
    intro g k
    cases g with
    | nil => rfl
    | cons y ys =>
      cases y with
      | zero =>
        show ffac (k + 1) xs ys = k ^ 0 * choose x x * freeFactor (k + 1) xs ys
        rw [ih, Nat.pow_zero, choose_self, Nat.one_mul]
      | succ g' =>
        show k ^ (g' + 1) * choose (x + (g' + 1)) x * ffac (k + 1) xs ys =
          k ^ (g' + 1) * choose (x + (g' + 1)) x * freeFactor (k + 1) xs ys
        rw [ih]

/-! ## Encoding relative inputs as natural numbers (base 64 digits) -/

noncomputable def cnd {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b

theorem cnd_true {α : Type} (x y : α) : cnd true x y = x := rfl

theorem cnd_false {α : Type} (x y : α) : cnd false x y = y := rfl

theorem cnd_and (x y : Bool) : cnd x y false = (x && y) := by
  cases x <;> rfl

noncomputable def encL (l : List Nat) (t : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) t (fun x _ ih => Nat.add x (Nat.mul 64 ih)) l

noncomputable def encS (s : RelativeInput) : Nat :=
  Nat.add s.degree (Nat.mul 64 (Nat.add s.fixed.length (Nat.mul 64
    (encL s.fixed (Nat.add s.free.length (Nat.mul 64 (encL s.free 0)))))))

noncomputable def decL (n : Nat) : Nat → List Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat × Nat) (fun c => ([], c))
    (fun _ ih c => match ih (Nat.div c 64) with
      | (t, c') => (Nat.mod c 64 :: t, c')) n

noncomputable def decS (c : Nat) : RelativeInput :=
  match decL (c / 64 % 64) (c / 64 / 64) with
  | (a, c2) =>
    match decL (c2 % 64) (c2 / 64) with
    | (b, _) => ⟨c % 64, a, b⟩

noncomputable def allSmall (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) false ih (Nat.blt x 64)) l

theorem allSmall_cons (x : Nat) (xs : List Nat) :
    allSmall (x :: xs) = (Nat.blt x 64 && allSmall xs) := by
  show Bool.rec (motive := fun _ => Bool) false (allSmall xs) (Nat.blt x 64) = _
  cases Nat.blt x 64 <;> rfl

theorem encL_cons (x : Nat) (xs : List Nat) (t : Nat) :
    encL (x :: xs) t = Nat.add x (Nat.mul 64 (encL xs t)) := rfl

theorem decL_succ (n c : Nat) :
    decL (n + 1) c = (match decL n (c / 64) with | (t, c') => (c % 64 :: t, c')) := rfl

noncomputable def smallS (s : RelativeInput) : Bool :=
  Nat.blt s.degree 64 && Nat.blt s.fixed.length 64 && Nat.blt s.free.length 64 &&
    allSmall s.fixed && allSmall s.free

theorem digit_div (x e : Nat) (hx : x < 64) : Nat.add x (Nat.mul 64 e) / 64 = e := by
  show (x + 64 * e) / 64 = e
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem digit_mod (x e : Nat) (hx : x < 64) : Nat.add x (Nat.mul 64 e) % 64 = x := by
  show (x + 64 * e) % 64 = x
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem decL_encL : ∀ (l : List Nat) (t : Nat), allSmall l = true →
    decL l.length (encL l t) = (l, t) := by
  intro l
  induction l with
  | nil => intro t _; rfl
  | cons x xs ih =>
    intro t h
    simp only [allSmall_cons, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [List.length_cons, decL_succ, encL_cons, digit_div _ _ h.1, ih t h.2, digit_mod _ _ h.1]

theorem decS_encS (s : RelativeInput) (h : smallS s = true) : decS (encS s) = s := by
  obtain ⟨d, a, b⟩ := s
  simp only [smallS, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hd, ha⟩, hb⟩, ha'⟩, hb'⟩ := h
  simp only [decS, encS, digit_div _ _ hd, digit_mod _ _ ha, digit_div _ _ ha,
    decL_encL a _ ha', digit_mod _ _ hb, digit_div _ _ hb, decL_encL b _ hb', digit_mod _ _ hd]

/-- `idL l = l`; evaluating it forces a separate (cached) evaluation of `l`. -/
def idL {α : Type} : List α → List α
  | [] => []
  | x :: xs => x :: xs

theorem idL_eq {α : Type} (l : List α) : idL l = l := by
  cases l <;> rfl

noncomputable def bindL {α : Type} (n : Nat) (f : Nat → List α) : List α :=
  Nat.rec (motive := fun _ => List α) (idL (f 0)) (fun k _ => idL (f (Nat.succ k))) n

theorem bindL_eq {α : Type} (n : Nat) (f : Nat → List α) : bindL n f = f n := by
  cases n with
  | zero => exact idL_eq _
  | succ k => exact idL_eq _

/-- `fixedChoices`, shared between all arguments with the same code. -/
noncomputable def fixedChoicesC (a : Contacts) : List (Contacts × Nat) :=
  cnd (allSmall a && Nat.blt a.length 64)
    (bindL (Nat.add a.length (Nat.mul 64 (encL a 0))) (fun c => fixedChoices (decL (c % 64) (c / 64)).1))
    (fixedChoices a)

theorem fixedChoicesC_eq (a : Contacts) : fixedChoicesC a = fixedChoices a := by
  unfold fixedChoicesC
  cases h : (allSmall a && Nat.blt a.length 64) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [cnd_true, bindL_eq, digit_mod _ _ h.2, digit_div _ _ h.2, decL_encL a 0 h.1]

/-- `bindNat n f = f n`, but evaluating it first normalises `n` to a numeral. -/
noncomputable def bindNat (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.add 0 (f 0)) (fun k _ => Nat.add 0 (f (Nat.succ k))) n

theorem bindNat_eq (n : Nat) (f : Nat → Nat) : bindNat n f = f n := by
  cases n with
  | zero => exact Nat.zero_add _
  | succ k => exact Nat.zero_add _

noncomputable def childVal (f : Nat → Nat) (g : RelativeInput → Nat) (s : RelativeInput) : Nat :=
  cnd (smallS s) (bindNat (encS s) f) (g s)

theorem childVal_eq (f : Nat → Nat) (g : RelativeInput → Nat)
    (hf : ∀ c, f c = g (decS c)) (s : RelativeInput) : childVal f g s = g s := by
  unfold childVal
  cases h : smallS s with
  | true => rw [cnd_true, bindNat_eq, hf, decS_encS s h]
  | false => rfl

/-! ## Splitting `relativeTerms` and memoising the inner sums of the line terms -/

def fTerms (d : Nat) (a b : Contacts) : List (Nat × RelativeInput) :=
  (List.range d).filterMap fun i =>
    if b[i]?.getD 0 = 0 then none
    else
      let (a', b') := fixContact a b i
      some (i + 1, ⟨d, a', b'⟩)

def lTerms (d : Nat) (a b : Contacts) : List (Nat × RelativeInput) :=
  let w := contactWeight 1 b
  if d ≤ w then []
  else
    let oldFree := b.take (d - 1)
    (fixedChoices (a.take (d - 1))).flatMap fun (a', c) =>
      let used := contactWeight 1 a' + w
      if d ≤ used then []
      else
        (freeChoices (d - 1) 1 (d - 1 - used)).map fun extra =>
          (c * freeFactor 1 oldFree extra,
            ⟨d - 1, a', List.zipWith (· + ·) oldFree extra⟩)

theorem relativeTerms_split (d : Nat) (a b : Contacts) :
    relativeTerms ⟨d, a, b⟩ = fTerms d a b ++ lTerms d a b := by
  simp only [relativeTerms, fTerms, lTerms]

theorem sum_flatMap_map {α β : Type} (L : List α) (F : α → List β) (h : β → Nat) :
    ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, Nat.add_left_cancel_iff]

theorem sum_map_mul {β : Type} (l : List β) (c : Nat) (f : β → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add, Nat.add_left_cancel_iff]

def gExact (g : RelativeInput → Nat) (u : Nat) (t : RelativeInput) : Nat :=
  ((freeChoices t.degree 1 (t.degree - u)).map fun extra =>
    freeFactor 1 t.free extra * g ⟨t.degree, t.fixed, List.zipWith (· + ·) t.free extra⟩).sum

theorem encL_shift : ∀ (l : List Nat) (t : Nat), encL l t = encL l 0 + 64 ^ l.length * t := by
  intro l
  induction l with
  | nil =>
    intro t
    show t = 0 + 64 ^ 0 * t
    rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  | cons x xs ih =>
    intro t
    show Nat.add x (Nat.mul 64 (encL xs t)) = Nat.add x (Nat.mul 64 (encL xs 0)) + 64 ^ (xs.length + 1) * t
    rw [ih t]
    show x + 64 * (encL xs 0 + 64 ^ xs.length * t) = x + 64 * encL xs 0 + 64 ^ (xs.length + 1) * t
    rw [Nat.mul_add, Nat.pow_succ, Nat.add_assoc, Nat.mul_comm (64 ^ xs.length) 64, Nat.mul_assoc]

theorem encL_zipWith : ∀ (F E : List Nat), F.length = E.length →
    encL (List.zipWith (· + ·) F E) 0 = encL F 0 + encL E 0 := by
  intro F
  induction F with
  | nil => intro E h; cases E with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    intro E h
    cases E with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      show Nat.add (x + y) (Nat.mul 64 (encL (List.zipWith (· + ·) xs ys) 0)) =
        Nat.add x (Nat.mul 64 (encL xs 0)) + Nat.add y (Nat.mul 64 (encL ys 0))
      rw [ih ys h]
      show x + y + 64 * (encL xs 0 + encL ys 0) = x + 64 * encL xs 0 + (y + 64 * encL ys 0)
      rw [Nat.mul_add]
      omega

theorem encS_zip (d : Nat) (a F E : List Nat) (h : F.length = E.length) :
    encS ⟨d, a, List.zipWith (· + ·) F E⟩ =
      Nat.add (encS ⟨d, a, F⟩) (Nat.mul (Nat.pow 64 (3 + a.length)) (encL E 0)) := by
  have hl : (List.zipWith (· + ·) F E).length = F.length := by
    rw [List.length_zipWith, h, Nat.min_self]
  have hp : 64 ^ (3 + a.length) = 64 * (64 * (64 * 64 ^ a.length)) := by
    rw [Nat.add_comm, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    omega
  unfold encS
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, hl, encL_zipWith F E h]
  rw [encL_shift a (F.length + 64 * (encL F 0 + encL E 0)), encL_shift a (F.length + 64 * encL F 0),
    hp]
  generalize encL a 0 = A
  generalize 64 ^ a.length = P
  generalize encL F 0 = X
  generalize encL E 0 = Y
  generalize F.length = n
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm P 64]
  omega

noncomputable def allSmall32 (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) false ih (Nat.blt x 32)) l

theorem allSmall32_cons (x : Nat) (xs : List Nat) :
    allSmall32 (x :: xs) = (Nat.blt x 32 && allSmall32 xs) := by
  show Bool.rec (motive := fun _ => Bool) false (allSmall32 xs) (Nat.blt x 32) = _
  cases Nat.blt x 32 <;> rfl

theorem allSmall_zip : ∀ (F E : List Nat), allSmall32 F = true → allSmall32 E = true →
    allSmall (List.zipWith (· + ·) F E) = true := by
  intro F
  induction F with
  | nil => intro E _ _; cases E <;> rfl
  | cons x xs ih =>
    intro E hF hE
    cases E with
    | nil => rfl
    | cons y ys =>
      simp only [allSmall32_cons, Bool.and_eq_true, Nat.blt_eq] at hF hE
      simp only [List.zipWith_cons_cons, allSmall_cons, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨by omega, ih ys hF.2 hE.2⟩

theorem smallS_zip (d : Nat) (a F E : List Nat) (hs : smallS ⟨d, a, F⟩ = true)
    (hF : allSmall32 F = true) (hE : allSmall32 E = true) (hl : F.length = E.length) :
    smallS ⟨d, a, List.zipWith (· + ·) F E⟩ = true := by
  simp only [smallS, Bool.and_eq_true, Nat.blt_eq] at hs ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩ := hs
  refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, allSmall_zip F E hF hE⟩
  rw [List.length_zipWith, hl, Nat.min_self]
  rw [← hl]
  exact h3

noncomputable def msum {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (f x) ih) l

theorem msum_eq {α : Type} (f : α → Nat) (l : List α) : msum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    rfl

noncomputable def gStep2 (ih : Nat → Nat) (g : RelativeInput → Nat) (k : Nat) : Nat :=
  let t := decS (k / 64)
  let ok := smallS t && allSmall32 t.free
  msum (fun extra =>
    ffac 1 t.free extra *
      (cnd (ok && allSmall32 extra && Nat.beq t.free.length extra.length)
        (bindNat (Nat.add (encS t) (Nat.mul (Nat.pow 64 (3 + t.fixed.length)) (encL extra 0))) ih)
        (g ⟨t.degree, t.fixed, List.zipWith (· + ·) t.free extra⟩)))
    (fcT t.degree (t.degree - k % 64))

theorem gStep2_eq (ih : Nat → Nat) (g : RelativeInput → Nat) (hf : ∀ c, ih c = g (decS c))
    (u : Nat) (t : RelativeInput) (hu : u < 64) (ht : smallS t = true) :
    gStep2 ih g (Nat.add u (Nat.mul 64 (encS t))) = gExact g u t := by
  unfold gStep2 gExact
  rw [msum_eq]
  rw [digit_div _ _ hu, digit_mod _ _ hu, decS_encS t ht, fcT_eq]
  congr 1
  apply List.map_congr_left
  intro extra _
  rw [ffac_eq]
  congr 1
  cases hc : (smallS t && allSmall32 t.free && allSmall32 extra &&
      Nat.beq t.free.length extra.length) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨hs, hF⟩, hE⟩, hl⟩ := hc
    obtain ⟨d, a, F⟩ := t
    rw [cnd_true, bindNat_eq, hf]
    congr 1
    rw [← encS_zip d a F extra hl]
    exact decS_encS _ (smallS_zip d a F extra hs hF hE hl)

noncomputable def gVal (ih : Nat → Nat) (g : RelativeInput → Nat) (u : Nat)
    (t : RelativeInput) : Nat :=
  cnd (Nat.blt u 64 && smallS t) (bindNat (Nat.add u (Nat.mul 64 (encS t))) (gStep2 ih g))
    (gExact g u t)

theorem gVal_eq (ih : Nat → Nat) (g : RelativeInput → Nat) (hf : ∀ c, ih c = g (decS c))
    (u : Nat) (t : RelativeInput) : gVal ih g u t = gExact g u t := by
  unfold gVal
  cases h : (Nat.blt u 64 && smallS t) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [cnd_true, bindNat_eq]
    exact gStep2_eq ih g hf u t h.1 h.2

noncomputable def relStep2 (r : Nat) (ih : Nat → Nat) (c : Nat) : Nat :=
  match decS c with
  | ⟨d, a, b⟩ =>
    cnd (rangeOK (r + 1) ⟨d, a, b⟩)
      (Nat.add (msum (fun p => Nat.mul p.1 (childVal ih (relative r) p.2)) (fTerms d a b))
        (cnd (Nat.ble d (contactWeight 1 b)) 0
          (msum (fun x =>
            cnd (Nat.ble d (contactWeight 1 x.1 + contactWeight 1 b)) 0
              (Nat.mul x.2 (gVal ih (relative r) (contactWeight 1 x.1 + contactWeight 1 b)
                ⟨d - 1, x.1, b.take (d - 1)⟩))) (fixedChoicesC (a.take (d - 1))))))
      0

theorem ble_false {m n : Nat} (h : ¬ m ≤ n) : Nat.ble m n = false := by
  cases hb : Nat.ble m n with
  | false => rfl
  | true => exact absurd (Nat.ble_eq.mp hb) h

noncomputable def relC2 (r : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun c => if (decS c).degree = 0 then 1 else 0)
    relStep2 r

theorem relC2_eq : ∀ (r c : Nat), relC2 r c = relative r (decS c) := by
  intro r
  induction r with
  | zero => intro c; rfl
  | succ r ih =>
    intro c
    show relStep2 r (relC2 r) c = relative (r + 1) (decS c)
    unfold relStep2
    simp only [msum_eq, Nat.add_eq, Nat.mul_eq]
    generalize decS c = s
    obtain ⟨d, a, b⟩ := s
    show cnd (rangeOK (r + 1) ⟨d, a, b⟩) _ 0 = relative (r + 1) ⟨d, a, b⟩
    rw [relative]
    cases hR : rangeOK (r + 1) ⟨d, a, b⟩ with
    | false => rfl
    | true =>
      rw [cnd_true, if_pos rfl, relativeTerms_split, List.map_append, List.sum_append]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro p _
        obtain ⟨m, s'⟩ := p
        rw [childVal_eq (relC2 r) (relative r) ih]
      · unfold lTerms
        dsimp only
        by_cases hw : d ≤ contactWeight 1 b
        · rw [Nat.ble_eq.mpr hw, cnd_true]
          simp only [if_pos hw, List.map_nil, List.sum_nil]
        · rw [ble_false hw, cnd_false]
          simp only [if_neg hw]
          rw [sum_flatMap_map, fixedChoicesC_eq]
          congr 1
          apply List.map_congr_left
          intro x _
          obtain ⟨a', cc⟩ := x
          dsimp only
          by_cases hu : d ≤ contactWeight 1 a' + contactWeight 1 b
          · rw [Nat.ble_eq.mpr hu, cnd_true]
            simp only [if_pos hu, List.map_nil, List.sum_nil]
          · rw [ble_false hu, cnd_false]
            simp only [if_neg hu]
            rw [gVal_eq (relC2 r) (relative r) ih, List.map_map]
            unfold gExact
            rw [← sum_map_mul]
            congr 1
            apply List.map_congr_left
            intro extra _
            simp only [Function.comp, Nat.mul_assoc]

noncomputable def getTotal2 (d r : Nat) : Nat :=
  childVal (relC2 r) (relative r) (absoluteInput d)

theorem getTotal2_eq (d r : Nat) : getTotal2 d r = total d r := by
  unfold getTotal2
  exact childVal_eq (relC2 r) (relative r) (relC2_eq r) (absoluteInput d)
def tabT : List (List Nat) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 620, 225, 27, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 87304, 87192, 36855, 7915, 882, 48, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26312976, 57435240, 58444767, 34435125, 12587820, 2931600, 437517, 41310, 2370, 75, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14616808192, 60478511040, 122824720116, 153796445095, 128618514477, 74677515864, 30764116700, 9107406153, 1950151572, 302280557, 33720354, 2667375],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13525751027392, 96212546526096, 346860150644700, 800457740515775, 1286155009185984, 1501297676306820, 1305944721542937, 861044729168115, 435494304809025],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 19385778269260800, 220716443548094400, 1301798459308709880, 5039930694167991360, 13959575258609912697, 28907676439184668230],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40739017561997799680, 702901008498298112640, 6383405726993645784000]]
def tabT2 : List (List Nat) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 15, 21, 12, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 105, 378, 666, 675, 225, 27, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 945, 6930, 26136, 65949, 109781, 90027, 36975, 7915, 882, 48, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10395, 135135, 918918, 4361721, 15580020, 40047888, 63338881, 59809860, 34602705, 12597900, 2931831, 437517, 41310, 2370, 75, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 135135, 2837835, 31351320, 245072646, 1504769076, 7401483972, 27910424325, 73778495220, 131024290671, 157012934283, 129429708147, 74808824094, 30777542450, 9108238023, 1950179922, 302280963, 33720354],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2027025, 64324260, 1075134060, 12759677658, 120790030266, 954363659130, 6288215844729, 33325171166425, 134307857613744, 395527983575475, 843266163229300, 1312632493357878, 1512972437943690, 1309647413094720, 861893389007280],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34459425, 1571349780, 37712394720, 642356679510, 8768922819426, 101610725919318, 1019209613663697, 8776427822636655, 63057183029710500, 363773894181765355, 1629873375154324965, 5583985308751920606, 14626265999425410546]]

def tvT (d r : Nat) : Nat := (tabT.getD d []).getD r 0

def T2v (d r : Nat) : Nat := (tabT2.getD d []).getD r 0

def ttT (d r : Nat) : Nat :=
  if d = 10 ∧ r = 31 then 9015138525356857259865 else T2v d r

/-! ## The totals, one degree per declaration -/

noncomputable def rowOK (d : Nat) : Bool :=
  (List.range 31).all fun r => getTotal2 d r == T2v d r

theorem row0 : rowOK 0 = true := by decide +kernel
theorem row1 : rowOK 1 = true := by decide +kernel
theorem row2 : rowOK 2 = true := by decide +kernel
theorem row3 : rowOK 3 = true := by decide +kernel
theorem row4 : rowOK 4 = true := by decide +kernel
theorem row5 : rowOK 5 = true := by decide +kernel
theorem row6 : rowOK 6 = true := by decide +kernel
theorem row7 : rowOK 7 = true := by decide +kernel
theorem row8 : rowOK 8 = true := by decide +kernel
theorem row9 : rowOK 9 = true := by decide +kernel

theorem tot10 : getTotal2 10 31 = 9015138525356857259865 := by decide +kernel

theorem TT_eq (d r : Nat) (h : (d ≤ 9 ∧ r ≤ 30) ∨ (d = 10 ∧ r = 31)) :
    total d r = ttT d r := by
  rcases h with ⟨hd, hr⟩ | ⟨hd, hr⟩
  · have hrow : rowOK d = true := by
      rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d
      · exact row0
      · exact row1
      · exact row2
      · exact row3
      · exact row4
      · exact row5
      · exact row6
      · exact row7
      · exact row8
      · exact row9
      · omega
    simp only [rowOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hrow
    have hne : ¬ (d = 10 ∧ r = 31) := by omega
    rw [ttT, if_neg hne, ← getTotal2_eq]
    exact hrow r (by omega)
  · subst hd; subst hr
    rw [← getTotal2_eq, tot10]
    rfl

/-! ## The irreducible counts -/

def formulaT (d r : Nat) : Nat :=
  if r = 0 then 0
  else
    ttT d r - ((properSplits d r).map fun (i, j) =>
      let other := ttT (d - (i.val + 1)) (r - (j.val + 1))
      if other = 0 then 0
      else choose (r - 1) j.val * tvT (i.val + 1) (j.val + 1) * other).sum

def checkAll : Bool :=
  ((List.range 10).all fun d => (List.range 31).all fun r => tvT d r == formulaT d r) &&
    (tvT 10 31 == formulaT 10 31)

theorem check_true : checkAll = true := by decide +kernel

theorem irr_eq : ∀ r d, ((d ≤ 9 ∧ r ≤ 30) ∨ (d = 10 ∧ r = 31)) →
    irreducible d r = tvT d r := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro d hdr
    have hc' : tvT d r = formulaT d r := by
      have h := check_true
      simp only [checkAll, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        beq_iff_eq] at h
      rcases hdr with ⟨hd, hr⟩ | ⟨hd, hr⟩
      · exact h.1 d (by omega) r (by omega)
      · subst hd; subst hr; exact h.2
    rw [hc', irreducible, formulaT]
    split
    · rfl
    · rename_i hr0
      rw [TT_eq d r hdr]
      congr 1
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨i, j⟩ := p
      have hj := j.isLt
      have hi := i.isLt
      have h1 : (d - (i.val + 1) ≤ 9 ∧ r - (j.val + 1) ≤ 30) ∨
          (d - (i.val + 1) = 10 ∧ r - (j.val + 1) = 31) := by omega
      have h2 : (i.val + 1 ≤ 9 ∧ j.val + 1 ≤ 30) ∨ (i.val + 1 = 10 ∧ j.val + 1 = 31) := by
        omega
      dsimp only
      rw [TT_eq _ _ h1, ih (j.val + 1) (by omega) (i.val + 1) h2]

end D53A171110

theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main := by
  refine ⟨?_, ?_, ?_⟩
  · show OMA.S_oeis_a171110.irreducible 8 25 = _
    rw [D53A171110.irr_eq 25 8 (by decide)]
    rfl
  · show OMA.S_oeis_a171110.irreducible 9 28 = _
    rw [D53A171110.irr_eq 28 9 (by decide)]
    rfl
  · show OMA.S_oeis_a171110.irreducible 10 31 = _
    rw [D53A171110.irr_eq 31 10 (by decide)]
    rfl
