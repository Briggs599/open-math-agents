import OMAStatements.S_mo_419199

/-! Own proof of mo-419199 (lane D240). -/
namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G1
variable (R : CommRingR)

theorem add_zero' (a : R.Carrier) : R.add a R.zero = a := by rw [R.add_comm]; exact R.zero_add a
theorem mul_one' (a : R.Carrier) : R.mul a R.one = a := by rw [R.mul_comm]; exact R.one_mul a
theorem right_distrib' (a b c : R.Carrier) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
theorem add_neg' (a : R.Carrier) : R.add a (R.neg a) = R.zero := by rw [R.add_comm]; exact R.add_left_neg a
theorem mul_zero' (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, add_zero']
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, ← R.add_assoc, R.add_left_neg, R.zero_add, R.zero_add] at h2
  exact h2
theorem zero_mul' (a : R.Carrier) : R.mul R.zero a = R.zero := by rw [R.mul_comm]; exact mul_zero' R a
theorem mul_left_comm' (a b c : R.Carrier) : R.mul a (R.mul b c) = R.mul b (R.mul a c) := by
  rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
theorem add_left_comm' (a b c : R.Carrier) : R.add a (R.add b c) = R.add b (R.add a c) := by
  rw [← R.add_assoc, R.add_comm a b, R.add_assoc]

theorem ringSum_append (l1 l2 : List R.Carrier) : ringSum R (l1 ++ l2) = R.add (ringSum R l1) (ringSum R l2) := by
  induction l1 with
  | nil => exact (R.zero_add _).symm
  | cons x xs ih => show R.add x (ringSum R (xs ++ l2)) = _; rw [ih, ← R.add_assoc]; rfl

theorem ringSum_mul_left (c : R.Carrier) (l : List R.Carrier) :
    R.mul c (ringSum R l) = ringSum R (l.map (R.mul c)) := by
  induction l with
  | nil => exact mul_zero' R c
  | cons x xs ih => show R.mul c (R.add x _) = R.add _ _; rw [R.left_distrib, ih]

theorem ringSum_map_add {α : Type} (f g : α → R.Carrier) (l : List α) :
    ringSum R (l.map fun x => R.add (f x) (g x)) = R.add (ringSum R (l.map f)) (ringSum R (l.map g)) := by
  induction l with
  | nil => exact (R.zero_add _).symm
  | cons x xs ih =>
    show R.add (R.add (f x) (g x)) (ringSum R (xs.map _)) = R.add (R.add (f x) _) (R.add (g x) _)
    rw [ih, R.add_assoc, R.add_assoc, add_left_comm' R (g x)]

theorem ringSum_congr {α : Type} (f g : α → R.Carrier) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    ringSum R (l.map f) = ringSum R (l.map g) := by
  rw [List.map_congr_left h]

theorem ringSum_zero {α : Type} (l : List α) : ringSum R (l.map fun _ => R.zero) = R.zero := by
  induction l with
  | nil => rfl
  | cons x xs ih => show R.add R.zero _ = _; rw [ih, R.zero_add]

theorem ringSum_flatMap {α β : Type} (f : α → List β) (g : β → R.Carrier) (l : List α) :
    ringSum R ((l.flatMap f).map g) = ringSum R (l.map fun a => ringSum R ((f a).map g)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.map_append, ringSum_append, ih]; rfl

theorem ringSum_swap {α β : Type} (F : α → β → R.Carrier) (l1 : List α) (l2 : List β) :
    ringSum R (l1.map fun a => ringSum R (l2.map fun b => F a b)) =
    ringSum R (l2.map fun b => ringSum R (l1.map fun a => F a b)) := by
  induction l1 with
  | nil => exact (ringSum_zero R l2).symm
  | cons x xs ih =>
    show R.add _ (ringSum R (xs.map _)) = _
    rw [ih, ← ringSum_map_add]; rfl

theorem ringSum_perm {l1 l2 : List R.Carrier} (h : l1.Perm l2) : ringSum R l1 = ringSum R l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => show R.add x _ = R.add x _; rw [ih]
  | swap x y l => show R.add y (R.add x _) = R.add x (R.add y _); rw [add_left_comm']
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem ringSum_filter {α : Type} (g : α → R.Carrier) (p : α → Bool) (hp : ∀ x, p x = false → g x = R.zero) :
    ∀ l : List α, ringSum R (l.map g) = ringSum R ((l.filter p).map g)
  | [] => rfl
  | x :: xs => by
    have ih := ringSum_filter g p hp xs
    cases hx : p x
    · rw [List.filter_cons_of_neg (by simp [hx])]
      show R.add (g x) _ = _; rw [hp x hx, R.zero_add, ih]
    · rw [List.filter_cons_of_pos (by simp [hx])]
      show R.add (g x) _ = R.add (g x) _; rw [ih]

theorem ringSum_supp {α : Type} (g : α → R.Carrier) (l1 l2 : List α) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (s1 : ∀ x, g x ≠ R.zero → x ∈ l1) (s2 : ∀ x, g x ≠ R.zero → x ∈ l2) :
    ringSum R (l1.map g) = ringSum R (l2.map g) := by
  classical
  let p : α → Bool := fun x => decide (g x ≠ R.zero)
  have hp : ∀ x, p x = false → g x = R.zero := fun x hx => by
    simp only [p, decide_eq_false_iff_not, Classical.not_not] at hx; exact hx
  rw [ringSum_filter R g p hp l1, ringSum_filter R g p hp l2]
  apply ringSum_perm
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup (h1.filter _) (h2.filter _)).mpr
  intro x
  simp only [List.mem_filter, p, decide_eq_true_eq]
  constructor
  · intro ⟨_, hx⟩; exact ⟨s2 x hx, hx⟩
  · intro ⟨_, hx⟩; exact ⟨s1 x hx, hx⟩

end G1
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G2
variable (R : CommRingR)

theorem ringPow_succ (a : R.Carrier) (n : Nat) : ringPow R a (n + 1) = R.mul a (ringPow R a n) := rfl

theorem zpow_succ (u v : R.Carrier) (huv : R.mul u v = R.one) :
    ∀ k : Int, ringZPow R u v (k + 1) = R.mul u (ringZPow R u v k)
  | Int.ofNat n => rfl
  | Int.negSucc 0 => by
    show R.one = R.mul u (R.mul v R.one); rw [mul_one', huv]
  | Int.negSucc (m + 1) => by
    show ringPow R v (m + 1) = R.mul u (R.mul v (ringPow R v (m + 1)))
    rw [← R.mul_assoc, huv, R.one_mul]

theorem zpow_pred (u v : R.Carrier) (huv : R.mul u v = R.one) (k : Int) :
    ringZPow R u v (k - 1) = R.mul v (ringZPow R u v k) := by
  have h := zpow_succ R u v huv (k - 1)
  rw [Int.sub_add_cancel] at h
  rw [h, ← R.mul_assoc, R.mul_comm v u, huv, R.one_mul]

theorem zpow_add_nat (u v : R.Carrier) (huv : R.mul u v = R.one) (m : Int) :
    ∀ n : Nat, ringZPow R u v (m + (n : Int)) = R.mul (ringZPow R u v m) (ringZPow R u v (n : Int))
  | 0 => by show ringZPow R u v (m + 0) = R.mul _ R.one; rw [Int.add_zero, mul_one']
  | n + 1 => by
    rw [show m + ((n + 1 : Nat) : Int) = (m + (n : Int)) + 1 by omega,
      show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega,
      zpow_succ R u v huv, zpow_succ R u v huv, zpow_add_nat u v huv m n, mul_left_comm']

theorem zpow_add_neg (u v : R.Carrier) (huv : R.mul u v = R.one) (m : Int) :
    ∀ n : Nat, ringZPow R u v (m + Int.negSucc n) = R.mul (ringZPow R u v m) (ringZPow R u v (Int.negSucc n))
  | 0 => by
    rw [show m + Int.negSucc 0 = m - 1 by omega, zpow_pred R u v huv]
    show _ = R.mul _ (R.mul v R.one); rw [mul_one', R.mul_comm]
  | n + 1 => by
    rw [show m + Int.negSucc (n + 1) = (m + Int.negSucc n) - 1 by omega,
      show Int.negSucc (n + 1) = Int.negSucc n - 1 by omega,
      zpow_pred R u v huv, zpow_pred R u v huv, zpow_add_neg u v huv m n, mul_left_comm']

theorem zpow_add (u v : R.Carrier) (huv : R.mul u v = R.one) (m : Int) :
    ∀ k : Int, ringZPow R u v (m + k) = R.mul (ringZPow R u v m) (ringZPow R u v k)
  | Int.ofNat n => zpow_add_nat R u v huv m n
  | Int.negSucc n => zpow_add_neg R u v huv m n

theorem foldr_mul_map {α : Type} (f g : α → R.Carrier) : ∀ l : List α,
    (l.map fun x => R.mul (f x) (g x)).foldr R.mul R.one =
    R.mul ((l.map f).foldr R.mul R.one) ((l.map g).foldr R.mul R.one)
  | [] => (R.one_mul _).symm
  | x :: xs => by
    simp only [List.map_cons, List.foldr_cons]
    rw [foldr_mul_map f g xs, R.mul_assoc, R.mul_assoc, mul_left_comm' R (g x)]

theorem evalWeight_add {n : Nat} (chi : UnramChar R n) (a b : Weight n) :
    evalWeight chi (weightAdd a b) = R.mul (evalWeight chi a) (evalWeight chi b) := by
  unfold evalWeight
  rw [← foldr_mul_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact zpow_add R _ _ (chi.mul_inv i) (a i) (b i)

theorem intListSum_map_add {α : Type} (f g : α → Int) : ∀ l : List α,
    intListSum (l.map fun x => f x + g x) = intListSum (l.map f) + intListSum (l.map g)
  | [] => rfl
  | x :: xs => by
    show f x + g x + intListSum (xs.map _) = (f x + intListSum (xs.map f)) + (g x + intListSum (xs.map g))
    rw [intListSum_map_add f g xs]; omega

theorem twoRho_add {n : Nat} (a b : Weight n) : twoRhoPair (weightAdd a b) = twoRhoPair a + twoRhoPair b := by
  unfold twoRhoPair
  rw [← intListSum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  exact Int.mul_add _ _ _

theorem add_sub_w {n : Nat} (mu a : Weight n) : weightAdd a (weightSub mu a) = mu := by
  funext i; show a i + (mu i - a i) = mu i; omega

theorem delta_split (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (mu a : Weight n) :
    deltaBHalf R qh qi mu = R.mul (deltaBHalf R qh qi a) (deltaBHalf R qh qi (weightSub mu a)) := by
  unfold deltaBHalf
  rw [← zpow_add R _ _ hq]
  congr 1
  have := twoRho_add a (weightSub mu a)
  rw [add_sub_w] at this
  omega

end G2
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G3
variable (R : CommRingR)

theorem eigen_eval (qh qi : R.Carrier) {n : Nat} (f : LaurentPoly R n) (chi : UnramChar R n) :
    heckeEigenval R qh qi f chi = lpEval (satakeTransform R qh qi f) chi := by
  unfold heckeEigenval lpEval sphericalVecVal
  show ringSum R (f.supp.map _) = ringSum R (f.supp.map _)
  apply ringSum_congr
  intro mu _
  show R.mul (f.coeff mu) (R.mul _ _) = R.mul (R.mul _ (f.coeff mu)) _
  rw [mul_left_comm', R.mul_assoc]

theorem satake_mul (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (f1 f2 : LaurentPoly R n) :
    lpEq (satakeTransform R qh qi (lpMul f1 f2))
      (lpMul (satakeTransform R qh qi f1) (satakeTransform R qh qi f2)) := by
  intro mu
  show R.mul (deltaBHalf R qh qi mu) (ringSum R (f1.supp.map _)) = ringSum R (f1.supp.map _)
  rw [ringSum_mul_left, List.map_map]
  apply ringSum_congr
  intro a _
  show R.mul (deltaBHalf R qh qi mu) (R.mul (f1.coeff a) (f2.coeff (weightSub mu a))) =
    R.mul (R.mul (deltaBHalf R qh qi a) (f1.coeff a)) (R.mul (deltaBHalf R qh qi (weightSub mu a)) (f2.coeff (weightSub mu a)))
  rw [delta_split R qh qi hq mu a, R.mul_assoc, R.mul_assoc, mul_left_comm' R (deltaBHalf R qh qi (weightSub mu a)) (f1.coeff a)]

theorem mem_dedupW {n : Nat} : ∀ (l : List (Weight n)) (w : Weight n), w ∈ l → w ∈ dedupWeights l
  | [], _, hm => absurd hm List.not_mem_nil
  | a :: as, w, hm => by
    dsimp only [dedupWeights]
    split
    · rename_i htrue
      cases List.mem_cons.mp hm with
      | inl hwa =>
        subst hwa
        rcases List.any_eq_true.mp htrue with ⟨u, hu_mem, hu_eq⟩
        have hwu : w = u := by
          funext i
          exact of_decide_eq_true (List.all_eq_true.mp hu_eq i (List.mem_finRange i))
        rw [hwu]; exact hu_mem
      | inr hwas => exact mem_dedupW as w hwas
    · cases List.mem_cons.mp hm with
      | inl hwa => rw [hwa]; exact List.mem_cons_self
      | inr hwas => exact List.mem_cons_of_mem a (mem_dedupW as w hwas)

theorem lpEval_mul {n : Nat} (p q : LaurentPoly R n) (chi : UnramChar R n) :
    lpEval (lpMul p q) chi = R.mul (lpEval p chi) (lpEval q chi) := by
  show ringSum R ((lpMul p q).supp.map fun mu => R.mul (ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub mu a)))) (evalWeight chi mu)) = _
  have step1 : ∀ mu, R.mul (ringSum R (p.supp.map fun a => R.mul (p.coeff a) (q.coeff (weightSub mu a)))) (evalWeight chi mu) =
      ringSum R (p.supp.map fun a => R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu)) := by
    intro mu
    rw [R.mul_comm, ringSum_mul_left, List.map_map]
    apply ringSum_congr; intro a _; exact R.mul_comm _ _
  rw [List.map_congr_left (fun mu _ => step1 mu)]
  rw [ringSum_swap R (fun mu a => R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu))]
  unfold lpEval
  rw [R.mul_comm, ringSum_mul_left, List.map_map]
  apply ringSum_congr
  intro a ha
  show _ = R.mul (lpEval q chi) (R.mul (p.coeff a) (evalWeight chi a))
  have hinj : ∀ b b' : Weight n, weightAdd a b = weightAdd a b' → b = b' := by
    intro b b' h; funext i; have := congrFun h i; simp only [weightAdd] at this; omega
  rw [ringSum_supp R (fun mu => R.mul (R.mul (p.coeff a) (q.coeff (weightSub mu a))) (evalWeight chi mu))
    (lpMul p q).supp (q.supp.map (weightAdd a)) (lpMul p q).supp_nodup (List.Pairwise.map (weightAdd a) (fun b b' hne heq => hne (hinj b b' heq)) q.supp_nodup) ?_ ?_]
  · rw [List.map_map]
    unfold lpEval
    rw [R.mul_comm (ringSum R _), ringSum_mul_left, List.map_map]
    apply ringSum_congr
    intro b _
    show R.mul (R.mul (p.coeff a) (q.coeff (weightSub (weightAdd a b) a))) (evalWeight chi (weightAdd a b)) =
      R.mul (R.mul (p.coeff a) (evalWeight chi a)) (R.mul (q.coeff b) (evalWeight chi b))
    have hb : weightSub (weightAdd a b) a = b := by funext i; show a i + b i - a i = b i; omega
    rw [hb, evalWeight_add, R.mul_assoc, R.mul_assoc, mul_left_comm' R (q.coeff b) (evalWeight chi a)]
  · intro mu hmu
    have hq : q.coeff (weightSub mu a) ≠ R.zero := by
      intro h0; apply hmu; show R.mul (R.mul _ (q.coeff (weightSub mu a))) _ = _
      rw [h0, mul_zero', zero_mul']
    apply mem_dedupW
    refine List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨weightSub mu a, q.supp_spec _ hq, add_sub_w mu a⟩⟩
  · intro mu hmu
    have hq : q.coeff (weightSub mu a) ≠ R.zero := by
      intro h0; apply hmu; show R.mul (R.mul _ (q.coeff (weightSub mu a))) _ = _
      rw [h0, mul_zero', zero_mul']
    exact List.mem_map.mpr ⟨weightSub mu a, q.supp_spec _ hq, add_sub_w mu a⟩

theorem part1 (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n : Nat) (f1 f2 : LaurentPoly R n) (chi : UnramChar R n) :
    heckeEigenval R qh qi f1 chi = lpEval (satakeTransform R qh qi f1) chi ∧
    lpEq (satakeTransform R qh qi (lpMul f1 f2)) (lpMul (satakeTransform R qh qi f1) (satakeTransform R qh qi f2)) ∧
    heckeEigenval R qh qi (lpMul f1 f2) chi = R.mul (heckeEigenval R qh qi f1 chi) (heckeEigenval R qh qi f2 chi) := by
  refine ⟨eigen_eval R qh qi f1 chi, satake_mul R qh qi hq f1 f2, ?_⟩
  rw [eigen_eval, eigen_eval, eigen_eval, ← lpEval_mul]
  show ringSum R ((lpMul f1 f2).supp.map _) = ringSum R ((lpMul f1 f2).supp.map _)
  apply ringSum_congr
  intro mu _
  show R.mul ((satakeTransform R qh qi (lpMul f1 f2)).coeff mu) _ = R.mul ((lpMul (satakeTransform R qh qi f1) (satakeTransform R qh qi f2)).coeff mu) _
  rw [satake_mul R qh qi hq f1 f2 mu]

end G3
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

def tl {n : Nat} (mu : Weight (n + 1)) : Weight n := fun i => mu i.succ

def zc {n : Nat} (mu : Weight n) : Nat := ((List.finRange n).filter fun i => decide (mu i = 0)).length

theorem ones_succ {n : Nat} (mu : Weight (n + 1)) :
    weightOnesCount mu = (if mu 0 = 1 then 1 else 0) + weightOnesCount (tl mu) := by
  unfold weightOnesCount
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  by_cases h : mu 0 = 1
  · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_map]; rw [Nat.add_comm]; rfl
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_map, Nat.zero_add]; rfl

theorem zc_succ {n : Nat} (mu : Weight (n + 1)) :
    zc mu = (if mu 0 = 0 then 1 else 0) + zc (tl mu) := by
  unfold zc
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  by_cases h : mu 0 = 0
  · simp only [h, decide_true, ↓reduceIte, List.length_cons, List.length_map]; rw [Nat.add_comm]; rfl
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, List.length_map, Nat.zero_add]; rfl

theorem sum_succ {n : Nat} (mu : Weight (n + 1)) :
    intListSum ((List.finRange (n + 1)).map mu) = mu 0 + intListSum ((List.finRange n).map (tl mu)) := by
  rw [List.finRange_succ, List.map_cons, List.map_map]; rfl

theorem intListSum_map_neg {α : Type} (f : α → Int) : ∀ l : List α,
    intListSum (l.map fun x => -f x) = - intListSum (l.map f)
  | [] => rfl
  | x :: xs => by
    show -f x + intListSum (xs.map _) = -(f x + intListSum (xs.map f))
    rw [intListSum_map_neg f xs]; omega

theorem twoRho_succ {n : Nat} (mu : Weight (n + 1)) :
    twoRhoPair mu = (n : Int) * mu 0 + twoRhoPair (tl mu) - intListSum ((List.finRange n).map (tl mu)) := by
  unfold twoRhoPair
  simp only [Int.ofNat_eq_natCast]
  rw [List.finRange_succ, List.map_cons, List.map_map]
  show (((n + 1 : Nat) : Int) - 1 - 2 * ((0 : Nat) : Int)) * mu 0 + intListSum _ = _
  have hfun : ((fun i : Fin (n + 1) => ((((n + 1 : Nat) : Int) - 1) - 2 * ((i.val : Nat) : Int)) * mu i) ∘ Fin.succ) =
      fun i : Fin n => ((((n : Nat) : Int) - 1) - 2 * ((i.val : Nat) : Int)) * tl mu i + (- tl mu i) := by
    funext i
    simp only [Function.comp, Fin.val_succ]
    rw [show (((n + 1 : Nat) : Int) - 1 - 2 * (((i.val + 1 : Nat)) : Int)) = ((((n : Nat) : Int) - 1) - 2 * ((i.val : Nat) : Int)) - 1 by omega,
      Int.sub_mul, Int.one_mul]
    rfl
  rw [hfun, intListSum_map_add, intListSum_map_neg]
  rw [show (((n + 1 : Nat) : Int) - 1 - 2 * ((0 : Nat) : Int)) = (n : Int) by omega]
  omega

theorem params_succ {n : Nat} (mu : Weight (n + 1)) :
    hermiteFreeParams mu = (if mu 0 = 1 then zc (tl mu) else 0) + hermiteFreeParams (tl mu) := by
  unfold hermiteFreeParams
  rw [List.finRange_succ, List.map_cons, List.foldr_cons, List.map_map]
  congr 1
  · by_cases h : mu 0 = 1
    · simp only [h, decide_true, if_true]
      rw [List.filter_cons, List.filter_map]
      simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_map]
      unfold zc
      congr 1
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
  · congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp]
    show (if decide (mu r.succ = 1) then _ else 0) = (if decide (tl mu r = 1) then _ else 0)
    by_cases h : mu r.succ = 1
    · have h' : tl mu r = 1 := h
      simp only [h, h', decide_true, if_true]
      rw [List.filter_cons, List.filter_map]
      simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_map]
      congr 1
      apply List.filter_congr
      intro c _
      simp only [Function.comp, Fin.val_succ, Nat.add_lt_add_iff_right]
      rfl
    · have h' : ¬ tl mu r = 1 := h
      simp only [h, h', decide_false, if_false, Bool.false_eq_true]

end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem zc_ones : ∀ (n : Nat) (mu : Weight n), (∀ i, mu i = 0 ∨ mu i = 1) → zc mu + weightOnesCount mu = n
  | 0, _, _ => rfl
  | n + 1, mu, h => by
    rw [zc_succ, ones_succ]
    have ih := zc_ones n (tl mu) (fun i => h i.succ)
    rcases h 0 with h0 | h0 <;> simp only [h0] <;> simp <;> omega

theorem sum_ones : ∀ (n : Nat) (mu : Weight n), (∀ i, mu i = 0 ∨ mu i = 1) →
    intListSum ((List.finRange n).map mu) = (weightOnesCount mu : Int)
  | 0, _, _ => rfl
  | n + 1, mu, h => by
    rw [sum_succ, ones_succ, sum_ones n (tl mu) (fun i => h i.succ)]
    rcases h 0 with h0 | h0 <;> simp only [h0] <;> simp <;> omega

theorem D_ident : ∀ (n : Nat) (mu : Weight n), (∀ i, mu i = 0 ∨ mu i = 1) →
    2 * (hermiteFreeParams mu : Int) - twoRhoPair mu = (weightOnesCount mu : Int) * ((n : Int) - weightOnesCount mu)
  | 0, mu, _ => by
    show 2 * ((0 : Nat) : Int) - intListSum [] = ((0 : Nat) : Int) * _
    simp [intListSum]
  | n + 1, mu, h => by
    have h' : ∀ i, tl mu i = 0 ∨ tl mu i = 1 := fun i => h i.succ
    have ih := D_ident n (tl mu) h'
    have hz := zc_ones n (tl mu) h'
    have hs := sum_ones n (tl mu) h'
    rw [params_succ, twoRho_succ, ones_succ, hs]
    generalize weightOnesCount (tl mu) = k at *
    generalize hermiteFreeParams (tl mu) = p at *
    generalize twoRhoPair (tl mu) = T at *
    rcases h 0 with h0 | h0
    · simp only [h0, show ¬ ((0 : Int) = 1) by decide, if_false, Int.mul_zero, Nat.zero_add]
      have e : (k : Int) * (((n + 1 : Nat) : Int) - k) = k * ((n : Int) - k) + k := by
        rw [show ((n + 1 : Nat) : Int) - k = ((n : Int) - k) + 1 by omega, Int.mul_add, Int.mul_one]
      rw [e]
      generalize (k : Int) * ((n : Int) - k) = X at *
      omega
    · simp only [h0, if_true, Int.mul_one]
      have hzc : (zc (tl mu) : Int) = (n : Int) - k := by omega
      have e : (((1 + k : Nat) : Int)) * (((n + 1 : Nat) : Int) - ((1 + k : Nat) : Int)) = k * ((n : Int) - k) + ((n : Int) - k) := by
        rw [show (((n + 1 : Nat) : Int) - ((1 + k : Nat) : Int)) = (n : Int) - k by omega,
          show ((1 + k : Nat) : Int) = (k : Int) + 1 by omega, Int.add_mul, Int.one_mul]
      rw [e]
      generalize (k : Int) * ((n : Int) - k) = X at *
      push_cast
      omega

end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G6
variable (R : CommRingR)

theorem wEq_iff {n : Nat} (a b : Weight n) : weightEqBool a b = true ↔ a = b := by
  constructor
  · intro h; funext i; exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
  · intro h; subst h; exact List.all_eq_true.mpr (fun i _ => decide_eq_true rfl)

theorem is01_of {n : Nat} (mu : Weight n) (h : isZeroOneWeight mu = true) : ∀ i, mu i = 0 ∨ mu i = 1 :=
  fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

theorem pow_eq_zpow (u v : R.Carrier) (m : Nat) : ringPow R u m = ringZPow R u v (m : Int) := rfl

theorem pow_sq (u : R.Carrier) : ∀ m : Nat, ringPow R (R.mul u u) m = ringPow R u (2 * m)
  | 0 => rfl
  | m + 1 => by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    show R.mul (R.mul u u) (ringPow R (R.mul u u) m) = R.mul u (R.mul u (ringPow R u (2 * m)))
    rw [pow_sq u m, R.mul_assoc]

theorem constMul_coeff {n : Nat} (c : R.Carrier) (p : LaurentPoly R n) (mu : Weight n) :
    (lpMul (lpConst R n c) p).coeff mu = R.mul c (p.coeff mu) := by
  show R.add (R.mul (if weightEqBool (weightZero n) (weightZero n) then c else R.zero) (p.coeff (weightSub mu (weightZero n)))) R.zero = _
  rw [(wEq_iff _ _).mpr rfl, if_pos rfl, add_zero']
  congr 2; funext i; show mu i - 0 = mu i; omega

theorem satake_Tk (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n k : Nat) (hk : k ≤ n) :
    lpEq (satakeTransform R qh qi (fundamentalHeckeTk R qh n k))
      (lpMul (lpConst R n (ringPow R qh (k * (n - k)))) (elemSym R n k)) := by
  intro mu
  rw [constMul_coeff]
  show R.mul (deltaBHalf R qh qi mu) (if isZeroOneWeight mu && decide (weightOnesCount mu = k) then
      ringPow R (R.mul qh qh) (hermiteFreeParams mu) else R.zero) =
    R.mul _ (if isZeroOneWeight mu && decide (weightOnesCount mu = k) then R.one else R.zero)
  split
  · rename_i hc
    have h01 := is01_of mu ((Bool.and_eq_true _ _).mp hc).1
    have hk' : weightOnesCount mu = k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
    have hD := D_ident n mu h01
    rw [hk'] at hD
    rw [mul_one', pow_sq, pow_eq_zpow R qh qi, pow_eq_zpow R qh qi]
    unfold deltaBHalf
    rw [← zpow_add R qh qi hq]
    congr 1
    rw [Int.natCast_mul, Int.natCast_mul, Int.ofNat_sub hk]
    generalize ((k : Nat) : Int) * (((n : Nat) : Int) - ((k : Nat) : Int)) = X at *
    omega
  · rw [mul_zero', mul_zero']


theorem perm_w {n : Nat} (w : WeylPerm n) : ((List.finRange n).map w.invFun).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_finRange n)).mpr
  · intro a
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨w.toFun a, w.left_inv a⟩
  · apply List.Pairwise.map w.invFun _ (List.nodup_finRange n)
    intro a b hne heq; apply hne
    rw [← w.right_inv a, ← w.right_inv b, heq]

theorem is01_weyl {n : Nat} (w : WeylPerm n) (mu : Weight n) : isZeroOneWeight (weylAct w mu) = isZeroOneWeight mu := by
  unfold isZeroOneWeight weylAct
  have e : (List.finRange n).all (fun i => decide (mu (w.invFun i) = 0 ∨ mu (w.invFun i) = 1)) =
      ((List.finRange n).map w.invFun).all (fun i => decide (mu i = 0 ∨ mu i = 1)) := by
    rw [List.all_map]; rfl
  rw [e]
  cases h1 : ((List.finRange n).map w.invFun).all (fun i => decide (mu i = 0 ∨ mu i = 1)) <;>
    cases h2 : (List.finRange n).all (fun i => decide (mu i = 0 ∨ mu i = 1))
  · rfl
  · exfalso
    have := List.all_eq_true.mp h2
    have h3 : ((List.finRange n).map w.invFun).all (fun i => decide (mu i = 0 ∨ mu i = 1)) = true :=
      List.all_eq_true.mpr (fun x hx => this x ((perm_w w).mem_iff.mp hx))
    rw [h1] at h3; exact Bool.false_ne_true h3
  · exfalso
    have := List.all_eq_true.mp h1
    have h3 : (List.finRange n).all (fun i => decide (mu i = 0 ∨ mu i = 1)) = true :=
      List.all_eq_true.mpr (fun x hx => this x ((perm_w w).mem_iff.mpr hx))
    rw [h2] at h3; exact Bool.false_ne_true h3
  · rfl

theorem ones_weyl {n : Nat} (w : WeylPerm n) (mu : Weight n) : weightOnesCount (weylAct w mu) = weightOnesCount mu := by
  unfold weightOnesCount weylAct
  have e : (List.finRange n).filter (fun i => decide (mu (w.invFun i) = 1)) =
      ((List.finRange n).filter ((fun i => decide (mu i = 1)) ∘ w.invFun)) := rfl
  rw [e, ← List.length_map (f := w.invFun), ← List.filter_map]
  exact ((perm_w w).filter _).length_eq

theorem elemSym_weyl {n k : Nat} (w : WeylPerm n) (mu : Weight n) :
    (elemSym R n k).coeff (weylAct w mu) = (elemSym R n k).coeff mu := by
  show (if isZeroOneWeight (weylAct w mu) && decide (weightOnesCount (weylAct w mu) = k) then R.one else R.zero) =
    (if isZeroOneWeight mu && decide (weightOnesCount mu = k) then R.one else R.zero)
  rw [is01_weyl, ones_weyl]

theorem weyl_Tk (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n k : Nat) (hk : k ≤ n) :
    IsWeylInv (satakeTransform R qh qi (fundamentalHeckeTk R qh n k)) := by
  intro w mu
  rw [satake_Tk R qh qi hq n k hk, satake_Tk R qh qi hq n k hk, constMul_coeff, constMul_coeff, elemSym_weyl]

theorem weyl_const {n : Nat} (w : WeylPerm n) (mu : Weight n) (c : Int) :
    weylAct w mu = (fun _ => c) ↔ mu = (fun _ => c) := by
  constructor
  · intro h; funext i; have := congrFun h (w.toFun i); simp only [weylAct, w.left_inv] at this; exact this
  · intro h; subst h; rfl

theorem weyl_det (qh qi : R.Carrier) (n : Nat) : IsWeylInv (satakeTransform R qh qi (detInv R n)) := by
  intro w mu
  show R.mul _ (if weightEqBool (weylAct w mu) (fun _ => -1) then R.one else R.zero) =
    R.mul _ (if weightEqBool mu (fun _ => -1) then R.one else R.zero)
  by_cases h : mu = fun _ => -1
  · have h' : weylAct w mu = fun _ => -1 := (weyl_const w mu (-1)).mpr h
    rw [h', h]
  · have h' : ¬ weylAct w mu = fun _ => -1 := fun e => h ((weyl_const w mu (-1)).mp e)
    have b1 : weightEqBool (weylAct w mu) (fun _ => -1) = false := by
      cases e : weightEqBool (weylAct w mu) (fun _ => -1)
      · rfl
      · exact absurd ((wEq_iff _ _).mp e) h'
    have b2 : weightEqBool mu (fun _ => -1) = false := by
      cases e : weightEqBool mu (fun _ => -1)
      · rfl
      · exact absurd ((wEq_iff _ _).mp e) h
    rw [b1, b2]; simp only [Bool.false_eq_true, if_false]; rw [mul_zero', mul_zero']

theorem sum_const : ∀ (n : Nat) (c : Int), intListSum ((List.finRange n).map fun _ => c) = (n : Int) * c
  | 0, c => by show (0 : Int) = _; simp
  | n + 1, c => by
    rw [sum_succ]
    show c + intListSum ((List.finRange n).map fun _ => c) = _
    rw [sum_const n c, show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega, Int.add_mul, Int.one_mul]; omega

theorem twoRho_const : ∀ (n : Nat) (c : Int), twoRhoPair (fun _ : Fin n => c) = 0
  | 0, _ => rfl
  | n + 1, c => by
    rw [twoRho_succ]
    show (n : Int) * c + twoRhoPair (fun _ : Fin n => c) - intListSum ((List.finRange n).map fun _ => c) = 0
    rw [twoRho_const n c, sum_const]; omega

theorem delta_const (qh qi : R.Carrier) (n : Nat) (c : Int) : deltaBHalf R qh qi (fun _ : Fin n => c) = R.one := by
  unfold deltaBHalf; rw [twoRho_const]; rfl

theorem mem_allZO : ∀ (m : Nat) (w : Weight m), (∀ i : Fin m, w i = 0 ∨ w i = 1) → w ∈ allZeroOneWeights m
  | 0, w, _ => by
    have hw : w = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    rw [hw]; exact List.mem_cons_self
  | m + 1, w, hw => by
    let w' : Weight m := fun i => w ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
    have hw' : w' ∈ allZeroOneWeights m := mem_allZO m w' fun i => hw ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
    dsimp only [allZeroOneWeights]
    cases hw ⟨m, Nat.lt_succ_self m⟩ with
    | inl h0 =>
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨w', hw', ?_⟩
      funext i
      if hi : i.val < m then
        rw [dif_pos hi]
      else
        rw [dif_neg hi]
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by show i.val = m; have := i.isLt; omega)
        rw [him, h0]
    | inr h1 =>
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨w', hw', ?_⟩
      funext i
      if hi : i.val < m then
        rw [dif_pos hi]
      else
        rw [dif_neg hi]
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by show i.val = m; have := i.isLt; omega)
        rw [him, h1]

theorem ones_all (n : Nat) : weightOnesCount (fun _ : Fin n => (1 : Int)) = n := by
  unfold weightOnesCount
  rw [List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl), List.length_finRange]

theorem zo_all (n : Nat) : isZeroOneWeight (fun _ : Fin n => (1 : Int)) = true :=
  List.all_eq_true.mpr (fun _ _ => decide_eq_true (Or.inr rfl))

theorem Tn_supp {n : Nat} (a : Weight n) (h : (isZeroOneWeight a && decide (weightOnesCount a = n)) = true) :
    a = fun _ => 1 := by
  have h01 := is01_of a ((Bool.and_eq_true _ _).mp h).1
  have hk : weightOnesCount a = n := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  have hz := zc_ones n a h01
  have hz0 : zc a = 0 := by omega
  funext i
  rcases h01 i with h0 | h1
  · exfalso
    unfold zc at hz0
    have := List.length_eq_zero_iff.mp hz0
    have hm : i ∈ (List.finRange n).filter (fun i => decide (a i = 0)) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true h0⟩
    rw [this] at hm; exact List.not_mem_nil hm
  · exact h1

theorem Tn_det (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n : Nat) :
    lpEq (lpMul (satakeTransform R qh qi (fundamentalHeckeTk R qh n n)) (satakeTransform R qh qi (detInv R n)))
      (lpConst R n R.one) := by
  intro mu
  let S1 := satakeTransform R qh qi (fundamentalHeckeTk R qh n n)
  let S2 := satakeTransform R qh qi (detInv R n)
  have hone : S1.coeff (fun _ => 1) = R.one := by
    show (satakeTransform R qh qi (fundamentalHeckeTk R qh n n)).coeff _ = _
    rw [satake_Tk R qh qi hq n n (Nat.le_refl n), constMul_coeff, Nat.sub_self, Nat.mul_zero]
    show R.mul R.one (if isZeroOneWeight (fun _ : Fin n => (1 : Int)) && decide (weightOnesCount (fun _ : Fin n => (1 : Int)) = n) then R.one else R.zero) = R.one
    rw [zo_all, ones_all]; simp only [decide_true, Bool.and_self, if_true]; exact R.one_mul _
  have hsupp : ∀ a, R.mul (S1.coeff a) (S2.coeff (weightSub mu a)) ≠ R.zero → a = fun _ => 1 := by
    intro a ha
    apply Tn_supp a
    cases hc : (isZeroOneWeight a && decide (weightOnesCount a = n))
    · exfalso; apply ha
      show R.mul (R.mul _ (if isZeroOneWeight a && decide (weightOnesCount a = n) then _ else R.zero)) _ = _
      rw [hc]; simp only [Bool.false_eq_true, if_false]; rw [mul_zero', zero_mul']
    · rfl
  show ringSum R (S1.supp.map fun a => R.mul (S1.coeff a) (S2.coeff (weightSub mu a))) = _
  rw [ringSum_supp R (fun a => R.mul (S1.coeff a) (S2.coeff (weightSub mu a))) S1.supp [fun _ => 1] S1.supp_nodup
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_]
  · show R.add (R.mul (S1.coeff (fun _ => 1)) (S2.coeff (weightSub mu (fun _ => 1)))) R.zero = _
    rw [hone, R.one_mul, add_zero']
    show R.mul (deltaBHalf R qh qi (weightSub mu (fun _ => 1))) (if weightEqBool (weightSub mu (fun _ => 1)) (fun _ => -1) then R.one else R.zero) =
      (if weightEqBool mu (weightZero n) then R.one else R.zero)
    by_cases hm : mu = weightZero n
    · have e : weightSub mu (fun _ => 1) = fun _ => -1 := by
        funext i; rw [hm]; show (0 : Int) - 1 = -1; rfl
      rw [e, (wEq_iff _ _).mpr rfl, (wEq_iff _ _).mpr hm, if_pos rfl, delta_const, R.one_mul]
    · have e : ¬ weightSub mu (fun _ => 1) = fun _ => -1 := by
        intro h; apply hm; funext i; have := congrFun h i; simp only [weightSub] at this; show mu i = 0; omega
      have b1 : weightEqBool (weightSub mu (fun _ => 1)) (fun _ => -1) = false := by
        cases c : weightEqBool (weightSub mu (fun _ => 1)) (fun _ => -1)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) e
      have b2 : weightEqBool mu (weightZero n) = false := by
        cases c : weightEqBool mu (weightZero n)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) hm
      rw [b1, b2]; simp only [Bool.false_eq_true, if_false]; rw [mul_zero']
  · intro a ha
    apply S1.supp_spec
    intro h0; apply ha; rw [h0, zero_mul']
  · intro a ha
    rw [hsupp a ha]; exact List.mem_cons_self

theorem part2 (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n k : Nat) (hk : k ≤ n) :
    lpEq (satakeTransform R qh qi (fundamentalHeckeTk R qh n k))
      (lpMul (lpConst R n (ringPow R qh (k * (n - k)))) (elemSym R n k)) ∧
    IsWeylInv (satakeTransform R qh qi (fundamentalHeckeTk R qh n k)) ∧
    IsWeylInv (satakeTransform R qh qi (detInv R n)) ∧
    lpEq (lpMul (satakeTransform R qh qi (fundamentalHeckeTk R qh n n)) (satakeTransform R qh qi (detInv R n)))
      (lpConst R n R.one) :=
  ⟨satake_Tk R qh qi hq n k hk, weyl_Tk R qh qi hq n k hk, weyl_det R qh qi n, Tn_det R qh qi hq n⟩

end G6
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G7
variable (R : CommRingR)

theorem lcs_coeff (qh qi : R.Carrier) {n : Nat} (B : Weight n → LaurentPoly R n) (mu : Weight n) :
    ∀ terms : List (Weight n × R.Carrier),
    (linearCombSatake R qh qi B terms).coeff mu =
      ringSum R (terms.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff mu))
  | [] => by
    show (if weightEqBool mu (weightZero n) then R.zero else R.zero) = R.zero
    split <;> rfl
  | tc :: rest => by
    show R.add ((lpMul (lpConst R n tc.2) (satakeTransform R qh qi (B tc.1))).coeff mu)
      ((linearCombSatake R qh qi B rest).coeff mu) = _
    rw [constMul_coeff, lcs_coeff qh qi B mu rest]; rfl

-- prefix sums
theorem intListSum_map_ite {n : Nat} (mu : Weight n) (r : Nat) (hr : r < n) :
    prefixSum mu (r + 1) = prefixSum mu r + mu ⟨r, hr⟩ := by
  unfold prefixSum
  have : ∀ l : List (Fin n), l.Nodup →
      intListSum (l.map fun i => if i.val < r + 1 then mu i else 0) =
      intListSum (l.map fun i => if i.val < r then mu i else 0) + (if (⟨r, hr⟩ : Fin n) ∈ l then mu ⟨r, hr⟩ else 0) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hl).1
      have ih := ih (List.nodup_cons.mp hl).2
      show (if x.val < r + 1 then mu x else 0) + intListSum (xs.map _) =
        ((if x.val < r then mu x else 0) + intListSum (xs.map _)) + _
      rw [ih]
      by_cases hxr : x = ⟨r, hr⟩
      · subst hxr
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, if_true, if_false, List.mem_cons, true_or, hx]
        omega
      · have hxv : x.val ≠ r := fun e => hxr (Fin.ext e)
        have e1 : ((⟨r, hr⟩ : Fin n) ∈ x :: xs) ↔ ((⟨r, hr⟩ : Fin n) ∈ xs) := by
          simp only [List.mem_cons]; constructor
          · intro h; rcases h with h | h
            · exact absurd h.symm hxr
            · exact h
          · intro h; exact Or.inr h
        by_cases h1 : x.val < r
        · simp only [h1, Nat.lt_succ_of_lt h1, if_true, e1]; omega
        · have h2 : ¬ x.val < r + 1 := by omega
          simp only [h1, h2, if_false, e1]; omega
  rw [this _ (List.nodup_finRange n)]
  simp only [List.mem_finRange, if_true]

theorem prefix_ext {n : Nat} (a b : Weight n) (h : ∀ r, r ≤ n → prefixSum a r = prefixSum b r) : a = b := by
  funext i
  have h1 := intListSum_map_ite a i.val i.isLt
  have h2 := intListSum_map_ite b i.val i.isLt
  rw [h i.val (Nat.le_of_lt i.isLt), h (i.val + 1) i.isLt] at h1
  have : a ⟨i.val, i.isLt⟩ = b ⟨i.val, i.isLt⟩ := by omega
  exact this

def potF {n : Nat} (mu : Weight n) : Int := intListSum ((List.range (n + 1)).map fun r => prefixSum mu r)

theorem intListSum_le {α : Type} (f g : α → Int) : ∀ l : List α, (∀ x ∈ l, f x ≤ g x) →
    intListSum (l.map f) ≤ intListSum (l.map g)
  | [], _ => Int.le_refl _
  | x :: xs, h => by
    show f x + intListSum (xs.map f) ≤ g x + intListSum (xs.map g)
    have := intListSum_le f g xs (fun z hz => h z (List.mem_cons_of_mem x hz)); have := h x List.mem_cons_self; omega

theorem intListSum_lt {α : Type} (f g : α → Int) : ∀ l : List α, (∀ x ∈ l, f x ≤ g x) →
    ∀ y ∈ l, f y < g y → intListSum (l.map f) < intListSum (l.map g)
  | [], _, y, hy, _ => absurd hy List.not_mem_nil
  | x :: xs, h, y, hy, hlt => by
    show f x + intListSum (xs.map f) < g x + intListSum (xs.map g)
    have hle : ∀ z ∈ xs, f z ≤ g z := fun z hz => h z (List.mem_cons_of_mem x hz)
    rcases List.mem_cons.mp hy with e | e
    · subst e; have := intListSum_le f g xs hle; omega
    · have := intListSum_lt f g xs hle y e hlt; have := h x List.mem_cons_self; omega

theorem potF_lt {n : Nat} (a b : Weight n) (hab : DomLe a b) (hne : a ≠ b) : potF a < potF b := by
  have : ∃ r, r ≤ n ∧ prefixSum a r ≠ prefixSum b r := by
    apply Classical.byContradiction
    intro hc
    apply hne; apply prefix_ext
    intro r hr
    apply Classical.byContradiction; intro h'; exact hc ⟨r, hr, h'⟩
  rcases this with ⟨r, hr, hne'⟩
  apply intListSum_lt (fun r => prefixSum a r) (fun r => prefixSum b r) _
    (fun x hx => hab.1 x (by have := List.mem_range.mp hx; omega)) r (List.mem_range.mpr (by omega))
  have := hab.1 r hr; show prefixSum a r < prefixSum b r; omega

theorem argmax_ex {α : Type} (F : α → Int) : ∀ l : List α, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, F y ≤ F x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]; exact Int.le_refl _⟩
  | x :: y :: ys, _ => by
    rcases argmax_ex F (y :: ys) (List.cons_ne_nil y ys) with ⟨z, hz, hmax⟩
    by_cases hc : F x ≤ F z
    · refine ⟨z, List.mem_cons_of_mem x hz, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | e
      · rw [e]; exact hc
      · exact hmax w e
    · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | e
      · rw [e]; exact Int.le_refl _
      · have := hmax w e; omega

theorem ringSum_append_map {α : Type} (f : α → R.Carrier) (l1 l2 : List α) :
    ringSum R ((l1 ++ l2).map f) = R.add (ringSum R (l1.map f)) (ringSum R (l2.map f)) := by
  rw [List.map_append, ringSum_append]

theorem ringSum_zero_of {α : Type} (f : α → R.Carrier) : ∀ l : List α, (∀ x ∈ l, f x = R.zero) → ringSum R (l.map f) = R.zero
  | [], _ => rfl
  | x :: xs, h => by
    show R.add (f x) _ = _
    rw [h x List.mem_cons_self, ringSum_zero_of f xs (fun y hy => h y (List.mem_cons_of_mem x hy)), R.zero_add]

theorem cancel_unit (c u v : R.Carrier) (huv : R.mul u v = R.one) (h : R.mul c u = R.zero) : c = R.zero := by
  have : R.mul (R.mul c u) v = R.mul R.zero v := congrArg (fun t => R.mul t v) h
  rw [R.mul_assoc, huv, mul_one', zero_mul'] at this
  exact this

theorem key4a (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (B : Weight n → LaurentPoly R n)
    (hB : IsDominanceTriangular R qh qi B) : ∀ (m : Nat) (terms : List (Weight n × R.Carrier)), terms.length ≤ m →
    (terms.map Prod.fst).Nodup → (∀ tc ∈ terms, IsDom tc.1) →
    (∀ mu, ringSum R (terms.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff mu)) = R.zero) →
    ∀ tc ∈ terms, tc.2 = R.zero
  | 0, terms, hl, _, _, _ => by
    intro tc htc
    have : terms = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this] at htc; exact absurd htc List.not_mem_nil
  | m + 1, terms, hl, hnd, hdom, hz => by
    by_cases hnil : terms = []
    · intro tc htc; rw [hnil] at htc; exact absurd htc List.not_mem_nil
    rcases argmax_ex (fun tc : Weight n × R.Carrier => potF tc.1) terms hnil with ⟨lam, hlam, hmax⟩
    rcases List.append_of_mem hlam with ⟨l1, l2, hsplit⟩
    have hnd' : ((l1 ++ lam :: l2).map Prod.fst).Nodup := by rw [← hsplit]; exact hnd
    rw [List.map_append, List.map_cons] at hnd'
    have hne : ∀ t ∈ l1 ++ l2, t.1 ≠ lam.1 := by
      intro t ht e
      rcases List.mem_append.mp ht with h1 | h2
      · have hd := (List.nodup_append.mp hnd').2.2
        exact hd t.1 (List.mem_map_of_mem h1) lam.1 List.mem_cons_self e
      · have hd := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
        exact hd (e ▸ List.mem_map_of_mem h2)
    have hsub : ∀ t ∈ l1 ++ l2, t ∈ terms := by
      intro t ht; rw [hsplit]
      rcases List.mem_append.mp ht with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    have hoff : ∀ t ∈ l1 ++ l2, R.mul t.2 ((satakeTransform R qh qi (B t.1)).coeff lam.1) = R.zero := by
      intro t ht
      apply Classical.byContradiction
      intro hnz
      have hc : (satakeTransform R qh qi (B t.1)).coeff lam.1 ≠ R.zero := by
        intro h0; apply hnz; rw [h0, mul_zero']
      have hdle := (hB t.1 (hdom t (hsub t ht))).1 lam.1 hc
      have hlt := potF_lt lam.1 t.1 hdle (fun e => hne t ht e.symm)
      have := hmax t (hsub t ht)
      omega
    have hc0 : lam.2 = R.zero := by
      have h := hz lam.1
      rw [hsplit, List.map_append, List.map_cons, ringSum_append] at h
      have z1 := ringSum_zero_of R _ l1 (fun t ht => hoff t (List.mem_append_left _ ht))
      have z2 := ringSum_zero_of R _ l2 (fun t ht => hoff t (List.mem_append_right _ ht))
      show lam.2 = R.zero
      have h' : R.add (ringSum R (l1.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff lam.1)))
        (R.add (R.mul lam.2 ((satakeTransform R qh qi (B lam.1)).coeff lam.1))
          (ringSum R (l2.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff lam.1)))) = R.zero := h
      rw [z1, z2, R.zero_add, add_zero', (hB lam.1 (hdom lam hlam)).2] at h'
      have hinv : R.mul (ringZPow R qh qi (twoRhoPair lam.1)) (ringZPow R qh qi (- twoRhoPair lam.1)) = R.one := by
        rw [← zpow_add R qh qi hq, Int.add_right_neg]; rfl
      exact cancel_unit R _ _ _ hinv h'
    have hrest := key4a qh qi hq B hB m (l1 ++ l2) (by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this ⊢; omega)
      (by rw [List.map_append]; exact List.nodup_append.mpr ⟨(List.nodup_append.mp hnd').1,
            (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2,
            fun a ha b hb => (List.nodup_append.mp hnd').2.2 a ha b (List.mem_cons_of_mem _ hb)⟩)
      (fun t ht => hdom t (hsub t ht))
      (by
        intro mu
        have h := hz mu
        rw [hsplit, List.map_append, List.map_cons, ringSum_append] at h
        rw [ringSum_append_map]
        have h' : R.add (ringSum R (l1.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff mu)))
          (R.add (R.mul lam.2 ((satakeTransform R qh qi (B lam.1)).coeff mu))
            (ringSum R (l2.map fun tc => R.mul tc.2 ((satakeTransform R qh qi (B tc.1)).coeff mu)))) = R.zero := h
        rw [hc0, zero_mul', R.zero_add] at h'
        exact h')
    intro tc htc
    rw [hsplit] at htc
    rcases List.mem_append.mp htc with h1 | h2
    · exact hrest tc (List.mem_append_left _ h1)
    · rcases List.mem_cons.mp h2 with e | e
      · rw [e]; exact hc0
      · exact hrest tc (List.mem_append_right _ e)

theorem part4a (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n : Nat) (B : Weight n → LaurentPoly R n)
    (hB : IsDominanceTriangular R qh qi B) (terms : List (Weight n × R.Carrier))
    (hnd : (terms.map Prod.fst).Nodup) (hdom : ∀ tc ∈ terms, IsDom tc.1)
    (hz : lpEq (linearCombSatake R qh qi B terms) (lpConst R n R.zero)) : ∀ tc ∈ terms, tc.2 = R.zero := by
  apply key4a R qh qi hq B hB terms.length terms (Nat.le_refl _) hnd hdom
  intro mu
  rw [← lcs_coeff, hz mu]
  show (if weightEqBool mu (weightZero n) then R.zero else R.zero) = R.zero
  split <;> rfl

end G7
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G8
variable (R : CommRingR)

theorem w2_ext (a b : Weight 2) : a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · intro ⟨h0, h1⟩; funext i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1

theorem twoRho2 (mu : Weight 2) : twoRhoPair mu = mu 0 - mu 1 := by
  rw [twoRho_succ, twoRho_succ]
  show (1 : Int) * mu 0 + ((0 : Int) * mu 1 + twoRhoPair (tl (tl mu)) - intListSum ((List.finRange 0).map (tl (tl mu)))) -
    intListSum ((List.finRange 1).map (tl mu)) = mu 0 - mu 1
  rw [sum_succ]
  show (1 : Int) * mu 0 + ((0 : Int) * mu 1 + 0 - 0) - (mu 1 + 0) = mu 0 - mu 1
  omega

theorem e1_char (x : Weight 2) : (elemSym R 2 1).coeff x =
    if (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) then R.one else R.zero := by
  show (if isZeroOneWeight x && decide (weightOnesCount x = 1) then R.one else R.zero) = _
  have h1 : weightOnesCount x = (if x 0 = 1 then 1 else 0) + ((if x 1 = 1 then 1 else 0) + 0) := by
    rw [ones_succ, ones_succ]; rfl
  have h2 : isZeroOneWeight x = (decide (x 0 = 0 ∨ x 0 = 1) && (decide (x 1 = 0 ∨ x 1 = 1) && true)) := rfl
  rw [h1, h2]
  by_cases a0 : x 0 = 0 <;> by_cases a1 : x 0 = 1 <;> by_cases b0 : x 1 = 0 <;> by_cases b1 : x 1 = 1 <;>
    simp [a0, a1, b0, b1] <;> omega

theorem e2_char (x : Weight 2) : (elemSym R 2 2).coeff x =
    if x 0 = 1 ∧ x 1 = 1 then R.one else R.zero := by
  show (if isZeroOneWeight x && decide (weightOnesCount x = 2) then R.one else R.zero) = _
  have h1 : weightOnesCount x = (if x 0 = 1 then 1 else 0) + ((if x 1 = 1 then 1 else 0) + 0) := by
    rw [ones_succ, ones_succ]; rfl
  have h2 : isZeroOneWeight x = (decide (x 0 = 0 ∨ x 0 = 1) && (decide (x 1 = 0 ∨ x 1 = 1) && true)) := rfl
  rw [h1, h2]
  by_cases a0 : x 0 = 0 <;> by_cases a1 : x 0 = 1 <;> by_cases b0 : x 1 = 0 <;> by_cases b1 : x 1 = 1 <;>
    simp [a0, a1, b0, b1] <;> omega

end G8
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G9
variable (R : CommRingR)

theorem neg_add' (a b : R.Carrier) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    rw [R.add_assoc, add_left_comm' R b, ← R.add_assoc a, add_neg', R.zero_add, add_neg']
  calc R.neg (R.add a b) = R.add (R.neg (R.add a b)) (R.add (R.add a b) (R.add (R.neg a) (R.neg b))) := by rw [h, add_zero']
    _ = R.add (R.neg a) (R.neg b) := by rw [← R.add_assoc, R.add_left_neg, R.zero_add]

def w10 : Weight 2 := fun i => if i.val = 0 then 1 else 0
def w01 : Weight 2 := fun i => if i.val = 0 then 0 else 1

theorem wEqB2 (mu v : Weight 2) : weightEqBool mu v = decide (mu 0 = v 0 ∧ mu 1 = v 1) := by
  cases h : weightEqBool mu v
  · symm; apply decide_eq_false; intro hc; have := (wEq_iff mu v).mpr ((w2_ext mu v).mpr hc); rw [h] at this; exact Bool.false_ne_true this
  · symm; apply decide_eq_true; exact (w2_ext mu v).mp ((wEq_iff mu v).mp h)

theorem S21_coeff (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (x : Weight 2) :
    (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1)).coeff x = R.mul qh ((elemSym R 2 1).coeff x) := by
  rw [satake_Tk R qh qi hq 2 1 (by decide), constMul_coeff]
  show R.mul (R.mul qh R.one) _ = _; rw [mul_one']

theorem S22_coeff (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (x : Weight 2) :
    (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 2)).coeff x = (elemSym R 2 2).coeff x := by
  rw [satake_Tk R qh qi hq 2 2 (by decide), constMul_coeff]
  exact R.one_mul _

theorem SS_coeff (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (mu : Weight 2) :
    (lpMul (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1)) (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1))).coeff mu =
    R.add (R.mul (R.mul qh ((elemSym R 2 1).coeff w10)) (R.mul qh ((elemSym R 2 1).coeff (weightSub mu w10))))
      (R.add (R.mul (R.mul qh ((elemSym R 2 1).coeff w01)) (R.mul qh ((elemSym R 2 1).coeff (weightSub mu w01)))) R.zero) := by
  let S1 := satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1)
  show ringSum R (S1.supp.map fun a => R.mul (S1.coeff a) (S1.coeff (weightSub mu a))) = _
  have hne : w10 ≠ w01 := by intro h; have := congrFun h 0; simp [w10, w01] at this
  rw [ringSum_supp R (fun a => R.mul (S1.coeff a) (S1.coeff (weightSub mu a))) S1.supp [w10, w01] S1.supp_nodup
    (List.nodup_cons.mpr ⟨by simp [hne], List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩) ?_ ?_]
  · show R.add (R.mul (S1.coeff w10) (S1.coeff (weightSub mu w10))) (R.add (R.mul (S1.coeff w01) (S1.coeff (weightSub mu w01))) R.zero) = _
    simp only [S1, S21_coeff R qh qi hq]
  · intro a ha; apply S1.supp_spec; intro h0; apply ha; show R.mul (S1.coeff a) _ = _; rw [h0, zero_mul']
  · intro a ha
    have h1 : S1.coeff a ≠ R.zero := by intro h0; apply ha; show R.mul (S1.coeff a) _ = _; rw [h0, zero_mul']
    simp only [S1, S21_coeff R qh qi hq, e1_char] at h1
    by_cases c : (a 0 = 1 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 1)
    · rcases c with c | c
      · have : a = w10 := (w2_ext a w10).mpr ⟨c.1, c.2⟩
        rw [this]; exact List.mem_cons_self
      · have : a = w01 := (w2_ext a w01).mpr ⟨c.1, c.2⟩
        rw [this]; exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [if_neg c, mul_zero'] at h1; exact absurd rfl h1

theorem part4b (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) :
    lpEq (satakeTransform R qh qi (gl2HeckeT20 R qh))
      (lpAdd
        (lpMul (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1))
               (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 1)))
        (lpMul (lpConst R 2 (R.neg (R.add (R.mul qh qh) R.one)))
               (satakeTransform R qh qi (fundamentalHeckeTk R qh 2 2)))) := by
  intro mu
  show R.mul (deltaBHalf R qh qi mu) _ = R.add _ _
  rw [SS_coeff R qh qi hq, constMul_coeff, S22_coeff R qh qi hq]
  have hg : (gl2HeckeT20 R qh).coeff mu = if weightEqBool mu (fun i => if i.val = 0 then 2 else 0) then
      R.mul (R.mul qh qh) (R.mul qh qh) else if weightEqBool mu (fun _ => 1) then R.add (R.mul qh qh) (R.neg R.one)
      else if weightEqBool mu (fun i => if i.val = 0 then 0 else 2) then R.one else R.zero := rfl
  rw [hg]
  unfold deltaBHalf
  rw [twoRho2, wEqB2, wEqB2, wEqB2, e1_char, e1_char, e1_char, e1_char, e2_char]
  simp only [w10, w01, weightSub, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, decide_eq_true_eq,
    Int.sub_zero, show (1 : Nat) = 0 ↔ False by decide]
  simp only [and_true, true_and, true_or, or_true, show ((1 : Int) = 0) ↔ False by decide,
    show ((0 : Int) = 1) ↔ False by decide, and_false, false_and, false_or, or_false, ↓reduceIte]
  by_cases c1 : mu 0 = 2 ∧ mu 1 = 0
  · rw [c1.1, c1.2]
    simp +decide only [↓reduceIte]
    rw [show (-(2 - 0) : Int) = Int.negSucc 1 by decide]
    show R.mul (R.mul qi (R.mul qi R.one)) _ = _
    simp only [mul_one', mul_zero', add_zero']
    have : Std.Associative R.mul := ⟨R.mul_assoc⟩
    have : Std.Commutative R.mul := ⟨R.mul_comm⟩
    calc R.mul (R.mul qi qi) (R.mul (R.mul qh qh) (R.mul qh qh))
        = R.mul (R.mul qh qi) (R.mul (R.mul qh qi) (R.mul qh qh)) := by ac_rfl
      _ = R.mul qh qh := by rw [hq, R.one_mul, R.one_mul]
  by_cases c2 : mu 0 = 1 ∧ mu 1 = 1
  · rw [c2.1, c2.2]
    simp +decide only [↓reduceIte]
    rw [show (-(1 - 1) : Int) = 0 by decide]
    show R.mul R.one _ = _
    simp only [mul_one', add_zero', R.one_mul]
    rw [neg_add' R, R.add_assoc, ← R.add_assoc (R.mul qh qh) (R.neg (R.mul qh qh)) (R.neg R.one), add_neg', R.zero_add]
  by_cases c3 : mu 0 = 0 ∧ mu 1 = 2
  · rw [c3.1, c3.2]
    simp +decide only [↓reduceIte]
    rw [show (-(0 - 2) : Int) = 2 by decide]
    show R.mul (R.mul qh (R.mul qh R.one)) R.one = _
    simp only [mul_one', mul_zero', add_zero', R.zero_add]
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg (by omega), if_neg (by omega), if_neg c2]
  simp only [mul_zero', add_zero']

end G9
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem parts124 :
    (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n : Nat) (f1 f2 : LaurentPoly R n) (chi : UnramChar R n),
        heckeEigenval R qhalf qhalf_inv f1 chi =
          lpEval (satakeTransform R qhalf qhalf_inv f1) chi ∧
        lpEq (satakeTransform R qhalf qhalf_inv (lpMul f1 f2))
          (lpMul (satakeTransform R qhalf qhalf_inv f1) (satakeTransform R qhalf qhalf_inv f2)) ∧
        heckeEigenval R qhalf qhalf_inv (lpMul f1 f2) chi =
          R.mul (heckeEigenval R qhalf qhalf_inv f1 chi)
            (heckeEigenval R qhalf qhalf_inv f2 chi)) ∧
    (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n k : Nat), k ≤ n →
        lpEq (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k))
          (lpMul (lpConst R n (ringPow R qhalf (k * (n - k)))) (elemSym R n k)) ∧
        IsWeylInv (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k)) ∧
        IsWeylInv (satakeTransform R qhalf qhalf_inv (detInv R n)) ∧
        lpEq (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n n))
              (satakeTransform R qhalf qhalf_inv (detInv R n)))
          (lpConst R n R.one)) ∧
    ((∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n : Nat) (B : Weight n → LaurentPoly R n),
        IsDominanceTriangular R qhalf qhalf_inv B →
        ∀ (terms : List (Weight n × R.Carrier)),
          (terms.map Prod.fst).Nodup →
          (∀ tc ∈ terms, IsDom tc.1) →
          lpEq (linearCombSatake R qhalf qhalf_inv B terms) (lpConst R n R.zero) →
          ∀ tc ∈ terms, tc.2 = R.zero) ∧
     (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      lpEq (satakeTransform R qhalf qhalf_inv (gl2HeckeT20 R qhalf))
        (lpAdd
          (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1))
                 (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1)))
          (lpMul (lpConst R 2 (R.neg (R.add (R.mul qhalf qhalf) R.one)))
                 (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 2)))))) :=
  ⟨fun R qh qi hq n f1 f2 chi => part1 R qh qi hq n f1 f2 chi,
   fun R qh qi hq n k hk => part2 R qh qi hq n k hk,
   fun R qh qi hq n B hB terms hnd hdom hz => part4a R qh qi hq n B hB terms hnd hdom hz,
   fun R qh qi hq => part4b R qh qi hq⟩

end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G11
variable (R : CommRingR)

theorem sub_congr {n : Nat} {gens : List (LaurentPoly R n)} {p q : LaurentPoly R n}
    (hp : InSubalg R n gens p) (h : lpEq q p) : InSubalg R n gens q := by
  cases hp with
  | const c _ hc => exact InSubalg.const c q (fun mu => (h mu).trans (hc mu))
  | gen g hg _ hc => exact InSubalg.gen g hg q (fun mu => (h mu).trans (hc mu))
  | add h1 h2 hr => exact InSubalg.add h1 h2 (fun mu => (h mu).trans (hr mu))
  | mul h1 h2 hr => exact InSubalg.mul h1 h2 (fun mu => (h mu).trans (hr mu))

theorem sub_scale {n : Nat} {gens : List (LaurentPoly R n)} (c : R.Carrier) {p : LaurentPoly R n}
    (hp : InSubalg R n gens p) : InSubalg R n gens (lpMul (lpConst R n c) p) :=
  InSubalg.mul (InSubalg.const c (lpConst R n c) (fun _ => rfl)) hp (fun _ => rfl)

theorem pow_mul_pow (a b : R.Carrier) : ∀ m : Nat, R.mul (ringPow R a m) (ringPow R b m) = ringPow R (R.mul a b) m
  | 0 => R.one_mul _
  | m + 1 => by
    show R.mul (R.mul a (ringPow R a m)) (R.mul b (ringPow R b m)) = R.mul (R.mul a b) (ringPow R (R.mul a b) m)
    rw [← pow_mul_pow a b m, R.mul_assoc, R.mul_assoc, mul_left_comm' R (ringPow R a m) b]

theorem pow_one' : ∀ m : Nat, ringPow R R.one m = R.one
  | 0 => rfl
  | m + 1 => by show R.mul R.one _ = _; rw [pow_one' m, R.one_mul]

theorem elem_in_sub (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    InSubalg R n (fundamentalSatakeGens R qh qi n) (elemSym R n k) := by
  have hg : satakeTransform R qh qi (fundamentalHeckeTk R qh n k) ∈ fundamentalSatakeGens R qh qi n := by
    apply List.mem_cons_of_mem
    refine List.mem_map.mpr ⟨⟨k - 1, by omega⟩, List.mem_finRange _, ?_⟩
    show satakeTransform R qh qi (fundamentalHeckeTk R qh n (k - 1 + 1)) = _
    rw [Nat.sub_add_cancel hk1]
  apply sub_congr R (sub_scale R (ringPow R qi (k * (n - k))) (InSubalg.gen _ hg _ (fun _ => rfl)))
  intro mu
  rw [constMul_coeff, satake_Tk R qh qi hq n k hk, constMul_coeff, ← R.mul_assoc, R.mul_comm (ringPow R qi _),
    pow_mul_pow, hq, pow_one', R.one_mul]

theorem detInv_in_sub (qh qi : R.Carrier) (n : Nat) :
    InSubalg R n (fundamentalSatakeGens R qh qi n) (detInv R n) := by
  apply sub_congr R (InSubalg.gen _ List.mem_cons_self _ (fun _ => rfl))
  intro mu
  show (if weightEqBool mu (fun _ => -1) then R.one else R.zero) =
    R.mul (deltaBHalf R qh qi mu) (if weightEqBool mu (fun _ => -1) then R.one else R.zero)
  cases h : weightEqBool mu (fun _ => -1)
  · simp only [Bool.false_eq_true, if_false]; rw [mul_zero']
  · rw [(wEq_iff _ _).mp h, delta_const]; simp only [if_true]; rw [R.one_mul]

theorem weyl_mul {n : Nat} (f g : LaurentPoly R n) (hf : IsWeylInv f) (hg : IsWeylInv g) : IsWeylInv (lpMul f g) := by
  intro w mu
  show ringSum R (f.supp.map fun a => R.mul (f.coeff a) (g.coeff (weightSub (weylAct w mu) a))) =
    ringSum R (f.supp.map fun a => R.mul (f.coeff a) (g.coeff (weightSub mu a)))
  have hinj : ∀ a b : Weight n, weylAct w a = weylAct w b → a = b := by
    intro a b h; funext i; have := congrFun h (w.toFun i); simp only [weylAct, w.left_inv] at this; exact this
  rw [ringSum_supp R (fun a => R.mul (f.coeff a) (g.coeff (weightSub (weylAct w mu) a))) f.supp (f.supp.map (weylAct w))
    f.supp_nodup (List.Pairwise.map (weylAct w) (fun a b hne heq => hne (hinj a b heq)) f.supp_nodup) ?_ ?_]
  · rw [List.map_map]
    apply ringSum_congr
    intro a _
    show R.mul (f.coeff (weylAct w a)) (g.coeff (weightSub (weylAct w mu) (weylAct w a))) = _
    have e : weightSub (weylAct w mu) (weylAct w a) = weylAct w (weightSub mu a) := rfl
    rw [hf, e, hg]
  · intro a ha; apply f.supp_spec; intro h0; apply ha; show R.mul _ _ = _; rw [h0, zero_mul']
  · intro a ha
    have hfa : f.coeff a ≠ R.zero := by intro h0; apply ha; show R.mul _ _ = _; rw [h0, zero_mul']
    -- a = weylAct w b with b = weylAct w^{-1} a
    let winv : WeylPerm n := ⟨w.invFun, w.toFun, w.right_inv, w.left_inv⟩
    have hb : weylAct w (weylAct winv a) = a := by funext i; show a (w.toFun (w.invFun i)) = a i; rw [w.right_inv]
    refine List.mem_map.mpr ⟨weylAct winv a, f.supp_spec _ ?_, hb⟩
    rw [hf]; exact hfa

end G11
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

def lexLe : (n : Nat) → Weight n → Weight n → Prop
  | 0, _, _ => True
  | n + 1, a, b => a 0 < b 0 ∨ (a 0 = b 0 ∧ lexLe n (tl a) (tl b))

theorem w_ext_succ {n : Nat} (a b : Weight (n + 1)) (h0 : a 0 = b 0) (ht : tl a = tl b) : a = b := by
  funext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ j => exact congrFun ht j

theorem lex_refl : ∀ (n : Nat) (a : Weight n), lexLe n a a
  | 0, _ => trivial
  | n + 1, a => Or.inr ⟨rfl, lex_refl n (tl a)⟩

theorem lex_antisymm : ∀ (n : Nat) (a b : Weight n), lexLe n a b → lexLe n b a → a = b
  | 0, a, b, _, _ => funext fun i => Fin.elim0 i
  | n + 1, a, b, h1, h2 => by
    rcases h1 with h1 | ⟨e1, t1⟩ <;> rcases h2 with h2 | ⟨e2, t2⟩
    · omega
    · omega
    · omega
    · exact w_ext_succ a b e1 (lex_antisymm n _ _ t1 t2)

theorem lex_trans : ∀ (n : Nat) (a b c : Weight n), lexLe n a b → lexLe n b c → lexLe n a c
  | 0, _, _, _, _, _ => trivial
  | n + 1, a, b, c, h1, h2 => by
    rcases h1 with h1 | ⟨e1, t1⟩ <;> rcases h2 with h2 | ⟨e2, t2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨e1.trans e2, lex_trans n _ _ _ t1 t2⟩

theorem lex_total : ∀ (n : Nat) (a b : Weight n), lexLe n a b ∨ lexLe n b a
  | 0, _, _ => Or.inl trivial
  | n + 1, a, b => by
    by_cases h : a 0 < b 0
    · exact Or.inl (Or.inl h)
    by_cases h' : b 0 < a 0
    · exact Or.inr (Or.inl h')
    have e : a 0 = b 0 := by omega
    rcases lex_total n (tl a) (tl b) with t | t
    · exact Or.inl (Or.inr ⟨e, t⟩)
    · exact Or.inr (Or.inr ⟨e.symm, t⟩)

theorem lex_add : ∀ (n : Nat) (a b c d : Weight n), lexLe n a b → lexLe n c d → lexLe n (weightAdd a c) (weightAdd b d)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, a, b, c, d, h1, h2 => by
    show (a 0 + c 0 < b 0 + d 0) ∨ (a 0 + c 0 = b 0 + d 0 ∧ lexLe n (weightAdd (tl a) (tl c)) (weightAdd (tl b) (tl d)))
    rcases h1 with h1 | ⟨e1, t1⟩ <;> rcases h2 with h2 | ⟨e2, t2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, lex_add n _ _ _ _ t1 t2⟩

theorem lex_add_cancel : ∀ (n : Nat) (a b c : Weight n), lexLe n (weightAdd a c) (weightAdd b c) → lexLe n a b
  | 0, _, _, _, _ => trivial
  | n + 1, a, b, c, h => by
    have h' : (a 0 + c 0 < b 0 + c 0) ∨ (a 0 + c 0 = b 0 + c 0 ∧ lexLe n (weightAdd (tl a) (tl c)) (weightAdd (tl b) (tl c))) := h
    rcases h' with h1 | ⟨e1, t1⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, lex_add_cancel n _ _ _ t1⟩

section G12
variable (R : CommRingR)

theorem ringSum_ne_zero {α : Type} (f : α → R.Carrier) (l : List α) (h : ringSum R (l.map f) ≠ R.zero) :
    ∃ x ∈ l, f x ≠ R.zero := by
  apply Classical.byContradiction
  intro hc
  apply h
  apply ringSum_zero_of R f l
  intro x hx
  apply Classical.byContradiction
  intro hne; exact hc ⟨x, hx, hne⟩

/-- leading term (w.r.t. lex) with coefficient one -/
def LeadOne {n : Nat} (f : LaurentPoly R n) (l : Weight n) : Prop :=
  f.coeff l = R.one ∧ ∀ mu, f.coeff mu ≠ R.zero → lexLe n mu l

theorem lead_mul {n : Nat} (f g : LaurentPoly R n) (lf lg : Weight n) (hf : LeadOne R f lf) (hg : LeadOne R g lg) :
    LeadOne R (lpMul f g) (weightAdd lf lg) := by
  constructor
  · show ringSum R (f.supp.map fun a => R.mul (f.coeff a) (g.coeff (weightSub (weightAdd lf lg) a))) = R.one
    rw [ringSum_supp R (fun a => R.mul (f.coeff a) (g.coeff (weightSub (weightAdd lf lg) a))) f.supp [lf] f.supp_nodup
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_]
    · show R.add (R.mul (f.coeff lf) (g.coeff (weightSub (weightAdd lf lg) lf))) R.zero = R.one
      have e : weightSub (weightAdd lf lg) lf = lg := by funext i; show lf i + lg i - lf i = lg i; omega
      rw [e, hf.1, hg.1, R.one_mul, add_zero']
    · intro a ha; apply f.supp_spec; intro h0; apply ha; show R.mul _ _ = _; rw [h0, zero_mul']
    · intro a ha
      have h1 : f.coeff a ≠ R.zero := by intro h0; apply ha; show R.mul _ _ = _; rw [h0, zero_mul']
      have h2 : g.coeff (weightSub (weightAdd lf lg) a) ≠ R.zero := by intro h0; apply ha; show R.mul _ _ = _; rw [h0, mul_zero']
      have l1 := hf.2 a h1
      have l2 := hg.2 _ h2
      have l3 : lexLe n (weightAdd lf (weightSub (weightAdd lf lg) a)) (weightAdd lf lg) := lex_add n _ _ _ _ (lex_refl n lf) l2
      have l4 : lexLe n (weightAdd lf (weightSub (weightAdd lf lg) a)) (weightAdd a (weightSub (weightAdd lf lg) a)) :=
        lex_add n _ _ _ _ (by
          -- lf ≤ a follows from l3 rewritten
          have e : weightAdd a (weightSub (weightAdd lf lg) a) = weightAdd lf lg := by
            funext i; show a i + (lf i + lg i - a i) = lf i + lg i; omega
          have : lexLe n (weightAdd lf (weightSub (weightAdd lf lg) a)) (weightAdd a (weightSub (weightAdd lf lg) a)) := by
            rw [e]; exact l3
          exact lex_add_cancel n _ _ _ this) (lex_refl n _)
      have hla : lf = a := by
        have := lex_add_cancel n _ _ _ l4
        exact lex_antisymm n _ _ this l1
      rw [← hla]; exact List.mem_cons_self
  · intro mu hmu
    rcases ringSum_ne_zero R _ f.supp hmu with ⟨a, _, ha⟩
    have h1 : f.coeff a ≠ R.zero := by intro h0; apply ha; rw [h0, zero_mul']
    have h2 : g.coeff (weightSub mu a) ≠ R.zero := by intro h0; apply ha; rw [h0, mul_zero']
    have := lex_add n _ _ _ _ (hf.2 a h1) (hg.2 _ h2)
    rw [add_sub_w] at this
    exact this

end G12
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem lex_first_diff : ∀ (n : Nat) (a b : Weight n) (i : Fin n), (∀ k : Fin n, k.val < i.val → a k = b k) → a i < b i →
    lexLe n a b
  | 0, _, _, i, _, _ => Fin.elim0 i
  | n + 1, a, b, i, hk, hi => by
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ j =>
      refine Or.inr ⟨hk 0 (by simp), lex_first_diff n (tl a) (tl b) j (fun k hkj => hk k.succ (by simp; omega)) hi⟩

def swapF {n : Nat} (i j : Fin n) (k : Fin n) : Fin n := if k = i then j else if k = j then i else k

theorem swapF_inv {n : Nat} (i j : Fin n) (k : Fin n) : swapF i j (swapF i j k) = k := by
  unfold swapF
  by_cases h1 : k = i
  · subst h1; by_cases h2 : j = k
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : k = j
    · subst h2; simp
    · simp [h1, h2]

def swapW {n : Nat} (i j : Fin n) : WeylPerm n := ⟨swapF i j, swapF i j, swapF_inv i j, swapF_inv i j⟩

section G13
variable (R : CommRingR)

theorem lexmax_dom {n : Nat} (p : LaurentPoly R n) (hp : IsWeylInv p) (l : Weight n) (hl : p.coeff l ≠ R.zero)
    (hmax : ∀ mu, p.coeff mu ≠ R.zero → lexLe n mu l) : IsDom l := by
  intro i j hij
  apply Classical.byContradiction
  intro hc
  have hlt : l i < l j := by omega
  have hne : i ≠ j := by intro e; subst e; omega
  have hij' : i.val < j.val := by
    have : i.val ≠ j.val := fun e => hne (Fin.ext e)
    omega
  let mu := weylAct (swapW i j) l
  have hmu : p.coeff mu ≠ R.zero := by
    show p.coeff (weylAct (swapW i j) l) ≠ R.zero; rw [hp]; exact hl
  have h1 : lexLe n l mu := by
    apply lex_first_diff n l mu i
    · intro k hk
      show l k = l (swapF i j k)
      have hki : k ≠ i := fun e => by subst e; omega
      have hkj : k ≠ j := fun e => by subst e; omega
      simp [swapF, hki, hkj]
    · show l i < l (swapF i j i); simp [swapF]; exact hlt
  have h2 := hmax mu hmu
  have e := lex_antisymm n _ _ h1 h2
  have : l i = mu i := congrFun e i
  have : mu i = l j := by show l (swapF i j i) = l j; simp [swapF]
  omega

end G13
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem tl_dom {n : Nat} (nu : Weight (n + 1)) (h : IsDom nu) : IsDom (tl nu) :=
  fun i j hij => h i.succ j.succ (by simp; omega)

theorem zo_lex : ∀ (n : Nat) (mu nu : Weight n), (∀ i, mu i = 0 ∨ mu i = 1) → (∀ i, nu i = 0 ∨ nu i = 1) →
    IsDom nu → weightOnesCount mu = weightOnesCount nu → lexLe n mu nu
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, mu, nu, hm, hn, hd, hc => by
    rw [ones_succ, ones_succ] at hc
    rcases hn 0 with n0 | n1
    · -- nu all zero
      have hz : ∀ i, nu i = 0 := fun i => by
        have := hd 0 i (Nat.zero_le _); rcases hn i with h | h <;> omega
      have hcnt : weightOnesCount (tl nu) = 0 := by
        have := zc_ones n (tl nu) (fun i => hn i.succ)
        have hz' : zc (tl nu) = n := by
          unfold zc; rw [List.filter_eq_self.mpr (fun i _ => decide_eq_true (hz i.succ)), List.length_finRange]
        omega
      rw [n0, hcnt] at hc
      simp at hc
      have hmz : mu 0 = 0 := by
        rcases hm 0 with h | h
        · exact h
        · exact absurd h hc.1
      have hc2 := hc.2
      have hmz' : ∀ i, tl mu i = 0 := by
        intro i
        have := zc_ones n (tl mu) (fun i => hm i.succ)
        have hz2 : zc (tl mu) = n := by omega
        apply Classical.byContradiction; intro hne
        have hlt : zc (tl mu) < n := by
          unfold zc
          have := (List.length_filter_lt_length_iff_exists (p := fun i => decide (tl mu i = 0)) (l := List.finRange n)).mpr ⟨i, List.mem_finRange i, by simp [hne]⟩
          rw [List.length_finRange] at this; exact this
        omega
      have : mu = nu := by funext i; cases i using Fin.cases with
        | zero => rw [hmz, hz 0]
        | succ j => rw [hz j.succ]; exact hmz' j
      rw [this]; exact lex_refl _ _
    · rcases hm 0 with m0 | m1
      · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, zo_lex n (tl mu) (tl nu) (fun i => hm i.succ) (fun i => hn i.succ) (tl_dom nu hd) ?_⟩
        rw [m1, n1] at hc; simp at hc; omega

section G14
variable (R : CommRingR)

theorem elem_lead {n k : Nat} (nu : Weight n) (h01 : ∀ i, nu i = 0 ∨ nu i = 1) (hd : IsDom nu) (hk : weightOnesCount nu = k) :
    LeadOne R (elemSym R n k) nu := by
  constructor
  · show (if isZeroOneWeight nu && decide (weightOnesCount nu = k) then R.one else R.zero) = R.one
    have : isZeroOneWeight nu = true := List.all_eq_true.mpr (fun i _ => decide_eq_true (h01 i))
    rw [this, hk]; simp
  · intro mu hmu
    have hc : (isZeroOneWeight mu && decide (weightOnesCount mu = k)) = true := by
      cases e : (isZeroOneWeight mu && decide (weightOnesCount mu = k))
      · exfalso; apply hmu; show (if isZeroOneWeight mu && decide (weightOnesCount mu = k) then R.one else R.zero) = R.zero
        rw [e]; rfl
      · rfl
    have hm01 := is01_of mu ((Bool.and_eq_true _ _).mp hc).1
    have hmk : weightOnesCount mu = k := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
    exact zo_lex n mu nu hm01 h01 hd (hmk.trans hk.symm)

end G14
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

section G15
variable (R : CommRingR)

def Good {n : Nat} (gens : List (LaurentPoly R n)) (f : LaurentPoly R n) (l : Weight n) (lo hi : Int) : Prop :=
  InSubalg R n gens f ∧ IsWeylInv f ∧ LeadOne R f l ∧ (∀ mu, f.coeff mu ≠ R.zero → ∀ i, lo ≤ mu i ∧ mu i ≤ hi)

theorem good_weaken {n : Nat} {gens : List (LaurentPoly R n)} {f : LaurentPoly R n} {l : Weight n} {lo hi lo' hi' : Int}
    (h : Good R gens f l lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Good R gens f l lo' hi' :=
  ⟨h.1, h.2.1, h.2.2.1, fun mu hmu i => by have := h.2.2.2 mu hmu i; omega⟩

theorem good_lead {n : Nat} {gens : List (LaurentPoly R n)} {f : LaurentPoly R n} {l l' : Weight n} {lo hi : Int}
    (h : Good R gens f l lo hi) (e : l = l') : Good R gens f l' lo hi := by subst e; exact h

theorem good_mul {n : Nat} {gens : List (LaurentPoly R n)} {f g : LaurentPoly R n} {lf lg : Weight n} {lo1 hi1 lo2 hi2 : Int}
    (hf : Good R gens f lf lo1 hi1) (hg : Good R gens g lg lo2 hi2) :
    Good R gens (lpMul f g) (weightAdd lf lg) (lo1 + lo2) (hi1 + hi2) := by
  refine ⟨InSubalg.mul hf.1 hg.1 (fun _ => rfl), weyl_mul R f g hf.2.1 hg.2.1, lead_mul R f g lf lg hf.2.2.1 hg.2.2.1, ?_⟩
  intro mu hmu i
  rcases ringSum_ne_zero R _ f.supp hmu with ⟨a, _, ha⟩
  have h1 : f.coeff a ≠ R.zero := by intro h0; apply ha; rw [h0, zero_mul']
  have h2 : g.coeff (weightSub mu a) ≠ R.zero := by intro h0; apply ha; rw [h0, mul_zero']
  have b1 := hf.2.2.2 a h1 i
  have b2 := hg.2.2.2 _ h2 i
  simp only [weightSub] at b2
  omega

theorem good_one {n : Nat} (gens : List (LaurentPoly R n)) : Good R gens (lpConst R n R.one) (weightZero n) 0 0 := by
  refine ⟨InSubalg.const R.one _ (fun _ => rfl), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro w mu
    show (if weightEqBool (weylAct w mu) (weightZero n) then R.one else R.zero) = (if weightEqBool mu (weightZero n) then R.one else R.zero)
    have := weyl_const w mu 0
    by_cases h : mu = fun _ => 0
    · rw [(wEq_iff (weylAct w mu) (weightZero n)).mpr ((weyl_const w mu 0).mpr h), (wEq_iff mu (weightZero n)).mpr h]
    · have h' : ¬ weylAct w mu = fun _ => 0 := fun e => h ((weyl_const w mu 0).mp e)
      have b1 : weightEqBool (weylAct w mu) (weightZero n) = false := by
        cases c : weightEqBool (weylAct w mu) (weightZero n)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) h'
      have b2 : weightEqBool mu (weightZero n) = false := by
        cases c : weightEqBool mu (weightZero n)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) h
      rw [b1, b2]
  · show (if weightEqBool (weightZero n) (weightZero n) then R.one else R.zero) = R.one
    rw [(wEq_iff _ _).mpr rfl]; rfl
  · intro mu hmu
    have : mu = weightZero n := by
      cases c : weightEqBool mu (weightZero n)
      · exfalso; apply hmu; show (if weightEqBool mu (weightZero n) then R.one else R.zero) = R.zero; rw [c]; rfl
      · exact (wEq_iff _ _).mp c
    rw [this]; exact lex_refl n _
  · intro mu hmu i
    have : mu = weightZero n := by
      cases c : weightEqBool mu (weightZero n)
      · exfalso; apply hmu; show (if weightEqBool mu (weightZero n) then R.one else R.zero) = R.zero; rw [c]; rfl
      · exact (wEq_iff _ _).mp c
    rw [this]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩

theorem good_det (qh qi : R.Carrier) (n : Nat) :
    Good R (fundamentalSatakeGens R qh qi n) (detInv R n) (fun _ => -1) (-1) (-1) := by
  have hsupp : ∀ mu, (detInv R n).coeff mu ≠ R.zero → mu = fun _ => -1 := by
    intro mu hmu
    cases c : weightEqBool mu (fun _ => -1)
    · exfalso; apply hmu; show (if weightEqBool mu (fun _ => -1) then R.one else R.zero) = R.zero; rw [c]; rfl
    · exact (wEq_iff _ _).mp c
  refine ⟨detInv_in_sub R qh qi n, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro w mu
    show (if weightEqBool (weylAct w mu) (fun _ => -1) then R.one else R.zero) = (if weightEqBool mu (fun _ => -1) then R.one else R.zero)
    by_cases h : mu = fun _ => -1
    · rw [(wEq_iff _ _).mpr ((weyl_const w mu (-1)).mpr h), (wEq_iff _ _).mpr h]
    · have h' : ¬ weylAct w mu = fun _ => -1 := fun e => h ((weyl_const w mu (-1)).mp e)
      have b1 : weightEqBool (weylAct w mu) (fun _ => -1) = false := by
        cases c : weightEqBool (weylAct w mu) (fun _ => -1)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) h'
      have b2 : weightEqBool mu (fun _ => -1) = false := by
        cases c : weightEqBool mu (fun _ => -1)
        · rfl
        · exact absurd ((wEq_iff _ _).mp c) h
      rw [b1, b2]
  · show (if weightEqBool (fun _ : Fin n => (-1 : Int)) (fun _ => -1) then R.one else R.zero) = R.one
    rw [(wEq_iff _ _).mpr rfl]; rfl
  · intro mu hmu; rw [hsupp mu hmu]; exact lex_refl n _
  · intro mu hmu i; rw [hsupp mu hmu]; exact ⟨Int.le_refl _, Int.le_refl _⟩

def lpPow {n : Nat} (f : LaurentPoly R n) : Nat → LaurentPoly R n
  | 0 => lpConst R n R.one
  | m + 1 => lpMul f (lpPow f m)

theorem good_pow {n : Nat} {gens : List (LaurentPoly R n)} {f : LaurentPoly R n} {l : Weight n} {lo hi : Int}
    (hf : Good R gens f l lo hi) : ∀ m : Nat, Good R gens (lpPow R f m) (fun i => (m : Int) * l i) ((m : Int) * lo) ((m : Int) * hi)
  | 0 => by
    have := good_one R gens (n := n)
    refine good_weaken R (good_lead R this ?_) (by simp) (by simp)
    funext i; simp [weightZero]
  | m + 1 => by
    have := good_mul R hf (good_pow hf m)
    refine good_weaken R (good_lead R this ?_) ?_ ?_
    · funext i; show l i + (m : Int) * l i = ((m + 1 : Nat) : Int) * l i
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_comm]
    · rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_comm]; exact Int.le_refl _
    · rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul, Int.add_comm]; exact Int.le_refl _

end G15
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

def wsum {n : Nat} (mu : Weight n) : Int := intListSum ((List.finRange n).map mu)

theorem sum_ge_elem {α : Type} (f : α → Int) : ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → ∀ x ∈ l, f x ≤ intListSum (l.map f)
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: ys, h, x, hx => by
    show f x ≤ f y + intListSum (ys.map f)
    have hn : 0 ≤ intListSum (ys.map f) := by
      have := intListSum_le (fun _ => (0 : Int)) f ys (fun z hz => h z (List.mem_cons_of_mem y hz))
      have h0 : intListSum (ys.map fun _ => (0 : Int)) = 0 := by
        clear this h hx; induction ys with
        | nil => rfl
        | cons z zs ih => show 0 + _ = _; rw [ih]; rfl
      omega
    rcases List.mem_cons.mp hx with e | e
    · subst e; omega
    · have := sum_ge_elem f ys (fun z hz => h z (List.mem_cons_of_mem y hz)) x e
      have := h y List.mem_cons_self; omega

section G16
variable (R : CommRingR)

theorem good_e (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (nu : Weight n) (h01 : ∀ i, nu i = 0 ∨ nu i = 1)
    (hd : IsDom nu) (hk1 : 1 ≤ weightOnesCount nu) :
    Good R (fundamentalSatakeGens R qh qi n) (elemSym R n (weightOnesCount nu)) nu 0 1 := by
  have hkn : weightOnesCount nu ≤ n := by
    unfold weightOnesCount; have := List.length_filter_le (fun i => decide (nu i = 1)) (List.finRange n)
    rw [List.length_finRange] at this; exact this
  refine ⟨elem_in_sub R qh qi hq n _ hk1 hkn, fun w mu => elemSym_weyl R w mu, elem_lead R nu h01 hd rfl, ?_⟩
  intro mu hmu i
  have hc : (isZeroOneWeight mu && decide (weightOnesCount mu = weightOnesCount nu)) = true := by
    cases e : (isZeroOneWeight mu && decide (weightOnesCount mu = weightOnesCount nu))
    · exfalso; apply hmu; show (if isZeroOneWeight mu && decide (weightOnesCount mu = weightOnesCount nu) then R.one else R.zero) = R.zero
      rw [e]; rfl
    · rfl
  rcases is01_of mu ((Bool.and_eq_true _ _).mp hc).1 i with h | h <;> omega

theorem exists_nonneg (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} : ∀ (t : Nat) (lam : Weight n),
    IsDom lam → (∀ i, 0 ≤ lam i) → wsum lam ≤ t → ∀ H : Int, 0 ≤ H → (∀ i, lam i ≤ H) →
    ∃ M, Good R (fundamentalSatakeGens R qh qi n) M lam 0 H := by
  intro t
  induction t with
  | zero =>
    intro lam hd hnn hs H hH hlH
    have hz : lam = weightZero n := by
      funext i
      have := sum_ge_elem lam (List.finRange n) (fun x _ => hnn x) i (List.mem_finRange i)
      have := hnn i
      show lam i = 0
      unfold wsum at hs; omega
    subst hz
    exact ⟨_, good_weaken R (good_one R _) (Int.le_refl 0) hH⟩
  | succ t ih =>
    intro lam hd hnn hs H hH hlH
    by_cases hz : ∀ i, lam i = 0
    · have : lam = weightZero n := funext hz
      subst this
      exact ⟨_, good_weaken R (good_one R _) (Int.le_refl 0) hH⟩
    have ⟨i0, hi0⟩ : ∃ i0, lam i0 ≠ 0 := Classical.byContradiction fun h => hz fun i =>
      Classical.byContradiction fun h' => h ⟨i, h'⟩
    let nu : Weight n := fun i => if 1 ≤ lam i then 1 else 0
    have h01 : ∀ i, nu i = 0 ∨ nu i = 1 := fun i => by
      show (if 1 ≤ lam i then (1 : Int) else 0) = 0 ∨ (if 1 ≤ lam i then (1 : Int) else 0) = 1
      split <;> simp
    have hdn : IsDom nu := fun i j hij => by
      have := hd i j hij
      show (if 1 ≤ lam j then (1 : Int) else 0) ≤ (if 1 ≤ lam i then (1 : Int) else 0)
      split <;> split <;> omega
    have hk1 : 1 ≤ weightOnesCount nu := by
      unfold weightOnesCount
      apply List.length_pos_of_mem (a := i0)
      apply List.mem_filter.mpr ⟨List.mem_finRange i0, ?_⟩
      have : 1 ≤ lam i0 := by have := hnn i0; omega
      show decide ((if 1 ≤ lam i0 then (1 : Int) else 0) = 1) = true
      simp [this]
    let lam' : Weight n := weightSub lam nu
    have hd' : IsDom lam' := fun i j hij => by
      have := hd i j hij; have := hnn j
      show lam j - (if 1 ≤ lam j then (1 : Int) else 0) ≤ lam i - (if 1 ≤ lam i then (1 : Int) else 0)
      split <;> split <;> omega
    have hnn' : ∀ i, 0 ≤ lam' i := fun i => by
      have := hnn i
      show 0 ≤ lam i - (if 1 ≤ lam i then (1 : Int) else 0)
      split <;> omega
    have hsum : wsum lam' = wsum lam - (weightOnesCount nu : Int) := by
      unfold wsum
      have e : lam' = fun i => lam i + (- nu i) := by funext i; show lam i - nu i = lam i + - nu i; omega
      rw [e, intListSum_map_add, intListSum_map_neg, sum_ones n nu h01]; omega
    have hH1 : 1 ≤ H := by have := hlH i0; have := hnn i0; omega
    have hlH' : ∀ i, lam' i ≤ H - 1 := fun i => by
      have := hlH i; have := hnn i
      show lam i - (if 1 ≤ lam i then (1 : Int) else 0) ≤ H - 1
      split <;> omega
    rcases ih lam' hd' hnn' (by omega) (H - 1) (by omega) hlH' with ⟨M', hM'⟩
    have hg := good_mul R (good_e R qh qi hq nu h01 hdn hk1) hM'
    refine ⟨_, good_weaken R (good_lead R hg ?_) (by omega) (by omega)⟩
    funext i; show nu i + (lam i - nu i) = lam i; omega

theorem exists_M (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (lam : Weight n) (hd : IsDom lam)
    (c : Nat) (hc : ∀ i, 0 ≤ lam i + c) (H : Int) (hH : 0 ≤ H) (hlH : ∀ i, lam i ≤ H) :
    ∃ M, Good R (fundamentalSatakeGens R qh qi n) M lam (-(c : Int)) H := by
  let lc : Weight n := fun i => lam i + c
  have hdc : IsDom lc := fun i j hij => by have := hd i j hij; show lam j + c ≤ lam i + c; omega
  rcases exists_nonneg R qh qi hq (wsum lc).toNat lc hdc hc (by omega) (H + c) (by omega)
    (fun i => by have := hlH i; show lam i + c ≤ H + c; omega) with ⟨M', hM'⟩
  have hp := good_pow R (good_det R qh qi n) c
  have hg := good_mul R hp hM'
  refine ⟨_, good_weaken R (good_lead R hg ?_) (by omega) (by omega)⟩
  funext i; show (c : Int) * (-1) + (lam i + c) = lam i; omega

end G16
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

def Phi (L W : Int) : (n : Nat) → Weight n → Nat
  | 0, _ => 0
  | n + 1, mu => (mu 0 - L).toNat * (W.toNat) ^ n + Phi L W n (tl mu)

theorem Phi_bound (L H : Int) (hLH : L ≤ H) : ∀ (n : Nat) (mu : Weight n), (∀ i, L ≤ mu i ∧ mu i ≤ H) →
    Phi L (H - L + 1) n mu < (H - L + 1).toNat ^ n
  | 0, _, _ => by simp [Phi]
  | n + 1, mu, h => by
    have ih := Phi_bound L H hLH n (tl mu) (fun i => h i.succ)
    show (mu 0 - L).toNat * (H - L + 1).toNat ^ n + Phi L (H - L + 1) n (tl mu) < (H - L + 1).toNat ^ (n + 1)
    have h0 := h 0
    have ha : (mu 0 - L).toNat + 1 ≤ (H - L + 1).toNat := by omega
    rw [Nat.pow_succ]
    have : ((mu 0 - L).toNat + 1) * (H - L + 1).toNat ^ n ≤ (H - L + 1).toNat * (H - L + 1).toNat ^ n :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm ((H - L + 1).toNat ^ n)]
    omega

theorem Phi_lt (L H : Int) (hLH : L ≤ H) : ∀ (n : Nat) (mu nu : Weight n), (∀ i, L ≤ mu i ∧ mu i ≤ H) →
    (∀ i, L ≤ nu i ∧ nu i ≤ H) → lexLe n mu nu → mu ≠ nu → Phi L (H - L + 1) n mu < Phi L (H - L + 1) n nu
  | 0, mu, nu, _, _, _, hne => absurd (funext fun i => Fin.elim0 i) hne
  | n + 1, mu, nu, hm, hn, hl, hne => by
    show (mu 0 - L).toNat * (H - L + 1).toNat ^ n + Phi L (H - L + 1) n (tl mu) <
      (nu 0 - L).toNat * (H - L + 1).toNat ^ n + Phi L (H - L + 1) n (tl nu)
    rcases hl with h0 | ⟨e0, ht⟩
    · have hb := Phi_bound L H hLH n (tl mu) (fun i => hm i.succ)
      have ha : (mu 0 - L).toNat + 1 ≤ (nu 0 - L).toNat := by have := hm 0; have := hn 0; omega
      have : ((mu 0 - L).toNat + 1) * (H - L + 1).toNat ^ n ≤ (nu 0 - L).toNat * (H - L + 1).toNat ^ n :=
        Nat.mul_le_mul_right _ ha
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have htne : tl mu ≠ tl nu := fun e => hne (w_ext_succ mu nu e0 e)
      have := Phi_lt L H hLH n (tl mu) (tl nu) (fun i => hm i.succ) (fun i => hn i.succ) ht htne
      rw [e0]; omega

theorem lex_argmax {n : Nat} : ∀ l : List (Weight n), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, lexLe n y x
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]; exact lex_refl n x⟩
  | x :: y :: ys, _ => by
    rcases lex_argmax (y :: ys) (List.cons_ne_nil y ys) with ⟨z, hz, hmax⟩
    rcases lex_total n x z with hc | hc
    · refine ⟨z, List.mem_cons_of_mem x hz, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | e
      · rw [e]; exact hc
      · exact hmax w e
    · refine ⟨x, List.mem_cons_self, fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with e | e
      · rw [e]; exact lex_refl n x
      · exact lex_trans n _ _ _ (hmax w e) hc

section G17
variable (R : CommRingR)

theorem main3 (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) {n : Nat} (L H : Int) (hL : L ≤ 0) (hH : 0 ≤ H) :
    ∀ (N : Nat) (p : LaurentPoly R n), IsWeylInv p →
    (∀ mu, p.coeff mu ≠ R.zero → ∀ i, L ≤ mu i ∧ mu i ≤ H) →
    (∀ mu, p.coeff mu ≠ R.zero → Phi L (H - L + 1) n mu < N) →
    InSubalg R n (fundamentalSatakeGens R qh qi n) p := by
  intro N
  induction N with
  | zero =>
    intro p _ _ hN
    apply InSubalg.const R.zero p
    intro mu
    have : p.coeff mu = R.zero := Classical.byContradiction fun h => by have := hN mu h; omega
    rw [this]; show R.zero = (if weightEqBool mu (weightZero n) then R.zero else R.zero); split <;> rfl
  | succ N ih =>
    intro p hp hbox hN
    by_cases hex : ∃ mu, p.coeff mu ≠ R.zero
    case neg =>
      apply InSubalg.const R.zero p
      intro mu
      have : p.coeff mu = R.zero := Classical.byContradiction fun h => hex ⟨mu, h⟩
      rw [this]; show R.zero = (if weightEqBool mu (weightZero n) then R.zero else R.zero); split <;> rfl
    classical
    let S := p.supp.filter fun mu => decide (p.coeff mu ≠ R.zero)
    have hS : S ≠ [] := by
      rcases hex with ⟨mu, hmu⟩
      intro e
      have : mu ∈ S := List.mem_filter.mpr ⟨p.supp_spec mu hmu, decide_eq_true hmu⟩
      rw [e] at this; exact List.not_mem_nil this
    rcases lex_argmax S hS with ⟨lam, hlamS, hmax⟩
    have hlam : p.coeff lam ≠ R.zero := of_decide_eq_true (List.mem_filter.mp hlamS).2
    have hmax' : ∀ mu, p.coeff mu ≠ R.zero → lexLe n mu lam := fun mu hmu =>
      hmax mu (List.mem_filter.mpr ⟨p.supp_spec mu hmu, decide_eq_true hmu⟩)
    have hdom := lexmax_dom R p hp lam hlam hmax'
    rcases exists_M R qh qi hq lam hdom (-L).toNat (fun i => by have := (hbox lam hlam i).1; omega) H hH
      (fun i => (hbox lam hlam i).2) with ⟨M, hM⟩
    let c := p.coeff lam
    let p' := lpAdd p (lpMul (lpConst R n (R.neg c)) M)
    have hp'c : ∀ mu, p'.coeff mu = R.add (p.coeff mu) (R.mul (R.neg c) (M.coeff mu)) := fun mu => by
      show R.add _ ((lpMul (lpConst R n (R.neg c)) M).coeff mu) = _; rw [constMul_coeff]
    have hp'w : IsWeylInv p' := fun w mu => by rw [hp'c, hp'c, hp, hM.2.1]
    have hsupp' : ∀ mu, p'.coeff mu ≠ R.zero → p.coeff mu ≠ R.zero ∨ M.coeff mu ≠ R.zero := by
      intro mu h
      apply Classical.byContradiction; intro hc
      apply h; rw [hp'c]
      have h1 : p.coeff mu = R.zero := Classical.byContradiction fun e => hc (Or.inl e)
      have h2 : M.coeff mu = R.zero := Classical.byContradiction fun e => hc (Or.inr e)
      rw [h1, h2, mul_zero', R.zero_add]
    have hbox' : ∀ mu, p'.coeff mu ≠ R.zero → ∀ i, L ≤ mu i ∧ mu i ≤ H := by
      intro mu h i
      rcases hsupp' mu h with h1 | h2
      · exact hbox mu h1 i
      · have := hM.2.2.2 mu h2 i; omega
    have hlam0 : p'.coeff lam = R.zero := by
      rw [hp'c, hM.2.2.1.1, mul_one']; exact add_neg' R c
    have hlt : ∀ mu, p'.coeff mu ≠ R.zero → Phi L (H - L + 1) n mu < N := by
      intro mu h
      have hle : lexLe n mu lam := by
        rcases hsupp' mu h with h1 | h2
        · exact hmax' mu h1
        · exact hM.2.2.1.2 mu h2
      have hne : mu ≠ lam := fun e => by rw [e] at h; exact h hlam0
      have := Phi_lt L H (by omega) n mu lam (hbox' mu h) (hbox lam hlam) hle hne
      have := hN lam hlam
      omega
    have hrec := ih p' hp'w hbox' hlt
    apply InSubalg.add hrec (sub_scale R c hM.1)
    intro mu
    show p.coeff mu = R.add (p'.coeff mu) ((lpMul (lpConst R n c) M).coeff mu)
    rw [hp'c, constMul_coeff, R.add_assoc, ← right_distrib', R.add_left_neg, zero_mul', add_zero']

end G17
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem foldr_min_le : ∀ (l : List Int) (x : Int), x ∈ l → l.foldr min 0 ≤ x
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst e; exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (foldr_min_le ys x e)

theorem foldr_min_nonpos : ∀ (l : List Int), l.foldr min 0 ≤ 0
  | [] => Int.le_refl 0
  | y :: ys => by simp only [List.foldr_cons]; exact Int.le_trans (Int.min_le_right _ _) (foldr_min_nonpos ys)

theorem foldr_max_ge : ∀ (l : List Int) (x : Int), x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst e; exact Int.le_max_left _ _
    · exact Int.le_trans (foldr_max_ge ys x e) (Int.le_max_right _ _)

theorem foldr_max_nonneg : ∀ (l : List Int), 0 ≤ l.foldr max 0
  | [] => Int.le_refl 0
  | y :: ys => by simp only [List.foldr_cons]; exact Int.le_trans (foldr_max_nonneg ys) (Int.le_max_right _ _)

theorem foldr_maxN_ge : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: ys, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with e | e
    · subst e; exact Nat.le_max_left _ _
    · exact Nat.le_trans (foldr_maxN_ge ys x e) (Nat.le_max_right _ _)

section G18
variable (R : CommRingR)

theorem part3 (qh qi : R.Carrier) (hq : R.mul qh qi = R.one) (n : Nat) (p : LaurentPoly R n) (hp : IsWeylInv p) :
    InSubalg R n (fundamentalSatakeGens R qh qi n) p := by
  let C := p.supp.flatMap fun mu => (List.finRange n).map mu
  let L := C.foldr min 0
  let H := C.foldr max 0
  have hC : ∀ mu, p.coeff mu ≠ R.zero → ∀ i, mu i ∈ C := fun mu h i =>
    List.mem_flatMap.mpr ⟨mu, p.supp_spec mu h, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  let N := (p.supp.map (Phi L (H - L + 1) n)).foldr max 0 + 1
  apply main3 R qh qi hq L H (foldr_min_nonpos C) (foldr_max_nonneg C) N p hp
  · intro mu h i
    exact ⟨foldr_min_le C _ (hC mu h i), foldr_max_ge C _ (hC mu h i)⟩
  · intro mu h
    have := foldr_maxN_ge (p.supp.map (Phi L (H - L + 1) n)) (Phi L (H - L + 1) n mu) (List.mem_map.mpr ⟨mu, p.supp_spec mu h, rfl⟩)
    show Phi L (H - L + 1) n mu < (p.supp.map (Phi L (H - L + 1) n)).foldr max 0 + 1
    omega

end G18
end OMA.S_mo_419199.P240

namespace OMA.S_mo_419199.P240
open OMA.S_mo_419199

theorem mainProof :
    -- (1) Eigenvalue identification and algebra homomorphism property of the Satake transform
    (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n : Nat) (f1 f2 : LaurentPoly R n) (chi : UnramChar R n),
        heckeEigenval R qhalf qhalf_inv f1 chi =
          lpEval (satakeTransform R qhalf qhalf_inv f1) chi ∧
        lpEq (satakeTransform R qhalf qhalf_inv (lpMul f1 f2))
          (lpMul (satakeTransform R qhalf qhalf_inv f1) (satakeTransform R qhalf qhalf_inv f2)) ∧
        heckeEigenval R qhalf qhalf_inv (lpMul f1 f2) chi =
          R.mul (heckeEigenval R qhalf qhalf_inv f1 chi)
            (heckeEigenval R qhalf qhalf_inv f2 chi)) ∧
    -- (2) Explicit Satake formula S(T_k) = q^{k(n-k)/2} e_k and Weyl invariance
    (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n k : Nat), k ≤ n →
        lpEq (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k))
          (lpMul (lpConst R n (ringPow R qhalf (k * (n - k)))) (elemSym R n k)) ∧
        IsWeylInv (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n k)) ∧
        IsWeylInv (satakeTransform R qhalf qhalf_inv (detInv R n)) ∧
        lpEq (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf n n))
              (satakeTransform R qhalf qhalf_inv (detInv R n)))
          (lpConst R n R.one)) ∧
    -- (3) Fundamental theorem of symmetric Laurent polynomials & Satake surjectivity
    (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n : Nat) (p : LaurentPoly R n),
        IsWeylInv p →
        InSubalg R n (fundamentalSatakeGens R qhalf qhalf_inv n) p) ∧
    -- (4) Dominance upper-triangularity implies injectivity of the Satake transform
    --     on dominant Cartan basis combinations, plus explicit GL_2 Hecke relation
    ((∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      ∀ (n : Nat) (B : Weight n → LaurentPoly R n),
        IsDominanceTriangular R qhalf qhalf_inv B →
        ∀ (terms : List (Weight n × R.Carrier)),
          (terms.map Prod.fst).Nodup →
          (∀ tc ∈ terms, IsDom tc.1) →
          lpEq (linearCombSatake R qhalf qhalf_inv B terms) (lpConst R n R.zero) →
          ∀ tc ∈ terms, tc.2 = R.zero) ∧
     (∀ (R : CommRingR) (qhalf qhalf_inv : R.Carrier),
      R.mul qhalf qhalf_inv = R.one →
      lpEq (satakeTransform R qhalf qhalf_inv (gl2HeckeT20 R qhalf))
        (lpAdd
          (lpMul (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1))
                 (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 1)))
          (lpMul (lpConst R 2 (R.neg (R.add (R.mul qhalf qhalf) R.one)))
                 (satakeTransform R qhalf qhalf_inv (fundamentalHeckeTk R qhalf 2 2)))))) :=
  ⟨parts124.1, parts124.2.1, fun R qh qi hq n p hp => part3 R qh qi hq n p hp, parts124.2.2⟩

end OMA.S_mo_419199.P240

theorem OMA.solution : type_of% @OMA.S_mo_419199.main :=
  OMA.S_mo_419199.P240.mainProof
