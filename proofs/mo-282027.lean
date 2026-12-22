import OMAStatements.S_mo_282027

namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

section R
variable (K : CharZeroDomain)

theorem k_add_cancel {a b c : K.carrier} (h : K.add a c = K.add b c) : a = b := by
  have h2 := congrArg (fun z => K.add z (K.neg c)) h
  simp only [K.add_assoc] at h2
  rw [K.add_comm c (K.neg c), K.add_left_neg, K.add_zero, K.add_zero] at h2
  exact h2

theorem k_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  apply k_add_cancel K (c := K.mul a K.zero)
  rw [← h, K.zero_add]

theorem k_zero_mul (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact k_mul_zero K a

theorem k_add_right_neg (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg a

theorem k_neg_unique {a b : K.carrier} (h : K.add a b = K.zero) : b = K.neg a := by
  apply k_add_cancel K (c := a)
  rw [K.add_comm b a, h, K.add_left_neg]

theorem k_neg_mul (a b : K.carrier) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  apply k_neg_unique
  rw [← K.right_distrib, k_add_right_neg, k_zero_mul]

theorem k_mul_neg (a b : K.carrier) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_neg_mul, K.mul_comm]

theorem k_neg_neg (a : K.carrier) : K.neg (K.neg a) = a := by
  exact (k_neg_unique K (K.add_left_neg a)).symm

theorem k_neg_add (a b : K.carrier) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply (k_neg_unique K _).symm
  rw [K.add_assoc, K.add_comm (K.neg a) (K.neg b), ← K.add_assoc b, k_add_right_neg, K.zero_add, k_add_right_neg]

theorem k_eq_of_sub (a b : K.carrier) (h : K.add a (K.neg b) = K.zero) : a = b := by
  apply k_add_cancel K (c := K.neg b)
  rw [h, k_add_right_neg]

theorem k_mul_ne_zero {a b : K.carrier} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h; rcases K.mul_eq_zero a b h with h | h
  · exact ha h
  · exact hb h

/-- generic fold over Fin n with the same shape as finSum -/
def gf {α : Type} (op : α → α → α) (e : α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => e
  | _ + 1, f => op (gf op e (fun i => f i.castSucc)) (f (Fin.last _))

theorem gf_list {α : Type} (op : α → α → α) (e : α) : ∀ {n : Nat} (f : Fin n → α),
    gf op e f = List.foldl op e (List.ofFn f) := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [List.ofFn_succ_last, List.foldl_append, ← ih]
    rfl

theorem gf_reindex {α : Type} (op : α → α → α) (e : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    {n : Nat} (f : Fin n → α) (σ τ : Fin n → Fin n) (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) :
    gf op e (fun i => f (σ i)) = gf op e f := by
  rw [gf_list, gf_list]
  have hm1 : List.ofFn (fun i => f (σ i)) = (List.ofFn σ).map f := by
    rw [List.map_ofFn]; rfl
  have hm2 : List.ofFn f = (List.ofFn (fun i : Fin n => i)).map f := by
    rw [List.map_ofFn]; rfl
  have hp : List.Perm (List.ofFn σ) (List.ofFn (fun i : Fin n => i)) := by
    have hn1 : (List.ofFn σ).Nodup := by
      have : List.ofFn σ = (List.ofFn (fun i : Fin n => i)).map σ := by rw [List.map_ofFn]; rfl
      rw [this]
      have h0 : (List.ofFn (fun i : Fin n => i)) = List.finRange n := rfl
      rw [h0]
      exact List.Pairwise.map σ (fun a b hab hs => hab (by rw [← h2 a, ← h2 b, hs])) (List.nodup_finRange n)
    have hn2 : (List.ofFn (fun i : Fin n => i)).Nodup := List.nodup_finRange n
    refine (List.perm_ext_iff_of_nodup hn1 hn2).2 ?_
    intro a
    simp only [List.mem_ofFn]
    exact ⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨τ a, h1 a⟩⟩
  rw [hm1, hm2]
  exact List.Perm.foldl_eq' (hp.map f) (fun x _ y _ z => by rw [hassoc, hcomm x y, ← hassoc]) e

theorem finSum_gf : ∀ {n : Nat} (f : Fin n → K.carrier), finSum K f = gf K.add K.zero f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; simp only [finSum, gf, ih]

theorem finSum_reindex {n : Nat} (f : Fin n → K.carrier) (σ τ : Fin n → Fin n)
    (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) :
    finSum K (fun i => f (σ i)) = finSum K f := by
  rw [finSum_gf, finSum_gf]
  exact gf_reindex _ _ K.add_assoc K.add_comm f σ τ h1 h2

theorem finSum_add : ∀ {n : Nat} (f g : Fin n → K.carrier),
    finSum K (fun i => K.add (f i) (g i)) = K.add (finSum K f) (finSum K g) := by
  intro n
  induction n with
  | zero => intro f g; simp only [finSum, K.zero_add]
  | succ n ih =>
    intro f g; simp only [finSum]; rw [ih]
    rw [K.add_assoc, K.add_assoc]; congr 1
    rw [← K.add_assoc, ← K.add_assoc, K.add_comm (finSum K _) (f _)]

theorem finSum_mul : ∀ {n : Nat} (t : K.carrier) (f : Fin n → K.carrier),
    finSum K (fun i => K.mul t (f i)) = K.mul t (finSum K f) := by
  intro n
  induction n with
  | zero => intro t f; simp only [finSum, k_mul_zero]
  | succ n ih => intro t f; simp only [finSum]; rw [ih, K.left_distrib]

theorem finSum_neg : ∀ {n : Nat} (f : Fin n → K.carrier),
    finSum K (fun i => K.neg (f i)) = K.neg (finSum K f) := by
  intro n
  induction n with
  | zero => intro f; simp only [finSum]; exact k_neg_unique K (K.add_zero _)
  | succ n ih => intro f; simp only [finSum]; rw [ih, k_neg_add]

theorem finSum_single : ∀ {n : Nat} (i0 : Fin n) (g : Fin n → K.carrier),
    finSum K (fun i => if i = i0 then g i else K.zero) = g i0 := by
  intro n
  induction n with
  | zero => intro i0; exact i0.elim0
  | succ n ih =>
    intro i0 g
    simp only [finSum]
    by_cases h : i0 = Fin.last n
    · subst h
      have : finSum K (fun i : Fin n => if i.castSucc = Fin.last n then g i.castSucc else K.zero) = K.zero := by
        have h0 : ∀ i : Fin n, (if i.castSucc = Fin.last n then g i.castSucc else K.zero) = (fun _ => K.zero) i := by
          intro i; have : i.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last i)
          simp only [this, if_false]
        rw [show (fun i : Fin n => if i.castSucc = Fin.last n then g i.castSucc else K.zero) = (fun _ => K.zero) from funext h0]
        have := finSum_mul K K.zero (fun _ : Fin n => K.zero)
        simp only [k_zero_mul] at this; exact this
      rw [this, K.zero_add]; simp only [if_true]
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i0 = j.castSucc := ⟨⟨i0.val, by
          have := i0.isLt; have h' : i0.val ≠ n := fun e => h (Fin.ext e); omega⟩, rfl⟩
      have hl : (Fin.last n ≠ j.castSucc) := fun e => Fin.ne_of_lt (Fin.castSucc_lt_last j) e.symm
      simp only [hl, if_false, K.add_zero]
      have := ih j (fun i => g i.castSucc)
      rw [← this]
      congr 1; funext i
      by_cases hij : i = j
      · subst hij; simp only [if_true]
      · have : i.castSucc ≠ j.castSucc := fun e => hij (Fin.castSucc_inj.1 e)
        simp only [this, hij, if_false]
end R

end OMA.S_mo_282027.P
namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

section E
variable {K : CharZeroDomain} {d : Nat}

theorem eval_sum : ∀ {n : Nat} (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier),
    evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x) := by
  intro n
  induction n with
  | zero => intro f x; rfl
  | succ n ih => intro f x; simp only [finPolySum, evalPoly, finSum, ih]

theorem eval_pull (M : Fin d → Fin d → K.carrier) : ∀ (p : PolyExpr K d) (x : Fin d → K.carrier),
    evalPoly K (polyPullback K M p) x = evalPoly K p (linAct K M x) := by
  intro p
  induction p with
  | const c => intro x; rfl
  | coord i => intro x; rw [polyPullback, eval_sum]; rfl
  | add p q ihp ihq => intro x; simp only [polyPullback, evalPoly, ihp, ihq]
  | neg p ih => intro x; simp only [polyPullback, evalPoly, ih]
  | mul p q ihp ihq => intro x; simp only [polyPullback, evalPoly, ihp, ihq]

theorem act_comp (A : FinWeylAction K d) (w w' : Fin A.order) (x : Fin d → K.carrier) :
    weylAct A w' (weylAct A w x) = weylAct A (A.mul w' w) x := by
  simp only [weylAct]; rw [A.act_mul]

/-- reindexing a sum over the group by right multiplication -/
theorem gsum_right (A : FinWeylAction K d) (w : Fin A.order) (g : Fin A.order → K.carrier) :
    finSum K (fun w' => g (A.mul w' w)) = finSum K g := by
  refine finSum_reindex K g (fun w' => A.mul w' w) (fun u => A.mul u (A.inv w)) ?_ ?_
  · intro u; rw [A.mul_assoc, A.inv_mul, A.mul_one]
  · intro u; rw [A.mul_assoc, A.mul_inv, A.mul_one]

theorem part1 (A : FinWeylAction K d) (p : PolyExpr K d) : IsWeylInvariant A (reynoldsPoly A p) := by
  intro w x
  simp only [reynoldsPoly, eval_sum, eval_pull]
  have : ∀ w' : Fin A.order, evalPoly K p (linAct K (A.mat w') (weylAct A w x)) =
      (fun u => evalPoly K p (linAct K (A.mat u) x)) (A.mul w' w) := by
    intro w'; simp only [weylAct]; rw [← A.act_mul]
  simp only [this]
  exact gsum_right A w (fun u => evalPoly K p (linAct K (A.mat u) x))

end E
end OMA.S_mo_282027.P
namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

theorem pick {β : Type} (P : β → Nat → Prop) : ∀ (l : List β) (S : List Nat), S.Nodup → l.length < S.length →
    (∀ b ∈ l, ∀ k k', ¬ P b k → ¬ P b k' → k = k') → ∃ k ∈ S, ∀ b ∈ l, P b k := by
  intro l
  induction l with
  | nil =>
    intro S _ hl _
    match S, hl with
    | k :: _, _ => exact ⟨k, List.mem_cons_self .., fun b hb => absurd hb (List.not_mem_nil)⟩
  | cons b l ih =>
    intro S hS hl hu
    by_cases hb : ∃ k ∈ S, ¬ P b k
    · obtain ⟨k0, hk0, hnk0⟩ := hb
      have hlen := List.length_erase_of_mem hk0
      have hl' : l.length < (S.erase k0).length := by
        rw [hlen]; simp only [List.length_cons] at hl; omega
      obtain ⟨k, hk, hP⟩ := ih (S.erase k0) (hS.erase k0) hl' (fun b' hb' => hu b' (List.mem_cons_of_mem _ hb'))
      have hk' := (hS.mem_erase_iff).1 hk
      refine ⟨k, hk'.2, ?_⟩
      intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · apply Classical.byContradiction; intro hn
        exact hk'.1 (hu _ (List.mem_cons_self ..) k k0 hn hnk0)
      · exact hP b' hb'
    · have hall : ∀ k ∈ S, P b k := fun k hk => Classical.byContradiction fun hn => hb ⟨k, hk, hn⟩
      have hl' : l.length < S.length := by simp only [List.length_cons] at hl; omega
      obtain ⟨k, hk, hP⟩ := ih S hS hl' (fun b' hb' => hu b' (List.mem_cons_of_mem _ hb'))
      refine ⟨k, hk, ?_⟩
      intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact hall k hk
      · exact hP b' hb'

section S2
variable {K : CharZeroDomain} {d : Nat}

def ncast (K : CharZeroDomain) (n : Nat) : K.carrier := ringNatCast K.zero K.one K.add n

theorem ncast_add (n : Nat) : ∀ m : Nat, ncast K (n + m) = K.add (ncast K n) (ncast K m) := by
  intro m
  induction m with
  | zero => simp only [Nat.add_zero, ncast, ringNatCast, K.add_zero]
  | succ m ih =>
    show K.add (ncast K (n + m)) K.one = K.add (ncast K n) (K.add (ncast K m) K.one)
    rw [ih, K.add_assoc]

theorem ncast_inj (n m : Nat) (h : ncast K n = ncast K m) : n = m := by
  have key : ∀ a b : Nat, a < b → ncast K a ≠ ncast K b := by
    intro a b hab e
    have hb : b = a + (b - a) := by omega
    rw [hb, ncast_add] at e
    have e2 : K.add (ncast K (b - a)) (ncast K a) = K.add K.zero (ncast K a) := by
      rw [K.add_comm, ← e, K.zero_add]
    exact K.natCast_ne_zero (b - a) (by omega) (k_add_cancel K e2)
  rcases Nat.lt_trichotomy n m with hl | he | hg
  · exact absurd h (key n m hl)
  · exact he
  · exact absurd h.symm (key m n hg)

def lin (c v : Fin d → K.carrier) : K.carrier := finSum K (fun i => K.mul (c i) (v i))

theorem lin_pert (c v : Fin d → K.carrier) (i0 : Fin d) (t : K.carrier) :
    lin (fun i => K.add (c i) (if i = i0 then t else K.zero)) v = K.add (lin c v) (K.mul t (v i0)) := by
  simp only [lin]
  rw [← finSum_single K i0 (fun i => K.mul t (v i)), ← finSum_add]
  congr 1; funext i
  rw [K.right_distrib]
  by_cases h : i = i0
  · simp only [h, if_true]
  · simp only [h, if_false, k_zero_mul]

theorem lin_sub (c u y : Fin d → K.carrier) :
    lin c (fun i => K.add (u i) (K.neg (y i))) = K.add (lin c u) (K.neg (lin c y)) := by
  simp only [lin]
  rw [← finSum_neg, ← finSum_add]
  congr 1; funext i
  rw [K.left_distrib, k_mul_neg]

theorem mul_cancel_right {t t' a : K.carrier} (ha : a ≠ K.zero) (h : K.mul t a = K.mul t' a) : t = t' := by
  apply k_eq_of_sub K
  have : K.mul (K.add t (K.neg t')) a = K.zero := by
    rw [K.right_distrib, k_neg_mul, h, k_add_right_neg]
  rcases K.mul_eq_zero _ _ this with h1 | h1
  · exact h1
  · exact absurd h1 ha

theorem sep_form : ∀ (l : List (Fin d → K.carrier)), (∀ v ∈ l, ∃ i, v i ≠ K.zero) →
    ∃ c : Fin d → K.carrier, ∀ v ∈ l, lin c v ≠ K.zero := by
  intro l
  induction l with
  | nil => intro _; exact ⟨fun _ => K.zero, fun v hv => absurd hv List.not_mem_nil⟩
  | cons v l ih =>
    intro hnz
    obtain ⟨c, hc⟩ := ih (fun u hu => hnz u (List.mem_cons_of_mem _ hu))
    by_cases hv : lin c v = K.zero
    · obtain ⟨i0, hi0⟩ := hnz v (List.mem_cons_self ..)
      let P : (Fin d → K.carrier) → Nat → Prop := fun u k => K.add (lin c u) (K.mul (ncast K (k + 1)) (u i0)) ≠ K.zero
      have hu : ∀ u ∈ v :: l, ∀ k k', ¬ P u k → ¬ P u k' → k = k' := by
        intro u hu k k' h1 h2
        have h1' : K.add (lin c u) (K.mul (ncast K (k + 1)) (u i0)) = K.zero := Classical.byContradiction h1
        have h2' : K.add (lin c u) (K.mul (ncast K (k' + 1)) (u i0)) = K.zero := Classical.byContradiction h2
        by_cases ha : u i0 = K.zero
        · rw [ha, k_mul_zero, K.add_zero] at h1'
          rcases List.mem_cons.1 hu with rfl | hu'
          · exact absurd ha hi0
          · exact absurd h1' (hc u hu')
        · have e : K.add (K.mul (ncast K (k + 1)) (u i0)) (lin c u) = K.add (K.mul (ncast K (k' + 1)) (u i0)) (lin c u) := by
            rw [K.add_comm, h1', K.add_comm, h2']
          have := ncast_inj _ _ (mul_cancel_right ha (k_add_cancel K e))
          omega
      obtain ⟨k, _, hk⟩ := pick P (v :: l) (List.range (l.length + 2)) (List.nodup_range) (by simp only [List.length_cons, List.length_range]; omega) hu
      refine ⟨fun i => K.add (c i) (if i = i0 then ncast K (k + 1) else K.zero), ?_⟩
      intro u hu'
      rw [lin_pert]; exact hk u hu'
    · refine ⟨c, ?_⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu'
      · exact hv
      · exact hc u hu'

end S2
end OMA.S_mo_282027.P
namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

section S4
variable {K : CharZeroDomain} {d : Nat}

def fpprod (K : CharZeroDomain) {d : Nat} : {n : Nat} → (Fin n → PolyExpr K d) → PolyExpr K d
  | 0, _ => .const K.one
  | _ + 1, f => .mul (fpprod K (fun i => f i.castSucc)) (f (Fin.last _))

theorem eval_prod : ∀ {n : Nat} (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier),
    evalPoly K (fpprod K f) x = gf K.mul K.one (fun i => evalPoly K (f i) x) := by
  intro n
  induction n with
  | zero => intro f x; rfl
  | succ n ih => intro f x; simp only [fpprod, evalPoly, gf, ih]

theorem gf_zero : ∀ {n : Nat} (f : Fin n → K.carrier), (∃ i, f i = K.zero) → gf K.mul K.one f = K.zero := by
  intro n
  induction n with
  | zero => intro f ⟨i, _⟩; exact i.elim0
  | succ n ih =>
    intro f ⟨i, hi⟩
    simp only [gf]
    by_cases h : i = Fin.last n
    · subst h; rw [hi, k_mul_zero]
    · have hj : ∃ j : Fin n, (fun j => f j.castSucc) j = K.zero := ⟨⟨i.val, by
          have := i.isLt; have h' : i.val ≠ n := fun e => h (Fin.ext e); omega⟩, hi⟩
      rw [ih _ hj, k_zero_mul]

theorem gf_ne : ∀ {n : Nat} (f : Fin n → K.carrier), (∀ i, f i ≠ K.zero) → gf K.mul K.one f ≠ K.zero := by
  intro n
  induction n with
  | zero => intro f _; exact K.one_ne_zero
  | succ n ih =>
    intro f hf
    simp only [gf]
    exact k_mul_ne_zero K (ih _ (fun i => hf _)) (hf _)

def lpoly (c : Fin d → K.carrier) : PolyExpr K d := finPolySum K (fun i => .mul (.const (c i)) (.coord i))

theorem eval_lpoly (c x : Fin d → K.carrier) : evalPoly K (lpoly c) x = lin c x := by
  rw [lpoly, eval_sum]; rfl

def sepPoly (A : FinWeylAction K d) (c y : Fin d → K.carrier) : PolyExpr K d :=
  fpprod K (fun w : Fin A.order => .add (.const (lin c y)) (.neg (polyPullback K (A.mat w) (lpoly c))))

theorem eval_sep (A : FinWeylAction K d) (c y z : Fin d → K.carrier) :
    evalPoly K (sepPoly A c y) z = gf K.mul K.one (fun w => K.add (lin c y) (K.neg (lin c (weylAct A w z)))) := by
  rw [sepPoly, eval_prod]
  congr 1; funext w
  simp only [evalPoly, eval_pull, eval_lpoly]; rfl

theorem sep_inv (A : FinWeylAction K d) (c y : Fin d → K.carrier) : IsWeylInvariant A (sepPoly A c y) := by
  intro w0 z
  rw [eval_sep, eval_sep]
  have : ∀ w : Fin A.order, K.add (lin c y) (K.neg (lin c (weylAct A w (weylAct A w0 z)))) =
      (fun u => K.add (lin c y) (K.neg (lin c (weylAct A u z)))) (A.mul w w0) := by
    intro w; simp only; rw [act_comp]
  simp only [this]
  refine gf_reindex K.mul K.one K.mul_assoc K.mul_comm (fun u => K.add (lin c y) (K.neg (lin c (weylAct A u z)))) (fun w => A.mul w w0) (fun u => A.mul u (A.inv w0)) ?_ ?_
  · intro u; rw [A.mul_assoc, A.inv_mul, A.mul_one]
  · intro u; rw [A.mul_assoc, A.mul_inv, A.mul_one]

theorem part2 (A : FinWeylAction K d) (x y : Fin d → K.carrier) :
    (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔ WeylOrbitRel A x y := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    let vec : Fin A.order → Fin d → K.carrier := fun w i => K.add (weylAct A w x i) (K.neg (y i))
    have hnz : ∀ v ∈ List.ofFn vec, ∃ i, v i ≠ K.zero := by
      intro v hv
      obtain ⟨w, rfl⟩ := List.mem_ofFn.1 hv
      apply Classical.byContradiction; intro hall
      apply hn; refine ⟨w, funext fun i => ?_⟩
      exact k_eq_of_sub K _ _ (Classical.byContradiction fun hi => hall ⟨i, hi⟩)
    obtain ⟨c, hc⟩ := sep_form _ hnz
    have hx : evalPoly K (sepPoly A c y) x ≠ K.zero := by
      rw [eval_sep]
      apply gf_ne; intro w he
      have h1 := hc (vec w) (List.mem_ofFn.2 ⟨w, rfl⟩)
      apply h1
      simp only [vec]; rw [lin_sub]
      have : lin c (weylAct A w x) = lin c y := by
        have := k_eq_of_sub K _ _ he
        exact this.symm
      rw [this, k_add_right_neg]
    have hy : evalPoly K (sepPoly A c y) y = K.zero := by
      rw [eval_sep]
      apply gf_zero
      refine ⟨A.one, ?_⟩
      simp only [weylAct]; rw [A.act_one, k_add_right_neg]
    exact hx ((h _ (sep_inv A c y)).trans hy)
  · rintro ⟨w, rfl⟩ p hp
    exact (hp w x).symm

theorem part3 (A : FinWeylAction K d) (S : SphericalSystem K d A) :
    (∃ e : WeylQuot A → S.SphDual,
      IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
    (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y) := by
  have key : ∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
    intro x y
    constructor
    · intro h
      refine (part2 A x y).1 ?_
      intro p hp
      obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
      rw [← hδ x, ← hδ y, ← S.hcChar_sphRep, ← S.hcChar_sphRep, h]
    · intro h
      apply S.hcChar_inj
      funext δ
      rw [S.hcChar_sphRep, S.hcChar_sphRep]
      exact (part2 A x y).2 h _ (S.hcImg_inv δ)
  refine ⟨⟨Quot.lift S.sphRep (fun x y h => (key x y).2 h), ⟨?_, ?_⟩, fun x => rfl⟩, key⟩
  · intro a b hab
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact Quot.sound ((key x y).1 hab)
  · intro π
    obtain ⟨x, hx⟩ := S.subrep_surj π
    refine ⟨Quot.mk _ x, ?_⟩
    show S.sphRep x = π
    apply S.hcChar_inj
    funext δ
    rw [S.hcChar_sphRep, hx]

end S4
end OMA.S_mo_282027.P
namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

section S5
variable {K : CharZeroDomain}

theorem sl2_act0 (w : Fin (sl2WeylAction K).order) (z : Fin 1 → K.carrier) :
    weylAct (sl2WeylAction K) w z ⟨0, Nat.zero_lt_succ 0⟩ =
      (if w.val == 0 then z ⟨0, Nat.zero_lt_succ 0⟩ else K.neg (z ⟨0, Nat.zero_lt_succ 0⟩)) := by
  show K.add K.zero (K.mul (if w.val == 0 then K.one else K.neg K.one) (z ⟨0, Nat.zero_lt_succ 0⟩)) = _
  rw [K.zero_add]
  by_cases h : (w.val == 0) = true
  · simp only [h, if_true, K.one_mul]
  · simp only [h, if_false, Bool.false_eq_true, k_neg_mul, K.one_mul]

theorem fin1_ext (a b : Fin 1 → K.carrier) (h : a ⟨0, Nat.zero_lt_succ 0⟩ = b ⟨0, Nat.zero_lt_succ 0⟩) : a = b := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h

theorem cas_inv (ρ : K.carrier) : IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) := by
  intro w z
  show K.add (K.mul (weylAct (sl2WeylAction K) w z ⟨0, Nat.zero_lt_succ 0⟩) (weylAct (sl2WeylAction K) w z ⟨0, Nat.zero_lt_succ 0⟩)) (K.neg (K.mul ρ ρ)) =
    K.add (K.mul (z ⟨0, Nat.zero_lt_succ 0⟩) (z ⟨0, Nat.zero_lt_succ 0⟩)) (K.neg (K.mul ρ ρ))
  rw [sl2_act0]
  by_cases h : (w.val == 0) = true
  · simp only [h, if_true]
  · simp only [h, if_false, Bool.false_eq_true, k_neg_mul, k_mul_neg, k_neg_neg]

theorem part4 (ρ : K.carrier) :
    IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
      (∀ x y : Fin 1 → K.carrier,
        evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
          WeylOrbitRel (sl2WeylAction K) x y) := by
  refine ⟨cas_inv ρ, ?_⟩
  intro x y
  constructor
  · intro h
    have h' : K.mul (x ⟨0, Nat.zero_lt_succ 0⟩) (x ⟨0, Nat.zero_lt_succ 0⟩) = K.mul (y ⟨0, Nat.zero_lt_succ 0⟩) (y ⟨0, Nat.zero_lt_succ 0⟩) :=
      k_add_cancel K h
    obtain ⟨a, ha⟩ : ∃ a, x ⟨0, Nat.zero_lt_succ 0⟩ = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, y ⟨0, Nat.zero_lt_succ 0⟩ = b := ⟨_, rfl⟩
    rw [ha, hb] at h'
    have hfac : K.mul (K.add a (K.neg b)) (K.add a b) = K.zero := by
      rw [K.right_distrib, k_neg_mul, K.left_distrib, K.left_distrib, h', K.mul_comm a b,
        K.add_comm (K.mul b b) (K.mul b a), k_add_right_neg]
    rcases K.mul_eq_zero _ _ hfac with h1 | h1
    · have hab := k_eq_of_sub K _ _ h1
      refine ⟨⟨0, Nat.zero_lt_succ 1⟩, fin1_ext _ _ ?_⟩
      rw [sl2_act0]
      simp only [BEq.rfl, if_true]
      rw [ha, hb, hab]
    · have hab := k_neg_unique K h1
      refine ⟨⟨1, Nat.lt_succ_self 1⟩, fin1_ext _ _ ?_⟩
      rw [sl2_act0]
      have h10 : ((1 : Nat) == 0) = false := rfl
      simp only [h10, Bool.false_eq_true, if_false]
      rw [ha, hb, hab]
  · intro h
    exact (part2 (sl2WeylAction K) x y).2 h _ (cas_inv ρ)

end S5
end OMA.S_mo_282027.P
namespace OMA.S_mo_282027.P
open OMA.S_mo_282027

theorem main' : type_of% @OMA.S_mo_282027.main :=
  ⟨fun _ _ A p => part1 A p, fun _ _ A x y => part2 A x y, fun _ _ A S => part3 A S, fun _ ρ => part4 ρ⟩

end OMA.S_mo_282027.P

theorem OMA.solution : type_of% @OMA.S_mo_282027.main := OMA.S_mo_282027.P.main'
