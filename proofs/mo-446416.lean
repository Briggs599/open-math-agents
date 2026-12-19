import OMAStatements.S_mo_446416

/-! Own proof of mo-446416 (lane D141). Abstract vector spaces get a Lean.Grind.IntModule instance so
grind closes linear identities. Part 1: Hurwitz moves transported along function families (Rep);
twist existence via pair replacement in the monodromy product; far commutativity and the braid
relation are pointwise identities of the transported families. Part 2: tensoring scales the family;
Hurwitz moves permute the scalars by the braid permutation, so pure braids commute with tensoring;
GF(4) witness with scalars (1, w, w^2). Part 3: twisting by a field automorphism keeps all maps;
Frobenius witness over GF(4). Part 4: G_k inverse by solving the k-th coordinate; convolution system
with last monodromy the inverse product; Katz subspaces invariant; braid compatibility via the
intertwiner Phi(v)_i = A_i v_(i+1), Phi(v)_(i+1) = v_i + v_(i+1) - A_(i+1) v_(i+1), the last
monodromy handled by the product relation. -/

namespace OMA.S_mo_446416.Proof
open OMA.S_mo_446416

section G
variable {K : FieldK} (V : KVec K)

theorem add_zero' (x : V.Carrier) : V.add x V.zero = x := by rw [V.add_comm, V.zero_add]

def nsm : Nat → V.Carrier → V.Carrier
  | 0, _ => V.zero
  | n + 1, x => V.add (nsm n x) x

def zsm : Int → V.Carrier → V.Carrier
  | Int.ofNat n, x => nsm V n x
  | Int.negSucc n, x => V.neg (nsm V (n + 1) x)

theorem neg_add' (x : V.Carrier) : V.add x (V.neg x) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

theorem add_left_cancel' {a b c : V.Carrier} (h : V.add a b = V.add a c) : b = c := by
  have h2 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h2
  exact h2

theorem neg_unique' {a b : V.Carrier} (h : V.add a b = V.zero) : b = V.neg a :=
  add_left_cancel' V (h.trans (neg_add' V a).symm)

theorem neg_add_distrib' (a b : V.Carrier) : V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  refine (neg_unique' V ?_).symm
  rw [V.add_assoc, V.add_comm b, V.add_assoc, V.add_left_neg, add_zero', neg_add']

theorem neg_neg' (a : V.Carrier) : V.neg (V.neg a) = a :=
  (neg_unique' V (V.add_left_neg a)).symm

theorem nsm_add (n m : Nat) (x : V.Carrier) : nsm V (n + m) x = V.add (nsm V n x) (nsm V m x) := by
  induction m with
  | zero => simp only [Nat.add_zero, nsm]; rw [add_zero']
  | succ m ih => rw [← Nat.add_assoc]; simp only [nsm]; rw [ih, V.add_assoc]

theorem zsm_succ (n : Int) (x : V.Carrier) : zsm V (n + 1) x = V.add (zsm V n x) x := by
  cases n with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      show nsm V 0 x = V.add (V.neg (nsm V 1 x)) x
      simp only [nsm]; rw [V.zero_add, V.add_left_neg]
    | succ n =>
      show V.neg (nsm V (n + 1) x) = V.add (V.neg (nsm V (n + 2) x)) x
      simp only [nsm]
      rw [neg_add_distrib' V (V.add (nsm V n x) x) x, V.add_assoc, V.add_left_neg, add_zero']

theorem zsm_pred (n : Int) (x : V.Carrier) : zsm V (n - 1) x = V.add (zsm V n x) (V.neg x) := by
  have h := zsm_succ V (n - 1) x
  rw [Int.sub_add_cancel] at h
  rw [h, V.add_assoc, neg_add', add_zero']

theorem zsm_add_nat (n : Int) (k : Nat) (x : V.Carrier) :
    zsm V (n + (k : Int)) x = V.add (zsm V n x) (zsm V (k : Int) x) := by
  induction k with
  | zero => show zsm V (n + 0) x = V.add (zsm V n x) (nsm V 0 x)
            rw [Int.add_zero]; simp only [nsm]; rw [add_zero']
  | succ k ih =>
    have e1 : n + ((k + 1 : Nat) : Int) = (n + (k : Int)) + 1 := by omega
    have e2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [e1, zsm_succ, ih, e2, zsm_succ, V.add_assoc]

theorem zsm_add_neg (n : Int) (k : Nat) (x : V.Carrier) :
    zsm V (n + Int.negSucc k) x = V.add (zsm V n x) (zsm V (Int.negSucc k) x) := by
  induction k with
  | zero =>
    have e1 : n + Int.negSucc 0 = n - 1 := by omega
    rw [e1, zsm_pred]
    show V.add (zsm V n x) (V.neg x) = V.add (zsm V n x) (V.neg (V.add V.zero x))
    rw [V.zero_add]
  | succ k ih =>
    have e1 : n + Int.negSucc (k + 1) = (n + Int.negSucc k) - 1 := by omega
    have e2 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
    rw [e1, zsm_pred, ih, e2, zsm_pred, V.add_assoc]

theorem zsm_add (n m : Int) (x : V.Carrier) :
    zsm V (n + m) x = V.add (zsm V n x) (zsm V m x) := by
  cases m with
  | ofNat k => exact zsm_add_nat V n k x
  | negSucc k => exact zsm_add_neg V n k x

instance intMod : Lean.Grind.IntModule V.Carrier where
  zero := V.zero
  add := V.add
  neg := V.neg
  sub a b := V.add a (V.neg b)
  add_zero := add_zero' V
  add_comm := V.add_comm
  add_assoc := V.add_assoc
  neg_add_cancel := V.add_left_neg
  sub_eq_add_neg _ _ := rfl
  nsmul := ⟨nsm V⟩
  zsmul := ⟨zsm V⟩
  zero_zsmul _ := rfl
  one_zsmul x := by show V.add V.zero x = x; exact V.zero_add x
  add_zsmul n m x := zsm_add V n m x
  zsmul_natCast_eq_nsmul _ _ := rfl

theorem addE (a b : V.Carrier) : V.add a b = a + b := rfl
theorem negE (a : V.Carrier) : V.neg a = -a := rfl
theorem zeroE : V.zero = (0 : V.Carrier) := rfl


end G

/-! ## Evaluation of composites along lists -/

def ev {α : Type} {n : Nat} (F : Fin n → α → α) : List (Fin n) → α → α
  | [], x => x
  | k :: l, x => F k (ev F l x)

theorem compList_ev {K : FieldK} {V : KVec K} {n : Nat} (mono : Fin n → KLinEquiv V V)
    (l : List (Fin n)) (x : V.Carrier) :
    (compList (l.map mono)).toFun x = ev (fun k => (mono k).toFun) l x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (mono a).toFun ih

theorem ev_append {α : Type} {n : Nat} (F : Fin n → α → α) (p q : List (Fin n)) (x : α) :
    ev F (p ++ q) x = ev F p (ev F q x) := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg (F a) ih

theorem ev_congr {α : Type} {n : Nat} (F G : Fin n → α → α) (l : List (Fin n))
    (h : ∀ k, k ∈ l → ∀ y, F k y = G k y) (x : α) : ev F l x = ev G l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show F a (ev F l x) = G a (ev G l x)
    rw [ih (fun k hk => h k (List.mem_cons_of_mem a hk)), h a (List.mem_cons_self) ]

theorem fr_split {n i : Nat} (hi : i + 1 < n) :
    List.finRange n = (List.finRange n).take i ++
      (⟨i, Nat.lt_of_succ_lt hi⟩ :: ⟨i + 1, hi⟩ :: (List.finRange n).drop (i + 2)) := by
  have h1 : i < (List.finRange n).length := by rw [List.length_finRange]; omega
  have h2 : i + 1 < (List.finRange n).length := by rw [List.length_finRange]; omega
  conv => lhs; rw [← List.take_append_drop i (List.finRange n)]
  rw [List.drop_eq_getElem_cons h1, List.drop_eq_getElem_cons h2, List.getElem_finRange,
    List.getElem_finRange]
  rfl

theorem fr_take {n i : Nat} (k : Fin n) (hk : k ∈ (List.finRange n).take i) : k.val < i := by
  rw [List.mem_take_iff_getElem] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  rw [List.getElem_finRange]
  show j < i
  omega

theorem fr_drop {n i : Nat} (k : Fin n) (hk : k ∈ (List.finRange n).drop i) : i ≤ k.val := by
  rw [List.mem_drop_iff_getElem] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  rw [List.getElem_finRange]
  show i ≤ i + j
  omega

theorem ev_pair {α : Type} {n i : Nat} (hi : i + 1 < n) (F G : Fin n → α → α)
    (hoff : ∀ k : Fin n, k.val ≠ i → k.val ≠ i + 1 → ∀ y, F k y = G k y)
    (hpair : ∀ y, F ⟨i, Nat.lt_of_succ_lt hi⟩ (F ⟨i + 1, hi⟩ y) =
      G ⟨i, Nat.lt_of_succ_lt hi⟩ (G ⟨i + 1, hi⟩ y)) (x : α) :
    ev F (List.finRange n) x = ev G (List.finRange n) x := by
  rw [fr_split hi, ev_append, ev_append]
  have hq : ev F ((List.finRange n).drop (i + 2)) x = ev G ((List.finRange n).drop (i + 2)) x :=
    ev_congr F G _ (fun k hk y => by
      have := fr_drop k hk
      exact hoff k (by omega) (by omega) y) x
  show ev F _ (F _ (F _ _)) = ev G _ (G _ (G _ _))
  rw [hq, hpair]
  exact ev_congr F G _ (fun k hk y => by
    have := fr_take k hk
    exact hoff k (by omega) (by omega) y) _

/-! ## Function families and their Hurwitz moves -/

section Fam
variable {α : Type} {n : Nat}

def hmF (F G : Fin n → α → α) (i : Nat) (hi : i + 1 < n) : Fin n → α → α := fun k =>
  if k.val = i then fun x => F ⟨i, Nat.lt_of_succ_lt hi⟩ (F ⟨i + 1, hi⟩ (G ⟨i, Nat.lt_of_succ_lt hi⟩ x))
  else if k.val = i + 1 then F ⟨i, Nat.lt_of_succ_lt hi⟩
  else F k

def hmG (F G : Fin n → α → α) (i : Nat) (hi : i + 1 < n) : Fin n → α → α := fun k =>
  if k.val = i then fun x => F ⟨i, Nat.lt_of_succ_lt hi⟩ (G ⟨i + 1, hi⟩ (G ⟨i, Nat.lt_of_succ_lt hi⟩ x))
  else if k.val = i + 1 then G ⟨i, Nat.lt_of_succ_lt hi⟩
  else G k

def hiF (F G : Fin n → α → α) (i : Nat) (hi : i + 1 < n) : Fin n → α → α := fun k =>
  if k.val = i then F ⟨i + 1, hi⟩
  else if k.val = i + 1 then fun x => G ⟨i + 1, hi⟩ (F ⟨i, Nat.lt_of_succ_lt hi⟩ (F ⟨i + 1, hi⟩ x))
  else F k

def hiG (F G : Fin n → α → α) (i : Nat) (hi : i + 1 < n) : Fin n → α → α := fun k =>
  if k.val = i then G ⟨i + 1, hi⟩
  else if k.val = i + 1 then fun x => G ⟨i + 1, hi⟩ (G ⟨i, Nat.lt_of_succ_lt hi⟩ (F ⟨i + 1, hi⟩ x))
  else G k

def InvF (F G : Fin n → α → α) : Prop := (∀ k x, G k (F k x) = x) ∧ (∀ k x, F k (G k x) = x)

theorem inv_hm {F G : Fin n → α → α} (h : InvF F G) (i : Nat) (hi : i + 1 < n) :
    InvF (hmF F G i hi) (hmG F G i hi) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro k x
    unfold hmF hmG
    by_cases a : k.val = i
    · simp only [a, if_true]; rw [h1, h1, h2]
    · by_cases b : k.val = i + 1
      · simp only [b, Nat.succ_ne_self, if_true, if_false]; rw [h1]
      · simp only [a, b, if_false]; rw [h1]
  · intro k x
    unfold hmF hmG
    by_cases a : k.val = i
    · simp only [a, if_true]; rw [h1, h2, h2]
    · by_cases b : k.val = i + 1
      · simp only [b, Nat.succ_ne_self, if_true, if_false]; rw [h2]
      · simp only [a, b, if_false]; rw [h2]

theorem inv_hi {F G : Fin n → α → α} (h : InvF F G) (i : Nat) (hi : i + 1 < n) :
    InvF (hiF F G i hi) (hiG F G i hi) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro k x
    unfold hiF hiG
    by_cases a : k.val = i
    · simp only [a, if_true]; rw [h1]
    · by_cases b : k.val = i + 1
      · simp only [b, Nat.succ_ne_self, if_true, if_false]; rw [h2, h1, h1]
      · simp only [a, b, if_false]; rw [h1]
  · intro k x
    unfold hiF hiG
    by_cases a : k.val = i
    · simp only [a, if_true]; rw [h2]
    · by_cases b : k.val = i + 1
      · simp only [b, Nat.succ_ne_self, if_true, if_false]; rw [h2, h2, h1]
      · simp only [a, b, if_false]; rw [h2]

end Fam

/-! ## Representations of local systems by function families -/

section Rep
variable {K : FieldK} {n : Nat}

def Rep (X : LocSys K n) {W : KVec K} (e : KLinEquiv W X.V) (F : Fin n → W.Carrier → W.Carrier) :
    Prop := ∀ k x, (X.mono k).toFun (e.toFun x) = e.toFun (F k x)

def monoF (X : LocSys K n) : Fin n → X.V.Carrier → X.V.Carrier := fun k => (X.mono k).toFun
def monoG (X : LocSys K n) : Fin n → X.V.Carrier → X.V.Carrier := fun k => (X.mono k).invFun

theorem inv_mono (X : LocSys K n) : InvF (monoF X) (monoG X) :=
  ⟨fun k x => (X.mono k).left_inv x, fun k x => (X.mono k).right_inv x⟩

theorem rep_self (X : LocSys K n) : Rep X (KLinEquiv.id X.V) (monoF X) := fun _ _ => rfl

theorem rep_inv {X : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V}
    {F G : Fin n → W.Carrier → W.Carrier} (hr : Rep X e F) (hFG : InvF F G) (k : Fin n)
    (x : W.Carrier) : (X.mono k).invFun (e.toFun x) = e.toFun (G k x) := by
  have h := hr k (G k x)
  rw [hFG.2] at h
  rw [← h, (X.mono k).left_inv]

theorem rep_tw {M M' : LocSys K n} {W : KVec K} {e : KLinEquiv W M.V}
    {F G : Fin n → W.Carrier → W.Carrier} (hr : Rep M e F) (hFG : InvF F G)
    {i : Nat} {hi : i + 1 < n} (ht : IsHurwitzTwist i hi M M') :
    ∃ e' : KLinEquiv W M'.V, Rep M' e' (hmF F G i hi) := by
  obtain ⟨f, hf⟩ := ht
  refine ⟨f.comp e, fun k x => ?_⟩
  show (M'.mono k).toFun (f.toFun (e.toFun x)) = f.toFun (e.toFun (hmF F G i hi k x))
  rw [← hf k (e.toFun x)]
  congr 1
  unfold hurwitzMono hmF
  by_cases a : k.val = i
  · simp only [a, if_true]
    show (M.mono _).toFun ((M.mono _).toFun ((M.mono _).invFun (e.toFun x))) = _
    rw [rep_inv hr hFG, hr, hr]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]; rw [hr]
    · simp only [a, b, if_false]; rw [hr]

theorem rep_twi {M M' : LocSys K n} {W : KVec K} {e : KLinEquiv W M.V}
    {F G : Fin n → W.Carrier → W.Carrier} (hr : Rep M e F) (hFG : InvF F G)
    {i : Nat} {hi : i + 1 < n} (ht : IsHurwitzTwistInv i hi M M') :
    ∃ e' : KLinEquiv W M'.V, Rep M' e' (hiF F G i hi) := by
  obtain ⟨f, hf⟩ := ht
  refine ⟨f.comp e, fun k x => ?_⟩
  show (M'.mono k).toFun (f.toFun (e.toFun x)) = f.toFun (e.toFun (hiF F G i hi k x))
  rw [← hf k (e.toFun x)]
  congr 1
  unfold hurwitzMonoInv hiF
  by_cases a : k.val = i
  · simp only [a, if_true]; rw [hr]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]
      show (M.mono _).invFun ((M.mono _).toFun ((M.mono _).toFun (e.toFun x))) = _
      rw [hr, hr, rep_inv hr hFG]
    · simp only [a, b, if_false]; rw [hr]

theorem rep_iso {X Y : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V} {e' : KLinEquiv W Y.V}
    {F F' : Fin n → W.Carrier → W.Carrier} (hX : Rep X e F) (hY : Rep Y e' F')
    (hF : ∀ k x, F k x = F' k x) : Nonempty (LocSysIso X Y) := by
  refine ⟨⟨e'.comp e.symm, fun k x => ?_⟩⟩
  show e'.toFun (e.invFun ((X.mono k).toFun x)) = (Y.mono k).toFun (e'.toFun (e.invFun x))
  have hx : x = e.toFun (e.invFun x) := (e.right_inv x).symm
  rw [hx, hX, e.left_inv, e.right_inv, hY, hF]

end Rep

/-! ## Part 1 -/

section P1
variable {K : FieldK} {n : Nat}

theorem pure_gen (i : Nat) (hi : i + 1 < n) : IsPureBraid (pureGen i hi : BraidWord n) := by
  intro k
  apply Fin.ext
  simp only [pureGen, braidPerm]
  by_cases a : k.val = i
  · simp [a]
  · by_cases b : k.val = i + 1
    · simp [b]
    · simp [a, b]

theorem prod_hm (L : LocSys K n) (i : Nat) (hi : i + 1 < n) (x : L.V.Carrier) :
    (compList ((List.finRange n).map (hurwitzMono L i hi))).toFun x = x := by
  rw [compList_ev]
  have := L.prod_eq_id x
  rw [compList_ev] at this
  refine Eq.trans (ev_pair hi _ _ (fun k a b y => ?_) (fun y => ?_) x) this
  · show (hurwitzMono L i hi k).toFun y = (L.mono k).toFun y
    unfold hurwitzMono; simp only [a, b, if_false]
  · show (hurwitzMono L i hi _).toFun ((hurwitzMono L i hi _).toFun y) = _
    unfold hurwitzMono
    simp only [Nat.succ_ne_self, if_true, if_false]
    show (L.mono _).toFun ((L.mono _).toFun ((L.mono _).invFun ((L.mono _).toFun y))) = _
    rw [(L.mono _).left_inv]

theorem prod_hmi (L : LocSys K n) (i : Nat) (hi : i + 1 < n) (x : L.V.Carrier) :
    (compList ((List.finRange n).map (hurwitzMonoInv L i hi))).toFun x = x := by
  rw [compList_ev]
  have := L.prod_eq_id x
  rw [compList_ev] at this
  refine Eq.trans (ev_pair hi _ _ (fun k a b y => ?_) (fun y => ?_) x) this
  · show (hurwitzMonoInv L i hi k).toFun y = (L.mono k).toFun y
    unfold hurwitzMonoInv; simp only [a, b, if_false]
  · show (hurwitzMonoInv L i hi _).toFun ((hurwitzMonoInv L i hi _).toFun y) = _
    unfold hurwitzMonoInv
    simp only [Nat.succ_ne_self, if_true, if_false]
    show (L.mono _).toFun ((L.mono _).invFun ((L.mono _).toFun ((L.mono _).toFun y))) = _
    rw [(L.mono _).right_inv]

def twLS (L : LocSys K n) (i : Nat) (hi : i + 1 < n) : LocSys K n :=
  ⟨L.V, hurwitzMono L i hi, prod_hm L i hi⟩

def twiLS (L : LocSys K n) (i : Nat) (hi : i + 1 < n) : LocSys K n :=
  ⟨L.V, hurwitzMonoInv L i hi, prod_hmi L i hi⟩

theorem tw_twLS (L : LocSys K n) (i : Nat) (hi : i + 1 < n) : IsHurwitzTwist i hi L (twLS L i hi) :=
  ⟨KLinEquiv.id L.V, fun _ _ => rfl⟩

theorem twi_twiLS (L : LocSys K n) (i : Nat) (hi : i + 1 < n) :
    IsHurwitzTwistInv i hi L (twiLS L i hi) :=
  ⟨KLinEquiv.id L.V, fun _ _ => rfl⟩

theorem p1_exist (L : LocSys K n) (i : Nat) (hi : i + 1 < n) :
    ∃ L', IsHurwitzTwist i hi L L' ∧ IsHurwitzTwistInv i hi L' L := by
  refine ⟨twLS L i hi, tw_twLS L i hi, ⟨KLinEquiv.id L.V, fun k (x : L.V.Carrier) => ?_⟩⟩
  show (hurwitzMonoInv (twLS L i hi) i hi k).toFun x = (L.mono k).toFun x
  unfold hurwitzMonoInv
  by_cases a : k.val = i
  · simp only [a, if_true]
    have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext a
    subst hk
    show (hurwitzMono L i hi _).toFun x = _
    unfold hurwitzMono; simp only [Nat.succ_ne_self, if_true, if_false]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]
      have hk : k = ⟨i + 1, hi⟩ := Fin.ext b
      subst hk
      show (hurwitzMono L i hi _).invFun ((hurwitzMono L i hi _).toFun
        ((hurwitzMono L i hi _).toFun x)) = _
      unfold hurwitzMono; simp only [Nat.succ_ne_self, if_true, if_false]
      show (L.mono _).invFun ((L.mono _).toFun ((L.mono _).toFun ((L.mono _).invFun
        ((L.mono _).toFun x)))) = _
      rw [(L.mono _).left_inv, (L.mono _).left_inv]
    · simp only [a, b, if_false]
      show (hurwitzMono L i hi k).toFun x = _
      unfold hurwitzMono; simp only [a, b, if_false]

theorem p1_exist' (L : LocSys K n) (i : Nat) (hi : i + 1 < n) :
    ∃ L', IsHurwitzTwistInv i hi L L' ∧ IsHurwitzTwist i hi L' L := by
  refine ⟨twiLS L i hi, twi_twiLS L i hi, ⟨KLinEquiv.id L.V, fun k (x : L.V.Carrier) => ?_⟩⟩
  show (hurwitzMono (twiLS L i hi) i hi k).toFun x = (L.mono k).toFun x
  unfold hurwitzMono
  by_cases a : k.val = i
  · simp only [a, if_true]
    have hk : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext a
    subst hk
    show (hurwitzMonoInv L i hi _).toFun ((hurwitzMonoInv L i hi _).toFun
        ((hurwitzMonoInv L i hi _).invFun x)) = _
    unfold hurwitzMonoInv; simp only [Nat.succ_ne_self, if_true, if_false]
    show (L.mono _).toFun ((L.mono _).invFun ((L.mono _).toFun ((L.mono _).toFun
        ((L.mono _).invFun x)))) = _
    rw [(L.mono _).right_inv, (L.mono _).right_inv]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]
      have hk : k = ⟨i + 1, hi⟩ := Fin.ext b
      subst hk
      show (hurwitzMonoInv L i hi _).toFun x = _
      unfold hurwitzMonoInv; simp only [Nat.succ_ne_self, if_true, if_false]
    · simp only [a, b, if_false]
      show (hurwitzMonoInv L i hi k).toFun x = _
      unfold hurwitzMonoInv; simp only [a, b, if_false]

end P1

section P1b
variable {α : Type} {n : Nat}

theorem far_eq (F G : Fin n → α → α) (i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) (k : Fin n) (x : α) :
    hmF (hmF F G i hi) (hmG F G i hi) j hj k x = hmF (hmF F G j hj) (hmG F G j hj) i hi k x := by
  have h1 : ¬ j = i := by omega
  have h2 : ¬ j = i + 1 := by omega
  have h3 : ¬ j + 1 = i := by omega
  have h4 : ¬ j + 1 = i + 1 := by omega
  have h5 : ¬ i = j := by omega
  have h6 : ¬ i = j + 1 := by omega
  have h7 : ¬ i + 1 = j := by omega
  have h8 : ¬ i + 1 = j + 1 := by omega
  simp only [hmF, hmG]
  by_cases a : k.val = i
  · simp only [a, h1, h2, h3, h4, h5, h6, h7, h8, Nat.succ_ne_self, if_true, if_false]
  · by_cases b : k.val = i + 1
    · simp only [b, h1, h2, h3, h4, h5, h6, h7, h8, Nat.succ_ne_self, if_true, if_false]
    · by_cases c : k.val = j
      · simp only [a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, Nat.succ_ne_self, if_true, if_false]
      · by_cases d : k.val = j + 1
        · simp only [a, b, d, h1, h2, h3, h4, h5, h6, h7, h8, Nat.succ_ne_self, if_true, if_false]
        · simp only [a, b, c, d, if_false]

theorem braid_eq (F G : Fin n → α → α) (hFG : InvF F G) (i : Nat) (hi : i + 1 < n)
    (hi1 : i + 1 + 1 < n) (k : Fin n) (x : α) :
    hmF (hmF (hmF F G i hi) (hmG F G i hi) (i + 1) hi1)
        (hmG (hmF F G i hi) (hmG F G i hi) (i + 1) hi1) i hi k x =
    hmF (hmF (hmF F G (i + 1) hi1) (hmG F G (i + 1) hi1) i hi)
        (hmG (hmF F G (i + 1) hi1) (hmG F G (i + 1) hi1) i hi) (i + 1) hi1 k x := by
  obtain ⟨g1, g2⟩ := hFG
  have e1 : ¬ i + 1 + 1 = i := by omega
  have e2 : ¬ i + 1 + 1 = i + 1 := by omega
  have e3 : ¬ i = i + 1 + 1 := by omega
  have e4 : ¬ i = i + 1 := by omega
  simp only [hmF, hmG]
  by_cases a : k.val = i
  · simp only [a, e1, e2, e3, e4, Nat.succ_ne_self, if_true, if_false, g1, g2]
  · by_cases b : k.val = i + 1
    · simp only [b, e1, e2, e3, e4, Nat.succ_ne_self, if_true, if_false, g1, g2]
    · by_cases c : k.val = i + 1 + 1
      · simp only [a, b, c, e1, e2, e3, e4, Nat.succ_ne_self, if_true, if_false, g1, g2]
      · simp only [a, b, c, if_false]

end P1b

section P1c
variable {K : FieldK}

theorem p1_far (n i j : Nat) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j)
    (L L₁ L₂ L₁₂ L₂₁ : LocSys K n)
    (t1 : IsHurwitzTwist i hi L L₁) (t12 : IsHurwitzTwist j hj L₁ L₁₂)
    (t2 : IsHurwitzTwist j hj L L₂) (t21 : IsHurwitzTwist i hi L₂ L₂₁) :
    Nonempty (LocSysIso L₁₂ L₂₁) := by
  have i0 := inv_mono L
  obtain ⟨e1, r1⟩ := rep_tw (rep_self L) i0 t1
  obtain ⟨e12, r12⟩ := rep_tw r1 (inv_hm i0 i hi) t12
  obtain ⟨e2, r2⟩ := rep_tw (rep_self L) i0 t2
  obtain ⟨e21, r21⟩ := rep_tw r2 (inv_hm i0 j hj) t21
  exact rep_iso r12 r21 (fun k x => far_eq _ _ i j hi hj hij k x)

theorem p1_braid (n i : Nat) (hi : i + 1 < n) (hi1 : i + 2 < n)
    (L A₁ A₂ A₃ B₁ B₂ B₃ : LocSys K n)
    (a1 : IsHurwitzTwist i hi L A₁) (a2 : IsHurwitzTwist (i + 1) hi1 A₁ A₂)
    (a3 : IsHurwitzTwist i hi A₂ A₃)
    (b1 : IsHurwitzTwist (i + 1) hi1 L B₁) (b2 : IsHurwitzTwist i hi B₁ B₂)
    (b3 : IsHurwitzTwist (i + 1) hi1 B₂ B₃) :
    Nonempty (LocSysIso A₃ B₃) := by
  have i0 := inv_mono L
  obtain ⟨_, r1⟩ := rep_tw (rep_self L) i0 a1
  have i1 := inv_hm i0 i hi
  obtain ⟨_, r2⟩ := rep_tw r1 i1 a2
  have i2 := inv_hm i1 (i + 1) hi1
  obtain ⟨_, r3⟩ := rep_tw r2 i2 a3
  obtain ⟨_, s1⟩ := rep_tw (rep_self L) i0 b1
  have j1 := inv_hm i0 (i + 1) hi1
  obtain ⟨_, s2⟩ := rep_tw s1 j1 b2
  have j2 := inv_hm j1 i hi
  obtain ⟨_, s3⟩ := rep_tw s2 j2 b3
  exact rep_iso r3 s3 (fun k x => braid_eq _ _ i0 i hi hi1 k x)

end P1c

/-! ## Part 2: rank-one tensoring -/

section P2
variable {K : FieldK} {n : Nat}

def scl {W : KVec K} (d : Fin n → K.Carrier) (F : Fin n → W.Carrier → W.Carrier) :
    Fin n → W.Carrier → W.Carrier := fun k x => W.smul (d k) (F k x)

def LinF {W : KVec K} (F : Fin n → W.Carrier → W.Carrier) : Prop :=
  ∀ k c x, F k (W.smul c x) = W.smul c (F k x)

def sw (i : Nat) (hi : i + 1 < n) (k' : Fin n) : Fin n :=
  if k'.val = i then ⟨i + 1, hi⟩
  else if k'.val = i + 1 then ⟨i, Nat.lt_of_succ_lt hi⟩
  else k'

def swp (d : Fin n → K.Carrier) (i : Nat) (hi : i + 1 < n) : Fin n → K.Carrier := fun k =>
  if k.val = i then d ⟨i + 1, hi⟩
  else if k.val = i + 1 then d ⟨i, Nat.lt_of_succ_lt hi⟩
  else d k

theorem swp_perm (d : Fin n → K.Carrier) (i : Nat) (hi : i + 1 < n) (p : Fin n) :
    swp d i hi (sw i hi p) = d p := by
  unfold swp sw
  by_cases a : p.val = i
  · simp only [a, Nat.succ_ne_self, if_true, if_false]
    exact congrArg d (Fin.ext a.symm)
  · by_cases b : p.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]
      exact congrArg d (Fin.ext b.symm)
    · simp only [a, b, if_false]

theorem swp_ne {d : Fin n → K.Carrier} (hd : ∀ k, d k ≠ K.zero) (i : Nat) (hi : i + 1 < n)
    (k : Fin n) : swp d i hi k ≠ K.zero := by
  unfold swp
  split
  · exact hd _
  · split
    · exact hd _
    · exact hd _

theorem rep_congr {X : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V}
    {F F2 : Fin n → W.Carrier → W.Carrier} (h : Rep X e F) (hF : ∀ k x, F k x = F2 k x) :
    Rep X e F2 := fun k x => (h k x).trans (congrArg e.toFun (hF k x))

theorem rep_isoL {X Y : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V}
    {F : Fin n → W.Carrier → W.Carrier} (h : Rep X e F) (f : LocSysIso X Y) :
    Rep Y (f.equiv.comp e) F := by
  intro k x
  show (Y.mono k).toFun (f.equiv.toFun (e.toFun x)) = f.equiv.toFun (e.toFun (F k x))
  rw [← f.comm, h]

theorem k_inv_mul (a : K.Carrier) (ha : a ≠ K.zero) : K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv_cancel a ha

theorem k_cancel1 (a b : K.Carrier) (ha : a ≠ K.zero) : K.mul a (K.mul b (K.inv a)) = b := by
  rw [K.mul_comm b, ← K.mul_assoc, K.mul_inv_cancel a ha, K.one_mul]

theorem k_cancel2 (a b : K.Carrier) (hb : b ≠ K.zero) : K.mul (K.inv b) (K.mul a b) = a := by
  rw [K.mul_comm a, ← K.mul_assoc, k_inv_mul b hb, K.one_mul]

theorem inv_scl {W : KVec K} {F G : Fin n → W.Carrier → W.Carrier} (h : InvF F G)
    (hF : LinF F) (hG : LinF G) (d : Fin n → K.Carrier) (hd : ∀ k, d k ≠ K.zero) :
    InvF (scl d F) (scl (fun k => K.inv (d k)) G) := by
  constructor
  · intro k x
    show W.smul (K.inv (d k)) (G k (W.smul (d k) (F k x))) = x
    rw [hG, ← W.mul_smul, k_inv_mul _ (hd k), W.one_smul, h.1]
  · intro k x
    show W.smul (d k) (F k (W.smul (K.inv (d k)) (G k x))) = x
    rw [hF, ← W.mul_smul, K.mul_inv_cancel _ (hd k), W.one_smul, h.2]

theorem lin_hm {W : KVec K} {F G : Fin n → W.Carrier → W.Carrier} (hF : LinF F) (hG : LinF G)
    (i : Nat) (hi : i + 1 < n) : LinF (hmF F G i hi) ∧ LinF (hmG F G i hi) := by
  unfold LinF at hF hG
  constructor
  · intro k c x; unfold hmF; split
    · simp only [hF, hG]
    · split <;> simp only [hF]
  · intro k c x; unfold hmG; split
    · simp only [hF, hG]
    · split <;> simp only [hG]

theorem lin_hi {W : KVec K} {F G : Fin n → W.Carrier → W.Carrier} (hF : LinF F) (hG : LinF G)
    (i : Nat) (hi : i + 1 < n) : LinF (hiF F G i hi) ∧ LinF (hiG F G i hi) := by
  unfold LinF at hF hG
  constructor
  · intro k c x; unfold hiF; split
    · simp only [hF]
    · split
      · simp only [hF, hG]
      · simp only [hF]
  · intro k c x; unfold hiG; split
    · simp only [hG]
    · split
      · simp only [hF, hG]
      · simp only [hG]

theorem hm_scl {W : KVec K} {F G : Fin n → W.Carrier → W.Carrier} (hF : LinF F) (hG : LinF G)
    (d : Fin n → K.Carrier) (hd : ∀ k, d k ≠ K.zero) (i : Nat) (hi : i + 1 < n) (k : Fin n)
    (x : W.Carrier) :
    hmF (scl d F) (scl (fun k => K.inv (d k)) G) i hi k x = scl (swp d i hi) (hmF F G i hi) k x := by
  unfold LinF at hF hG
  unfold hmF scl swp
  by_cases a : k.val = i
  · simp only [a, if_true, hF, hG, ← W.mul_smul]
    rw [k_cancel1 _ _ (hd _)]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false]
    · simp only [a, b, if_false]

theorem hi_scl {W : KVec K} {F G : Fin n → W.Carrier → W.Carrier} (hF : LinF F) (hG : LinF G)
    (d : Fin n → K.Carrier) (hd : ∀ k, d k ≠ K.zero) (i : Nat) (hi : i + 1 < n) (k : Fin n)
    (x : W.Carrier) :
    hiF (scl d F) (scl (fun k => K.inv (d k)) G) i hi k x = scl (swp d i hi) (hiF F G i hi) k x := by
  unfold LinF at hF hG
  unfold hiF scl swp
  by_cases a : k.val = i
  · simp only [a, if_true]
  · by_cases b : k.val = i + 1
    · simp only [b, Nat.succ_ne_self, if_true, if_false, hF, hG, ← W.mul_smul]
      rw [k_cancel2 _ _ (hd _)]
    · simp only [a, b, if_false]

theorem rel_scl {w : BraidWord n} {X Y : LocSys K n} (h : BraidActionRel w X Y) :
    ∀ {W : KVec K} {e : KLinEquiv W X.V} {F G : Fin n → W.Carrier → W.Carrier}
      {d : Fin n → K.Carrier} {Xt Yt : LocSys K n} {et : KLinEquiv W Xt.V},
      Rep X e F → InvF F G → LinF F → LinF G → (∀ k, d k ≠ K.zero) →
      Rep Xt et (scl d F) → BraidActionRel w Xt Yt →
      ∃ (e1 : KLinEquiv W Y.V) (e2 : KLinEquiv W Yt.V) (F' G' : Fin n → W.Carrier → W.Carrier)
        (d' : Fin n → K.Carrier),
        Rep Y e1 F' ∧ Rep Yt e2 (scl d' F') ∧ InvF F' G' ∧ LinF F' ∧ LinF G' ∧
        (∀ k, d' k ≠ K.zero) ∧ (∀ k, d' (braidPerm w k) = d k) := by
  induction h with
  | nil f =>
    intro W e F G d Xt Yt et hr hinv hlF hlG hd hrt h2
    cases h2 with
    | nil g =>
      exact ⟨f.equiv.comp e, g.equiv.comp et, F, G, d, rep_isoL hr f, rep_isoL hrt g, hinv, hlF,
        hlG, hd, fun _ => rfl⟩
  | @pos i hi w X M Y hw ht ih =>
    intro W e F G d Xt Yt et hr hinv hlF hlG hd hrt h2
    cases h2 with
    | pos hw2 ht2 =>
      obtain ⟨e1, e2, F', G', d', r1, r2, hinv', l1, l2, hd', hp⟩ :=
        ih hr hinv hlF hlG hd hrt hw2
      obtain ⟨e3, r3⟩ := rep_tw r1 hinv' ht
      obtain ⟨e4, r4⟩ := rep_tw r2 (inv_scl hinv' l1 l2 d' hd') ht2
      exact ⟨e3, e4, hmF F' G' i hi, hmG F' G' i hi, swp d' i hi, r3,
        rep_congr r4 (hm_scl l1 l2 d' hd' i hi), inv_hm hinv' i hi, (lin_hm l1 l2 i hi).1,
        (lin_hm l1 l2 i hi).2, swp_ne hd' i hi, fun k => (swp_perm d' i hi _).trans (hp k)⟩
  | @neg i hi w X M Y hw ht ih =>
    intro W e F G d Xt Yt et hr hinv hlF hlG hd hrt h2
    cases h2 with
    | neg hw2 ht2 =>
      obtain ⟨e1, e2, F', G', d', r1, r2, hinv', l1, l2, hd', hp⟩ :=
        ih hr hinv hlF hlG hd hrt hw2
      obtain ⟨e3, r3⟩ := rep_twi r1 hinv' ht
      obtain ⟨e4, r4⟩ := rep_twi r2 (inv_scl hinv' l1 l2 d' hd') ht2
      exact ⟨e3, e4, hiF F' G' i hi, hiG F' G' i hi, swp d' i hi, r3,
        rep_congr r4 (hi_scl l1 l2 d' hd' i hi), inv_hi hinv' i hi, (lin_hi l1 l2 i hi).1,
        (lin_hi l1 l2 i hi).2, swp_ne hd' i hi, fun k => (swp_perm d' i hi _).trans (hp k)⟩

theorem ev_scl {W : KVec K} (F : Fin n → W.Carrier → W.Carrier) (hF : LinF F)
    (c : Fin n → K.Carrier) (l : List (Fin n)) (x : W.Carrier) :
    ev (scl c F) l x = W.smul (fieldProd K (l.map c)) (ev F l x) := by
  induction l with
  | nil => exact (W.one_smul x).symm
  | cons a l ih =>
    show W.smul (c a) (F a (ev (scl c F) l x)) = W.smul (K.mul (c a) (fieldProd K (l.map c))) _
    rw [ih, hF, W.mul_smul]
    rfl

def tensLS (L : RankOneLocSys K n) (V : LocSys K n) : LocSys K n where
  V := V.V
  mono := fun k => KLinEquiv.scale (L.sc k) (L.sc_ne_zero k) (V.mono k)
  prod_eq_id := fun x => by
    rw [compList_ev]
    have h := ev_scl (monoF V) (fun k c y => (V.mono k).map_smul c y) L.sc (List.finRange n) x
    have h2 := V.prod_eq_id x
    rw [compList_ev] at h2
    exact h.trans (by rw [L.prod_eq_one, V.V.one_smul]; exact h2)

theorem tens_tensLS (L : RankOneLocSys K n) (V : LocSys K n) : IsTensorRankOne L V (tensLS L V) :=
  ⟨KLinEquiv.id V.V, fun _ _ => rfl⟩

theorem lin_monoG (X : LocSys K n) : LinF (monoG X) := fun k c x => (X.mono k).symm.map_smul c x

theorem p2_pure (L : RankOneLocSys K n) (w : BraidWord n) (hw : IsPureBraid w)
    (V Vw Vt Vtw Vwt : LocSys K n) (h1 : BraidActionRel w V Vw) (h2 : IsTensorRankOne L Vw Vwt)
    (h3 : IsTensorRankOne L V Vt) (h4 : BraidActionRel w Vt Vtw) :
    Nonempty (LocSysIso Vwt Vtw) := by
  obtain ⟨et, het⟩ := h3
  have rt : Rep Vt et (scl L.sc (monoF V)) := fun k x => (het k x).symm
  obtain ⟨e1, e2, F', G', d', r1, r2, _, _, _, _, hp⟩ :=
    rel_scl h1 (rep_self V) (inv_mono V) (fun k c x => (V.mono k).map_smul c x) (lin_monoG V)
      L.sc_ne_zero rt h4
  obtain ⟨e3, he3⟩ := h2
  have r3 : Rep Vwt (e3.comp e1) (scl L.sc F') := by
    intro k x
    show (Vwt.mono k).toFun (e3.toFun (e1.toFun x)) = e3.toFun (e1.toFun (V.V.smul (L.sc k) (F' k x)))
    rw [← he3]
    show e3.toFun (Vw.V.smul (L.sc k) ((Vw.mono k).toFun (e1.toFun x))) = _
    rw [r1, e1.map_smul]
  refine rep_iso r3 r2 (fun k x => ?_)
  show V.V.smul (L.sc k) (F' k x) = V.V.smul (d' k) (F' k x)
  rw [← hp k, hw k]

end P2

/-! ## Part 3: field automorphism twists -/

section P3
variable {K : FieldK} {n : Nat}

def twE (τ : FieldAut K) {A B : KVec K} (e : KLinEquiv A B) :
    KLinEquiv (twistVec τ A) (twistVec τ B) where
  toFun := e.toFun
  invFun := e.invFun
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add := e.map_add
  map_smul := fun c x => e.map_smul (τ.invFun c) x

theorem hm_tw (τ : FieldAut K) (M : LocSys K n) (i : Nat) (hi : i + 1 < n) (k : Fin n)
    (x : M.V.Carrier) :
    (hurwitzMono (twistLocSys τ M) i hi k).toFun x = (hurwitzMono M i hi k).toFun x := by
  unfold hurwitzMono
  split
  · rfl
  · split <;> rfl

theorem hmi_tw (τ : FieldAut K) (M : LocSys K n) (i : Nat) (hi : i + 1 < n) (k : Fin n)
    (x : M.V.Carrier) :
    (hurwitzMonoInv (twistLocSys τ M) i hi k).toFun x = (hurwitzMonoInv M i hi k).toFun x := by
  unfold hurwitzMonoInv
  split
  · rfl
  · split <;> rfl

theorem p3_rel (τ : FieldAut K) {w : BraidWord n} {V Vw : LocSys K n}
    (h : BraidActionRel w V Vw) : BraidActionRel w (twistLocSys τ V) (twistLocSys τ Vw) := by
  induction h with
  | nil f => exact .nil ⟨twE τ f.equiv, fun k x => f.comm k x⟩
  | @pos i hi w X M Y hw ht ih =>
    obtain ⟨e, he⟩ := ht
    refine .pos ih ⟨twE τ e, fun k x => ?_⟩
    show e.toFun ((hurwitzMono (twistLocSys τ M) i hi k).toFun x) = (Y.mono k).toFun (e.toFun x)
    exact (congrArg e.toFun (hm_tw τ M i hi k x)).trans (he k x)
  | @neg i hi w X M Y hw ht ih =>
    obtain ⟨e, he⟩ := ht
    refine .neg ih ⟨twE τ e, fun k x => ?_⟩
    show e.toFun ((hurwitzMonoInv (twistLocSys τ M) i hi k).toFun x) = (Y.mono k).toFun (e.toFun x)
    exact (congrArg e.toFun (hmi_tw τ M i hi k x)).trans (he k x)

end P3

/-! ## Witnesses over GF(4) -/

instance (priority := high) dall4 (p : Fin 4 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2 ∧ p 3)
    ⟨fun ⟨h0, h1, h2, h3⟩ x => match x with
      | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3,
     fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

instance (priority := high) dall3 (p : Fin 3 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2)
    ⟨fun ⟨h0, h1, h2⟩ x => match x with
      | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2,
     fun h => ⟨h 0, h 1, h 2⟩⟩




def g4add (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩
def g4mul (a b : Fin 4) : Fin 4 :=
  if a.val = 0 ∨ b.val = 0 then 0 else ⟨((a.val - 1) + (b.val - 1)) % 3 + 1, by omega⟩
def g4inv (a : Fin 4) : Fin 4 :=
  if a.val = 0 then 0 else ⟨(3 - (a.val - 1)) % 3 + 1, by omega⟩

def GF4 : FieldK where
  Carrier := Fin 4
  zero := 0
  one := 1
  add := g4add
  neg := fun a => a
  mul := g4mul
  inv := g4inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide

def frob : FieldAut GF4 where
  toFun := fun a => g4mul a a
  invFun := fun a => g4mul a a
  left_inv := by dsimp only [GF4]; decide
  right_inv := by dsimp only [GF4]; decide
  map_zero := by dsimp only [GF4]; decide
  map_one := by dsimp only [GF4]; decide
  map_add := by dsimp only [GF4]; decide
  map_mul := by dsimp only [GF4]; decide

def G4V : KVec GF4 where
  Carrier := Fin 4
  zero := 0
  add := g4add
  neg := fun a => a
  smul := g4mul
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  one_smul := by dsimp only [GF4]; decide
  mul_smul := by dsimp only [GF4]; decide
  smul_add := by dsimp only [GF4]; decide
  add_smul := by dsimp only [GF4]; decide


theorem g4_inv_l : ∀ a x : Fin 4, a ≠ 0 → g4mul (g4inv a) (g4mul a x) = x := by decide
theorem g4_inv_r : ∀ a x : Fin 4, a ≠ 0 → g4mul a (g4mul (g4inv a) x) = x := by decide
theorem g4_dist : ∀ a x y : Fin 4, g4mul a (g4add x y) = g4add (g4mul a x) (g4mul a y) := by decide
theorem g4_comm2 : ∀ a c x : Fin 4, g4mul a (g4mul c x) = g4mul c (g4mul a x) := by decide

def smE (a : Fin 4) (ha : a ≠ 0) : KLinEquiv G4V G4V where
  toFun := fun x => g4mul a x
  invFun := fun x => g4mul (g4inv a) x
  left_inv := fun x => g4_inv_l a x ha
  right_inv := fun x => g4_inv_r a x ha
  map_add := fun x y => g4_dist a x y
  map_smul := fun c x => g4_comm2 a c x

theorem ev_idf {α : Type} {n : Nat} (l : List (Fin n)) (x : α) : ev (fun _ y => y) l x = x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

def V0 : LocSys GF4 3 where
  V := G4V
  mono := fun _ => KLinEquiv.id G4V
  prod_eq_id := fun x => by rw [compList_ev]; exact ev_idf _ x

def scW (k : Fin 3) : Fin 4 := ⟨k.val + 1, by omega⟩

def L1 : RankOneLocSys GF4 3 where
  sc := scW
  sc_ne_zero := by
    intro k
    show scW k ≠ (0 : Fin 4)
    revert k; decide
  prod_eq_one := rfl

theorem p2_wit : ∃ (K : FieldK) (L : RankOneLocSys K 3) (V Vt Vtw Vwt : LocSys K 3),
      IsTensorRankOne L V Vt ∧
      IsHurwitzTwist 0 (by omega) Vt Vtw ∧
      (∃ Vw, IsHurwitzTwist 0 (by omega) V Vw ∧ IsTensorRankOne L Vw Vwt) ∧
      ¬ Nonempty (LocSysIso Vwt Vtw) := by
  refine ⟨GF4, L1, V0, tensLS L1 V0, twLS (tensLS L1 V0) 0 (by omega),
    tensLS L1 (twLS V0 0 (by omega)), tens_tensLS L1 V0, tw_twLS _ 0 _,
    ⟨twLS V0 0 (by omega), tw_twLS _ 0 _, tens_tensLS L1 _⟩, ?_⟩
  rintro ⟨f⟩
  have h1 : f.equiv.toFun (g4mul 1 (1 : Fin 4)) =
      g4mul 1 (g4mul 2 (g4mul (g4inv 1) (f.equiv.toFun (1 : Fin 4)))) := f.comm 0 (1 : Fin 4)
  have h0 : f.equiv.toFun (g4mul (0 : Fin 4) (0 : Fin 4)) = g4mul 0 (f.equiv.toFun (0 : Fin 4)) :=
    f.equiv.map_smul (0 : Fin 4) (0 : Fin 4)
  have e1 : g4mul 1 (1 : Fin 4) = 1 := by decide
  have e0 : g4mul (0 : Fin 4) (0 : Fin 4) = 0 := by decide
  rw [e1] at h1
  rw [e0] at h0
  have k1 : ∀ y : Fin 4, y = g4mul 1 (g4mul 2 (g4mul (g4inv 1) y)) → y = 0 := by decide
  have k0 : ∀ y : Fin 4, g4mul 0 y = 0 := by decide
  have z1 := k1 _ h1
  have h0' : f.equiv.toFun (0 : Fin 4) = (0 : Fin 4) := h0.trans (k0 _)
  have u1 := (congrArg f.equiv.invFun z1).symm.trans (f.equiv.left_inv (1 : Fin 4))
  have u0 := (congrArg f.equiv.invFun h0').symm.trans (f.equiv.left_inv (0 : Fin 4))
  exact (by decide : ¬ ((1 : Fin 4) = 0)) (u1.symm.trans u0)

def V3 : LocSys GF4 3 where
  V := G4V
  mono := fun k => smE (scW k) (by revert k; decide)
  prod_eq_id := by
    intro x
    revert x
    show ∀ x : Fin 4, g4mul 1 (g4mul 2 (g4mul 3 x)) = x
    decide

theorem p3_wit : ∃ (K : FieldK) (τ : FieldAut K) (V : LocSys K 3),
    ¬ Nonempty (LocSysIso (twistLocSys τ V) V) := by
  refine ⟨GF4, frob, V3, ?_⟩
  rintro ⟨f⟩
  have h1 : f.equiv.toFun (g4mul 2 (1 : Fin 4)) = g4mul 2 (f.equiv.toFun (1 : Fin 4)) :=
    f.comm ⟨1, by omega⟩ (1 : Fin 4)
  have h2 : f.equiv.toFun (g4mul (g4mul 3 3) (1 : Fin 4)) = g4mul 3 (f.equiv.toFun (1 : Fin 4)) :=
    f.equiv.map_smul (3 : Fin 4) (1 : Fin 4)
  have h0 : f.equiv.toFun (g4mul (g4mul 0 0) (0 : Fin 4)) = g4mul 0 (f.equiv.toFun (0 : Fin 4)) :=
    f.equiv.map_smul (0 : Fin 4) (0 : Fin 4)
  have e2 : g4mul (g4mul 3 3) (1 : Fin 4) = g4mul 2 1 := by decide
  have e0 : g4mul (g4mul (0 : Fin 4) 0) (0 : Fin 4) = 0 := by decide
  rw [e2, h1] at h2
  rw [e0] at h0
  have k1 : ∀ y : Fin 4, g4mul 2 y = g4mul 3 y → y = 0 := by decide
  have k0 : ∀ y : Fin 4, g4mul 0 y = 0 := by decide
  have z1 := k1 _ h2
  have h0' : f.equiv.toFun (0 : Fin 4) = (0 : Fin 4) := h0.trans (k0 _)
  have u1 := (congrArg f.equiv.invFun z1).symm.trans (f.equiv.left_inv (1 : Fin 4))
  have u0 := (congrArg f.equiv.invFun h0').symm.trans (f.equiv.left_inv (0 : Fin 4))
  exact (by decide : ¬ ((1 : Fin 4) = 0)) (u1.symm.trans u0)

/-! ## Part 4: convolution algebra -/

section Conv
variable {K : FieldK} (V : KVec K) {m : Nat}

theorem vecSum_append (p q : List V.Carrier) :
    vecSum V (p ++ q) = vecSum V p + vecSum V q := by
  induction p with
  | nil => exact (V.zero_add _).symm
  | cons a p ih =>
    show V.add a (vecSum V (p ++ q)) = V.add (V.add a (vecSum V p)) (vecSum V q)
    rw [ih, V.add_assoc]; rfl

theorem vecSum_congr {β : Type} (l : List β) (f g : β → V.Carrier) (h : ∀ r ∈ l, f r = g r) :
    vecSum V (l.map f) = vecSum V (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show V.add (f a) (vecSum V (l.map f)) = V.add (g a) (vecSum V (l.map g))
    rw [h a List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem a hr))]

theorem vecSum_map_lin {β : Type} (l : List β) (f : β → V.Carrier) (φ : V.Carrier → V.Carrier)
    (h0 : φ V.zero = V.zero) (hadd : ∀ x y, φ (V.add x y) = V.add (φ x) (φ y)) :
    φ (vecSum V (l.map f)) = vecSum V (l.map (fun r => φ (f r))) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show φ (V.add (f a) (vecSum V (l.map f))) = V.add (φ (f a)) (vecSum V (l.map _))
    rw [hadd, ih]

theorem vecSum_split (i : Nat) (hi : i + 1 < m) (f : Fin m → V.Carrier) :
    vecSum V ((List.finRange m).map f) =
      vecSum V (((List.finRange m).take i).map f) +
        (f ⟨i, Nat.lt_of_succ_lt hi⟩ + (f ⟨i + 1, hi⟩ +
          vecSum V (((List.finRange m).drop (i + 2)).map f))) := by
  conv => lhs; rw [fr_split hi]
  rw [List.map_append, vecSum_append]
  rfl

def tm (lam : K.Carrier) (a : Fin m → V.Carrier → V.Carrier) (k : Fin m) (v : Fin m → V.Carrier)
    (r : Fin m) : V.Carrier :=
  if r.val < k.val then V.smul lam (V.add (a r (v r)) (V.neg (v r)))
  else if r = k then V.smul lam (a r (v r))
  else V.add (a r (v r)) (V.neg (v r))

def TT (lam : K.Carrier) (a : Fin m → V.Carrier → V.Carrier) (k : Fin m) (v : Fin m → V.Carrier) :
    V.Carrier := vecSum V ((List.finRange m).map (tm V lam a k v))

def cst (lam : K.Carrier) (a : Fin m → V.Carrier → V.Carrier) (k : Fin m) (v : Fin m → V.Carrier) :
    Fin m → V.Carrier := fun j => if j = k then TT V lam a k v else v j

theorem conv_cst (lam : K.Carrier) (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier) :
    convStepFun lam L k v =
      cst L.V lam (fun r => (L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun) k v :=
  rfl

end Conv

section Core
variable {K : FieldK} (V : KVec K) {m : Nat}

theorem tm_eq (lam : K.Carrier) (a b : Fin m → V.Carrier → V.Carrier) (k k' : Fin m)
    (v w : Fin m → V.Carrier) (r : Fin m) (hv : v r = w r) (hab : ∀ x, a r x = b r x)
    (hlt : r.val < k.val ↔ r.val < k'.val) (heq : r = k ↔ r = k') :
    tm V lam a k v r = tm V lam b k' w r := by
  unfold tm
  rw [hv, hab (w r)]
  by_cases h1 : r.val < k.val
  · rw [if_pos h1, if_pos (hlt.mp h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hlt.mpr h))]
    by_cases h2 : r = k
    · rw [if_pos h2, if_pos (heq.mp h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (heq.mpr h))]

theorem take_cong {i : Nat} (f g : Fin m → V.Carrier) (h : ∀ r : Fin m, r.val < i → f r = g r) :
    vecSum V (((List.finRange m).take i).map f) = vecSum V (((List.finRange m).take i).map g) :=
  vecSum_congr V _ f g (fun r hr => h r (fr_take r hr))

theorem drop_cong {i : Nat} (f g : Fin m → V.Carrier) (h : ∀ r : Fin m, i ≤ r.val → f r = g r) :
    vecSum V (((List.finRange m).drop i).map f) = vecSum V (((List.finRange m).drop i).map g) :=
  vecSum_congr V _ f g (fun r hr => h r (fr_drop r hr))

theorem neg_lin (f : V.Carrier → V.Carrier) (hf : ∀ x y, f (x + y) = f x + f y) (x : V.Carrier) :
    f (-x) = -(f x) := by
  have h := hf x (-x)
  have h0 : f 0 = 0 := by
    have h2 := hf 0 0
    have : (0 : V.Carrier) + 0 = 0 := by grind
    rw [this] at h2
    grind
  have : x + -x = 0 := by grind
  rw [this, h0] at h
  grind

theorem smul_addE (c : K.Carrier) (x y : V.Carrier) : V.smul c (x + y) = V.smul c x + V.smul c y :=
  V.smul_add c x y

theorem smul_negE (c : K.Carrier) (x : V.Carrier) : V.smul c (-x) = -(V.smul c x) :=
  neg_lin V (V.smul c) (smul_addE V c) x

variable (lam : K.Carrier) (a b : Fin m → V.Carrier → V.Carrier) (ainv : V.Carrier → V.Carrier)
  (i : Nat) (hi : i + 1 < m)

def Phi0 (v : Fin m → V.Carrier) : Fin m → V.Carrier := fun j =>
  if j.val = i then a ⟨i, Nat.lt_of_succ_lt hi⟩ (v ⟨i + 1, hi⟩)
  else if j.val = i + 1 then
    v ⟨i, Nat.lt_of_succ_lt hi⟩ + (v ⟨i + 1, hi⟩ + -(a ⟨i + 1, hi⟩ (v ⟨i + 1, hi⟩)))
  else v j

structure Hyp : Prop where
  lin : ∀ r x y, a r (x + y) = a r x + a r y
  sm : ∀ r c x, a r (V.smul c x) = V.smul c (a r x)
  b0 : ∀ x, b ⟨i, Nat.lt_of_succ_lt hi⟩ x = a ⟨i, Nat.lt_of_succ_lt hi⟩ (a ⟨i + 1, hi⟩ (ainv x))
  b1 : ∀ x, b ⟨i + 1, hi⟩ x = a ⟨i, Nat.lt_of_succ_lt hi⟩ x
  boff : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → ∀ x, b r x = a r x
  ia : ∀ x, ainv (a ⟨i, Nat.lt_of_succ_lt hi⟩ x) = x

theorem Phi0_off (v : Fin m → V.Carrier) (r : Fin m) (h0 : r.val ≠ i) (h1 : r.val ≠ i + 1) :
    Phi0 V a i hi v r = v r := by
  unfold Phi0; rw [if_neg h0, if_neg h1]

theorem TT_A (H : Hyp V a b ainv i hi) (k : Fin m) (k0 : k.val ≠ i) (k1 : k.val ≠ i + 1)
    (v : Fin m → V.Carrier) :
    TT V lam a k v = TT V lam b k (Phi0 V a i hi v) := by
  unfold TT
  rw [vecSum_split V i hi, vecSum_split V i hi]
  have hS1 := take_cong V (i := i) (tm V lam a k v) (tm V lam b k (Phi0 V a i hi v))
    (fun r hr => tm_eq V lam a b k k v _ r (Phi0_off V a i hi v r (by omega) (by omega)).symm
      (fun x => (H.boff r (by omega) (by omega) x).symm) Iff.rfl Iff.rfl)
  have hS2 := drop_cong V (i := i + 2) (tm V lam a k v) (tm V lam b k (Phi0 V a i hi v))
    (fun r hr => tm_eq V lam a b k k v _ r (Phi0_off V a i hi v r (by omega) (by omega)).symm
      (fun x => (H.boff r (by omega) (by omega) x).symm) Iff.rfl Iff.rfl)
  have n0 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) ≠ k := fun h => k0 (by rw [← h])
  have n1 : (⟨i + 1, hi⟩ : Fin m) ≠ k := fun h => k1 (by rw [← h])
  have ln := neg_lin V (a ⟨i, Nat.lt_of_succ_lt hi⟩) (H.lin _)
  have hp : tm V lam a k v ⟨i, Nat.lt_of_succ_lt hi⟩ + tm V lam a k v ⟨i + 1, hi⟩ =
      tm V lam b k (Phi0 V a i hi v) ⟨i, Nat.lt_of_succ_lt hi⟩ +
        tm V lam b k (Phi0 V a i hi v) ⟨i + 1, hi⟩ := by
    unfold tm Phi0
    simp only [if_true, Nat.succ_ne_self, if_false, n0, n1, H.b0, H.b1, H.ia]
    by_cases hk : i < k.val
    · have hk' : i + 1 < k.val := by omega
      simp only [hk, hk', if_true, addE, negE, H.lin, ln, smul_addE, smul_negE]
      grind
    · have hk' : ¬ i + 1 < k.val := by omega
      simp only [hk, hk', if_false, addE, negE, H.lin, ln]
      grind
  rw [hS1, hS2]
  grind


theorem cst_self (k : Fin m) (v : Fin m → V.Carrier) : cst V lam a k v k = TT V lam a k v := by
  unfold cst; rw [if_pos rfl]

theorem cst_off (k : Fin m) (v : Fin m → V.Carrier) (r : Fin m) (h : r ≠ k) :
    cst V lam a k v r = v r := by
  unfold cst; rw [if_neg h]

theorem S1_eq (k k' : Fin m) (hk : i ≤ k.val) (hk' : i ≤ k'.val) (v w : Fin m → V.Carrier)
    (hvw : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → v r = w r)
    (a b : Fin m → V.Carrier → V.Carrier)
    (hab : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → ∀ x, a r x = b r x) :
    vecSum V (((List.finRange m).take i).map (tm V lam a k v)) =
      vecSum V (((List.finRange m).take i).map (tm V lam b k' w)) :=
  take_cong V _ _ (fun r hr => tm_eq V lam a b k k' v w r (hvw r (by omega) (by omega))
    (hab r (by omega) (by omega)) ⟨fun _ => by omega, fun _ => by omega⟩
    ⟨fun h => absurd (congrArg Fin.val h) (by omega), fun h => absurd (congrArg Fin.val h) (by omega)⟩)

theorem S2_eq (k k' : Fin m) (hk : k.val ≤ i + 1) (hk' : k'.val ≤ i + 1) (v w : Fin m → V.Carrier)
    (hvw : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → v r = w r)
    (a b : Fin m → V.Carrier → V.Carrier)
    (hab : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → ∀ x, a r x = b r x) :
    vecSum V (((List.finRange m).drop (i + 2)).map (tm V lam a k v)) =
      vecSum V (((List.finRange m).drop (i + 2)).map (tm V lam b k' w)) :=
  drop_cong V _ _ (fun r hr => tm_eq V lam a b k k' v w r (hvw r (by omega) (by omega))
    (hab r (by omega) (by omega)) ⟨fun _ => by omega, fun _ => by omega⟩
    ⟨fun h => absurd (congrArg Fin.val h) (by omega), fun h => absurd (congrArg Fin.val h) (by omega)⟩)

theorem TT_C2 (H : Hyp V a b ainv i hi) (u : Fin m → V.Carrier) :
    TT V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) =
      TT V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam a ⟨i + 1, hi⟩ u) +
        (TT V lam a ⟨i + 1, hi⟩ u + -(a ⟨i + 1, hi⟩ (TT V lam a ⟨i + 1, hi⟩ u))) := by
  have f01 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun h => by
    have := congrArg Fin.val h; simp at this
  have f10 : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => f01 h.symm
  have hrefl : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → ∀ x, a r x = a r x := fun _ _ _ _ => rfl
  have hboff : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → ∀ x, b r x = a r x := H.boff
  have hw : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → Phi0 V a i hi u r = u r :=
    fun r h0 h1 => Phi0_off V a i hi u r h0 h1
  have hs : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → cst V lam a ⟨i + 1, hi⟩ u r = u r :=
    fun r h0 h1 => cst_off V lam a _ u r (fun h => h1 (by rw [h]))
  have e1 := S1_eq V lam i ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i) (Nat.le_succ i) _ _ hw b a hboff
  have e2 := S1_eq V lam i ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_refl i) (Nat.le_succ i) _ _ hs a a hrefl
  have e3 := S2_eq V lam i ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ (Nat.le_refl _) (Nat.le_refl _) _ _ hw b a hboff
  have e4 := S2_eq V lam i ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i) (Nat.le_refl _) _ _ hs a a hrefl
  have ln := neg_lin V (a ⟨i, Nat.lt_of_succ_lt hi⟩) (H.lin _)
  have hA := vecSum_split V i hi (tm V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u))
  have hB := vecSum_split V i hi (tm V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam a ⟨i + 1, hi⟩ u))
  have c0 : cst V lam a ⟨i + 1, hi⟩ u ⟨i, Nat.lt_of_succ_lt hi⟩ = u ⟨i, Nat.lt_of_succ_lt hi⟩ :=
    cst_off V lam a _ u _ f01
  have c1 : cst V lam a ⟨i + 1, hi⟩ u ⟨i + 1, hi⟩ = TT V lam a ⟨i + 1, hi⟩ u := cst_self V lam a _ u
  show vecSum V ((List.finRange m).map (tm V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u))) =
    vecSum V ((List.finRange m).map (tm V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam a ⟨i + 1, hi⟩ u))) +
      (TT V lam a ⟨i + 1, hi⟩ u + -(a ⟨i + 1, hi⟩ (TT V lam a ⟨i + 1, hi⟩ u)))
  rw [hA, hB, e1, e2, e3, e4]
  generalize vecSum V (List.map (tm V lam a ⟨i + 1, hi⟩ u) (List.take i (List.finRange m))) = S1
  generalize vecSum V (List.map (tm V lam a ⟨i + 1, hi⟩ u) (List.drop (i + 2) (List.finRange m))) = S2
  unfold tm
  simp only [Nat.lt_irrefl, Nat.lt_succ_self, Nat.not_succ_lt_self, if_true, if_false, f01, f10,
    H.b0, H.b1, H.ia, Phi0, Nat.succ_ne_self, c0, c1]
  generalize TT V lam a ⟨i + 1, hi⟩ u = X
  simp only [addE, negE, H.lin, ln, smul_addE, smul_negE]
  grind

theorem fneq (hi : i + 1 < m) : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun h => by
  have := congrArg Fin.val h; simp at this

theorem TT_B (H : Hyp V a b ainv i hi) (v : Fin m → V.Carrier) :
    TT V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi v) =
      TT V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ v + (v ⟨i + 1, hi⟩ + -(a ⟨i + 1, hi⟩ (v ⟨i + 1, hi⟩))) := by
  have f01 := fneq i hi
  have f10 : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => f01 h.symm
  have hw : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → Phi0 V a i hi v r = v r :=
    fun r h0 h1 => Phi0_off V a i hi v r h0 h1
  have e1 := S1_eq V lam i ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ (Nat.le_succ i) (Nat.le_refl i) _ _ hw b a H.boff
  have e3 := S2_eq V lam i ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ (Nat.le_refl _) (Nat.le_succ i) _ _ hw b a H.boff
  have ln := neg_lin V (a ⟨i, Nat.lt_of_succ_lt hi⟩) (H.lin _)
  unfold TT
  rw [vecSum_split V i hi, vecSum_split V i hi, e1, e3]
  generalize vecSum V (List.map (tm V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ v) (List.take i (List.finRange m))) = S1
  generalize vecSum V (List.map (tm V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ v) (List.drop (i + 2) (List.finRange m))) = S2
  unfold tm
  simp only [Nat.lt_irrefl, Nat.lt_succ_self, Nat.not_succ_lt_self, if_true, if_false, f01, f10,
    H.b0, H.b1, H.ia, Phi0, Nat.succ_ne_self]
  simp only [addE, negE, H.lin, ln, smul_addE, smul_negE]
  grind

theorem TT_C1 (H : Hyp V a b ainv i hi) (u : Fin m → V.Carrier) :
    TT V lam b ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u)) =
      a ⟨i, Nat.lt_of_succ_lt hi⟩ (TT V lam a ⟨i + 1, hi⟩ u) := by
  have f01 := fneq i hi
  have f10 : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => f01 h.symm
  have hw : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 → Phi0 V a i hi u r = u r :=
    fun r h0 h1 => Phi0_off V a i hi u r h0 h1
  have hp : ∀ r : Fin m, r.val ≠ i → r.val ≠ i + 1 →
      cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) r = u r :=
    fun r h0 h1 => (cst_off V lam b _ _ r (fun h => h1 (by rw [h]))).trans (hw r h0 h1)
  have e1 := S1_eq V lam i ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i) (Nat.le_succ i) _ _ hw b a H.boff
  have e3 := S2_eq V lam i ⟨i + 1, hi⟩ ⟨i + 1, hi⟩ (Nat.le_refl _) (Nat.le_refl _) _ _ hw b a H.boff
  have eP1 := S1_eq V lam i ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_refl i) (Nat.le_succ i) _ _ hp b a H.boff
  have eP2 := S2_eq V lam i ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (Nat.le_succ i) (Nat.le_refl _) _ _ hp b a H.boff
  have ln := neg_lin V (a ⟨i, Nat.lt_of_succ_lt hi⟩) (H.lin _)
  have hY : cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) ⟨i + 1, hi⟩ =
      vecSum V (((List.finRange m).take i).map (tm V lam a ⟨i + 1, hi⟩ u)) +
        (tm V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) ⟨i, Nat.lt_of_succ_lt hi⟩ +
          (tm V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) ⟨i + 1, hi⟩ +
            vecSum V (((List.finRange m).drop (i + 2)).map (tm V lam a ⟨i + 1, hi⟩ u)))) := by
    rw [cst_self]; unfold TT; rw [vecSum_split V i hi, e1, e3]
  have hP0 : cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u) ⟨i, Nat.lt_of_succ_lt hi⟩ =
      Phi0 V a i hi u ⟨i, Nat.lt_of_succ_lt hi⟩ := cst_off V lam b _ _ _ f01
  unfold TT
  rw [vecSum_split V i hi, vecSum_split V i hi, eP1, eP2]
  generalize vecSum V (List.map (tm V lam a ⟨i + 1, hi⟩ u) (List.take i (List.finRange m))) = S1 at hY ⊢
  generalize vecSum V (List.map (tm V lam a ⟨i + 1, hi⟩ u) (List.drop (i + 2) (List.finRange m))) = S2 at hY ⊢
  unfold tm
  simp only [Nat.lt_irrefl, Nat.lt_succ_self, Nat.not_succ_lt_self, if_true, if_false, f01, f10, hP0, hY]
  unfold tm
  simp only [Nat.lt_irrefl, Nat.lt_succ_self, Nat.not_succ_lt_self, if_true, if_false, f01, f10,
    H.b0, H.b1, H.ia, Phi0, Nat.succ_ne_self]
  simp only [addE, negE, H.lin, ln, smul_addE, smul_negE, H.sm]
  grind

theorem VA (H : Hyp V a b ainv i hi) (k : Fin m) (k0 : k.val ≠ i) (k1 : k.val ≠ i + 1)
    (v : Fin m → V.Carrier) :
    Phi0 V a i hi (cst V lam a k v) = cst V lam b k (Phi0 V a i hi v) := by
  have n0 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin m) ≠ k := fun h => k0 (by rw [← h])
  have n1 : (⟨i + 1, hi⟩ : Fin m) ≠ k := fun h => k1 (by rw [← h])
  funext j
  by_cases a0 : j.val = i
  · have hj : j ≠ k := fun h => k0 (by rw [← h, a0])
    rw [cst_off V lam b k _ j hj]
    unfold Phi0; rw [if_pos a0, if_pos a0, cst_off V lam a k v _ n1]
  · by_cases a1 : j.val = i + 1
    · have hj : j ≠ k := fun h => k1 (by rw [← h, a1])
      rw [cst_off V lam b k _ j hj]
      unfold Phi0; rw [if_neg a0, if_pos a1, if_neg a0, if_pos a1, cst_off V lam a k v _ n1,
        cst_off V lam a k v _ n0]
    · rw [Phi0_off V a i hi _ j a0 a1]
      by_cases hj : j = k
      · subst hj; rw [cst_self, cst_self, TT_A V lam a b ainv i hi H j k0 k1 v]
      · rw [cst_off V lam a k v j hj, cst_off V lam b k _ j hj, Phi0_off V a i hi _ j a0 a1]

theorem VB (H : Hyp V a b ainv i hi) (v : Fin m → V.Carrier) :
    Phi0 V a i hi (cst V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ v) =
      cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi v) := by
  have f01 := fneq i hi
  have f10 : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => f01 h.symm
  funext j
  by_cases a0 : j.val = i
  · have hj : j ≠ ⟨i + 1, hi⟩ := fun h => by rw [h] at a0; simp at a0
    rw [cst_off V lam b _ _ j hj]
    unfold Phi0; rw [if_pos a0, if_pos a0, cst_off V lam a _ v _ f10]
  · by_cases a1 : j.val = i + 1
    · have hj : j = ⟨i + 1, hi⟩ := Fin.ext a1
      subst hj
      rw [cst_self, TT_B V lam a b ainv i hi H v]
      unfold Phi0
      simp only [Nat.succ_ne_self, if_false, if_true]
      rw [cst_self, cst_off V lam a _ v _ f10]
    · have hj : j ≠ ⟨i + 1, hi⟩ := fun h => a1 (by rw [h])
      have hj0 : j ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => a0 (by rw [h])
      rw [Phi0_off V a i hi _ j a0 a1, cst_off V lam a _ v j hj0, cst_off V lam b _ _ j hj,
        Phi0_off V a i hi _ j a0 a1]

theorem VC (H : Hyp V a b ainv i hi) (u : Fin m → V.Carrier) :
    Phi0 V a i hi (cst V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam a ⟨i + 1, hi⟩ u)) =
      cst V lam b ⟨i, Nat.lt_of_succ_lt hi⟩ (cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi u)) := by
  have f01 := fneq i hi
  have f10 : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => f01 h.symm
  funext j
  by_cases a0 : j.val = i
  · have hj : j = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext a0
    subst hj
    rw [cst_self, TT_C1 V lam a b ainv i hi H u]
    unfold Phi0
    simp only [if_true]
    rw [cst_off V lam a _ _ _ f10, cst_self]
  · by_cases a1 : j.val = i + 1
    · have hj : j = ⟨i + 1, hi⟩ := Fin.ext a1
      subst hj
      rw [cst_off V lam b _ _ _ f10, cst_self, TT_C2 V lam a b ainv i hi H u]
      unfold Phi0
      simp only [Nat.succ_ne_self, if_false, if_true]
      rw [cst_self, cst_off V lam a _ _ _ f10, cst_self]
    · have hj : j ≠ ⟨i + 1, hi⟩ := fun h => a1 (by rw [h])
      have hj0 : j ≠ ⟨i, Nat.lt_of_succ_lt hi⟩ := fun h => a0 (by rw [h])
      rw [Phi0_off V a i hi _ j a0 a1, cst_off V lam a _ _ j hj0, cst_off V lam a _ u j hj,
        cst_off V lam b _ _ j hj0, cst_off V lam b _ _ j hj, Phi0_off V a i hi _ j a0 a1]

end Core

section Inv
variable {K : FieldK} (V : KVec K) {m : Nat} (lam : K.Carrier) (a : Fin m → V.Carrier → V.Carrier)

theorem fr_get (k : Fin m) (h : k.val < (List.finRange m).length) : (List.finRange m)[k.val] = k := by
  rw [List.getElem_finRange]; rfl

theorem vecSum_split1 (k : Fin m) (f : Fin m → V.Carrier) :
    vecSum V ((List.finRange m).map f) =
      vecSum V (((List.finRange m).take k.val).map f) +
        (f k + vecSum V (((List.finRange m).drop (k.val + 1)).map f)) := by
  have h1 : k.val < (List.finRange m).length := by rw [List.length_finRange]; exact k.isLt
  conv => lhs; rw [← List.take_append_drop k.val (List.finRange m), List.drop_eq_getElem_cons h1,
    fr_get k h1]
  rw [List.map_append, vecSum_append]
  rfl

def upd (v : Fin m → V.Carrier) (k : Fin m) (y : V.Carrier) : Fin m → V.Carrier :=
  fun j => if j = k then y else v j

theorem tt_upd (h0 : ∀ r, a r V.zero = V.zero) (k : Fin m) (v : Fin m → V.Carrier) (y : V.Carrier) :
    TT V lam a k (upd V v k y) = TT V lam a k (upd V v k V.zero) + V.smul lam (a k y) := by
  unfold TT
  rw [vecSum_split1 V k, vecSum_split1 V k]
  have e1 := vecSum_congr V ((List.finRange m).take k.val) (tm V lam a k (upd V v k y))
    (tm V lam a k (upd V v k V.zero)) (fun r hr => by
      have := fr_take r hr
      have hr' : r ≠ k := fun h => by rw [h] at this; exact Nat.lt_irrefl _ this
      unfold tm upd; simp only [hr', if_false])
  have e2 := vecSum_congr V ((List.finRange m).drop (k.val + 1)) (tm V lam a k (upd V v k y))
    (tm V lam a k (upd V v k V.zero)) (fun r hr => by
      have := fr_drop r hr
      have hr' : r ≠ k := fun h => by rw [h] at this; exact Nat.not_succ_le_self _ this
      unfold tm upd; simp only [hr', if_false])
  rw [e1, e2]
  have t1 : tm V lam a k (upd V v k y) k = V.smul lam (a k y) := by
    unfold tm upd; simp only [Nat.lt_irrefl, if_false, if_true]
  have t0 : tm V lam a k (upd V v k V.zero) k = V.zero := by
    unfold tm upd; simp only [Nat.lt_irrefl, if_false, if_true, h0]
    have := V.smul_add lam V.zero V.zero
    rw [V.zero_add] at this
    exact add_left_cancel' V (this.symm.trans (add_zero' V _).symm)
  rw [t1, t0]
  simp only [zeroE]
  grind

def invG (ai : Fin m → V.Carrier → V.Carrier) (k : Fin m) (w : Fin m → V.Carrier) : Fin m → V.Carrier :=
  upd V w k (ai k (V.smul (K.inv lam) (w k + -(TT V lam a k (upd V w k V.zero)))))

theorem upd_upd (v : Fin m → V.Carrier) (k : Fin m) (y z : V.Carrier) :
    upd V (upd V v k y) k z = upd V v k z := by
  funext j; unfold upd; by_cases h : j = k
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h]

theorem upd_self (v : Fin m → V.Carrier) (k : Fin m) : upd V v k (v k) = v := by
  funext j; unfold upd; by_cases h : j = k
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem cst_upd (k : Fin m) (v : Fin m → V.Carrier) : cst V lam a k v = upd V v k (TT V lam a k v) := rfl

theorem G_invG (ai : Fin m → V.Carrier → V.Carrier) (hlam : lam ≠ K.zero)
    (h0 : ∀ r, a r V.zero = V.zero) (hai : ∀ r x, a r (ai r x) = x) (k : Fin m) (w : Fin m → V.Carrier) :
    cst V lam a k (invG V lam a ai k w) = w := by
  rw [cst_upd]
  unfold invG
  rw [upd_upd, tt_upd V lam a h0, hai, ← V.mul_smul, K.mul_inv_cancel lam hlam, V.one_smul]
  have : TT V lam a k (upd V w k V.zero) + (w k + -TT V lam a k (upd V w k V.zero)) = w k := by grind
  rw [this, upd_self]

theorem invG_G (ai : Fin m → V.Carrier → V.Carrier) (hlam : lam ≠ K.zero)
    (h0 : ∀ r, a r V.zero = V.zero) (hia : ∀ r x, ai r (a r x) = x) (k : Fin m) (v : Fin m → V.Carrier) :
    invG V lam a ai k (cst V lam a k v) = v := by
  rw [cst_upd]
  unfold invG
  rw [upd_upd, upd_upd]
  have hv : TT V lam a k v = TT V lam a k (upd V v k V.zero) + V.smul lam (a k (v k)) := by
    conv => lhs; rw [← upd_self V v k]
    exact tt_upd V lam a h0 k v (v k)
  have e : upd V v k (TT V lam a k v) k = TT V lam a k v := by unfold upd; rw [if_pos rfl]
  rw [e, hv]
  have : TT V lam a k (upd V v k V.zero) + V.smul lam (a k (v k)) +
      -TT V lam a k (upd V v k V.zero) = V.smul lam (a k (v k)) := by grind
  rw [this, ← V.mul_smul, k_inv_mul lam hlam, V.one_smul, hia, upd_self]

end Inv

section Lin
variable {K : FieldK} (V : KVec K) {m : Nat} (lam : K.Carrier) (a : Fin m → V.Carrier → V.Carrier)

theorem smul_zeroE (c : K.Carrier) : V.smul c V.zero = V.zero := by
  have := V.smul_add c V.zero V.zero
  rw [V.zero_add] at this
  exact add_left_cancel' V (this.symm.trans (add_zero' V _).symm)

theorem smul_swap (c d : K.Carrier) (x : V.Carrier) : V.smul c (V.smul d x) = V.smul d (V.smul c x) := by
  rw [← V.mul_smul, K.mul_comm, V.mul_smul]

theorem vecSum_add {β : Type} (l : List β) (f g : β → V.Carrier) :
    vecSum V (l.map (fun r => f r + g r)) = vecSum V (l.map f) + vecSum V (l.map g) := by
  induction l with
  | nil => exact (V.zero_add V.zero).symm
  | cons x l ih =>
    show f x + g x + vecSum V (l.map _) = (f x + vecSum V (l.map f)) + (g x + vecSum V (l.map g))
    rw [ih]; grind

theorem vecSum_zero {β : Type} (l : List β) (f : β → V.Carrier) (h : ∀ r ∈ l, f r = V.zero) :
    vecSum V (l.map f) = V.zero := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show V.add (f x) (vecSum V (l.map f)) = V.zero
    rw [h x List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem x hr)), V.zero_add]


theorem tm_add (hlin : ∀ r x y, a r (x + y) = a r x + a r y) (k : Fin m) (v w : Fin m → V.Carrier) (r : Fin m) :
    tm V lam a k (fun j => v j + w j) r = tm V lam a k v r + tm V lam a k w r := by
  have ln := neg_lin V (a r) (hlin r)
  unfold tm
  split
  · simp only [addE, negE, hlin, smul_addE, smul_negE]; grind
  · split
    · simp only [hlin, smul_addE]
    · simp only [addE, negE, hlin]; grind

theorem tm_smul (hsm : ∀ r c x, a r (V.smul c x) = V.smul c (a r x)) (k : Fin m) (c : K.Carrier) (v : Fin m → V.Carrier) (r : Fin m) :
    tm V lam a k (fun j => V.smul c (v j)) r = V.smul c (tm V lam a k v r) := by
  unfold tm
  split
  · simp only [addE, negE, hsm, smul_addE, smul_negE, smul_swap V lam c]
  · split
    · simp only [hsm, smul_swap V lam c]
    · simp only [addE, negE, hsm, smul_addE, smul_negE]

theorem cst_add (hlin : ∀ r x y, a r (x + y) = a r x + a r y) (k : Fin m) (v w : Fin m → V.Carrier) :
    cst V lam a k (fun j => v j + w j) = fun j => cst V lam a k v j + cst V lam a k w j := by
  funext j; unfold cst
  split
  · unfold TT
    rw [← vecSum_add]
    exact vecSum_congr V _ _ _ (fun r _ => tm_add V lam a hlin k v w r)
  · rfl

theorem cst_smul (hsm : ∀ r c x, a r (V.smul c x) = V.smul c (a r x)) (k : Fin m) (c : K.Carrier) (v : Fin m → V.Carrier) :
    cst V lam a k (fun j => V.smul c (v j)) = fun j => V.smul c (cst V lam a k v j) := by
  funext j; unfold cst
  split
  · unfold TT
    rw [vecSum_map_lin V _ _ (V.smul c) (smul_zeroE V c) (V.smul_add c)]
    exact vecSum_congr V _ _ _ (fun r _ => tm_smul V lam a hsm k c v r)
  · rfl

end Lin

section Build
variable {K : FieldK} {m : Nat}

def aL (L : LocSys K (m + 1)) : Fin m → L.V.Carrier → L.V.Carrier :=
  fun r => (L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun

def aiL (L : LocSys K (m + 1)) : Fin m → L.V.Carrier → L.V.Carrier :=
  fun r => (L.mono ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).invFun

theorem lin_zero {V W : KVec K} (e : KLinEquiv V W) : e.toFun V.zero = W.zero := by
  have := e.map_add V.zero V.zero
  rw [V.zero_add] at this
  exact add_left_cancel' W (this.symm.trans (add_zero' W _).symm)

def GE (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) (k : Fin m) :
    KLinEquiv (vecPow m L.V) (vecPow m L.V) where
  toFun := convStepFun lam L k
  invFun := invG L.V lam (aL L) (aiL L) k
  left_inv := fun v => invG_G L.V lam (aL L) (aiL L) hlam (fun r => lin_zero _)
    (fun r x => (L.mono _).left_inv x) k v
  right_inv := fun w => G_invG L.V lam (aL L) (aiL L) hlam (fun r => lin_zero _)
    (fun r x => (L.mono _).right_inv x) k w
  map_add := fun v w => cst_add L.V lam (aL L) (fun r x y => (L.mono _).map_add x y) k v w
  map_smul := fun c v => cst_smul L.V lam (aL L) (fun r c x => (L.mono _).map_smul c x) k c v

theorem ev_map_cs {α : Type} (F : Fin (m + 1) → α → α) (l : List (Fin m)) (x : α) :
    ev F (l.map Fin.castSucc) x = ev (fun r => F (Fin.castSucc r)) l x := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (F _) ih

def convMono (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) (k : Fin (m + 1)) :
    KLinEquiv (vecPow m L.V) (vecPow m L.V) :=
  if h : k.val < m then GE lam hlam L ⟨k.val, h⟩
  else (compList ((List.finRange m).map (GE lam hlam L))).symm

theorem convMono_cs (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) (r : Fin m) :
    convMono lam hlam L (Fin.castSucc r) = GE lam hlam L r := by
  unfold convMono; rw [dif_pos (show (Fin.castSucc r).val < m from r.isLt)]; rfl

def convLS (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) : LocSys K (m + 1) where
  V := vecPow m L.V
  mono := convMono lam hlam L
  prod_eq_id := fun x => by
    rw [compList_ev, List.finRange_succ_last, ev_append, ev_map_cs]
    have hl : convMono lam hlam L (Fin.last m) =
        (compList ((List.finRange m).map (GE lam hlam L))).symm := by
      unfold convMono; rw [dif_neg (show ¬ (Fin.last m).val < m from Nat.lt_irrefl m)]
    show ev _ _ ((convMono lam hlam L (Fin.last m)).toFun x) = x
    rw [hl]
    have h2 : ∀ y, ev (fun r => (convMono lam hlam L (Fin.castSucc r)).toFun) (List.finRange m) y =
        (compList ((List.finRange m).map (GE lam hlam L))).toFun y := by
      intro y
      rw [compList_ev]
      exact ev_congr _ _ _ (fun r _ z => by rw [convMono_cs]) y
    rw [h2]
    exact (compList _).right_inv x

theorem conv_exists (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) :
    IsConvLocSys lam L (convLS lam hlam L) := by
  refine ⟨KLinEquiv.id _, fun k v => ?_⟩
  show convStepFun lam L k v = (convMono lam hlam L ⟨k.val, _⟩).toFun v
  unfold convMono; rw [dif_pos k.isLt]; rfl

theorem tt_K (lam : K.Carrier) (L : LocSys K (m + 1)) (k : Fin m) (v : Fin m → L.V.Carrier)
    (hv : convSubK L v) : TT L.V lam (aL L) k v = L.V.smul lam (v k) := by
  unfold TT
  rw [vecSum_split1 L.V k]
  have hz : ∀ r, r ≠ k → tm L.V lam (aL L) k v r = L.V.zero := by
    intro r hr
    unfold tm
    have e : L.V.add (aL L r (v r)) (L.V.neg (v r)) = L.V.zero := by
      show L.V.add ((L.mono _).toFun (v r)) (L.V.neg (v r)) = L.V.zero
      rw [hv r]; exact neg_add' L.V (v r)
    rw [e, if_neg hr, smul_zeroE]
    split <;> rfl
  rw [vecSum_zero L.V _ _ (fun r hr => hz r (fun h => by
      have := fr_take r hr; rw [h] at this; exact Nat.lt_irrefl _ this)),
    vecSum_zero L.V _ _ (fun r hr => hz r (fun h => by
      have := fr_drop r hr; rw [h] at this; exact Nat.not_succ_le_self _ this))]
  have tk : tm L.V lam (aL L) k v k = L.V.smul lam (v k) := by
    unfold tm; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
    show L.V.smul lam ((L.mono _).toFun (v k)) = _
    rw [hv k]
  rw [tk]
  simp only [zeroE]
  grind

theorem p4a (lam : K.Carrier) (hlam : lam ≠ K.zero) (L : LocSys K (m + 1)) :
    (∃ C : LocSys K (m + 1), IsConvLocSys lam L C) ∧
    (∀ (k : Fin m) (v : Fin m → L.V.Carrier), convSubK L v → convSubK L (convStepFun lam L k v)) ∧
    (∀ (k : Fin m) (v : Fin m → L.V.Carrier), convSubL lam L v →
      convSubL lam L (convStepFun lam L k v)) := by
  refine ⟨⟨convLS lam hlam L, conv_exists lam hlam L⟩, fun k v hv => ?_, fun k v hv => ?_⟩
  · intro r
    show (L.mono _).toFun (cst L.V lam (aL L) k v r) = cst L.V lam (aL L) k v r
    by_cases h : r = k
    · subst h
      rw [cst_self, tt_K lam L r v hv]
      exact ((L.mono _).map_smul lam (v r)).trans (congrArg (L.V.smul lam) (hv r))
    · rw [cst_off _ _ _ _ _ _ h]; exact hv r
  · intro k'
    rw [hv k, hv k']

end Build

section PhiE
variable {K : FieldK} (V : KVec K) {m : Nat} (lam : K.Carrier) (a b : Fin m → V.Carrier → V.Carrier)
  (ainv : V.Carrier → V.Carrier) (i : Nat) (hi : i + 1 < m)

def Psi0 (w : Fin m → V.Carrier) : Fin m → V.Carrier := fun j =>
  if j.val = i then
    w ⟨i + 1, hi⟩ + (-(ainv (w ⟨i, Nat.lt_of_succ_lt hi⟩)) + a ⟨i + 1, hi⟩ (ainv (w ⟨i, Nat.lt_of_succ_lt hi⟩)))
  else if j.val = i + 1 then ainv (w ⟨i, Nat.lt_of_succ_lt hi⟩)
  else w j

theorem Phi_Psi (hai : ∀ x, a ⟨i, Nat.lt_of_succ_lt hi⟩ (ainv x) = x) (w : Fin m → V.Carrier) :
    Phi0 V a i hi (Psi0 V a ainv i hi w) = w := by
  funext j
  unfold Phi0 Psi0
  by_cases h0 : j.val = i
  · simp only [h0, if_true, Nat.succ_ne_self, if_false, hai]
    exact congrArg w (Fin.ext h0.symm)
  · by_cases h1 : j.val = i + 1
    · simp only [h1, Nat.succ_ne_self, if_true, if_false]
      have : w ⟨i + 1, hi⟩ = w j := congrArg w (Fin.ext h1.symm)
      rw [← this]; grind
    · simp only [h0, h1, if_false]

theorem Psi_Phi (H : Hyp V a b ainv i hi) (v : Fin m → V.Carrier) :
    Psi0 V a ainv i hi (Phi0 V a i hi v) = v := by
  funext j
  unfold Phi0 Psi0
  by_cases h0 : j.val = i
  · simp only [h0, if_true, Nat.succ_ne_self, if_false, H.ia]
    have : v ⟨i, Nat.lt_of_succ_lt hi⟩ = v j := congrArg v (Fin.ext h0.symm)
    rw [← this]; grind
  · by_cases h1 : j.val = i + 1
    · simp only [h1, Nat.succ_ne_self, if_true, if_false, H.ia]
      exact congrArg v (Fin.ext h1.symm)
    · simp only [h0, h1, if_false]

theorem Phi_add (H : Hyp V a b ainv i hi) (v w : Fin m → V.Carrier) :
    Phi0 V a i hi (fun j => v j + w j) = fun j => Phi0 V a i hi v j + Phi0 V a i hi w j := by
  have ln := neg_lin V (a ⟨i + 1, hi⟩) (H.lin _)
  funext j; unfold Phi0
  split
  · exact H.lin _ _ _
  · split
    · simp only [H.lin, ln]; grind
    · rfl

theorem Phi_smul (H : Hyp V a b ainv i hi) (c : K.Carrier) (v : Fin m → V.Carrier) :
    Phi0 V a i hi (fun j => V.smul c (v j)) = fun j => V.smul c (Phi0 V a i hi v j) := by
  funext j; unfold Phi0
  split
  · exact H.sm _ _ _
  · split
    · simp only [H.sm, smul_addE, smul_negE]
    · rfl

def Phi0E (H : Hyp V a b ainv i hi) (hai : ∀ x, a ⟨i, Nat.lt_of_succ_lt hi⟩ (ainv x) = x) :
    KLinEquiv (vecPow m V) (vecPow m V) where
  toFun := Phi0 V a i hi
  invFun := Psi0 V a ainv i hi
  left_inv := Psi_Phi V a b ainv i hi H
  right_inv := Phi_Psi V a ainv i hi hai
  map_add := Phi_add V a b ainv i hi H
  map_smul := Phi_smul V a b ainv i hi H

theorem Phi_inj (H : Hyp V a b ainv i hi) {v w : Fin m → V.Carrier}
    (h : Phi0 V a i hi v = Phi0 V a i hi w) : v = w := by
  rw [← Psi_Phi V a b ainv i hi H v, h, Psi_Phi V a b ainv i hi H w]

theorem K_iff (H : Hyp V a b ainv i hi) (v : Fin m → V.Carrier) :
    (∀ r, a r (v r) = v r) ↔ (∀ r, b r (Phi0 V a i hi v r) = Phi0 V a i hi v r) := by
  have ln := neg_lin V (a ⟨i, Nat.lt_of_succ_lt hi⟩) (H.lin _)
  constructor
  · intro hv r
    by_cases h0 : r.val = i
    · obtain rfl : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h0
      unfold Phi0; simp only [if_true, H.b0, H.ia, hv]
    · by_cases h1 : r.val = i + 1
      · obtain rfl : r = ⟨i + 1, hi⟩ := Fin.ext h1
        unfold Phi0; simp only [Nat.succ_ne_self, if_true, if_false, H.b1, hv, H.lin, ln]
        grind
      · rw [Phi0_off V a i hi v r h0 h1, H.boff r h0 h1, hv]
  · intro hw
    have e0 := hw ⟨i, Nat.lt_of_succ_lt hi⟩
    have e1 := hw ⟨i + 1, hi⟩
    unfold Phi0 at e0 e1
    simp only [if_true, Nat.succ_ne_self, if_false, H.b0, H.b1, H.ia] at e0 e1
    have q1 : a ⟨i + 1, hi⟩ (v ⟨i + 1, hi⟩) = v ⟨i + 1, hi⟩ := by
      have := congrArg ainv e0; rwa [H.ia, H.ia] at this
    rw [q1] at e1
    simp only [H.lin, ln] at e1
    have q0 : a ⟨i, Nat.lt_of_succ_lt hi⟩ (v ⟨i, Nat.lt_of_succ_lt hi⟩) = v ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      grind
    intro r
    by_cases h0 : r.val = i
    · obtain rfl : r = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext h0
      exact q0
    · by_cases h1 : r.val = i + 1
      · obtain rfl : r = ⟨i + 1, hi⟩ := Fin.ext h1
        exact q1
      · have := hw r
        rwa [Phi0_off V a i hi v r h0 h1, H.boff r h0 h1] at this

theorem L_iff (H : Hyp V a b ainv i hi)
    (hinj : ∀ x y, cst V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ x = cst V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ y → x = y)
    (v : Fin m → V.Carrier) :
    (∀ k, cst V lam a k v = v) ↔ (∀ k, cst V lam b k (Phi0 V a i hi v) = Phi0 V a i hi v) := by
  constructor
  · intro hv
    have h1 : cst V lam b ⟨i + 1, hi⟩ (Phi0 V a i hi v) = Phi0 V a i hi v := by
      rw [← VB V lam a b ainv i hi H v, hv]
    intro k
    by_cases k0 : k.val = i
    · obtain rfl : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext k0
      have := VC V lam a b ainv i hi H v
      rw [hv, hv, h1] at this
      exact this.symm
    · by_cases k1 : k.val = i + 1
      · obtain rfl : k = ⟨i + 1, hi⟩ := Fin.ext k1
        exact h1
      · rw [← VA V lam a b ainv i hi H k k0 k1 v, hv]
  · intro hw
    have h0 : cst V lam a ⟨i, Nat.lt_of_succ_lt hi⟩ v = v := by
      apply Phi_inj V a b ainv i hi H
      rw [VB V lam a b ainv i hi H v, hw]
    intro k
    by_cases k0 : k.val = i
    · obtain rfl : k = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext k0
      exact h0
    · by_cases k1 : k.val = i + 1
      · obtain rfl : k = ⟨i + 1, hi⟩ := Fin.ext k1
        apply hinj
        rw [h0]
        apply Phi_inj V a b ainv i hi H
        rw [VC V lam a b ainv i hi H v, hw, hw]
      · apply Phi_inj V a b ainv i hi H
        rw [VA V lam a b ainv i hi H k k0 k1 v, hw]

end PhiE

section P4b
variable {K : FieldK}

theorem neg_map {V W : KVec K} (e : KLinEquiv V W) (x : V.Carrier) :
    e.toFun (V.neg x) = W.neg (e.toFun x) := by
  apply neg_unique' W
  rw [← e.map_add, neg_add', lin_zero]

def eVec {V W : KVec K} (e : KLinEquiv V W) (m : Nat) : KLinEquiv (vecPow m V) (vecPow m W) where
  toFun := fun v j => e.toFun (v j)
  invFun := fun w j => e.invFun (w j)
  left_inv := fun v => funext fun j => e.left_inv (v j)
  right_inv := fun w => funext fun j => e.right_inv (w j)
  map_add := fun v w => funext fun j => e.map_add (v j) (w j)
  map_smul := fun c v => funext fun j => e.map_smul c (v j)

theorem vecSum_map_lin2 {V W : KVec K} {β : Type} (l : List β) (f : β → V.Carrier)
    (φ : V.Carrier → W.Carrier) (h0 : φ V.zero = W.zero) (hadd : ∀ x y, φ (V.add x y) = W.add (φ x) (φ y)) :
    φ (vecSum V (l.map f)) = vecSum W (l.map (fun r => φ (f r))) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show φ (V.add (f a) (vecSum V (l.map f))) = W.add (φ (f a)) (vecSum W (l.map _))
    rw [hadd, ih]

theorem cst_trans {V W : KVec K} {m : Nat} (lam : K.Carrier) (e : KLinEquiv V W)
    (a' : Fin m → W.Carrier → W.Carrier) (b : Fin m → V.Carrier → V.Carrier)
    (hb : ∀ r x, a' r (e.toFun x) = e.toFun (b r x)) (k : Fin m) (v : Fin m → V.Carrier) :
    cst W lam a' k (fun j => e.toFun (v j)) = fun j => e.toFun (cst V lam b k v j) := by
  funext j; unfold cst
  split
  · unfold TT
    rw [vecSum_map_lin2 _ _ e.toFun (lin_zero e) e.map_add]
    refine vecSum_congr W _ _ _ (fun r _ => ?_)
    unfold tm
    split
    · rw [hb, e.map_smul, e.map_add, neg_map]
    · split
      · rw [hb, e.map_smul]
      · rw [hb, e.map_add, neg_map]
  · rfl

def conjF {n : Nat} (X : LocSys K n) {W : KVec K} (e : KLinEquiv W X.V) : Fin n → W.Carrier → W.Carrier :=
  fun k x => e.invFun ((X.mono k).toFun (e.toFun x))
def conjG {n : Nat} (X : LocSys K n) {W : KVec K} (e : KLinEquiv W X.V) : Fin n → W.Carrier → W.Carrier :=
  fun k x => e.invFun ((X.mono k).invFun (e.toFun x))

theorem conj_rep {n : Nat} (X : LocSys K n) {W : KVec K} (e : KLinEquiv W X.V) :
    Rep X e (conjF X e) ∧ InvF (conjF X e) (conjG X e) := by
  refine ⟨fun k x => (e.right_inv _).symm, fun k x => ?_, fun k x => ?_⟩
  · show e.invFun ((X.mono k).invFun (e.toFun (e.invFun ((X.mono k).toFun (e.toFun x))))) = x
    rw [e.right_inv, (X.mono k).left_inv, e.left_inv]
  · show e.invFun ((X.mono k).toFun (e.toFun (e.invFun ((X.mono k).invFun (e.toFun x))))) = x
    rw [e.right_inv, (X.mono k).right_inv, e.left_inv]

theorem rep_ev {n : Nat} {X : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V}
    {F : Fin n → W.Carrier → W.Carrier} (h : Rep X e F) (l : List (Fin n)) (x : W.Carrier) :
    ev (monoF X) l (e.toFun x) = e.toFun (ev F l x) := by
  induction l with
  | nil => rfl
  | cons a l ih => show (X.mono a).toFun (ev (monoF X) l (e.toFun x)) = _; rw [ih, h]; rfl

theorem rep_prod {n : Nat} {X : LocSys K n} {W : KVec K} {e : KLinEquiv W X.V}
    {F : Fin n → W.Carrier → W.Carrier} (h : Rep X e F) (x : W.Carrier) :
    ev F (List.finRange n) x = x := by
  have p := X.prod_eq_id (e.toFun x)
  rw [compList_ev] at p
  have q := rep_ev h (List.finRange n) x
  have r : e.toFun (ev F (List.finRange n) x) = e.toFun x := q.symm.trans p
  have := congrArg e.invFun r
  rwa [e.left_inv, e.left_inv] at this

theorem ev_inj {α : Type} {n : Nat} {F G : Fin n → α → α} (h : InvF F G) (l : List (Fin n))
    {x y : α} (hxy : ev F l x = ev F l y) : x = y := by
  induction l with
  | nil => exact hxy
  | cons a l ih =>
    apply ih
    have := congrArg (G a) (show F a (ev F l x) = F a (ev F l y) from hxy)
    rwa [h.1, h.1] at this

theorem rep_trans {n : Nat} {X : LocSys K n} {W W' : KVec K} {ε : KLinEquiv W X.V}
    {H : Fin n → W.Carrier → W.Carrier} (h : Rep X ε H) (Φ : KLinEquiv W W') :
    Rep X (ε.comp Φ.symm) (fun k y => Φ.toFun (H k (Φ.invFun y))) := by
  intro k y
  show (X.mono k).toFun (ε.toFun (Φ.invFun y)) = ε.toFun (Φ.invFun (Φ.toFun (H k (Φ.invFun y))))
  rw [h, Φ.left_inv]

def cvf {m : Nat} (lam : K.Carrier) (L : LocSys K (m + 1)) (k : Fin m) :
    (vecPow m L.V).Carrier → (vecPow m L.V).Carrier := convStepFun lam L k

theorem p4b (m i : Nat) (hi : i + 1 < m) (lam : K.Carrier) (hlam : lam ≠ K.zero)
    (L L' C C_tw C' : LocSys K (m + 1))
    (t1 : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) L L')
    (cv : IsConvLocSys lam L C)
    (ct : IsHurwitzTwist i (Nat.lt_trans hi (Nat.lt_succ_self m)) C C_tw)
    (cv' : IsConvLocSys lam L' C') :
    Nonempty (LocSysIso C_tw C') ∧
    ∃ Φ : KLinEquiv (vecPow m L.V) (vecPow m L'.V),
      (∀ v, convSubK L v ↔ convSubK L' (Φ.toFun v)) ∧
      (∀ v, convSubL lam L v ↔ convSubL lam L' (Φ.toFun v)) := by
  have hi' : i + 1 < m + 1 := Nat.lt_trans hi (Nat.lt_succ_self m)
  obtain ⟨e, he⟩ := t1
  let b : Fin m → L.V.Carrier → L.V.Carrier := fun r =>
    (hurwitzMono L i hi' ⟨r.val, Nat.lt_trans r.isLt (Nat.lt_succ_self m)⟩).toFun
  let ainv := aiL L ⟨i, Nat.lt_of_succ_lt hi⟩
  have H : Hyp L.V (aL L) b ainv i hi := by
    refine ⟨fun r x y => (L.mono _).map_add x y, fun r c x => (L.mono _).map_smul c x,
      fun x => ?_, fun x => ?_, fun r h0 h1 x => ?_, fun x => (L.mono _).left_inv x⟩
    · show (hurwitzMono L i hi' _).toFun x = _
      unfold hurwitzMono; rw [if_pos rfl]; rfl
    · show (hurwitzMono L i hi' _).toFun x = _
      unfold hurwitzMono; rw [if_neg (Nat.succ_ne_self i), if_pos rfl]; rfl
    · show (hurwitzMono L i hi' _).toFun x = _
      unfold hurwitzMono; rw [if_neg h0, if_neg h1]; rfl
  have hai : ∀ x, aL L ⟨i, Nat.lt_of_succ_lt hi⟩ (ainv x) = x := fun x => (L.mono _).right_inv x
  have hb' : ∀ r x, aL L' r (e.toFun x) = e.toFun (b r x) := fun r x => (he _ x).symm
  have tr : ∀ k u, convStepFun lam L' k (fun j => e.toFun (u j)) =
      fun j => e.toFun (cst L.V lam b k u j) := fun k u =>
    cst_trans lam e (aL L') b hb' k u
  let Φ := (eVec e m).comp (Phi0E L.V (aL L) b ainv i hi H hai)
  have hΦ : ∀ u, Φ.toFun u = fun j => e.toFun (Phi0 L.V (aL L) i hi u j) := fun u => rfl
  have phA : ∀ (k : Fin m), k.val ≠ i → k.val ≠ i + 1 → ∀ x,
      Φ.toFun (cvf lam L k x) = cvf lam L' k (Φ.toFun x) := by
    intro k k0 k1 x
    show (fun j => e.toFun (Phi0 L.V (aL L) i hi (cst L.V lam (aL L) k x) j)) =
      convStepFun lam L' k (fun j => e.toFun (Phi0 L.V (aL L) i hi x j))
    rw [tr, VA L.V lam (aL L) b ainv i hi H k k0 k1 x]
  have phB : ∀ x, Φ.toFun (cvf lam L ⟨i, Nat.lt_of_succ_lt hi⟩ x) =
      cvf lam L' ⟨i + 1, hi⟩ (Φ.toFun x) := by
    intro x
    show (fun j => e.toFun (Phi0 L.V (aL L) i hi (cst L.V lam (aL L) ⟨i, Nat.lt_of_succ_lt hi⟩ x) j)) =
      convStepFun lam L' ⟨i + 1, hi⟩ (fun j => e.toFun (Phi0 L.V (aL L) i hi x j))
    rw [tr, VB L.V lam (aL L) b ainv i hi H x]
  have phC : ∀ x, Φ.toFun (cvf lam L ⟨i, Nat.lt_of_succ_lt hi⟩
      (cvf lam L ⟨i + 1, hi⟩ x)) =
      cvf lam L' ⟨i, Nat.lt_of_succ_lt hi⟩ (cvf lam L' ⟨i + 1, hi⟩ (Φ.toFun x)) := by
    intro x
    show (fun j => e.toFun (Phi0 L.V (aL L) i hi (cst L.V lam (aL L) ⟨i, Nat.lt_of_succ_lt hi⟩
        (cst L.V lam (aL L) ⟨i + 1, hi⟩ x)) j)) =
      convStepFun lam L' ⟨i, Nat.lt_of_succ_lt hi⟩ (convStepFun lam L' ⟨i + 1, hi⟩
        (fun j => e.toFun (Phi0 L.V (aL L) i hi x j)))
    rw [tr, tr, VC L.V lam (aL L) b ainv i hi H x]
  refine ⟨?_, Φ, fun v => ?_, fun v => ?_⟩
  · obtain ⟨eC, hC⟩ := cv
    obtain ⟨eC', hC'⟩ := cv'
    obtain ⟨rC, iC⟩ := conj_rep C eC
    obtain ⟨rC', iC'⟩ := conj_rep C' eC'
    obtain ⟨ε, rT⟩ := rep_tw rC iC ct
    have cF : ∀ (k : Fin m) x, conjF C eC ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩ x =
        cvf lam L k x := by
      intro k x; show eC.invFun ((C.mono _).toFun (eC.toFun x)) = _
      rw [← hC k x]; exact eC.left_inv _
    have cF' : ∀ (k : Fin m) x, conjF C' eC' ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self m)⟩ x =
        cvf lam L' k x := by
      intro k x; show eC'.invFun ((C'.mono _).toFun (eC'.toFun x)) = _
      rw [← hC' k x]; exact eC'.left_inv _
    let Hf := hmF (conjF C eC) (conjG C eC) i hi'
    have hlt : ∀ (k : Fin (m + 1)), k.val < m → ∀ x,
        Φ.toFun (Hf k x) = conjF C' eC' k (Φ.toFun x) := by
      intro k hk x
      have hk' := cF' ⟨k.val, hk⟩ (Φ.toFun x)
      dsimp only at hk'
      rw [hk']
      show Φ.toFun (hmF (conjF C eC) (conjG C eC) i hi' k x) = _
      unfold hmF
      by_cases k0 : k.val = i
      · rw [if_pos k0]
        have y0 := cF ⟨i, Nat.lt_of_succ_lt hi⟩
        have y1 := cF ⟨i + 1, hi⟩
        dsimp only at y0 y1
        obtain ⟨y, rfl⟩ : ∃ y, x = conjF C eC ⟨i, Nat.lt_of_succ_lt hi'⟩ y :=
          ⟨conjG C eC ⟨i, Nat.lt_of_succ_lt hi'⟩ x, (iC.2 _ x).symm⟩
        rw [iC.1, y1, y0, y0, phC, phB]
        have kk : (⟨k.val, hk⟩ : Fin m) = ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext k0
        rw [kk]
      · rw [if_neg k0]
        by_cases k1 : k.val = i + 1
        · rw [if_pos k1]
          have y0 := cF ⟨i, Nat.lt_of_succ_lt hi⟩ x
          dsimp only at y0
          rw [y0, phB]
          have kk : (⟨k.val, hk⟩ : Fin m) = ⟨i + 1, hi⟩ := Fin.ext k1
          rw [kk]
        · rw [if_neg k1]
          have y0 := cF ⟨k.val, hk⟩ x
          dsimp only at y0
          rw [y0, phA ⟨k.val, hk⟩ k0 k1]
    have hevl : ∀ (l : List (Fin m)) y, Φ.toFun (ev (fun r => Hf (Fin.castSucc r)) l y) =
        ev (fun r => conjF C' eC' (Fin.castSucc r)) l (Φ.toFun y) := by
      intro l y
      induction l with
      | nil => rfl
      | cons r l ih =>
        show Φ.toFun (Hf _ (ev _ l y)) = conjF C' eC' _ (ev _ l (Φ.toFun y))
        rw [hlt _ r.isLt, ih]
    have hlast : ∀ x, Φ.toFun (Hf (Fin.last m) x) = conjF C' eC' (Fin.last m) (Φ.toFun x) := by
      intro x
      have p1 := rep_prod rT x
      have p2 := rep_prod rC' (Φ.toFun x)
      rw [List.finRange_succ_last, ev_append, ev_map_cs] at p1 p2
      have hinj : InvF (fun r : Fin m => conjF C' eC' (Fin.castSucc r))
          (fun r : Fin m => conjG C' eC' (Fin.castSucc r)) :=
        ⟨fun r => iC'.1 _, fun r => iC'.2 _⟩
      apply ev_inj hinj (List.finRange m)
      have q := hevl (List.finRange m) (Hf (Fin.last m) x)
      show ev _ _ (Φ.toFun (Hf (Fin.last m) x)) = ev _ _ (conjF C' eC' (Fin.last m) (Φ.toFun x))
      rw [← q]
      show Φ.toFun (ev (fun r => Hf (Fin.castSucc r)) (List.finRange m) (ev (fun k => Hf k) [Fin.last m] x)) = _
      rw [p1]
      exact p2.symm
    have hall : ∀ k x, Φ.toFun (Hf k x) = conjF C' eC' k (Φ.toFun x) := by
      intro k x
      by_cases hk : k.val < m
      · exact hlt k hk x
      · have : k = Fin.last m := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
        subst this
        exact hlast x
    exact rep_iso (rep_trans rT Φ) rC' (fun k y => by
      show Φ.toFun (Hf k (Φ.invFun y)) = _
      rw [hall, Φ.right_inv])
  · show convSubK L v ↔ ∀ r, (L'.mono _).toFun (e.toFun (Phi0 L.V (aL L) i hi v r)) =
      e.toFun (Phi0 L.V (aL L) i hi v r)
    rw [show convSubK L v ↔ ∀ r, aL L r (v r) = v r from Iff.rfl, K_iff L.V (aL L) b ainv i hi H v]
    constructor
    · intro h r; rw [← he]; exact congrArg e.toFun (h r)
    · intro h r
      have := h r
      rw [← he] at this
      have := congrArg e.invFun this
      rwa [e.left_inv, e.left_inv] at this
  · have hinj : ∀ x y, cst L.V lam (aL L) ⟨i, Nat.lt_of_succ_lt hi⟩ x =
        cst L.V lam (aL L) ⟨i, Nat.lt_of_succ_lt hi⟩ y → x = y := by
      intro x y hxy
      exact ((GE lam hlam L ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv x).symm.trans
        ((congrArg (GE lam hlam L ⟨i, Nat.lt_of_succ_lt hi⟩).invFun hxy).trans
          ((GE lam hlam L ⟨i, Nat.lt_of_succ_lt hi⟩).left_inv y))
    show (∀ k, cst L.V lam (aL L) k v = v) ↔ (∀ k, convStepFun lam L' k
      (fun j => e.toFun (Phi0 L.V (aL L) i hi v j)) = fun j => e.toFun (Phi0 L.V (aL L) i hi v j))
    simp only [tr]
    rw [L_iff L.V lam (aL L) b ainv i hi H hinj v]
    constructor
    · intro h k; rw [h k]
    · intro h k
      funext j
      have := congrFun (h k) j
      have := congrArg e.invFun this
      rwa [e.left_inv, e.left_inv] at this

end P4b
end OMA.S_mo_446416.Proof

open OMA.S_mo_446416 OMA.S_mo_446416.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_446416.main :=
  ⟨fun _ _ i hi => ⟨pure_gen i hi, fun L => p1_exist L i hi, fun L => p1_exist' L i hi⟩,
   fun _ n i j hi hj hij L L₁ L₂ L₁₂ L₂₁ t1 t12 t2 t21 =>
     p1_far n i j hi hj hij L L₁ L₂ L₁₂ L₂₁ t1 t12 t2 t21,
   fun _ n i hi hi1 L A₁ A₂ A₃ B₁ B₂ B₃ a1 a2 a3 b1 b2 b3 =>
     p1_braid n i hi hi1 L A₁ A₂ A₃ B₁ B₂ B₃ a1 a2 a3 b1 b2 b3,
   fun _ _ L V => ⟨tensLS L V, tens_tensLS L V⟩,
   fun _ _ L w hw V Vw Vt Vtw Vwt h1 h2 h3 h4 => p2_pure L w hw V Vw Vt Vtw Vwt h1 h2 h3 h4,
   p2_wit,
   fun _ _ τ _ _ _ h => p3_rel τ h,
   p3_wit,
   fun _ _ lam hl L => p4a lam hl L,
   fun _ m i hi lam hl L L' C Ct C' t1 cv ct cv' => p4b m i hi lam hl L L' C Ct C' t1 cv ct cv'⟩
