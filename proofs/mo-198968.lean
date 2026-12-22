import OMAStatements.S_mo_198968
namespace OMA.S_mo_198968.P
open OMA.S_mo_198968
section
variable {α : Type} (add : α → α → α) (neg : α → α) (z : α)
  (ha : ∀ a b c, add (add a b) c = add a (add b c)) (hc : ∀ a b, add a b = add b a)
  (h0 : ∀ a, add z a = a) (hn : ∀ a, add a (neg a) = z)
include ha hc h0 hn
theorem cn {x y w : α} (h : add w x = add w y) : x = y := by
  rw [← h0 x, ← h0 y, ← hn w, hc w, ha, ha, h]
theorem iv {x y : α} (h : add x y = z) : y = neg x := cn add neg z ha hc h0 hn (w := x) (by rw [h, hn])
theorem i0 {x : α} (h : add x x = x) : x = z := cn add neg z ha hc h0 hn (w := x) (by rw [h, hc, h0])
theorem nz : neg z = z := (iv add neg z ha hc h0 hn (h0 z)).symm
theorem na (x y : α) : neg (add x y) = add (neg x) (neg y) :=
  (iv add neg z ha hc h0 hn (by rw [ha x y (add (neg x) (neg y)), ← ha y (neg x) (neg y), hc y (neg x), ha (neg x) y (neg y), ← ha x (neg x), hn x, h0, hn y])).symm
theorem sb {x y : α} (h : add x (neg y) = z) : x = y := by
  have := iv add neg z ha hc h0 hn (x := neg y) (by rw [hc, h]); rw [this]
  exact (iv add neg z ha hc h0 hn (x := neg y) (y := y) (by rw [hc, hn])).symm
theorem cq (p q r : α) : add (add p q) (neg (add r q)) = add p (neg r) := by
  rw [na add neg z ha hc h0 hn, ha p q, hc q, ha (neg r) (neg q) q, hc (neg q) q, hn, hc (neg r) z, h0]
end
theorem hz {α β : Type} (a1 : α → α → α) (n1 : α → α) (z1 : α) (a2 : β → β → β) (n2 : β → β) (z2 : β)
    (ha : ∀ a b c, a2 (a2 a b) c = a2 a (a2 b c)) (hc : ∀ a b, a2 a b = a2 b a) (h0 : ∀ a, a2 z2 a = a)
    (hn : ∀ a, a2 a (n2 a) = z2) (e0 : a1 z1 z1 = z1) (en : ∀ x, a1 x (n1 x) = z1)
    (f : α → β) (hf : ∀ x y, f (a1 x y) = a2 (f x) (f y)) :
    f z1 = z2 ∧ ∀ x, f (n1 x) = n2 (f x) := by
  have q : f z1 = z2 := i0 a2 n2 z2 ha hc h0 hn (by rw [← hf, e0])
  exact ⟨q, fun x => iv a2 n2 z2 ha hc h0 hn (by rw [← hf, en, q])⟩
section
variable {R : Type} [CommRing R]
theorem Lz (L : LieAlg R) : L.add L.zero L.zero = L.zero := L.zero_add _
theorem Lh (L1 L2 : LieAlg R) (f : L1.carrier → L2.carrier) (hf : ∀ x y, f (L1.add x y) = L2.add (f x) (f y)) :
    f L1.zero = L2.zero ∧ ∀ x, f (L1.neg x) = L2.neg (f x) :=
  hz L1.add L1.neg L1.zero L2.add L2.neg L2.zero L2.add_assoc L2.add_comm L2.zero_add L2.add_neg_cancel (Lz L1)
    L1.add_neg_cancel f hf
theorem Mh (L : LieAlg R) (M : LieMod L) (f : L.carrier → M.carrier) (hf : ∀ x y, f (L.add x y) = M.add (f x) (f y)) :
    f L.zero = M.zero ∧ ∀ x, f (L.neg x) = M.neg (f x) :=
  hz L.add L.neg L.zero M.add M.neg M.zero M.add_assoc M.add_comm M.zero_add M.add_neg_cancel (Lz L)
    L.add_neg_cancel f hf
def eqS (L : LieAlg R) {β : Type} (f g : L.carrier → β) (h0 : f L.zero = g L.zero)
    (ha : ∀ x y, f x = g x → f y = g y → f (L.add x y) = g (L.add x y))
    (hn : ∀ x, f x = g x → f (L.neg x) = g (L.neg x))
    (hs : ∀ r x, f x = g x → f (L.smul r x) = g (L.smul r x))
    (hb : ∀ x y, f x = g x → f y = g y → f (L.bracket x y) = g (L.bracket x y)) : LieSubalg L :=
  ⟨fun x => f x = g x, h0, ha _ _, hn _, fun r _ h => hs r _ h, hb _ _⟩
theorem p1 (L1 L2 : LieAlg R) (S : L1.carrier → Prop) (hG : LieGen L1 S) (φ ψ : L1.carrier → L2.carrier)
    (hφ : IsLieHom L1 L2 φ) (hψ : IsLieHom L1 L2 ψ) (hS : ∀ s, S s → φ s = ψ s) (x : L1.carrier) : φ x = ψ x := by
  have a := Lh L1 L2 φ hφ.1; have b := Lh L1 L2 ψ hψ.1
  exact hG (eqS L1 φ ψ (a.1.trans b.1.symm) (fun x y h g => by rw [hφ.1, hψ.1, h, g])
    (fun x h => by rw [a.2, b.2, h]) (fun r x h => by rw [hφ.2.1, hψ.2.1, h])
    (fun x y h g => by rw [hφ.2.2, hψ.2.2, h, g])) hS x
theorem p2 (L : LieAlg R) (M : LieMod L) (S : L.carrier → Prop) (hG : LieGen L S) :
    (∀ m, (∀ s, S s → M.act s m = M.zero) → IsCE0 M m) ∧
    (∀ d1 d2, IsCE1 M d1 → IsCE1 M d2 → (∀ s, S s → d1 s = d2 s) → ∀ x, d1 x = d2 x) := by
  have A0 : ∀ x, M.act x M.zero = M.zero := fun x =>
    i0 M.add M.neg M.zero M.add_assoc M.add_comm M.zero_add M.add_neg_cancel (by rw [← M.act_add_R, M.zero_add])
  have hZ := nz M.add M.neg M.zero M.add_assoc M.add_comm M.zero_add M.add_neg_cancel
  refine ⟨fun m hm => hG (eqS L (fun x => M.act x m) (fun _ => M.zero) ?_ ?_ ?_ ?_ ?_) hm, fun d1 d2 h1 h2 hS => ?_⟩
  · exact (Mh L M (fun x => M.act x m) fun x y => M.act_add_L x y m).1
  · intro x y h g; show M.act (L.add x y) m = M.zero; rw [M.act_add_L, h, g, M.zero_add]
  · intro x h; show M.act (L.neg x) m = M.zero; rw [(Mh L M (fun x => M.act x m) fun x y => M.act_add_L x y m).2, h, hZ]
  · intro r x h; show M.act (L.smul r x) m = M.zero; rw [M.act_smul_L, h]
    exact i0 M.add M.neg M.zero M.add_assoc M.add_comm M.zero_add M.add_neg_cancel (by rw [← M.smul_add, M.zero_add])
  · intro x y h g; show M.act (L.bracket x y) m = M.zero; rw [M.act_bracket, h, g, A0, A0, hZ, M.zero_add]
  · have a := Mh L M d1 h1.1; have b := Mh L M d2 h2.1
    exact hG (eqS L d1 d2 (a.1.trans b.1.symm) (fun x y h g => by rw [h1.1, h2.1, h, g])
      (fun x h => by rw [a.2, b.2, h]) (fun r x h => by rw [h1.2.1, h2.2.1, h])
      (fun x y h g => by rw [h1.2.2, h2.2.2, h, g])) hS
theorem p3 (L : LieAlg R) (M : LieMod L) (d : L.carrier → M.carrier) (h : IsCE1Coboundary M d) : IsCE1 M d := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun x y => ?_, fun r x => ?_, fun x y => ?_⟩ <;> simp only [hm]
  · exact M.act_add_L x y m
  · exact M.act_smul_L r x m
  · exact M.act_bracket x y m
theorem p5 (L1 L2 : LieAlg R) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2) (S : L1.carrier → Prop)
    (hD : IsDense F1 S) (φ ψ : L1.carrier → L2.carrier) (hφ : ∀ x y, φ (L1.add x y) = L2.add (φ x) (φ y))
    (hψ : ∀ x y, ψ (L1.add x y) = L2.add (ψ x) (ψ y)) (cφ : IsCont F1 F2 φ) (cψ : IsCont F1 F2 ψ)
    (hS : ∀ s, S s → φ s = ψ s) (x : L1.carrier) : φ x = ψ x := by
  have G := @sb _ L2.add L2.neg L2.zero L2.add_assoc L2.add_comm L2.zero_add L2.add_neg_cancel
  apply G; apply F2.separated; intro k
  obtain ⟨m1, c1⟩ := cφ k; obtain ⟨m2, c2⟩ := cψ k
  obtain ⟨a, ha, hb⟩ := hD x (max m1 m2)
  have ex : x = L1.add (L1.add x (L1.neg a)) a := by
    rw [L1.add_assoc, L1.add_comm (L1.neg a), L1.add_neg_cancel, L1.add_zero]
  have e2 : L2.add (φ x) (L2.neg (ψ x)) = L2.add (φ (L1.add x (L1.neg a))) (L2.neg (ψ (L1.add x (L1.neg a)))) := by
    conv => lhs; rw [ex, hφ, hψ, hS a ha]
    exact cq L2.add L2.neg L2.zero L2.add_assoc L2.add_comm L2.zero_add L2.add_neg_cancel _ _ _
  rw [e2]
  exact F2.add_inBall k (c1 _ (F1.mono (Nat.le_max_left _ _) hb)) (F2.neg_inBall k (c2 _ (F1.mono (Nat.le_max_right _ _) hb)))
end
structure V where
  a : Int
  b : Int
  c : Int
theorem ve : ∀ {u v : V}, u.a = v.a → u.b = v.b → u.c = v.c → u = v
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
def cr (u v : V) : V := ⟨u.b * v.c - u.c * v.b, u.c * v.a - u.a * v.c, u.a * v.b - u.b * v.a⟩
def so : LieAlg Int where
  carrier := V
  zero := ⟨0, 0, 0⟩
  add u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩
  neg u := ⟨-u.a, -u.b, -u.c⟩
  smul r u := ⟨r * u.a, r * u.b, r * u.c⟩
  bracket := cr
  add_assoc _ _ _ := ve (by grind) (by grind) (by grind)
  add_comm _ _ := ve (by grind) (by grind) (by grind)
  zero_add _ := ve (by grind) (by grind) (by grind)
  add_zero _ := ve (by grind) (by grind) (by grind)
  add_neg_cancel _ := ve (by grind) (by grind) (by grind)
  smul_add _ _ _ := ve (by grind) (by grind) (by grind)
  add_smul _ _ _ := ve (by grind) (by grind) (by grind)
  mul_smul _ _ _ := ve (by grind) (by grind) (by grind)
  one_smul _ := ve (by grind) (by grind) (by grind)
  bracket_add_L _ _ _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
  bracket_add_R _ _ _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
  bracket_smul_L _ _ _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
  bracket_smul_R _ _ _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
  bracket_self _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
  jacobi _ _ _ := ve (by simp only [cr] <;> grind) (by simp only [cr] <;> grind) (by simp only [cr] <;> grind)
def ad : LieMod so where
  carrier := V
  zero := so.zero
  add := so.add
  neg := so.neg
  smul := so.smul
  act := cr
  add_assoc := so.add_assoc
  add_comm := so.add_comm
  zero_add := so.zero_add
  add_zero := so.add_zero
  add_neg_cancel := so.add_neg_cancel
  smul_add := so.smul_add
  add_smul := so.add_smul
  mul_smul := so.mul_smul
  one_smul := so.one_smul
  act_add_L := so.bracket_add_L
  act_add_R := so.bracket_add_R
  act_smul_L := so.bracket_smul_L
  act_smul_R := so.bracket_smul_R
  act_bracket _ _ _ := ve (by simp only [so, cr] <;> grind) (by simp only [so, cr] <;> grind) (by simp only [so, cr] <;> grind)
def va (u v : V) : V := ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩
def vs (r : Int) (u : V) : V := ⟨r * u.a, r * u.b, r * u.c⟩
def vn (u : V) : V := ⟨-u.a, -u.b, -u.c⟩
theorem h1 (d : V → V) (h : IsCE1 ad d) : IsCE1Coboundary ad d := by
  obtain ⟨ha, hs, hb⟩ := h
  have ha' : ∀ x y, d (va x y) = va (d x) (d y) := ha
  have hs' : ∀ r x, d (vs r x) = vs r (d x) := hs
  have hb' : ∀ x y, d (cr x y) = va (cr x (d y)) (vn (cr y (d x))) := hb
  have r3 := hb' ⟨1, 0, 0⟩ ⟨0, 1, 0⟩; have r1 := hb' ⟨0, 1, 0⟩ ⟨0, 0, 1⟩; have r2 := hb' ⟨0, 0, 1⟩ ⟨1, 0, 0⟩
  rw [show cr ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩ from rfl] at r3
  rw [show cr ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = ⟨1, 0, 0⟩ from rfl] at r1
  rw [show cr ⟨0, 0, 1⟩ ⟨1, 0, 0⟩ = ⟨0, 1, 0⟩ from rfl] at r2
  refine ⟨⟨-(d ⟨0, 1, 0⟩).c, (d ⟨1, 0, 0⟩).c, -(d ⟨1, 0, 0⟩).b⟩, fun x => ?_⟩
  show d x = cr x _
  rw [show x = va (va (vs x.a ⟨1, 0, 0⟩) (vs x.b ⟨0, 1, 0⟩)) (vs x.c ⟨0, 0, 1⟩) from
    ve (by simp only [va, vs] <;> grind) (by simp only [va, vs] <;> grind) (by simp only [va, vs] <;> grind), ha', ha', hs', hs', hs']
  generalize d ⟨1, 0, 0⟩ = D1 at *; generalize d ⟨0, 1, 0⟩ = D2 at *; generalize d ⟨0, 0, 1⟩ = D3 at *
  have := congrArg V.a r1; have := congrArg V.b r1; have := congrArg V.c r1
  have := congrArg V.a r2; have := congrArg V.b r2; have := congrArg V.c r2
  have := congrArg V.a r3; have := congrArg V.b r3; have := congrArg V.c r3
  clear ha ha' hs hs' hb hb' r1 r2 r3
  simp only [va, vs, vn, cr] at *
  exact ve (by grind) (by grind) (by grind)
theorem p4 : ∃ (L : LieAlg Int) (M : LieMod L) (e1 e2 e3 : L.carrier)
      (ι : L.carrier → M.carrier) (κ : M.carrier → L.carrier),
      e1 ≠ L.zero ∧
      L.bracket e1 e2 = e3 ∧ L.bracket e2 e3 = e1 ∧ L.bracket e3 e1 = e2 ∧
      (∀ x, κ (ι x) = x) ∧ (∀ m, ι (κ m) = m) ∧
      (∀ x y, ι (L.bracket x y) = M.act x (ι y)) ∧
      (∀ d : L.carrier → M.carrier, IsCE1 M d → IsCE1Coboundary M d) :=
  ⟨so, ad, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩, id, id, fun h => absurd (congrArg V.a h) (by decide), rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun _ _ => rfl, h1⟩
def sq : LieAlg Int where
  carrier := Nat → Int
  zero := fun _ => 0
  add x y := fun i => x i + y i
  neg x := fun i => -x i
  smul r x := fun i => r * x i
  bracket _ _ := fun _ => 0
  add_assoc _ _ _ := funext fun _ => by grind
  add_comm _ _ := funext fun _ => by grind
  zero_add _ := funext fun _ => by grind
  add_zero _ := funext fun _ => by grind
  add_neg_cancel _ := funext fun _ => by grind
  smul_add _ _ _ := funext fun _ => by grind
  add_smul _ _ _ := funext fun _ => by grind
  mul_smul _ _ _ := funext fun _ => by grind
  one_smul _ := funext fun _ => by grind
  bracket_add_L _ _ _ := funext fun _ => by grind
  bracket_add_R _ _ _ := funext fun _ => by grind
  bracket_smul_L _ _ _ := funext fun _ => by grind
  bracket_smul_R _ _ _ := funext fun _ => by grind
  bracket_self _ := rfl
  jacobi _ _ _ := funext fun _ => by grind
def zi : LieAlg Int where
  carrier := Int
  zero := 0
  add x y := x + y
  neg x := -x
  smul r x := r * x
  bracket _ _ := 0
  add_assoc _ _ _ := by grind
  add_comm _ _ := by grind
  zero_add _ := by grind
  add_zero _ := by grind
  add_neg_cancel _ := by grind
  smul_add _ _ _ := by grind
  add_smul _ _ _ := by grind
  mul_smul _ _ _ := by grind
  one_smul _ := by grind
  bracket_add_L _ _ _ := by grind
  bracket_add_R _ _ _ := by grind
  bracket_smul_L _ _ _ := by grind
  bracket_smul_R _ _ _ := by grind
  bracket_self _ := rfl
  jacobi _ _ _ := by grind
def F1 : SeparatedFilt sq where
  inBall k x := ∀ i, i < k → x i = 0
  zero_inBall _ _ _ := rfl
  neg_inBall _ _ h i hi := by show -_ = (0:Int); rw [h i hi]; rfl
  add_inBall _ _ _ h g i hi := by show _ + _ = (0:Int); rw [h i hi, g i hi]; rfl
  mono h g i hi := g i (by omega)
  separated x h := funext fun i => h (i+1) i (by omega)
def iz (y : Int) : Prop := y = 0
def F2 : SeparatedFilt zi where
  inBall k y := k = 0 ∨ iz y
  zero_inBall _ := .inr rfl
  neg_inBall _ _ h := by rcases h with h | h; exact .inl h; exact .inr (by show -_ = (0:Int); rw [show _ = (0:Int) from h]; rfl)
  add_inBall _ _ _ h g := by
    rcases h with h | h; exact .inl h
    rcases g with g | g; exact .inl g
    exact .inr (by show _ + _ = (0:Int); rw [show _ = (0:Int) from h, show _ = (0:Int) from g]; rfl)
  mono h g := by rcases g with g | g; exact .inl (by omega); exact .inr g
  separated _ h := by rcases h 1 with h | h; omega; exact h
def As : LieSubalg sq where
  mem x := ∃ N, ∀ i, N ≤ i → x i = 0
  zero_mem := ⟨0, fun _ _ => rfl⟩
  add_mem := fun ⟨a, h⟩ ⟨b, g⟩ => ⟨max a b, fun i hi => by
    show _ + _ = (0:Int); rw [h i (by omega), g i (by omega)]; rfl⟩
  neg_mem := fun ⟨a, h⟩ => ⟨a, fun i hi => by show -_ = (0:Int); rw [h i hi]; rfl⟩
  smul_mem := fun r _ ⟨a, h⟩ => ⟨a, fun i hi => by show r * _ = (0:Int); rw [h i hi]; grind⟩
  bracket_mem := fun _ _ => ⟨0, fun _ _ => rfl⟩
theorem p6 : ∃ (L1 L2 : LieAlg Int) (F1 : SeparatedFilt L1) (F2 : SeparatedFilt L2)
      (A : LieSubalg L1) (e : Nat → L1.carrier) (u : L2.carrier),
      IsDense F1 A.mem ∧ (∃ x, ¬ A.mem x) ∧ u ≠ L2.zero ∧ (∀ n, A.mem (e n)) ∧
      ¬ ∃ ψ : L1.carrier → L2.carrier, IsCont F1 F2 ψ ∧ ∀ n, ψ (e n) = u := by
  refine ⟨sq, zi, F1, F2, As, fun n i => if i = n then 1 else 0, (1 : Int), fun x k => ?_, ⟨fun _ => 1, fun ⟨N, h⟩ => ?_⟩,
    fun h => ?_, fun n => ⟨n+1, fun i hi => ?_⟩, fun ⟨ψ, hc, he⟩ => ?_⟩
  · refine ⟨fun i => if i < k then x i else 0, ⟨k, fun i hi => ?_⟩, fun i hi => ?_⟩
    · show (if i < k then x i else 0) = 0; rw [if_neg (by omega)]
    · show x i + -(if i < k then x i else 0) = 0; rw [if_pos hi]; grind
  · exact absurd (h N (Nat.le_refl _)) (by show ¬ (1:Int) = 0; decide)
  · exact absurd h (by show ¬ (1:Int) = 0; decide)
  · show (if i = n then (1:Int) else 0) = 0; rw [if_neg (by omega)]
  · obtain ⟨m, hm⟩ := hc 1
    have := hm (fun i => if i = m then 1 else 0) (fun i hi => by show (if i = m then (1:Int) else 0) = 0; rw [if_neg (by omega)])
    rw [he m] at this; exact (show ¬ (1 = 0 ∨ iz 1) by simp only [Nat.succ_ne_self, iz, Int.reduceEq, or_self, not_false_eq_true]) this
theorem main' : type_of% @OMA.S_mo_198968.main :=
  ⟨fun L1 L2 S hG φ ψ hφ hψ hS x => p1 L1 L2 S hG φ ψ hφ hψ hS x, fun L M S hG => p2 L M S hG,
   fun L M d h => p3 L M d h, p4, fun L1 L2 F1 F2 S hD φ ψ a b c d e x => p5 L1 L2 F1 F2 S hD φ ψ a b c d e x, p6⟩
end OMA.S_mo_198968.P
theorem OMA.solution : type_of% @OMA.S_mo_198968.main := OMA.S_mo_198968.P.main'
