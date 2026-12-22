import OMAStatements.S_mo_443742

/-! Own proof of mo-443742 (lane D142). -/
namespace OMA.D142_443742
open OMA.S_mo_443742

/-! ### General topology -/

theorem open_local {X : Type} (t : TopSpace X) (S : X → Prop)
    (h : ∀ x, S x → ∃ V : X → Prop, t.IsOpen V ∧ V x ∧ ∀ y, V y → S y) : t.IsOpen S := by
  have e : S = fun x => ∃ V, (t.IsOpen V ∧ ∀ y, V y → S y) ∧ V x := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨V, hV, hVx, hVS⟩ := h x hx
      exact ⟨V, ⟨hV, hVS⟩, hVx⟩
    · intro ⟨V, ⟨_, hVS⟩, hVx⟩
      exact hVS x hVx
  rw [e]
  exact t.isOpen_sUnion _ (fun V hV => hV.1)

theorem open_univ' {X : Type} (t : TopSpace X) (S : X → Prop) (h : ∀ x, S x) : t.IsOpen S := by
  have e : S = fun _ => True := funext fun x => propext ⟨fun _ => trivial, fun _ => h x⟩
  rw [e]; exact t.isOpen_univ

theorem cont_slice {X Y Z : Type} (tX : TopSpace X) (tY : TopSpace Y) (tZ : TopSpace Z)
    (f : X × Y → Z) (hf : Continuous (ProdTop tX tY) tZ f) (a : X) :
    Continuous tY tZ (fun y => f (a, y)) := by
  intro W hW
  apply open_local
  intro y hy
  obtain ⟨U, V, _, hV, _, hVy, hsub⟩ := hf W hW (a, y) hy
  exact ⟨V, hV, hVy, fun y' hy' => hsub (a, y') ‹U a› hy'⟩

theorem cont_comp {X Y Z : Type} {tX : TopSpace X} {tY : TopSpace Y} {tZ : TopSpace Z}
    {f : X → Y} {g : Y → Z} (hf : Continuous tX tY f) (hg : Continuous tY tZ g) :
    Continuous tX tZ (fun x => g (f x)) := fun W hW => hf _ (hg W hW)

/-! ### Topological abelian groups -/

section TG
variable (G : TopAbGroup)

theorem tg_add_neg (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

theorem tg_add_zero (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem tg_neg_zero : G.neg G.zero = G.zero := by
  have h := G.add_left_neg G.zero
  rwa [tg_add_zero] at h

theorem tg_add_sub_cancel (x b : G.Carrier) : G.sub (G.add x b) x = b := by
  unfold TopAbGroup.sub
  rw [G.add_comm x b, G.add_assoc, tg_add_neg, tg_add_zero]

theorem tg_add_sub (x a : G.Carrier) : G.add x (G.sub a x) = a := by
  unfold TopAbGroup.sub
  rw [G.add_comm a, ← G.add_assoc, tg_add_neg, G.zero_add]

theorem tg_tr_open (U : G.Carrier → Prop) (hU : G.top.IsOpen U) (b : G.Carrier) :
    G.top.IsOpen (fun h => U (G.add h b)) := by
  have e : (fun h => U (G.add h b)) = (fun h => U ((fun p : G.Carrier × G.Carrier => G.add p.1 p.2) (b, h))) :=
    funext fun h => by rw [G.add_comm]
  rw [e]
  exact cont_slice G.top G.top G.top _ G.cont_add b U hU

/-- Continuity of subtraction at a point. -/
theorem tg_sub_cont (W : G.Carrier → Prop) (hW : G.top.IsOpen W) (x y : G.Carrier)
    (h : W (G.sub x y)) :
    ∃ U V : G.Carrier → Prop, G.top.IsOpen U ∧ G.top.IsOpen V ∧ U x ∧ V y ∧
      ∀ u v, U u → V v → W (G.sub u v) := by
  obtain ⟨U, V', hU, hV', hUx, hVy, hsub⟩ := G.cont_add W hW (x, G.neg y) h
  refine ⟨U, fun v => V' (G.neg v), hU, G.cont_neg V' hV', hUx, hVy, fun u v hu hv => ?_⟩
  exact hsub (u, G.neg v) hu hv

end TG


/-! ### Cocycles, coboundaries and saturated open sets -/

section Coh
variable (C : TopCochainComplex) (n : Nat)

theorem cob_zero : IsCoboundary C n (C.obj n).zero := by
  cases n with
  | zero => rfl
  | succ k => exact ⟨(C.obj k).zero, C.d_zero k⟩

theorem cob_cocycle (x : (C.obj n).Carrier) (h : IsCoboundary C n x) : C.d n x = (C.obj (n + 1)).zero := by
  cases n with
  | zero =>
    have h' : x = (C.obj 0).zero := h
    rw [h', C.d_zero]
  | succ k =>
    obtain ⟨y, hy⟩ := h
    rw [← hy, C.d_comp]

def zc : Cocycle C n := ⟨(C.obj n).zero, C.d_zero n⟩

def csub (a b : Cocycle C n) : Cocycle C n :=
  ⟨(C.obj n).sub a.val b.val, by
    show C.d n ((C.obj n).add a.val ((C.obj n).neg b.val)) = _
    rw [C.d_add, C.d_neg, a.property, b.property, tg_neg_zero, tg_add_zero]⟩

theorem mk_eq_iff (a b : Cocycle C n) :
    (Quotient.mk (cohomSetoid C n) a = Quotient.mk _ b) ↔ IsCoboundary C n ((C.obj n).sub a.val b.val) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem satur_open (U0 : (C.obj n).Carrier → Prop) (hU0 : (C.obj n).top.IsOpen U0) :
    (cohomTop C n).IsOpen (fun α => ∃ a : Cocycle C n, U0 a.val ∧ Quotient.mk _ a = α) := by
  refine ⟨fun g => ∃ b, IsCoboundary C n b ∧ U0 ((C.obj n).add g b), ?_, fun x => ?_⟩
  · apply open_local
    intro g ⟨b, hb, hu⟩
    exact ⟨fun h => U0 ((C.obj n).add h b), tg_tr_open _ U0 hU0 b, hu, fun y hy => ⟨b, hb, hy⟩⟩
  · constructor
    · intro ⟨a, ha, he⟩
      have hc := (mk_eq_iff C n a x).mp he
      refine ⟨(C.obj n).sub a.val x.val, ?_, ?_⟩
      · cases n with
        | zero => exact hc
        | succ k => exact hc
      · rw [tg_add_sub]; exact ha
    · intro ⟨b, hb, hu⟩
      refine ⟨⟨(C.obj n).add x.val b, by rw [C.d_add, x.property, cob_cocycle C n b hb, tg_add_zero]⟩, hu, ?_⟩
      apply (mk_eq_iff C n _ x).mpr
      show IsCoboundary C n ((C.obj n).sub ((C.obj n).add x.val b) x.val)
      rw [tg_add_sub_cancel]; exact hb

theorem sub_zero' (x : (C.obj n).Carrier) : (C.obj n).sub x (C.obj n).zero = x := by
  unfold TopAbGroup.sub; rw [tg_neg_zero, tg_add_zero]

theorem eq_of_sub_zero (a b : (C.obj n).Carrier) (h : (C.obj n).sub a b = (C.obj n).zero) : a = b := by
  unfold TopAbGroup.sub at h
  have := congrArg (fun z => (C.obj n).add z b) h
  rwa [(C.obj n).add_assoc, (C.obj n).add_left_neg, tg_add_zero, (C.obj n).zero_add] at this

/-- Part 1: Hausdorff quotient iff closed coboundaries. -/
theorem haus_iff : IsHausdorff (cohomTop C n) ↔ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  constructor
  · intro hH
    have hO : (cohomTop C n).IsOpen (fun α => α ≠ Quotient.mk _ (zc C n)) := by
      apply open_local
      intro α hα
      obtain ⟨U, V, hU, _, hUα, hV0, hdis⟩ := hH α _ hα
      exact ⟨U, hU, hUα, fun γ hγ e => hdis γ ⟨hγ, e ▸ hV0⟩⟩
    have e : (fun x : Cocycle C n => ¬ coboundarySub C n x) =
        (fun x => (fun α => α ≠ Quotient.mk (cohomSetoid C n) (zc C n)) (Quotient.mk _ x)) := by
      funext x
      apply propext
      show ¬ IsCoboundary C n x.val ↔ ¬ (Quotient.mk _ x = Quotient.mk _ (zc C n))
      rw [mk_eq_iff]
      show ¬ IsCoboundary C n x.val ↔ ¬ IsCoboundary C n ((C.obj n).sub x.val (C.obj n).zero)
      rw [sub_zero']
    show (cocycleTop C n).IsOpen (fun x => ¬ coboundarySub C n x)
    rw [e]; exact hO
  · intro hc α β hne
    obtain ⟨Wn, hWn, hiff⟩ := hc
    induction α using Quotient.ind with
    | _ x =>
    induction β using Quotient.ind with
    | _ y =>
    have h1 : ¬ IsCoboundary C n ((C.obj n).sub x.val y.val) := fun h => hne ((mk_eq_iff C n x y).mpr h)
    have h2 : Wn (csub C n x y).val := (hiff (csub C n x y)).mp h1
    obtain ⟨U, V, hU, hV, hUx, hVy, hsub⟩ := tg_sub_cont _ Wn hWn x.val y.val h2
    refine ⟨_, _, satur_open C n U hU, satur_open C n V hV, ⟨x, hUx, rfl⟩, ⟨y, hVy, rfl⟩, ?_⟩
    intro γ ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have hab : IsCoboundary C n ((C.obj n).sub a.val b.val) := (mk_eq_iff C n a b).mp (hea.trans heb.symm)
    exact (hiff (csub C n a b)).mpr (hsub a.val b.val ha hb) hab

end Coh

/-- Part 2: induced maps are continuous. -/
theorem cohomMap_cont (C D : TopCochainComplex) (F : TopCochainMap C D) (n : Nat) :
    Continuous (cohomTop C n) (cohomTop D n) (cohomMap F n) := by
  intro W ⟨V, hV, hiff⟩
  refine ⟨fun g => V (F.f n g), F.map_cont n V hV, fun x => ?_⟩
  exact hiff ⟨F.f n x.val, _⟩

theorem haus_of_inj {X Y : Type} (tX : TopSpace X) (tY : TopSpace Y) (f : X → Y)
    (hf : Continuous tX tY f) (hi : ∀ x1 x2, f x1 = f x2 → x1 = x2) (hY : IsHausdorff tY) : IsHausdorff tX := by
  intro x y hne
  obtain ⟨U, V, hU, hV, hUx, hVy, hdis⟩ := hY (f x) (f y) (fun e => hne (hi x y e))
  exact ⟨_, _, hf U hU, hf V hV, hUx, hVy, fun z => hdis (f z)⟩

/-- Part 3: chain homotopy equivalences. -/
theorem homotopy_left (C D : TopCochainComplex) (F : TopCochainMap C D) (G' : TopCochainMap D C)
    (h : ∀ n : Nat, (C.obj (n + 1)).Carrier → (C.obj n).Carrier)
    (h0 : ∀ x : (C.obj 0).Carrier, (C.obj 0).sub (G'.f 0 (F.f 0 x)) x = h 0 (C.d 0 x))
    (hs : ∀ (n : Nat) (x : (C.obj (n + 1)).Carrier),
      (C.obj (n + 1)).sub (G'.f (n + 1) (F.f (n + 1) x)) x =
        (C.obj (n + 1)).add (C.d n (h n x)) (h (n + 1) (C.d (n + 1) x)))
    (hz : ∀ n : Nat, h n (C.obj (n + 1)).zero = (C.obj n).zero) (n : Nat) :
    ∀ x : Cohom C n, cohomMap G' n (cohomMap F n x) = x := by
  intro α
  induction α using Quotient.ind with
  | _ x =>
  apply Quotient.sound
  show IsCoboundary C n ((C.obj n).sub (G'.f n (F.f n x.val)) x.val)
  cases n with
  | zero =>
    show (C.obj 0).sub (G'.f 0 (F.f 0 x.val)) x.val = (C.obj 0).zero
    rw [h0, x.property, hz]
  | succ k =>
    refine ⟨h k x.val, ?_⟩
    rw [hs, x.property, hz, tg_add_zero]

theorem part1c (C D : TopCochainComplex) (E : ContChainHomotopyEquiv C D) (n : Nat) :
    (∀ x : Cohom C n, cohomMap E.invFun n (cohomMap E.toFun n x) = x) ∧
    (∀ y : Cohom D n, cohomMap E.toFun n (cohomMap E.invFun n y) = y) ∧
    (IsHausdorff (cohomTop C n) ↔ IsHausdorff (cohomTop D n)) := by
  have hl := homotopy_left C D E.toFun E.invFun E.hLeft E.left_homotopy_zero E.left_homotopy_succ E.hLeft_zero n
  have hr := homotopy_left D C E.invFun E.toFun E.hRight E.right_homotopy_zero E.right_homotopy_succ E.hRight_zero n
  refine ⟨hl, hr, ⟨fun hC => ?_, fun hD => ?_⟩⟩
  · exact haus_of_inj _ _ (cohomMap E.invFun n) (cohomMap_cont D C E.invFun n)
      (fun a b e => by rw [← hr a, ← hr b, e]) hC
  · exact haus_of_inj _ _ (cohomMap E.toFun n) (cohomMap_cont C D E.toFun n)
      (fun a b e => by rw [← hl a, ← hl b, e]) hD


/-- Part 2: continuity of the Künneth cross product. -/
theorem kunneth_cont (A B T : TopCochainComplex) (P : TopKunnethPairing A B T) (p q : Nat) :
    Continuous (ProdTop (cohomTop A p) (cohomTop B q)) (cohomTop T (p + q)) (kunnethCross P p q) := by
  intro W ⟨Wn, hWn, hiff⟩ pr hpr
  obtain ⟨α, β⟩ := pr
  induction α using Quotient.ind with
  | _ a =>
  induction β using Quotient.ind with
  | _ b =>
  have h1 : Wn (P.mu p q a.val b.val) := (hiff _).mp hpr
  obtain ⟨U0, V0, hU0, hV0, hUa, hVb, hsub⟩ := P.mu_cont p q Wn hWn (a.val, b.val) h1
  refine ⟨_, _, satur_open A p U0 hU0, satur_open B q V0 hV0, ⟨a, hUa, rfl⟩, ⟨b, hVb, rfl⟩, ?_⟩
  intro pr' ⟨a', ha', he1⟩ ⟨b', hb', he2⟩
  obtain ⟨α', β'⟩ := pr'
  simp only at he1 he2
  subst he1 he2
  exact (hiff _).mpr (hsub (a'.val, b'.val) ha' hb')

/-- Part 2: homotopy equivalence to a complex with zero differentials. -/
theorem zero_d_haus (C M : TopCochainComplex) (E : ContChainHomotopyEquiv C M) (n : Nat)
    (hz : ∀ k, ∀ x : (M.obj k).Carrier, M.d k x = (M.obj (k + 1)).zero)
    (hH : IsHausdorff (M.obj n).top) :
    IsHausdorff (cohomTop C n) ∧ IsClosed (cocycleTop C n) (coboundarySub C n) := by
  have hM : IsHausdorff (cohomTop M n) := by
    intro α β hne
    induction α using Quotient.ind with
    | _ x =>
    induction β using Quotient.ind with
    | _ y =>
    have hxy : x.val ≠ y.val := fun e => hne (congrArg _ (Subtype.ext e))
    obtain ⟨U, V, hU, hV, hUx, hVy, hdis⟩ := hH x.val y.val hxy
    refine ⟨_, _, satur_open M n U hU, satur_open M n V hV, ⟨x, hUx, rfl⟩, ⟨y, hVy, rfl⟩, ?_⟩
    intro γ ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have hab := (mk_eq_iff M n a b).mp (hea.trans heb.symm)
    have h0 : (M.obj n).sub a.val b.val = (M.obj n).zero := by
      cases n with
      | zero => exact hab
      | succ k =>
        obtain ⟨w, hw⟩ := hab
        rw [← hw, hz]
    have := eq_of_sub_zero M n _ _ h0
    exact hdis a.val ⟨ha, this ▸ hb⟩
  have hC := (part1c C M E n).2.2.mpr hM
  exact ⟨hC, (haus_iff C n).mp hC⟩


/-! ### Part 3: the concrete `2`-adic complexes -/

theorem disc_haus (X : Type) : IsHausdorff (discreteTop X) := fun x y hne =>
  ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl, fun z ⟨h1, h2⟩ => hne (h1.symm.trans h2)⟩

theorem twoAdic_haus : IsHausdorff twoAdicTop := by
  intro x y hne
  let k := (x - y).natAbs
  have ball_open : ∀ c : Int, twoAdicTop.IsOpen (fun z => ((2 ^ k : Nat) : Int) ∣ (z - c)) := by
    intro c z hz
    refine ⟨k, fun w hw => ?_⟩
    obtain ⟨a, ha⟩ := hw
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [Int.mul_add]; omega⟩
  refine ⟨_, _, ball_open x, ball_open y, ⟨0, by omega⟩, ⟨0, by omega⟩, fun z ⟨h1, h2⟩ => ?_⟩
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hd : ((2 ^ k : Nat) : Int) ∣ (x - y) := ⟨b - a, by rw [Int.mul_sub]; omega⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  have hpos : 0 < (x - y).natAbs := by omega
  have hle := Nat.le_of_dvd hpos hd'
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have : (((2 ^ k : Nat) : Int)).natAbs = 2 ^ k := Int.natAbs_natCast _
  omega

theorem all_open_cohom (C : TopCochainComplex) (n : Nat) (hd : ∀ S, (C.obj n).top.IsOpen S) :
    ∀ S, (cohomTop C n).IsOpen S :=
  fun S => ⟨fun g => ∃ h : C.d n g = (C.obj (n + 1)).zero, S (Quotient.mk _ ⟨g, h⟩), hd _,
    fun x => ⟨fun hx => ⟨x.property, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩

theorem all_open_haus {X : Type} (t : TopSpace X) (h : ∀ S, t.IsOpen S) : IsHausdorff t := fun x y hne =>
  ⟨fun z => z = x, fun z => z = y, h _, h _, rfl, rfl, fun z ⟨h1, h2⟩ => hne (h1.symm.trans h2)⟩

theorem four_pow (k : Nat) : ∃ s : Int, ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) = 3 * s + 1 := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨4 * s + 1, ?_⟩
    rw [Nat.pow_succ, Int.natCast_mul]
    show ((2 ^ k : Nat) : Int) * 2 * (((2 ^ k : Nat) : Int) * 2) = _
    grind

theorem no3 (h : ∃ y : Int, 3 * y = 0 + -1) : False := by
  obtain ⟨y, hy⟩ := h; omega

theorem inj_aux (a b : Int) (h : ∃ y : Int, 3 * y = a * 1 + -(b * 1)) : ∃ y : Int, 3 * y = a + -b := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by rw [Int.mul_one, Int.mul_one] at hy; exact hy⟩

def oddP (g : Int) : Prop := g % 2 = 1

theorem par_iff (v : Int) : ¬ (∃ y : Int, 2 * y = v) ↔ oddP v := by
  unfold oddP
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    exact h ⟨v / 2, by omega⟩
  · intro h ⟨y, hy⟩
    omega

theorem odd_open (g w : Int) (hg : oddP g) (hw : ((2 ^ 1 : Nat) : Int) ∣ w - g) : oddP w := by
  unfold oddP at *
  obtain ⟨c, hc⟩ := hw
  have h2 : ((2 ^ 1 : Nat) : Int) = 2 := rfl
  rw [h2] at hc
  omega

def c3 (x : Int) : Cocycle twoAdicComplex3 1 := ⟨x, rfl⟩
def c2 (x : Int) : Cocycle twoAdicComplex2 1 := ⟨x, rfl⟩
def d2 (x : Int) : Cocycle discComplex2 1 := ⟨x, rfl⟩

theorem not_haus3 : ¬ IsHausdorff (cohomTop twoAdicComplex3 1) := by
  intro hH
  have hne : (Quotient.mk (cohomSetoid twoAdicComplex3 1) (c3 0)) ≠ Quotient.mk _ (c3 1) := by
    intro e
    exact no3 ((mk_eq_iff twoAdicComplex3 1 _ _).mp e)
  obtain ⟨U, V, ⟨WU, hWU, hU⟩, ⟨WV, hWV, hV⟩, hU0, hV1, hdis⟩ := hH _ _ hne
  obtain ⟨k, hk⟩ := hWU 0 ((hU (c3 0)).mp hU0)
  obtain ⟨s, hs⟩ := four_pow k
  let z : Int := ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)
  have hz : WU z := hk z ⟨((2 ^ k : Nat) : Int), by omega⟩
  have e : Quotient.mk (cohomSetoid twoAdicComplex3 1) (c3 z) = Quotient.mk _ (c3 1) := by
    apply (mk_eq_iff twoAdicComplex3 1 _ _).mpr
    refine ⟨s, ?_⟩
    show 3 * s = z + -1
    omega
  have h1 : U (Quotient.mk _ (c3 z)) := (hU (c3 z)).mpr hz
  rw [e] at h1
  exact hdis _ ⟨h1, hV1⟩

theorem closed2 : IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) :=
  ⟨oddP, fun g hg => ⟨1, fun w hw => odd_open g w hg hw⟩, fun x => par_iff x.val⟩

theorem class2_eq (a b : Int) (h : ∃ y : Int, 2 * y = a + -b) :
    Quotient.mk (cohomSetoid discComplex2 1) (d2 a) = Quotient.mk _ (d2 b) :=
  Quotient.sound h

def inv2 : Cohom twoAdicComplex2 1 → Cohom discComplex2 1 :=
  Quotient.lift (fun x => Quotient.mk (cohomSetoid discComplex2 1) (d2 x.val))
    (fun a b h => Quotient.sound h)

theorem inv2_cont : Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv2 := by
  intro S _
  refine ⟨fun (g : Int) => S (Quotient.mk _ (d2 g)), fun (g : Int) hg => ⟨1, fun (w : Int) hw => ?_⟩, fun x => Iff.rfl⟩
  obtain ⟨c, hc⟩ := hw
  have h2 : ((2 ^ 1 : Nat) : Int) = 2 := rfl
  rw [h2] at hc
  have e := class2_eq w g ⟨c, by omega⟩
  show S _
  rw [e]; exact hg

theorem part3 :
    ((∀ n : Nat, IsHausdorff (twoAdicComplex3.obj n).top) ∧
     IsHausdorff (cohomTop discComplex3 1) ∧
     IsHausdorff (cohomTop unitDiscComplex 0) ∧
     Continuous (cohomTop discComplex3 1) (cohomTop twoAdicComplex3 1)
       (fun a => kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass)) ∧
     (∀ a1 a2 : Cohom discComplex3 1,
       kunnethCross (mulKunnethPairing 3) 1 0 (a1, unitClass) =
         kunnethCross (mulKunnethPairing 3) 1 0 (a2, unitClass) → a1 = a2) ∧
     (∀ y : Cohom twoAdicComplex3 1,
       ∃ a : Cohom discComplex3 1, kunnethCross (mulKunnethPairing 3) 1 0 (a, unitClass) = y) ∧
     ¬ IsHausdorff (cohomTop twoAdicComplex3 1) ∧
     ¬ IsClosed (cocycleTop twoAdicComplex3 1) (coboundarySub twoAdicComplex3 1)) ∧
    (IsClosed (cocycleTop twoAdicComplex2 1) (coboundarySub twoAdicComplex2 1) ∧
     IsHausdorff (cohomTop twoAdicComplex2 1) ∧
     ∃ inv : Cohom twoAdicComplex2 1 → Cohom discComplex2 1,
       Continuous (cohomTop twoAdicComplex2 1) (cohomTop discComplex2 1) inv ∧
       (∀ a : Cohom discComplex2 1,
         inv (kunnethCross (mulKunnethPairing 2) 1 0 (a, unitClass)) = a) ∧
       (∀ y : Cohom twoAdicComplex2 1,
         kunnethCross (mulKunnethPairing 2) 1 0 (inv y, unitClass) = y)) := by
  refine ⟨⟨fun n => ?_, all_open_haus _ (all_open_cohom _ _ (fun _ => trivial)),
    all_open_haus _ (all_open_cohom _ _ (fun _ => trivial)),
    fun W _ => all_open_cohom _ _ (fun _ => trivial) _, fun a1 a2 h => ?_, fun y => ?_, not_haus3,
    fun h => not_haus3 ((haus_iff _ _).mpr h)⟩,
    closed2, (haus_iff _ _).mpr closed2, inv2, inv2_cont, fun a => ?_, fun y => ?_⟩
  · cases n with
    | zero => exact disc_haus Int
    | succ k =>
      cases k with
      | zero => exact twoAdic_haus
      | succ j => exact fun x y hne => absurd rfl hne
  · induction a1 using Quotient.ind with
    | _ x1 =>
    induction a2 using Quotient.ind with
    | _ x2 =>
    exact Quotient.sound (inj_aux x1.val x2.val ((mk_eq_iff twoAdicComplex3 1 _ _).mp h))
  · induction y using Quotient.ind with
    | _ x =>
    refine ⟨Quotient.mk _ ⟨x.val, rfl⟩, ?_⟩
    exact congrArg (Quotient.mk _) (Subtype.ext (Int.mul_one x.val))
  · induction a using Quotient.ind with
    | _ x =>
    exact congrArg (Quotient.mk _) (Subtype.ext (Int.mul_one x.val))
  · induction y using Quotient.ind with
    | _ x =>
    exact congrArg (Quotient.mk _) (Subtype.ext (Int.mul_one x.val))

end OMA.D142_443742

open OMA.D142_443742 in
theorem OMA.solution : type_of% @OMA.S_mo_443742.main :=
  ⟨fun C n => haus_iff C n, fun C D F n => cohomMap_cont C D F n, fun C D E n => part1c C D E n,
   fun A B T P p q => kunneth_cont A B T P p q, fun X Y tX tY f hf hi hY => haus_of_inj tX tY f hf hi hY,
   fun C M E n hz hH => zero_d_haus C M E n hz hH, part3⟩
