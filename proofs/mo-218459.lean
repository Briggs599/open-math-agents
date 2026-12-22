import OMAStatements.S_mo_218459

namespace OMA.S_mo_218459.Proof
open OMA.S_mo_218459

/-! Own proof of mo-218459 (lane D179). Part 1 is the usual diagram chase in the two short
exact rows (lift through `dGrad`, correct by the image of the bottom inclusion, use exactness
at the previous level); Part 2 is induction on `n` using Proposition 46.4 (injectivity and
surjectivity steps); Part 3 follows from Part 2 for exhausting filtrations; Part 4 uses the
zero boundary, `M_n = M`, `D_n = Int × 0` and the first-coordinate norm. -/

section Grp
variable {G : Type} (A : AbGroup G)

theorem add_zero' (x : G) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
theorem add_neg' (x : G) : A.add x (A.neg x) = A.zero := by rw [A.add_comm, A.add_left_neg]
theorem add_neg_right (a b : G) : A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, add_neg', add_zero']
theorem sub_add' (a b : G) : A.add (A.sub a b) b = a := by
  show A.add (A.add a (A.neg b)) b = a
  rw [A.add_assoc, A.add_left_neg, add_zero']
theorem add_sub' (a b : G) : A.add b (A.sub a b) = a := by rw [A.add_comm, sub_add']
theorem eq_of_sub (a b : G) (h : A.sub a b = A.zero) : a = b := by
  rw [← sub_add' A a b, h, A.zero_add]
theorem sub_self' (a : G) : A.sub a a = A.zero := add_neg' A a
theorem sub_sub_self (a b : G) : A.sub a (A.sub a b) = b := by
  have e := sub_add' A a b
  generalize A.sub a b = c at e ⊢
  show A.add a (A.neg c) = b
  rw [← e, A.add_comm c b, add_neg_right]
theorem neg_unique (u v : G) (h : A.add u v = A.zero) : u = A.neg v := by
  rw [← add_zero' A u, ← add_neg' A v, ← A.add_assoc, h, A.zero_add]
theorem self_add (a : G) (h : A.add a a = a) : a = A.zero := by
  rw [← A.add_left_neg a]
  conv => lhs; rw [← A.zero_add a, ← A.add_left_neg a, A.add_assoc, h]

end Grp

section Hom
variable {G H : Type} {A : AbGroup G} {B : AbGroup H} (f : AbHom A B)

theorem hzero : f.toFun A.zero = B.zero :=
  self_add B _ (by rw [← f.map_add, A.zero_add])
theorem hneg (x : G) : f.toFun (A.neg x) = B.neg (f.toFun x) :=
  neg_unique B _ _ (by rw [← f.map_add, A.add_left_neg, hzero])
theorem hsub (x y : G) : f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  show f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y))
  rw [f.map_add, hneg]

end Hom

theorem proj_incl {G' G G'' : Type} {A' : AbGroup G'} {A : AbGroup G} {A'' : AbGroup G''}
    (S : ShortExact A' A A'') (x : G') : S.proj.toFun (S.incl.toFun x) = A''.zero :=
  (S.exact_mid _).mpr ⟨x, rfl⟩

section P1
variable {A't At A''t B't Bt B''t Ct : Type}
  {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
  {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}
  (Δ : InductionDiagram A' A A'' B' B B'' C)

theorem lift_step (hsurj : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) (y : Bt) :
    ∃ a : At, ∃ y' : B't, Δ.bot.incl.toFun y' = B.sub y (Δ.dCurr.toFun a) := by
  obtain ⟨w, hw⟩ := hsurj (Δ.bot.proj.toFun y)
  obtain ⟨a, ha⟩ := Δ.top.proj_surj w
  have h1 : Δ.bot.proj.toFun (B.sub y (Δ.dCurr.toFun a)) = B''.zero := by
    rw [hsub, Δ.comm_right, ha, hw, sub_self']
  obtain ⟨y', hy'⟩ := (Δ.bot.exact_mid _).mp h1
  exact ⟨a, y', hy'⟩

theorem part1 :
    (ExactAt Δ.dPrev Δ.normPrev →
      (∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
      ExactAt Δ.dCurr Δ.norm) ∧
    ((∀ x y : A't, Δ.dPrev.toFun x = Δ.dPrev.toFun y → x = y) →
      (∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
      (∀ x y : At, Δ.dCurr.toFun x = Δ.dCurr.toFun y → x = y)) ∧
    ((∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
      ∀ y : Bt, ∃ y' : B't, ∃ x : At, B.sub y (Δ.bot.incl.toFun y') = Δ.dCurr.toFun x) ∧
    ((∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
      ∀ y' : B't, (∃ x : At, Δ.dCurr.toFun x = Δ.bot.incl.toFun y') ↔
                  (∃ x' : A't, Δ.dPrev.toFun x' = y')) := by
  refine ⟨fun hex hsurj y => ⟨fun hy => ?_, fun ⟨x, hx⟩ => hx ▸ Δ.weil_recip x⟩,
    fun hinj hginj x y hxy => ?_, fun hsurj y => ?_, fun hginj y' => ⟨?_, ?_⟩⟩
  · obtain ⟨a, y', hy'⟩ := lift_step Δ hsurj y
    have h2 : Δ.normPrev.toFun y' = C.zero := by
      show Δ.norm.toFun (Δ.bot.incl.toFun y') = C.zero
      rw [hy', hsub, hy, Δ.weil_recip, sub_self']
    obtain ⟨x', hx'⟩ := (hex y').mp h2
    refine ⟨A.add a (Δ.top.incl.toFun x'), ?_⟩
    rw [Δ.dCurr.map_add, Δ.comm_left, hx', hy', add_sub']
  · have h0 : Δ.dCurr.toFun (A.sub x y) = B.zero := by rw [hsub, hxy, sub_self']
    have h1 : Δ.top.proj.toFun (A.sub x y) = A''.zero :=
      hginj _ _ (by rw [← Δ.comm_right, h0, hzero, hzero])
    obtain ⟨x', hx'⟩ := (Δ.top.exact_mid _).mp h1
    have h2 : Δ.dPrev.toFun x' = B'.zero :=
      Δ.bot.incl_inj _ _ (by rw [← Δ.comm_left, hx', h0, hzero])
    have h3 : x' = A'.zero := hinj _ _ (by rw [h2, hzero])
    apply eq_of_sub A
    rw [← hx', h3, hzero]
  · obtain ⟨a, y', hy'⟩ := lift_step Δ hsurj y
    exact ⟨y', a, by rw [hy', sub_sub_self]⟩
  · rintro ⟨x, hx⟩
    have h1 : Δ.top.proj.toFun x = A''.zero :=
      hginj _ _ (by rw [← Δ.comm_right, hx, proj_incl, hzero])
    obtain ⟨x', hx'⟩ := (Δ.top.exact_mid x).mp h1
    exact ⟨x', Δ.bot.incl_inj _ _ (by rw [← Δ.comm_left, hx', hx])⟩
  · rintro ⟨x', rfl⟩
    exact ⟨Δ.top.incl.toFun x', Δ.comm_left x'⟩

end P1

section P2
variable {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
  (Φ : MerkurjevFiltration M D F)

theorem part2 (n : Nat) :
    (∀ x : Mt, (Φ.Mfilt n).mem x → (Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x)) ∧
    (∀ y : Dt, (Φ.Dfilt n).mem y →
      (Φ.norm.toFun y = F.zero ↔ ∃ x : Mt, (Φ.Mfilt n).mem x ∧ Φ.boundary.toFun x = y)) := by
  induction n with
  | zero =>
    refine ⟨fun x hx => ⟨fun _ => hx, Φ.boundary_zero_M0 x⟩, fun y hy => ⟨fun h => ?_, ?_⟩⟩
    · exact ⟨M.zero, (Φ.Mfilt 0).zero_mem, by rw [hzero, Φ.D0_exact y hy h]⟩
    · rintro ⟨x, _, rfl⟩; exact Φ.weil_recip x
  | succ n ih =>
    refine ⟨fun x hx => ⟨fun h => ?_, Φ.boundary_zero_M0 x⟩, fun y hy => ⟨fun h => ?_, ?_⟩⟩
    · have hn := Φ.prop46_4_inj n x hx (h ▸ (Φ.Dfilt n).zero_mem)
      exact (ih.1 x hn).mp h
    · obtain ⟨x, hx, hd⟩ := Φ.prop46_4_surj n y hy
      have h2 : Φ.norm.toFun (D.sub y (Φ.boundary.toFun x)) = F.zero := by
        rw [hsub, h, Φ.weil_recip, sub_self']
      obtain ⟨x', hx', e⟩ := (ih.2 _ hd).mp h2
      refine ⟨M.add x x', (Φ.Mfilt (n + 1)).add_mem hx (Φ.M_mono n x' hx'), ?_⟩
      rw [Φ.boundary.map_add, e, add_sub']
    · rintro ⟨x, _, rfl⟩; exact Φ.weil_recip x

theorem part3 (hM : ∀ x : Mt, ∃ n : Nat, (Φ.Mfilt n).mem x)
    (hD : ∀ y : Dt, ∃ n : Nat, (Φ.Dfilt n).mem y) :
    (∀ x : Mt, Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) ∧
      ExactAt Φ.boundary Φ.norm := by
  refine ⟨fun x => ?_, fun y => ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ Φ.weil_recip x⟩⟩
  · obtain ⟨n, hn⟩ := hM x
    exact (part2 Φ n).1 x hn
  · obtain ⟨n, hn⟩ := hD y
    obtain ⟨x, _, hx⟩ := ((part2 Φ n).2 y hn).mp h
    exact ⟨x, hx⟩

end P2

def GZ : AbGroup (Int × (Nat → Int)) where
  zero := (0, fun _ => 0)
  add := fun a b => (a.1 + b.1, fun n => a.2 n + b.2 n)
  neg := fun a => (-a.1, fun n => -a.2 n)
  add_assoc := fun x y z => Prod.ext (Int.add_assoc _ _ _) (funext fun _ => Int.add_assoc _ _ _)
  zero_add := fun x => Prod.ext (Int.zero_add _) (funext fun _ => Int.zero_add _)
  add_left_neg := fun x => Prod.ext (by show -x.1 + x.1 = 0; omega)
    (funext fun n => by show -x.2 n + x.2 n = 0; omega)
  add_comm := fun x y => Prod.ext (Int.add_comm _ _) (funext fun _ => Int.add_comm _ _)

def ZZ : AbGroup Int where
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := fun x => by show -x + x = 0; omega
  add_comm := Int.add_comm

def Phi4 : MerkurjevFiltration GZ GZ ZZ where
  Mfilt := fun _ => ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩
  Dfilt := fun _ => ⟨fun y => y.2 = fun _ => 0, rfl,
    fun {x y} hx hy => funext fun n => by
      have h1 := congrFun hx n; have h2 := congrFun hy n
      show x.2 n + y.2 n = 0; omega,
    fun {x} hx => funext fun n => by
      have h1 := congrFun hx n
      show -x.2 n = 0; omega⟩
  M_mono := fun _ _ _ => trivial
  D_mono := fun _ _ h => h
  boundary := ⟨fun _ => GZ.zero, fun _ _ => Prod.ext rfl (funext fun _ => rfl)⟩
  norm := ⟨fun y => y.1, fun _ _ => rfl⟩
  boundary_preserves := fun _ _ _ => rfl
  boundary_zero_M0 := fun _ _ => rfl
  weil_recip := fun _ => rfl
  D0_exact := fun y hy h => Prod.ext h hy
  prop46_4_inj := fun _ _ _ _ => trivial
  prop46_4_surj := fun _ y hy => ⟨GZ.zero, trivial, funext fun n => by
    have h1 := congrFun hy n
    show y.2 n + -0 = 0; omega⟩

theorem part4 :
    ∃ (M : AbGroup (Int × (Nat → Int))) (D : AbGroup (Int × (Nat → Int))) (F : AbGroup Int)
       (Φ : MerkurjevFiltration M D F),
      (∃ y : Int × (Nat → Int), Φ.norm.toFun y ≠ F.zero) ∧
      (∃ x : Int × (Nat → Int), (Φ.Mfilt 0).mem x ∧ x ≠ M.zero) :=
  ⟨GZ, GZ, ZZ, Phi4, ⟨(1, fun _ => 0), by decide⟩,
    ⟨(1, fun _ => 0), trivial, fun h => by
      have := congrArg Prod.fst h
      exact absurd this (by decide)⟩⟩

theorem main_proof : type_of% @OMA.S_mo_218459.main :=
  ⟨fun Δ => part1 Δ, fun Φ n => part2 Φ n, fun Φ hM hD => part3 Φ hM hD, part4⟩

end OMA.S_mo_218459.Proof

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := OMA.S_mo_218459.Proof.main_proof
