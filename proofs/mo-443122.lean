import OMAStatements.S_mo_443122

namespace D248EM

open OMA.S_mo_443122

section Gen

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem qext {p q : QuadMap A B} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p
  cases q
  congr
  funext x
  exact h x

/-- A homomorphism out of `Γ(A)` gives a quadratic map. -/
def toQuad (φ : WhiteheadGamma A →+ B) : QuadMap A B where
  toFun x := φ (whiteheadMk x)
  map_neg' x := by
    have hm : (whiteheadMk (-x) : WhiteheadGamma A) = whiteheadMk x := by
      unfold whiteheadMk
      rw [QuotientAddGroup.eq_iff_sub_mem]
      exact AddSubgroup.subset_closure (Or.inl ⟨x, rfl⟩)
    rw [hm]
  cross_add_left' x y z := by
    have hg : (FreeAbelianGroup.of (x + y + z) - FreeAbelianGroup.of (x + y) -
        FreeAbelianGroup.of (x + z) - FreeAbelianGroup.of (y + z) + FreeAbelianGroup.of x +
        FreeAbelianGroup.of y + FreeAbelianGroup.of z : FreeAbelianGroup A) ∈ whiteheadRel A :=
      AddSubgroup.subset_closure (Or.inr ⟨x, y, z, rfl⟩)
    have h0 := congrArg φ ((QuotientAddGroup.eq_zero_iff _).mpr hg)
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, map_add, map_sub,
      map_zero] at h0
    unfold whiteheadMk
    grind

/-- A quadratic map gives a homomorphism out of `Γ(A)`. -/
def ofQuad (q : QuadMap A B) : WhiteheadGamma A →+ B :=
  QuotientAddGroup.lift (whiteheadRel A) (FreeAbelianGroup.lift q.toFun) (by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro g (⟨x, rfl⟩ | ⟨x, y, z, rfl⟩)
    · show FreeAbelianGroup.lift q.toFun _ = 0
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, q.map_neg',
        sub_self]
    · show FreeAbelianGroup.lift q.toFun _ = 0
      simp only [map_add, map_sub, FreeAbelianGroup.lift_apply_of]
      have := q.cross_add_left' x y z
      grind)

/-- The universal property of `Γ(A)`. -/
def gammaEquiv : (WhiteheadGamma A →+ B) ≃+ QuadMap A B where
  toFun := toQuad
  invFun := ofQuad
  left_inv φ := by
    apply QuotientAddGroup.addMonoidHom_ext
    apply FreeAbelianGroup.lift_ext
    intro x
    show FreeAbelianGroup.lift (fun y => φ (whiteheadMk y)) (FreeAbelianGroup.of x) =
      φ (whiteheadMk x)
    exact FreeAbelianGroup.lift_apply_of _ _
  right_inv q := qext (fun x => by
    show FreeAbelianGroup.lift q.toFun (FreeAbelianGroup.of x) = q.toFun x
    exact FreeAbelianGroup.lift_apply_of _ _)
  map_add' φ ψ := qext (fun x => rfl)

theorem biadd (z : AbelianThreeCocycle A B) (x y w : A) :
    z.c (x + y) w + z.c w (x + y) = z.c x w + z.c w x + (z.c y w + z.c w y) := by
  have h1 := z.hex₁ x y w
  have h2 := z.hex₂ w x y
  grind

theorem cross (z : AbelianThreeCocycle A B) (x y : A) :
    z.c (x + y) (x + y) - z.c x x - z.c y y = z.c x y + z.c y x := by
  have e1 := z.cocycle x y x y
  rw [add_comm y x] at e1
  have e2 := z.hex₂ x x y
  have e3 := z.hex₁ x y (x + y)
  have e4 := z.hex₂ y x y
  grind

theorem c00 (z : AbelianThreeCocycle A B) : z.c 0 0 = 0 := by
  have e1 := z.cocycle 0 0 0 0
  have e2 := z.hex₁ 0 0 0
  simp only [add_zero] at e1 e2
  grind

theorem negq (z : AbelianThreeCocycle A B) (x : A) : z.c (-x) (-x) = z.c x x := by
  have e1 := cross z x (-x)
  have e2 := biadd z x (-x) x
  have e3 := biadd z 0 0 x
  rw [add_neg_cancel] at e1 e2
  rw [add_zero] at e3
  have e4 := c00 z
  grind

/-- The trace quadratic map of an abelian 3-cocycle. -/
def trQ (z : AbelianThreeCocycle A B) : QuadMap A B where
  toFun x := z.c x x
  map_neg' x := negq z x
  cross_add_left' x y w := by
    have e1 := cross z (x + y) w
    have e3 := cross z x w
    have e4 := cross z y w
    have e5 := biadd z x y w
    grind

/-- The trace on cocycles. -/
def trHom : AbelianThreeCocycle A B →+ QuadMap A B where
  toFun := trQ
  map_zero' := qext (fun _ => rfl)
  map_add' _ _ := qext (fun _ => rfl)

/-- The trace on abelian 3-cohomology. -/
def tr : AbelianH3 A B →+ QuadMap A B :=
  QuotientAddGroup.lift (AbelianThreeCoboundary A B) trHom (by
    rintro g ⟨f, rfl⟩
    exact AddMonoidHom.mem_ker.mpr (qext fun x => sub_self (f x x)))

end Gen

section Free

variable {I B : Type*} [AddCommGroup B] (q : QuadMap (FreeAbelianGroup I) B)

/-- The cross-effect. -/
def bq (x y : FreeAbelianGroup I) : B := q.toFun (x + y) - q.toFun x - q.toFun y

theorem q0 : q.toFun 0 = 0 := by
  have e := q.cross_add_left' 0 0 0
  simp only [add_zero] at e
  grind

theorem bq_add_left (x y w : FreeAbelianGroup I) : bq q (x + y) w = bq q x w + bq q y w := by
  unfold bq
  have := q.cross_add_left' x y w
  grind

theorem bq_symm (x y : FreeAbelianGroup I) : bq q x y = bq q y x := by
  unfold bq
  rw [add_comm x y]
  exact sub_right_comm _ _ _

theorem bq_add_right (x y w : FreeAbelianGroup I) : bq q x (y + w) = bq q x y + bq q x w := by
  rw [bq_symm q x (y + w), bq_add_left, bq_symm q y x, bq_symm q w x]

/-- The cross-effect as a biadditive map. -/
def bqHom : FreeAbelianGroup I →+ FreeAbelianGroup I →+ B :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => bq q x y) (fun y w => bq_add_right q x y w))
    (fun x y => AddMonoidHom.ext (fun w => bq_add_left q x y w))

theorem bq_self (x : FreeAbelianGroup I) : bq q x x = q.toFun x + q.toFun x := by
  have e1 := bq_add_left q x (-x) x
  rw [add_neg_cancel] at e1
  have e0 : bq q 0 x = 0 := by
    unfold bq
    rw [zero_add, q0 q, sub_zero, sub_self]
  have e2 : bq q (-x) x = q.toFun 0 - q.toFun x - q.toFun x := by
    unfold bq
    rw [neg_add_cancel, q.map_neg']
  rw [q0 q] at e2
  grind

/-- A symmetric choice of one element of a pair. -/
noncomputable def pick (i j : I) : I :=
  @Classical.epsilon I ⟨i⟩ (fun k => k ∈ ({i, j} : Set I))

theorem pick_comm (i j : I) : pick i j = pick j i := by
  unfold pick
  rw [Set.pair_comm]

theorem pick_mem (i j : I) : pick i j = i ∨ pick i j = j := by
  have h := @Classical.epsilon_spec I (fun k => k ∈ ({i, j} : Set I)) ⟨i, Set.mem_insert i _⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr h

open Classical in
/-- The upper-triangular coefficient matrix. -/
noncomputable def M (i j : I) : B :=
  if i = j then q.toFun (FreeAbelianGroup.of i)
  else if pick i j = i then bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) else 0

/-- The biadditive cochain. -/
noncomputable def cHom : FreeAbelianGroup I →+ FreeAbelianGroup I →+ B :=
  FreeAbelianGroup.lift (fun i => FreeAbelianGroup.lift (fun j => M q i j))

theorem c_of (i j : I) : cHom q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) = M q i j := by
  unfold cHom
  rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]

theorem M_sum (i j : I) :
    M q i j + M q j i = bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) := by
  unfold M
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, bq_self]
  · rw [if_neg h, if_neg (Ne.symm h)]
    rcases pick_mem i j with hp | hp
    · have hp' : pick j i ≠ j := by
        rw [pick_comm, hp]
        exact h
      rw [if_pos hp, if_neg hp', add_zero]
    · have hp1 : pick i j ≠ i := by
        rw [hp]
        exact Ne.symm h
      have hp' : pick j i = j := by
        rw [pick_comm]
        exact hp
      rw [if_neg hp1, if_pos hp', zero_add, bq_symm]

theorem key (x y : FreeAbelianGroup I) : cHom q x y + cHom q y x = bq q x y := by
  have H : ∀ i, cHom q (FreeAbelianGroup.of i) + (cHom q).flip (FreeAbelianGroup.of i) =
      bqHom q (FreeAbelianGroup.of i) := fun i =>
    FreeAbelianGroup.lift_ext _ _ (fun j => by
      show cHom q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j) +
        cHom q (FreeAbelianGroup.of j) (FreeAbelianGroup.of i) =
          bq q (FreeAbelianGroup.of i) (FreeAbelianGroup.of j)
      rw [c_of, c_of]
      exact M_sum q i j)
  have H2 : cHom q + (cHom q).flip = bqHom q :=
    FreeAbelianGroup.lift_ext _ _ (fun i => H i)
  exact DFunLike.congr_fun (DFunLike.congr_fun H2 x) y

theorem diag (x : FreeAbelianGroup I) : cHom q x x = q.toFun x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero, q0 q]
  | of i =>
    rw [c_of]
    unfold M
    rw [if_pos rfl]
  | neg i ih =>
    simp only [map_neg, AddMonoidHom.neg_apply, neg_neg]
    rw [q.map_neg']
    exact ih
  | add a b ha hb =>
    simp only [map_add, AddMonoidHom.add_apply]
    have := key q a b
    unfold bq at this
    grind

/-- The abelian 3-cocycle with trivial associator realizing `q`. -/
noncomputable def zc : AbelianThreeCocycle (FreeAbelianGroup I) B where
  h _ _ _ := 0
  c x y := cHom q x y
  cocycle _ _ _ _ := by simp
  hex₁ x y z := by
    rw [map_add, AddMonoidHom.add_apply]
    grind
  hex₂ x y z := by
    rw [map_add]
    grind

end Free

end D248EM

theorem OMA.solution : type_of% @OMA.S_mo_443122.main := by
  refine ⟨fun A B _ _ => ⟨D248EM.gammaEquiv, fun _ _ => rfl⟩,
    fun A B _ _ => ⟨D248EM.tr, fun _ _ => rfl, fun z x y => D248EM.cross z x y⟩,
    fun I B _ q => ⟨D248EM.zc q, D248EM.diag q⟩⟩
