import OMAStatements.S_mo_337506

/-! Own proof of mo-337506 (lane D244). -/
namespace OMA.S_mo_337506
namespace P244

noncomputable section

universe u

/-- Uncurrying a homotopy of circle families. -/
def uncH {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Y]
    [LocallyCompactSpace S] {F₀ F₁ : C(X, C(S, Y))} (H : ContinuousMap.Homotopy F₀ F₁) :
    ContinuousMap.Homotopy F₀.uncurry F₁.uncurry where
  toContinuousMap := (H.toContinuousMap.uncurry).comp
    ⟨fun p : unitInterval × (X × S) => ((p.1, p.2.1), p.2.2), by fun_prop⟩
  map_zero_left x := by
    change H (0, x.1) x.2 = F₀ x.1 x.2
    rw [H.apply_zero]
  map_one_left x := by
    change H (1, x.1) x.2 = F₁ x.1 x.2
    rw [H.apply_one]

/-- Currying a homotopy of maps on a product. -/
def curH {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace Y]
    {G₀ G₁ : C(X × S, Y)} (H : ContinuousMap.Homotopy G₀ G₁) :
    ContinuousMap.Homotopy G₀.curry G₁.curry where
  toContinuousMap := (H.toContinuousMap.comp
    ⟨fun q : (unitInterval × X) × S => (q.1.1, (q.1.2, q.2)), by fun_prop⟩).curry
  map_zero_left x := by
    ext z
    change H (0, (x, z)) = G₀ (x, z)
    rw [H.apply_zero]
  map_one_left x := by
    ext z
    change H (1, (x, z)) = G₁ (x, z)
    rw [H.apply_one]

theorem uncurry_hom {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace Y] [LocallyCompactSpace S] {F₀ F₁ : C(X, C(S, Y))}
    (h : F₀.Homotopic F₁) : F₀.uncurry.Homotopic F₁.uncurry :=
  let ⟨H⟩ := h
  ⟨uncH H⟩

theorem curry_hom {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace Y] {G₀ G₁ : C(X × S, Y)}
    (h : G₀.Homotopic G₁) : G₀.curry.Homotopic G₁.curry :=
  let ⟨H⟩ := h
  ⟨curH H⟩

theorem hom_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : homotopyClass f = homotopyClass g) : f.Homotopic g :=
  (Equivalence.eqvGen_iff ContinuousMap.Homotopic.equivalence).mp (Quot.eqvGen_exact h)

theorem curry_uncurry' {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace Y] [LocallyCompactSpace S] (F : C(X, C(S, Y))) :
    F.uncurry.curry = F :=
  ContinuousMap.ext fun _ => ContinuousMap.ext fun _ => rfl

theorem uncurry_curry' {X S Y : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [TopologicalSpace Y] [LocallyCompactSpace S] (G : C(X × S, Y)) :
    G.curry.uncurry = G :=
  ContinuousMap.ext fun _ => rfl

theorem eval_curry {X : Type u} [TopologicalSpace X] (G : C(X × Circle, Fredholm)) :
    evaluateLoop.comp G.curry = G.comp (circleSlice X) :=
  ContinuousMap.ext fun _ => rfl

theorem eval_uncurry {X : Type u} [TopologicalSpace X] (F : C(X, FredholmLoops)) :
    F.uncurry.comp (circleSlice X) = evaluateLoop.comp F :=
  ContinuousMap.ext fun _ => rfl

/-- The index of the uncurried family, on homotopy classes. -/
def Phi (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : HomotopyClasses X FredholmLoops → KGroup (X × Circle) :=
  Quot.lift (fun F : C(X, FredholmLoops) => aj.index (X × Circle) (homotopyClass F.uncurry))
    (fun _ _ h => congrArg (aj.index (X × Circle)) (Quot.sound (uncurry_hom h)))

theorem Phi_mem (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (b : FredholmLoopClasses X) :
    PullsBack (circleSlice X) (Phi aj X b.val) (zeroClass X) := by
  obtain ⟨b, hb⟩ := b
  obtain ⟨F, rfl⟩ := Quot.exists_rep b
  change PullsBack (circleSlice X) (aj.index (X × Circle) (homotopyClass F.uncurry))
    (zeroClass X)
  rw [aj.index_pullback]
  have h1 : precompose (circleSlice X) (homotopyClass F.uncurry) =
      homotopyClass (ContinuousMap.const X identityOperator) := by
    change homotopyClass (F.uncurry.comp (circleSlice X)) = _
    rw [eval_uncurry]
    exact hb
  rw [h1, aj.index_identity]

def E (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : FredholmLoopClasses X → KOne X :=
  fun b => ⟨Phi aj X b.val, Phi_mem aj X b⟩

theorem E_inj (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Function.Injective (E aj X) := by
  rintro ⟨b, hb⟩ ⟨c, hc⟩ h
  apply Subtype.ext
  change b = c
  have h' : Phi aj X b = Phi aj X c := congrArg Subtype.val h
  obtain ⟨F, rfl⟩ := Quot.exists_rep b
  obtain ⟨G, rfl⟩ := Quot.exists_rep c
  have h2 : homotopyClass F.uncurry = homotopyClass G.uncurry :=
    (aj.index (X × Circle)).injective h'
  have h3 := curry_hom (hom_of_eq h2)
  rw [curry_uncurry', curry_uncurry'] at h3
  exact Quot.sound h3

theorem E_surj (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : Function.Surjective (E aj X) := by
  rintro ⟨B, hB⟩
  obtain ⟨c, rfl⟩ := (aj.index (X × Circle)).surjective B
  obtain ⟨G, rfl⟩ := Quot.exists_rep c
  have hB2 := hB
  rw [aj.index_pullback, ← aj.index_identity X] at hB2
  have h1 : homotopyClass (G.comp (circleSlice X)) =
      homotopyClass (ContinuousMap.const X identityOperator) :=
    (aj.index X).injective hB2
  have h2 : postcompose evaluateLoop (homotopyClass G.curry) =
      homotopyClass (ContinuousMap.const X identityOperator) := by
    change homotopyClass (evaluateLoop.comp G.curry) = _
    rw [eval_curry]
    exact h1
  refine ⟨⟨homotopyClass G.curry, h2⟩, ?_⟩
  apply Subtype.ext
  change aj.index (X × Circle) (homotopyClass G.curry.uncurry) =
    aj.index (X × Circle) (homotopyClass G)
  rw [uncurry_curry']

theorem mainP :
    ∀ (aj : AtiyahJanich.{u}) (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∃ e : FredholmLoopClasses X ≃ KOne X,
      ∀ (f : C(X, FredholmLoops))
        (hf : (evaluateLoop.comp f).Homotopic
          (ContinuousMap.const X identityOperator)),
        (e ⟨homotopyClass f, Quot.sound hf⟩).val =
          aj.index (X × Circle) (homotopyClass f.uncurry) := by
  intro aj X _ _ _
  exact ⟨Equiv.ofBijective (E aj X) ⟨E_inj aj X, E_surj aj X⟩, fun f hf => rfl⟩

end

end P244
end OMA.S_mo_337506

theorem OMA.solution : type_of% @OMA.S_mo_337506.main := @OMA.S_mo_337506.P244.mainP
