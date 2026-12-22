import OMAStatements.S_mo_260531

/-! Own proof of mo-260531 (lane D198). `Ad_v` is homotopic to the identity through
`Ad_{w1} ~ Ad_{w2 v} = Ad_v ∘ Ad_{w2}`; the stable inverse is `(β ⊗ 1) ≫ assoc ≫ (1 ⊗ θ)`, computed
with the corner relation and the triangle identity; the left-tensor form reduces to the right one
through the braiding; the converse uses unitor naturality; the model is the one-object category
with endomorphisms `Bool` under `xor`. -/

namespace OMA.S_mo_260531.Proof

open OMA.S_mo_260531

section Cat

variable {C : CStarHomotopyCat}

theorem hcl {A B D : C.Obj} (f : C.Hom A B) {g₁ g₂ : C.Hom B D} (h : C.Homotopy g₁ g₂) :
    C.Homotopy (C.comp f g₁) (C.comp f g₂) :=
  C.homotopy_comp (C.homotopy_refl f) h

theorem hcr {A B D : C.Obj} {f₁ f₂ : C.Hom A B} (h : C.Homotopy f₁ f₂) (g : C.Hom B D) :
    C.Homotopy (C.comp f₁ g) (C.comp f₂ g) :=
  C.homotopy_comp h (C.homotopy_refl g)

theorem hofEq {A B : C.Obj} {f g : C.Hom A B} (h : f = g) : C.Homotopy f g :=
  h ▸ C.homotopy_refl f

theorem tmCompId {X₁ X₂ X₃ : C.Obj} (f₁ : C.Hom X₁ X₂) (f₂ : C.Hom X₂ X₃) (Y : C.Obj) :
    C.tensorMap (C.comp f₁ f₂) (C.id Y) = C.comp (C.tensorMap f₁ (C.id Y)) (C.tensorMap f₂ (C.id Y)) := by
  have h := C.tensorMap_comp f₁ f₂ (C.id Y) (C.id Y)
  rw [C.id_comp] at h
  exact h

theorem tmIdComp {Y₁ Y₂ Y₃ : C.Obj} (X : C.Obj) (g₁ : C.Hom Y₁ Y₂) (g₂ : C.Hom Y₂ Y₃) :
    C.tensorMap (C.id X) (C.comp g₁ g₂) = C.comp (C.tensorMap (C.id X) g₁) (C.tensorMap (C.id X) g₂) := by
  have h := C.tensorMap_comp (C.id X) (C.id X) g₁ g₂
  rw [C.id_comp] at h
  exact h

/-- `f ⊗ g` as `(f ⊗ 1) ≫ (1 ⊗ g)` and as `(1 ⊗ g) ≫ (f ⊗ 1)`. -/
theorem tmSwap {X₁ X₂ Y₁ Y₂ : C.Obj} (f : C.Hom X₁ X₂) (g : C.Hom Y₁ Y₂) :
    C.comp (C.tensorMap f (C.id Y₁)) (C.tensorMap (C.id X₂) g) =
      C.comp (C.tensorMap (C.id X₁) g) (C.tensorMap f (C.id Y₂)) := by
  rw [← C.tensorMap_comp, ← C.tensorMap_comp, C.comp_id, C.id_comp, C.id_comp, C.comp_id]

theorem runitInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.runitInv Y) = C.comp (C.runitInv X) (C.tensorMap f (C.id C.unit)) := by
  calc C.comp f (C.runitInv Y)
      = C.comp (C.comp (C.runitInv X) (C.runit X)) (C.comp f (C.runitInv Y)) := by
        rw [C.inv_runit, C.id_comp]
    _ = C.comp (C.runitInv X) (C.comp (C.comp (C.runit X) f) (C.runitInv Y)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.runitInv X) (C.comp (C.tensorMap f (C.id C.unit))
          (C.comp (C.runit Y) (C.runitInv Y))) := by
        rw [← C.runit_nat, C.comp_assoc]
    _ = C.comp (C.runitInv X) (C.tensorMap f (C.id C.unit)) := by
        rw [C.runit_inv, C.comp_id]

theorem lunitInv_nat {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.lunitInv Y) = C.comp (C.lunitInv X) (C.tensorMap (C.id C.unit) f) := by
  calc C.comp f (C.lunitInv Y)
      = C.comp (C.comp (C.lunitInv X) (C.lunit X)) (C.comp f (C.lunitInv Y)) := by
        rw [C.inv_lunit, C.id_comp]
    _ = C.comp (C.lunitInv X) (C.comp (C.comp (C.lunit X) f) (C.lunitInv Y)) := by
        rw [C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.lunitInv X) (C.comp (C.tensorMap (C.id C.unit) f)
          (C.comp (C.lunit Y) (C.lunitInv Y))) := by
        rw [← C.lunit_nat, C.comp_assoc]
    _ = C.comp (C.lunitInv X) (C.tensorMap (C.id C.unit) f) := by
        rw [C.lunit_inv, C.comp_id]

/-- `lunit A = braid unit A ≫ runit A`. -/
theorem lunit_eq (A : C.Obj) : C.lunit A = C.comp (C.braid C.unit A) (C.runit A) := by
  calc C.lunit A = C.comp (C.comp (C.braid C.unit A) (C.braid A C.unit)) (C.lunit A) := by
        rw [C.braid_inv, C.id_comp]
    _ = C.comp (C.braid C.unit A) (C.runit A) := by
        rw [C.comp_assoc, C.lunit_braid]

/-- `lunitInv A ≫ braid unit A = runitInv A`. -/
theorem lunitInv_braid (A : C.Obj) :
    C.comp (C.lunitInv A) (C.braid C.unit A) = C.runitInv A := by
  calc C.comp (C.lunitInv A) (C.braid C.unit A)
      = C.comp (C.comp (C.lunitInv A) (C.braid C.unit A)) (C.comp (C.runit A) (C.runitInv A)) := by
        rw [C.runit_inv, C.comp_id]
    _ = C.comp (C.comp (C.lunitInv A) (C.comp (C.braid C.unit A) (C.runit A))) (C.runitInv A) := by
        rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
    _ = C.runitInv A := by
        rw [← lunit_eq, C.inv_lunit, C.id_comp]

end Cat

/-! ### Part 1: every `Ad_v` is homotopic to the identity -/

theorem ad_htpy_id (C : CStarHomotopyCat) (S : CompactStabilization C) (v : S.isom.Carrier) :
    C.Homotopy (S.ad v) (C.id S.K) := by
  have h1 : C.Homotopy (S.ad S.isom.w1) (S.ad (S.isom.mul S.isom.w2 v)) :=
    S.ad_homotopy_of_orth _ _ (S.isom.orth_mul_right _ _ _ S.isom.w1_orth_w2)
  rw [S.ad_mul] at h1
  have h2 : C.Homotopy (S.ad S.isom.w2) (C.id S.K) :=
    C.homotopy_trans (C.homotopy_symm (S.ad_homotopy_of_orth _ _ S.isom.w1_orth_w2))
      S.ad_w1_homotopy_id
  have h3 : C.Homotopy (C.comp (S.ad v) (S.ad S.isom.w2)) (S.ad v) := by
    have h := hcl (S.ad v) h2
    rw [C.comp_id] at h
    exact h
  exact C.homotopy_trans (C.homotopy_symm h3)
    (C.homotopy_trans (C.homotopy_symm h1) S.ad_w1_homotopy_id)

/-! ### Part 2: the right-tensor criterion -/

section Crit

variable {C : CStarHomotopyCat} {S : CompactStabilization C} {KH : C.Obj}
  (E : CornerEmbeddingData C S KH)

theorem phi_theta :
    C.comp (C.tensorMap E.phi (C.id S.K)) E.theta = C.comp (C.lunit S.K) (S.ad E.cornerIsom) := by
  calc C.comp (C.tensorMap E.phi (C.id S.K)) E.theta
      = C.comp (C.comp (C.lunit S.K) (C.lunitInv S.K))
          (C.comp (C.tensorMap E.phi (C.id S.K)) E.theta) := by
        rw [C.lunit_inv, C.id_comp]
    _ = C.comp (C.lunit S.K) (S.ad E.cornerIsom) := by
        rw [C.comp_assoc, E.corner_eq_ad]

/-- The key computation `((ρ⁻¹ ≫ (1 ⊗ φ)) ⊗ 1) ≫ α ≫ (1 ⊗ θ) = 1 ⊗ Ad_v`. -/
theorem keyEq (X : C.Obj) :
    C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
      (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta)) =
    C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
  calc C.comp (C.tensorMap (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi)) (C.id S.K))
        (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta))
      = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K))
            (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta))) := by
        rw [tmCompId, C.comp_assoc]
    _ = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.comp (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K))
            (C.assoc X KH S.K)) (C.tensorMap (C.id X) E.theta)) := by
        rw [← C.comp_assoc (C.tensorMap (C.tensorMap (C.id X) E.phi) (C.id S.K))]
    _ = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.comp (C.assoc X C.unit S.K)
            (C.tensorMap (C.id X) (C.tensorMap E.phi (C.id S.K)))) (C.tensorMap (C.id X) E.theta)) := by
        rw [C.assoc_nat]
    _ = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.assoc X C.unit S.K)
            (C.tensorMap (C.id X) (C.comp (C.tensorMap E.phi (C.id S.K)) E.theta))) := by
        rw [C.comp_assoc (C.assoc X C.unit S.K), ← tmIdComp]
    _ = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.assoc X C.unit S.K)
            (C.comp (C.tensorMap (C.id X) (C.lunit S.K)) (C.tensorMap (C.id X) (S.ad E.cornerIsom)))) := by
        rw [phi_theta, tmIdComp]
    _ = C.comp (C.tensorMap (C.runitInv X) (C.id S.K))
          (C.comp (C.tensorMap (C.runit X) (C.id S.K)) (C.tensorMap (C.id X) (S.ad E.cornerIsom))) := by
        rw [← C.comp_assoc (C.assoc X C.unit S.K), C.triangle]
    _ = C.tensorMap (C.id X) (S.ad E.cornerIsom) := by
        rw [← C.comp_assoc, ← tmCompId, C.inv_runit, C.tensorMap_id, C.id_comp]

theorem keyHtpy {X : C.Obj} (f : C.Hom X (C.tensor X KH))
    (hf : C.Homotopy f (C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi))) :
    C.Homotopy (C.comp (C.tensorMap f (C.id S.K))
      (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta))) (C.id (C.tensor X S.K)) := by
  have h1 := hcr (C.tensorMap_homotopy hf (C.homotopy_refl (C.id S.K)))
    (C.comp (C.assoc X KH S.K) (C.tensorMap (C.id X) E.theta))
  rw [keyEq] at h1
  have h2 : C.Homotopy (C.tensorMap (C.id X) (S.ad E.cornerIsom)) (C.id (C.tensor X S.K)) := by
    have h := C.tensorMap_homotopy (C.homotopy_refl (C.id X)) (ad_htpy_id C S E.cornerIsom)
    rw [C.tensorMap_id] at h
    exact h
  exact C.homotopy_trans h1 h2

theorem rightCrit {A B : C.Obj} (α : C.Hom A B) (β : C.Hom B (C.tensor A KH))
    (h₁ : C.Homotopy (C.comp α β) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)))
    (h₂ : C.Homotopy (C.comp β (C.tensorMap α (C.id KH)))
      (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi))) :
    IsStableHomotopyEquiv C S.K α := by
  refine ⟨C.comp (C.tensorMap β (C.id S.K))
    (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)), ?_, ?_⟩
  · have e : C.comp (C.tensorMap α (C.id S.K)) (C.comp (C.tensorMap β (C.id S.K))
        (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta))) =
        C.comp (C.tensorMap (C.comp α β) (C.id S.K))
          (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta)) := by
      rw [← C.comp_assoc, ← tmCompId]
    rw [e]
    exact keyHtpy E _ h₁
  · have sw : C.comp (C.tensorMap (C.id A) E.theta) (C.tensorMap α (C.id S.K)) =
        C.comp (C.tensorMap α (C.tensorMap (C.id KH) (C.id S.K))) (C.tensorMap (C.id B) E.theta) := by
      rw [C.tensorMap_id, tmSwap]
    have e : C.comp (C.comp (C.tensorMap β (C.id S.K))
        (C.comp (C.assoc A KH S.K) (C.tensorMap (C.id A) E.theta))) (C.tensorMap α (C.id S.K)) =
        C.comp (C.tensorMap (C.comp β (C.tensorMap α (C.id KH))) (C.id S.K))
          (C.comp (C.assoc B KH S.K) (C.tensorMap (C.id B) E.theta)) := by
      rw [C.comp_assoc, C.comp_assoc, sw, ← C.comp_assoc (C.assoc A KH S.K), ← C.assoc_nat,
        C.comp_assoc, ← C.comp_assoc (C.tensorMap β (C.id S.K)), ← tmCompId]
    rw [e]
    exact keyHtpy E _ h₂

theorem braidCorner (X : C.Obj) :
    C.comp (C.comp (C.lunitInv X) (C.tensorMap E.phi (C.id X))) (C.braid KH X) =
      C.comp (C.runitInv X) (C.tensorMap (C.id X) E.phi) := by
  rw [C.comp_assoc, C.braid_nat, ← C.comp_assoc, lunitInv_braid]

theorem leftCrit {A B : C.Obj} (α : C.Hom A B) (β : C.Hom B (C.tensor KH A))
    (h₁ : C.Homotopy (C.comp α β) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))))
    (h₂ : C.Homotopy (C.comp β (C.tensorMap (C.id KH) α))
      (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B)))) :
    IsStableHomotopyEquiv C S.K α := by
  refine rightCrit E α (C.comp β (C.braid KH A)) ?_ ?_
  · have h := hcr h₁ (C.braid KH A)
    rw [braidCorner, C.comp_assoc] at h
    exact h
  · have e : C.comp (C.comp β (C.braid KH A)) (C.tensorMap α (C.id KH)) =
        C.comp (C.comp β (C.tensorMap (C.id KH) α)) (C.braid KH B) := by
      rw [C.comp_assoc, ← C.braid_nat, C.comp_assoc]
    rw [e]
    have h := hcr h₂ (C.braid KH B)
    rw [braidCorner] at h
    exact h

end Crit

/-! ### Part 4: the converse when `K(H) = K` -/

section Conv

variable {C : CStarHomotopyCat} {S : CompactStabilization C} (E : CornerEmbeddingData C S S.K)

theorem rightConv {A B : C.Obj} (α : C.Hom A B) (hα : IsStableHomotopyEquiv C S.K α) :
    ∃ β : C.Hom B (C.tensor A S.K),
      C.Homotopy (C.comp α β) (C.comp (C.runitInv A) (C.tensorMap (C.id A) E.phi)) ∧
      C.Homotopy (C.comp β (C.tensorMap α (C.id S.K)))
        (C.comp (C.runitInv B) (C.tensorMap (C.id B) E.phi)) := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := hα
  refine ⟨C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) γ), ?_, ?_⟩
  · have e : C.comp α (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) γ)) =
        C.comp (C.runitInv A) (C.comp (C.tensorMap (C.id A) E.phi)
          (C.comp (C.tensorMap α (C.id S.K)) γ)) := by
      rw [← C.comp_assoc, runitInv_nat, C.comp_assoc, ← C.comp_assoc (C.tensorMap α (C.id C.unit)),
        tmSwap, C.comp_assoc]
    rw [e]
    have h := hcl (C.runitInv A) (hcl (C.tensorMap (C.id A) E.phi) hγ₁)
    rw [C.comp_id] at h
    exact h
  · have e : C.comp (C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi) γ))
        (C.tensorMap α (C.id S.K)) =
        C.comp (C.runitInv B) (C.comp (C.tensorMap (C.id B) E.phi)
          (C.comp γ (C.tensorMap α (C.id S.K)))) := by
      rw [C.comp_assoc, C.comp_assoc]
    rw [e]
    have h := hcl (C.runitInv B) (hcl (C.tensorMap (C.id B) E.phi) hγ₂)
    rw [C.comp_id] at h
    exact h

theorem leftConv {A B : C.Obj} (α : C.Hom A B) (hα : IsStableHomotopyEquiv C S.K α) :
    ∃ β : C.Hom B (C.tensor S.K A),
      C.Homotopy (C.comp α β) (C.comp (C.lunitInv A) (C.tensorMap E.phi (C.id A))) ∧
      C.Homotopy (C.comp β (C.tensorMap (C.id S.K) α))
        (C.comp (C.lunitInv B) (C.tensorMap E.phi (C.id B))) := by
  obtain ⟨γ, hγ₁, hγ₂⟩ := hα
  refine ⟨C.comp (C.lunitInv B) (C.comp (C.tensorMap E.phi (C.id B))
    (C.comp (C.braid S.K B) (C.comp γ (C.braid A S.K)))), ?_, ?_⟩
  · have e : C.comp α (C.comp (C.lunitInv B) (C.comp (C.tensorMap E.phi (C.id B))
        (C.comp (C.braid S.K B) (C.comp γ (C.braid A S.K))))) =
        C.comp (C.lunitInv A) (C.comp (C.tensorMap E.phi (C.id A)) (C.comp (C.braid S.K A)
          (C.comp (C.comp (C.tensorMap α (C.id S.K)) γ) (C.braid A S.K)))) := by
      rw [← C.comp_assoc, lunitInv_nat, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap (C.id C.unit) α), ← tmSwap, C.comp_assoc,
        ← C.comp_assoc (C.tensorMap (C.id S.K) α), C.braid_nat, C.comp_assoc, C.comp_assoc]
    rw [e]
    have h := hcl (C.lunitInv A) (hcl (C.tensorMap E.phi (C.id A))
      (hcl (C.braid S.K A) (hcr hγ₁ (C.braid A S.K))))
    rw [C.id_comp, C.braid_inv, C.comp_id] at h
    exact h
  · have e : C.comp (C.comp (C.lunitInv B) (C.comp (C.tensorMap E.phi (C.id B))
        (C.comp (C.braid S.K B) (C.comp γ (C.braid A S.K))))) (C.tensorMap (C.id S.K) α) =
        C.comp (C.lunitInv B) (C.comp (C.tensorMap E.phi (C.id B)) (C.comp (C.braid S.K B)
          (C.comp (C.comp γ (C.tensorMap α (C.id S.K))) (C.braid B S.K)))) := by
      rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, ← C.braid_nat,
        ← C.comp_assoc γ]
    rw [e]
    have h := hcl (C.lunitInv B) (hcl (C.tensorMap E.phi (C.id B))
      (hcl (C.braid S.K B) (hcr hγ₂ (C.braid B S.K))))
    rw [C.id_comp, C.braid_inv, C.comp_id] at h
    exact h

end Conv

/-! ### Part 5: a concrete model and explicit bijections -/

/-- The one-object category with endomorphisms `ℤ/2` (`Bool`, `xor`) and homotopy `=`. -/
def boolCat : CStarHomotopyCat where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun f g => xor f g
  id_comp := fun f => by cases f <;> rfl
  comp_id := fun f => by cases f <;> rfl
  comp_assoc := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  Homotopy := fun f g => f = g
  homotopy_refl := fun _ => rfl
  homotopy_symm := fun h => h.symm
  homotopy_trans := fun h₁ h₂ => h₁.trans h₂
  homotopy_comp := fun h₁ h₂ => by rw [h₁, h₂]
  tensor := fun _ _ => ()
  unit := ()
  tensorMap := fun f g => xor f g
  tensorMap_id := fun _ _ => rfl
  tensorMap_comp := fun f₁ f₂ g₁ g₂ => by
    cases f₁ <;> cases f₂ <;> cases g₁ <;> cases g₂ <;> rfl
  tensorMap_homotopy := fun h₁ h₂ => by rw [h₁, h₂]
  assoc := fun _ _ _ => false
  assoc_nat := fun f g h => by cases f <;> cases g <;> cases h <;> rfl
  lunit := fun _ => false
  lunitInv := fun _ => false
  lunit_inv := fun _ => rfl
  inv_lunit := fun _ => rfl
  lunit_nat := fun f => by cases f <;> rfl
  runit := fun _ => false
  runitInv := fun _ => false
  runit_inv := fun _ => rfl
  inv_runit := fun _ => rfl
  runit_nat := fun f => by cases f <;> rfl
  triangle := fun _ _ => rfl
  braid := fun _ _ => false
  braid_inv := fun _ _ => rfl
  braid_nat := fun f g => by cases f <;> cases g <;> rfl
  lunit_braid := fun _ => rfl

def unitIsom : IsometryMonoid where
  Carrier := Unit
  one := ()
  mul := fun _ _ => ()
  Orthogonal := fun _ _ => True
  orth_mul_right := fun _ _ _ _ => trivial
  w1 := ()
  w2 := ()
  w1_orth_w2 := trivial

def boolStab : CompactStabilization boolCat where
  K := ()
  isom := unitIsom
  ad := fun _ => false
  ad_one := rfl
  ad_mul := fun _ _ => rfl
  ad_homotopy_of_orth := fun _ _ _ => rfl
  ad_w1_homotopy_id := rfl

def boolCorner : CornerEmbeddingData boolCat boolStab boolStab.K where
  phi := false
  theta := false
  thetaInv := false
  theta_inv := rfl
  inv_theta := rfl
  cornerIsom := ()
  corner_eq_ad := rfl

def evenInj : NatInj := ⟨fun n => 2 * n, fun m n h => by omega⟩
def oddInj : NatInj := ⟨fun n => 2 * n + 1, fun m n h => by omega⟩

/-- `Fin d × ℕ ≃ ℕ` via `(i, n) ↦ n * d + i`. -/
def finProdBij (d : Nat) (hd : 1 ≤ d) : TypeBij (Fin d × Nat) Nat where
  toFun := fun p => p.2 * d + p.1.val
  invFun := fun m => (⟨m % d, Nat.mod_lt m (by omega)⟩, m / d)
  left_inv := fun p => by
    obtain ⟨⟨i, hi⟩, n⟩ := p
    have h1 : (n * d + i) % d = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have h2 : (n * d + i) / d = n := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
    simp only [h1, h2]
  right_inv := fun m => by
    show m / d * d + m % d = m
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m d

/-- Triangular numbers. -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + s + 1

/-- The diagonal walk on `ℕ × ℕ`. -/
def nextP (p : Nat × Nat) : Nat × Nat :=
  match p with
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

def unpairD : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => nextP (unpairD m)

def pairD (p : Nat × Nat) : Nat := tri (p.1 + p.2) + p.2

theorem pairD_next (p : Nat × Nat) : pairD (nextP p) = pairD p + 1 := by
  obtain ⟨a, b⟩ := p
  cases a with
  | zero =>
    show tri (b + 1 + 0) + 0 = tri (0 + b) + b + 1
    rw [Nat.add_zero, Nat.add_zero, Nat.zero_add]
    rfl
  | succ a =>
    show tri (a + (b + 1)) + (b + 1) = tri (a + 1 + b) + b + 1
    rw [show a + (b + 1) = a + 1 + b by omega]
    omega

theorem pairD_unpair (m : Nat) : pairD (unpairD m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show pairD (nextP (unpairD m)) = m + 1
    rw [pairD_next, ih]

theorem tri_pos (s : Nat) : s ≤ tri s := by
  induction s with
  | zero => exact Nat.le_refl 0
  | succ s ih => show s + 1 ≤ tri s + s + 1; omega

theorem unpair_pairD : ∀ (n : Nat) (p : Nat × Nat), pairD p = n → unpairD n = p := by
  intro n
  induction n with
  | zero =>
    intro p hp
    obtain ⟨a, b⟩ := p
    have hb : b = 0 := by
      have : tri (a + b) + b = 0 := hp
      omega
    subst hb
    have ha : a = 0 := by
      have h0 : tri (a + 0) + 0 = 0 := hp
      have := tri_pos (a + 0)
      omega
    subst ha
    rfl
  | succ n ih =>
    intro p hp
    obtain ⟨a, b⟩ := p
    cases b with
    | zero =>
      cases a with
      | zero =>
        have h0 : tri (0 + 0) + 0 = n + 1 := hp
        have : tri 0 = 0 := rfl
        simp only [Nat.add_zero] at h0
        omega
      | succ a =>
        have hq : pairD (0, a) = n := by
          have h1 : tri (a + 1 + 0) + 0 = n + 1 := hp
          show tri (0 + a) + a = n
          rw [Nat.zero_add]
          have h2 : tri (a + 1) = tri a + a + 1 := rfl
          rw [Nat.add_zero, Nat.add_zero, h2] at h1
          omega
        show nextP (unpairD n) = (a + 1, 0)
        rw [ih (0, a) hq]
        rfl
    | succ b =>
      have hq : pairD (a + 1, b) = n := by
        have h1 : tri (a + (b + 1)) + (b + 1) = n + 1 := hp
        show tri (a + 1 + b) + b = n
        rw [show a + 1 + b = a + (b + 1) by omega]
        omega
      show nextP (unpairD n) = (a, b + 1)
      rw [ih (a + 1, b) hq]
      rfl

def natPairBij : TypeBij (Nat × Nat) Nat where
  toFun := pairD
  invFun := unpairD
  left_inv := fun p => unpair_pairD (pairD p) p rfl
  right_inv := pairD_unpair

end OMA.S_mo_260531.Proof

theorem OMA.solution : type_of% @OMA.S_mo_260531.main := by
  refine ⟨fun C S v => OMA.S_mo_260531.Proof.ad_htpy_id C S v, ?_, ?_, ?_, ?_⟩
  · intro C S KH E A B α hβ
    obtain ⟨β, h₁, h₂⟩ := hβ
    exact OMA.S_mo_260531.Proof.rightCrit E α β h₁ h₂
  · intro C S KH E A B α hβ
    obtain ⟨β, h₁, h₂⟩ := hβ
    exact OMA.S_mo_260531.Proof.leftCrit E α β h₁ h₂
  · intro C S E A B α
    refine ⟨⟨OMA.S_mo_260531.Proof.rightConv E α, ?_⟩,
      ⟨OMA.S_mo_260531.Proof.leftConv E α, ?_⟩⟩
    · intro hβ
      obtain ⟨β, h₁, h₂⟩ := hβ
      exact OMA.S_mo_260531.Proof.rightCrit E α β h₁ h₂
    · intro hβ
      obtain ⟨β, h₁, h₂⟩ := hβ
      exact OMA.S_mo_260531.Proof.leftCrit E α β h₁ h₂
  · refine ⟨⟨OMA.S_mo_260531.Proof.boolCat, OMA.S_mo_260531.Proof.boolStab,
      ⟨OMA.S_mo_260531.Proof.boolCorner⟩, (), (), false, true, fun h => Bool.noConfusion h⟩,
      ⟨OMA.S_mo_260531.Proof.evenInj, OMA.S_mo_260531.Proof.oddInj, fun m n => by
        show 2 * m ≠ 2 * n + 1
        omega⟩,
      fun d hd => ⟨OMA.S_mo_260531.Proof.finProdBij d hd⟩,
      ⟨OMA.S_mo_260531.Proof.natPairBij⟩⟩
