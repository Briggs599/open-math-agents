import OMAStatements.S_mo_420403
import Mathlib

/-! Own proof of mo-420403 (lane D188).
Everything reduces to two facts about an injective central homomorphism `ι`:
`(ι a * x) * (ι b * y) = ι (a + b) * (x * y)` and `ι a * x = ι b * x → a = b`.
Associativity of `g i j * g j k * g k l` gives the cocycle identity; in the gluing statements
the sign of the coboundary is irrelevant because `Z` is `2`-torsion. -/

namespace OMA.S_mo_420403.Proof

open OMA.S_mo_420403

section Central

variable {Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}

theorem mul4 (hι : IsCentralKernel ι) (a b : Z) (x y : G) :
    (ι a * x) * (ι b * y) = ι (a + b) * (x * y) := by
  rw [hι.1 a b]
  have hc := hι.2.2 b x
  calc (ι a * x) * (ι b * y) = ι a * ((x * ι b) * y) := by simp only [mul_assoc]
    _ = ι a * ((ι b * x) * y) := by rw [hc]
    _ = (ι a * ι b) * (x * y) := by simp only [mul_assoc]

theorem mulL (hι : IsCentralKernel ι) (a b : Z) (x : G) :
    ι a * (ι b * x) = ι (a + b) * x := by
  rw [hι.1 a b, mul_assoc]

theorem cancelι (hι : IsCentralKernel ι) {a b : Z} {x : G} (h : ι a * x = ι b * x) : a = b :=
  hι.2.1 a b (mul_right_cancel h)

theorem cocycle {I : Type} {g : I → I → G} {α : I → I → I → Z} (hι : IsCentralKernel ι)
    (hg : HasLiftingObstruction ι g α) (i j k l : I) : cechDiff2 α i j k l = 0 := by
  have e1 : g i j * g j k * g k l = ι (α i j k + α i k l) * g i l := by
    rw [hg i j k, mul_assoc, hg i k l, mulL hι]
  have e2 : g i j * g j k * g k l = ι (α j k l + α i j l) * g i l := by
    rw [mul_assoc, hg j k l, ← mul_assoc, ← hι.2.2 (α j k l) (g i j), mul_assoc, hg i j l,
      mulL hι]
  have e := cancelι hι (e1.symm.trans e2)
  show α j k l - α i k l + α i j l - α i j k = 0
  have e3 : α j k l - α i k l + α i j l - α i j k =
      (α j k l + α i j l) - (α i j k + α i k l) := by abel
  rw [e3, ← e, sub_self]

end Central

theorem d2d1 {I Z : Type} [AddCommGroup Z] (c : I → I → Z) (i j k l : I) :
    cechDiff2 (cechDiff1 c) i j k l = 0 := by
  simp only [cechDiff1, cechDiff2]
  abel

theorem neg_self_of {Z : Type} [AddCommGroup Z] (h2 : ∀ z : Z, z + z = 0) (z : Z) : -z = z := by
  calc -z = -z + (z + z) := by rw [h2 z, add_zero]
    _ = z := by abel

theorem main_proof :
    ∀ {I Z G₁ G₂ : Type} [AddCommGroup Z] [Group G₁] [Group G₂]
      (ι₁ : Z → G₁) (ι₂ : Z → G₂)
      (g : I → I → G₁) (h : I → I → G₂)
      (α β : I → I → I → Z),
    IsCentralKernel ι₁ →
    IsCentralKernel ι₂ →
    HasLiftingObstruction ι₁ g α →
    HasLiftingObstruction ι₂ h β →
    ((∀ i j k l : I, cechDiff2 α i j k l = 0) ∧
     (∀ i j k l : I, cechDiff2 β i j k l = 0) ∧
     (∀ c : I → I → Z, ∀ i j k l : I, cechDiff2 (cechDiff1 c) i j k l = 0)) ∧
    (∀ c : I → I → Z,
      HasLiftingObstruction ι₁ (fun i j => ι₁ (c i j) * g i j)
        (fun i j k => α i j k + cechDiff1 c i j k) ∧
      IsCechCohomologous (fun i j k => α i j k + cechDiff1 c i j k) α) ∧
    (IsCechCohomologous α α ∧
     (IsCechCohomologous α β → IsCechCohomologous β α) ∧
     (∀ γ : I → I → I → Z,
       IsCechCohomologous α β → IsCechCohomologous β γ → IsCechCohomologous α γ)) ∧
    ((∀ z : Z, z + z = 0) →
      ((∃ ε : I → I → Z, GluesModDiag ι₁ ι₂ g h ε) ↔ IsCechCohomologous α β)) ∧
    ((∀ z : Z, z + z = 0) →
      ((∃ ε : I → I → Z, ∀ i j k : I,
          (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) = ι₁ (ε i k) * g i k) ↔
       IsCechCohomologous α (fun _ _ _ => 0))) := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β hι₁ hι₂ hg hh
  refine ⟨⟨cocycle hι₁ hg, cocycle hι₂ hh, fun c => d2d1 c⟩, fun c => ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j k
    show (ι₁ (c i j) * g i j) * (ι₁ (c j k) * g j k) =
      ι₁ (α i j k + cechDiff1 c i j k) * (ι₁ (c i k) * g i k)
    rw [mul4 hι₁, hg i j k, mulL hι₁, mulL hι₁]
    have e : c i j + c j k + α i j k = α i j k + cechDiff1 c i j k + c i k := by
      simp only [cechDiff1]
      abel
    rw [e]
  · refine ⟨c, fun i j k => ?_⟩
    show α i j k + cechDiff1 c i j k - α i j k = cechDiff1 c i j k
    abel
  · refine ⟨fun _ _ => 0, fun i j k => ?_⟩
    simp [cechDiff1]
  · rintro ⟨c, hc⟩
    refine ⟨fun i j => -c i j, fun i j k => ?_⟩
    have e := hc i j k
    simp only [cechDiff1] at e ⊢
    have e' : β i j k - α i j k = -(α i j k - β i j k) := by abel
    rw [e', e]
    abel
  · rintro γ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    refine ⟨fun i j => c₁ i j + c₂ i j, fun i j k => ?_⟩
    have e : α i j k - γ i j k = (α i j k - β i j k) + (β i j k - γ i j k) := by abel
    rw [e, h₁, h₂]
    simp only [cechDiff1]
    abel
  · intro h2
    have hneg := neg_self_of h2
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      obtain ⟨d, hd1, hd2⟩ := hε i j k
      have hdβ : d = β i j k := cancelι hι₂ (hd2.symm.trans (hh i j k))
      rw [mul4 hι₁, hg i j k, mulL hι₁, mulL hι₁] at hd1
      have e := cancelι hι₁ hd1
      calc α i j k - β i j k
          = (ε i j + ε j k + α i j k) - (β i j k + ε i k) - (ε i j + ε j k) + ε i k := by abel
        _ = -(ε j k - ε i k + ε i j) := by rw [e, hdβ]; abel
        _ = cechDiff1 ε i j k := hneg _
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i j k => ⟨β i j k, ?_, hh i j k⟩⟩
      rw [mul4 hι₁, hg i j k, mulL hι₁, mulL hι₁]
      have hα : α i j k = cechDiff1 c i j k + β i j k := by
        rw [← hc i j k]
        abel
      have e : c i j + c j k + α i j k = β i j k + c i k := by
        rw [hα]
        simp only [cechDiff1]
        calc c i j + c j k + (c j k - c i k + c i j + β i j k)
            = (c i j + c i j) + (c j k + c j k) + -c i k + β i j k := by abel
          _ = β i j k + c i k := by rw [h2 (c i j), h2 (c j k), hneg (c i k)]; abel
      rw [e]
  · intro h2
    have hneg := neg_self_of h2
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      have he := hε i j k
      rw [mul4 hι₁, hg i j k, mulL hι₁] at he
      have e := cancelι hι₁ he
      show α i j k - 0 = cechDiff1 ε i j k
      calc α i j k - 0 = (ε i j + ε j k + α i j k) - (ε i j + ε j k) := by abel
        _ = -(ε j k - ε i k + ε i j) := by rw [e]; abel
        _ = cechDiff1 ε i j k := hneg _
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i j k => ?_⟩
      rw [mul4 hι₁, hg i j k, mulL hι₁]
      have hcc : α i j k - 0 = cechDiff1 c i j k := hc i j k
      rw [sub_zero] at hcc
      have e : c i j + c j k + α i j k = c i k := by
        rw [hcc]
        simp only [cechDiff1]
        calc c i j + c j k + (c j k - c i k + c i j)
            = (c i j + c i j) + (c j k + c j k) + -c i k := by abel
          _ = c i k := by rw [h2 (c i j), h2 (c j k), hneg (c i k)]; abel
      rw [e]

end OMA.S_mo_420403.Proof

theorem OMA.solution : type_of% @OMA.S_mo_420403.main :=
  OMA.S_mo_420403.Proof.main_proof
