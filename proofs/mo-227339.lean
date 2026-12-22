import OMAStatements.S_mo_227339
import Mathlib

/-!
# Proof of mo-227339

Twisting only changes the Galois action, by the sign `χ(g)`. Functoriality, `M^1 = M` hold by
definition. For `(M^{χ₁})^{χ₂} = M^{χ₁χ₂}` (and hence `(M^χ)^χ = M^1 = M`) the actions agree by
cases on `χ₁(g), χ₂(g)` using `-(-x) = x`; the morphism `u` has the same underlying map. On
`ker χ` the twisted action is the original one, and on 2-torsion `-y = y`.
-/

namespace OMA.mo_227339_proof

open OMA.S_mo_227339

theorem tw_eq {G : GaloisGroup} (X : GaloisAbModule G) (χ₁ χ₂ ψ : QuadChar G)
    (h : ∀ g, xor (χ₁.val g) (χ₂.val g) = ψ.val g) :
    twistAbModule χ₂ (twistAbModule χ₁ X) = twistAbModule ψ X := by
  unfold twistAbModule
  congr 1
  funext g x
  have hg := h g
  cases h1 : χ₁.val g <;> cases h2 : χ₂.val g <;> rw [h1, h2] at hg <;> rw [← hg] <;>
    simp [h1, h2, X.neg_neg]

theorem hom_heq {G : GaloisGroup} {M M' N N' : GaloisAbModule G} (hM : M = M') (hN : N = N')
    (f : GaloisAbHom M N) (f' : GaloisAbHom M' N') (h : HEq f.toFun f'.toFun) : HEq f f' := by
  subst hM
  subst hN
  cases f
  cases f'
  cases h
  rfl

theorem tm_eq {G : GaloisGroup} (M : OneMotive G) (χ₁ χ₂ ψ : QuadChar G)
    (h : ∀ g, xor (χ₁.val g) (χ₂.val g) = ψ.val g) :
    twistOneMotive χ₂ (twistOneMotive χ₁ M) = twistOneMotive ψ M := by
  have hX := tw_eq M.X χ₁ χ₂ ψ h
  have hA := tw_eq M.A χ₁ χ₂ ψ h
  unfold twistOneMotive
  congr 1
  exact hom_heq hX hA _ _ HEq.rfl

theorem neg_of_two {G : GaloisGroup} (X : GaloisAbModule G) (a : X.Carrier)
    (h : X.add a a = X.zero) : X.neg a = a := by
  calc X.neg a = X.add X.zero (X.neg a) := (X.zero_add _).symm
    _ = X.add (X.add a a) (X.neg a) := by rw [h]
    _ = X.add a (X.add a (X.neg a)) := X.add_assoc _ _ _
    _ = X.add a X.zero := by rw [X.add_neg]
    _ = a := by rw [X.add_comm, X.zero_add]

theorem tors {G : GaloisGroup} (X : GaloisAbModule G) (χ : QuadChar G) (g : G.Carrier)
    (a : X.Carrier) (h : X.add a a = X.zero) : (twistAbModule χ X).act g a = X.act g a := by
  have h' : X.add (X.act g a) (X.act g a) = X.zero := by rw [← X.act_add, h, X.act_zero]
  simp only [twistAbModule]
  cases χ.val g
  · rfl
  · exact neg_of_two X _ h'

theorem ker_act {G : GaloisGroup} (X : GaloisAbModule G) (χ : QuadChar G) (g : G.Carrier)
    (hg : χ.val g = false) (a : X.Carrier) : (twistAbModule χ X).act g a = X.act g a := by
  simp only [twistAbModule]
  rw [hg]

end OMA.mo_227339_proof

theorem OMA.solution : type_of% @OMA.S_mo_227339.main := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro G χ₁ χ₂ M
    exact OMA.mo_227339_proof.tm_eq M χ₁ χ₂ _ (fun _ => rfl)
  · intro G χ M
    have h := OMA.mo_227339_proof.tm_eq M χ χ (OMA.S_mo_227339.QuadChar.triv G)
      (fun g => by cases χ.val g <;> rfl)
    exact h.trans rfl
  · intro G χ M g hg
    exact ⟨fun x => OMA.mo_227339_proof.ker_act M.X χ g hg x,
      fun a => OMA.mo_227339_proof.ker_act M.A χ g hg a⟩
  · intro G χ M g
    exact ⟨fun a h => OMA.mo_227339_proof.tors M.A χ g a h,
      fun x h => OMA.mo_227339_proof.tors M.X χ g x h⟩
