import OMAStatements.S_arxiv_2407_02734
import Mathlib

/-! Own proof. Part 1 unfolds the braid actions on triples and uses the quandle axioms
(right invertibility for the inverse generators, right self-distributivity for the braid
relation); the virtual and mixed moves hold by definition. Parts 2 and 3 are finite
checks over the explicit three-element and six-element carriers. -/

namespace OMA.P_arxiv_2407_02734
open OMA.S_arxiv_2407_02734

theorem part1 {Q : Type} (op inv : Q → Q → Q) (hq : IsQuandle op inv) :
    (∀ t, sigma1Inv inv (sigma1 op t) = t) ∧
      (∀ t, sigma1 op (sigma1Inv inv t) = t) ∧
      (∀ t, sigma2Inv inv (sigma2 op t) = t) ∧
      (∀ t, sigma2 op (sigma2Inv inv t) = t) ∧
      (∀ t, sigma1 op (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (sigma2 op t))) ∧
      (∀ t : Q × Q × Q, virt1 (virt1 t) = t) ∧
      (∀ t : Q × Q × Q, virt2 (virt2 t) = t) ∧
      (∀ t : Q × Q × Q, virt1 (virt2 (virt1 t)) = virt2 (virt1 (virt2 t))) ∧
      (∀ t, virt1 (virt2 (sigma1 op t)) = sigma2 op (virt1 (virt2 t))) ∧
      (∀ t, virt2 (virt1 (sigma2 op t)) = sigma1 op (virt2 (virt1 t))) ∧
      (∀ t, virt1 (sigma2 op (sigma1 op t)) = sigma2 op (sigma1 op (virt2 t))) := by
  obtain ⟨_, h2, h3, h4⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩
    show (a, inv (op b a) a, c) = (a, b, c)
    rw [h2]
  · rintro ⟨a, b, c⟩
    show (op (inv a b) b, b, c) = (a, b, c)
    rw [h3]
  · rintro ⟨a, b, c⟩
    show (a, b, inv (op c b) b) = (a, b, c)
    rw [h2]
  · rintro ⟨a, b, c⟩
    show (a, op (inv b c) c, c) = (a, b, c)
    rw [h3]
  · rintro ⟨a, b, c⟩
    show (op (op c a) (op b a), op b a, a) = (op (op c b) a, op b a, a)
    rw [h4 c b a]
  · rintro ⟨a, b, c⟩
    rfl
  · rintro ⟨a, b, c⟩
    rfl
  · rintro ⟨a, b, c⟩
    rfl
  · rintro ⟨a, b, c⟩
    rfl
  · rintro ⟨a, b, c⟩
    rfl
  · rintro ⟨a, b, c⟩
    rfl

theorem part2 :
    IsQuandle dihedral3 dihedral3 ∧
      sigma1 dihedral3 (sigma2 dihedral3 (virt1 (.z0, .z1, .z2))) ≠
        virt2 (sigma1 dihedral3 (sigma2 dihedral3 (.z0, .z1, .z2))) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    cases x <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y z
    cases x <;> cases y <;> cases z <;> rfl
  · decide

theorem part3 :
    IsQuandle conjS3 conjInvS3 ∧
      (∀ t, prod3 (sigma1 conjS3 t) = prod3 t) ∧
      (∀ t, prod3 (sigma2 conjS3 t) = prod3 t) ∧
      prod3 (virt1 (.r, .s, .e)) ≠ prod3 (.r, .s, .e) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    cases x <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y z
    cases x <;> cases y <;> cases z <;> rfl
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> rfl
  · decide

end OMA.P_arxiv_2407_02734

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02734.main :=
  ⟨fun op inv hq => OMA.P_arxiv_2407_02734.part1 op inv hq, OMA.P_arxiv_2407_02734.part2,
    OMA.P_arxiv_2407_02734.part3⟩
