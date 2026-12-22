import OMAStatements.S_mo_56728
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_56728

namespace D219M56728

universe u

theorem zUpdEq {α : Type u} (ρ : Fin 3 → α) (v : Fin 3) (a : α) : Function.update ρ v a v = a := by
  rw [Function.update_apply, if_pos rfl]

theorem zUpdNe {α : Type u} (ρ : Fin 3 → α) {w v : Fin 3} (h : w ≠ v) (a : α) : Function.update ρ v a w = ρ w := by
  rw [Function.update_apply, if_neg h]

theorem zUpdComp {α β : Type u} (f : α → β) (σ : Fin 3 → α) (v : Fin 3) (a : α) :
    (fun i => f (Function.update σ v a i)) = Function.update (fun i => f (σ i)) v (f a) := by
  funext i
  rw [Function.update_apply, Function.update_apply]
  by_cases h : i = v
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem zTvNe : ∀ u v : Fin 3, thirdVar u v ≠ u ∧ thirdVar u v ≠ v := by decide

theorem zOvNe : ∀ u : Fin 3, u ≠ otherVar u := by decide

section G
variable {A : Type u} (R : A → A → Prop)

def zTailP : Nat → A → Prop
  | 0, a => ¬ R a a ∧ ∀ b, ¬ R a b
  | n + 1, a => ∃ b, ¬ R b b ∧ R a b ∧ zTailP n b

theorem zTailEval : ∀ (n : Nat) (u v : Fin 3) (ρ : Fin 3 → A), u ≠ v →
    (evalBin R ρ (tailFormula n u v) ↔ zTailP R n (ρ u)) := by
  intro n
  induction n with
  | zero =>
    intro u v ρ huv
    show (¬ R (ρ u) (ρ u) ∧ ¬ ∃ a, R (Function.update ρ v a u) (Function.update ρ v a v)) ↔
      (¬ R (ρ u) (ρ u) ∧ ∀ b, ¬ R (ρ u) b)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun b hb => h2 ⟨b, ?_⟩⟩
      rw [zUpdNe ρ huv, zUpdEq]; exact hb
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun ⟨b, hb⟩ => h2 b ?_⟩
      rw [zUpdNe ρ huv, zUpdEq] at hb; exact hb
  | succ n ih =>
    intro u v ρ huv
    show (∃ a, ¬ R (Function.update ρ v a v) (Function.update ρ v a v) ∧
        R (Function.update ρ v a u) (Function.update ρ v a v) ∧
        evalBin R (Function.update ρ v a) (tailFormula n v u)) ↔
      (∃ b, ¬ R b b ∧ R (ρ u) b ∧ zTailP R n b)
    constructor
    · rintro ⟨a, h1, h2, h3⟩
      rw [zUpdEq] at h1
      rw [zUpdNe ρ huv, zUpdEq] at h2
      rw [ih v u _ (Ne.symm huv), zUpdEq] at h3
      exact ⟨a, h1, h2, h3⟩
    · rintro ⟨a, h1, h2, h3⟩
      refine ⟨a, ?_, ?_, ?_⟩
      · rw [zUpdEq]; exact h1
      · rw [zUpdNe ρ huv, zUpdEq]; exact h2
      · rw [ih v u _ (Ne.symm huv), zUpdEq]; exact h3

theorem zEdgeEval (u v : Fin 3) (ρ : Fin 3 → A) :
    evalBin R ρ (edgeFormula u v) ↔ ∃ a, ¬ R a a ∧ R (ρ u) a ∧ R a (ρ v) := by
  obtain ⟨h1, h2⟩ := zTvNe u v
  show (∃ a, ¬ R (Function.update ρ (thirdVar u v) a (thirdVar u v)) (Function.update ρ (thirdVar u v) a (thirdVar u v)) ∧
      R (Function.update ρ (thirdVar u v) a u) (Function.update ρ (thirdVar u v) a (thirdVar u v)) ∧
      R (Function.update ρ (thirdVar u v) a (thirdVar u v)) (Function.update ρ (thirdVar u v) a v)) ↔ _
  constructor
  · rintro ⟨a, ha, hb, hc⟩
    rw [zUpdEq] at ha
    rw [zUpdNe ρ (Ne.symm h1), zUpdEq] at hb
    rw [zUpdNe ρ (Ne.symm h2), zUpdEq] at hc
    exact ⟨a, ha, hb, hc⟩
  · rintro ⟨a, ha, hb, hc⟩
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [zUpdEq]; exact ha
    · rw [zUpdNe ρ (Ne.symm h1), zUpdEq]; exact hb
    · rw [zUpdNe ρ (Ne.symm h2), zUpdEq]; exact hc

/-! backward model -/
def zDom := {a : A // R a a}
def zE (x y : zDom R) : Prop := ∃ a, ¬ R a a ∧ R x.1 a ∧ R a y.1
def zP (k : Nat) (x : zDom R) : Prop := zTailP R (k + 2) x.1

theorem zBack : ∀ (φ : FO3BinUn) (σ : Fin 3 → zDom R),
    evalBin R (fun i => (σ i).1) (transInner φ) ↔ evalBinUn (zE R) (zP R) σ φ := by
  intro φ
  induction φ with
  | rel u v => intro σ; exact zEdgeEval R u v _
  | un k u => intro σ; exact zTailEval R (k + 2) u (otherVar u) _ (zOvNe u)
  | not φ ih => intro σ; exact not_congr (ih σ)
  | and φ ψ ih1 ih2 => intro σ; exact and_congr (ih1 σ) (ih2 σ)
  | ex v φ ih =>
    intro σ
    show (∃ a, R (Function.update (fun i => (σ i).1) v a v) (Function.update (fun i => (σ i).1) v a v) ∧
        evalBin R (Function.update (fun i => (σ i).1) v a) (transInner φ)) ↔
      ∃ d : zDom R, evalBinUn (zE R) (zP R) (Function.update σ v d) φ
    constructor
    · rintro ⟨a, ha, h⟩
      rw [zUpdEq] at ha
      refine ⟨⟨a, ha⟩, (ih _).mp ?_⟩
      rw [zUpdComp (fun x : zDom R => x.1) σ v ⟨a, ha⟩]
      exact h
    · rintro ⟨d, h⟩
      refine ⟨d.1, ?_, ?_⟩
      · rw [zUpdEq]; exact d.2
      · have h' := (ih _).mpr h
        rw [zUpdComp (fun x : zDom R => x.1) σ v d] at h'
        exact h'

end G

/-! forward model -/
def zMaxK : FO3BinUn → Nat
  | .rel _ _ => 0
  | .un k _ => k
  | .not φ => zMaxK φ
  | .and φ ψ => max (zMaxK φ) (zMaxK ψ)
  | .ex _ φ => zMaxK φ

section F
variable {A : Type} (E : A → A → Prop) (P : Nat → A → Prop) (N : Nat)

inductive zVtx (A : Type) (N : Nat) : Type where
  | dom (a : A) : zVtx A N
  | wit (a : A) : zVtx A N
  | ch (j : Fin (N + 3)) : zVtx A N

def zRel : zVtx A N → zVtx A N → Prop
  | .dom a, .dom b => a = b
  | .dom a, .wit b => b = a
  | .wit a, .dom b => E a b
  | .dom a, .ch j => ∃ k, k ≤ N ∧ P k a ∧ j.val = N + 1 - k
  | .ch i, .ch j => j.val = i.val + 1
  | .wit _, .wit _ => False
  | .wit _, .ch _ => False
  | .ch _, .dom _ => False
  | .ch _, .wit _ => False

theorem zLoopIff (x : zVtx A N) : zRel E P N x x ↔ ∃ a, x = .dom a := by
  match x with
  | .dom a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  | .wit a => exact ⟨fun h => h.elim, fun ⟨_, h⟩ => by cases h⟩
  | .ch j =>
    constructor
    · intro h; have : j.val = j.val + 1 := h; omega
    · rintro ⟨_, h⟩; cases h

theorem zTailW (a : A) : ∀ m, ¬ zTailP (zRel E P N) (m + 1) (.wit a) := by
  intro m
  rintro ⟨b, hb, hr, _⟩
  match b with
  | .dom b => exact hb rfl
  | .wit _ => exact hr.elim
  | .ch _ => exact hr.elim

theorem zTailT : ∀ (m : Nat) (j : Fin (N + 3)), zTailP (zRel E P N) m (.ch j) ↔ j.val + m = N + 2 := by
  intro m
  induction m with
  | zero =>
    intro j
    constructor
    · rintro ⟨_, h⟩
      apply Classical.byContradiction
      intro hne
      have hj := j.isLt
      exact h (.ch ⟨j.val + 1, by omega⟩) (show j.val + 1 = j.val + 1 from rfl)
    · intro h
      refine ⟨fun h' => by have : j.val = j.val + 1 := h'; omega, fun b hb => ?_⟩
      match b with
      | .dom _ => exact hb.elim
      | .wit _ => exact hb.elim
      | .ch j' =>
        have e : j'.val = j.val + 1 := hb
        have := j'.isLt
        omega
  | succ m ih =>
    intro j
    constructor
    · rintro ⟨b, hb, hr, ht⟩
      match b with
      | .dom _ => exact hr.elim
      | .wit _ => exact hr.elim
      | .ch j' =>
        have e : j'.val = j.val + 1 := hr
        have := (ih j').mp ht
        omega
    · intro h
      have hj := j.isLt
      refine ⟨.ch ⟨j.val + 1, by omega⟩, fun h' => by have : j.val + 1 = j.val + 1 + 1 := h'; omega, rfl, (ih _).mpr ?_⟩
      show j.val + 1 + m = N + 2
      omega

theorem zTailA (k : Nat) (a : A) : zTailP (zRel E P N) (k + 2) (.dom a) ↔ (k ≤ N ∧ P k a) := by
  constructor
  · rintro ⟨b, hb, hr, ht⟩
    match b with
    | .dom _ => exact absurd rfl hb
    | .wit w => exact absurd ht (zTailW E P N w k)
    | .ch j =>
      obtain ⟨k', hk', hp, hj⟩ := hr
      have h3 := (zTailT E P N (k + 1) j).mp ht
      have e : k' = k := by omega
      subst e
      exact ⟨hk', hp⟩
  · rintro ⟨hk, hp⟩
    refine ⟨.ch ⟨N + 1 - k, by omega⟩, fun h' => by have : N + 1 - k = N + 1 - k + 1 := h'; omega,
      ⟨k, hk, hp, rfl⟩, (zTailT E P N (k + 1) _).mpr ?_⟩
    show N + 1 - k + (k + 1) = N + 2
    omega

theorem zEdgeA (a b : A) : (∃ x, ¬ zRel E P N x x ∧ zRel E P N (.dom a) x ∧ zRel E P N x (.dom b)) ↔ E a b := by
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    match x with
    | .dom _ => exact absurd rfl hx
    | .wit w =>
      have e1 : w = a := h1
      subst e1
      exact h2
    | .ch _ => exact h2.elim
  · intro h
    exact ⟨.wit a, fun h' => h', rfl, h⟩

noncomputable def zFt [Fintype A] : Fintype (zVtx A N) := by
  classical
  exact ⟨(Finset.univ.image (zVtx.dom (N := N)) ∪ Finset.univ.image (zVtx.wit (N := N))) ∪
      Finset.univ.image (zVtx.ch (A := A)), fun v => by
    cases v with
    | dom a => exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    | wit a => exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    | ch j => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem zFwd : ∀ (φ : FO3BinUn), zMaxK φ ≤ N → ∀ (σ : Fin 3 → A),
    evalBin (zRel E P N) (fun i => (zVtx.dom (σ i) : zVtx A N)) (transInner φ) ↔ evalBinUn E P σ φ := by
  intro φ
  induction φ with
  | rel u v => intro _ σ; exact (zEdgeEval _ u v _).trans (zEdgeA E P N (σ u) (σ v))
  | un k u =>
    intro hN σ
    refine (zTailEval _ (k + 2) u (otherVar u) _ (zOvNe u)).trans ?_
    refine (zTailA E P N k (σ u)).trans ?_
    exact ⟨fun h => h.2, fun h => ⟨hN, h⟩⟩
  | not φ ih => intro hN σ; exact not_congr (ih hN σ)
  | and φ ψ ih1 ih2 =>
    intro hN σ
    exact and_congr (ih1 (Nat.le_trans (Nat.le_max_left _ _) hN) σ) (ih2 (Nat.le_trans (Nat.le_max_right _ _) hN) σ)
  | ex v φ ih =>
    intro hN σ
    show (∃ x, zRel E P N (Function.update (fun i => (zVtx.dom (σ i) : zVtx A N)) v x v)
          (Function.update (fun i => (zVtx.dom (σ i) : zVtx A N)) v x v) ∧
        evalBin (zRel E P N) (Function.update (fun i => (zVtx.dom (σ i) : zVtx A N)) v x) (transInner φ)) ↔
      ∃ b : A, evalBinUn E P (Function.update σ v b) φ
    constructor
    · rintro ⟨x, hx, h⟩
      rw [zUpdEq] at hx
      obtain ⟨b, rfl⟩ := (zLoopIff E P N x).mp hx
      refine ⟨b, (ih hN _).mp ?_⟩
      rw [zUpdComp (fun y : A => (zVtx.dom y : zVtx A N)) σ v b]
      exact h
    · rintro ⟨b, h⟩
      refine ⟨.dom b, ?_, ?_⟩
      · rw [zUpdEq]; exact rfl
      · have h' := (ih hN _).mpr h
        rw [zUpdComp (fun y : A => (zVtx.dom y : zVtx A N)) σ v b] at h'
        exact h'

end F

theorem zLooped3 {A : Type} (R : A → A → Prop) (ρ : Fin 3 → A) (h : evalBin R ρ (.and (.rel 0 0) (.and (.rel 1 1) (.rel 2 2)))) :
    ∀ i, R (ρ i) (ρ i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact h.1
  | ⟨1, _⟩ => exact h.2.1
  | ⟨2, _⟩ => exact h.2.2

theorem zSatBack {A : Type} (R : A → A → Prop) (ρ : Fin 3 → A) (φ : FO3BinUn)
    (h : evalBin R ρ (translateSat φ)) :
    ∃ σ : Fin 3 → zDom R, evalBinUn (zE R) (zP R) σ φ := by
  have hl : ∀ i, R (ρ i) (ρ i) := zLooped3 R ρ ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨fun i => ⟨ρ i, hl i⟩, (zBack R φ _).mp h.2.2.2⟩

theorem zSatFwd {A : Type} (E : A → A → Prop) (P : Nat → A → Prop) (ρ : Fin 3 → A) (φ : FO3BinUn)
    (h : evalBinUn E P ρ φ) :
    evalBin (zRel E P (zMaxK φ)) (fun i => (zVtx.dom (ρ i) : zVtx A (zMaxK φ))) (translateSat φ) :=
  ⟨rfl, rfl, rfl, (zFwd E P (zMaxK φ) φ (Nat.le_refl _) ρ).mpr h⟩

theorem zEmb : ∀ (ψ : FO3Bin) {A : Type} (E : A → A → Prop) (P : Nat → A → Prop) (ρ : Fin 3 → A),
    evalBinUn E P ρ (embedBin ψ) ↔ evalBin E ρ ψ := by
  intro ψ
  induction ψ with
  | rel u v => intro A E P ρ; exact Iff.rfl
  | not φ ih => intro A E P ρ; exact not_congr (ih E P ρ)
  | and φ ψ ih1 ih2 => intro A E P ρ; exact and_congr (ih1 E P ρ) (ih2 E P ρ)
  | ex v φ ih =>
    intro A E P ρ
    exact ⟨fun ⟨a, h⟩ => ⟨a, (ih E P _).mp h⟩, fun ⟨a, h⟩ => ⟨a, (ih E P _).mpr h⟩⟩

theorem main_proof : (∀ φ : FO3BinUn, SatBinUn φ ↔ SatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, FinSatBinUn φ ↔ FinSatBin (translateSat φ)) ∧
    (∀ φ : FO3BinUn, ValidBinUn φ ↔ ValidBin (translateValid φ)) ∧
    (∀ ψ : FO3Bin,
      (SatBin ψ ↔ SatBinUn (embedBin ψ)) ∧
      (FinSatBin ψ ↔ FinSatBinUn (embedBin ψ)) ∧
      (ValidBin ψ ↔ ValidBinUn (embedBin ψ))) := by
  refine ⟨fun φ => ⟨?_, ?_⟩, fun φ => ⟨?_, ?_⟩, fun φ => ⟨?_, ?_⟩, fun ψ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨A, _, E, P, ρ, h⟩
    exact ⟨zVtx A (zMaxK φ), ⟨.dom (ρ 0)⟩, zRel E P (zMaxK φ), _, zSatFwd E P ρ φ h⟩
  · rintro ⟨A, _, R, ρ, h⟩
    obtain ⟨σ, hσ⟩ := zSatBack R ρ φ h
    exact ⟨zDom R, ⟨σ 0⟩, zE R, zP R, σ, hσ⟩
  · rintro ⟨A, hF, _, E, P, ρ, h⟩
    exact ⟨zVtx A (zMaxK φ), zFt (zMaxK φ), ⟨.dom (ρ 0)⟩, zRel E P (zMaxK φ), _, zSatFwd E P ρ φ h⟩
  · rintro ⟨A, hF, _, R, ρ, h⟩
    obtain ⟨σ, hσ⟩ := zSatBack R ρ φ h
    exact ⟨zDom R, (by classical unfold zDom; infer_instance), ⟨σ 0⟩, zE R, zP R, σ, hσ⟩
  · intro hv A _ R ρ h
    obtain ⟨σ, hσ⟩ := zSatBack R ρ (.not φ) h
    haveI : Nonempty (zDom R) := ⟨σ 0⟩
    exact hσ (hv (zDom R) (zE R) (zP R) σ)
  · intro hv A _ E P ρ
    apply Classical.byContradiction
    intro hn
    haveI : Nonempty (zVtx A (zMaxK (.not φ))) := ⟨.dom (ρ 0)⟩
    exact hv (zVtx A (zMaxK (.not φ))) (zRel E P (zMaxK (.not φ))) _ (zSatFwd E P ρ (.not φ) hn)
  · rintro ⟨A, hA, R, ρ, h⟩
    exact ⟨A, hA, R, fun _ _ => False, ρ, (zEmb ψ R _ ρ).mpr h⟩
  · rintro ⟨A, hA, E, P, ρ, h⟩
    exact ⟨A, hA, E, ρ, (zEmb ψ E P ρ).mp h⟩
  · rintro ⟨A, hF, hA, R, ρ, h⟩
    exact ⟨A, hF, hA, R, fun _ _ => False, ρ, (zEmb ψ R _ ρ).mpr h⟩
  · rintro ⟨A, hF, hA, E, P, ρ, h⟩
    exact ⟨A, hF, hA, E, ρ, (zEmb ψ E P ρ).mp h⟩
  · intro hv A _ E P ρ
    exact (zEmb ψ E P ρ).mpr (hv A E ρ)
  · intro hv A _ R ρ
    exact (zEmb ψ R (fun _ _ => False) ρ).mp (hv A R (fun _ _ => False) ρ)

end D219M56728

theorem OMA.solution : type_of% @OMA.S_mo_56728.main := D219M56728.main_proof
