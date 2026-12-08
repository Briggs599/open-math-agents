import OMAStatements.S_mo_302929
import Mathlib

namespace OMA.mo_302929_proof

open OMA.S_mo_302929

def L10 : Type := Fin 10

instance : DecidableEq L10 := inferInstanceAs (DecidableEq (Fin 10))
instance : Fintype L10 := inferInstanceAs (Fintype (Fin 10))
instance : Nonempty L10 := ⟨(0 : Fin 10)⟩

def ofF (i : Fin 10) : L10 := i
def toF (x : L10) : Fin 10 := x

def code (x : L10) : ℕ := ([0, 1, 2, 4, 5, 6, 8, 9, 10, 15] : List ℕ).getD (toF x).val 0

def dec (n : ℕ) : L10 :=
  ofF (if n = 0 then 0 else if n = 1 then 1 else if n = 2 then 2 else if n = 4 then 3 else
    if n = 5 then 4 else if n = 6 then 5 else if n = 8 then 6 else if n = 9 then 7 else
    if n = 10 then 8 else 9)

def isClosedB (n : ℕ) : Bool := ([0, 1, 2, 4, 5, 6, 8, 9, 10, 15] : List ℕ).contains n

def supF (x y : L10) : L10 :=
  dec (if isClosedB (code x ||| code y) then code x ||| code y else 15)

def infF (x y : L10) : L10 := dec (code x &&& code y)

def leB (x y : L10) : Bool := (code x &&& code y) == code x

abbrev leP (x y : L10) : Prop := leB x y = true

theorem p_refl : ∀ a : L10, leP a a := by decide +kernel
theorem p_trans : ∀ a b c : L10, leP a b → leP b c → leP a c := by decide +kernel
theorem p_antisymm : ∀ a b : L10, leP a b → leP b a → a = b := by decide +kernel
theorem p_sup_left : ∀ a b : L10, leP a (supF a b) := by decide +kernel
theorem p_sup_right : ∀ a b : L10, leP b (supF a b) := by decide +kernel
theorem p_sup_le : ∀ a b c : L10, leP a c → leP b c → leP (supF a b) c := by decide +kernel
theorem p_inf_left : ∀ a b : L10, leP (infF a b) a := by decide +kernel
theorem p_inf_right : ∀ a b : L10, leP (infF a b) b := by decide +kernel
theorem p_le_inf : ∀ a b c : L10, leP a b → leP a c → leP a (infF b c) := by decide +kernel

instance instLat : Lattice L10 where
  le := leP
  le_refl := p_refl
  le_trans := p_trans
  le_antisymm := p_antisymm
  sup := supF
  le_sup_left := p_sup_left
  le_sup_right := p_sup_right
  sup_le := p_sup_le
  inf := infF
  inf_le_left := p_inf_left
  inf_le_right := p_inf_right
  le_inf := p_le_inf

instance decLE : DecidableRel (fun a b : L10 => a ≤ b) := fun a b =>
  (inferInstance : Decidable (leB a b = true))

def atomsF : Finset L10 := {ofF 1, ofF 2, ofF 3, ofF 6}
def coatomsF : Finset L10 := {ofF 4, ofF 5, ofF 7, ofF 8}

theorem s1dec : ∀ j : L10, j ∉ atomsF →
    (∀ b : L10, b ≤ j → j ≤ b) ∨ ∃ b c : L10, b ⊔ c = j ∧ b ≠ j ∧ c ≠ j := by
  decide +kernel

theorem s2dec : ∀ j : L10, j ∉ coatomsF →
    (∀ b : L10, j ≤ b → b ≤ j) ∨ ∃ b c : L10, b ⊓ c = j ∧ b ≠ j ∧ c ≠ j := by
  decide +kernel

theorem s3dec : ∀ j1 j2 j3 : L10, j1 ∈ atomsF → j2 ∈ atomsF → j3 ∈ atomsF →
    j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
    (∀ x : L10, j1 ≤ x → j2 ≤ x → j3 ≤ x) ∨ (∀ x : L10, j1 ≤ x → j3 ≤ x → j2 ≤ x) ∨
      (∀ x : L10, j2 ≤ x → j3 ≤ x → j1 ≤ x) := by
  decide +kernel

theorem supIrred_mem (j : L10) (hj : SupIrred j) : j ∈ atomsF := by
  by_contra hn
  rcases s1dec j hn with h | ⟨b, c, hbc, hb, hc⟩
  · exact hj.1 (fun b hb => h b hb)
  · rcases hj.2 hbc with h | h
    · exact hb h
    · exact hc h

theorem infIrred_mem (j : L10) (hj : InfIrred j) : j ∈ coatomsF := by
  by_contra hn
  rcases s2dec j hn with h | ⟨b, c, hbc, hb, hc⟩
  · exact hj.1 (fun b hb => h b hb)
  · rcases hj.2 hbc with h | h
    · exact hb h
    · exact hc h

theorem pairBad (s : Finset L10) (hs : Shattered s) (ja jb jc : L10)
    (ha : ja ∈ s) (hb : jb ∈ s) (hc : jc ∈ s) (hca : jc ≠ ja) (hcb : jc ≠ jb)
    (h : ∀ x : L10, ja ≤ x → jb ≤ x → jc ≤ x) : False := by
  classical
  have hsub : ({ja, jb} : Finset L10) ⊆ s := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  obtain ⟨x, hx⟩ := hs.2 _ hsub
  have h1 : ja ≤ x := (hx ja ha).2 (by simp)
  have h2 : jb ≤ x := (hx jb hb).2 (by simp)
  have h3 := (hx jc hc).1 (h x h1 h2)
  rw [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with h3 | h3
  · exact hca h3
  · exact hcb h3

theorem vc2 : VCAtMost L10 2 := by
  intro s hs
  by_contra hlt
  push_neg at hlt
  obtain ⟨j1, h1, j2, h2, j3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  have a1 := supIrred_mem j1 (hs.1 j1 h1)
  have a2 := supIrred_mem j2 (hs.1 j2 h2)
  have a3 := supIrred_mem j3 (hs.1 j3 h3)
  rcases s3dec j1 j2 j3 a1 a2 a3 h12 h13 h23 with h | h | h
  · exact pairBad s hs j1 j2 j3 h1 h2 h3 (Ne.symm h13) (Ne.symm h23) h
  · exact pairBad s hs j1 j3 j2 h1 h3 h2 (Ne.symm h12) h23 h
  · exact pairBad s hs j2 j3 j1 h2 h3 h1 h12 h13 h

theorem join4 : JoinCount L10 ≤ 2 * 2 := by
  unfold JoinCount
  have := Nat.card_le_card_of_injective
    (fun j : {j : L10 // SupIrred j} => (⟨j.1, supIrred_mem j.1 j.2⟩ : {x // x ∈ atomsF}))
    (fun a b hab => Subtype.ext (congrArg (fun z : {x // x ∈ atomsF} => z.1) hab))
  refine this.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem meet4 : MeetCount L10 ≤ 2 * 2 := by
  unfold MeetCount
  have := Nat.card_le_card_of_injective
    (fun j : {j : L10 // InfIrred j} => (⟨j.1, infIrred_mem j.1 j.2⟩ : {x // x ∈ coatomsF}))
    (fun a b hab => Subtype.ext (congrArg (fun z : {x // x ∈ coatomsF} => z.1) hab))
  refine this.trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

theorem key : ¬ (∀ n k : ℕ, 0 < n → 0 < k →
    Admissible (Grid n k) n k ∧
    ∀ (L : Type) [Lattice L] [Fintype L] [Nonempty L],
      Admissible L n k → Nat.card L ≤ Nat.card (Grid n k)) := by
  intro h
  have h2 := (h 2 2 (by norm_num) (by norm_num)).2 L10 ⟨vc2, join4, meet4⟩
  have hL : Nat.card L10 = 10 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hG : Nat.card (Grid 2 2) = 9 := by
    rw [Nat.card_eq_fintype_card]; simp
  rw [hL, hG] at h2
  omega

end OMA.mo_302929_proof


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) :=
  OMA.mo_302929_proof.key
