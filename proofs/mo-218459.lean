import OMAStatements.S_mo_218459
import Mathlib

namespace OMA.mo_218459_proof

open OMA.S_mo_218459

universe u

variable {P : Type u} {deg : P → ℕ} {A : P → Type u} [∀ x, AddCommGroup (A x)]
variable {K : Type u} [AddCommGroup K] {B : Type u} [AddCommGroup B]
variable (M : ℕ → AddSubgroup K) (bd : K →+ Π₀ x, A x) (N : (Π₀ x, A x) →+ B)

theorem mem_sumLE {n : ℕ} {y : Π₀ x, A x} :
    y ∈ sumLE deg A n ↔ ∀ x, 2 * n < deg x → y x = 0 :=
  Iff.rfl

theorem levelInj_iff (h0 : ∀ a ∈ M 0, bd a = 0)
    (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ) :
    Function.Injective (levelMap M bd h0 hM n) ↔ ∀ a ∈ M n, bd a = 0 → a ∈ M 0 := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a ha hz
    have h1 : levelMap M bd h0 hM n (QuotientAddGroup.mk (⟨a, ha⟩ : M n)) = 0 :=
      Subtype.ext hz
    exact (QuotientAddGroup.eq_zero_iff (N := (M 0).addSubgroupOf (M n)) (⟨a, ha⟩ : M n)).1
      (h _ h1)
  · intro h q
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      intro hq
      have hz : bd a.1 = 0 := congrArg Subtype.val hq
      exact (QuotientAddGroup.eq_zero_iff (N := (M 0).addSubgroupOf (M n)) a).2
        (h a.1 a.2 hz)

theorem gradedInj (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ)
    (hinj : Function.Injective (gradedMap M bd hM n)) :
    ∀ a ∈ M (n + 1), bd a = 0 → a ∈ M n := by
  intro a ha hz
  have h1 : gradedMap M bd hM n (QuotientAddGroup.mk (⟨a, ha⟩ : M (n + 1))) = 0 := by
    change topPart deg A (n + 1) (bd a) = 0
    rw [hz, map_zero]
  exact (QuotientAddGroup.eq_zero_iff (N := (M n).addSubgroupOf (M (n + 1)))
    (⟨a, ha⟩ : M (n + 1))).1 ((injective_iff_map_eq_zero _).1 hinj _ h1)

theorem gradedSurj (hev : ∀ x, Even (deg x)) (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n)
    (n : ℕ) (hs : Function.Surjective (gradedMap M bd hM n)) (y : Π₀ x, A x)
    (hy : y ∈ sumLE deg A (n + 1)) :
    ∃ a ∈ M (n + 1), y - bd a ∈ sumLE deg A n := by
  obtain ⟨q, hq⟩ := hs (topPart deg A (n + 1) y)
  induction q using QuotientAddGroup.induction_on with
  | H a =>
    have hq' : topPart deg A (n + 1) (bd a.1) = topPart deg A (n + 1) y := hq
    refine ⟨a.1, a.2, mem_sumLE.2 ?_⟩
    intro x hx
    rw [DFinsupp.sub_apply]
    by_cases hx2 : 2 * (n + 1) < deg x
    · rw [mem_sumLE.1 hy x hx2, mem_sumLE.1 (hM (n + 1) a.1 a.2) x hx2, sub_zero]
    · obtain ⟨r, hr⟩ := hev x
      have hd : deg x = 2 * (n + 1) := by omega
      have h2 := DFunLike.congr_fun hq' (⟨x, hd⟩ : {x // deg x = 2 * (n + 1)})
      have h3 : bd a.1 x = y x := h2
      rw [h3, sub_self]

theorem levelExact_iff (h0 : ∀ a ∈ M 0, bd a = 0)
    (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (hN : ∀ a, N (bd a) = 0) (n : ℕ) :
    Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n) ↔
      ∀ y ∈ sumLE deg A n, N y = 0 → ∃ a ∈ M n, bd a = y := by
  constructor
  · intro h y hy hz
    obtain ⟨q, hq⟩ := (h (⟨y, hy⟩ : sumLE deg A n)).1 hz
    induction q using QuotientAddGroup.induction_on with
    | H a => exact ⟨a.1, a.2, congrArg Subtype.val hq⟩
  · intro h y
    constructor
    · intro hz
      obtain ⟨a, ha, hay⟩ := h y.1 y.2 hz
      exact ⟨QuotientAddGroup.mk (⟨a, ha⟩ : M n), Subtype.ext hay⟩
    · rintro ⟨q, hq⟩
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        have h1 : bd a.1 = y.1 := congrArg Subtype.val hq
        change N y.1 = 0
        rw [← h1]
        exact hN a.1

theorem stepExact (hev : ∀ x, Even (deg x)) (hmono : Monotone M) (h0 : ∀ a ∈ M 0, bd a = 0)
    (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (hN : ∀ a, N (bd a) = 0) (n : ℕ)
    (hs : Function.Surjective (gradedMap M bd hM n))
    (hn : Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n)) :
    Function.Exact (levelMap M bd h0 hM (n + 1)) (normLE (deg := deg) N (n + 1)) := by
  rw [levelExact_iff M bd N h0 hM hN] at hn ⊢
  intro y hy hz
  obtain ⟨a, ha, hd⟩ := gradedSurj M bd hev hM n hs y hy
  obtain ⟨b, hb, hbd⟩ := hn (y - bd a) hd (by rw [map_sub, hz, hN, sub_zero])
  refine ⟨b + a, (M (n + 1)).add_mem (hmono (Nat.le_succ n) hb) ha, ?_⟩
  rw [map_add, hbd, sub_add_cancel]

theorem stepInj (h0 : ∀ a ∈ M 0, bd a = 0)
    (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (n : ℕ)
    (hi : Function.Injective (gradedMap M bd hM n))
    (hn : Function.Injective (levelMap M bd h0 hM n)) :
    Function.Injective (levelMap M bd h0 hM (n + 1)) := by
  rw [levelInj_iff M bd h0 hM] at hn ⊢
  intro a ha hz
  exact hn a (gradedInj M bd hM n hi a ha hz) hz

theorem zeroLevel (hpos : ∀ x, 0 < deg x) (y : Π₀ x, A x) (hy : y ∈ sumLE deg A 0) : y = 0 := by
  apply DFinsupp.ext
  intro x
  rw [mem_sumLE.1 hy x (by have := hpos x; omega), DFinsupp.zero_apply]

theorem allLevels (hev : ∀ x, Even (deg x)) (hmono : Monotone M) (h0 : ∀ a ∈ M 0, bd a = 0)
    (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n) (hN : ∀ a, N (bd a) = 0)
    (hpos : ∀ x, 0 < deg x) (hb : ∀ n, Function.Bijective (gradedMap M bd hM n)) (n : ℕ) :
    Function.Injective (levelMap M bd h0 hM n) ∧
      Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n) := by
  induction n with
  | zero =>
    constructor
    · rw [levelInj_iff M bd h0 hM]
      intro a ha _
      exact ha
    · rw [levelExact_iff M bd N h0 hM hN]
      intro y hy _
      exact ⟨0, (M 0).zero_mem, by rw [map_zero, zeroLevel hpos y hy]⟩
  | succ n ih =>
    exact ⟨stepInj M bd h0 hM n (hb n).1 ih.1, stepExact M bd N hev hmono h0 hM hN n (hb n).2 ih.2⟩

theorem inSome (y : Π₀ x, A x) : ∃ n, y ∈ sumLE deg A n := by
  classical
  refine ⟨y.support.sup deg, mem_sumLE.2 ?_⟩
  intro x hx
  by_contra hne
  have h1 : deg x ≤ y.support.sup deg := Finset.le_sup (DFinsupp.mem_support_iff.2 hne)
  omega

theorem solve :
    ∀ {P : Type u} {deg : P → ℕ} {A : P → Type u} [∀ x, AddCommGroup (A x)]
      {K : Type u} [AddCommGroup K] {B : Type u} [AddCommGroup B]
      (M : ℕ → AddSubgroup K) (bd : K →+ Π₀ x, A x) (N : (Π₀ x, A x) →+ B)
      (_ : ∀ x, Even (deg x)) (_ : Monotone M)
      (h0 : ∀ a ∈ M 0, bd a = 0) (hM : ∀ n, ∀ a ∈ M n, bd a ∈ sumLE deg A n)
      (_ : ∀ a, N (bd a) = 0),
      (∀ n, Function.Surjective (gradedMap M bd hM n) →
        Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n) →
        Function.Exact (levelMap M bd h0 hM (n + 1)) (normLE (deg := deg) N (n + 1))) ∧
      (∀ n, Function.Injective (gradedMap M bd hM n) →
        Function.Injective (levelMap M bd h0 hM n) →
        Function.Injective (levelMap M bd h0 hM (n + 1))) ∧
      ((∀ x, 0 < deg x) → (∀ n, Function.Bijective (gradedMap M bd hM n)) →
        (∀ n, Function.Injective (levelMap M bd h0 hM n) ∧
          Function.Exact (levelMap M bd h0 hM n) (normLE (deg := deg) N n)) ∧
        ((∀ a, ∃ n, a ∈ M n) →
          Function.Injective (fullMap M bd h0) ∧ Function.Exact (fullMap M bd h0) N)) := by
  intro P deg A _ K _ B _ M bd N hev hmono h0 hM hN
  refine ⟨fun n hs hn => stepExact M bd N hev hmono h0 hM hN n hs hn,
    fun n hi hn => stepInj M bd h0 hM n hi hn, fun hpos hb => ?_⟩
  have hall := allLevels M bd N hev hmono h0 hM hN hpos hb
  refine ⟨hall, fun hex => ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      intro hq
      have hz : bd a = 0 := hq
      obtain ⟨n, hn⟩ := hex a
      exact (QuotientAddGroup.eq_zero_iff (N := M 0) a).2
        ((levelInj_iff M bd h0 hM n).1 (hall n).1 a hn hz)
  · intro y
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := inSome (deg := deg) y
      obtain ⟨a, _, hay⟩ := (levelExact_iff M bd N h0 hM hN n).1 (hall n).2 y hn hz
      exact ⟨QuotientAddGroup.mk a, hay⟩
    · rintro ⟨q, hq⟩
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        have h1 : bd a = y := hq
        rw [← h1]
        exact hN a

end OMA.mo_218459_proof

theorem OMA.solution : type_of% @OMA.S_mo_218459.main := OMA.mo_218459_proof.solve
