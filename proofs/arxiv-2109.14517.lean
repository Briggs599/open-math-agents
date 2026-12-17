import OMAStatements.S_arxiv_2109_14517
import Mathlib

/-! Own proof. Every conjunct is elementary: the A₂ Cartan form is a sum of three squares;
the shuffle count follows Pascal's rule by induction on both words; the slope statements
are linear rearrangements; the R-matrix factorization and the Yang–Baxter equation are
polynomial identities checked entrywise on the explicit finite index sets. -/

namespace OMA.P_arxiv_2109_14517
open OMA.S_arxiv_2109_14517

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := by
  rfl

theorem binom_lt : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [binom_succ_succ, ih k (by omega), ih (k + 1) (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, ih, binom_lt n (n + 1) (by omega)]

theorem shuf_nil {α : Type} (v : List α) : shuf [] v = [v] := by
  first
  | rfl
  | simp only [shuf]
  | (unfold shuf; rfl)

theorem shuf_cons_nil {α : Type} (a : α) (u : List α) : shuf (a :: u) [] = [a :: u] := by
  first
  | rfl
  | (unfold shuf; rfl)
  | simp [shuf]

theorem shuf_cons_cons {α : Type} (a b : α) (u v : List α) :
    shuf (a :: u) (b :: v) =
      (shuf u (b :: v)).map (a :: ·) ++ (shuf (a :: u) v).map (b :: ·) := by
  first
  | rfl
  | simp only [shuf]
  | rw [shuf]

theorem binom_key (m n : Nat) :
    binom (m + (n + 1)) m + binom (m + 1 + n) (m + 1) = binom (m + 1 + (n + 1)) (m + 1) := by
  rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, binom_succ_succ,
    show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]

theorem shuf_len {α : Type} (u : List α) : ∀ v : List α,
    (shuf u v).length = binom (u.length + v.length) u.length ∧
      ∀ w ∈ shuf u v, w.length = u.length + v.length := by
  induction u with
  | nil =>
    intro v
    rw [shuf_nil]
    refine ⟨?_, ?_⟩
    · simp [binom_zero_right]
    · intro w hw
      rw [List.mem_singleton] at hw
      subst hw
      simp
  | cons a u ih =>
    intro v
    induction v with
    | nil =>
      rw [shuf_cons_nil]
      refine ⟨?_, ?_⟩
      · simp [binom_self]
      · intro w hw
        rw [List.mem_singleton] at hw
        subst hw
        simp
    | cons b v ihv =>
      obtain ⟨h1, h2⟩ := ih (b :: v)
      obtain ⟨h3, h4⟩ := ihv
      rw [shuf_cons_cons]
      refine ⟨?_, ?_⟩
      · rw [List.length_append, List.length_map, List.length_map, h1, h3]
        exact binom_key u.length v.length
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hw | hw
        · rw [List.mem_map] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          have := h2 w' hw'
          simp only [List.length_cons] at this ⊢
          omega
        · rw [List.mem_map] at hw
          obtain ⟨w', hw', rfl⟩ := hw
          have := h4 w' hw'
          simp only [List.length_cons] at this ⊢
          omega

theorem cartan_self (d : Int × Int) :
    cartanA2 d d = d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) := by
  unfold cartanA2 eulerA2
  ring

theorem partA : ∀ d e : Int × Int, cartanA2 d e = cartanA2 e d := by
  intro d e
  unfold cartanA2
  ring

theorem partB : ∀ d : Int × Int,
    cartanA2 d d = d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) ∧
      0 ≤ cartanA2 d d ∧ (cartanA2 d d = 0 ↔ d = (0, 0)) := by
  intro d
  have ha := mul_self_nonneg d.1
  have hb := mul_self_nonneg d.2
  have hc := mul_self_nonneg (d.1 - d.2)
  refine ⟨cartan_self d, ?_, ?_⟩
  · rw [cartan_self]
    linarith
  · constructor
    · intro h
      rw [cartan_self] at h
      have e1 : d.1 * d.1 = 0 := by linarith
      have e2 : d.2 * d.2 = 0 := by linarith
      exact Prod.ext (mul_self_eq_zero.mp e1) (mul_self_eq_zero.mp e2)
    · intro h
      rw [cartan_self, h]
      norm_num

theorem partD : ∀ (d1 d2 : Int) (n1 n2 : Nat),
    slopeLe (d1, n1) (d2, n2) →
      slopeLe (d1, n1) (d1 + d2, n1 + n2) ∧ slopeLe (d1 + d2, n1 + n2) (d2, n2) := by
  intro d1 d2 n1 n2 h
  simp only [slopeLe] at h ⊢
  push_cast
  constructor
  · first
    | linarith
    | nlinarith [h]
  · first
    | linarith
    | nlinarith [h]

theorem partE : ∀ (d1 d2 : Int) (n1 n2 : Nat),
    slopeEq (d1, n1) (d2, n2) → slopeEq (d1, n1) (d1 + d2, n1 + n2) := by
  intro d1 d2 n1 n2 h
  simp only [slopeEq] at h ⊢
  push_cast
  first
  | linarith
  | nlinarith [h]

theorem partF (q : Int) :
    smul4 q (Rmat q) = mul4 (Rdiag q) (Rupper q) ∧
      mul8 (mul8 (R12 q) (R13 q)) (R23 q) = mul8 (mul8 (R23 q) (R13 q)) (R12 q) := by
  constructor
  · funext i j
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp [smul4, mul4, Rmat, Rdiag, Rupper, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero] <;> ring
  · funext i j
    obtain ⟨a, b, c⟩ := i
    obtain ⟨a', b', c'⟩ := j
    cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
      simp [mul8, R12, R13, R23, Rmat, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, -mul_eq_zero] <;> ring

theorem partG : Rmat 2 (false, true) (true, false) = 3 := by
  first
  | rfl
  | decide
  | norm_num [Rmat]

end OMA.P_arxiv_2109_14517

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14517.main :=
  ⟨OMA.P_arxiv_2109_14517.partA, OMA.P_arxiv_2109_14517.partB,
    fun u v => OMA.P_arxiv_2109_14517.shuf_len u v, OMA.P_arxiv_2109_14517.partD,
    OMA.P_arxiv_2109_14517.partE, OMA.P_arxiv_2109_14517.partF,
    OMA.P_arxiv_2109_14517.partG⟩
