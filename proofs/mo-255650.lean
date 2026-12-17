import OMAStatements.S_mo_255650
import Mathlib

/-!
# Proof of mo-255650

Linear bookkeeping: from the Euler relations, `4 I = 4 A + 4 - 2 B` (`I`, `B` the numbers of
interior and boundary vertices) and `∑ (d - 4) = ∑ d - 4 I` over interior vertices, which gives
the Gauss-Bonnet identity; boundary degrees are `≥ 1`, each vertex of degree `≥ 5` has excess
`≥ 1`, and `I = #(d = 4) + #(d ≥ 5)`. The quadratic statements follow by multiplying the linear
bounds by `q` (resp. `B`). A list of naturals with sum below its length contains a `0`.
-/

namespace OMA.mo_255650_proof

open OMA.S_mo_255650

theorem sum_ge_len : ∀ l : List Nat, (∀ d ∈ l, 1 ≤ d) → l.length ≤ listSum l
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := sum_ge_len xs (fun d hd => h d (List.mem_cons_of_mem _ hd))
    show xs.length + 1 ≤ x + listSum xs
    omega

theorem excess_eq : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) →
    negCurvExcess l + 4 * l.length = listSum l
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := excess_eq xs (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e : negCurvExcess (x :: xs) = (x - 4) + negCurvExcess xs := rfl
    rw [e]
    show x - 4 + negCurvExcess xs + 4 * (xs.length + 1) = x + listSum xs
    omega

theorem c5_le : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) → countGe5 l ≤ negCurvExcess l
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have ih := c5_le xs (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have e : negCurvExcess (x :: xs) = (x - 4) + negCurvExcess xs := rfl
    rw [e]
    show (if 5 ≤ x then 1 else 0) + countGe5 xs ≤ x - 4 + negCurvExcess xs
    split <;> omega

theorem len_eq : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) → l.length = countEq4 l + countGe5 l
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := len_eq xs (fun d hd => h d (List.mem_cons_of_mem _ hd))
    show xs.length + 1 = ((if x = 4 then 1 else 0) + countEq4 xs) + ((if 5 ≤ x then 1 else 0) + countGe5 xs)
    split <;> split <;> omega

theorem zero_of_lt : ∀ l : List Nat, listSum l < l.length → ∃ b ∈ l, b = 0
  | [], h => absurd h (Nat.lt_irrefl 0)
  | x :: xs, h => by
    by_cases hx : x = 0
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · have h' : listSum xs < xs.length := by
        have : x + listSum xs < xs.length + 1 := h
        omega
      obtain ⟨b, hb, hb0⟩ := zero_of_lt xs h'
      exact ⟨b, List.mem_cons_of_mem _ hb, hb0⟩

end OMA.mo_255650_proof

theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  refine ⟨?_, ?_, ⟨fun blocks h => OMA.mo_255650_proof.zero_of_lt blocks h, ?_⟩, ?_⟩
  · intro dInt dBd A eInt h1 h2 h3 h4
    have hx := OMA.mo_255650_proof.excess_eq dInt h4
    constructor <;> omega
  · intro dInt dBd A eInt h1 h2 h3 h4 h5
    have hx := OMA.mo_255650_proof.excess_eq dInt h4
    have hs := OMA.mo_255650_proof.sum_ge_len dBd h5
    have hc := OMA.mo_255650_proof.c5_le dInt h4
    have hl := OMA.mo_255650_proof.len_eq dInt h4
    have p1 : OMA.S_mo_255650.negCurvExcess dInt + 4 ≤ dBd.length := by omega
    have p2 : OMA.S_mo_255650.countGe5 dInt + 4 ≤ dBd.length := by omega
    have p3 : 4 * A + 20 ≤ 4 * OMA.S_mo_255650.countEq4 dInt + 6 * dBd.length := by omega
    refine ⟨p1, p2, p3, fun p q hpq hA => ?_⟩
    have m1 : q * (4 * A + 20) ≤ q * (4 * OMA.S_mo_255650.countEq4 dInt + 6 * dBd.length) :=
      Nat.mul_le_mul_left q p3
    have m2 : 3 * q * dBd.length ≤ p * dBd.length * dBd.length := Nat.mul_le_mul_right _ hpq
    nlinarith [m1, m2, hA]
  · intro dInt dBd blocks A eInt h1 h2 h3 h4 h5 hb hlen
    have hx := OMA.mo_255650_proof.excess_eq dInt h4
    have hs := OMA.mo_255650_proof.sum_ge_len dBd h5
    have hc := OMA.mo_255650_proof.c5_le dInt h4
    apply OMA.mo_255650_proof.zero_of_lt
    omega
  · intro blocks A n p q k s r hl hs hA hr h1 h2
    refine ⟨OMA.mo_255650_proof.zero_of_lt blocks (by omega), ?_⟩
    have m1 : q * A ≤ q * (k * s + r) := Nat.mul_le_mul_left q hA
    have m2 : q * r ≤ q * k := Nat.mul_le_mul_left q hr
    nlinarith [m1, m2, h1, h2]
