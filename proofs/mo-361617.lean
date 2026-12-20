import OMAStatements.S_mo_361617
import Mathlib

/-! Own proof of mo-361617 (lane D157). Euler factors: `prodFin` is multiplicative and
`(1 - αT)(1 + αT) = 1 - α²T²`; traces: `1^k = 1`, `(-1)^k = ±1` by parity, `0^k = 0` for `k ≥ 1`;
the functional-equation statements are field identities (cancel `Λ^∨(M, 1 - s) ≠ 0`);
non-deducibility: `Λ(M ⊗ χ) = 1`, `Λ^∨(M ⊗ χ) = 0`, everything else trivial. -/

namespace OMA.S_mo_361617.Proof

open OMA.S_mo_361617

theorem prodFin_mul {R : Type} [CommRing R] (n : Nat) (f g : Nat → R) :
    prodFin n (fun i => f i * g i) = prodFin n f * prodFin n g := by
  induction n with
  | zero =>
    show (1 : R) = 1 * 1
    rw [one_mul]
  | succ n ih =>
    show prodFin n (fun i => f i * g i) * (f n * g n) = (prodFin n f * f n) * (prodFin n g * g n)
    rw [ih]
    ring

theorem prodFin_one {R : Type} [CommRing R] (n : Nat) : prodFin n (fun _ => (1 : R)) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show prodFin n (fun _ => (1 : R)) * 1 = 1
    rw [ih, mul_one]

theorem part1 (F : Type) [Field F] (st : SplitType) (d : Nat) (α : Nat → F) (T : F) :
    baseChangeEulerInv st d α T = eulerInv d α T * twistedEulerInv st d α T := by
  cases st with
  | split =>
    show eulerInv d α T * eulerInv d α T = eulerInv d α T * eulerInv d α ((1 : F) * T)
    rw [one_mul]
  | inert =>
    show prodFin d (fun i => 1 - (α i) ^ 2 * T ^ 2) =
      prodFin d (fun i => 1 - α i * T) * prodFin d (fun i => 1 - α i * ((-1 : F) * T))
    rw [← prodFin_mul]
    congr 1
    funext i
    ring
  | ramified =>
    show eulerInv d α T = eulerInv d α T * prodFin d (fun i => 1 - α i * ((0 : F) * T))
    have h : (fun i => 1 - α i * ((0 : F) * T)) = fun _ => (1 : F) := by
      funext i
      ring
    rw [h, prodFin_one, mul_one]

theorem part2 (F : Type) [Field F] (st : SplitType) (d k : Nat) (α : Nat → F) (hk : 1 ≤ k) :
    baseChangeTrace st d α k =
      motiveTrace d α k + (twistChar st : F) ^ k * motiveTrace d α k := by
  cases st with
  | split =>
    show (2 : F) * motiveTrace d α k = motiveTrace d α k + (1 : F) ^ k * motiveTrace d α k
    rw [one_pow]
    ring
  | inert =>
    show (if k % 2 = 0 then (2 : F) * motiveTrace d α k else 0) =
      motiveTrace d α k + (-1 : F) ^ k * motiveTrace d α k
    split_ifs with h
    · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
      ring
    · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
      ring
  | ramified =>
    show motiveTrace d α k = motiveTrace d α k + (0 : F) ^ k * motiveTrace d α k
    rw [zero_pow (by omega)]
    ring

theorem part3 (F : Type) [Field F]
    (ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK : ℚ → F) (s : ℚ)
    (h1 : ΛMK s = ΛM s * ΛMχ s)
    (h2 : ΛMKdual (1 - s) = ΛMdual (1 - s) * ΛMχdual (1 - s))
    (h3 : ΛM s = εM s * ΛMdual (1 - s))
    (h4 : εM s ≠ 0) (h5 : ΛMdual (1 - s) ≠ 0) :
    (ΛMχ s = (εMK s / εM s) * ΛMχdual (1 - s) ↔
      ΛMK s = εMK s * ΛMKdual (1 - s)) := by
  rw [h1, h2, h3]
  constructor
  · intro h
    rw [h]
    calc εM s * ΛMdual (1 - s) * (εMK s / εM s * ΛMχdual (1 - s))
        = (εM s / εM s) * (εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s))) := by ring
      _ = εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := by rw [div_self h4, one_mul]
  · intro h
    have h' : ΛMdual (1 - s) * (εM s * ΛMχ s) = ΛMdual (1 - s) * (εMK s * ΛMχdual (1 - s)) := by
      calc ΛMdual (1 - s) * (εM s * ΛMχ s) = εM s * ΛMdual (1 - s) * ΛMχ s := by ring
        _ = εMK s * (ΛMdual (1 - s) * ΛMχdual (1 - s)) := h
        _ = ΛMdual (1 - s) * (εMK s * ΛMχdual (1 - s)) := by ring
    have h'' := mul_left_cancel₀ h5 h'
    calc ΛMχ s = (εM s / εM s) * ΛMχ s := by rw [div_self h4, one_mul]
      _ = (εM s * ΛMχ s) / εM s := by ring
      _ = (εMK s * ΛMχdual (1 - s)) / εM s := by rw [h'']
      _ = εMK s / εM s * ΛMχdual (1 - s) := by ring

theorem part4 (F : Type) [Field F] (εM εMdual εMK εMKdual : ℚ → F) (s : ℚ)
    (h1 : εM s * εMdual (1 - s) = 1) (h2 : εMK s * εMKdual (1 - s) = 1) :
    (εMK s / εM s) * (εMKdual (1 - s) / εMdual (1 - s)) = 1 := by
  rw [div_mul_div_comm, h1, h2, div_one]

theorem part5 :
    ∃ (ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMdual : ℚ → ℚ),
      (∀ s : ℚ, ΛM s = εM s * ΛMdual (1 - s)) ∧
      (∀ s : ℚ, εM s * εMdual (1 - s) = 1) ∧
      (∀ s : ℚ, ΛMK s = ΛM s * ΛMχ s) ∧
      (∀ s : ℚ, ΛMKdual s = ΛMdual s * ΛMχdual s) ∧
      (∀ c : ℚ, ∃ s : ℚ, ΛMχ s ≠ c * ΛMχdual (1 - s)) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0,
    fun _ => 1, fun _ => 1, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun c => ⟨0, ?_⟩⟩
  · show (0 : ℚ) = 1 * 0
    norm_num
  · show (1 : ℚ) * 1 = 1
    norm_num
  · show (0 : ℚ) = 0 * 1
    norm_num
  · show (0 : ℚ) = 0 * 0
    norm_num
  · show (1 : ℚ) ≠ c * 0
    norm_num

end OMA.S_mo_361617.Proof

open OMA.S_mo_361617.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_361617.main :=
  ⟨part1, part2, part3, part4, part5⟩
