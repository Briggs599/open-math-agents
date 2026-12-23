import OMAStatements.S_mo_254939
import Mathlib

/-!
Plan. For an odd prime `p`, the residues of `2` are invertible modulo every `p ^ (k + 1)`, and
the inverses are compatible, so the image of `2` is a unit of the completion. If it were the
image of a unit `u = ±1` of `ℤ`, then `p ^ 2` would divide `2 - u ∈ {1, 3}`, which is impossible
since `p ^ 2 ≥ 9`.
-/

namespace Zc254939

open OMA.S_mo_254939

theorem cop (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (k : ℕ) : Nat.Coprime 2 (p ^ (k + 1)) :=
  Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (by omega))

theorem inv_spec (p : ℕ) (hp : p.Prime) (h2 : 2 < p) (k : ℕ) :
    ((2 : ℕ) : ZMod (p ^ (k + 1))) * ((2 : ℕ) : ZMod (p ^ (k + 1)))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 (cop p hp h2 k)

def invEl (p : ℕ) (hp : p.Prime) (h2 : 2 < p) : PadicInt p :=
  ⟨fun k => ((2 : ℕ) : ZMod (p ^ (k + 1)))⁻¹, fun m n h => by
    have e1 := congrArg (proj (p := p) h) (inv_spec p hp h2 n)
    rw [map_mul, map_one, map_natCast] at e1
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact e1) (inv_spec p hp h2 m)⟩

theorem hmul (p : ℕ) (hp : p.Prime) (h2 : 2 < p) : toPadic p 2 * invEl p hp h2 = 1 := by
  apply Subtype.ext
  funext k
  show ((2 : ℤ) : ZMod (p ^ (k + 1))) * ((2 : ℕ) : ZMod (p ^ (k + 1)))⁻¹ = 1
  have e : ((2 : ℤ) : ZMod (p ^ (k + 1))) = ((2 : ℕ) : ZMod (p ^ (k + 1))) := by
    first
      | simp
      | norm_cast
      | exact (Int.cast_natCast 2)
  rw [e]
  exact inv_spec p hp h2 k

theorem key (p : ℕ) (h2 : 2 < p) (z : ℤ) (hz : 0 < z) (hz9 : z < 9) :
    ¬ ((p ^ (1 + 1) : ℕ) : ℤ) ∣ z := by
  intro hd
  have h1 := Int.le_of_dvd hz hd
  have h3 : 3 ≤ p := h2
  have h9 : 3 ^ (1 + 1) ≤ p ^ (1 + 1) := Nat.pow_le_pow_left h3 _
  have h9' : (9 : ℤ) ≤ ((p ^ (1 + 1) : ℕ) : ℤ) := by
    have : (9 : ℕ) ≤ p ^ (1 + 1) :=
      calc (9 : ℕ) = 3 ^ (1 + 1) := by norm_num
        _ ≤ p ^ (1 + 1) := h9
    exact_mod_cast this
  linarith

end Zc254939

theorem OMA.solution : type_of% @OMA.S_mo_254939.main := by
  intro p hp h2 hs
  let U : (OMA.S_mo_254939.PadicInt p)ˣ :=
    ⟨OMA.S_mo_254939.toPadic p 2, Zc254939.invEl p hp h2, Zc254939.hmul p hp h2,
      (mul_comm _ _).trans (Zc254939.hmul p hp h2)⟩
  obtain ⟨u, hu⟩ := hs U
  have h3 : OMA.S_mo_254939.toPadic p (u : ℤ) = OMA.S_mo_254939.toPadic p 2 :=
    congrArg Units.val hu
  have h4 : ((u : ℤ) : ZMod (p ^ (1 + 1))) = ((2 : ℤ) : ZMod (p ^ (1 + 1))) :=
    congrArg (fun x : OMA.S_mo_254939.PadicInt p => (x : ∀ n : ℕ, ZMod (p ^ (n + 1))) 1) h3
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h4
  have hu1 : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := Int.isUnit_iff.mp u.isUnit
  exact Zc254939.key p h2 (2 - (u : ℤ)) (by omega) (by omega) h4
