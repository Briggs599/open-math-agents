import OMAStatements.S_mo_195245

/-! Own proof of mo-195245 (lane D164): connected-sum identities from the monoid axioms;
signature and cancellation arguments; a four-element non-cancellative model for the positive
example; the lens criterion via coprimality (p | 2q impossible for p >= 3). -/

namespace OMA.S_mo_195245

theorem p2 {S : Type} (O : OrientedManifoldMonoid S) (sig : S → Int)
    (hadd : ∀ x y, sig (O.csum x y) = sig x + sig y) (hrev : ∀ x, sig (O.rev x) = -sig x) :
    (∀ M, sig M ≠ 0 → O.IsChiral M) ∧
    (∀ M N, sig M ≠ 0 → sig N ≠ 0 →
      ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N))) := by
  refine ⟨fun M hM h => ?_, fun M N hM hN h => ?_⟩
  · have := hrev M
    rw [h] at this
    omega
  · rcases h with h | h
    · have := congrArg sig h
      rw [hadd, hadd, hrev] at this
      omega
    · have := congrArg sig h
      simp only [hadd, hrev] at this
      omega

theorem p3 {S : Type} (O : OrientedManifoldMonoid S)
    (hc : ∀ a b c, O.csum a b = O.csum a c → b = c) :
    ∀ M N, O.IsChiral M → O.IsChiral N →
      ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N)) := by
  intro M N hM hN h
  rcases h with h | h
  · exact hN (hc _ _ _ h).symm
  · rw [O.rev_csum, O.rev_rev, O.csum_comm M N, O.csum_comm (O.rev M) N] at h
    exact hM (hc _ _ _ h).symm

def tbl : Fin 4 → Fin 4 → Fin 4
  | 0, x => x
  | x, 0 => x
  | _, _ => 3

def rv : Fin 4 → Fin 4
  | 1 => 2
  | 2 => 1
  | x => x

def exO : OrientedManifoldMonoid (Fin 4) where
  csum := tbl
  sphere := 0
  rev := rv
  csum_assoc := by decide
  csum_comm := by decide
  sphere_csum := by decide
  rev_rev := by decide
  rev_sphere := by decide
  rev_csum := by decide

theorem lens (p : Nat) (q : Int) (hp : 3 ≤ p) (hg : Nat.gcd p q.natAbs = 1) :
    (LensOrientedEquiv p q (-q) ↔ (q * q + 1) % (p : Int) = 0) := by
  unfold LensOrientedEquiv
  constructor
  · rintro (h | h)
    · exfalso
      have hd : (p : Int) ∣ 2 * q := by
        have := Int.dvd_of_emod_eq_zero h
        rw [show q - -q = 2 * q by omega] at this
        exact this
      rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
      have h2 : p ∣ 2 := Nat.Coprime.dvd_of_dvd_mul_right hg hd
      have := Nat.le_of_dvd (by decide) h2
      omega
    · have hd := Int.dvd_of_emod_eq_zero h
      rw [show q * -q - 1 = -(q * q + 1) by rw [Int.mul_neg]; omega] at hd
      exact Int.emod_eq_zero_of_dvd ((Int.dvd_neg).mp hd)
  · intro h
    right
    have hd := Int.dvd_of_emod_eq_zero h
    rw [show q * -q - 1 = -(q * q + 1) by rw [Int.mul_neg]; omega]
    exact Int.emod_eq_zero_of_dvd ((Int.dvd_neg).mpr hd)

theorem mainProof : type_of% @main := by
  refine ⟨fun O M N => ⟨Or.inr (by rw [O.rev_csum]),
      Or.inr (by rw [O.rev_csum, O.rev_rev])⟩,
    fun O sig hadd hrev => p2 O sig hadd hrev,
    fun O hc => p3 O hc,
    ⟨Fin 4, exO, 1, 1, by unfold OrientedManifoldMonoid.IsChiral; decide,
      by unfold OrientedManifoldMonoid.IsChiral; decide, Or.inl (by decide)⟩,
    ⟨fun p q hp hg => lens p q hp hg, by unfold LensOrientedEquiv; decide,
      by unfold LensOrientedEquiv; decide, by unfold LensOrientedEquiv; decide,
      by unfold LensOrientedEquiv; decide, by unfold LensOrientedEquiv; decide⟩⟩

end OMA.S_mo_195245

theorem OMA.solution : type_of% @OMA.S_mo_195245.main := by
  exact OMA.S_mo_195245.mainProof
