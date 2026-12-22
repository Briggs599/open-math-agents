import OMAStatements.S_mo_217540
import Mathlib

namespace OMA.P_mo_217540

open OMA.S_mo_217540

variable {R : Type} [CommRing R]

theorem step (A : CommAlgCat.{0} R) (p q : PrimeSpectrum R) (hpq : p ≤ q)
    [hA : IsLocalization q.asIdeal.primeCompl A] :
    IsLocalization p.asIdeal.primeCompl (localizeStep A p) := by
  have hle : p.asIdeal ≤ q.asIdeal := (PrimeSpectrum.asIdeal_le_asIdeal p q).mpr hpq
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) :=
    Set.disjoint_left.mpr fun x hx hxp => hx (hle hxp)
  haveI hP : (p.asIdeal.map (algebraMap R A)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal p.isPrime hdisj
  have hcomap : (p.asIdeal.map (algebraMap R A)).comap (algebraMap R A) = p.asIdeal := by
    first
    | exact IsLocalization.under_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.isPrime hdisj
    | exact IsLocalization.comap_map_of_isPrime_disjoint q.asIdeal.primeCompl A p.asIdeal
        p.isPrime hdisj
  have hS : stepDenominators A p = (p.asIdeal.map (algebraMap R A)).primeCompl :=
    Submonoid.closure_eq (p.asIdeal.map (algebraMap R A)).primeCompl
  letI iA : Algebra A (localizeStep A p) :=
    (inferInstance : Algebra A (Localization (stepDenominators A p)))
  haveI : IsScalarTower R A (localizeStep A p) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization.AtPrime (localizeStep A p) (p.asIdeal.map (algebraMap R A)) :=
    (congrArg (fun M => IsLocalization M (Localization (stepDenominators A p))) hS).mp
      (Localization.isLocalization)
  have key := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    q.asIdeal.primeCompl (localizeStep A p) (p.asIdeal.map (algebraMap R A))
  refine (congrArg (fun M : Submonoid R => IsLocalization M (localizeStep A p)) ?_).mp key
  ext x
  show x ∉ (p.asIdeal.map (algebraMap R A)).comap (algebraMap R A) ↔ x ∉ p.asIdeal
  rw [hcomap]

theorem isLoc : ∀ (qs : List (PrimeSpectrum R)) (p : PrimeSpectrum R),
    (p :: qs).Pairwise (· ≤ ·) → IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs)
  | [], p, _ =>
    (Localization.isLocalization : IsLocalization p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal))
  | q :: qs, p, h => by
    have h' := List.pairwise_cons.mp h
    have hpq : p ≤ q := h'.1 q (by simp)
    haveI := isLoc qs q h'.2
    exact step (iteratedLocalization q qs) p q hpq

end OMA.P_mo_217540

open OMA.P_mo_217540 in
theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs hpair
  haveI := isLoc qs p hpair
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl (OMA.S_mo_217540.iteratedLocalization p qs)
    (Localization.AtPrime p.asIdeal)⟩
