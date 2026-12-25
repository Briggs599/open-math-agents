import OMAStatements.S_arxiv_2511_21014
import Mathlib

namespace OMA.P_arxiv_2511_21014

open OMA.S_arxiv_2511_21014

theorem comm_x {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (q r : K) (hqr : q * r = 1)
    (x y z : A) (h1 : q • (x * y) - r • (y * x) = (q ^ 2 - r ^ 2) • z)
    (h2 : q • (z * x) - r • (x * z) = (q ^ 2 - r ^ 2) • y)
    (h3 : q • (y * z) - r • (z * y) = (q ^ 2 - r ^ 2) • x) :
    x * casimir q r x y z = casimir q r x y z * x := by
  have e1 : q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z = 0 := sub_eq_zero.mpr h1
  have e2 : q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y = 0 := sub_eq_zero.mpr h2
  have e3 : q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x = 0 := sub_eq_zero.mpr h3
  have e0 : q * r - 1 = 0 := sub_eq_zero.mpr hqr
  have key : x * casimir q r x y z - casimir q r x y z * x =
      (q*r : K) • ((x * y) * (q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y)) +
      (-q^2*r^2 : K) • ((x) * (q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z) * (z)) +
      (-q^2*r : K) • ((z) * (q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y)) +
      (-q^6*r^2 + q^5*r + q^4*r^4 - q^3*r^3 : K) • ((q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x)) +
      (-q^2*r^3 : K) • ((q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y) * (z)) +
      (q*r^2 : K) • ((y) * (q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z)) +
      (q^3*r^2 : K) • ((q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z) * (y)) +
      (-q : K) • ((q * r - 1) • (x * (y * (z * x)))) +
      (-q*r^2 : K) • ((q * r - 1) • (x * (y * (x * z)))) +
      (q^2 : K) • ((q * r - 1) • (z * (z * x))) +
      (-q^5*r^2 + q^4*r + q^3*r^4 - q^2*r^3 : K) • ((q * r - 1) • (z * y)) +
      (q^2*r^2 : K) • ((q * r - 1) • (z * (x * z))) +
      (r^2 : K) • ((q * r - 1) • (y * (y * x))) +
      (q^2*r^2 : K) • ((q * r - 1) • (y * (x * y))) +
      (-q^7*r + 2*q^5*r^3 - q^3*r^5 : K) • ((q * r - 1) • (x)) +
      (q^6*r - q^4*r^3 - q^3*r^2 + q*r^4 : K) • ((q * r - 1) • (y * z)) +
      (q^2*r + q : K) • ((q * r - 1) • (x * (x * (y * z)))) +
      (-q^3*r - q^2 : K) • ((q * r - 1) • (x * (z * z))) +
      (-q^3*r - r^2 : K) • ((q * r - 1) • (x * (y * y))) := by
    simp only [casimir, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one]
    module
  rw [e1, e2, e3, e0] at key
  simp only [mul_zero, zero_mul, smul_zero, zero_smul, add_zero, zero_add] at key
  exact sub_eq_zero.mp key

theorem comm_y {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (q r : K) (hqr : q * r = 1)
    (x y z : A) (h1 : q • (x * y) - r • (y * x) = (q ^ 2 - r ^ 2) • z)
    (h2 : q • (z * x) - r • (x * z) = (q ^ 2 - r ^ 2) • y)
    (h3 : q • (y * z) - r • (z * y) = (q ^ 2 - r ^ 2) • x) :
    y * casimir q r x y z = casimir q r x y z * y := by
  have e1 : q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z = 0 := sub_eq_zero.mpr h1
  have e2 : q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y = 0 := sub_eq_zero.mpr h2
  have e3 : q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x = 0 := sub_eq_zero.mpr h3
  have e0 : q * r - 1 = 0 := sub_eq_zero.mpr hqr
  have key : y * casimir q r x y z - casimir q r x y z * y =
      (-q^2 : K) • ((x * y) * (q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x)) +
      (-q^3*r^2 : K) • ((x) * (q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z)) +
      (q^3 : K) • ((z) * (q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x)) +
      (q^3*r^2 : K) • ((q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x) * (z)) +
      (q^2 : K) • ((q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z) * (y * z)) +
      (-q^3 : K) • ((q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z) * (x)) +
      (-q : K) • ((q * r - 1) • (x * (y * (z * y)))) +
      (-q^2*r^2 : K) • ((q * r - 1) • (x * (y * x))) +
      (q^2 : K) • ((q * r - 1) • (z * (z * y))) +
      (q^2*r^2 : K) • ((q * r - 1) • (z * (y * z))) +
      (q : K) • ((q * r - 1) • (y * (x * (y * z)))) +
      (-q^2 : K) • ((q * r - 1) • (y * (x * x))) +
      (q^3*r + q^2 : K) • ((q * r - 1) • (x * (x * y))) +
      (-q^3*r - q^2 : K) • ((q * r - 1) • (y * (z * z))) := by
    simp only [casimir, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one]
    module
  rw [e1, e3, e0] at key
  simp only [mul_zero, zero_mul, smul_zero, zero_smul, add_zero, zero_add] at key
  exact sub_eq_zero.mp key

theorem comm_z {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (q r : K) (hqr : q * r = 1)
    (x y z : A) (h1 : q • (x * y) - r • (y * x) = (q ^ 2 - r ^ 2) • z)
    (h2 : q • (z * x) - r • (x * z) = (q ^ 2 - r ^ 2) • y)
    (h3 : q • (y * z) - r • (z * y) = (q ^ 2 - r ^ 2) • x) :
    z * casimir q r x y z = casimir q r x y z * z := by
  have e1 : q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z = 0 := sub_eq_zero.mpr h1
  have e2 : q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y = 0 := sub_eq_zero.mpr h2
  have e3 : q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x = 0 := sub_eq_zero.mpr h3
  have e0 : q * r - 1 = 0 := sub_eq_zero.mpr hqr
  have key : z * casimir q r x y z - casimir q r x y z * z =
      (-q*r : K) • ((q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y) * (y * z)) +
      (q^2*r^2 : K) • ((x) * (q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x) * (z)) +
      (-q*r^2 : K) • ((q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x) * (y)) +
      (-q^3*r^2 : K) • ((y) * (q • (y * z) - r • (z * y) - (q ^ 2 - r ^ 2) • x)) +
      (q^6*r^2 - q^5*r - q^4*r^4 + q^3*r^3 : K) • ((q • (x * y) - r • (y * x) - (q ^ 2 - r ^ 2) • z)) +
      (q^2*r : K) • ((q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y) * (x)) +
      (q^2*r^3 : K) • ((x) * (q • (z * x) - r • (x * z) - (q ^ 2 - r ^ 2) • y)) +
      (q : K) • ((q * r - 1) • (z * (x * (y * z)))) +
      (q*r^2 : K) • ((q * r - 1) • (x * (z * (y * z)))) +
      (-r^2 : K) • ((q * r - 1) • (z * (y * y))) +
      (-q^2*r^2 : K) • ((q * r - 1) • (y * (z * y))) +
      (q^5*r^2 - q^4*r - q^3*r^4 + q^2*r^3 : K) • ((q * r - 1) • (y * x)) +
      (-q^2 : K) • ((q * r - 1) • (z * (x * x))) +
      (-q^2*r^2 : K) • ((q * r - 1) • (x * (z * x))) +
      (-q^2*r - q : K) • ((q * r - 1) • (x * (y * (z * z)))) +
      (q^3*r + r^2 : K) • ((q * r - 1) • (y * (y * z))) +
      (q^3*r + q^2 : K) • ((q * r - 1) • (x * (x * z))) +
      (-q^6*r + q^4*r^3 + q^3*r^2 - q*r^4 : K) • ((q * r - 1) • (x * y)) +
      (q^7*r - 2*q^5*r^3 + q^3*r^5 : K) • ((q * r - 1) • (z)) := by
    simp only [casimir, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul, neg_mul, mul_neg, smul_neg, one_mul, mul_one]
    module
  rw [e1, e2, e3, e0] at key
  simp only [mul_zero, zero_mul, smul_zero, zero_smul, add_zero, zero_add] at key
  exact sub_eq_zero.mp key

end OMA.P_arxiv_2511_21014

open OMA.S_arxiv_2511_21014 OMA.P_arxiv_2511_21014 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_21014.main := by
  intro K A _ _ _ q r hqr x y z H1 H2 H3
  have h1 : q • (x * y) - r • (y * x) = (q ^ 2 - r ^ 2) • z := H1
  have h2 : q • (z * x) - r • (x * z) = (q ^ 2 - r ^ 2) • y := H2
  have h3 : q • (y * z) - r • (z * y) = (q ^ 2 - r ^ 2) • x := H3
  have hx : x ∈ Algebra.adjoin K ({x, y, z} : Set A) := by
    exact Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin K ({x, y, z} : Set A) := by
    exact Algebra.subset_adjoin (by simp)
  have hz : z ∈ Algebra.adjoin K ({x, y, z} : Set A) := by
    exact Algebra.subset_adjoin (by simp)
  have cx := comm_x q r hqr x y z h1 h2 h3
  have cy := comm_y q r hqr x y z h1 h2 h3
  have cz := comm_z q r hqr x y z h1 h2 h3
  refine ⟨?_, ?_⟩
  · unfold casimir
    exact Subalgebra.sub_mem _
      (Subalgebra.add_mem _
        (Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hx hx) _)
          (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hy hy) _))
        (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hz hz) _))
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hx (Subalgebra.mul_mem _ hy hz)) _)
  · have hle : Algebra.adjoin K ({x, y, z} : Set A) ≤
        Subalgebra.centralizer K ({casimir q r x y z} : Set A) := by
      apply Algebra.adjoin_le
      intro t ht
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      rw [hc]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with h | h | h
      · rw [h]; exact cx.symm
      · rw [h]; exact cy.symm
      · rw [h]; exact cz.symm
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have hg' := hle hg
    rw [Subalgebra.mem_centralizer_iff] at hg'
    exact (hg' _ (Set.mem_singleton _)).symm
