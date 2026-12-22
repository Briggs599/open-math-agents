import OMAStatements.S_arxiv_2511_21014

open OMA.S_arxiv_2511_21014 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_21014.main := by
  intro K A _ _ _ q r hqr x y z h1 h2 h3
  unfold QRelation at h1 h2 h3
  have hw : ∀ w : A, (q * r) • w = w := fun w => by rw [hqr, one_smul]
  have cx : casimir q r x y z * x = x * casimir q r x y z := by
    unfold casimir
    have ix0 := congrArg (fun t => (y) * t) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix0
    have ix1 := congrArg (fun t => (z) * t) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix1
    have ix2 := congrArg (fun t => (x * y) * t) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix2
    have ix3 := congrArg (fun t => t * (y)) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix3
    have ix4 := congrArg (fun t => t * (z)) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix4
    have ix5 := h3
    have ix6 := congrArg (fun t => (x) * (t * (z))) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at ix6
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    linear_combination (norm := module) (-q*r^2 : K) • ix0 +
        (q^2*r : K) • ix1 +
        (-q*r : K) • ix2 +
        (-q^3*r^2 : K) • ix3 +
        (q^2*r^3 : K) • ix4 +
        (q^6*r^2 - q^5*r - q^4*r^4 + q^3*r^3 : K) • ix5 +
        (q^2*r^2 : K) • ix6 +
        (q^7*r - 2*q^5*r^3 + q^3*r^5 : K) • hw (x) +
        (-q^2*r - q : K) • hw (x * (x * (y * z))) +
        (q*r^2 : K) • hw (x * (y * (x * z))) +
        (q^3*r + r^2 : K) • hw (x * (y * y)) +
        (q : K) • hw (x * (y * (z * x))) +
        (q^3*r + q^2 : K) • hw (x * (z * z)) +
        (-q^2*r^2 : K) • hw (y * (x * y)) +
        (-r^2 : K) • hw (y * (y * x)) +
        (-q^6*r + q^4*r^3 + q^3*r^2 - q*r^4 : K) • hw (y * z) +
        (-q^2*r^2 : K) • hw (z * (x * z)) +
        (q^5*r^2 - q^4*r - q^3*r^4 + q^2*r^3 : K) • hw (z * y) +
        (-q^2 : K) • hw (z * (z * x))
  have cy : casimir q r x y z * y = y * casimir q r x y z := by
    unfold casimir
    have iy0 := congrArg (fun t => t * (x)) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy0
    have iy1 := congrArg (fun t => (z) * t) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy1
    have iy2 := congrArg (fun t => (x * y) * t) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy2
    have iy3 := congrArg (fun t => t * (y * z)) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy3
    have iy4 := congrArg (fun t => (x) * t) h1
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy4
    have iy5 := congrArg (fun t => t * (z)) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iy5
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    linear_combination (norm := module) (q^3 : K) • iy0 +
        (-q^3 : K) • iy1 +
        (q^2 : K) • iy2 +
        (-q^2 : K) • iy3 +
        (q^3*r^2 : K) • iy4 +
        (-q^3*r^2 : K) • iy5 +
        (-q^3*r - q^2 : K) • hw (x * (x * y)) +
        (q^2*r^2 : K) • hw (x * (y * x)) +
        (q : K) • hw (x * (y * (z * y))) +
        (q^2 : K) • hw (y * (x * x)) +
        (-q : K) • hw (y * (x * (y * z))) +
        (q^3*r + q^2 : K) • hw (y * (z * z)) +
        (-q^2*r^2 : K) • hw (z * (y * z)) +
        (-q^2 : K) • hw (z * (z * y))
  have cz : casimir q r x y z * z = z * casimir q r x y z := by
    unfold casimir
    have iz0 := congrArg (fun t => t * (x)) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz0
    have iz1 := congrArg (fun t => t * (y)) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz1
    have iz2 := congrArg (fun t => t * (y * z)) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz2
    have iz3 := congrArg (fun t => (x) * t) h2
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz3
    have iz4 := h1
    have iz5 := congrArg (fun t => (y) * t) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz5
    have iz6 := congrArg (fun t => (x) * (t * (z))) h3
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at iz6
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    linear_combination (norm := module) (-q^2*r : K) • iz0 +
        (q*r^2 : K) • iz1 +
        (q*r : K) • iz2 +
        (-q^2*r^3 : K) • iz3 +
        (-q^6*r^2 + q^5*r + q^4*r^4 - q^3*r^3 : K) • iz4 +
        (q^3*r^2 : K) • iz5 +
        (-q^2*r^2 : K) • iz6 +
        (-q^3*r - q^2 : K) • hw (x * (x * z)) +
        (q^6*r - q^4*r^3 - q^3*r^2 + q*r^4 : K) • hw (x * y) +
        (q^2*r + q : K) • hw (x * (y * (z * z))) +
        (q^2*r^2 : K) • hw (x * (z * x)) +
        (-q*r^2 : K) • hw (x * (z * (y * z))) +
        (-q^5*r^2 + q^4*r + q^3*r^4 - q^2*r^3 : K) • hw (y * x) +
        (-q^3*r - r^2 : K) • hw (y * (y * z)) +
        (q^2*r^2 : K) • hw (y * (z * y)) +
        (-q^7*r + 2*q^5*r^3 - q^3*r^5 : K) • hw (z) +
        (q^2 : K) • hw (z * (x * x)) +
        (-q : K) • hw (z * (x * (y * z))) +
        (r^2 : K) • hw (z * (y * y))
  have hx : x ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  have hy : y ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  have hz : z ∈ Algebra.adjoin K ({x, y, z} : Set A) := Algebra.subset_adjoin (by simp)
  refine ⟨?_, ?_⟩
  · unfold casimir
    exact sub_mem (add_mem (add_mem (Subalgebra.smul_mem _ (mul_mem hx hx) _)
      (Subalgebra.smul_mem _ (mul_mem hy hy) _)) (Subalgebra.smul_mem _ (mul_mem hz hz) _))
      (Subalgebra.smul_mem _ (mul_mem hx (mul_mem hy hz)) _)
  · have hle : Algebra.adjoin K ({x, y, z} : Set A) ≤
        Subalgebra.centralizer K {casimir q r x y z} := by
      apply Algebra.adjoin_le
      intro w hw'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      subst hh
      rcases hw' with rfl | rfl | rfl
      · exact cx
      · exact cy
      · exact cz
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have h4 : g ∈ Subalgebra.centralizer K {casimir q r x y z} := hle hg
    rw [Subalgebra.mem_centralizer_iff] at h4
    exact (h4 _ (Set.mem_singleton _)).symm
