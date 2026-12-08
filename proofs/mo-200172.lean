import OMAStatements.S_mo_200172
import Mathlib

namespace OMA.mo_200172_proof

open OMA.S_mo_200172

theorem main_proof : ∀ s : ℂ, s ^ 2 = -7 →
    (∀ x y z : ℂ, F s y (-x) z = F s x y z) ∧
    (¬ ∃ x y z l : ℂ, (x, y, z) ≠ (0, 0, 0) ∧ F s x y z = 0 ∧
        y = l * x ∧ -x = l * y ∧ z = l * z) ∧
    (∀ x y z l : ℂ, (x, y, z) ≠ (0, 0, 0) → F s x y z = 0 →
        -x = l * x → -y = l * y → z = l * z →
        z = 0 ∧ x ≠ 0 ∧ (y / x) ^ 4 + a s * (y / x) ^ 2 + 1 = 0) ∧
    (∀ t : ℂ, t ^ 4 + a s * t ^ 2 + 1 = 0 → F s 1 t 0 = 0) ∧
    {t : ℂ | t ^ 4 + a s * t ^ 2 + 1 = 0}.ncard = 4 := by
  intro s hs
  have ha2 : a s ≠ 2 := by
    intro h
    unfold a at h
    have h' : s = 7 / 3 := by linear_combination (2 / 3) * h
    rw [h'] at hs
    norm_num at hs
  have ha4 : a s ^ 2 ≠ 4 := by
    intro h
    unfold a at h
    have h' : s = -35 / 9 := by linear_combination (-2 / 9) * h + (1 / 2) * hs
    rw [h'] at hs
    norm_num at hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold F
    ring
  · rintro ⟨x, y, z, l, hne, hF, hy, hx, hz⟩
    subst hy
    by_cases hx0 : x = 0
    · subst hx0
      have hz0 : z ≠ 0 := by
        intro h; apply hne; simp [h]
      apply hz0
      unfold F at hF
      have h4 : z ^ 4 = 0 := by linear_combination hF
      exact pow_eq_zero_iff (by norm_num) |>.1 h4
    · have hl : l ^ 2 = -1 := by
        have h' : (l ^ 2 + 1) * x = 0 := by linear_combination -hx
        have := (mul_eq_zero.1 h').resolve_right hx0
        linear_combination this
      have hz0 : z = 0 := by
        have h' : (1 - l) * z = 0 := by linear_combination hz
        have hl1 : 1 - l ≠ 0 := by
          intro h
          have : l = 1 := by linear_combination -h
          rw [this] at hl
          norm_num at hl
        exact (mul_eq_zero.1 h').resolve_left hl1
      subst hz0
      unfold F at hF
      have h' : x ^ 4 * (2 - a s) = 0 := by
        linear_combination hF + (x ^ 4 * (1 - l ^ 2) - a s * x ^ 4) * hl
      have h2 : (2 - a s) ≠ 0 := by
        intro h; apply ha2; linear_combination -h
      have := (mul_eq_zero.1 h').resolve_right h2
      exact hx0 (pow_eq_zero_iff (by norm_num) |>.1 this)
  · intro x y z l hne hF hx hy hz
    by_cases hl : l = -1
    · subst hl
      have hz0 : z = 0 := by linear_combination hz / 2
      subst hz0
      have hx0 : x ≠ 0 := by
        intro h
        subst h
        apply hne
        unfold F at hF
        have h4 : y ^ 4 = 0 := by linear_combination hF
        have := pow_eq_zero_iff (by norm_num) |>.1 h4
        simp [this]
      refine ⟨rfl, hx0, ?_⟩
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero _ hx0
      have key : (y / x) ^ 4 + a s * (y / x) ^ 2 + 1 = F s x y 0 / x ^ 4 := by
        unfold F
        field_simp
        ring
      rw [key, hF, zero_div]
    · exfalso
      have h1 : 1 + l ≠ 0 := by
        intro h; apply hl; linear_combination h
      have hx0 : x = 0 := by
        have h' : (1 + l) * x = 0 := by linear_combination -hx
        exact (mul_eq_zero.1 h').resolve_left h1
      have hy0 : y = 0 := by
        have h' : (1 + l) * y = 0 := by linear_combination -hy
        exact (mul_eq_zero.1 h').resolve_left h1
      subst hx0 hy0
      have hz0 : z ≠ 0 := by
        intro h; apply hne; simp [h]
      apply hz0
      unfold F at hF
      have h4 : z ^ 4 = 0 := by linear_combination hF
      exact pow_eq_zero_iff (by norm_num) |>.1 h4
  · intro t ht
    unfold F
    linear_combination ht
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (a s ^ 2 - 4) (by norm_num : 0 < 2)
    have hd0 : d ≠ 0 := by
      rintro rfl; apply ha4; linear_combination -hd
    obtain ⟨r1, h1⟩ := IsAlgClosed.exists_pow_nat_eq ((-a s + d) / 2) (by norm_num : 0 < 2)
    obtain ⟨r2, h2⟩ := IsAlgClosed.exists_pow_nat_eq ((-a s - d) / 2) (by norm_num : 0 < 2)
    have hfac : ∀ t : ℂ, t ^ 4 + a s * t ^ 2 + 1 = (t - r1) * (t + r1) * (t - r2) * (t + r2) := by
      intro t
      linear_combination (t ^ 2 - r2 ^ 2) * h1 + (t ^ 2 - (-a s + d) / 2) * h2 + (1 / 4) * hd
    have hset : {t : ℂ | t ^ 4 + a s * t ^ 2 + 1 = 0} = {r1, -r1, r2, -r2} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hfac]
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
      tauto
    have hr1 : r1 ≠ 0 := by
      intro h; rw [h] at h1
      have h4 : (4 : ℂ) = 0 := by linear_combination hd + 2 * (d + a s) * h1
      norm_num at h4
    have hr2 : r2 ≠ 0 := by
      intro h; rw [h] at h2
      have h4 : (4 : ℂ) = 0 := by linear_combination hd - 2 * (d - a s) * h2
      norm_num at h4
    have h12 : r1 ^ 2 ≠ r2 ^ 2 := by
      intro h; apply hd0; linear_combination h - h1 + h2
    have n1 : r1 ≠ -r1 := by
      intro h; apply hr1; linear_combination h / 2
    have n2 : r1 ≠ r2 := by
      intro h; apply h12; rw [h]
    have n3 : r1 ≠ -r2 := by
      intro h; apply h12; rw [h]; ring
    have n4 : -r1 ≠ r2 := by
      intro h; apply h12; rw [← h]; ring
    have n5 : -r1 ≠ -r2 := by
      intro h; apply h12; rw [neg_inj.1 h]
    have n6 : r2 ≠ -r2 := by
      intro h; apply hr2; linear_combination h / 2
    rw [hset, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair n6]
    all_goals
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      first
        | exact ⟨n1, n2, n3⟩
        | exact ⟨n4, n5⟩

end OMA.mo_200172_proof

theorem OMA.solution : type_of% @OMA.S_mo_200172.main := OMA.mo_200172_proof.main_proof
