import OMAStatements.S_mo_383501
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions

open OMA.S_mo_383501 in
theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  intro A B M _ _ _ _ _ _ C _ _ p j r d h z u act hsurj hker hdz hhz hrj hmul hadj hu hact
  classical
  -- every `r a` is a constant plus a multiple of `h`
  have decomp : ∀ a : A, ∃ (c : ℚ) (s : B), r a = algebraMap ℚ B c + h * s := by
    intro a
    have ha := hadj a
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 ha
    refine ⟨q.coeff 0, Polynomial.aeval h q.divX, ?_⟩
    rw [← hq]
    conv_lhs => rw [← Polynomial.X_mul_divX_add q]
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    ring
  have kerj : ∀ b : B, d b = 0 → p (j b) = 0 := fun b hb => (hker _).2 ⟨b, hb, rfl⟩
  have dsmul : ∀ (c : ℚ) (b : B), d (algebraMap ℚ B c * b) = c * d b := by
    intro c b
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  -- right well-definedness
  have W1 : ∀ a, Normalized r a → ∀ b b', p b = p b' → p (a * b) = p (a * b') := by
    intro a ⟨c, hc⟩ b b' hbb
    obtain ⟨b0, hb0, hjb⟩ := (hker (b - b')).1 (by rw [map_sub, hbb, sub_self])
    have e : a * (b - b') = j (algebraMap ℚ B c * b0) := by rw [← hjb, hmul, hc]
    have h0 : p (a * (b - b')) = 0 := by
      rw [e]; exact kerj _ (by rw [dsmul, hb0, mul_zero])
    rw [mul_sub, map_sub, sub_eq_zero] at h0
    exact h0
  -- left well-definedness
  have W2 : ∀ a a', Normalized r a → Normalized r a' → p a = p a' → ∀ b, p (a * b) = p (a' * b) := by
    intro a a' ⟨c, hc⟩ ⟨c', hc'⟩ haa b
    obtain ⟨b1, hb1, hjb⟩ := (hker (a - a')).1 (by rw [map_sub, haa, sub_self])
    have hr : h * b1 = algebraMap ℚ B (c - c') := by
      rw [← hrj, hjb, map_sub, hc, hc', map_sub]
    have hcc : c - c' = 0 := by
      have e1 : algebraMap ℚ B (c - c') * z = 0 := by
        rw [← hr, mul_comm h b1, mul_assoc, hhz, mul_zero]
      have e2 := congrArg d e1
      rw [dsmul, hdz, mul_one, map_zero] at e2
      exact e2
    have hb10 : h * b1 = 0 := by rw [hr, hcc, map_zero]
    obtain ⟨c'', s, hs⟩ := decomp b
    have e : (a - a') * b = j (algebraMap ℚ B c'' * b1) := by
      rw [← hjb, mul_comm, hmul, hs, add_mul, mul_comm h s, mul_assoc, hb10, mul_zero, add_zero]
    have h0 : p ((a - a') * b) = 0 := by
      rw [e]; exact kerj _ (by rw [dsmul, hb1, mul_zero])
    rw [sub_mul, map_sub, sub_eq_zero] at h0
    exact h0
  -- normalized lifts
  have part1 : ∀ x, ∃ a, p a = x ∧ Normalized r a := by
    intro x
    obtain ⟨a0, ha0⟩ := hsurj x
    obtain ⟨c, s, hs⟩ := decomp a0
    let b : B := s - algebraMap ℚ B (d s) * z
    have hdb : d b = 0 := by
      show d (s - algebraMap ℚ B (d s) * z) = 0
      rw [map_sub, dsmul, hdz, mul_one, sub_self]
    refine ⟨a0 - j b, ?_, c, ?_⟩
    · rw [map_sub, kerj b hdb, sub_zero, ha0]
    · rw [map_sub, hrj, hs]
      show algebraMap ℚ B c + h * s - h * (s - algebraMap ℚ B (d s) * z) = algebraMap ℚ B c
      rw [mul_sub, mul_comm (algebraMap ℚ B (d s)) z, ← mul_assoc, hhz, zero_mul, sub_zero]
      ring
  refine ⟨part1, ?_⟩
  choose lift hlift using part1
  choose pre hpre using hsurj
  have norm_mul : ∀ a a', Normalized r a → Normalized r a' → Normalized r (a * a') := by
    intro a a' ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]⟩
  have norm_one : Normalized r (1 : A) := ⟨1, by rw [map_one, map_one]⟩
  let μ : M → M → M := fun x y => p (lift x * pre y)
  have key : ∀ a, Normalized r a → ∀ b, μ (p a) (p b) = p (a * b) := by
    intro a ha b
    show p (lift (p a) * pre (p b)) = p (a * b)
    rw [W2 (lift (p a)) a (hlift (p a)).2 ha (hlift (p a)).1 (pre (p b))]
    exact W1 a ha _ _ (hpre (p b))
  have ex : ∀ x y, μ x y = p (lift x * pre y) := fun _ _ => rfl
  refine ⟨μ, ⟨key, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    calc μ (p 1) x = μ (p 1) (p (pre x)) := by rw [hpre x]
      _ = p (1 * pre x) := key 1 norm_one _
      _ = x := by rw [one_mul, hpre x]
  · intro x y
    calc μ x y = μ (p (lift x)) (p (lift y)) := by rw [(hlift x).1, (hlift y).1]
      _ = p (lift x * lift y) := key _ (hlift x).2 _
      _ = p (lift y * lift x) := by rw [mul_comm]
      _ = μ (p (lift y)) (p (lift x)) := (key _ (hlift y).2 _).symm
      _ = μ y x := by rw [(hlift x).1, (hlift y).1]
  · intro x y w
    calc μ (μ x y) w = μ (μ (p (lift x)) (p (lift y))) (p (pre w)) := by
          rw [(hlift x).1, (hlift y).1, hpre w]
      _ = μ (p (lift x * lift y)) (p (pre w)) := by rw [key _ (hlift x).2]
      _ = p (lift x * lift y * pre w) := key _ (norm_mul _ _ (hlift x).2 (hlift y).2) _
      _ = p (lift x * (lift y * pre w)) := by rw [mul_assoc]
      _ = μ (p (lift x)) (p (lift y * pre w)) := (key _ (hlift x).2 _).symm
      _ = μ (p (lift x)) (μ (p (lift y)) (p (pre w))) := by rw [key _ (hlift y).2]
      _ = μ x (μ y w) := by rw [(hlift x).1, (hlift y).1, hpre w]
  · intro x y w
    calc μ x (y + w) = μ (p (lift x)) (p (pre y + pre w)) := by
          rw [(hlift x).1, map_add, hpre y, hpre w]
      _ = p (lift x * (pre y + pre w)) := key _ (hlift x).2 _
      _ = p (lift x * pre y) + p (lift x * pre w) := by rw [mul_add, map_add]
      _ = μ x y + μ x w := rfl
  · intro x q y
    calc μ x (q • y) = μ (p (lift x)) (p (q • pre y)) := by rw [(hlift x).1, map_smul, hpre y]
      _ = p (lift x * (q • pre y)) := key _ (hlift x).2 _
      _ = q • p (lift x * pre y) := by rw [mul_smul_comm, map_smul]
      _ = q • μ x y := rfl
  · intro c y
    calc μ (p (u c)) y = μ (p (u c)) (p (pre y)) := by rw [hpre y]
      _ = p (u c * pre y) := key _ (hu c) _
      _ = act c y := by rw [hact, hpre y]
  · rintro μ' ⟨hμ', -⟩
    funext x y
    calc μ' x y = μ' (p (lift x)) (p (pre y)) := by rw [(hlift x).1, hpre y]
      _ = p (lift x * pre y) := hμ' _ (hlift x).2 _
      _ = μ x y := rfl
