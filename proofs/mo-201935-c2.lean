import OMAStatements.S_mo_201935_c2
import Mathlib

namespace LV31mo201935

/-- Hensel: if `2` is a square mod an odd prime `p`, it is a square mod every `p ^ n`. -/
theorem two_sq_pp (p : ℕ) [hpf : Fact p.Prime] (hp2 : p ≠ 2) (h2 : IsSquare (2 : ZMod p))
    (n : ℕ) : IsSquare (2 : ZMod (p ^ n)) := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨x0, rfl⟩ := ZMod.intCast_surjective x
  have hx0 : (p : ℤ) ∣ x0 ^ 2 - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx]
    ring
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have hnd : ¬ (p : ℤ) ∣ 2 * x0 := by
    intro hd
    have h2 : (p : ℤ) ∣ 2 := by
      rcases hpZ.dvd_or_dvd hd with h | h
      · exact h
      · have h3 : (p : ℤ) ∣ x0 ^ 2 := dvd_pow h two_ne_zero
        have h4 := dvd_sub h3 hx0
        have e : x0 ^ 2 - (x0 ^ 2 - 2) = 2 := by ring
        rwa [e] at h4
    have h5 : p ∣ 2 := by exact_mod_cast h2
    have hle := Nat.le_of_dvd two_pos h5
    have := hpf.out.two_le
    omega
  have hu : ‖((2 * x0 : ℤ) : ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _)
      (not_lt.1 fun hlt => hnd (PadicInt.norm_intCast_lt_one_iff.1 hlt))
  have hu' : ‖(2 : ℤ_[p]) * (x0 : ℤ_[p])‖ = 1 := by
    have h := hu
    first
    | (rwa [Int.cast_mul, Int.cast_ofNat] at h)
    | (push_cast at h; exact h)
  have hx0' : ‖(x0 : ℤ_[p]) ^ 2 - 2‖ < 1 := by
    have h := PadicInt.norm_intCast_lt_one_iff.2 hx0
    first
    | (rwa [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] at h)
    | (push_cast at h; exact h)
  have hF : ∀ w : ℤ_[p],
      Polynomial.aeval w (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ) = w ^ 2 - 2 := by
    intro w
    first
    | (rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat]; done)
    | (rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; norm_num; done)
    | (simp [map_ofNat]; done)
    | (rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; simp)
  have hF' : ∀ w : ℤ_[p], Polynomial.aeval w
      (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ)) = 2 * w := by
    intro w
    first
    | (rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Nat.cast_ofNat, map_ofNat]; norm_num; done)
    | (rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; norm_num; done)
    | (simp [map_ofNat]; done)
    | (rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; simp [map_ofNat]; done)
    | (rw [map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero, map_mul,
        Polynomial.aeval_C, map_pow, Polynomial.aeval_X]; ring_nf; simp)
  have hnorm : ‖Polynomial.aeval (x0 : ℤ_[p]) (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ)‖ <
      ‖Polynomial.aeval (x0 : ℤ_[p])
        (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℤ))‖ ^ 2 := by
    rw [hF, hF', hu', one_pow]
    exact hx0'
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  rw [hF] at hz
  refine ⟨PadicInt.toZModPow n z, ?_⟩
  have h6 := congrArg (PadicInt.toZModPow n) hz
  rw [map_sub, map_pow, map_ofNat, map_zero] at h6
  linear_combination -h6

/-- `2` is a square modulo every `m` all of whose prime factors are `±1 mod 8`. -/
theorem two_sq_of (m : ℕ) :
    (∀ p, p.Prime → p ∣ m → p % 8 = 1 ∨ p % 8 = 7) → IsSquare (2 : ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro hm
    haveI := Fact.mk hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have := hm 2 Nat.prime_two (dvd_pow_self 2 hn.ne')
      omega
    exact two_sq_pp p hp2 ((ZMod.exists_sq_eq_two_iff hp2).2 (hm p hp (dvd_pow_self p hn.ne'))) n
  | zero =>
    intro hm
    have := hm 2 Nat.prime_two (dvd_zero 2)
    omega
  | one =>
    intro _
    refine ⟨0, ?_⟩
    first
    | decide
    | rfl
    | exact @Subsingleton.elim _ (ZMod.subsingleton_iff.2 rfl) _ _
  | coprime a b _ _ hab iha ihb =>
    intro hm
    obtain ⟨ra, hra⟩ := iha (fun p hp hd => hm p hp (dvd_mul_of_dvd_left hd b))
    obtain ⟨rb, hrb⟩ := ihb (fun p hp hd => hm p hp (dvd_mul_of_dvd_right hd a))
    refine ⟨(ZMod.chineseRemainder hab).symm (ra, rb), (ZMod.chineseRemainder hab).injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, map_ofNat]
    exact Prod.ext (by simpa using hra) (by simpa using hrb)

theorem sqN (x n : ℕ) [NeZero n] :
    IsSquare ((x : ℕ) : ZMod n) ↔ ∃ y : ℕ, y ^ 2 ≡ x [MOD n] := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := ZMod.natCast_zmod_surjective r
    refine ⟨y, (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_⟩
    push_cast
    rw [hr]
    ring
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 hy
    push_cast at h
    rw [← h]
    ring

theorem scale (g x n : ℕ) (hg : 0 < g) (hn : 0 < n) :
    IsSquare (((g ^ 2 * x : ℕ)) : ZMod (g ^ 2 * n)) ↔ IsSquare ((x : ℕ) : ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (g ^ 2 * n) := ⟨(Nat.mul_pos (pow_pos hg 2) hn).ne'⟩
  rw [sqN, sqN]
  constructor
  · rintro ⟨y, hy⟩
    have h1 : g ^ 2 ∣ y ^ 2 :=
      (Nat.ModEq.dvd_iff hy (dvd_mul_right (g ^ 2) n)).2 (dvd_mul_right _ _)
    obtain ⟨z, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 h1
    exact ⟨z, Nat.ModEq.mul_left_cancel' (pow_pos hg 2).ne' (by rw [← mul_pow]; exact hy)⟩
  · rintro ⟨y, hy⟩
    exact ⟨g * y, by rw [mul_pow]; exact Nat.ModEq.mul_left' (g ^ 2) hy⟩

/-- The primitive case. -/
theorem prim (a b c : ℕ) (hc : 0 < c) (hcop : Nat.Coprime a b) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    IsSquare ((a * b : ℕ) : ZMod (c ^ 2)) ↔ ∀ p : ℕ, p.Prime → p ∣ c → p % 8 = 1 := by
  have key : ∀ p, p.Prime → p ∣ c → ¬ p ∣ a ∧ ¬ p ∣ b := by
    intro p hp hpc
    have hpc2 : p ∣ a ^ 2 + b ^ 2 := by
      rw [h]
      exact dvd_pow hpc two_ne_zero
    have hnab : ¬ (p ∣ a ∧ p ∣ b) := by
      rintro ⟨h1, h2⟩
      have h3 := Nat.dvd_gcd h1 h2
      rw [Nat.Coprime.gcd_eq_one hcop] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    constructor
    · intro hpa
      apply hnab
      exact ⟨hpa, hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hpa two_ne_zero)).1 hpc2)⟩
    · intro hpb
      apply hnab
      exact ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow hpb two_ne_zero)).1 hpc2), hpb⟩
  constructor
  · rintro ⟨r, hr⟩ p hp hpc
    haveI := Fact.mk hp
    obtain ⟨hpa, hpb⟩ := key p hp hpc
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, rfl⟩ := hpc
      have ha' : a % 2 = 1 := by omega
      have hb' : b % 2 = 1 := by omega
      obtain ⟨i, rfl⟩ : ∃ i, a = 2 * i + 1 := ⟨a / 2, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ j, b = 2 * j + 1 := ⟨b / 2, by omega⟩
      have e1 : (2 * i + 1) ^ 2 + (2 * j + 1) ^ 2 = 4 * (i * i + i + j * j + j) + 2 := by ring
      have e2 : (2 * k) ^ 2 = 4 * (k * k) := by ring
      rw [e1, e2] at h
      generalize i * i + i + j * j + j = X at h
      generalize k * k = Y at h
      omega
    let φ := ZMod.castHom (dvd_pow hpc two_ne_zero : p ∣ c ^ 2) (ZMod p)
    have hr' : ((a * b : ℕ) : ZMod p) = φ r * φ r := by
      rw [← map_natCast φ, hr, map_mul]
    generalize φ r = y at hr'
    push_cast at hr'
    have hA : (a : ZMod p) ≠ 0 := fun h0 => hpa ((CharP.cast_eq_zero_iff (ZMod p) p a).1 h0)
    have hB : (b : ZMod p) ≠ 0 := fun h0 => hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).1 h0)
    have hc0 : (c : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p c).2 hpc
    have hsum : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have h7 := congrArg (Nat.cast : ℕ → ZMod p) h
      push_cast at h7
      rw [h7, hc0]
      try ring
    have hBB : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hB
    have hneg : IsSquare (-1 : ZMod p) :=
      ⟨(a : ZMod p) * (b : ZMod p)⁻¹, by
        linear_combination (-((b : ZMod p)⁻¹ ^ 2)) * hsum + ((b : ZMod p) * (b : ZMod p)⁻¹ + 1) * hBB⟩
    have hy : y ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr'
      exact mul_ne_zero hA hB hr'
    have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
    have htwo : IsSquare (2 : ZMod p) :=
      ⟨((a : ZMod p) + (b : ZMod p)) * y⁻¹, by
        linear_combination (-(y⁻¹ ^ 2)) * hsum + (-2 * y⁻¹ ^ 2) * hr' + (-2 * (y * y⁻¹ + 1)) * hyy⟩
    have h8 := (ZMod.exists_sq_eq_two_iff hp2).1 htwo
    have h4 := ZMod.exists_sq_eq_neg_one_iff.1 hneg
    omega
  · intro hall
    have hc2 : ¬ 2 ∣ c := fun h2 => by
      have := hall 2 Nat.prime_two h2
      omega
    obtain ⟨s, hs⟩ := two_sq_of (c ^ 2) (fun p hp hd => Or.inl (hall p hp (hp.dvd_of_dvd_pow hd)))
    have hcop2 : Nat.Coprime 2 (c ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hc2)
    have h2u : IsUnit (2 : ZMod (c ^ 2)) := by
      have h9 := (ZMod.isUnit_iff_coprime 2 (c ^ 2)).2 hcop2
      exact_mod_cast h9
    have hsi : s * (s * ↑h2u.unit⁻¹) = 1 := by
      rw [← mul_assoc, ← hs]
      exact h2u.mul_val_inv
    generalize s * ↑h2u.unit⁻¹ = si at hsi
    have hsum : (a : ZMod (c ^ 2)) ^ 2 + (b : ZMod (c ^ 2)) ^ 2 = 0 := by
      have h7 := congrArg (Nat.cast : ℕ → ZMod (c ^ 2)) h
      push_cast at h7
      rw [h7]
      exact_mod_cast ZMod.natCast_self (c ^ 2)
    refine ⟨((a : ZMod (c ^ 2)) + (b : ZMod (c ^ 2))) * si, ?_⟩
    push_cast
    linear_combination (-(si ^ 2)) * hsum + (-((a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) * si ^ 2)) * hs
      - ((a : ZMod (c ^ 2)) * (b : ZMod (c ^ 2)) * (1 + s * si)) * hsi

end LV31mo201935

open LV31mo201935 in
theorem OMA.solution : type_of% @OMA.S_mo_201935_c2.main := by
  intro a b c hc h
  obtain ⟨g, a', b', c', hg, hcop, ha, hb, hc', hgd⟩ : ∃ g a' b' c' : ℕ, 0 < g ∧ Nat.Coprime a' b' ∧
      a = g * a' ∧ b = g * b' ∧ c = g * c' ∧ c / Nat.gcd a b = c' := by
    have hg : 0 < Nat.gcd a b := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [Nat.gcd_eq_zero_iff] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have h1 : c ^ 2 = 0 := by
        first
        | (rw [← h]; ring)
        | (rw [← h])
        | nlinarith [h]
        | simp_all
      exact absurd h1 (pow_pos hc 2).ne'
    have hgc : Nat.gcd a b ∣ c := by
      apply (Nat.pow_dvd_pow_iff two_ne_zero).1
      rw [← h]
      exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a b) 2)
        (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a b) 2)
    exact ⟨Nat.gcd a b, a / Nat.gcd a b, b / Nat.gcd a b, c / Nat.gcd a b, hg,
      Nat.coprime_div_gcd_div_gcd hg, (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm, (Nat.mul_div_cancel' hgc).symm, rfl⟩
  rw [hgd]
  subst ha hb hc'
  have hc0 : 0 < c' := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have h' : a' ^ 2 + b' ^ 2 = c' ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    calc g ^ 2 * (a' ^ 2 + b' ^ 2) = (g * a') ^ 2 + (g * b') ^ 2 := by ring
      _ = (g * c') ^ 2 := h
      _ = g ^ 2 * c' ^ 2 := by ring
  rw [show g * a' * (g * b') = g ^ 2 * (a' * b') by ring, show (g * c') ^ 2 = g ^ 2 * c' ^ 2 by ring,
    scale g (a' * b') (c' ^ 2) hg (pow_pos hc0 2)]
  exact prim a' b' c' hc0 hcop h'
