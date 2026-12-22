import OMAStatements.S_mo_251029
import Mathlib

/-!
# Proof of mo-251029

1–2. The convolution square of `t + t^p` has coefficient sum `[d = 2] + 2 [d = p+1] + [d = 2p]`
   (computed by summing `T j * T (d - j)` where `T` is the indicator of `{1, p}`); scaling by
   `p - 1 ≡ -1` and reducing mod `p` gives the stated coefficients. `k * k - k` is even.
3. If `k ≠ 0`, take a prime `p ∣ 2|k| + 1`; it is odd and does not divide `k`, but the
   hypothesis at `p` and linear independence give `k mod p = 0`.
4. `q⁻¹ = (num · den) / num²` is an inverse of `q`; powers multiply componentwise.
-/

namespace OMA.mo_251029_proof

open OMA.S_mo_251029

theorem natSum_succ (k : Nat) (f : Nat → Nat) : natSum (k + 1) f = natSum k f + f k := rfl

theorem T_eq (p x : Nat) (hp : 2 ≤ p) :
    steenrodT p x = if x = 1 ∨ x = p then 1 else 0 := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  unfold steenrodT
  rw [h1]
  by_cases a : x = 1
  · simp [a]
  · by_cases b : x = p
    · simp [a, b]
    · simp [a, b]

theorem sumT (p n : Nat) (hp : 2 ≤ p) : ∀ k, k ≤ n + 1 →
    natSum k (fun j => steenrodT p j * steenrodT p (n - j)) =
      (if 1 < k then steenrodT p (n - 1) else 0) + (if p < k then steenrodT p (n - p) else 0)
  | 0, _ => by simp [natSum]
  | k + 1, hk => by
    rw [natSum_succ, sumT p n hp k (by omega), T_eq p k hp]
    by_cases a : k = 1
    · subst a
      have c1 : ¬ p < 1 := by omega
      have c2 : ¬ p < 1 + 1 := by omega
      simp [c1, c2]
    · by_cases b : k = p
      · subst b
        have c1 : 1 < k := by omega
        have c2 : 1 < k + 1 := by omega
        simp [a, c1, c2]
      · have c1 : (1 < k + 1) = (1 < k) := by
          apply propext; omega
        have c2 : (p < k + 1) = (p < k) := by
          apply propext; omega
        simp [a, b, c1, c2]

/-- The coefficient sum `V(d)` of `(t + t^p)^2`. -/
theorem U_eq (p d : Nat) (hp : 2 ≤ p) :
    steenrodU p d = ((p - 1) *
      (((if 1 < d + 1 then steenrodT p (d - 1) else 0) +
        (if p < d + 1 then steenrodT p (d - p) else 0)) % p)) % p := by
  unfold steenrodU polyScaleMod polyMulMod
  rw [sumT p d hp (d + 1) (Nat.le_refl _)]

theorem part1 (p : Nat) (hp : 3 ≤ p) :
    steenrodU p 2 = p - 1 ∧
      steenrodU p (p + 1) = p - 2 ∧
      steenrodU p (p + 1) ≠ 0 ∧
      steenrodU p (2 * p) = p - 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ p + 1 → d ≠ 2 * p → steenrodU p d = 0) := by
  have hp2 : 2 ≤ p := by omega
  have m1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have m1' : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % p = 2 := Nat.mod_eq_of_lt (by omega)
  have m22 : ((p - 1) * 2) % p = p - 2 := by
    have e : (p - 1) * 2 = (p - 2) + p := by omega
    rw [e, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  have v2 : steenrodU p 2 = p - 1 := by
    rw [U_eq p 2 hp2, T_eq p _ hp2]
    have c1 : ¬ p < 2 + 1 := by omega
    have c2 : (2 - 1 = 1 ∨ 2 - 1 = p) := Or.inl rfl
    simp [c1, m1', m1]
  have vp : steenrodU p (p + 1) = p - 2 := by
    rw [U_eq p (p + 1) hp2, T_eq p _ hp2, T_eq p _ hp2]
    have c1 : 1 < p + 1 + 1 := by omega
    have c2 : p < p + 1 + 1 := by omega
    have c3 : p + 1 - 1 = p := by omega
    have c4 : p + 1 - p = 1 := by omega
    simp [c1, c2, c3, c4, m2, m22]
  refine ⟨v2, vp, ?_, ?_, ?_⟩
  · rw [vp]; omega
  · rw [U_eq p (2 * p) hp2, T_eq p _ hp2, T_eq p _ hp2]
    repeat' split
    all_goals first | omega | simp_all
  · intro d h2 hp1 h2p
    rw [U_eq p d hp2, T_eq p _ hp2, T_eq p _ hp2]
    repeat' split
    all_goals first | omega | simp

theorem part2a :
    steenrodU 2 2 = 1 ∧ steenrodU 2 4 = 1 ∧
      (∀ d : Nat, d ≠ 2 → d ≠ 4 → steenrodU 2 d = 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro d h2 h4
  rw [U_eq 2 d (Nat.le_refl _), T_eq 2 _ (Nat.le_refl _), T_eq 2 _ (Nat.le_refl _)]
  repeat' split
  all_goals first | omega | simp

end OMA.mo_251029_proof

namespace OMA.mo_251029_proof

open OMA.S_mo_251029

theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  by_cases h : IsPrime m
  · exact ⟨m, h, Nat.dvd_refl m⟩
  · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
      apply Classical.byContradiction
      intro hne
      apply h
      refine ⟨hm, fun d hd => ?_⟩
      apply Classical.byContradiction
      intro hd2
      exact hne ⟨d, hd, fun e => hd2 (Or.inl e), fun e => hd2 (Or.inr e)⟩
    obtain ⟨d, hd, hd1, hdm⟩ := hex
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [Nat.zero_dvd] at hd
      omega
    have hle := Nat.le_of_dvd (by omega) hd
    have hlt : d < m := by omega
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd d (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpd hd⟩
termination_by m

theorem part3 (k : Int)
    (H : ∀ p : Nat, IsPrime p → p % 2 = 1 →
      ∃ (M : ModFp p) (x1 x2 : M.Carrier),
        PairLinIndep M x1 x2 ∧
          M.smul (intModNat k p) x1 =
            M.smul ((steenrodU p (p + 1) * (intModNat k p) ^ ((p + 1) / 2)) % p) x2) :
    k = 0 ∧ ∀ m : Nat, 1 ≤ m → k ^ m = 0 := by
  have hk : k = 0 := by
    apply Classical.byContradiction
    intro hk0
    have hN : 2 ≤ 2 * k.natAbs + 1 := by
      have := Int.natAbs_pos.2 hk0
      omega
    obtain ⟨p, hp, hpd⟩ := exists_prime_dvd _ hN
    have hp2 := hp.1
    have hodd : p % 2 = 1 := by
      apply Classical.byContradiction
      intro hev
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_trans h2p hpd
      omega
    obtain ⟨M, x1, x2, hind, heq⟩ := H p hp hodd
    have h0 := (hind _ _ heq).1
    have hpos : (0 : Int) < p := by omega
    have hnn : 0 ≤ k % (p : Int) := Int.emod_nonneg k (by omega)
    have hlt : k % (p : Int) < p := Int.emod_lt_of_pos k hpos
    have hkm : k % (p : Int) = 0 := by
      unfold intModNat at h0
      have h1 : ((k % (p : Int)).toNat : Int) = k % p := Int.toNat_of_nonneg hnn
      have h2 : (k % (p : Int)).toNat < p := by omega
      rw [Nat.mod_eq_of_lt h2] at h0
      omega
    have hdvd : (p : Int) ∣ k := Int.dvd_of_emod_eq_zero hkm
    have hdvd' : p ∣ k.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 hdvd
      simpa using this
    have h3 : p ∣ 2 * k.natAbs := Nat.dvd_trans hdvd' (Nat.dvd_mul_left _ 2)
    have h4 : p ∣ 1 := (Nat.dvd_add_right h3).1 hpd
    have := Nat.le_of_dvd (by omega) h4
    omega
  refine ⟨hk, fun m hm => ?_⟩
  subst hk
  cases m with
  | zero => omega
  | succ m => simp [Int.pow_succ]

end OMA.mo_251029_proof

theorem OMA.mo_251029_proof.part2b (k : Int) : (k * k - k) % 2 = 0 := by
  rw [Int.sub_emod, Int.mul_emod]
  rcases Int.emod_two_eq k with h | h <;> rw [h] <;> decide

namespace OMA.mo_251029_proof

open OMA.S_mo_251029

theorem ratPow_num (r : RatPair) : ∀ m : Nat, (ratPow r m).num = r.num ^ m
  | 0 => by simp [ratPow]
  | m + 1 => by
    show (ratPow r m).num * r.num = r.num ^ (m + 1)
    rw [ratPow_num r m, pow_succ]

theorem ratPow_den (r : RatPair) : ∀ m : Nat, (ratPow r m).den = r.den ^ m
  | 0 => by simp [ratPow]
  | m + 1 => by
    show (ratPow r m).den * r.den = r.den ^ (m + 1)
    rw [ratPow_den r m, pow_succ]

theorem part4 (q : RatPair) (hq : q.num ≠ 0) :
    ∃ qInv : RatPair, ∀ (m : Nat) (c : RatPair),
      ratEq (ratMul (ratPow qInv m) (ratMul (ratPow q m) c)) c ∧
        ratEq (ratMul (ratPow q m) (ratMul (ratPow qInv m) c)) c := by
  have hpos : 0 < q.num.natAbs * q.num.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.2 hq) (Int.natAbs_pos.2 hq)
  refine ⟨⟨q.num * q.den, q.num.natAbs * q.num.natAbs, hpos⟩, fun m c => ?_⟩
  constructor
  · unfold ratEq
    simp only [ratMul, ratPow_num, ratPow_den, Nat.cast_mul, Nat.cast_pow,
      Int.natAbs_mul_self']
    ring
  · unfold ratEq
    simp only [ratMul, ratPow_num, ratPow_den, Nat.cast_mul, Nat.cast_pow,
      Int.natAbs_mul_self']
    ring

end OMA.mo_251029_proof

theorem OMA.solution : type_of% @OMA.S_mo_251029.main :=
  ⟨fun p hp hodd => OMA.mo_251029_proof.part1 p (by have := hp.1; omega),
    ⟨OMA.mo_251029_proof.part2a.1, OMA.mo_251029_proof.part2a.2.1,
      OMA.mo_251029_proof.part2a.2.2, OMA.mo_251029_proof.part2b⟩,
    OMA.mo_251029_proof.part3, OMA.mo_251029_proof.part4⟩
