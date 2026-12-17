import OMAStatements.S_mo_262667
import Mathlib

/-! Own proof of mo-262667 (lane D164): a coordinate f with f x != 0 bounds the p-divisibility of
m x (p^N > N = |m f x|); the kernel criterion reduces to that bound; the necessity example is
Z with the reductions Z -> Z/p^n and the zero map to the trivial system. -/

namespace OMA.S_mo_262667

theorem part1 {A : Type*} [AddCommGroup A] (p : ℕ)
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n) (hp : 2 ≤ p)
    (hA : HasTorsionFreeCoords A) (hK : IsKummerSystem p H τ κ)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) : ∃ n : ℕ, m • κ n x ≠ 0 := by
  obtain ⟨f, hf⟩ := hA x hx
  have hne : m * f x ≠ 0 := mul_ne_zero hm hf
  refine ⟨(m * f x).natAbs, fun h => ?_⟩
  rw [← map_zsmul] at h
  obtain ⟨b, hb⟩ := (hK.1 _ (m • x)).mp h
  have h1 : ((p ^ (m * f x).natAbs : ℕ) : ℤ) * f b = m * f x := by
    have e := congrArg f hb
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at e
    exact e
  have hdvd : ((p ^ (m * f x).natAbs : ℕ) : ℤ) ∣ m * f x := ⟨f b, h1.symm⟩
  rw [Int.ofNat_dvd_left] at hdvd
  have hpos : 0 < (m * f x).natAbs := Int.natAbs_pos.mpr hne
  have hle := Nat.le_of_dvd hpos hdvd
  have h2 : (m * f x).natAbs < 2 ^ (m * f x).natAbs := Nat.lt_two_pow_self
  have h3 : 2 ^ (m * f x).natAbs ≤ p ^ (m * f x).natAbs := Nat.pow_le_pow_left hp _
  omega

theorem part2 {A : Type*} [AddCommGroup A] (p : ℕ)
    (H G : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, AddCommGroup (G n)]
    (τ : ∀ n, H (n + 1) →+ H n) (σ : ∀ n, G (n + 1) →+ G n)
    (κ : ∀ n, A →+ H n) (ψ : ∀ n, H n →+ G n) (hp : 2 ≤ p)
    (hA : HasTorsionFreeCoords A) (hK : IsKummerSystem p H τ κ)
    (_hψ : ∀ n : ℕ, ∀ h : H (n + 1), σ n (ψ (n + 1) h) = ψ n (τ n h))
    (hlim : ∀ c : ∀ n, H n,
      (∀ n : ℕ, τ n (c (n + 1)) = c n) →
      (∀ n : ℕ, ψ n (c n) = 0) →
      ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℕ, k • c n = 0)
    (x : A) (hx : IsNonTorsion x) (m : ℤ) (hm : m ≠ 0) :
    ∃ n : ℕ, m • ψ n (κ n x) ≠ 0 := by
  by_contra hcon
  have hc : ∀ n, m • ψ n (κ n x) = 0 := fun n => by
    by_contra hn
    exact hcon ⟨n, hn⟩
  obtain ⟨k, hk, hkc⟩ := hlim (fun n => m • κ n x)
    (fun n => by rw [map_zsmul, hK.2 n x])
    (fun n => by rw [map_zsmul]; exact hc n)
  obtain ⟨n, hn⟩ := part1 p H τ κ hp hA hK x hx (k * m) (mul_ne_zero hk hm)
  apply hn
  rw [mul_smul]
  exact hkc n

theorem part3 (p : ℕ) (hp : 2 ≤ p) :
    ∃ (A : Type) (_ : AddCommGroup A) (x : A)
      (H G : ℕ → Type) (_ : ∀ n, AddCommGroup (H n)) (_ : ∀ n, AddCommGroup (G n))
      (τ : ∀ n, H (n + 1) →+ H n) (σ : ∀ n, G (n + 1) →+ G n)
      (κ : ∀ n, A →+ H n) (ψ : ∀ n, H n →+ G n),
      HasTorsionFreeCoords A ∧
      IsNonTorsion x ∧
      IsKummerSystem p H τ κ ∧
      (∀ n : ℕ, ∀ h : H (n + 1), σ n (ψ (n + 1) h) = ψ n (τ n h)) ∧
      (∀ m : ℤ, m ≠ 0 → ∃ n : ℕ, m • κ n x ≠ 0) ∧
      (∀ n : ℕ, ψ n (κ n x) = 0) := by
  let τ : ∀ n, ZMod (p ^ (n + 1)) →+ ZMod (p ^ n) := fun n =>
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom
  let κ : ∀ n, ℤ →+ ZMod (p ^ n) := fun n => (Int.castRingHom (ZMod (p ^ n))).toAddMonoidHom
  have hA : HasTorsionFreeCoords ℤ := by
    intro y hy
    refine ⟨AddMonoidHom.id ℤ, ?_⟩
    have := hy 1 one_ne_zero
    rw [one_smul] at this
    exact this
  have hx : IsNonTorsion (1 : ℤ) := by
    intro m hm
    rw [smul_eq_mul, mul_one]
    exact hm
  have hK : IsKummerSystem p (fun n => ZMod (p ^ n)) τ κ := by
    refine ⟨fun n a => ?_, fun n a => ?_⟩
    · show ((a : ℤ) : ZMod (p ^ n)) = 0 ↔ _
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · rintro ⟨c, hc⟩
        exact ⟨c, by rw [smul_eq_mul, hc]⟩
      · rintro ⟨b, hb⟩
        exact ⟨b, by rw [← hb, smul_eq_mul]⟩
    · show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)))
          ((a : ℤ) : ZMod (p ^ (n + 1))) = ((a : ℤ) : ZMod (p ^ n))
      exact map_intCast _ a
  refine ⟨ℤ, inferInstance, 1, fun n => ZMod (p ^ n), fun _ => PUnit, fun _ => inferInstance,
    fun _ => inferInstance, τ, fun _ => 0, κ, fun _ => 0, hA, hx, hK, fun _ _ => rfl,
    fun m hm => part1 p (fun n => ZMod (p ^ n)) τ κ hp hA hK 1 hx m hm, fun _ => rfl⟩

end OMA.S_mo_262667

theorem OMA.solution : type_of% @OMA.S_mo_262667.main := by
  refine ⟨?_, ?_, fun p hp => OMA.S_mo_262667.part3 p hp⟩
  · intro A _ p H _ τ κ hp hA hK x hx m hm
    exact OMA.S_mo_262667.part1 p H τ κ hp hA hK x hx m hm
  · intro A _ p H G _ _ τ σ κ ψ hp hA hK hψ hlim x hx m hm
    exact OMA.S_mo_262667.part2 p H G τ σ κ ψ hp hA hK hψ hlim x hx m hm
