import OMAStatements.S_mo_265689
import Mathlib

/-!
# Proof of mo-265689

`sumFin` of a function supported at one index is its value there, and `sumFin` of a
function with all values divisible by `m` is divisible by `m`; testing a matrix on basis
vectors gives the entrywise criterion, and coprime divisibility is checked on `natAbs`.
For the Frobenius matrices every identity is a polynomial identity in the entries
(`grind`); the integrality statement follows from `m^2 * (Ψ^2 - t'Ψ + q') = P^2 - tP + q`.
-/

namespace OMA.mo_265689_proof

open OMA.S_mo_265689

theorem sumFin_zero : ∀ (n : Nat) (g : Fin n → Int), (∀ k, g k = 0) → sumFin n g = 0
  | 0, _, _ => rfl
  | n + 1, g, h => by
    show sumFin n (fun i => g i.castSucc) + g (Fin.last n) = 0
    rw [sumFin_zero n _ (fun k => h _), h]; rfl

theorem sumFin_single : ∀ (n : Nat) (g : Fin n → Int) (j : Fin n),
    (∀ k, k ≠ j → g k = 0) → sumFin n g = g j
  | 0, _, j, _ => j.elim0
  | n + 1, g, j, h => by
    show sumFin n (fun i => g i.castSucc) + g (Fin.last n) = g j
    by_cases hj : j.val < n
    · have e : j = (⟨j.val, hj⟩ : Fin n).castSucc := Fin.ext rfl
      rw [sumFin_single n (fun i => g i.castSucc) ⟨j.val, hj⟩ (fun k hk => h _ (by
        intro hc; apply hk; apply Fin.ext; have := congrArg Fin.val hc
        simp only [Fin.val_castSucc] at this; exact this))]
      rw [h (Fin.last n) (by
        intro hc; have := congrArg Fin.val hc; simp only [Fin.val_last] at this; omega)]
      rw [← e]; omega
    · have e : j = Fin.last n := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
      rw [sumFin_zero n _ (fun k => h _ (by
        intro hc; have := congrArg Fin.val hc; rw [e] at this
        simp only [Fin.val_castSucc, Fin.val_last] at this; omega)), e]
      omega

theorem sumFin_dvd (m : Int) : ∀ (n : Nat) (g : Fin n → Int), (∀ k, m ∣ g k) → m ∣ sumFin n g
  | 0, _, _ => Int.dvd_zero m
  | n + 1, g, h => by
    show m ∣ sumFin n (fun i => g i.castSucc) + g (Fin.last n)
    exact Int.dvd_add (sumFin_dvd m n _ (fun k => h _)) (h _)

theorem scale_iff_entries (n : Nat) (m : Int) (hm : m ≠ 0) (F : Fin n → Fin n → Int) :
    (∃ Ψ : Fin n → Fin n → Int, matScale m Ψ = F) ↔ (∀ i j : Fin n, m ∣ F i j) := by
  constructor
  · rintro ⟨Ψ, rfl⟩ i j
    exact ⟨Ψ i j, rfl⟩
  · intro h
    refine ⟨fun i j => F i j / m, ?_⟩
    funext i j
    exact Int.mul_ediv_cancel' (h i j)

theorem vec_iff_entries (n : Nat) (m : Int) (F : Fin n → Fin n → Int) :
    (∀ (v : Fin n → Int) (i : Fin n), m ∣ matVec F v i) ↔ (∀ i j : Fin n, m ∣ F i j) := by
  constructor
  · intro h i j
    have := h (fun k => if k = j then 1 else 0) i
    unfold matVec at this
    rw [sumFin_single n _ j (fun k hk => by simp [hk])] at this
    simpa using this
  · intro h v i
    exact sumFin_dvd m n _ (fun k => Int.dvd_trans (h i k) (Int.dvd_mul_right _ _))

theorem coprime_dvd (m1 m2 : Nat) (hc : Nat.gcd m1 m2 = 1) (x : Int) :
    ((m1 * m2 : Nat) : Int) ∣ x ↔ (m1 : Int) ∣ x ∧ (m2 : Int) ∣ x := by
  rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Int.ofNat_dvd_left]
  constructor
  · intro h
    exact ⟨Nat.dvd_trans (Nat.dvd_mul_right m1 m2) h, Nat.dvd_trans (Nat.dvd_mul_left m2 m1) h⟩
  · rintro ⟨h1, h2⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h1 h2

theorem part3 (P : Mat2) (t q : Int)
    (hP : Mat2.add (Mat2.sub (Mat2.mul P P) (Mat2.smul t P)) (Mat2.smul q Mat2.one) = Mat2.zero) :
    let V := Mat2.sub (Mat2.smul t Mat2.one) P
    Mat2.mul P V = Mat2.smul q Mat2.one ∧
    Mat2.mul V P = Mat2.smul q Mat2.one ∧
    (∀ (a m t' q' : Int) (Ψ : Mat2), m ≥ 1 →
      t - 2 * a = m * t' →
      a * a - t * a + q = m * m * q' →
      Mat2.smul m Ψ = Mat2.sub P (Mat2.smul a Mat2.one) →
      Mat2.add (Mat2.sub (Mat2.mul Ψ Ψ) (Mat2.smul t' Ψ)) (Mat2.smul q' Mat2.one) = Mat2.zero) := by
  obtain ⟨p11, p12, p21, p22⟩ := P
  simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq] at hP
  obtain ⟨e11, e12, e21, e22⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · intro a m t' q' Ψ hm ht hq hΨ
    obtain ⟨x, y, z, w⟩ := Ψ
    simp only [Mat2.sub, Mat2.smul, Mat2.one, Mat2.mk.injEq] at hΨ
    obtain ⟨h1, h2, h3, h4⟩ := hΨ
    have cancel : ∀ g : Int, m * m * g = 0 → g = 0 := by
      intro g hg
      rcases Int.mul_eq_zero.mp hg with h | h
      · rcases Int.mul_eq_zero.mp h with h | h <;> omega
      · exact h
    have q1 : p11 = m * x + a := by rw [Int.mul_one] at h1; omega
    have q2 : p12 = m * y := by rw [Int.mul_zero] at h2; omega
    have q3 : p21 = m * z := by rw [Int.mul_zero] at h3; omega
    have q4 : p22 = m * w + a := by rw [Int.mul_one] at h4; omega
    have qt : t = m * t' + 2 * a := by omega
    have qq : q = m * m * q' - a * a + t * a := by omega
    subst q1 q2 q3 q4 qq
    subst qt
    simp only [Mat2.add, Mat2.sub, Mat2.mul, Mat2.smul, Mat2.one, Mat2.zero, Mat2.mk.injEq]
    refine ⟨cancel _ ?_, cancel _ ?_, cancel _ ?_, cancel _ ?_⟩ <;> grind

end OMA.mo_265689_proof

theorem OMA.solution : type_of% @OMA.S_mo_265689.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m F hm
    have hm' : (m : Int) ≠ 0 := by omega
    rw [OMA.mo_265689_proof.scale_iff_entries n m hm' F, OMA.mo_265689_proof.vec_iff_entries]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro n m1 m2 F h1 h2 hc
    have hm : ((m1 * m2 : Nat) : Int) ≠ 0 := by
      have : 0 < m1 * m2 := Nat.mul_pos h1 h2
      omega
    rw [OMA.mo_265689_proof.scale_iff_entries n _ hm F,
      OMA.mo_265689_proof.scale_iff_entries n _ (by omega) F,
      OMA.mo_265689_proof.scale_iff_entries n _ (by omega) F]
    constructor
    · intro h
      exact ⟨fun i j => ((OMA.mo_265689_proof.coprime_dvd m1 m2 hc _).mp (h i j)).1,
        fun i j => ((OMA.mo_265689_proof.coprime_dvd m1 m2 hc _).mp (h i j)).2⟩
    · rintro ⟨ha, hb⟩ i j
      exact (OMA.mo_265689_proof.coprime_dvd m1 m2 hc _).mpr ⟨ha i j, hb i j⟩
  · exact OMA.mo_265689_proof.part3
  · refine ⟨rfl, rfl, ⟨⟨0, -1, 1, 0⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨x, y, z, w⟩, h⟩
    simp only [OMA.S_mo_265689.Mat2.smul, OMA.S_mo_265689.Mat2.sub, OMA.S_mo_265689.Mat2.one,
      OMA.S_mo_265689.frobE2, OMA.S_mo_265689.Mat2.mk.injEq] at h
    omega
