import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4.H1
  intro k B hk hodd hkB
  have hP : 0 < ∏ q ∈ (range (B + 1)).filter Nat.Prime, q :=
    Finset.prod_pos (fun q hq => (Finset.mem_filter.mp hq).2.pos)
  have hF : k + 1 ≤ Nat.factorial (k + 1) := Nat.self_le_factorial (k + 1)
  have hF2 : Nat.factorial (k + 1) ^ 2 ≤
      Nat.factorial (k + 1) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q) :=
    Nat.le_mul_of_pos_right _ hP
  have hsq : Nat.factorial (k + 1) * 2 ≤ Nat.factorial (k + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hMgt : k + 1 < Nat.factorial (k + 1) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q) := by
    omega
  intro M
  have hMdef : M = Nat.factorial (k + 1) ^ 2 * (∏ q ∈ (range (B + 1)).filter Nat.Prime, q) := rfl
  have hMgt' : k + 1 < M := by rw [hMdef]; exact hMgt
  have hPdvd : ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
    intro p hp hpB
    have hmem : p ∈ (range (B + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    rw [hMdef]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun q => q) hmem) _
  refine ⟨hMgt', ?_, ?_, ?_⟩
  · rw [hMdef]
    exact dvd_mul_right _ _
  · intro p hp hpM
    rw [hMdef] at hpM
    rcases hp.dvd_mul.mp hpM with h1 | h2
    · have h3 : p ∣ Nat.factorial (k + 1) := hp.dvd_of_dvd_pow h1
      have h4 : p ≤ k + 1 := (Nat.Prime.dvd_factorial hp).mp h3
      omega
    · obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h2
      have hq' := Finset.mem_filter.mp hq
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
      have hqB := Finset.mem_range.mp hq'.1
      omega
  · intro t n
    have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hn : n = M * (t + 1) - 1 := rfl
    refine ⟨by omega, ?_⟩
    intro p hp hkp hpB i hik hdvd
    exfalso
    have hpMt : p ∣ M * (t + 1) := Dvd.dvd.mul_right (hPdvd p hp hpB) _
    have hd : p ∣ M * (t + 1) - (n - i) := Nat.dvd_sub hpMt hdvd
    have heq : M * (t + 1) - (n - i) = i + 1 := by omega
    rw [heq] at hd
    have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    have hpk : p = k + 1 := by omega
    obtain ⟨r, hr⟩ := hodd
    have h2 : 2 ∣ p := ⟨r + 1, by omega⟩
    rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 h2) with h | h
    · omega
    · omega
