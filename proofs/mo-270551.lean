import OMAStatements.S_mo_270551

namespace OMA.Y2Aux_mo_270551
open OMA.S_mo_270551
theorem le_sum_of_mem {α : Type*} (g : α → ℕ) (l : List α) {a : α} (ha : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst h; omega
    · have := ih h; omega

theorem add_le_sum_of_mem {α : Type*} [DecidableEq α] (g : α → ℕ) (l : List α) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hab : b ≠ a) :
    g a + g b ≤ (l.map g).sum := by
  have hp := List.perm_cons_erase ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne hab).mpr hb
  rw [(hp.map g).sum_eq]
  simp only [List.map_cons, List.sum_cons]
  have := le_sum_of_mem g (l.erase a) hb'
  omega

end OMA.Y2Aux_mo_270551

open OMA.Y2Aux_mo_270551 in
open OMA.S_mo_270551 in
theorem OMA.solution : type_of% @OMA.S_mo_270551.main := by
  classical
  intro V x y c factors _ _ hdiag hfd hsum i _ hpos
  constructor
  · intro hJ
    by_contra hni
    rw [hsum] at hpos
    obtain ⟨n, hn, hnpos⟩ : ∃ n ∈ factors.map (fun a => (c a).coeff i), 0 < n := by
      by_contra hcon
      push_neg at hcon
      have : (factors.map (fun a => (c a).coeff i)).sum = 0 :=
        List.sum_eq_zero (fun n hn => Nat.le_zero.mp (hcon n hn))
      omega
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    have hai : a ≠ i := by rintro rfl; exact hni ha
    have hda := hfd a ha
    have hposa : 0 < (c x * c y).coeff a := by
      rw [hsum]
      have := le_sum_of_mem (fun a' => (c a').coeff a) factors ha
      simp only [hdiag a hda] at this
      omega
    have := hJ a hda hposa hai
    omega
  · intro j hdj hji hi _ heq hj
    have h1 := add_le_sum_of_mem (fun a => (c a).coeff j) factors hi hj hji
    simp only [hdiag j hdj] at h1
    rw [← hsum, heq] at h1
    omega
