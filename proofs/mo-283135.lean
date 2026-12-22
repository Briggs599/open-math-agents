import OMAStatements.S_mo_283135
import Mathlib

namespace OMA.S_mo_283135

theorem d193_quad {n : ℕ} (b : Fin n → Fin n → ℚ) (hb : ∀ i j, b i j = b j i) (y : Fin n → ℚ) :
    ∑ i, ∑ j, b i j * y i * y j =
      ∑ i, (∑ j, b i j) * y i ^ 2 - (1 / 2) * ∑ i, ∑ j, b i j * (y i - y j) ^ 2 := by
  have e : ∀ i j, b i j * (y i - y j) ^ 2
      = b i j * y i ^ 2 - 2 * (b i j * y i * y j) + b i j * y j ^ 2 := by
    intro i j
    ring
  have key : ∑ i, ∑ j, b i j * (y i - y j) ^ 2
      = ∑ i, ∑ j, (b i j * y i ^ 2 - 2 * (b i j * y i * y j) + b i j * y j ^ 2) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => e i j))
  have h3 : ∑ i, ∑ j, b i j * y j ^ 2 = ∑ i, ∑ j, b i j * y i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hb]
  have h4 : ∑ i, (∑ j, b i j) * y i ^ 2 = ∑ i, ∑ j, b i j * y i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
  rw [key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h4, h3]
  ring

theorem d193_Qsum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (x : Fin n → ℚ) :
    symmForm A d x = ∑ i, (d i : ℚ) * x i * ∑ j, (A i j : ℚ) * x j := by
  unfold symmForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast
  ring

theorem d193_Qform {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hs : ∀ i j, d i * A i j = d j * A j i) (u x : Fin n → ℚ) (hu : ∀ i, u i ≠ 0) :
    symmForm A d x = ∑ i, ((d i : ℚ) * u i * ∑ j, (A i j : ℚ) * u j) * (x i / u i) ^ 2
      - 1 / 2 * ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
  have hb : ∀ i j, (d i : ℚ) * (A i j : ℚ) * u i * u j = (d j : ℚ) * (A j i : ℚ) * u j * u i := by
    intro i j
    have h1 : (d i : ℚ) * (A i j : ℚ) = (d j : ℚ) * (A j i : ℚ) := by exact_mod_cast hs i j
    rw [h1]
    ring
  have hq := d193_quad (fun i j => (d i : ℚ) * (A i j : ℚ) * u i * u j) hb (fun i => x i / u i)
  have hL : symmForm A d x
      = ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i) * (x j / u j) := by
    unfold symmForm
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have h1 := hu i
    have h2 := hu j
    push_cast
    field_simp <;> ring
  have hr : ∀ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j
      = (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * u j := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hq' := hq
  simp only [hr] at hq'
  rw [hL]
  exact hq'

theorem d193_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hs : ∀ i j, d i * A i j = d j * A j i) (u v : Fin n → ℚ) :
    ∑ i, (d i : ℚ) * v i * ∑ j, (A i j : ℚ) * u j
      = ∑ i, (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * v j := by
  have hc : ∀ i j, (d i : ℚ) * (A i j : ℚ) = (d j : ℚ) * (A j i : ℚ) := fun i j => by
    exact_mod_cast hs i j
  calc ∑ i, (d i : ℚ) * v i * ∑ j, (A i j : ℚ) * u j
      = ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * v i * u j := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
    _ = ∑ i, ∑ j, (d j : ℚ) * (A j i : ℚ) * v i * u j := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hc i j]
    _ = ∑ j, ∑ i, (d j : ℚ) * (A j i : ℚ) * v i * u j := Finset.sum_comm
    _ = ∑ i, (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * v j := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring

theorem d193_term {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (hG : IsGCM A)
    (hd : ∀ i, 0 < d i) (u x : Fin n → ℚ) (hu : ∀ i, 0 < u i) (i j : Fin n) :
    (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · have hA : (A i j : ℚ) ≤ 0 := by exact_mod_cast hG.2.1 i j hij
    have hdi : (0 : ℚ) < d i := by exact_mod_cast hd i
    have h1 : (d i : ℚ) * (A i j : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdi.le hA
    have h2 : (d i : ℚ) * (A i j : ℚ) * u i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (hu i).le
    have h3 : (d i : ℚ) * (A i j : ℚ) * u i * u j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2 (hu j).le
    exact mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg _)

theorem d193_part1 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      0 < n → IsGCM A → IsSymmetrizable A d →
      (IsFiniteGCM A → ∀ x : Fin n → ℚ, (∃ i : Fin n, x i ≠ 0) → 0 < symmForm A d x) ∧
      (IsAffineGCM A → IsIndecomposable A →
        (∀ x : Fin n → ℚ, 0 ≤ symmForm A d x) ∧
        ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
          (∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) ∧
          (∀ x : Fin n → ℚ, (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * x j = 0) ↔
            ∃ c : ℚ, ∀ i : Fin n, x i = c * u i)) ∧
      (IsIndefiniteGCM A → ∃ x : Fin n → ℚ, symmForm A d x < 0) ∧
      ¬ (IsFiniteGCM A ∧ IsAffineGCM A) ∧
      ¬ (IsFiniteGCM A ∧ IsIndefiniteGCM A) ∧
      ¬ (IsAffineGCM A ∧ IsIndefiniteGCM A) := by
  intro n A d hn hG hS
  obtain ⟨hd, hs⟩ := hS
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hdq : ∀ i, (0 : ℚ) < d i := fun i => by exact_mod_cast hd i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, hu, hAu⟩ x ⟨i0, hi0⟩
    rw [d193_Qform A d hs u x (fun i => (hu i).ne')]
    have h1 : 0 < ∑ i, ((d i : ℚ) * u i * ∑ j, (A i j : ℚ) * u j) * (x i / u i) ^ 2 := by
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (mul_pos (mul_pos (hdq i) (hu i)) (hAu i)).le (sq_nonneg _)
      · refine ⟨i0, Finset.mem_univ _, ?_⟩
        have hy : x i0 / u i0 ≠ 0 := div_ne_zero hi0 (hu i0).ne'
        exact mul_pos (mul_pos (mul_pos (hdq i0) (hu i0)) (hAu i0)) (sq_pos_of_ne_zero hy)
    have h2 : ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 :=
      Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => d193_term A d hG hd u x hu i j))
    linarith
  · rintro ⟨u, hu, hAu⟩ hI
    have hQ : ∀ x : Fin n → ℚ, symmForm A d x
        = -(1 / 2) * ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
      intro x
      rw [d193_Qform A d hs u x (fun i => (hu i).ne')]
      simp only [hAu, mul_zero, zero_mul, Finset.sum_const_zero, zero_sub]
      ring
    have hT : ∀ x : Fin n → ℚ,
        ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 ≤ 0 :=
      fun x => Finset.sum_nonpos
        (fun i _ => Finset.sum_nonpos (fun j _ => d193_term A d hG hd u x hu i j))
    have hzero : ∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i := by
      intro x
      constructor
      · intro h0
        have hS0 : ∑ i, ∑ j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 = 0 := by
          rw [hQ x] at h0
          linarith
        have hall : ∀ i j, (d i : ℚ) * (A i j : ℚ) * u i * u j * (x i / u i - x j / u j) ^ 2 = 0 := by
          intro i j
          have hrow := (Finset.sum_eq_zero_iff_of_nonpos
            (fun i _ => Finset.sum_nonpos (fun j _ => d193_term A d hG hd u x hu i j))).mp hS0 i
            (Finset.mem_univ _)
          exact (Finset.sum_eq_zero_iff_of_nonpos
            (fun j _ => d193_term A d hG hd u x hu i j)).mp hrow j (Finset.mem_univ _)
        have hadj : ∀ i j, A i j ≠ 0 → x i / u i = x j / u j := by
          intro i j hA
          have hc : (d i : ℚ) * (A i j : ℚ) * u i * u j ≠ 0 := by
            have hA' : (A i j : ℚ) ≠ 0 := by exact_mod_cast hA
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hdq i).ne' hA') (hu i).ne') (hu j).ne'
          have h2 := hall i j
          rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 hc
          · have h4 : x i / u i - x j / u j = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
            linarith
        let i0 : Fin n := ⟨0, hn⟩
        refine ⟨x i0 / u i0, fun i => ?_⟩
        have hconst : ∀ i, x i / u i = x i0 / u i0 := by
          by_contra hcon
          push_neg at hcon
          obtain ⟨b, hb⟩ := hcon
          let S : Finset (Fin n) := Finset.univ.filter (fun i => x i / u i = x i0 / u i0)
          have hSne : S.Nonempty := ⟨i0, by simp [S]⟩
          have hSu : S ≠ Finset.univ := by
            intro hS
            have hbS : b ∈ S := by rw [hS]; exact Finset.mem_univ _
            simp only [S, Finset.mem_filter] at hbS
            exact hb hbS.2
          obtain ⟨i, hi, j, hj, hA⟩ := hI S hSne hSu
          simp only [S, Finset.mem_filter] at hi hj
          apply hj
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hadj i j hA]
          exact hi.2
        have := hconst i
        rw [div_eq_iff (hu i).ne'] at this
        exact this
      · rintro ⟨c, hc⟩
        rw [hQ x]
        have hy : ∀ i, x i / u i = c := by
          intro i
          rw [hc i]
          exact mul_div_cancel_right₀ c (hu i).ne'
        simp only [hy, sub_self]
        simp
    refine ⟨fun x => ?_, u, hu, hzero, fun x => ?_⟩
    · rw [hQ x]
      have := hT x
      linarith
    · constructor
      · intro hx
        apply (hzero x).mp
        rw [d193_Qsum]
        apply Finset.sum_eq_zero
        intro i _
        rw [hx i, mul_zero]
      · rintro ⟨c, hc⟩ i
        have h1 : ∑ j, (A i j : ℚ) * x j = c * ∑ j, (A i j : ℚ) * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hc j]
          ring
        rw [h1, hAu i, mul_zero]
  · rintro ⟨u, hu, hAu⟩
    refine ⟨u, ?_⟩
    rw [d193_Qsum]
    apply Finset.sum_neg _ hne
    intro i _
    exact mul_neg_of_pos_of_neg (mul_pos (hdq i) (hu i)) (hAu i)
  · rintro ⟨⟨u, hu, hAu⟩, ⟨v, hv, hAv⟩⟩
    have hp := d193_pair A d hs u v
    have hL : 0 < ∑ i, (d i : ℚ) * v i * ∑ j, (A i j : ℚ) * u j :=
      Finset.sum_pos (fun i _ => mul_pos (mul_pos (hdq i) (hv i)) (hAu i)) hne
    have hR : ∑ i, (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * v j = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hAv i, mul_zero])
    linarith
  · rintro ⟨⟨u, hu, hAu⟩, ⟨v, hv, hAv⟩⟩
    have hp := d193_pair A d hs u v
    have hL : 0 < ∑ i, (d i : ℚ) * v i * ∑ j, (A i j : ℚ) * u j :=
      Finset.sum_pos (fun i _ => mul_pos (mul_pos (hdq i) (hv i)) (hAu i)) hne
    have hR : ∑ i, (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * v j < 0 :=
      Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (mul_pos (hdq i) (hu i)) (hAv i)) hne
    linarith
  · rintro ⟨⟨u, hu, hAu⟩, ⟨v, hv, hAv⟩⟩
    have hp := d193_pair A d hs u v
    have hL : ∑ i, (d i : ℚ) * v i * ∑ j, (A i j : ℚ) * u j = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [hAu i, mul_zero])
    have hR : ∑ i, (d i : ℚ) * u i * ∑ j, (A i j : ℚ) * v j < 0 :=
      Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (mul_pos (hdq i) (hu i)) (hAv i)) hne
    linarith

/-! ## Explicit families -/

def d193_cmpl (n : ℕ) (a c : ℤ) (i j : Fin n) : ℤ := if i = j then a else c

theorem d193_cmpl_diag (n : ℕ) (a c : ℤ) (i : Fin n) : d193_cmpl n a c i i = a := if_pos rfl

theorem d193_cmpl_off (n : ℕ) (a c : ℤ) (i j : Fin n) (h : i ≠ j) : d193_cmpl n a c i j = c :=
  if_neg h

theorem d193_cmpl_symm (n : ℕ) (a c : ℤ) (i j : Fin n) :
    d193_cmpl n a c i j = d193_cmpl n a c j i := by
  unfold d193_cmpl
  by_cases h : i = j
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem d193_complete {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, i ≠ j → A i j ≠ 0) :
    IsIndecomposable A := by
  intro S hSne hSu
  obtain ⟨a, ha⟩ := hSne
  have hb : ∃ b, b ∉ S := by
    by_contra hcon
    push_neg at hcon
    exact hSu (Finset.eq_univ_iff_forall.mpr hcon)
  obtain ⟨b, hb⟩ := hb
  refine ⟨a, ha, b, hb, h a b ?_⟩
  intro hab
  subst hab
  exact hb ha

theorem d193_rowsum (n : ℕ) (a c : ℤ) (i : Fin n) :
    ∑ j : Fin n, ((d193_cmpl n a c i j : ℤ) : ℚ) * 1 = (n : ℚ) * c + ((a : ℚ) - c) := by
  have h : ∀ j, ((d193_cmpl n a c i j : ℤ) : ℚ) * 1 = (c : ℚ) + (if i = j then ((a : ℚ) - c) else 0) := by
    intro j
    unfold d193_cmpl
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem d193_cmpl_gcm (n : ℕ) (c : ℤ) (hc : c ≤ 0) : IsGCM (d193_cmpl n 2 c) := by
  refine ⟨fun i => d193_cmpl_diag n 2 c i, fun i j hij => ?_, fun i j => by rw [d193_cmpl_symm]⟩
  rw [d193_cmpl_off n 2 c i j hij]
  exact hc

theorem d193_cmpl_sym (n : ℕ) (a c : ℤ) : IsSymmetrizable (d193_cmpl n a c) (fun _ => 1) :=
  ⟨fun _ => one_pos, fun i j => by rw [d193_cmpl_symm]⟩

theorem d193_cmpl_ind (n : ℕ) (a c : ℤ) (hc : c ≠ 0) : IsIndecomposable (d193_cmpl n a c) :=
  d193_complete _ (fun i j hij => by
    rw [d193_cmpl_off n a c i j hij]
    exact hc)

/-- The path (type `A_n`) Cartan matrix. -/
def d193_path (n : ℕ) (i j : Fin n) : ℤ :=
  if (i : ℕ) = (j : ℕ) then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0

/-- The doubled-end path (an affine Cartan matrix). -/
def d193_dpath (n : ℕ) (i j : Fin n) : ℤ :=
  if (i : ℕ) = (j : ℕ) then 2
  else if (i : ℕ) + 1 = (j : ℕ) then (if (i : ℕ) = 0 then -2 else -1)
  else if (j : ℕ) + 1 = (i : ℕ) then (if (i : ℕ) + 1 = n then -2 else -1)
  else 0

theorem d193_chain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h1 : ∀ (k : ℕ) (hk : k + 1 < n), A ⟨k, by omega⟩ ⟨k + 1, hk⟩ ≠ 0)
    (h2 : ∀ (k : ℕ) (hk : k + 1 < n), A ⟨k + 1, hk⟩ ⟨k, by omega⟩ ≠ 0) :
    IsIndecomposable A := by
  intro S hSne hSu
  by_contra hcon
  push_neg at hcon
  obtain ⟨a, ha⟩ := hSne
  have hn : 0 < n := by
    have := a.2
    omega
  have hstep : ∀ (m : ℕ) (hm : m < n), ((⟨m, hm⟩ : Fin n) ∈ S ↔ (⟨0, hn⟩ : Fin n) ∈ S) := by
    intro m
    induction m with
    | zero => intro hm; exact Iff.rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      constructor
      · intro hS1
        by_contra hS0
        exact h2 m hm (hcon _ hS1 _ hS0)
      · intro hS0
        by_contra hS1
        exact h1 m hm (hcon _ hS0 _ hS1)
  have hb : ∃ b, b ∉ S := by
    by_contra hb
    push_neg at hb
    exact hSu (Finset.eq_univ_iff_forall.mpr hb)
  obtain ⟨b, hb⟩ := hb
  have ha' := (hstep a.1 a.2).mp ha
  have hb' := (hstep b.1 b.2).mpr ha'
  exact hb hb'

theorem d193_sum_ite_eq (n i : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range n, (if j = i then f j else 0) = if i < n then f i else 0 := by
  rw [Finset.sum_ite_eq']
  by_cases h : i < n
  · rw [if_pos (Finset.mem_range.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (Finset.mem_range.mp hh)), if_neg h]

theorem d193_sum_ite_pred (n i : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range n, (if j + 1 = i then f j else 0)
      = if 0 < i ∧ i - 1 < n then f (i - 1) else 0 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [if_neg (show ¬ (0 < 0 ∧ 0 - 1 < n) by omega)]
    exact Finset.sum_eq_zero (fun j _ => if_neg (by omega))
  · have e : ∀ j, (if j + 1 = i then f j else 0) = (if j = i - 1 then f j else 0) := by
      intro j
      by_cases hj : j + 1 = i
      · rw [if_pos hj, if_pos (show j = i - 1 by omega)]
      · rw [if_neg hj, if_neg (show ¬ (j = i - 1) by omega)]
    rw [Finset.sum_congr rfl (fun j _ => e j), d193_sum_ite_eq]
    by_cases h2 : i - 1 < n
    · rw [if_pos h2, if_pos ⟨h, h2⟩]
    · rw [if_neg h2, if_neg (fun hh => h2 hh.2)]

theorem d193_path_row (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, ((d193_path n i j : ℤ) : ℚ) * (((j : ℕ) : ℚ) + 1) * ((n : ℚ) - (j : ℕ)) = 2 := by
  have hi := i.2
  let P : ℕ → ℚ := fun j => ((j : ℚ) + 1) * ((n : ℚ) - (j : ℚ))
  have hpt : ∀ j : ℕ, (((if (i : ℕ) = j then 2 else if (i : ℕ) + 1 = j ∨ j + 1 = (i : ℕ) then -1 else 0 : ℤ)
      : ℚ) * ((j : ℚ) + 1) * ((n : ℚ) - (j : ℚ)))
      = 2 * (if j = (i : ℕ) then P j else 0) - (if j = (i : ℕ) + 1 then P j else 0)
        - (if j + 1 = (i : ℕ) then P j else 0) := by
    intro j
    simp only [P]
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  have h1 : ∑ j : Fin n, ((d193_path n i j : ℤ) : ℚ) * (((j : ℕ) : ℚ) + 1) * ((n : ℚ) - (j : ℕ))
      = ∑ j ∈ Finset.range n, (((if (i : ℕ) = j then 2 else
          if (i : ℕ) + 1 = j ∨ j + 1 = (i : ℕ) then -1 else 0 : ℤ) : ℚ) * ((j : ℚ) + 1) * ((n : ℚ) - (j : ℚ))) :=
    Fin.sum_univ_eq_sum_range
      (fun j => (((if (i : ℕ) = j then 2 else
          if (i : ℕ) + 1 = j ∨ j + 1 = (i : ℕ) then -1 else 0 : ℤ) : ℚ) * ((j : ℚ) + 1) * ((n : ℚ) - (j : ℚ)))) n
  rw [h1, Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, d193_sum_ite_eq, d193_sum_ite_eq, d193_sum_ite_pred, if_pos hi]
  have hP : P n = 0 := by simp only [P]; ring
  by_cases h2 : (i : ℕ) + 1 < n
  · rw [if_pos h2]
    by_cases h3 : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < n
    · rw [if_pos h3]
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hk]
      simp only [P, Nat.add_sub_cancel]
      push_cast
      ring
    · rw [if_neg h3]
      have hi0 : (i : ℕ) = 0 := by omega
      rw [hi0]
      simp only [P]
      push_cast
      ring
  · rw [if_neg h2]
    have hin : (i : ℕ) + 1 = n := by omega
    by_cases h3 : 0 < (i : ℕ) ∧ (i : ℕ) - 1 < n
    · rw [if_pos h3]
      obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hn : (n : ℚ) = (k : ℚ) + 2 := by
        have : n = k + 2 := by omega
        rw [this]
        push_cast
        ring
      rw [hk]
      simp only [P, Nat.add_sub_cancel]
      push_cast
      rw [hn]
      ring
    · rw [if_neg h3]
      have hi0 : (i : ℕ) = 0 := by omega
      have hn : (n : ℚ) = 1 := by
        have : n = 1 := by omega
        rw [this]
        push_cast
        ring
      rw [hi0]
      simp only [P]
      push_cast
      rw [hn]
      ring

theorem d193_dpath_row (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∑ j : Fin n, ((d193_dpath n i j : ℤ) : ℚ) * 1 = 0 := by
  have hi := i.2
  have hpt : ∀ j : ℕ, (((if (i : ℕ) = j then 2
      else if (i : ℕ) + 1 = j then (if (i : ℕ) = 0 then -2 else -1)
      else if j + 1 = (i : ℕ) then (if (i : ℕ) + 1 = n then -2 else -1)
      else 0 : ℤ) : ℚ) * 1)
      = 2 * (if j = (i : ℕ) then (1 : ℚ) else 0)
        + (if (i : ℕ) = 0 then (-2 : ℚ) else -1) * (if j = (i : ℕ) + 1 then (1 : ℚ) else 0)
        + (if (i : ℕ) + 1 = n then (-2 : ℚ) else -1) * (if j + 1 = (i : ℕ) then (1 : ℚ) else 0) := by
    intro j
    split_ifs <;> first | (exfalso; omega) | norm_num
  have h1 : ∑ j : Fin n, ((d193_dpath n i j : ℤ) : ℚ) * 1
      = ∑ j ∈ Finset.range n, (((if (i : ℕ) = j then 2
      else if (i : ℕ) + 1 = j then (if (i : ℕ) = 0 then -2 else -1)
      else if j + 1 = (i : ℕ) then (if (i : ℕ) + 1 = n then -2 else -1)
      else 0 : ℤ) : ℚ) * 1) :=
    Fin.sum_univ_eq_sum_range (fun j => (((if (i : ℕ) = j then 2
      else if (i : ℕ) + 1 = j then (if (i : ℕ) = 0 then -2 else -1)
      else if j + 1 = (i : ℕ) then (if (i : ℕ) + 1 = n then -2 else -1)
      else 0 : ℤ) : ℚ) * 1)) n
  rw [h1, Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    d193_sum_ite_eq n (i : ℕ) (fun _ => (1 : ℚ)),
    d193_sum_ite_eq n ((i : ℕ) + 1) (fun _ => (1 : ℚ)),
    d193_sum_ite_pred n (i : ℕ) (fun _ => (1 : ℚ)), if_pos hi]
  by_cases h0 : (i : ℕ) = 0
  · rw [if_pos h0, if_pos (show (i : ℕ) + 1 < n by omega),
      if_neg (show ¬ ((i : ℕ) + 1 = n) by omega),
      if_neg (show ¬ (0 < (i : ℕ) ∧ (i : ℕ) - 1 < n) by omega)]
    norm_num
  · by_cases h2 : (i : ℕ) + 1 = n
    · rw [if_neg h0, if_neg (show ¬ ((i : ℕ) + 1 < n) by omega), if_pos h2,
        if_pos (show 0 < (i : ℕ) ∧ (i : ℕ) - 1 < n by omega)]
      norm_num
    · rw [if_neg h0, if_pos (show (i : ℕ) + 1 < n by omega), if_neg h2,
        if_pos (show 0 < (i : ℕ) ∧ (i : ℕ) - 1 < n by omega)]
      norm_num

theorem d193_path_symm (n : ℕ) (i j : Fin n) : d193_path n i j = d193_path n j i := by
  unfold d193_path
  split_ifs <;> omega

theorem d193_path_gcm (n : ℕ) : IsGCM (d193_path n) := by
  refine ⟨fun i => by unfold d193_path; simp, fun i j hij => ?_, fun i j => by
    rw [d193_path_symm]⟩
  have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  unfold d193_path
  split_ifs <;> omega

theorem d193_path_ind (n : ℕ) : IsIndecomposable (d193_path n) := by
  apply d193_chain
  · intro k hk
    show (if k = k + 1 then (2 : ℤ) else if k + 1 = k + 1 ∨ k + 1 + 1 = k then -1 else 0) ≠ 0
    rw [if_neg (show ¬ (k = k + 1) by omega), if_pos (Or.inl rfl)]
    norm_num
  · intro k hk
    show (if k + 1 = k then (2 : ℤ) else if k + 1 + 1 = k ∨ k + 1 = k + 1 then -1 else 0) ≠ 0
    rw [if_neg (show ¬ (k + 1 = k) by omega), if_pos (Or.inr rfl)]
    norm_num

theorem d193_path_fin (n : ℕ) : IsFiniteGCM (d193_path n) := by
  refine ⟨fun j => (((j : ℕ) : ℚ) + 1) * ((n : ℚ) - (j : ℕ)), fun j => ?_, fun i => ?_⟩
  · have h1 : ((j : ℕ) : ℚ) < n := by exact_mod_cast j.2
    have h2 : (0 : ℚ) ≤ (j : ℕ) := Nat.cast_nonneg _
    apply mul_pos <;> linarith
  · have h := d193_path_row n i
    have e : ∑ j : Fin n, ((d193_path n i j : ℤ) : ℚ) * ((((j : ℕ) : ℚ) + 1) * ((n : ℚ) - (j : ℕ)))
        = ∑ j : Fin n, ((d193_path n i j : ℤ) : ℚ) * (((j : ℕ) : ℚ) + 1) * ((n : ℚ) - (j : ℕ)) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, h]
    norm_num

theorem d193_dpath_gcm (n : ℕ) : IsGCM (d193_dpath n) := by
  refine ⟨fun i => by unfold d193_dpath; simp, fun i j hij => ?_, fun i j => ?_⟩
  · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    unfold d193_dpath
    split_ifs <;> omega
  · unfold d193_dpath
    constructor <;> intro h <;> split_ifs at h ⊢ <;> omega

theorem d193_dpath_sym (n : ℕ) :
    IsSymmetrizable (d193_dpath n) (fun i => if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then 1 else 2) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · show 0 < (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then (1 : ℤ) else 2)
    split_ifs <;> omega
  · have hi := i.2
    have hj := j.2
    show (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = n then (1 : ℤ) else 2) * d193_dpath n i j
      = (if (j : ℕ) = 0 ∨ (j : ℕ) + 1 = n then (1 : ℤ) else 2) * d193_dpath n j i
    unfold d193_dpath
    split_ifs <;> omega

theorem d193_dpath_ind (n : ℕ) : IsIndecomposable (d193_dpath n) := by
  apply d193_chain
  · intro k hk
    show (if k = k + 1 then (2 : ℤ)
      else if k + 1 = k + 1 then (if k = 0 then -2 else -1)
      else if k + 1 + 1 = k then (if k + 1 = n then -2 else -1)
      else 0) ≠ 0
    rw [if_neg (show ¬ (k = k + 1) by omega), if_pos rfl]
    split_ifs <;> norm_num
  · intro k hk
    show (if k + 1 = k then (2 : ℤ)
      else if k + 1 + 1 = k then (if k + 1 = 0 then -2 else -1)
      else if k + 1 = k + 1 then (if k + 1 + 1 = n then -2 else -1)
      else 0) ≠ 0
    rw [if_neg (show ¬ (k + 1 = k) by omega), if_neg (show ¬ (k + 1 + 1 = k) by omega), if_pos rfl]
    split_ifs <;> norm_num

theorem d193_dpath_aff (n : ℕ) (hn : 2 ≤ n) : IsAffineGCM (d193_dpath n) :=
  ⟨fun _ => 1, fun _ => one_pos, fun i => d193_dpath_row n hn i⟩

theorem d193_sub_fin1 {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i, A i i = 2)
    (hm : m = 1) (e : Fin m ↪ Fin n) : IsFiniteGCM (principalSubmatrix A e) := by
  subst hm
  refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
  rw [Fin.sum_univ_one]
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  show (0 : ℚ) < ((A (e 0) (e 0) : ℤ) : ℚ) * 1
  rw [hA]
  norm_num

theorem d193_part2a :
    (∀ n : ℕ, 1 ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
        IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsFiniteGCM A) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
        IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsAffineGCM A) := by
  refine ⟨fun n _ => ⟨d193_path n, fun _ => 1, d193_path_gcm n, d193_path_ind n,
    ⟨fun _ => one_pos, fun i j => by rw [d193_path_symm]⟩, d193_path_fin n⟩,
    fun n hn => ⟨d193_dpath n, _, d193_dpath_gcm n, d193_dpath_ind n, d193_dpath_sym n,
      d193_dpath_aff n hn⟩⟩

theorem d193_hyp2 :
    ∃ f : ℕ → Matrix (Fin 2) (Fin 2) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsHyperbolicGCM (f k) ∧ ∃ d : Fin 2 → ℤ, IsSymmetrizable (f k) d := by
  refine ⟨fun k => d193_cmpl 2 2 (-((k : ℤ) + 3)), fun k₁ k₂ h => ?_, fun k => ?_⟩
  · have h01 : d193_cmpl 2 2 (-((k₁ : ℤ) + 3)) 0 1 = d193_cmpl 2 2 (-((k₂ : ℤ) + 3)) 0 1 :=
      congrFun (congrFun h 0) 1
    rw [d193_cmpl_off 2 2 _ 0 1 (by decide), d193_cmpl_off 2 2 _ 0 1 (by decide)] at h01
    omega
  · refine ⟨⟨d193_cmpl_gcm 2 _ (by omega), d193_cmpl_ind 2 _ _ (by omega), ?_, ?_⟩,
      ⟨_, d193_cmpl_sym 2 _ _⟩⟩
    · refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
      rw [d193_rowsum]
      push_cast
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      linarith
    · intro m hm0 hm2 e _
      left
      exact d193_sub_fin1 _ (fun i => d193_cmpl_diag 2 2 _ i) (by omega) e

theorem d193_indef (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsGCM (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧
        IsIndefiniteGCM (f k) ∧ ¬ IsHyperbolicGCM (f k) := by
  refine ⟨fun k => d193_cmpl n 2 (-((k : ℤ) + 3)), fun k₁ k₂ h => ?_, fun k => ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
    have h01 : d193_cmpl n 2 (-((k₁ : ℤ) + 3)) ⟨0, by omega⟩ ⟨1, by omega⟩
        = d193_cmpl n 2 (-((k₂ : ℤ) + 3)) ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
    rw [d193_cmpl_off n 2 _ _ _ hne, d193_cmpl_off n 2 _ _ _ hne] at h01
    omega
  · refine ⟨d193_cmpl_gcm n _ (by omega), d193_cmpl_ind n _ _ (by omega),
      ⟨_, d193_cmpl_sym n _ _⟩, ?_, ?_⟩
    · refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
      rw [d193_rowsum]
      push_cast
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
      nlinarith
    · rintro ⟨_, _, _, hsub⟩
      let e : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega)
      have hP : ∀ i j, principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e i j
          = if i = j then 2 else -((k : ℤ) + 3) := by
        intro i j
        show (if e i = e j then (2 : ℤ) else -((k : ℤ) + 3)) = _
        by_cases hij : i = j
        · rw [if_pos (congrArg e hij), if_pos hij]
        · rw [if_neg (fun h => hij (e.injective h)), if_neg hij]
      have hind : IsIndecomposable (principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e) :=
        d193_complete _ (fun i j hij => by rw [hP, if_neg hij]; omega)
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      have p00 : principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e 0 0 = 2 := by
        rw [hP, if_pos rfl]
      have p11 : principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e 1 1 = 2 := by
        rw [hP, if_pos rfl]
      have p01 : principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e 0 1 = -((k : ℤ) + 3) := by
        rw [hP, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
      have p10 : principalSubmatrix (d193_cmpl n 2 (-((k : ℤ) + 3))) e 1 0 = -((k : ℤ) + 3) := by
        rw [hP, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      rcases hsub 2 (by norm_num) (by omega) e hind with ⟨u, hu, hAu⟩ | ⟨u, hu, hAu⟩
      · have h0 := hAu 0
        have h1 := hAu 1
        rw [Fin.sum_univ_two, p00, p01] at h0
        rw [Fin.sum_univ_two, p10, p11] at h1
        push_cast at h0 h1
        have hu0 := hu 0
        have hu1 := hu 1
        nlinarith
      · have h0 := hAu 0
        have h1 := hAu 1
        rw [Fin.sum_univ_two, p00, p01] at h0
        rw [Fin.sum_univ_two, p10, p11] at h1
        push_cast at h0 h1
        have hu0 := hu 0
        have hu1 := hu 1
        nlinarith

theorem d193_borch (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsBorcherdsCartan (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧ ¬ IsGCM (f k) := by
  refine ⟨fun k => d193_cmpl n (-(k : ℤ)) (-1), fun k₁ k₂ h => ?_, fun k => ?_⟩
  · have h00 : d193_cmpl n (-(k₁ : ℤ)) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩
        = d193_cmpl n (-(k₂ : ℤ)) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
      congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    rw [d193_cmpl_diag, d193_cmpl_diag] at h00
    omega
  · refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩,
      d193_cmpl_ind n _ _ (by omega), ⟨_, d193_cmpl_sym n _ _⟩, fun h => ?_⟩
    · show (if i = i then -(k : ℤ) else -1) ≤ 2
      rw [if_pos rfl]
      omega
    · show (if i = j then -(k : ℤ) else -1) ≤ 0
      rw [if_neg hij]
      omega
    · show d193_cmpl n (-(k : ℤ)) (-1) i j = 0 ↔ d193_cmpl n (-(k : ℤ)) (-1) j i = 0
      rw [d193_cmpl_symm]
    · have h0 : d193_cmpl n (-(k : ℤ)) (-1) ⟨0, by omega⟩ ⟨0, by omega⟩ = 2 := h.1 ⟨0, by omega⟩
      rw [d193_cmpl_diag] at h0
      omega

/-! ## Relabeling -/

theorem d193_rr {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    relabelMatrix σ.symm (relabelMatrix σ A) = A := by
  funext i j
  show A (σ (σ.symm i)) (σ (σ.symm j)) = A i j
  simp

theorem d193_gcm_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsGCM A) : IsGCM (relabelMatrix σ A) :=
  ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 _ _ (σ.injective.ne hij), fun i j => h.2.2 _ _⟩

theorem d193_bc_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsBorcherdsCartan A) : IsBorcherdsCartan (relabelMatrix σ A) :=
  ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 _ _ (σ.injective.ne hij), fun i j => h.2.2 _ _⟩

theorem d193_ind_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsIndecomposable A) : IsIndecomposable (relabelMatrix σ A) := by
  intro S hSne hSu
  obtain ⟨a, ha⟩ := hSne
  have hne : (S.map σ.toEmbedding).Nonempty := ⟨σ a, by
    rw [Finset.mem_map_equiv]
    simpa using ha⟩
  have hnu : S.map σ.toEmbedding ≠ Finset.univ := by
    intro heq
    apply hSu
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    have hx : σ x ∈ S.map σ.toEmbedding := by
      rw [heq]
      exact Finset.mem_univ _
    rw [Finset.mem_map_equiv] at hx
    simpa using hx
  obtain ⟨i', hi', j', hj', hA⟩ := h _ hne hnu
  rw [Finset.mem_map_equiv] at hi' hj'
  refine ⟨σ.symm i', hi', σ.symm j', hj', ?_⟩
  show A (σ (σ.symm i')) (σ (σ.symm j')) ≠ 0
  simpa using hA

theorem d193_sym_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (d : Fin n → ℤ) (h : IsSymmetrizable A d) : IsSymmetrizable (relabelMatrix σ A) (d ∘ σ) :=
  ⟨fun i => h.1 (σ i), fun i j => h.2 (σ i) (σ j)⟩

theorem d193_sumcomp {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℚ) (i : Fin n) :
    ∑ j, ((relabelMatrix σ A i j : ℤ) : ℚ) * (u ∘ σ) j = ∑ j, ((A (σ i) j : ℤ) : ℚ) * u j :=
  Equiv.sum_comp σ (fun j => ((A (σ i) j : ℤ) : ℚ) * u j)

theorem d193_fin_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsFiniteGCM A) : IsFiniteGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  exact ⟨u ∘ σ, fun i => hu (σ i), fun i => by rw [d193_sumcomp]; exact hAu (σ i)⟩

theorem d193_aff_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsAffineGCM A) : IsAffineGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  exact ⟨u ∘ σ, fun i => hu (σ i), fun i => by rw [d193_sumcomp]; exact hAu (σ i)⟩

theorem d193_indef_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsIndefiniteGCM A) : IsIndefiniteGCM (relabelMatrix σ A) := by
  obtain ⟨u, hu, hAu⟩ := h
  exact ⟨u ∘ σ, fun i => hu (σ i), fun i => by rw [d193_sumcomp]; exact hAu (σ i)⟩

theorem d193_hyp_f {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (h : IsHyperbolicGCM A) : IsHyperbolicGCM (relabelMatrix σ A) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨d193_gcm_f σ A h1, d193_ind_f σ A h2, d193_indef_f σ A h3,
    fun m hm0 hmn e hP => h4 m hm0 hmn (e.trans σ.toEmbedding) hP⟩

theorem d193_part3 :
    ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ),
      (IsGCM (relabelMatrix σ A) ↔ IsGCM A) ∧
      (IsBorcherdsCartan (relabelMatrix σ A) ↔ IsBorcherdsCartan A) ∧
      (IsIndecomposable (relabelMatrix σ A) ↔ IsIndecomposable A) ∧
      ((∃ d, IsSymmetrizable (relabelMatrix σ A) d) ↔ (∃ d, IsSymmetrizable A d)) ∧
      (IsFiniteGCM (relabelMatrix σ A) ↔ IsFiniteGCM A) ∧
      (IsAffineGCM (relabelMatrix σ A) ↔ IsAffineGCM A) ∧
      (IsIndefiniteGCM (relabelMatrix σ A) ↔ IsIndefiniteGCM A) ∧
      (IsHyperbolicGCM (relabelMatrix σ A) ↔ IsHyperbolicGCM A) := by
  intro n σ A
  have hr := d193_rr σ A
  refine ⟨⟨fun h => ?_, d193_gcm_f σ A⟩, ⟨fun h => ?_, d193_bc_f σ A⟩,
    ⟨fun h => ?_, d193_ind_f σ A⟩, ⟨fun ⟨d, h⟩ => ?_, fun ⟨d, h⟩ => ⟨_, d193_sym_f σ A d h⟩⟩,
    ⟨fun h => ?_, d193_fin_f σ A⟩, ⟨fun h => ?_, d193_aff_f σ A⟩,
    ⟨fun h => ?_, d193_indef_f σ A⟩, ⟨fun h => ?_, d193_hyp_f σ A⟩⟩
  · have := d193_gcm_f σ.symm _ h
    rwa [hr] at this
  · have := d193_bc_f σ.symm _ h
    rwa [hr] at this
  · have := d193_ind_f σ.symm _ h
    rwa [hr] at this
  · have := d193_sym_f σ.symm _ d h
    rw [hr] at this
    exact ⟨_, this⟩
  · have := d193_fin_f σ.symm _ h
    rwa [hr] at this
  · have := d193_aff_f σ.symm _ h
    rwa [hr] at this
  · have := d193_indef_f σ.symm _ h
    rwa [hr] at this
  · have := d193_hyp_f σ.symm _ h
    rwa [hr] at this

theorem d193_all : type_of% @main := by
  refine ⟨d193_part1, d193_part2a.1, d193_part2a.2, d193_hyp2, d193_indef, ?_, d193_borch,
    d193_part3⟩
  intro n A h
  exact ⟨fun i => (h.1 i).le, h.2.1, h.2.2⟩

end OMA.S_mo_283135

theorem OMA.solution : type_of% @OMA.S_mo_283135.main := OMA.S_mo_283135.d193_all
