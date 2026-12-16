import OMAStatements.S_mo_281070
import Mathlib

namespace OMA.P_mo_281070

def Wt : ℕ → ℕ → ℕ → ℤ
  | 0, 4, 8 => -1
  | 1, 3, 8 => 1
  | 3, 1, 8 => 1
  | 4, 0, 8 => -1
  | _, _, _ => 0

def Bt : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 1 => -1
  | 0, 3, 3 => 1
  | 0, 5, 5 => 1
  | 0, 7, 7 => -1
  | 1, 0, 1 => 1
  | 1, 3, 0 => -1
  | 1, 3, 4 => 1
  | 1, 4, 1 => -1
  | 1, 5, 2 => -1
  | 1, 6, 7 => 1
  | 2, 3, 5 => 1
  | 2, 4, 2 => -1
  | 3, 0, 3 => -1
  | 3, 1, 0 => 1
  | 3, 1, 4 => -1
  | 3, 2, 5 => -1
  | 3, 4, 3 => 1
  | 3, 7, 6 => 1
  | 4, 1, 1 => 1
  | 4, 2, 2 => 1
  | 4, 3, 3 => -1
  | 4, 6, 6 => -1
  | 5, 0, 5 => -1
  | 5, 1, 2 => 1
  | 6, 1, 7 => -1
  | 6, 4, 6 => 1
  | 7, 0, 7 => 1
  | 7, 3, 6 => -1
  | _, _, _ => 0

def dg : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | _ => 0


def ks (p q : ℤ) : ℤ := if (p * q) % 2 = 0 then 1 else -1

def s9 (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

def all9 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8

def jacOK : Bool := all9 fun i => all9 fun j => all9 fun l => all9 fun m =>
  s9 (fun n => Bt j l n * Bt i n m) ==
    s9 (fun n => Bt i j n * Bt n l m) + ks (dg i) (dg j) * s9 (fun n => Bt i l n * Bt j n m)

def leibOK : Bool := all9 fun i => all9 fun j => all9 fun l => all9 fun m =>
  s9 (fun n => Wt j l n * Bt i n m) ==
    s9 (fun n => Bt i j n * Wt n l m) + ks (dg i) (dg j) * s9 (fun n => Bt i l n * Wt j n m)

def assocOK : Bool := all9 fun i => all9 fun j => all9 fun l => all9 fun m =>
  s9 (fun n => Wt i j n * Wt n l m) == s9 (fun n => Wt j l n * Wt i n m)

def commOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  Wt i j k == ks (dg i) (dg j) * Wt j i k

def skewOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  Bt i j k == -(ks (dg i) (dg j) * Bt j i k)

def wdegOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  Wt i j k == 0 || dg k == dg i + dg j

def bdegOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  Bt i j k == 0 || dg k == dg i + dg j - 2

theorem jac_ok : jacOK = true := by decide +kernel
theorem leib_ok : leibOK = true := by decide +kernel
theorem assoc_ok : assocOK = true := by decide +kernel
theorem comm_ok : commOK = true := by decide +kernel
theorem skew_ok : skewOK = true := by decide +kernel
theorem wdeg_ok : wdegOK = true := by decide +kernel
theorem bdeg_ok : bdegOK = true := by decide +kernel

def mask9 : ℕ → ℕ
  | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 13 | 7 => 14 | 8 => 15
  | _ => 0

/-- The bracket coefficient with its two-term sum written out. -/
def brX (a b c : ℕ) : ℤ :=
  OMA.S_mo_281070.sign ((OMA.S_mo_281070.letters a).length + 1) *
    ((OMA.S_mo_281070.contractionCoeff 0 a * OMA.S_mo_281070.contractionCoeff (0 + 2) b *
        OMA.S_mo_281070.wedgeCoeff (a - 2 ^ 0) (b - 2 ^ (0 + 2)) c +
      OMA.S_mo_281070.contractionCoeff (0 + 2) a * OMA.S_mo_281070.contractionCoeff 0 b *
        OMA.S_mo_281070.wedgeCoeff (a - 2 ^ (0 + 2)) (b - 2 ^ 0) c) +
     (OMA.S_mo_281070.contractionCoeff 1 a * OMA.S_mo_281070.contractionCoeff (1 + 2) b *
        OMA.S_mo_281070.wedgeCoeff (a - 2 ^ 1) (b - 2 ^ (1 + 2)) c +
      OMA.S_mo_281070.contractionCoeff (1 + 2) a * OMA.S_mo_281070.contractionCoeff 1 b *
        OMA.S_mo_281070.wedgeCoeff (a - 2 ^ (1 + 2)) (b - 2 ^ 1) c))

def wtabOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  OMA.S_mo_281070.wedgeCoeff (mask9 i) (mask9 j) (mask9 k) == Wt i j k

def btabOK : Bool := all9 fun i => all9 fun j => all9 fun k =>
  brX (mask9 i) (mask9 j) (mask9 k) == Bt i j k

def dtabOK : Bool := all9 fun i => ((OMA.S_mo_281070.letters (mask9 i)).length : ℤ) == dg i

theorem wtab_ok : wtabOK = true := by decide +kernel
theorem btab_ok : btabOK = true := by decide +kernel
theorem dtab_ok : dtabOK = true := by decide +kernel

theorem all9_spec {f : ℕ → Bool} (h : all9 f = true) : ∀ i, i < 9 → f i = true := by
  intro i hi
  simp only [all9, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  interval_cases i <;> assumption

theorem spec3 {f : ℕ → ℕ → ℕ → Bool} (h : (all9 fun i => all9 fun j => all9 fun k => f i j k) = true)
    (i j k : ℕ) (hi : i < 9) (hj : j < 9) (hk : k < 9) : f i j k = true :=
  all9_spec (all9_spec (all9_spec h i hi) j hj) k hk

theorem spec4 {f : ℕ → ℕ → ℕ → ℕ → Bool}
    (h : (all9 fun i => all9 fun j => all9 fun l => all9 fun m => f i j l m) = true)
    (i j l m : ℕ) (hi : i < 9) (hj : j < 9) (hl : l < 9) (hm : m < 9) : f i j l m = true :=
  all9_spec (all9_spec (all9_spec (all9_spec h i hi) j hj) l hl) m hm

theorem mask_eq (i : Fin 9) : OMA.S_mo_281070.monomialMask i = mask9 i := by
  fin_cases i <;> rfl

theorem bracket_eq (a b c : ℕ) : OMA.S_mo_281070.bracketCoeff a b c = brX a b c := by
  unfold OMA.S_mo_281070.bracketCoeff brX
  rw [Fin.sum_univ_two]
  all_goals rfl

theorem wedge_tab (i j k : Fin 9) :
    OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask i) (OMA.S_mo_281070.monomialMask j) (OMA.S_mo_281070.monomialMask k) = Wt i j k := by
  rw [mask_eq i, mask_eq j, mask_eq k]
  exact beq_iff_eq.mp (spec3 wtab_ok i j k i.isLt j.isLt k.isLt)

theorem br_tab (i j k : Fin 9) :
    OMA.S_mo_281070.bracketCoeff (OMA.S_mo_281070.monomialMask i) (OMA.S_mo_281070.monomialMask j) (OMA.S_mo_281070.monomialMask k) = Bt i j k := by
  rw [mask_eq i, mask_eq j, mask_eq k, bracket_eq]
  exact beq_iff_eq.mp (spec3 btab_ok i j k i.isLt j.isLt k.isLt)

theorem deg_tab (i : Fin 9) : OMA.S_mo_281070.degree i = dg i := by
  rw [OMA.S_mo_281070.degree, mask_eq i]
  exact beq_iff_eq.mp (all9_spec dtab_ok i i.isLt)

theorem ks_cast (p q : ℤ) : (ks p q : ℚ) = OMA.S_mo_281070.koszulSign p q := by
  unfold ks OMA.S_mo_281070.koszulSign
  split_ifs <;> norm_num

theorem sum9 (g : ℕ → ℤ) : ∑ n : Fin 9, g n = s9 g := by
  rw [Fin.sum_univ_eq_sum_range g 9]
  simp [Finset.sum_range_succ, s9]

/-- Rational structure constants. -/
def Wq (i j k : Fin 9) : ℚ := (Wt i j k : ℚ)
def Bq (i j k : Fin 9) : ℚ := (Bt i j k : ℚ)

/-- The bilinear operation with structure constants `c`. -/
def Ev (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (x y : Fin 9 → ℚ) : Fin 9 → ℚ :=
  fun k => ∑ i, ∑ j, x i * y j * c i j k

theorem eval_wedge (x y : Fin 9 → ℚ) : OMA.S_mo_281070.evaluate OMA.S_mo_281070.wedgeCoeff x y = Ev Wq x y := by
  funext k
  simp only [OMA.S_mo_281070.evaluate, Ev, Wq, wedge_tab]

theorem eval_br (x y : Fin 9 → ℚ) : OMA.S_mo_281070.evaluate OMA.S_mo_281070.bracketCoeff x y = Ev Bq x y := by
  funext k
  simp only [OMA.S_mo_281070.evaluate, Ev, Bq, br_tab]

theorem hom_deg {p : ℤ} {v : Fin 9 → ℚ} (hv : OMA.S_mo_281070.Homogeneous p v) {i : Fin 9} (hvi : v i ≠ 0) :
    dg i = p := by
  by_contra h
  exact hvi (hv i (by rw [deg_tab]; exact h))

theorem E_hom (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (s : ℤ)
    (hc : ∀ i j k : Fin 9, c i j k ≠ 0 → dg k = dg i + dg j + s)
    {p q : ℤ} {x y : Fin 9 → ℚ} (hx : OMA.S_mo_281070.Homogeneous p x) (hy : OMA.S_mo_281070.Homogeneous q y) :
    OMA.S_mo_281070.Homogeneous (p + q + s) (Ev c x y) := by
  intro k hk
  show ∑ i, ∑ j, x i * y j * c i j k = 0
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hxi : x i = 0
  · simp [hxi]
  by_cases hyj : y j = 0
  · simp [hyj]
  by_cases hcij : c i j k = 0
  · simp [hcij]
  exact (hk (by rw [deg_tab, hc i j k hcij, hom_deg hx hxi, hom_deg hy hyj])).elim

theorem E_swap (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (σ : ℤ → ℤ → ℚ)
    (hc : ∀ i j k : Fin 9, c i j k = σ (dg i) (dg j) * c j i k)
    {p q : ℤ} {x y : Fin 9 → ℚ} (hx : OMA.S_mo_281070.Homogeneous p x) (hy : OMA.S_mo_281070.Homogeneous q y) :
    Ev c x y = σ p q • Ev c y x := by
  funext k
  simp only [Ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  by_cases hyj : y j = 0
  · simp [hyj]
  rw [hc i j k, hom_deg hx hxi, hom_deg hy hyj]
  ring

theorem perm_left (f : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℚ) :
    ∑ n, ∑ l, ∑ i, ∑ j, f n l i j = ∑ i, ∑ j, ∑ l, ∑ n, f n l i j :=
  calc ∑ n, ∑ l, ∑ i, ∑ j, f n l i j
      = ∑ n, ∑ i, ∑ j, ∑ l, f n l i j :=
        Finset.sum_congr rfl fun n _ =>
          Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ n, ∑ j, ∑ l, f n l i j := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ n, ∑ l, f n l i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ n, f n l i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem perm_right (f : Fin 9 → Fin 9 → Fin 9 → Fin 9 → ℚ) :
    ∑ i, ∑ n, ∑ j, ∑ l, f i n j l = ∑ i, ∑ j, ∑ l, ∑ n, f i n j l :=
  Finset.sum_congr rfl fun i _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)

theorem E_E_right (c d : Fin 9 → Fin 9 → Fin 9 → ℚ) (x y z : Fin 9 → ℚ) (m : Fin 9) :
    Ev c x (Ev d y z) m = ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ n, d j l n * c i n m :=
  calc Ev c x (Ev d y z) m
      = ∑ i, ∑ n, x i * (∑ j, ∑ l, y j * z l * d j l n) * c i n m := rfl
    _ = ∑ i, ∑ n, ∑ j, ∑ l, x i * y j * z l * (d j l n * c i n m) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    _ = ∑ i, ∑ j, ∑ l, ∑ n, x i * y j * z l * (d j l n * c i n m) := perm_right _
    _ = ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ n, d j l n * c i n m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]

theorem E_E_left (c d : Fin 9 → Fin 9 → Fin 9 → ℚ) (x y z : Fin 9 → ℚ) (m : Fin 9) :
    Ev c (Ev d x y) z m = ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ n, d i j n * c n l m :=
  calc Ev c (Ev d x y) z m
      = ∑ n, ∑ l, (∑ i, ∑ j, x i * y j * d i j n) * z l * c n l m := rfl
    _ = ∑ n, ∑ l, ∑ i, ∑ j, x i * y j * z l * (d i j n * c n l m) := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ j, ∑ l, ∑ n, x i * y j * z l * (d i j n * c n l m) := perm_left _
    _ = ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ n, d i j n * c n l m := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]

theorem E_E_swap (c d : Fin 9 → Fin 9 → Fin 9 → ℚ) (x y z : Fin 9 → ℚ) (m : Fin 9) :
    Ev c y (Ev d x z) m = ∑ i, ∑ j, ∑ l, x i * y j * z l * ∑ n, d i l n * c j n m := by
  rw [E_E_right c d y x z m]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

theorem cast_s9 (g : ℕ → ℤ) : ((s9 g : ℤ) : ℚ) = ∑ n : Fin 9, ((g n : ℤ) : ℚ) := by
  rw [← sum9, Int.cast_sum]

theorem jacQ (i j l m : Fin 9) :
    ∑ n, Bq j l n * Bq i n m =
      ∑ n, Bq i j n * Bq n l m + (ks (dg i) (dg j) : ℚ) * ∑ n, Bq i l n * Bq j n m := by
  have h := beq_iff_eq.mp (spec4 jac_ok i j l m i.isLt j.isLt l.isLt m.isLt)
  have h' := congrArg (fun t : ℤ => (t : ℚ)) h
  simp only [Int.cast_add, Int.cast_mul, cast_s9] at h'
  simpa only [Bq] using h'

theorem leibQ (i j l m : Fin 9) :
    ∑ n, Wq j l n * Bq i n m =
      ∑ n, Bq i j n * Wq n l m + (ks (dg i) (dg j) : ℚ) * ∑ n, Bq i l n * Wq j n m := by
  have h := beq_iff_eq.mp (spec4 leib_ok i j l m i.isLt j.isLt l.isLt m.isLt)
  have h' := congrArg (fun t : ℤ => (t : ℚ)) h
  simp only [Int.cast_add, Int.cast_mul, cast_s9] at h'
  simpa only [Bq, Wq] using h'

theorem assocQ (i j l m : Fin 9) :
    ∑ n, Wq i j n * Wq n l m = ∑ n, Wq j l n * Wq i n m := by
  have h := beq_iff_eq.mp (spec4 assoc_ok i j l m i.isLt j.isLt l.isLt m.isLt)
  have h' := congrArg (fun t : ℤ => (t : ℚ)) h
  simp only [Int.cast_mul, cast_s9] at h'
  simpa only [Wq] using h'

theorem E_assoc (x y z : Fin 9 → ℚ) : Ev Wq (Ev Wq x y) z = Ev Wq x (Ev Wq y z) := by
  funext m
  rw [E_E_left Wq Wq x y z m, E_E_right Wq Wq x y z m]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [assocQ i j l m]

theorem E_jac {p q : ℤ} {x y : Fin 9 → ℚ} (z : Fin 9 → ℚ)
    (hx : OMA.S_mo_281070.Homogeneous p x) (hy : OMA.S_mo_281070.Homogeneous q y) :
    Ev Bq x (Ev Bq y z) = Ev Bq (Ev Bq x y) z + OMA.S_mo_281070.koszulSign p q • Ev Bq y (Ev Bq x z) := by
  funext m
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E_E_right Bq Bq x y z m,
    E_E_left Bq Bq x y z m, E_E_swap Bq Bq x y z m, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  by_cases hyj : y j = 0
  · simp [hyj]
  rw [← hom_deg hx hxi, ← hom_deg hy hyj, ← ks_cast, jacQ i j l m]
  ring

theorem E_leib {p q : ℤ} {x y : Fin 9 → ℚ} (z : Fin 9 → ℚ)
    (hx : OMA.S_mo_281070.Homogeneous p x) (hy : OMA.S_mo_281070.Homogeneous q y) :
    Ev Bq x (Ev Wq y z) = Ev Wq (Ev Bq x y) z + OMA.S_mo_281070.koszulSign p q • Ev Wq y (Ev Bq x z) := by
  funext m
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E_E_right Bq Wq x y z m,
    E_E_left Wq Bq x y z m, E_E_swap Wq Bq x y z m, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hxi : x i = 0
  · simp [hxi]
  by_cases hyj : y j = 0
  · simp [hyj]
  rw [← hom_deg hx hxi, ← hom_deg hy hyj, ← ks_cast, leibQ i j l m]
  ring

theorem W_deg (i j k : Fin 9) (h : Wq i j k ≠ 0) : dg k = dg i + dg j + 0 := by
  have h1 := spec3 wdeg_ok i j k i.isLt j.isLt k.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | h0
  · exact (h (by simp [Wq, h0])).elim
  · rw [h0, add_zero]

theorem B_deg (i j k : Fin 9) (h : Bq i j k ≠ 0) : dg k = dg i + dg j + -2 := by
  have h1 := spec3 bdeg_ok i j k i.isLt j.isLt k.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | h0
  · exact (h (by simp [Bq, h0])).elim
  · rw [h0]
    ring

theorem W_comm (i j k : Fin 9) : Wq i j k = (OMA.S_mo_281070.koszulSign (dg i) (dg j)) * Wq j i k := by
  have h := beq_iff_eq.mp (spec3 comm_ok i j k i.isLt j.isLt k.isLt)
  rw [← ks_cast]
  simp only [Wq]
  exact_mod_cast h

theorem B_skew (i j k : Fin 9) : Bq i j k = (-OMA.S_mo_281070.koszulSign (dg i) (dg j)) * Bq j i k := by
  have h := beq_iff_eq.mp (spec3 skew_ok i j k i.isLt j.isLt k.isLt)
  rw [← ks_cast]
  simp only [Bq]
  have h2 : Bt i j k = -ks (dg i) (dg j) * Bt j i k := by rw [h]; ring
  exact_mod_cast h2

/-- The bilinear map on cochains. -/
def bil (c : Fin 9 → Fin 9 → Fin 9 → ℚ) : OMA.S_mo_281070.Cochains →ₗ[ℚ] OMA.S_mo_281070.Cochains →ₗ[ℚ] OMA.S_mo_281070.Cochains :=
  LinearMap.mk₂ ℚ (Ev c)
    (fun x x' y => by
      funext k
      simp only [Ev, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun a x y => by
      funext k
      simp only [Ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun x y y' => by
      funext k
      simp only [Ev, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun a x y => by
      funext k
      simp only [Ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

/-- The induced operation on cohomology. -/
def liftOp (c : Fin 9 → Fin 9 → Fin 9 → ℚ) : OMA.S_mo_281070.Cohomology →ₗ[ℚ] OMA.S_mo_281070.Cohomology →ₗ[ℚ] OMA.S_mo_281070.Cohomology :=
  ((bil c).compl₁₂ OMA.S_mo_281070.coordinates.toLinearMap OMA.S_mo_281070.coordinates.toLinearMap).compr₂
    OMA.S_mo_281070.coordinates.symm.toLinearMap

theorem coord_lift (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (x y : OMA.S_mo_281070.Cohomology) :
    OMA.S_mo_281070.coordinates (liftOp c x y) = Ev c (OMA.S_mo_281070.coordinates x) (OMA.S_mo_281070.coordinates y) := by
  show OMA.S_mo_281070.coordinates (OMA.S_mo_281070.coordinates.symm
      (bil c (OMA.S_mo_281070.coordinates x) (OMA.S_mo_281070.coordinates y))) =
    Ev c (OMA.S_mo_281070.coordinates x) (OMA.S_mo_281070.coordinates y)
  exact LinearEquiv.apply_symm_apply OMA.S_mo_281070.coordinates _

theorem g_mul_deg {p q : ℤ} {x y : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) : OMA.S_mo_281070.Homogeneous (p + q) (OMA.S_mo_281070.coordinates (liftOp Wq x y)) := by
  rw [coord_lift]
  have h := E_hom Wq 0 W_deg hx hy
  rwa [add_zero] at h

theorem g_br_deg {p q : ℤ} {x y : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) :
    OMA.S_mo_281070.Homogeneous (p + q - 2) (OMA.S_mo_281070.coordinates (liftOp Bq x y)) := by
  rw [coord_lift]
  have h := E_hom Bq (-2) B_deg hx hy
  rwa [← sub_eq_add_neg] at h

theorem g_comm {p q : ℤ} {x y : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) : liftOp Wq x y = OMA.S_mo_281070.koszulSign p q • liftOp Wq y x := by
  apply OMA.S_mo_281070.coordinates.injective
  rw [map_smul, coord_lift, coord_lift]
  exact E_swap Wq (fun a b => OMA.S_mo_281070.koszulSign a b) W_comm hx hy

theorem g_skew {p q : ℤ} {x y : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) : liftOp Bq x y = -(OMA.S_mo_281070.koszulSign p q • liftOp Bq y x) := by
  apply OMA.S_mo_281070.coordinates.injective
  rw [map_neg, map_smul, coord_lift, coord_lift]
  exact (E_swap Bq (fun a b => -OMA.S_mo_281070.koszulSign a b) B_skew hx hy).trans
    (neg_smul _ _)

theorem g_assoc (x y z : OMA.S_mo_281070.Cohomology) :
    liftOp Wq (liftOp Wq x y) z = liftOp Wq x (liftOp Wq y z) := by
  apply OMA.S_mo_281070.coordinates.injective
  simp only [coord_lift]
  exact E_assoc _ _ _

theorem g_jac {p q r : ℤ} {x y z : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) (_hz : OMA.S_mo_281070.Homogeneous r (OMA.S_mo_281070.coordinates z)) :
    liftOp Bq x (liftOp Bq y z) = liftOp Bq (liftOp Bq x y) z + OMA.S_mo_281070.koszulSign p q • liftOp Bq y (liftOp Bq x z) := by
  apply OMA.S_mo_281070.coordinates.injective
  simp only [map_add, map_smul, coord_lift]
  exact E_jac _ hx hy

theorem g_leib {p q r : ℤ} {x y z : OMA.S_mo_281070.Cohomology} (hx : OMA.S_mo_281070.Homogeneous p (OMA.S_mo_281070.coordinates x))
    (hy : OMA.S_mo_281070.Homogeneous q (OMA.S_mo_281070.coordinates y)) (_hz : OMA.S_mo_281070.Homogeneous r (OMA.S_mo_281070.coordinates z)) :
    liftOp Bq x (liftOp Wq y z) = liftOp Wq (liftOp Bq x y) z + OMA.S_mo_281070.koszulSign p q • liftOp Wq y (liftOp Bq x z) := by
  apply OMA.S_mo_281070.coordinates.injective
  simp only [map_add, map_smul, coord_lift]
  exact E_leib _ hx hy

theorem E_single (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (a b k : Fin 9) :
    Ev c (Pi.single a 1) (Pi.single b 1) k = c a b k := by
  simp [Ev, Pi.single_apply]

theorem lift_ne (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (a b k : Fin 9) (h : c a b k ≠ 0) :
    ∃ x y : OMA.S_mo_281070.Cohomology, liftOp c x y ≠ 0 := by
  refine ⟨OMA.S_mo_281070.coordinates.symm (Pi.single a 1), OMA.S_mo_281070.coordinates.symm (Pi.single b 1), fun h0 => h ?_⟩
  have h1 := congrArg (fun v => OMA.S_mo_281070.coordinates v k) h0
  simp only [coord_lift, LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply, E_single] at h1
  exact h1

end OMA.P_mo_281070

open OMA.P_mo_281070 in
theorem OMA.solution : type_of% @OMA.S_mo_281070.main := by
  refine ⟨liftOp Wq, liftOp Bq, ⟨fun hx hy => g_mul_deg hx hy, fun hx hy => g_br_deg hx hy,
    fun hx hy => g_comm hx hy, g_assoc, fun hx hy => g_skew hx hy,
    fun hx hy hz => g_jac hx hy hz, fun hx hy hz => g_leib hx hy hz⟩, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [coord_lift, eval_wedge]
  · intro x y
    rw [coord_lift, eval_br]
  · exact lift_ne Wq 0 4 8 (by show ((Wt 0 4 8 : ℤ) : ℚ) ≠ 0; exact Int.cast_ne_zero.mpr (by decide))
  · exact lift_ne Bq 0 1 1 (by show ((Bt 0 1 1 : ℤ) : ℚ) ≠ 0; exact Int.cast_ne_zero.mpr (by decide))
