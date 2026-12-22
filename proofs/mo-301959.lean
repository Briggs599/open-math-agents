import OMAStatements.S_mo_301959

namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

/-! ### Finite sums over ranges -/

def sumR (m : Nat) (f : Nat → Nat) : Nat := ((List.range m).map f).sum

theorem sumR_zero (f : Nat → Nat) : sumR 0 f = 0 := rfl

theorem sumR_succ (m : Nat) (f : Nat → Nat) : sumR (m + 1) f = sumR m f + f m := by
  unfold sumR
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sumR_add (m : Nat) (f g : Nat → Nat) :
    sumR m (fun x => f x + g x) = sumR m f + sumR m g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumR_succ, sumR_succ, sumR_succ, ih]; omega

theorem sumR_congr (m : Nat) (f g : Nat → Nat) (h : ∀ x, x < m → f x = g x) :
    sumR m f = sumR m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumR_succ, sumR_succ, ih (fun x hx => h x (by omega)), h m (by omega)]

theorem sumR_const (m c : Nat) : sumR m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumR_zero]
  | succ m ih => rw [sumR_succ, ih, Nat.succ_mul]

theorem sumR_mul (m c : Nat) (f : Nat → Nat) : sumR m (fun x => c * f x) = c * sumR m f := by
  induction m with
  | zero => simp [sumR_zero]
  | succ m ih => rw [sumR_succ, sumR_succ, ih, Nat.mul_add]

theorem sumR_comm (a b : Nat) (f : Nat → Nat → Nat) :
    sumR a (fun i => sumR b (fun j => f i j)) = sumR b (fun j => sumR a (fun i => f i j)) := by
  induction a with
  | zero =>
    rw [sumR_zero]
    exact (sumR_congr b _ (fun _ => 0) (fun _ _ => rfl)).trans (by rw [sumR_const]; simp) |>.symm
  | succ a ih =>
    rw [sumR_succ, ih, ← sumR_add]
    exact sumR_congr b _ _ (fun j _ => (sumR_succ a (fun i => f i j)).symm)

theorem sumR_shift (a b : Nat) (f : Nat → Nat) :
    sumR (a + b) f = sumR a f + sumR b (fun x => f (a + x)) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, sumR_succ, ih, sumR_succ]; omega

theorem sumR_decomp (p : Nat) (f : Nat → Nat) : ∀ n : Nat,
    sumR (p * n) f = sumR p (fun x0 => sumR n (fun x1 => f (x0 + p * x1)))
  | 0 => by
    have h0 : sumR p (fun x0 => sumR 0 (fun x1 => f (x0 + p * x1))) = 0 := by
      rw [sumR_congr p (fun x0 => sumR 0 (fun x1 => f (x0 + p * x1))) (fun _ => 0)
        (fun _ _ => rfl), sumR_const, Nat.mul_zero]
    rw [h0, Nat.mul_zero, sumR_zero]
  | n + 1 => by
    rw [Nat.mul_succ, sumR_shift, sumR_decomp p f n]
    rw [sumR_congr p (fun x0 => sumR (n + 1) (fun x1 => f (x0 + p * x1)))
      (fun x0 => sumR n (fun x1 => f (x0 + p * x1)) + f (p * n + x0))
      (fun x0 _ => by rw [sumR_succ, Nat.add_comm x0 (p * n)]), sumR_add]

theorem countP_range (q : Nat → Bool) (m : Nat) :
    (List.range m).countP q = sumR m (fun x => if q x then 1 else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih, sumR_succ]
    cases h : q m <;> simp [h]

theorem len_filter_range (q : Nat → Bool) (m : Nat) :
    ((List.range m).filter q).length = sumR m (fun x => if q x then 1 else 0) := by
  rw [← List.countP_eq_length_filter, countP_range]

theorem len_flatMap_range (m : Nat) (h : Nat → List Nat) :
    ((List.range m).flatMap h).length = sumR m (fun x => (h x).length) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, sumR_succ]
    simp

/-! ### Taylor expansion to second order -/

theorem eval_aux (x : Int) : ∀ (l : UniPoly) (k : Nat),
    evalUni (derivUniAux (k + 1) l) x = evalUni l x + evalUni (derivUniAux k l) x
  | [], _ => by simp [derivUniAux, evalUni]
  | c :: cs, k => by
    have ih := eval_aux x cs (k + 1)
    simp only [derivUniAux, evalUni] at ih ⊢
    rw [ih]
    simp only [Int.ofNat_eq_coe, Int.natCast_add]
    grind

theorem eval_deriv_cons (x c : Int) (cs : UniPoly) :
    evalUni (derivUni (c :: cs)) x = evalUni cs x + x * evalUni (derivUni cs) x := by
  cases cs with
  | nil => simp [derivUni, derivUniAux, evalUni]
  | cons d ds =>
    have h := eval_aux x ds 1
    simp only [derivUni, derivUniAux, evalUni] at h ⊢
    rw [h]
    simp only [Int.ofNat_eq_coe]
    grind

theorem taylor (P : Int) : ∀ (f : UniPoly) (x0 x1 : Int), ∃ k : Int,
    evalUni f (x0 + P * x1) = evalUni f x0 + P * (evalUni (derivUni f) x0 * x1) + P * P * k
  | [], _, _ => ⟨0, by simp [evalUni, derivUni]⟩
  | c :: cs, x0, x1 => by
    obtain ⟨k, hk⟩ := taylor P cs x0 x1
    refine ⟨x0 * k + x1 * (evalUni (derivUni cs) x0 * x1) + P * x1 * k, ?_⟩
    rw [eval_deriv_cons]
    simp only [evalUni]
    rw [hk]
    grind

end OMA.S_mo_301959.D200W
namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

/-! ### Elementary number theory -/

theorem coprime_of_not_dvd {p a : Nat} (hp : IsPrimeNat p) (h : ¬ p ∣ a) : Nat.Coprime p a := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
  · exact h1
  · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) h

theorem euclid {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

theorem euclid_int {p : Nat} {a b : Int} (hp : IsPrimeNat p) (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at h
  rcases euclid hp h with h1 | h1
  · exact Or.inl (Int.ofNat_dvd_left.2 h1)
  · exact Or.inr (Int.ofNat_dvd_left.2 h1)

theorem bezout : ∀ a b : Nat, ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Int)
  | 0, b => ⟨0, 1, by simp⟩
  | a + 1, b => by
    have := Nat.mod_lt b (Nat.succ_pos a)
    obtain ⟨x, y, hxy⟩ := bezout (b % (a + 1)) (a + 1)
    rw [Nat.gcd_rec]
    have hm := Nat.mod_add_div b (a + 1)
    have hm' : ((b % (a + 1) : Nat) : Int) + ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) =
        (b : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, hm]
    refine ⟨y - x * ((b / (a + 1) : Nat) : Int), x, ?_⟩
    rw [← hxy, ← hm']
    grind
termination_by a => a

theorem inverse {p : Nat} (hp : IsPrimeNat p) (b : Int) (hb : ¬ (p : Int) ∣ b) :
    ∃ u : Int, (p : Int) ∣ b * u - 1 := by
  have hb' : ¬ p ∣ b.natAbs := fun h => hb (Int.ofNat_dvd_left.2 h)
  have hc := coprime_of_not_dvd hp hb'
  obtain ⟨x, y, hxy⟩ := bezout p b.natAbs
  rw [hc] at hxy
  rcases Int.natAbs_eq b with he | he
  · refine ⟨y, ⟨-x, ?_⟩⟩
    rw [he]
    grind
  · refine ⟨-y, ⟨-x, ?_⟩⟩
    rw [he]
    grind

theorem sumR_single (m x0 : Nat) (q : Nat → Prop) [DecidablePred q] (hx0 : x0 < m)
    (h : ∀ x, x < m → (q x ↔ x = x0)) : sumR m (fun x => if q x then 1 else 0) = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [sumR_succ]
    by_cases hm : x0 = m
    · subst hm
      rw [if_pos ((h x0 (by omega)).2 rfl)]
      rw [sumR_congr x0 _ (fun _ => 0) (fun x hx => by
        rw [if_neg (fun hq => by have := (h x (by omega)).1 hq; omega)]), sumR_const, Nat.mul_zero]
    · rw [ih (by omega) (fun x hx => h x (by omega)), if_neg (fun hq => hm ((h m (by omega)).1 hq).symm)]

theorem unique_sol {p : Nat} (hp : IsPrimeNat p) (a b : Int) (hb : b % (p : Int) ≠ 0) :
    sumR p (fun x1 => if (a + b * (x1 : Int)) % (p : Int) = 0 then 1 else 0) = 1 := by
  have hp2 := hp.1
  have hP : (0 : Int) < (p : Int) := by omega
  have hb' : ¬ (p : Int) ∣ b := fun h => hb (Int.emod_eq_zero_of_dvd h)
  obtain ⟨u, hu⟩ := inverse hp b hb'
  let s : Int := (-a * u) % (p : Int)
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < (p : Int) := Int.emod_lt_of_pos _ hP
  refine sumR_single p s.toNat _ (by omega) ?_
  intro x hx
  constructor
  · intro h
    have h1 : (p : Int) ∣ a + b * (x : Int) := Int.dvd_of_emod_eq_zero h
    have h2 : (p : Int) ∣ a + b * s := by
      obtain ⟨c, hc⟩ := hu
      have hs : s = -a * u - (p : Int) * ((-a * u) / (p : Int)) := by
        have h0 := Int.emod_add_mul_ediv (-a * u) (p : Int); grind
      refine ⟨-a * c - b * ((-a * u) / (p : Int)), ?_⟩
      rw [hs]
      grind
    have h3 : (p : Int) ∣ b * ((x : Int) - s) := by
      have := Int.dvd_sub h1 h2
      refine (Int.dvd_iff_emod_eq_zero.2 ?_)
      have e : b * ((x : Int) - s) = a + b * (x : Int) - (a + b * s) := by grind
      rw [e]
      exact Int.emod_eq_zero_of_dvd this
    rcases euclid_int hp h3 with h4 | h4
    · exact absurd h4 hb'
    · obtain ⟨c, hc⟩ := h4
      have : c = 0 := by
        rcases Int.lt_trichotomy c 0 with hc0 | hc0 | hc0
        · have : (p : Int) * c ≤ -(p : Int) := by
            have := Int.mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.le_of_lt hP)
            grind
          omega
        · exact hc0
        · have : (p : Int) ≤ (p : Int) * c := by
            have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.le_of_lt hP)
            grind
          omega
      subst this
      omega
  · intro h
    have hx' : (x : Int) = s := by omega
    rw [hx']
    apply Int.emod_eq_zero_of_dvd
    obtain ⟨c, hc⟩ := hu
    have hs : s = -a * u - (p : Int) * ((-a * u) / (p : Int)) := by
      have h0 := Int.emod_add_mul_ediv (-a * u) (p : Int); grind
    refine ⟨-a * c - b * ((-a * u) / (p : Int)), ?_⟩
    rw [hs]
    grind

/-- Second-order divisibility criterion. -/
theorem key3 (P v w k : Int) (hP : 0 < P) :
    (v + P * w + P * P * k) % (P * P) = 0 ↔ (v % P = 0 ∧ (v / P + w) % P = 0) := by
  have hP0 : P ≠ 0 := by omega
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    have hv : P ∣ v := ⟨P * c - w - P * k, by grind⟩
    obtain ⟨e, he⟩ := hv
    have hve : v / P = e := by rw [he]; exact Int.mul_ediv_cancel_left e hP0
    refine ⟨Int.emod_eq_zero_of_dvd ⟨e, he⟩, ?_⟩
    rw [hve]
    apply Int.emod_eq_zero_of_dvd
    refine ⟨c - k, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hP0
    rw [he] at hc
    grind
  · intro ⟨hv, hw⟩
    obtain ⟨e, he⟩ := Int.dvd_of_emod_eq_zero hv
    have hve : v / P = e := by rw [he]; exact Int.mul_ediv_cancel_left e hP0
    rw [hve] at hw
    obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero hw
    apply Int.emod_eq_zero_of_dvd
    refine ⟨d + k, ?_⟩
    rw [he]
    grind

end OMA.S_mo_301959.D200W
namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

theorem eval_map_mul (x : Int) (k : Nat) : ∀ g : UniPoly,
    evalUni (g.map (fun c => Int.ofNat k * c)) x = Int.ofNat k * evalUni g x
  | [] => by simp [evalUni]
  | c :: cs => by
    have ih := eval_map_mul x k cs
    simp only [List.map_cons, evalUni] at ih ⊢
    rw [ih]
    grind

theorem evalBi_aux (x y : Int) : ∀ (gs : BiPoly) (k : Nat),
    evalBi (derivBiYAux (k + 1) gs) x y = evalBi gs x y + evalBi (derivBiYAux k gs) x y
  | [], _ => by simp [derivBiYAux, evalBi]
  | g :: gs, k => by
    have ih := evalBi_aux x y gs (k + 1)
    simp only [derivBiYAux, evalBi] at ih ⊢
    rw [ih, eval_map_mul, eval_map_mul]
    simp only [Int.ofNat_eq_coe, Int.natCast_add]
    grind

theorem evalBi_derivY_cons (x y : Int) (g : UniPoly) (gs : BiPoly) :
    evalBi (derivBiY (g :: gs)) x y = evalBi gs x y + y * evalBi (derivBiY gs) x y := by
  cases gs with
  | nil => simp [derivBiY, derivBiYAux, evalBi]
  | cons h hs =>
    have e := evalBi_aux x y hs 1
    simp only [derivBiY, derivBiYAux, evalBi] at e ⊢
    rw [e, eval_map_mul]
    simp only [Int.ofNat_eq_coe]
    grind

theorem taylor_bi (P : Int) : ∀ (F : BiPoly) (x0 x1 y0 y1 : Int), ∃ k : Int,
    evalBi F (x0 + P * x1) (y0 + P * y1) =
      evalBi F x0 y0 + P * (evalBi (derivBiX F) x0 y0 * x1 + evalBi (derivBiY F) x0 y0 * y1) +
        P * P * k
  | [], _, _, _, _ => ⟨0, by simp [evalBi, derivBiX, derivBiY]⟩
  | g :: gs, x0, x1, y0, y1 => by
    obtain ⟨k, hk⟩ := taylor_bi P gs x0 x1 y0 y1
    obtain ⟨k', hk'⟩ := taylor P g x0 x1
    refine ⟨k' + y0 * k + y1 * (evalBi (derivBiX gs) x0 y0 * x1 + evalBi (derivBiY gs) x0 y0 * y1)
      + P * y1 * k, ?_⟩
    rw [evalBi_derivY_cons]
    simp only [derivBiX, List.map_cons, evalBi] at hk ⊢
    rw [hk, hk']
    grind

end OMA.S_mo_301959.D200W
namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

theorem ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if decide P = true then 1 else 0 : Nat) = if decide Q = true then 1 else 0 := by
  by_cases hp : P
  · rw [if_pos (decide_eq_true hp), if_pos (decide_eq_true (h.1 hp))]
  · rw [if_neg (fun e => hp (of_decide_eq_true e)), if_neg (fun e => hp (h.2 (of_decide_eq_true e)))]

theorem cast_add_mul (x0 p x1 : Nat) :
    Int.ofNat (x0 + p * x1) = Int.ofNat x0 + Int.ofNat p * Int.ofNat x1 := by
  simp only [Int.ofNat_eq_coe, Int.natCast_add, Int.natCast_mul]

theorem cast_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := by
  simp only [Int.ofNat_eq_coe, Int.natCast_mul]

theorem greenberg_point (f : UniPoly) (p : Nat) (hp : 1 ≤ p) (x0 x1 : Nat) :
    (evalUni f (Int.ofNat (x0 + p * x1)) % Int.ofNat (p * p) = 0) ↔
      (evalUni f (Int.ofNat x0) % Int.ofNat p = 0 ∧
        (evalUni f (Int.ofNat x0) / Int.ofNat p +
          evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0) := by
  obtain ⟨k, hk⟩ := taylor (Int.ofNat p) f (Int.ofNat x0) (Int.ofNat x1)
  rw [cast_add_mul, hk, cast_mul]
  exact key3 _ _ _ _ (by simp only [Int.ofNat_eq_coe]; omega)

theorem part3 (p : Nat) (f : UniPoly) (hp : 1 ≤ p) :
    (∀ x0 x1 : Int,
      evalUni f (x0 + Int.ofNat p * x1) % Int.ofNat (p * p) =
        (evalUni f x0 + Int.ofNat p * (evalUni (derivUni f) x0 * x1)) % Int.ofNat (p * p)) ∧
    uniPointCount f (p ^ 2) = greenberg2UniCount f p := by
  constructor
  · intro x0 x1
    obtain ⟨k, hk⟩ := taylor (Int.ofNat p) f x0 x1
    rw [hk, cast_mul, Int.add_mul_emod_self_left]
  · unfold uniPointCount greenberg2UniCount
    rw [len_filter_range, len_flatMap_range, Nat.pow_two, sumR_decomp]
    refine sumR_congr p _ _ (fun x0 _ => ?_)
    rw [len_filter_range]
    refine sumR_congr p _ _ (fun x1 _ => ?_)
    exact ind_congr (greenberg_point f p hp x0 x1)

theorem greenberg_sum (f : UniPoly) (p : Nat) :
    greenberg2UniCount f p = sumR p (fun x0 => sumR p (fun x1 =>
      if decide (evalUni f (Int.ofNat x0) % Int.ofNat p = 0 ∧
        (evalUni f (Int.ofNat x0) / Int.ofNat p +
          evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0) = true
      then 1 else 0)) := by
  unfold greenberg2UniCount
  rw [len_flatMap_range]
  refine sumR_congr p _ _ (fun x0 _ => ?_)
  rw [len_filter_range]

theorem part4_uni (p : Nat) (hp : IsPrimeNat p) (f : UniPoly) (hs : isSmoothUniModP f p) :
    uniPointCount f (p ^ 2) = uniPointCount f p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  rw [(part3 p f hp1).2, greenberg_sum]
  unfold uniPointCount
  rw [len_filter_range]
  refine sumR_congr p _ _ (fun x0 hx0 => ?_)
  by_cases hv : evalUni f (Int.ofNat x0) % Int.ofNat p = 0
  · rw [if_pos (decide_eq_true hv)]
    have hd := hs x0 hx0 hv
    refine (sumR_congr p _ _ (fun x1 _ => ?_)).trans
      (unique_sol hp (evalUni f (Int.ofNat x0) / Int.ofNat p) (evalUni (derivUni f) (Int.ofNat x0))
        (by simpa only [Int.ofNat_eq_coe] using hd))
    by_cases hc : (evalUni f (Int.ofNat x0) / Int.ofNat p +
        evalUni (derivUni f) (Int.ofNat x0) * Int.ofNat x1) % Int.ofNat p = 0
    · rw [if_pos (decide_eq_true ⟨hv, hc⟩), if_pos (by simpa only [Int.ofNat_eq_coe] using hc)]
    · rw [if_neg (fun e => hc (of_decide_eq_true e).2),
        if_neg (fun e => hc (by simpa only [Int.ofNat_eq_coe] using e))]
  · rw [if_neg (fun e => hv (of_decide_eq_true e))]
    rw [sumR_congr p _ (fun _ => 0) (fun x1 _ => if_neg (fun e => hv (of_decide_eq_true e).1)),
      sumR_const, Nat.mul_zero]

end OMA.S_mo_301959.D200W
namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

theorem bi_sum (F : BiPoly) (m : Nat) :
    biPointCount F m = sumR m (fun x => sumR m (fun y =>
      if decide (evalBi F (Int.ofNat x) (Int.ofNat y) % Int.ofNat m = 0) = true then 1 else 0)) := by
  unfold biPointCount
  rw [len_flatMap_range]
  refine sumR_congr m _ _ (fun x _ => ?_)
  rw [len_filter_range]

theorem emod_add_dvd (A B Y P : Int) (h : B % P = 0) : (A + B * Y) % P = A % P := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
  rw [hc, Int.mul_assoc, Int.add_mul_emod_self_left]

theorem part4_bi (p : Nat) (hp : IsPrimeNat p) (F : BiPoly) (hs : isSmoothBiModP F p) :
    biPointCount F (p ^ 2) = p * biPointCount F p := by
  have hp1 : 1 ≤ p := by have := hp.1; omega
  have hP : (0 : Int) < Int.ofNat p := by simp only [Int.ofNat_eq_coe]; omega
  rw [bi_sum, bi_sum, Nat.pow_two, sumR_decomp]
  rw [← sumR_mul]
  refine sumR_congr p _ _ (fun x0 hx0 => ?_)
  rw [← sumR_mul]
  rw [sumR_congr p _ (fun x1 => sumR p (fun y0 => sumR p (fun y1 =>
      if decide (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) %
        Int.ofNat (p * p) = 0) = true then 1 else 0)))
      (fun x1 _ => sumR_decomp p _ p)]
  rw [sumR_comm]
  refine sumR_congr p _ _ (fun y0 hy0 => ?_)
  -- fixed base point (x0, y0)
  let v := evalBi F (Int.ofNat x0) (Int.ofNat y0)
  let fx := evalBi (derivBiX F) (Int.ofNat x0) (Int.ofNat y0)
  let fy := evalBi (derivBiY F) (Int.ofNat x0) (Int.ofNat y0)
  have hpt : ∀ x1 y1 : Nat,
      (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) % Int.ofNat (p * p) = 0) ↔
        (v % Int.ofNat p = 0 ∧ (v / Int.ofNat p + (fx * Int.ofNat x1 + fy * Int.ofNat y1)) %
          Int.ofNat p = 0) := by
    intro x1 y1
    obtain ⟨k, hk⟩ := taylor_bi (Int.ofNat p) F (Int.ofNat x0) (Int.ofNat x1) (Int.ofNat y0)
      (Int.ofNat y1)
    rw [cast_add_mul, cast_add_mul, hk, cast_mul]
    exact key3 _ _ _ _ hP
  by_cases hv : v % Int.ofNat p = 0
  · rw [if_pos (decide_eq_true hv), Nat.mul_one]
    rcases hs x0 y0 hx0 hy0 hv with hfx | hfy
    · by_cases hfy0 : fy % Int.ofNat p = 0
      · -- only the x-direction matters
        have e1 : ∀ x1 : Nat, sumR p (fun y1 =>
            if decide (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) %
              Int.ofNat (p * p) = 0) = true then 1 else 0) =
            p * (if (v / Int.ofNat p + fx * (x1 : Int)) % (p : Int) = 0 then 1 else 0) := by
          intro x1
          refine (sumR_congr p _ (fun _ => if (v / Int.ofNat p + fx * (x1 : Int)) % (p : Int) = 0
            then 1 else 0) (fun y1 _ => ?_)).trans (sumR_const _ _)
          rw [show (if (v / Int.ofNat p + fx * (x1 : Int)) % (p : Int) = 0 then 1 else 0 : Nat) =
            if decide ((v / Int.ofNat p + fx * (x1 : Int)) % (p : Int) = 0) = true then 1 else 0
            from by simp only [decide_eq_true_eq]]
          refine ind_congr ((hpt x1 y1).trans ?_)
          rw [← Int.add_assoc, emod_add_dvd _ _ _ _ hfy0]
          simp only [Int.ofNat_eq_coe]
          exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
        rw [sumR_congr p _ _ (fun x1 _ => e1 x1), sumR_mul,
          unique_sol hp _ _ (by have hfx' : fx % Int.ofNat p ≠ 0 := hfx; simpa only [Int.ofNat_eq_coe] using hfx'), Nat.mul_one]
      · have e1 : ∀ x1 : Nat, sumR p (fun y1 =>
            if decide (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) %
              Int.ofNat (p * p) = 0) = true then 1 else 0) = 1 := by
          intro x1
          refine (sumR_congr p _ _ (fun y1 _ => ?_)).trans
            (unique_sol hp (v / Int.ofNat p + fx * Int.ofNat x1) fy
              (by simpa only [Int.ofNat_eq_coe] using hfy0))
          rw [show (if (v / Int.ofNat p + fx * Int.ofNat x1 + fy * (y1 : Int)) % (p : Int) = 0
              then 1 else 0 : Nat) =
            if decide ((v / Int.ofNat p + fx * Int.ofNat x1 + fy * (y1 : Int)) % (p : Int) = 0) = true
              then 1 else 0 from by simp only [decide_eq_true_eq]]
          refine ind_congr ((hpt x1 y1).trans ?_)
          rw [← Int.add_assoc]
          simp only [Int.ofNat_eq_coe]
          exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
        rw [sumR_congr p _ _ (fun x1 _ => e1 x1), sumR_const, Nat.mul_one]
    · have e1 : ∀ x1 : Nat, sumR p (fun y1 =>
          if decide (evalBi F (Int.ofNat (x0 + p * x1)) (Int.ofNat (y0 + p * y1)) %
            Int.ofNat (p * p) = 0) = true then 1 else 0) = 1 := by
        intro x1
        refine (sumR_congr p _ _ (fun y1 _ => ?_)).trans
          (unique_sol hp (v / Int.ofNat p + fx * Int.ofNat x1) fy
            (by have hfy' : fy % Int.ofNat p ≠ 0 := hfy; simpa only [Int.ofNat_eq_coe] using hfy'))
        rw [show (if (v / Int.ofNat p + fx * Int.ofNat x1 + fy * (y1 : Int)) % (p : Int) = 0
            then 1 else 0 : Nat) =
          if decide ((v / Int.ofNat p + fx * Int.ofNat x1 + fy * (y1 : Int)) % (p : Int) = 0) = true
            then 1 else 0 from by simp only [decide_eq_true_eq]]
        refine ind_congr ((hpt x1 y1).trans ?_)
        rw [← Int.add_assoc]
        simp only [Int.ofNat_eq_coe]
        exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      rw [sumR_congr p _ _ (fun x1 _ => e1 x1), sumR_const, Nat.mul_one]
  · rw [if_neg (fun e => hv (of_decide_eq_true e)), Nat.mul_zero]
    rw [sumR_congr p _ (fun _ => 0) (fun x1 _ => by
      rw [sumR_congr p _ (fun _ => 0) (fun y1 _ =>
        if_neg (fun e => hv ((hpt x1 y1).1 (of_decide_eq_true e)).1)), sumR_const, Nat.mul_zero]),
      sumR_const, Nat.mul_zero]

end OMA.S_mo_301959.D200W
namespace OMA.S_mo_301959.D200W

open OMA.S_mo_301959

theorem sq_dvd {p : Nat} (hp : IsPrimeNat p) : ∀ (k x : Nat),
    (p ^ (2 * k) ∣ x * x → p ^ k ∣ x) ∧ (p ^ (2 * k + 1) ∣ x * x → p ^ (k + 1) ∣ x)
  | 0, x => ⟨fun _ => by simp, fun h => by
      simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one] at h ⊢
      rcases euclid hp h with h1 | h1 <;> exact h1⟩
  | k + 1, x => by
    have hp0 : 0 < p := by have := hp.1; omega
    have hpx : ∀ e, 1 ≤ e → p ^ e ∣ x * x → ∃ y, x = p * y := by
      intro e he h
      have h1 : p ∣ x * x := Nat.dvd_trans (Nat.dvd_trans (by simp) (Nat.pow_dvd_pow p he)) h
      rcases euclid hp h1 with h2 | h2 <;> exact h2
    have hsq : ∀ y : Nat, x = p * y → x * x = p ^ 2 * (y * y) := by
      intro y hy; rw [hy, Nat.pow_two]; grind
    constructor
    · intro h
      obtain ⟨y, hy⟩ := hpx (2 * (k + 1)) (by omega) h
      rw [hsq y hy, show 2 * (k + 1) = 2 + 2 * k by omega, Nat.pow_add] at h
      have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := 2) hp0) h
      obtain ⟨t, ht⟩ := (sq_dvd hp k y).1 h2
      exact ⟨t, by rw [hy, ht, Nat.pow_succ]; grind⟩
    · intro h
      obtain ⟨y, hy⟩ := hpx (2 * (k + 1) + 1) (by omega) h
      rw [hsq y hy, show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, Nat.pow_add] at h
      have h2 := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := 2) hp0) h
      obtain ⟨t, ht⟩ := (sq_dvd hp k y).2 h2
      exact ⟨t, by rw [hy, ht, Nat.pow_succ, Nat.pow_succ]; grind⟩

theorem sq_dvd_iff {p : Nat} (hp : IsPrimeNat p) (n x : Nat) :
    p ^ n ∣ x * x ↔ p ^ (n - n / 2) ∣ x := by
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have e : n = 2 * (n / 2) := by omega
      have e2 : n - n / 2 = n / 2 := by omega
      rw [e2]
      rw [e] at h
      exact (sq_dvd hp (n / 2) x).1 h
    · have e : n = 2 * (n / 2) + 1 := by omega
      have e2 : n - n / 2 = n / 2 + 1 := by omega
      rw [e2]
      rw [e] at h
      exact (sq_dvd hp (n / 2) x).2 h
  · intro ⟨t, ht⟩
    refine Nat.dvd_trans (Nat.pow_dvd_pow p (show n ≤ 2 * (n - n / 2) by omega)) ⟨t * t, ?_⟩
    rw [ht, show 2 * (n - n / 2) = (n - n / 2) + (n - n / 2) by omega, Nat.pow_add]
    grind

theorem count_multiples (d m : Nat) (hd : 0 < d) :
    sumR (d * m) (fun x => if d ∣ x then 1 else 0) = m := by
  rw [sumR_decomp]
  have h1 : ∀ x0, x0 < d →
      sumR m (fun x1 => if d ∣ x0 + d * x1 then 1 else 0) = if x0 = 0 then m else 0 := by
    intro x0 hx0
    by_cases h0 : x0 = 0
    · subst h0
      rw [if_pos rfl, sumR_congr m _ (fun _ => 1) (fun x1 _ => if_pos ⟨x1, by omega⟩), sumR_const,
        Nat.mul_one]
    · rw [if_neg h0, sumR_congr m _ (fun _ => 0) (fun x1 _ => if_neg (fun h => h0 (by
        have h2 : d ∣ x0 := (Nat.dvd_add_left (Nat.dvd_mul_right d x1)).1 h
        exact Nat.eq_zero_of_dvd_of_lt h2 hx0))), sumR_const, Nat.mul_zero]
  rw [sumR_congr d _ _ h1]
  obtain ⟨d', rfl⟩ : ∃ d', d = 1 + d' := ⟨d - 1, by omega⟩
  rw [sumR_shift, sumR_congr d' _ (fun _ => 0) (fun x _ => if_neg (by omega)), sumR_const]
  simp [sumR_succ, sumR_zero]

theorem eval_x2 (x : Int) : evalUni polyX2 x = x * x := by
  simp only [polyX2, evalUni]
  grind

theorem eval_x2p (p : Nat) (x : Int) : evalUni (polyX2SubP p) x = x * x - Int.ofNat p := by
  simp only [polyX2SubP, evalUni]
  grind

theorem part1 (p n : Nat) (hp : IsPrimeNat p) (hn : 2 ≤ n) :
    sameSpecialFiber p polyX2 (polyX2SubP p) ∧
    uniPointCount polyX2 (p ^ n) = p ^ (n / 2) ∧
    uniPointCount (polyX2SubP p) (p ^ n) = 0 := by
  have hp2 := hp.1
  have hp0 : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold sameSpecialFiber modUniPoly polyX2 polyX2SubP
    simp only [List.map_cons, List.map_nil]
    have : (-Int.ofNat p) % Int.ofNat p = 0 % Int.ofNat p :=
      (Int.emod_eq_zero_of_dvd ⟨-1, by grind⟩).trans (Int.zero_emod _).symm
    rw [this]
  · unfold uniPointCount
    rw [len_filter_range]
    have e : p ^ n = p ^ (n - n / 2) * p ^ (n / 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [sumR_congr (p ^ n) _ (fun x => if p ^ (n - n / 2) ∣ x then 1 else 0) (fun x _ => by
      refine (ind_congr (Q := p ^ (n - n / 2) ∣ x) ?_).trans (by simp only [decide_eq_true_eq])
      rw [eval_x2, ← sq_dvd_iff hp, ← Int.dvd_iff_emod_eq_zero]
      simp only [Int.ofNat_eq_coe, ← Int.natCast_mul]
      exact Int.natCast_dvd_natCast)]
    rw [e]
    exact count_multiples _ _ (Nat.pow_pos hp0)
  · unfold uniPointCount
    rw [List.filter_eq_nil_iff.2, List.length_nil]
    intro x _ h
    have h1 := of_decide_eq_true h
    rw [eval_x2p, ← Int.dvd_iff_emod_eq_zero] at h1
    simp only [Int.ofNat_eq_coe] at h1
    have epw : (p : Int) ^ n = (p : Int) ^ (n - 2) * (p : Int) ^ 2 := by
      rw [← Int.pow_add]; congr 1; omega
    have hP : (p : Int) ∣ (p : Int) ^ n := ⟨(p : Int) ^ (n - 2) * p, by rw [epw]; grind⟩
    have hP2 : (p : Int) * p ∣ (p : Int) ^ n := ⟨(p : Int) ^ (n - 2), by rw [epw]; grind⟩
    have hpn : ((p ^ n : Nat) : Int) = (p : Int) ^ n := Int.natCast_pow p n
    rw [hpn] at h1
    have h2 : (p : Int) ∣ (x : Int) * x - p := Int.dvd_trans hP h1
    have h3 : (p : Int) ∣ (x : Int) * x := by
      have h9 := Int.dvd_add h2 (Int.dvd_refl (p : Int))
      have e9 : (x : Int) * x - p + p = x * x := by grind
      rwa [e9] at h9
    have h4 : (p : Int) ∣ (x : Int) := by
      rcases euclid_int hp h3 with h | h <;> exact h
    obtain ⟨y, hy⟩ := h4
    have h5 : (p : Int) * p ∣ (p : Int) := by
      have h6 := Int.dvd_trans hP2 h1
      obtain ⟨c, hc⟩ := h6
      exact ⟨y * y - c, by rw [hy] at hc; grind⟩
    obtain ⟨c, hc⟩ := h5
    have h7 : (p : Int) * c = 1 := by
      have hp0' : (p : Int) ≠ 0 := by omega
      apply Int.eq_of_mul_eq_mul_left hp0'
      grind
    have h8 := Int.le_of_dvd (by decide) ⟨c, h7.symm⟩
    omega

theorem part2 (p n : Nat) (hp : IsPrimeNat p) (hn : 2 ≤ n) (L : UniPoly → Int)
    (hL : ∀ f g : UniPoly, sameSpecialFiber p f g → L f = L g) :
    ¬ (∀ f : UniPoly, L f = Int.ofNat (uniPointCount f (p ^ n))) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := part1 p n hp hn
  have e := hL _ _ h1
  rw [h, h, h2, h3] at e
  have hp0 : 0 < p := by have := hp.1; omega
  have := Nat.pow_pos (n := n / 2) hp0
  simp only [Int.ofNat_eq_coe] at e
  omega

end OMA.S_mo_301959.D200W

open OMA.S_mo_301959 OMA.S_mo_301959.D200W in
theorem OMA.solution : type_of% @OMA.S_mo_301959.main :=
  ⟨fun p n hp hn => part1 p n hp hn,
   fun p n hp hn L hL => part2 p n hp hn L hL,
   fun p f hp => part3 p f hp,
   fun p hp => ⟨fun f hs => part4_uni p hp f hs, fun F hs => part4_bi p hp F hs⟩⟩
