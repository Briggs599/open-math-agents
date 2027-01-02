import OMAStatements.S_oeis_a187430_c3
import Mathlib

/-! Count the walks that start at any height `h` and end at `0`, by their first step. The counting
series `W h` satisfy a linear system between neighbouring heights. After the substitution
`X ↦ -X / (1 - X) ^ 2` this system has only one solution, because its off-diagonal part is divisible by
`X`. The solution is a second order linear recurrence in `h` whose coefficients `-X C` and `X C ^ 2`
come from the Catalan series `C = 1 + X C ^ 2`. Its value at `h = 0` is `(1 - X) ^ 2 C ^ 2`. -/

namespace TwoStep

open PowerSeries
noncomputable section

/-! ### Walks from height `h` to `0` -/

def Nb (x y : ℕ) : Prop := y = x + 1 ∨ y = x + 2 ∨ x = y + 1 ∨ x = y + 2

def St (n h : ℕ) (p : Fin (n + 1) → ℕ) : Prop :=
  p 0 = h ∧ p (Fin.last n) = 0 ∧ ∀ i : Fin n, Nb (p i.castSucc) (p i.succ)

def nb : ℕ → Finset ℕ
  | 0 => {1, 2}
  | 1 => {2, 3, 0}
  | h + 2 => {h + 3, h + 4, h + 1, h}

def w : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, h => ∑ k ∈ nb h, w n k

theorem w00 : w 0 0 = 1 := by rw [w]

theorem w0s (h : ℕ) : w 0 (h + 1) = 0 := by rw [w]

theorem w_s (n h : ℕ) : w (n + 1) h = ∑ k ∈ nb h, w n k := by rw [w]

theorem mem_nb : ∀ h k, k ∈ nb h ↔ Nb h k
  | 0, k => by
    show k ∈ ({1, 2} : Finset ℕ) ↔ _
    rw [Finset.mem_insert, Finset.mem_singleton]
    unfold Nb
    omega
  | 1, k => by
    show k ∈ ({2, 3, 0} : Finset ℕ) ↔ _
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    unfold Nb
    omega
  | h + 2, k => by
    show k ∈ ({h + 3, h + 4, h + 1, h} : Finset ℕ) ↔ _
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    unfold Nb
    omega

/-- Put a first height in front of a walk. -/
def cs {n : ℕ} (h : ℕ) (q : Fin (n + 1) → ℕ) : Fin (n + 1 + 1) → ℕ :=
  fun i => Fin.cases (motive := fun _ => ℕ) h q i

theorem cs_zero {n : ℕ} (h : ℕ) (q : Fin (n + 1) → ℕ) : cs h q 0 = h := rfl

theorem cs_succ {n : ℕ} (h : ℕ) (q : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : cs h q i.succ = q i := by
  unfold cs
  rw [Fin.cases_succ]

theorem st_cs {n h k : ℕ} {q : Fin (n + 1) → ℕ} (hk : Nb h k) (hq : St n k q) :
    St (n + 1) h (cs h q) := by
  refine ⟨cs_zero h q, ?_, ?_⟩
  · show cs h q (Fin.last n).succ = 0
    rw [cs_succ]
    exact hq.2.1
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show Nb (cs h q 0) (cs h q (Fin.succ 0))
      rw [cs_succ h q 0, hq.1]
      exact hk
    · show Nb (cs h q j.castSucc.succ) (cs h q j.succ.succ)
      rw [cs_succ, cs_succ]
      exact hq.2.2 j

theorem st_tail {n h : ℕ} {p : Fin (n + 1 + 1) → ℕ} (hp : St (n + 1) h p) :
    Nb h (p (Fin.succ 0)) ∧ St n (p (Fin.succ 0)) (fun i => p i.succ) := by
  have h0 : Nb (p 0) (p (Fin.succ 0)) := hp.2.2 0
  rw [hp.1] at h0
  refine ⟨h0, rfl, ?_, fun i => ?_⟩
  · show p (Fin.last n).succ = 0
    exact hp.2.1
  · have h1 : Nb (p i.castSucc.succ) (p i.succ.succ) := hp.2.2 i.succ
    exact h1

/-- A walk from its second height on. -/
def join (n h : ℕ) (x : Σ k : {k : ℕ // k ∈ nb h}, {q : Fin (n + 1) → ℕ // St n k.1 q}) :
    {p : Fin (n + 1 + 1) → ℕ // St (n + 1) h p} :=
  ⟨cs h x.2.1, st_cs ((mem_nb h x.1.1).1 x.1.2) x.2.2⟩

theorem join_bij (n h : ℕ) : Function.Bijective (join n h) := by
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨q, hq⟩⟩ ⟨⟨k', hk'⟩, ⟨q', hq'⟩⟩ e
    have e0 : cs h q = cs h q' := congrArg Subtype.val e
    have e1 : q = q' := by
      funext i
      have h1 := congrFun e0 i.succ
      rw [cs_succ, cs_succ] at h1
      exact h1
    subst e1
    have e2 : k = k' := hq.1.symm.trans hq'.1
    subst e2
    rfl
  · rintro ⟨p, hp⟩
    have h1 := st_tail hp
    refine ⟨⟨⟨p (Fin.succ 0), (mem_nb h _).2 h1.1⟩, ⟨fun i => p i.succ, h1.2⟩⟩, Subtype.ext ?_⟩
    show cs h (fun i => p i.succ) = p
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [cs_zero]
      exact hp.1.symm
    · rw [cs_succ]

theorem card_zero (h : ℕ) : Finite {p : Fin (0 + 1) → ℕ // St 0 h p} ∧
    Nat.card {p : Fin (0 + 1) → ℕ // St 0 h p} = w 0 h := by
  have h1 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by
    have h2 := i.2
    have h3 : ((0 : Fin (0 + 1)) : ℕ) = 0 := rfl
    omega)
  haveI hs : Subsingleton {p : Fin (0 + 1) → ℕ // St 0 h p} := by
    refine ⟨?_⟩
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    refine Subtype.ext (funext fun i => ?_)
    show p i = q i
    rw [h1 i, hp.1, hq.1]
  refine ⟨Finite.of_subsingleton, ?_⟩
  cases h with
  | zero =>
    have h2 : Nat.card {p : Fin (0 + 1) → ℕ // St 0 0 p} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨hs, ⟨⟨fun _ => 0, rfl, rfl, fun i => i.elim0⟩⟩⟩
    rw [h2, w00]
  | succ h =>
    haveI : IsEmpty {p : Fin (0 + 1) → ℕ // St 0 (h + 1) p} := ⟨by
      rintro ⟨p, hp⟩
      have h2 := hp.1
      have h3 := hp.2.1
      rw [h1 (Fin.last 0)] at h3
      omega⟩
    rw [Nat.card_of_isEmpty, w0s]

theorem card_w (n : ℕ) : ∀ h, Finite {p : Fin (n + 1) → ℕ // St n h p} ∧
    Nat.card {p : Fin (n + 1) → ℕ // St n h p} = w n h := by
  induction n with
  | zero => exact card_zero
  | succ n ih =>
    intro h
    haveI : ∀ k : {k : ℕ // k ∈ nb h}, Finite {q : Fin (n + 1) → ℕ // St n k.1 q} :=
      fun k => (ih k.1).1
    refine ⟨Finite.of_surjective _ (join_bij n h).2, ?_⟩
    refine (Nat.card_congr (Equiv.ofBijective _ (join_bij n h)).symm).trans
      (Nat.card_sigma.trans ?_)
    have h1 : ∑ k : {k : ℕ // k ∈ nb h}, Nat.card {q : Fin (n + 1) → ℕ // St n k.1 q} =
        ∑ k : {k : ℕ // k ∈ nb h}, w n k.1 := Finset.sum_congr rfl fun k _ => (ih k.1).2
    refine h1.trans ((Finset.sum_coe_sort (nb h) (fun k => w n k)).trans (w_s n h).symm)

/-! ### The linear system -/

theorem w_zero (n : ℕ) : w (n + 1) 0 = w n 1 + w n 2 := by
  have h1 : w (n + 1) 0 = ∑ k ∈ ({1, 2} : Finset ℕ), w n k := w_s n 0
  rw [h1, Finset.sum_insert (by simp), Finset.sum_singleton]

theorem w_one (n : ℕ) : w (n + 1) 1 = w n 2 + (w n 3 + w n 0) := by
  have h1 : w (n + 1) 1 = ∑ k ∈ ({2, 3, 0} : Finset ℕ), w n k := w_s n 1
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

theorem w_two (n h : ℕ) :
    w (n + 1) (h + 2) = w n (h + 3) + (w n (h + 4) + (w n (h + 1) + w n h)) := by
  have h1 : w (n + 1) (h + 2) = ∑ k ∈ ({h + 3, h + 4, h + 1, h} : Finset ℕ), w n k :=
    w_s n (h + 2)
  have a1 : h + 3 ∉ ({h + 4, h + 1, h} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have a2 : h + 4 ∉ ({h + 1, h} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have a3 : h + 1 ∉ ({h} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [h1, Finset.sum_insert a1, Finset.sum_insert a2, Finset.sum_insert a3, Finset.sum_singleton]

def W (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n => (w n h : ℚ)

theorem coeff_W (n h : ℕ) : coeff n (W h) = (w n h : ℚ) := coeff_mk _ _

theorem W_zero : W 0 = 1 + X * (W 1 + W 2) := by
  ext n
  cases n with
  | zero => rw [map_add, coeff_zero_X_mul, coeff_W, coeff_one, if_pos rfl, add_zero, w00,
      Nat.cast_one]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, map_add, coeff_W, coeff_W, coeff_W, coeff_one,
      if_neg (Nat.succ_ne_zero n), zero_add, w_zero, Nat.cast_add]

theorem W_one : W 1 = X * (W 2 + (W 3 + W 0)) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_W]
    exact (congrArg (Nat.cast : ℕ → ℚ) (w0s _)).trans Nat.cast_zero
  | succ n =>
    rw [coeff_succ_X_mul, map_add, map_add, coeff_W, coeff_W, coeff_W, coeff_W, w_one,
      Nat.cast_add, Nat.cast_add]

theorem W_two (h : ℕ) : W (h + 2) = X * (W (h + 3) + (W (h + 4) + (W (h + 1) + W h))) := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, coeff_W]
    exact (congrArg (Nat.cast : ℕ → ℚ) (w0s _)).trans Nat.cast_zero
  | succ n =>
    rw [coeff_succ_X_mul, map_add, map_add, map_add, coeff_W, coeff_W, coeff_W, coeff_W, coeff_W,
      w_two, Nat.cast_add, Nat.cast_add, Nat.cast_add]

/-! ### The substitution -/

def Q : ℚ⟦X⟧ := (1 - X)⁻¹

theorem hQ : (1 - X) * Q = 1 := PowerSeries.mul_inv_cancel _ (by simp)

def T : ℚ⟦X⟧ := -(X * Q ^ 2)

theorem hT : (1 - X) ^ 2 * T = -X := by
  unfold T
  linear_combination (-X * ((1 - X) * Q + 1)) * hQ

theorem sT : HasSubst T := by
  refine HasSubst.of_constantCoeff_zero' ?_
  unfold T
  rw [map_neg, map_mul, constantCoeff_X, zero_mul, neg_zero]

def φ (F : ℚ⟦X⟧) : ℚ⟦X⟧ := PowerSeries.subst T F

theorem φ_add (F H : ℚ⟦X⟧) : φ (F + H) = φ F + φ H := subst_add sT F H

theorem φ_mul (F H : ℚ⟦X⟧) : φ (F * H) = φ F * φ H := subst_mul sT F H

theorem φ_X : φ X = T := subst_X sT

theorem φ_one : φ 1 = 1 := by
  show PowerSeries.subst T (1 : ℚ⟦X⟧) = (1 : ℚ⟦X⟧)
  rw [← coe_substAlgHom sT]
  exact map_one _

/-- The linear system with the denominators cleared. -/
def Sys (F : ℕ → ℚ⟦X⟧) : Prop :=
  (1 - X) ^ 2 * F 0 = (1 - X) ^ 2 - X * (F 1 + F 2) ∧
  (1 - X) ^ 2 * F 1 = -X * (F 2 + (F 3 + F 0)) ∧
  ∀ h, (1 - X) ^ 2 * F (h + 2) = -X * (F (h + 3) + (F (h + 4) + (F (h + 1) + F h)))

theorem sys_W : Sys fun h => φ (W h) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · show (1 - X) ^ 2 * φ (W 0) = (1 - X) ^ 2 - X * (φ (W 1) + φ (W 2))
    have h1 : φ (W 0) = 1 + T * (φ (W 1) + φ (W 2)) := by
      rw [← φ_add, ← φ_X, ← φ_mul, ← φ_one, ← φ_add, ← W_zero]
    linear_combination (1 - X) ^ 2 * h1 + (φ (W 1) + φ (W 2)) * hT
  · show (1 - X) ^ 2 * φ (W 1) = -X * (φ (W 2) + (φ (W 3) + φ (W 0)))
    have h1 : φ (W 1) = T * (φ (W 2) + (φ (W 3) + φ (W 0))) := by
      rw [← φ_add, ← φ_add, ← φ_X, ← φ_mul, ← W_one]
    linear_combination (1 - X) ^ 2 * h1 + (φ (W 2) + (φ (W 3) + φ (W 0))) * hT
  · show (1 - X) ^ 2 * φ (W (h + 2)) =
      -X * (φ (W (h + 3)) + (φ (W (h + 4)) + (φ (W (h + 1)) + φ (W h))))
    have h1 : φ (W (h + 2)) =
        T * (φ (W (h + 3)) + (φ (W (h + 4)) + (φ (W (h + 1)) + φ (W h)))) := by
      rw [← φ_add, ← φ_add, ← φ_add, ← φ_X, ← φ_mul, ← W_two]
    linear_combination (1 - X) ^ 2 * h1 +
      (φ (W (h + 3)) + (φ (W (h + 4)) + (φ (W (h + 1)) + φ (W h)))) * hT

/-! ### One solution -/

theorem up {D E : ℚ⟦X⟧} {n : ℕ} (h : (1 - X) ^ 2 * D = X * E) (hE : (X : ℚ⟦X⟧) ^ n ∣ E) :
    (X : ℚ⟦X⟧) ^ (n + 1) ∣ D := by
  have h1 : D = Q ^ 2 * (X * E) := by
    linear_combination Q ^ 2 * h - D * ((1 - X) * Q + 1) * hQ
  rw [h1, pow_succ' (X : ℚ⟦X⟧) n]
  exact Dvd.dvd.mul_left (mul_dvd_mul_left X hE) _

theorem sys_dvd {F H : ℕ → ℚ⟦X⟧} (hF : Sys F) (hH : Sys H) (n : ℕ) :
    ∀ h, (X : ℚ⟦X⟧) ^ n ∣ F h - H h := by
  induction n with
  | zero => intro h; rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨f0, f1, f2⟩ := hF
    obtain ⟨g0, g1, g2⟩ := hH
    intro h
    rcases h with _ | _ | h
    · show (X : ℚ⟦X⟧) ^ (n + 1) ∣ F 0 - H 0
      refine up (E := -((F 1 - H 1) + (F 2 - H 2))) ?_ (dvd_neg.2 (dvd_add (ih 1) (ih 2)))
      linear_combination f0 - g0
    · show (X : ℚ⟦X⟧) ^ (n + 1) ∣ F 1 - H 1
      refine up (E := -((F 2 - H 2) + ((F 3 - H 3) + (F 0 - H 0)))) ?_
        (dvd_neg.2 (dvd_add (ih 2) (dvd_add (ih 3) (ih 0))))
      linear_combination f1 - g1
    · show (X : ℚ⟦X⟧) ^ (n + 1) ∣ F (h + 2) - H (h + 2)
      refine up (E := -((F (h + 3) - H (h + 3)) + ((F (h + 4) - H (h + 4)) +
        ((F (h + 1) - H (h + 1)) + (F h - H h))))) ?_
        (dvd_neg.2 (dvd_add (ih _) (dvd_add (ih _) (dvd_add (ih _) (ih _)))))
      linear_combination f2 h - g2 h

theorem sys_unique {F H : ℕ → ℚ⟦X⟧} (hF : Sys F) (hH : Sys H) (h : ℕ) : F h = H h := by
  refine sub_eq_zero.1 ?_
  ext n
  rw [map_zero]
  exact X_pow_dvd_iff.1 (sys_dvd hF hH (n + 1) h) n (Nat.lt_succ_self n)

/-! ### The solution -/

def Ca : ℚ⟦X⟧ := PowerSeries.mk fun n => (catalan n : ℚ)

theorem hC : X * Ca ^ 2 - Ca + 1 = 0 := by
  have h1 : Ca = PowerSeries.map (Nat.castRingHom ℚ) catalanSeries := by
    ext n
    rw [coeff_map, catalanSeries_coeff]
    exact coeff_mk _ _
  have h2 := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, ← h1] at h2
  linear_combination h2

def V : ℕ → ℚ⟦X⟧
  | 0 => (1 - X) ^ 2 * Ca ^ 2
  | 1 => -(X * Ca) * ((1 - X) ^ 2 * Ca ^ 2)
  | h + 2 => -(X * Ca) * V (h + 1) - X * Ca ^ 2 * V h

theorem V0 : V 0 = (1 - X) ^ 2 * Ca ^ 2 := by rw [V]

theorem V1 : V 1 = -(X * Ca) * ((1 - X) ^ 2 * Ca ^ 2) := by rw [V]

theorem V2 (h : ℕ) : V (h + 2) = -(X * Ca) * V (h + 1) - X * Ca ^ 2 * V h := by rw [V]

theorem sys_V : Sys V := by
  have e2 : V 2 = -(X * Ca) * V 1 - X * Ca ^ 2 * V 0 := V2 0
  have e3 : V 3 = -(X * Ca) * V 2 - X * Ca ^ 2 * V 1 := V2 1
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [e2, V1, V0]
    linear_combination ((1 - X) ^ 2 * (Ca * X + 1) * (Ca * X - Ca - 1)) * hC
  · rw [e3, e2, V1, V0]
    linear_combination (-Ca ^ 2 * X * (1 - X) ^ 2 * (Ca * X ^ 2 - 2 * Ca * X - 1)) * hC
  · have e4 : V (h + 4) = -(X * Ca) * V (h + 3) - X * Ca ^ 2 * V (h + 2) := V2 (h + 2)
    have e5 : V (h + 3) = -(X * Ca) * V (h + 2) - X * Ca ^ 2 * V (h + 1) := V2 (h + 1)
    rw [e4, e5, V2 h]
    generalize V (h + 1) = b
    generalize V h = a
    linear_combination (-X * (Ca ^ 2 * X ^ 2 * a - Ca ^ 2 * X * a + Ca * X ^ 2 * b -
      2 * Ca * X * b - Ca * a - a - b)) * hC

theorem φ_W_zero : φ (W 0) = (1 - X) ^ 2 * Ca ^ 2 := (sys_unique sys_W sys_V 0).trans V0

theorem final : 1 + (X * Q ^ 2) * φ (W 0) = Ca := by
  rw [φ_W_zero]
  linear_combination (X * Ca ^ 2 * ((1 - X) * Q + 1)) * hQ + hC

end

end TwoStep

theorem OMA.solution : type_of% @OMA.S_oeis_a187430_c3.main := by
  have h : (PowerSeries.mk fun n => (OMA.S_oeis_a187430_c3.a n : ℚ)) = TwoStep.W 0 := by
    unfold TwoStep.W
    refine congrArg PowerSeries.mk (funext fun n => ?_)
    exact congrArg (Nat.cast : ℕ → ℚ) (TwoStep.card_w n 0).2
  rw [h]
  exact TwoStep.final
