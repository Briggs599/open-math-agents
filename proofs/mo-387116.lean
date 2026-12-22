import OMAStatements.S_mo_387116

namespace OMA.S_mo_387116.D185
open OMA.S_mo_387116
theorem a1 {M H : Type} (ev0 ev1 : H → M) (he : ∀ h, ev0 h = ev1 h) (f g : M) : A1Homotopy ev0 ev1 f g ↔ f = g :=
 ⟨fun h => by
   induction h with
   | refl => rfl
   | step h => exact he h
   | symm _ ih => exact ih.symm
   | trans _ _ i1 i2 => exact i1.trans i2, fun e => e ▸ .refl f⟩
section R
variable {A : Type} (Rg : RingData A) (za : ∀ x, Rg.add Rg.zero x = x) (az : ∀ x, Rg.add x Rg.zero = x)
 (zm : ∀ x, Rg.mul Rg.zero x = Rg.zero) (mz : ∀ x, Rg.mul x Rg.zero = Rg.zero)
include za az in
theorem L1 (f : Nat → A) (a : Nat) : ∀ n, (∀ k, k < n → k ≠ a → f k = Rg.zero) → finSum Rg n f = if a < n then f a else Rg.zero
 | 0, _ => (if_neg (Nat.not_lt_zero a)).symm
 | n+1, h => by
  show Rg.add _ _ = _
  rw [L1 f a n fun k hk e => h k (by omega) e]
  by_cases e : a < n
  · rw [if_pos e, if_pos (by omega), h n (by omega) (by omega), az]
  · by_cases e' : a = n
    · subst e'; rw [if_neg e, if_pos (by omega), za]
    · rw [if_neg e, if_neg (by omega), h n (by omega) (Ne.symm e'), za]
include za az zm mz in
theorem top (p q : Nat → A) (a b : Nat) (ha : ∀ k, a < k → p k = Rg.zero) (hb : ∀ k, b < k → q k = Rg.zero) :
  polyMul Rg p q (a+b) = Rg.mul (p a) (q b) := by
 unfold polyMul; rw [L1 Rg za az _ a (a+b+1) fun k _ e => ?_, if_pos (by omega), Nat.add_sub_cancel_left]
 by_cases h : a < k
 · rw [ha k h, zm]
 · rw [hb (a+b-k) (by omega), mz]
include za az zm mz in
theorem bot (p q : Nat → A) (a b : Nat) (ha : ∀ k, k < a → p k = Rg.zero) (hb : ∀ k, k < b → q k = Rg.zero) :
  polyMul Rg p q (a+b) = Rg.mul (p a) (q b) := by
 unfold polyMul; rw [L1 Rg za az _ a (a+b+1) fun k _ e => ?_, if_pos (by omega), Nat.add_sub_cancel_left]
 by_cases h : k < a
 · rw [ha k h, zm]
 · rw [hb (a+b-k) (by omega), mz]
end R
theorem ex_top {A : Type} (z : A) (p : Nat → A) : ∀ d, (∀ k, d < k → p k = z) → ∀ j, p j ≠ z → ∃ a, p a ≠ z ∧ ∀ k, a < k → p k = z
 | 0, h, j, hj => ⟨0, fun e => hj (by cases j with | zero => exact e | succ j => exact h _ (by omega)), h⟩
 | d+1, h, j, hj => by
  by_cases e : p (d+1) = z
  · exact ex_top z p d (fun k hk => by by_cases e' : k = d+1; exact e' ▸ e; exact h k (by omega)) j hj
  · exact ⟨d+1, e, h⟩
theorem ex_bot {A : Type} (z : A) (p : Nat → A) : ∀ n j, j < n → p j ≠ z → ∃ a, p a ≠ z ∧ ∀ k, k < a → p k = z
 | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
 | n+1, j, h, hj => by
  by_cases e : ∃ k, k < j ∧ p k ≠ z
  · obtain ⟨k, hk, hk'⟩ := e; exact ex_bot z p n k (by omega) hk'
  · exact ⟨j, hj, fun k hk => Classical.byContradiction fun h' => e ⟨k, hk, h'⟩⟩
theorem dz : ∀ x : Int × Int, dualAdd (0, 0) x = x := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
theorem zd : ∀ x : Int × Int, dualAdd x (0, 0) = x := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
theorem p2a {A : Type} (RA : RingData A) (hD : IsDomain RA) (dp dq : Nat) (p q : Nat → A) (hp : HasDegLe RA dp p) (hq : HasDegLe RA dq q)
  (hpq : polyMul RA p q = polyMono RA 0) : (∀ k : Nat, 1 ≤ k → p k = RA.zero) ∧ eval1 RA dp p = p 0 := by
 obtain ⟨za, az, zm, mz, one_ne, nzd⟩ := hD
 obtain ⟨jq, hjq⟩ : ∃ j, q j ≠ RA.zero := Classical.byContradiction fun h => one_ne (by
  have := congrFun hpq 0
  rw [show polyMono RA 0 0 = RA.one from if_pos rfl] at this; rw [← this]
  show RA.add RA.zero (RA.mul (p 0) (q (0-0))) = RA.zero
  rw [za, show q (0-0) = RA.zero from Classical.byContradiction fun h' => h ⟨_, h'⟩, mz])
 obtain ⟨b, hb, hb'⟩ := ex_top RA.zero q dq hq jq hjq
 have hk : ∀ k, 1 ≤ k → p k = RA.zero := fun k hk => Classical.byContradiction fun h => by
  obtain ⟨a, ha, ha'⟩ := ex_top RA.zero p dp hp k h
  have ak : k ≤ a := Nat.le_of_not_lt fun l => h (ha' k l)
  have := congrFun hpq (a+b); rw [top RA za az zm mz p q a b ha' hb'] at this
  rcases nzd _ _ (this.trans (if_neg (by omega))) with e | e
  · exact ha e
  · exact hb e
 refine ⟨hk, ?_⟩
 unfold eval1; rw [L1 RA za az p 0 (dp+1) (fun k _ e => hk k (by omega)), if_pos (by omega)]
theorem p3 (m dp dq : Nat) (p q : Nat → Int) (hp : HasDegLe intRing dp p) (hq : HasDegLe intRing dq q)
  (hpq : polyMul intRing p q = polyMono intRing m) : ∃ (k : Nat) (c : Int), (c = 1 ∨ c = -1) ∧ ∀ j : Nat, p j = if j = k then c else 0 := by
 have za : ∀ x : Int, intRing.add intRing.zero x = x := Int.zero_add
 have az : ∀ x : Int, intRing.add x intRing.zero = x := Int.add_zero
 have zm : ∀ x : Int, intRing.mul intRing.zero x = intRing.zero := Int.zero_mul
 have mz : ∀ x : Int, intRing.mul x intRing.zero = intRing.zero := Int.mul_zero
 have hm := congrFun hpq m; rw [show polyMono intRing m m = 1 from if_pos rfl] at hm
 obtain ⟨jp, hjp⟩ : ∃ j, p j ≠ 0 := Classical.byContradiction fun h => by
  unfold polyMul at hm; rw [L1 intRing za az _ (m+1) (m+1) fun k _ _ => ?_, if_neg (by omega)] at hm
  · exact absurd hm (by decide)
  · rw [show p k = 0 from Classical.byContradiction fun h' => h ⟨_, h'⟩]; exact zm _
 obtain ⟨jq, hjq⟩ : ∃ j, q j ≠ 0 := Classical.byContradiction fun h => by
  unfold polyMul at hm; rw [L1 intRing za az _ (m+1) (m+1) fun k _ _ => ?_, if_neg (by omega)] at hm
  · exact absurd hm (by decide)
  · rw [show q (m-k) = 0 from Classical.byContradiction fun h' => h ⟨_, h'⟩]; exact mz _
 obtain ⟨a, ha, ha'⟩ := ex_top 0 p dp hp jp hjp
 obtain ⟨b, hb, hb'⟩ := ex_top 0 q dq hq jq hjq
 obtain ⟨a', ha2, ha2'⟩ := ex_bot 0 p (jp+1) jp (by omega) hjp
 obtain ⟨b', hb2, hb2'⟩ := ex_bot 0 q (jq+1) jq (by omega) hjq
 have e1 := congrFun hpq (a+b); rw [top intRing za az zm mz p q a b ha' hb'] at e1
 have e2 := congrFun hpq (a'+b'); rw [bot intRing za az zm mz p q a' b' ha2' hb2'] at e2
 have s1 : a + b = m := Classical.byContradiction fun h => by
  rcases Int.mul_eq_zero.mp (e1.trans (if_neg h)) with e | e
  · exact ha e
  · exact hb e
 have s2 : a' + b' = m := Classical.byContradiction fun h => by
  rcases Int.mul_eq_zero.mp (e2.trans (if_neg h)) with e | e
  · exact ha2 e
  · exact hb2 e
 have l1 : a' ≤ a := Nat.le_of_not_lt fun l => ha (ha2' a l)
 have l2 : b' ≤ b := Nat.le_of_not_lt fun l => hb (hb2' b l)
 have e3 : p a * q b = 1 := e1.trans (if_pos s1)
 refine ⟨a, p a, ?_, fun j => ?_⟩
 · have h1 : (p a).natAbs * (q b).natAbs = 1 := by rw [← Int.natAbs_mul, e3]; rfl
   have h2 : (p a).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h1
   omega
 · by_cases e : j = a
   · subst e; exact (if_pos rfl).symm
   · rw [if_neg e]
     by_cases l : j < a
     · exact ha2' j (by omega)
     · exact ha' j (by omega)
end OMA.S_mo_387116.D185
open OMA.S_mo_387116 OMA.S_mo_387116.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_387116.main := by
 refine ⟨⟨fun ev0 ev1 he f g => a1 ev0 ev1 he f g, fun n ev0 ev1 he f g => a1 _ _ (fun (hs : Fin n → _) => funext fun i => he (hs i)) f g,
  fun f g => ⟨fun t => f + t * (g - f), by show f + 0 * (g - f) = f; rw [Int.zero_mul, Int.add_zero], by show f + 1 * (g - f) = g; rw [Int.one_mul]; omega⟩⟩,
  ⟨fun RA hD dp dq p q hp hq hpq => p2a RA hD dp dq p q hp hq hpq, funext fun n => ?_, by decide⟩, fun m dp dq p q hp hq hpq => p3 m dp dq p q hp hq hpq⟩
 match n with
 | 0 => decide
 | 1 => decide
 | 2 => decide
 | n+3 =>
  show finSum dualIntRing (n+4) _ = if n+3 = 0 then _ else _
  rw [L1 dualIntRing dz zd _ (n+4) (n+4) fun k hk _ => ?_, if_neg (by omega), if_neg (by omega)]
  by_cases h : k ≤ 1
  · show dualMul _ (nonRedUnitInv (n+3-k)) = (0, 0)
    rw [show nonRedUnitInv (n+3-k) = (0, 0) from by unfold nonRedUnitInv; rw [if_neg (by omega), if_neg (by omega)]]
    exact Prod.ext (Int.mul_zero _) (by show _ * 0 + _ * 0 = (0:Int); rw [Int.mul_zero, Int.mul_zero]; rfl)
  · show dualMul (nonRedUnit k) _ = (0, 0)
    rw [show nonRedUnit k = (0, 0) from by unfold nonRedUnit; rw [if_neg (by omega), if_neg (by omega)]]
    exact Prod.ext (Int.zero_mul _) (by show 0 * _ + 0 * _ = (0:Int); rw [Int.zero_mul, Int.zero_mul]; rfl)
