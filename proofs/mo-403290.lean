import OMAStatements.S_mo_403290
import Mathlib

open OMA.S_mo_403290

namespace D214M403

section P1

variable {M : ℕ} [NeZero M]

theorem d214_fix_card_nat (m : ℕ) :
    (Finset.univ.filter fun x : ZMod M => (m : ZMod M) * x = 0).card = Nat.gcd m M := by
  classical
  have h1 := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod M) m
  rw [Nat.card_zmod, Nat.gcd_comm] at h1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← h1]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, nsmul_eq_mul]))

theorem d214_fix_card (c : ℤ) :
    (Finset.univ.filter fun x : ZMod M => (c : ZMod M) * x = 0).card = Nat.gcd c.natAbs M := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg c
  · rw [Int.natAbs_natCast]
    simp only [Int.cast_natCast]
    exact d214_fix_card_nat m
  · have e : ∀ x : ZMod M, (((-(m : ℤ)) : ℤ) : ZMod M) * x = 0 ↔ (m : ZMod M) * x = 0 := by
      intro x
      push_cast
      rw [neg_mul, neg_eq_zero]
    rw [Finset.filter_congr (fun x _ => e x), d214_fix_card_nat, Int.natAbs_neg,
      Int.natAbs_natCast]

theorem d214_fixed (α : ℤ) (k : ℕ) :
    (Finset.univ.filter fun x : ZMod M => ((α : ZMod M) ^ k - 1) * x = 0).card =
      Nat.gcd (α ^ k - 1).natAbs M := by
  have e : ((α : ZMod M) ^ k - 1) = ((α ^ k - 1 : ℤ) : ZMod M) := by push_cast; ring
  rw [e]
  exact d214_fix_card _

theorem d214_per (a x : ZMod M) (k : ℕ) :
    (a ^ k - 1) * x = 0 ↔ MulAction.period a x ∣ k := by
  rw [← MulAction.pow_smul_eq_iff_period_dvd, smul_eq_mul, sub_mul, one_mul, sub_eq_zero]

theorem d214_reg_iff (a : ZMod M) (h : ℕ) (hh : 1 ≤ h) (ha : a ^ h = 1) (x : ZMod M) :
    (∀ k ∈ Finset.range h, 0 < k → (a ^ k - 1) * x ≠ 0) ↔ MulAction.period a x = h := by
  have hdiv : MulAction.period a x ∣ h := (d214_per a x h).mp (by rw [ha, sub_self, zero_mul])
  have hpos : 0 < MulAction.period a x := Nat.pos_of_dvd_of_pos hdiv hh
  constructor
  · intro H
    by_contra hne
    have hlt : MulAction.period a x < h := lt_of_le_of_ne (Nat.le_of_dvd hh hdiv) hne
    exact H _ (Finset.mem_range.mpr hlt) hpos ((d214_per a x _).mpr dvd_rfl)
  · intro hp k hk hk0 hzero
    have h2 := Nat.le_of_dvd hk0 ((d214_per a x k).mp hzero)
    rw [hp] at h2
    exact absurd (Finset.mem_range.mp hk) (not_lt.mpr h2)

theorem d214_fix_sum (a : ZMod M) (e : ℕ) (he : 0 < e) :
    (Finset.univ.filter fun x : ZMod M => (a ^ e - 1) * x = 0).card =
      ∑ d ∈ e.divisors, (Finset.univ.filter fun x : ZMod M => MulAction.period a x = d).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => MulAction.period a x) (t := e.divisors)]
  · apply Finset.sum_congr rfl
    intro d hd
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩
      exact h2
    · intro h2
      refine ⟨(d214_per a x e).mpr ?_, h2⟩
      rw [h2]
      exact Nat.dvd_of_mem_divisors hd
  · intro x hx
    have hx' : (a ^ e - 1) * x = 0 := by simpa using hx
    exact Nat.mem_divisors.mpr ⟨(d214_per a x e).mp hx', he.ne'⟩

theorem d214_reg_moebius (a : ZMod M) (h : ℕ) (hh : 1 ≤ h) :
    ((Finset.univ.filter fun x : ZMod M => MulAction.period a x = h).card : ℤ) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ((Finset.univ.filter fun x : ZMod M => (a ^ (h / d) - 1) * x = 0).card : ℤ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    (f := fun d => ((Finset.univ.filter fun x : ZMod M => MulAction.period a x = d).card : ℤ))
    (g := fun e => ((Finset.univ.filter fun x : ZMod M => (a ^ e - 1) * x = 0).card : ℤ))
    {e | e ∣ h} (fun m n hmn hn => dvd_trans hmn hn)).mp (by
      intro e he _
      show ∑ i ∈ e.divisors,
          ((Finset.univ.filter fun x : ZMod M => MulAction.period a x = i).card : ℤ) =
        ((Finset.univ.filter fun x : ZMod M => (a ^ e - 1) * x = 0).card : ℤ)
      rw [d214_fix_sum a e he, Nat.cast_sum])
  have h2 := key h hh (dvd_refl h)
  rw [← h2, Nat.sum_divisorsAntidiagonal (fun d e => (ArithmeticFunction.moebius d : ℤ) •
    ((Finset.univ.filter fun x : ZMod M => (a ^ e - 1) * x = 0).card : ℤ))]
  apply Finset.sum_congr rfl
  intro d _
  rw [smul_eq_mul]

/-- the rotation action of `ZMod h` on regular points -/
def d214_R (a : ZMod M) (h : ℕ) : Type := {x : ZMod M // MulAction.period a x = h}

theorem d214_per_mul (a : ZMod M) (h : ℕ) (hh : 1 ≤ h) (ha : a ^ h = 1) (j : ℕ) (x : ZMod M) :
    MulAction.period a (a ^ j * x) = MulAction.period a x := by
  apply Nat.dvd_antisymm
  · rw [← d214_per]
    have e : (a ^ MulAction.period a x - 1) * x = 0 := (d214_per a x _).mpr dvd_rfl
    calc (a ^ MulAction.period a x - 1) * (a ^ j * x) = a ^ j * ((a ^ MulAction.period a x - 1) * x) := by ring
      _ = 0 := by rw [e, mul_zero]
  · rw [← d214_per]
    have e : (a ^ MulAction.period a (a ^ j * x) - 1) * (a ^ j * x) = 0 :=
      (d214_per a _ _).mpr dvd_rfl
    have hinv : a ^ (h * j - j) * a ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hh), pow_mul, ha, one_pow]
    calc (a ^ MulAction.period a (a ^ j * x) - 1) * x
        = a ^ (h * j - j) * ((a ^ MulAction.period a (a ^ j * x) - 1) * (a ^ j * x)) := by
          rw [show a ^ (h * j - j) * ((a ^ MulAction.period a (a ^ j * x) - 1) * (a ^ j * x))
            = (a ^ (h * j - j) * a ^ j) * ((a ^ MulAction.period a (a ^ j * x) - 1) * x) by ring,
            hinv, one_mul]
      _ = 0 := by rw [e, mul_zero]

theorem d214_dvd_reg (a : ZMod M) (h : ℕ) (hh : 1 ≤ h) (ha : a ^ h = 1) :
    h ∣ (Finset.univ.filter fun x : ZMod M => MulAction.period a x = h).card := by
  classical
  haveI : NeZero h := ⟨by omega⟩
  letI act : AddAction (ZMod h) {x : ZMod M // MulAction.period a x = h} :=
    { vadd := fun k x => ⟨a ^ k.val * x.1, by rw [d214_per_mul a h hh ha]; exact x.2⟩
      zero_vadd := fun x => by
        apply Subtype.ext
        show a ^ (0 : ZMod h).val * x.1 = x.1
        rw [ZMod.val_zero, pow_zero, one_mul]
      add_vadd := fun k l x => by
        apply Subtype.ext
        show a ^ (k + l).val * x.1 = a ^ k.val * (a ^ l.val * x.1)
        rw [ZMod.val_add, ← pow_eq_pow_mod _ ha, pow_add, mul_assoc] }
  have hB := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod h)
    {x : ZMod M // MulAction.period a x = h}
  have hsum : (∑ g : ZMod h, Fintype.card (AddAction.fixedBy
      {x : ZMod M // MulAction.period a x = h} g)) =
      Fintype.card {x : ZMod M // MulAction.period a x = h} := by
    rw [Finset.sum_eq_single (0 : ZMod h)]
    · apply Fintype.card_congr
      exact Equiv.subtypeUnivEquiv (fun x => by
        rw [AddAction.mem_fixedBy]
        exact zero_vadd (ZMod h) x)
    · intro g _ hg
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun y => ?_⟩
      obtain ⟨x, hx⟩ := y
      rw [AddAction.mem_fixedBy] at hx
      have hx' : a ^ g.val * x.1 = x.1 := congrArg Subtype.val hx
      have hd : MulAction.period a x.1 ∣ g.val := by
        rw [← d214_per, sub_mul, one_mul, hx', sub_self]
      rw [x.2] at hd
      have hv : g.val ≠ 0 := fun e => hg ((ZMod.val_eq_zero g).mp e)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd
      exact absurd (ZMod.val_lt g) (not_lt.mpr this)
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  rw [hsum, ZMod.card] at hB
  rw [← Fintype.card_subtype, hB]
  exact Dvd.intro_left _ rfl

theorem d214_part1 (M : ℕ) [NeZero M] (α : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (ha : (α : ZMod M) ^ h = 1) :
    (∀ k : ℕ, (coxeterFixedSet M α k).card = Nat.gcd (α ^ k - 1).natAbs M) ∧
      ((coxeterRegularSet M α h).card : ℤ) =
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℤ) * (Nat.gcd (α ^ (h / d) - 1).natAbs M : ℤ) ∧
      h ∣ (coxeterRegularSet M α h).card := by
  have hreg : coxeterRegularSet M α h =
      Finset.univ.filter fun x : ZMod M => MulAction.period (α : ZMod M) x = h := by
    unfold coxeterRegularSet
    exact Finset.filter_congr (fun x _ => d214_reg_iff _ h hh ha x)
  refine ⟨fun k => d214_fixed α k, ?_, ?_⟩
  · rw [hreg, d214_reg_moebius _ h hh]
    apply Finset.sum_congr rfl
    intro d _
    rw [d214_fixed α (h / d)]
  · rw [hreg]
    exact d214_dvd_reg _ h hh ha

end P1

theorem d214_sum_mu (n : ℕ) (hn : n ≠ 1) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply_ne hn] at h
  exact h

theorem d214_part2 (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) [NeZero (q ^ n - 1)] :
    ((coxeterRegularSet (q ^ n - 1) (q : ℤ) n).card : ℤ) = irredPolyCountNum q n := by
  have hq1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have ha : ((q : ℤ) : ZMod (q ^ n - 1)) ^ n = 1 := by
    have h0 : ((q ^ n - 1 : ℕ) : ZMod (q ^ n - 1)) = 0 := ZMod.natCast_self _
    have e : (q : ZMod (q ^ n - 1)) ^ n = ((q ^ n - 1 : ℕ) : ZMod (q ^ n - 1)) + 1 := by
      rw [Nat.cast_sub hq1]
      push_cast
      ring
    rw [Int.cast_natCast, e, h0, zero_add]
  rw [(d214_part1 (q ^ n - 1) (q : ℤ) n (by omega) ha).2.1, irredPolyCountNum]
  have hterm : ∀ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      (Nat.gcd ((q : ℤ) ^ (n / d) - 1).natAbs (q ^ n - 1) : ℤ) =
      (ArithmeticFunction.moebius d : ℤ) * ((q : ℤ) ^ (n / d)) -
        (ArithmeticFunction.moebius d : ℤ) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have h1 : 1 ≤ q ^ (n / d) := Nat.one_le_pow _ _ (by omega)
    have hab : ((q : ℤ) ^ (n / d) - 1).natAbs = q ^ (n / d) - 1 := by
      rw [show ((q : ℤ) ^ (n / d) - 1) = ((q ^ (n / d) - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub h1]
        push_cast
        ring]
      exact Int.natAbs_natCast _
    have hdvd : q ^ (n / d) - 1 ∣ q ^ n - 1 :=
      Nat.pow_sub_one_dvd_pow_sub_one q (Nat.div_dvd_of_dvd hd')
    rw [hab, Nat.gcd_eq_left hdvd, Nat.cast_sub h1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, d214_sum_mu n (by omega), sub_zero]
  all_goals (apply Finset.sum_congr rfl; intro d _; first | rfl | (push_cast; ring))

theorem d214_part4 (q n : ℕ) (hq : 2 ≤ q) (hn : 3 ≤ n) (hodd : n % 2 = 1) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (-(q : ℤ)) n).card : ℤ) = irredPolyCountNum q n := by
  have hn' : Odd n := Nat.odd_iff.mpr hodd
  have ha : ((-(q : ℤ) : ℤ) : ZMod (q ^ n + 1)) ^ n = 1 := by
    have h0 : ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    push_cast
    rw [hn'.neg_pow]
    have : (q : ZMod (q ^ n + 1)) ^ n = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact h0
    rw [this, neg_neg]
  rw [(d214_part1 (q ^ n + 1) (-(q : ℤ)) n (by omega) ha).2.1, irredPolyCountNum]
  have hterm : ∀ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
      (Nat.gcd ((-(q : ℤ)) ^ (n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
      (ArithmeticFunction.moebius d : ℤ) * ((q : ℤ) ^ (n / d)) +
        (ArithmeticFunction.moebius d : ℤ) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := Nat.pos_of_mem_divisors hd |>.ne'
    have hodd1 : Odd (n / d) := hn'.of_dvd_nat (Nat.div_dvd_of_dvd hd')
    have hodd2 : Odd d := hn'.of_dvd_nat hd'
    have hab : ((-(q : ℤ)) ^ (n / d) - 1).natAbs = q ^ (n / d) + 1 := by
      rw [hodd1.neg_pow, show (-(q : ℤ) ^ (n / d) - 1) = -((q ^ (n / d) + 1 : ℕ) : ℤ) by
        push_cast
        ring]
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hdvd : q ^ (n / d) + 1 ∣ q ^ n + 1 := by
      have := hodd2.nat_add_dvd_pow_add_pow (q ^ (n / d)) 1
      rwa [one_pow, ← pow_mul, Nat.div_mul_cancel hd'] at this
    rw [hab, Nat.gcd_eq_left hdvd]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, d214_sum_mu n (by omega), add_zero]
  all_goals (apply Finset.sum_congr rfl; intro d _; first | rfl | (push_cast; ring))

theorem d214_geom (Q m r : ℕ) (hQ : 1 ≤ Q) (hr : Q ≡ 1 [MOD r]) :
    ∃ S : ℕ, Q ^ m - 1 = S * (Q - 1) ∧ S ≡ m [MOD r] := by
  refine ⟨∑ i ∈ Finset.range m, Q ^ i, ?_, ?_⟩
  · have h := geom_sum_mul_add (Q - 1) m
    rw [Nat.sub_add_cancel hQ] at h
    rw [← h, Nat.add_sub_cancel]
  · induction m with
    | zero => exact Nat.ModEq.refl 0
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 : Q ^ m ≡ 1 [MOD r] := by
        have := hr.pow m
        rwa [one_pow] at this
      exact ih.add h2

theorem d214_gcd3 (q n k : ℕ) (hq : 2 ≤ q) (hk : k ∣ n) (hn : 1 ≤ n) :
    Nat.gcd (q ^ k - 1) ((q ^ n - 1) / (q - 1)) =
      ((q ^ k - 1) / (q - 1)) * Nat.gcd (q - 1) (n / k) := by
  have hq1 : q ≡ 1 [MOD (q - 1)] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr dvd_rfl).symm
  have hqp : 0 < q - 1 := by omega
  obtain ⟨A, hA, -⟩ := d214_geom q k (q - 1) (by omega) hq1
  have hQ : q ^ k ≡ 1 [MOD (q - 1)] := by
    have := hq1.pow k
    rwa [one_pow] at this
  obtain ⟨S, hS, hSm⟩ := d214_geom (q ^ k) (n / k) (q - 1) (Nat.one_le_pow _ _ (by omega)) hQ
  have hn' : (q ^ k) ^ (n / k) = q ^ n := by rw [← pow_mul, Nat.mul_div_cancel' hk]
  rw [hn'] at hS
  have e1 : (q ^ k - 1) / (q - 1) = A := by rw [hA, Nat.mul_div_cancel _ hqp]
  have e2 : (q ^ n - 1) / (q - 1) = S * A := by
    rw [hS, hA, ← mul_assoc, Nat.mul_div_cancel _ hqp]
  rw [e1, e2, hA, mul_comm S A, Nat.gcd_mul_left]
  congr 1
  rw [Nat.gcd_comm, hSm.gcd_eq]
  exact Nat.gcd_comm _ _

theorem d214_part3b (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero ((q ^ n - 1) / (q - 1))] :
    ((coxeterRegularSet ((q ^ n - 1) / (q - 1)) (q : ℤ) n).card : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) *
        (((q ^ (n / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ) := by
  have hdvd : (q ^ n - 1) / (q - 1) ∣ q ^ n - 1 :=
    Nat.div_dvd_of_dvd (by simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd n))
  have ha : ((q : ℤ) : ZMod ((q ^ n - 1) / (q - 1))) ^ n = 1 := by
    have h0 : ((q ^ n - 1 : ℕ) : ZMod ((q ^ n - 1) / (q - 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero] at h0
    push_cast at h0 ⊢
    exact h0
  rw [(d214_part1 _ (q : ℤ) n (by omega) ha).2.1]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have h1 : 1 ≤ q ^ (n / d) := Nat.one_le_pow _ _ (by omega)
  have hab : ((q : ℤ) ^ (n / d) - 1).natAbs = q ^ (n / d) - 1 := by
    rw [show ((q : ℤ) ^ (n / d) - 1) = ((q ^ (n / d) - 1 : ℕ) : ℤ) by
      rw [Nat.cast_sub h1]
      push_cast
      ring]
    exact Int.natAbs_natCast _
  rw [hab, d214_gcd3 q n (n / d) hq (Nat.div_dvd_of_dvd hd') hn, Nat.div_div_self hd' (by omega)]

theorem d214_part3c (q : ℕ) (hq : 2 ≤ q) [NeZero ((q ^ 2 - 1) / (q - 1))] :
    (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card / 2 =
      if q % 2 = 0 then q / 2 else (q - 1) / 2 := by
  have hq1 : (q ^ 2 - 1) / (q - 1) = q + 1 := by
    have e : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have := Nat.sq_sub_sq q 1
      simpa using this
    rw [e, Nat.mul_div_cancel _ (by omega)]
  have hg : Nat.gcd (q - 1) 2 = if q % 2 = 0 then 1 else 2 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    split_ifs with h0
    · have : (q - 1) % 2 = 1 := by omega
      rw [this]
      rfl
    · have : (q - 1) % 2 = 0 := by omega
      rw [this]
      rfl
  have hT : (∑ d ∈ Nat.divisors 2, (ArithmeticFunction.moebius d : ℤ) *
        (((q ^ (2 / d) - 1) / (q - 1) * Nat.gcd (q - 1) d : ℕ) : ℤ)) =
      (q : ℤ) + 1 - (Nat.gcd (q - 1) 2 : ℤ) := by
    rw [show Nat.divisors 2 = {1, 2} from by decide, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2),
      Nat.div_one, Nat.div_self (by norm_num : 0 < 2), pow_one, Nat.div_self (by omega : 0 < q - 1),
      hq1, Nat.gcd_one_right, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    push_cast
    ring
  have h := (d214_part3b q 2 hq (by norm_num)).trans hT
  rw [hg] at h
  split_ifs at h ⊢ with h0
  · have : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card = q := by
      push_cast at h
      omega
    rw [this]
  · have : (coxeterRegularSet ((q ^ 2 - 1) / (q - 1)) (q : ℤ) 2).card = q - 1 := by
      push_cast at h
      omega
    rw [this]

theorem d214_gcd5 (q n k : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hk : k ∣ 2 * n) :
    Nat.gcd (q ^ k - 1) (q ^ n + 1) = if k ∣ n then Nat.gcd (q - 1) 2 else q ^ (k / 2) + 1 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hk
    omega
  split_ifs with hkn
  · have h1 : q ^ k ≡ 1 [MOD (q ^ k - 1)] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr dvd_rfl).symm
    have h2 : q ^ n ≡ 1 [MOD (q ^ k - 1)] := by
      obtain ⟨m, hm⟩ := hkn
      rw [hm, pow_mul]
      have := h1.pow m
      rwa [one_pow] at this
    have h3 : q ^ n + 1 ≡ 2 [MOD (q ^ k - 1)] := h2.add_right 1
    have hp : q ^ k % 2 = q % 2 := by
      rw [Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> norm_num [hk0]
    have h4 : q ^ k - 1 ≡ q - 1 [MOD 2] := by
      unfold Nat.ModEq
      have := Nat.one_le_pow k q (by omega)
      omega
    rw [Nat.gcd_comm, h3.gcd_eq, Nat.gcd_comm, h4.gcd_eq]
  · obtain ⟨c, hc⟩ := hk
    have hkeven : k % 2 = 0 := by
      by_contra hodd
      have hcop : Nat.Coprime k 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.odd_iff.mpr (by omega)
      have h2n : k ∣ 2 * n := ⟨c, hc⟩
      exact hkn (hcop.dvd_of_dvd_mul_left h2n)
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hnj : n = j * c := by
      have : 2 * n = 2 * (j * c) := by rw [hc, hj]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    have hcodd : c % 2 = 1 := by
      by_contra hce
      obtain ⟨s, hs⟩ : ∃ s, c = 2 * s := ⟨c / 2, by omega⟩
      exact hkn ⟨s, by rw [hj, hnj, hs]; ring⟩
    rw [show k / 2 = j by omega, hj]
    have hj1 : 1 ≤ q ^ j := Nat.one_le_pow _ _ (by omega)
    have hfac : q ^ (2 * j) - 1 = (q ^ j + 1) * (q ^ j - 1) := by
      have := Nat.sq_sub_sq (q ^ j) 1
      rw [one_pow, ← pow_mul, mul_comm j 2] at this
      exact this
    have hdA : q ^ j + 1 ∣ q ^ (2 * j) - 1 := ⟨q ^ j - 1, hfac⟩
    have hdB : q ^ j + 1 ∣ q ^ n + 1 := by
      have := (Nat.odd_iff.mpr hcodd).nat_add_dvd_pow_add_pow (q ^ j) 1
      rwa [one_pow, ← pow_mul, ← hnj] at this
    apply Nat.dvd_antisymm
    · set g := Nat.gcd (q ^ (2 * j) - 1) (q ^ n + 1) with hgdef
      have hA : q ^ (2 * j) ≡ 1 [MOD g] :=
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr (Nat.gcd_dvd_left _ _)).symm
      obtain ⟨t, ht⟩ : ∃ t, c = 2 * t + 1 := ⟨c / 2, by omega⟩
      have hpow : q ^ n = (q ^ (2 * j)) ^ t * q ^ j := by
        rw [hnj, ht, ← pow_mul, ← pow_add]
        congr 1
        ring
      have hB : q ^ n ≡ q ^ j [MOD g] := by
        rw [hpow]
        have := (hA.pow t).mul_right (q ^ j)
        rwa [one_pow, one_mul] at this
      have h0 : q ^ n + 1 ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)
      exact Nat.modEq_zero_iff_dvd.mp ((hB.symm.add_right 1).trans h0)
    · exact Nat.dvd_gcd hdA hdB

theorem d214_part5b (q n : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) [NeZero (q ^ n + 1)] :
    ((coxeterRegularSet (q ^ n + 1) (q : ℤ) (2 * n)).card : ℤ) =
      (∑ d ∈ n.divisors.filter (fun d => d % 2 = 1),
        (ArithmeticFunction.moebius d : ℤ) * ((q ^ (n / d) + 1 : ℕ) : ℤ)) +
      (Nat.gcd (q - 1) 2 : ℤ) * ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (2 * e) : ℤ) := by
  have ha : ((q : ℤ) : ZMod (q ^ n + 1)) ^ (2 * n) = 1 := by
    have h0 : ((q ^ n + 1 : ℕ) : ZMod (q ^ n + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0 ⊢
    have : (q : ZMod (q ^ n + 1)) ^ n = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact h0
    rw [mul_comm, pow_mul, this]
    norm_num
  rw [(d214_part1 (q ^ n + 1) (q : ℤ) (2 * n) (by omega) ha).2.1]
  have hterm : ∀ d ∈ (2 * n).divisors, (ArithmeticFunction.moebius d : ℤ) *
      (Nat.gcd ((q : ℤ) ^ (2 * n / d) - 1).natAbs (q ^ n + 1) : ℤ) =
      (ArithmeticFunction.moebius d : ℤ) *
        ((if 2 * n / d ∣ n then Nat.gcd (q - 1) 2 else q ^ (2 * n / d / 2) + 1 : ℕ) : ℤ) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have h1 : 1 ≤ q ^ (2 * n / d) := Nat.one_le_pow _ _ (by omega)
    have hab : ((q : ℤ) ^ (2 * n / d) - 1).natAbs = q ^ (2 * n / d) - 1 := by
      rw [show ((q : ℤ) ^ (2 * n / d) - 1) = ((q ^ (2 * n / d) - 1 : ℕ) : ℤ) by
        rw [Nat.cast_sub h1]
        push_cast
        ring]
      exact Int.natAbs_natCast _
    rw [hab, d214_gcd5 q n (2 * n / d) hq hn (Nat.div_dvd_of_dvd hd')]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1)]
  congr 1
  · have hset : (2 * n).divisors.filter (fun d => d % 2 = 1) =
        n.divisors.filter (fun d => d % 2 = 1) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, -⟩, hodd⟩
        refine ⟨⟨?_, by omega⟩, hodd⟩
        have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
        exact hcop.dvd_of_dvd_mul_left hd
      · rintro ⟨⟨hd, -⟩, hodd⟩
        exact ⟨⟨Dvd.dvd.mul_left hd 2, by omega⟩, hodd⟩
    rw [hset]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hodd⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have e1 : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
    have hnot : ¬ (2 * n / d ∣ n) := by
      rw [e1]
      rintro ⟨s, hs⟩
      obtain ⟨m, hm⟩ := hdn
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h] at hm; omega
        · exact h
      have : n / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
      rw [this] at hs
      have h2 : d * m = 2 * m * s := by rw [← hm]; exact hs
      have h3 : d = 2 * s := by
        have : m * d = m * (2 * s) := by rw [mul_comm m d, h2]; ring
        exact Nat.eq_of_mul_eq_mul_left hm0 this
      omega
    rw [if_neg hnot, e1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  · rw [Finset.mul_sum]
    have hset : (2 * n).divisors.filter (fun d => ¬ d % 2 = 1) =
        n.divisors.map ⟨fun e => 2 * e, fun a b h => by simpa using h⟩ := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hd, -⟩, hev⟩
        obtain ⟨e, rfl⟩ : ∃ e, d = 2 * e := ⟨d / 2, by omega⟩
        exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, by omega⟩, rfl⟩
      · rintro ⟨e, ⟨he, -⟩, rfl⟩
        show (2 * e ∣ 2 * n ∧ 2 * n ≠ 0) ∧ ¬ (2 * e % 2 = 1)
        exact ⟨⟨Nat.mul_dvd_mul_left 2 he, by omega⟩, by omega⟩
    rw [hset, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e he
    have hen := Nat.dvd_of_mem_divisors he
    show (ArithmeticFunction.moebius (2 * e) : ℤ) *
        ((if 2 * n / (2 * e) ∣ n then Nat.gcd (q - 1) 2 else q ^ (2 * n / (2 * e) / 2) + 1 : ℕ) : ℤ) =
      (Nat.gcd (q - 1) 2 : ℤ) * (ArithmeticFunction.moebius (2 * e) : ℤ)
    have e1 : 2 * n / (2 * e) = n / e := Nat.mul_div_mul_left n e (by norm_num)
    rw [e1, if_pos (Nat.div_dvd_of_dvd hen)]
    ring

end D214M403

open D214M403 in
theorem OMA.solution : type_of% @OMA.S_mo_403290.main := by
  refine ⟨fun M _ α h hh ha => d214_part1 M α h hh ha, fun q n hq hn _ => d214_part2 q n hq hn,
    fun q n hq hn => ⟨fun k hk => d214_gcd3 q n k hq hk hn, d214_part3b q n hq hn⟩,
    fun q hq _ => d214_part3c q hq, fun q n hq hn hodd _ => d214_part4 q n hq hn hodd,
    fun q n hq hn => ⟨fun k hk => d214_gcd5 q n k hq hn hk, d214_part5b q n hq hn⟩⟩
