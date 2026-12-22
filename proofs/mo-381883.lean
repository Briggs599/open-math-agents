import OMAStatements.S_mo_381883
import Mathlib

open OMA.S_mo_381883

namespace D214M381

open Cardinal

theorem d214_lt (n : ℕ) : Cardinal.aleph.{0} n < alephOmega :=
  Cardinal.aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

theorem d214_iSup : alephOmega = ⨆ a : Set.Iio Ordinal.omega0.{0}, Cardinal.aleph.{0} a :=
  Cardinal.aleph_limit Ordinal.isSuccLimit_omega0

theorem d214_exists (x : Cardinal.{0}) (hx : x < alephOmega) :
    ∃ n : ℕ, x < Cardinal.aleph.{0} n := by
  rw [d214_iSup] at hx
  haveI : Nonempty (Set.Iio Ordinal.omega0.{0}) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hx
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.2
  exact ⟨n, hn ▸ hi⟩

theorem d214_le_of (c : Cardinal.{0}) (h : ∀ n : ℕ, Cardinal.aleph.{0} n ≤ c) :
    alephOmega ≤ c := by
  rw [d214_iSup]
  apply ciSup_le'
  intro i
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.2
  rw [hn]
  exact h n

theorem d214_sum : alephOmega = Cardinal.sum (fun n : ℕ => Cardinal.aleph.{0} n) := by
  apply le_antisymm
  · exact d214_le_of _ (fun n => Cardinal.le_sum (fun n : ℕ => Cardinal.aleph.{0} n) n)
  · calc Cardinal.sum (fun n : ℕ => Cardinal.aleph.{0} n)
        ≤ Cardinal.sum (fun _ : ℕ => alephOmega) :=
          Cardinal.sum_le_sum _ _ (fun n => (d214_lt n).le)
      _ = alephOmega := by
          rw [Cardinal.sum_const', Cardinal.mk_nat,
            Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph _)]

theorem d214_part1 : alephOmega.ord.cof = Cardinal.aleph0.{0} ∧
    (Cardinal.IsStrongLimit alephOmega ↔ ∀ n : ℕ, 2 ^ Cardinal.aleph.{0} n < alephOmega) := by
  refine ⟨?_, ⟨fun h n => h.isStrongPrelimit (d214_lt n), fun h => ?_⟩⟩
  · rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  · refine ⟨(Cardinal.aleph_pos _).ne', fun x hx => ?_⟩
    obtain ⟨n, hn⟩ := d214_exists x hx
    exact lt_of_le_of_lt (Cardinal.power_le_power_left two_ne_zero hn.le) (h n)

theorem d214_part2 : alephOmega < ((2 : Cardinal.{0}) ^ alephOmega).ord.cof ∧
    Cardinal.aleph.{0} (Ordinal.omega0 + 1) ≤ 2 ^ alephOmega := by
  refine ⟨Cardinal.lt_cof_ord_power (Cardinal.aleph0_le_aleph _) one_lt_two, ?_⟩
  rw [Ordinal.add_one_eq_succ, Cardinal.aleph_succ]
  exact Order.succ_le_of_lt (Cardinal.cantor _)

theorem d214_pow : (2 : Cardinal.{0}) ^ alephOmega =
    Cardinal.prod (fun n : ℕ => 2 ^ Cardinal.aleph.{0} n) := by
  rw [d214_sum, Cardinal.power_sum]

theorem d214_A_le_prod : alephOmega ≤ Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) := by
  apply d214_le_of
  intro m
  let X : ℕ → Type := fun j => (Cardinal.aleph.{0} j).out
  have hX : ∀ j, Nonempty (X j) := fun j =>
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact (Cardinal.aleph_pos _).ne')
  let d : ∀ j, X j := fun j => Classical.choice (hX j)
  have h1 : Cardinal.aleph.{0} m = #(X m) := (Cardinal.mk_out _).symm
  have h2 : Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) = #(∀ j, X j) := by
    rw [Cardinal.mk_pi]
    congr 1
    funext j
    exact (Cardinal.mk_out _).symm
  rw [h1, h2]
  classical
  exact Cardinal.mk_le_of_injective (f := fun x : X m => Function.update d m x)
    (Function.update_injective d m)

theorem d214_prod_pow : Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) ^ Cardinal.aleph0.{0} ≤
    Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) := by
  let X : ℕ → Type := fun j => (Cardinal.aleph.{0} j).out
  have h2 : Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) = #(∀ j, X j) := by
    rw [Cardinal.mk_pi]
    congr 1
    funext j
    exact (Cardinal.mk_out _).symm
  have hemb : ∀ n : ℕ, X (Nat.unpair n).2 ↪ X n := by
    intro n
    apply Classical.choice
    rw [← Cardinal.le_def]
    show #((Cardinal.aleph.{0} ((Nat.unpair n).2 : Ordinal)).out) ≤
      #((Cardinal.aleph.{0} (n : Ordinal)).out)
    rw [Cardinal.mk_out, Cardinal.mk_out, Cardinal.aleph_le_aleph]
    exact_mod_cast Nat.unpair_right_le n
  have e : #(ℕ → ∀ j, X j) = #(∀ j, X j) ^ Cardinal.aleph0.{0} := by
    rw [Cardinal.mk_arrow]
    simp only [Cardinal.lift_uzero, Cardinal.mk_nat]
  rw [h2, ← e]
  apply Cardinal.mk_le_of_injective (f := fun (g : ℕ → ∀ j, X j) (n : ℕ) =>
    hemb n (g (Nat.unpair n).1 (Nat.unpair n).2))
  intro g g' hgg
  funext k j
  have h := congrFun hgg (Nat.pair k j)
  simp only at h
  have h' := (hemb (Nat.pair k j)).injective h
  have hp : Nat.unpair (Nat.pair k j) = (k, j) := Nat.unpair_pair k j
  revert h'
  rw [hp]
  exact id

theorem d214_part3 : (2 ^ alephOmega = Cardinal.prod (fun n : ℕ => 2 ^ Cardinal.aleph.{0} n) ∧
      (Cardinal.IsStrongLimit alephOmega →
        2 ^ alephOmega = alephOmega ^ Cardinal.aleph0.{0} ∧
        alephOmega ^ Cardinal.aleph0.{0} = Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n))) := by
  refine ⟨d214_pow, fun hS => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · rw [d214_pow]
      calc Cardinal.prod (fun n : ℕ => 2 ^ Cardinal.aleph.{0} n)
          ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
            Cardinal.prod_le_prod _ _ (fun n => (hS.isStrongPrelimit (d214_lt n)).le)
        _ = alephOmega ^ Cardinal.aleph0.{0} := by
            rw [Cardinal.prod_const', Cardinal.mk_nat]
    · calc alephOmega ^ Cardinal.aleph0.{0} ≤ (2 ^ alephOmega) ^ Cardinal.aleph0.{0} :=
            Cardinal.power_le_power_right (Cardinal.cantor _).le
        _ = 2 ^ (alephOmega * Cardinal.aleph0.{0}) := Cardinal.power_mul.symm
        _ = 2 ^ alephOmega := by rw [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_aleph _)]
  · apply le_antisymm
    · calc alephOmega ^ Cardinal.aleph0.{0}
          ≤ Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) ^ Cardinal.aleph0.{0} :=
            Cardinal.power_le_power_right d214_A_le_prod
        _ ≤ Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n) := d214_prod_pow
    · calc Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n)
          ≤ Cardinal.prod (fun _ : ℕ => alephOmega) :=
            Cardinal.prod_le_prod _ _ (fun n => (d214_lt n).le)
        _ = alephOmega ^ Cardinal.aleph0.{0} := by
            rw [Cardinal.prod_const', Cardinal.mk_nat]

theorem d214_mkIio : #(Set.Iio alephOmega.ord) = Cardinal.lift.{1} alephOmega := by
  rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]

theorem d214_small_pow (hS : Cardinal.IsStrongLimit alephOmega) (c : Cardinal.{1})
    (hc : c < Cardinal.lift.{1} alephOmega) :
    c ^ Cardinal.aleph0.{1} ≤ Cardinal.lift.{1} alephOmega := by
  obtain ⟨y, hy, rfl⟩ := Cardinal.lt_lift_iff.mp hc
  have h0 : Cardinal.aleph0.{0} < alephOmega := by
    have := d214_lt 0
    rwa [Nat.cast_zero, Cardinal.aleph_zero] at this
  have hz : max y Cardinal.aleph0.{0} < alephOmega := max_lt hy h0
  have hz0 : max y Cardinal.aleph0.{0} ≠ 0 :=
    (lt_of_lt_of_le Cardinal.aleph0_pos (le_max_right _ _)).ne'
  have key : y ^ Cardinal.aleph0.{0} ≤ alephOmega := by
    calc y ^ Cardinal.aleph0.{0} ≤ (max y Cardinal.aleph0.{0}) ^ Cardinal.aleph0.{0} :=
          Cardinal.power_le_power_right (le_max_left _ _)
      _ ≤ (max y Cardinal.aleph0.{0}) ^ (max y Cardinal.aleph0.{0}) :=
          Cardinal.power_le_power_left hz0 (le_max_right _ _)
      _ = 2 ^ (max y Cardinal.aleph0.{0}) := Cardinal.power_self_eq (le_max_right _ _)
      _ ≤ alephOmega := (hS.isStrongPrelimit hz).le
  rw [← Cardinal.lift_aleph0.{1, 0}, ← Cardinal.lift_power, Cardinal.lift_le]
  exact key

theorem d214_part4 (hS : Cardinal.IsStrongLimit alephOmega)
    (𝒞 : Set (Set (Set.Iio alephOmega.ord)))
    (hsmall : ∀ S ∈ 𝒞, Cardinal.mk S < Cardinal.lift.{1, 0} alephOmega)
    (hcov : ∀ f : ℕ → Set.Iio alephOmega.ord, ∃ S ∈ 𝒞, Set.range f ⊆ S) :
    Cardinal.lift.{1, 0} (2 ^ alephOmega) ≤
      max (Cardinal.mk 𝒞) (Cardinal.lift.{1, 0} alephOmega) := by
  have h3 := (d214_part3.2 hS).1
  have hA : Cardinal.lift.{1, 0} (2 ^ alephOmega) = #(ℕ → Set.Iio alephOmega.ord) := by
    rw [h3, Cardinal.lift_power, Cardinal.mk_arrow, Cardinal.lift_uzero, d214_mkIio,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
  rw [hA]
  let s : 𝒞 → Set (ℕ → Set.Iio alephOmega.ord) := fun S => {f | Set.range f ⊆ S.1}
  have hU : (Set.univ : Set (ℕ → Set.Iio alephOmega.ord)) ⊆ ⋃ S, s S := by
    intro f _
    obtain ⟨S, hS𝒞, hf⟩ := hcov f
    exact Set.mem_iUnion.mpr ⟨⟨S, hS𝒞⟩, hf⟩
  have hbound : ∀ S : 𝒞, #(s S) ≤ Cardinal.lift.{1, 0} alephOmega := by
    intro S
    calc #(s S) ≤ #(ℕ → S.1) := Cardinal.mk_le_of_injective
          (f := fun f n => ⟨f.1 n, f.2 (Set.mem_range_self n)⟩) (by
            intro f g hfg
            apply Subtype.ext
            funext n
            exact congrArg Subtype.val (congrFun hfg n))
      _ = #S.1 ^ Cardinal.aleph0.{1} := by
          rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
      _ ≤ Cardinal.lift.{1, 0} alephOmega := d214_small_pow hS _ (hsmall S.1 S.2)
  have hle0 : Cardinal.aleph0.{1} ≤ Cardinal.lift.{1, 0} alephOmega := by
    rw [← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_le]
    exact Cardinal.aleph0_le_aleph _
  calc #(ℕ → Set.Iio alephOmega.ord)
      = #(Set.univ : Set (ℕ → Set.Iio alephOmega.ord)) := Cardinal.mk_univ.symm
    _ ≤ #(⋃ S, s S) := Cardinal.mk_le_mk_of_subset hU
    _ ≤ Cardinal.sum (fun S => #(s S)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : 𝒞 => Cardinal.lift.{1, 0} alephOmega) :=
        Cardinal.sum_le_sum _ _ hbound
    _ = #𝒞 * Cardinal.lift.{1, 0} alephOmega := Cardinal.sum_const' _ _
    _ ≤ max (max (#𝒞) (Cardinal.lift.{1, 0} alephOmega)) Cardinal.aleph0 :=
        Cardinal.mul_le_max _ _
    _ = max (#𝒞) (Cardinal.lift.{1, 0} alephOmega) :=
        max_eq_left (le_max_of_le_right hle0)

theorem d214_part5 (P : Type 0) [Preorder P] (κ : Cardinal.{0}) (hκ : κ ≤ alephOmega)
    (hP : Cardinal.mk P ≤ 2 ^ alephOmega)
    (hanti : ∀ A : Set P, IsForcingAntichain A → Cardinal.mk A ≤ κ) :
    Cardinal.mk (NiceName P) ≤ Cardinal.lift.{1, 0} (2 ^ alephOmega) := by
  have hβ : #{A : Set P // IsForcingAntichain A} ≤ 2 ^ alephOmega := by
    have hm : max #P Cardinal.aleph0 ≤ 2 ^ alephOmega :=
      max_le hP ((Cardinal.aleph0_le_aleph _).trans (Cardinal.cantor _).le)
    have hne : max #P Cardinal.aleph0 ≠ 0 :=
      (lt_of_lt_of_le Cardinal.aleph0_pos (le_max_right _ _)).ne'
    calc #{A : Set P // IsForcingAntichain A} ≤ #{t : Set P // #t ≤ κ} :=
          Cardinal.mk_le_of_injective (f := fun A => ⟨A.1, hanti A.1 A.2⟩) (by
            intro a b h
            simp only [Subtype.mk.injEq] at h
            exact Subtype.ext h)
      _ ≤ max #P Cardinal.aleph0 ^ κ := Cardinal.mk_bounded_set_le P κ
      _ ≤ max #P Cardinal.aleph0 ^ alephOmega := Cardinal.power_le_power_left hne hκ
      _ ≤ (2 ^ alephOmega) ^ alephOmega := Cardinal.power_le_power_right hm
      _ = 2 ^ alephOmega := by
          rw [← Cardinal.power_mul, Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]
  show #(Set.Iio alephOmega.ord → {A : Set P // IsForcingAntichain A}) ≤ _
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, d214_mkIio]
  calc Cardinal.lift.{1} #{A : Set P // IsForcingAntichain A} ^ Cardinal.lift.{1} alephOmega
      ≤ Cardinal.lift.{1} (2 ^ alephOmega) ^ Cardinal.lift.{1} alephOmega :=
        Cardinal.power_le_power_right (Cardinal.lift_le.mpr hβ)
    _ = Cardinal.lift.{1} ((2 ^ alephOmega) ^ alephOmega) := (Cardinal.lift_power _ _).symm
    _ = Cardinal.lift.{1} (2 ^ alephOmega) := by
        rw [← Cardinal.power_mul, Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph _)]

end D214M381

open D214M381 in
theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  exact ⟨d214_part1, d214_part2, d214_part3, fun hS 𝒞 h1 h2 => d214_part4 hS 𝒞 h1 h2,
    fun P _ κ hκ hP ha => d214_part5 P κ hκ hP ha⟩
