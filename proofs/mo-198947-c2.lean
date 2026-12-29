import OMAStatements.S_mo_198947_c2
import Mathlib

namespace LV42mo198947

open OMA.S_mo_198947_c2

theorem mem_R (q : ℚ) : q ∈ R ↔ ∀ p : ℕ, IsTwin p → ¬ p ∣ q.den := Iff.rfl

theorem coe_int (n : ℤ) : ((n : R) : ℚ) = (n : ℚ) := by
  first
  | simp
  | norm_cast

/-- An integer with no twin prime factor is a unit of `R`. -/
theorem isUnit_of_int (a : ℤ) (ha : a ≠ 0) (h : ∀ p : ℕ, IsTwin p → ¬ (p : ℤ) ∣ a) :
    IsUnit (a : R) := by
  have hmem : ((a : ℚ)⁻¹) ∈ R := by
    rw [mem_R]
    intro p hp hdvd
    have hden : ((a : ℚ)⁻¹).den = a.natAbs := by
      first
      | (rw [Rat.inv_intCast_den, if_neg ha])
      | simp [ha]
    rw [hden] at hdvd
    exact h p hp (Int.ofNat_dvd_left.mpr hdvd)
  refine isUnit_iff_exists_inv.mpr ⟨⟨(a : ℚ)⁻¹, hmem⟩, ?_⟩
  apply Subtype.ext
  show ((a : R) : ℚ) * (a : ℚ)⁻¹ = 1
  rw [coe_int]
  exact mul_inv_cancel₀ (Int.cast_ne_zero.mpr ha)

theorem den_isUnit (x : R) : IsUnit ((((x : ℚ).den : ℤ)) : R) := by
  apply isUnit_of_int
  · exact_mod_cast (x : ℚ).den_nz
  · intro p hp hdvd
    exact (mem_R _).mp x.2 p hp (Int.ofNat_dvd.mp hdvd)

theorem mul_den (x : R) : x * ((((x : ℚ).den : ℤ)) : R) = (((x : ℚ).num) : R) := by
  apply Subtype.ext
  show (x : ℚ) * ((((x : ℚ).den : ℤ) : R) : ℚ) = (((x : ℚ).num : R) : ℚ)
  rw [coe_int, coe_int]
  exact_mod_cast Rat.mul_den_eq_num (x : ℚ)

theorem assoc_num (x : R) : Associated x (((x : ℚ).num : ℤ) : R) :=
  ⟨(den_isUnit x).unit, by rw [IsUnit.unit_spec]; exact mul_den x⟩

theorem dvd_of_num (p : ℕ) (x : R) (h : (p : ℤ) ∣ (x : ℚ).num) : ((p : ℤ) : R) ∣ x := by
  have h1 : ((p : ℤ) : R) ∣ (((x : ℚ).num : ℤ) : R) := by
    obtain ⟨k, hk⟩ := h
    exact ⟨(k : R), by rw [hk, Int.cast_mul]⟩
  exact (assoc_num x).dvd_iff_dvd_right.mpr h1

/-- If a twin prime `p` divides `x` in `R`, it divides the numerator of `x`. -/
theorem dvd_num (p : ℕ) (hp : IsTwin p) (x : R) (h : ((p : ℤ) : R) ∣ x) :
    (p : ℤ) ∣ (x : ℚ).num := by
  obtain ⟨z, hz⟩ := h
  have hxq : (x : ℚ) = (p : ℚ) * (z : ℚ) := by
    rw [hz]
    show (((p : ℤ) : R) : ℚ) * (z : ℚ) = (p : ℚ) * (z : ℚ)
    rw [coe_int, Int.cast_natCast]
  have hzd : ¬ p ∣ (z : ℚ).den := (mem_R _).mp z.2 p hp
  have e1 : (((x : ℚ).num : ℤ) : ℚ) = (x : ℚ) * ((x : ℚ).den : ℚ) := (Rat.mul_den_eq_num _).symm
  have e2 : (((z : ℚ).num : ℤ) : ℚ) = (z : ℚ) * ((z : ℚ).den : ℚ) := (Rat.mul_den_eq_num _).symm
  have keyq : (((x : ℚ).num : ℤ) : ℚ) * ((z : ℚ).den : ℚ) =
      (p : ℚ) * (((z : ℚ).num : ℤ) : ℚ) * ((x : ℚ).den : ℚ) := by
    linear_combination ((z : ℚ).den : ℚ) * e1 - (p : ℚ) * ((x : ℚ).den : ℚ) * e2 +
      ((x : ℚ).den : ℚ) * ((z : ℚ).den : ℚ) * hxq
  have key : (x : ℚ).num * ((z : ℚ).den : ℤ) = (p : ℤ) * (z : ℚ).num * ((x : ℚ).den : ℤ) := by
    exact_mod_cast keyq
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
  have hd : (p : ℤ) ∣ (x : ℚ).num * ((z : ℚ).den : ℤ) :=
    ⟨(z : ℚ).num * ((x : ℚ).den : ℤ), by rw [key]; ring⟩
  rcases hpz.dvd_or_dvd hd with h1 | h1
  · exact h1
  · exact absurd (Int.ofNat_dvd.mp h1) hzd

theorem not_unit (p : ℕ) (hp : IsTwin p) : ¬ IsUnit (((p : ℤ) : R)) := by
  intro hu
  have h1 : ((p : ℤ) : R) ∣ (1 : R) := hu.dvd
  have h2 := dvd_num p hp 1 h1
  have h3 : (((1 : R) : ℚ)).num = 1 := by
    show (1 : ℚ).num = 1
    first
    | rfl
    | simp
  rw [h3] at h2
  have h4 : p ∣ (1 : ℤ).natAbs := Int.ofNat_dvd_left.mp h2
  rw [Int.natAbs_one] at h4
  exact hp.1.one_lt.ne' (Nat.dvd_one.mp h4)

theorem tw_prime (p : ℕ) (hp : IsTwin p) : Prime (((p : ℤ) : R)) := by
  refine ⟨?_, not_unit p hp, ?_⟩
  · intro h0
    have h := congrArg (fun r : R => (r : ℚ)) h0
    simp only [coe_int] at h
    have h' : ((p : ℤ) : ℚ) = 0 := h
    have h'' : p = 0 := by exact_mod_cast h'
    exact hp.1.ne_zero h''
  · intro a b hab
    have h1 := dvd_num p hp (a * b) hab
    have hab' : ((a * b : R) : ℚ) = (a : ℚ) * (b : ℚ) := rfl
    rw [hab'] at h1
    have e1 : (((a : ℚ).num : ℤ) : ℚ) = (a : ℚ) * ((a : ℚ).den : ℚ) := (Rat.mul_den_eq_num _).symm
    have e2 : (((b : ℚ).num : ℤ) : ℚ) = (b : ℚ) * ((b : ℚ).den : ℚ) := (Rat.mul_den_eq_num _).symm
    have e3 : ((((a : ℚ) * (b : ℚ)).num : ℤ) : ℚ) =
        ((a : ℚ) * (b : ℚ)) * (((a : ℚ) * (b : ℚ)).den : ℚ) := (Rat.mul_den_eq_num _).symm
    have keyq : ((((a : ℚ) * (b : ℚ)).num : ℤ) : ℚ) * (((a : ℚ).den : ℚ) * ((b : ℚ).den : ℚ)) =
        (((a : ℚ).num : ℤ) : ℚ) * (((b : ℚ).num : ℤ) : ℚ) * (((a : ℚ) * (b : ℚ)).den : ℚ) := by
      linear_combination (((a : ℚ).den : ℚ) * ((b : ℚ).den : ℚ)) * e3 -
        ((((a : ℚ) * (b : ℚ)).den : ℚ) * (((b : ℚ).num : ℤ) : ℚ)) * e1 -
        ((((a : ℚ) * (b : ℚ)).den : ℚ) * (a : ℚ) * ((a : ℚ).den : ℚ)) * e2
    have key : ((a : ℚ) * (b : ℚ)).num * (((a : ℚ).den : ℤ) * ((b : ℚ).den : ℤ)) =
        (a : ℚ).num * (b : ℚ).num * (((a : ℚ) * (b : ℚ)).den : ℤ) := by
      exact_mod_cast keyq
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.1
    have hdvd : (p : ℤ) ∣ (a : ℚ).num * (b : ℚ).num * (((a : ℚ) * (b : ℚ)).den : ℤ) := by
      rw [← key]
      exact Dvd.dvd.mul_right h1 _
    have hnd : ¬ (p : ℤ) ∣ (((a : ℚ) * (b : ℚ)).den : ℤ) := fun h =>
      (mem_R _).mp (a * b).2 p hp (Int.ofNat_dvd.mp h)
    rcases hpz.dvd_or_dvd hdvd with h2 | h2
    · rcases hpz.dvd_or_dvd h2 with h3 | h3
      · exact Or.inl (dvd_of_num p a h3)
      · exact Or.inr (dvd_of_num p b h3)
    · exact absurd h2 hnd

theorem prime_assoc (x : R) (hx : Prime x) :
    ∃ p : ℕ, IsTwin p ∧ Associated (((p : ℤ) : R)) x := by
  have hpn : Prime ((((x : ℚ).num : ℤ)) : R) := (assoc_num x).prime hx
  have hnum0 : (x : ℚ).num ≠ 0 := by
    intro h0
    apply hpn.ne_zero
    rw [h0, Int.cast_zero]
  obtain ⟨p, hp, hpd⟩ : ∃ p : ℕ, IsTwin p ∧ (p : ℤ) ∣ (x : ℚ).num := by
    by_contra hno
    push_neg at hno
    exact hpn.not_unit (isUnit_of_int _ hnum0 hno)
  exact ⟨p, hp, (tw_prime p hp).associated_of_dvd hx (dvd_of_num p x hpd)⟩

theorem tw_inj (p q : ℕ) (hp : IsTwin p) (hq : IsTwin q)
    (h : Associates.mk (((p : ℤ) : R)) = Associates.mk (((q : ℤ) : R))) : p = q := by
  rw [Associates.mk_eq_mk_iff_associated] at h
  have h2 := dvd_num p hp _ h.dvd
  have h3 : ((((q : ℤ) : R)) : ℚ).num = (q : ℤ) := by
    rw [coe_int]
    first
    | exact Rat.num_intCast _
    | simp
  rw [h3] at h2
  exact (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).mp (Int.ofNat_dvd.mp h2)

theorem solve : IsDomain R ∧
    ((Associates.mk '' {x : R | Prime x}).Infinite ↔
      {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) := by
  refine ⟨inferInstance, ?_⟩
  have himg : Associates.mk '' {x : R | Prime x} =
      (fun p : ℕ => Associates.mk (((p : ℤ) : R))) '' {p | IsTwin p} := by
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, hpx⟩ := prime_assoc x hx
      exact ⟨p, hp, Associates.mk_eq_mk_iff_associated.mpr hpx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, tw_prime p hp, rfl⟩
  have hinj : Set.InjOn (fun p : ℕ => Associates.mk (((p : ℤ) : R))) {p | IsTwin p} :=
    fun p hp q hq h => tw_inj p q hp hq h
  rw [himg, Set.infinite_image_iff hinj]
  constructor
  · intro hT
    by_contra hA
    rw [Set.not_infinite] at hA
    apply hT
    apply (hA.union (hA.image (fun p => p + 2))).subset
    intro p hp
    obtain ⟨hp1, q, hq, hpq | hpq⟩ := hp
    · rw [hpq] at hq
      exact Set.mem_union_left _ ⟨hp1, hq⟩
    · rw [hpq] at hp1
      exact Set.mem_union_right _ ⟨q, ⟨hq, hp1⟩, hpq.symm⟩
  · intro hA
    exact Set.Infinite.mono (fun p hp => ⟨hp.1, p + 2, hp.2, Or.inl rfl⟩) hA

end LV42mo198947

theorem OMA.solution : type_of% @OMA.S_mo_198947_c2.main := LV42mo198947.solve
