import OMAStatements.S_mo_405856

/-! Own proof of mo-405856 (lane D194).
  `Fˣ` acts on short Weierstrass curves by `u • (A, B) = (u⁴ A, u⁶ B)`; the isomorphism classes
  are exactly the orbits.
  * `#{(A, B) | 4A³ + 27B² ≠ 0} = q (q - 1)`: the discriminant locus is parametrised by
    `t ↦ (-3t², 2t³)` (inverse `(A, B) ↦ -3B / (2A)`).
  * A unit `u` fixes every curve if `u² = 1`, exactly the curves with `B = 0` if `u⁴ = 1 ≠ u²`,
    exactly the curves with `A = 0` if `u⁶ = 1 ≠ u²`, and nothing otherwise.
  * In the cyclic group `Fˣ` of order `q - 1`, `#{u | uⁿ = 1} = gcd n (q - 1)`.
  * Burnside's lemma then gives `(q - 1) · #orbits = 2 (q - 1)(q - 2) + (q - 1)(g₄ + g₆)`.
  * Mass formula: every orbit `C` satisfies `|C| · |Aut C| = q - 1` (orbit-stabiliser), so
    `∑ 1 / |Aut C| = ∑ |C| / (q - 1) = q (q - 1) / (q - 1) = q`. -/

namespace OMA.S_mo_405856.Proof
open OMA.S_mo_405856

section Act
variable {F : Type*} [Field F]

/-- Build a curve from its coefficients. -/
def e4Mk (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : ShortWeierstrass F :=
  (⟨(a, b), h⟩ : {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0})

theorem e4_ext {E E' : ShortWeierstrass F} (h1 : E.1.1 = E'.1.1) (h2 : E.1.2 = E'.1.2) :
    E = E' :=
  Subtype.ext (Prod.ext h1 h2)

theorem e4_disc (E : ShortWeierstrass F) : 4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2 ≠ 0 := E.2

/-- The scaling `u • (A, B) = (u⁴ A, u⁶ B)`. -/
def e4Smul (u : Fˣ) (E : ShortWeierstrass F) : ShortWeierstrass F :=
  e4Mk ((u : F) ^ 4 * E.1.1) ((u : F) ^ 6 * E.1.2) (by
    have h : 4 * ((u : F) ^ 4 * E.1.1) ^ 3 + 27 * ((u : F) ^ 6 * E.1.2) ^ 2 =
        (u : F) ^ 12 * (4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2) := by ring
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ u.ne_zero) (e4_disc E))

instance e4MulAction : MulAction Fˣ (ShortWeierstrass F) where
  smul := e4Smul
  one_smul E := by
    show e4Smul 1 E = E
    apply e4_ext
    · show ((1 : Fˣ) : F) ^ 4 * E.1.1 = E.1.1
      rw [Units.val_one, one_pow, one_mul]
    · show ((1 : Fˣ) : F) ^ 6 * E.1.2 = E.1.2
      rw [Units.val_one, one_pow, one_mul]
  mul_smul u v E := by
    show e4Smul (u * v) E = e4Smul u (e4Smul v E)
    apply e4_ext
    · show ((u * v : Fˣ) : F) ^ 4 * E.1.1 = (u : F) ^ 4 * ((v : F) ^ 4 * E.1.1)
      rw [Units.val_mul]
      ring
    · show ((u * v : Fˣ) : F) ^ 6 * E.1.2 = (u : F) ^ 6 * ((v : F) ^ 6 * E.1.2)
      rw [Units.val_mul]
      ring

theorem e4_smul_fst (u : Fˣ) (E : ShortWeierstrass F) : (u • E).1.1 = (u : F) ^ 4 * E.1.1 := rfl

theorem e4_smul_snd (u : Fˣ) (E : ShortWeierstrass F) : (u • E).1.2 = (u : F) ^ 6 * E.1.2 := rfl

theorem e4_smul_eq_self_iff (u : Fˣ) (E : ShortWeierstrass F) :
    u • E = E ↔ ((u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2) := by
  constructor
  · intro h
    exact ⟨by rw [← e4_smul_fst, h], by rw [← e4_smul_snd, h]⟩
  · intro h
    exact e4_ext (by rw [e4_smul_fst]; exact h.1) (by rw [e4_smul_snd]; exact h.2)

theorem e4_iso_iff (E E' : ShortWeierstrass F) :
    ellipticIso F E E' ↔ MulAction.orbitRel Fˣ (ShortWeierstrass F) E E' := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    have hE' : E' = u • E := e4_ext (by rw [e4_smul_fst]; exact h1) (by rw [e4_smul_snd]; exact h2)
    exact ⟨u⁻¹, by rw [hE', inv_smul_smul]⟩
  · rintro ⟨v, hv⟩
    refine ⟨v⁻¹, ?_, ?_⟩
    · rw [← hv, e4_smul_fst, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, one_mul]
    · rw [← hv, e4_smul_snd, ← mul_assoc, ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_pow, one_mul]

/-- Isomorphism classes are the orbits of the scaling action. -/
def e4ModEquiv : Quotient (ellipticIsoSetoid F) ≃ Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)) :=
  Quotient.congrRight (fun a b => e4_iso_iff a b)

theorem e4_units_pow (u : Fˣ) (n : ℕ) : u ^ n = 1 ↔ (u : F) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]

theorem e4_mul_eq_self_iff (x a : F) : x * a = a ↔ a = 0 ∨ x = 1 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h' : (x - 1) * a = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right ha)
  · rintro (h | h)
    · rw [h, mul_zero]
    · rw [h, one_mul]

theorem e4_four_ne (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  have h : (4 : F) = 2 * 2 := by norm_num
  rw [h]
  exact mul_ne_zero h2 h2

theorem e4_27_ne (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := by
  have h : (27 : F) = 3 * 3 * 3 := by norm_num
  rw [h]
  exact mul_ne_zero (mul_ne_zero h3 h3) h3

end Act

section Count
variable {F : Type*} [Field F]

open Classical in
/-- Inverse of the cusp parametrisation. -/
noncomputable def e4Cusp (p : F × F) : F := if p.1 = 0 then 0 else -3 * p.2 / (2 * p.1)

theorem e4_cusp_left (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : F) :
    e4Cusp ((-3 * t ^ 2, 2 * t ^ 3) : F × F) = t := by
  simp only [e4Cusp]
  by_cases ht : t = 0
  · have h0 : (-3 * t ^ 2 : F) = 0 := by rw [ht]; ring
    rw [if_pos h0, ht]
  · have h3t : (-3 * t ^ 2 : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 ht)
    rw [if_neg h3t, div_eq_iff (mul_ne_zero h2 h3t)]
    ring

theorem e4_cusp_inv (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (A B : F)
    (hp : 4 * A ^ 3 + 27 * B ^ 2 = 0) :
    -3 * e4Cusp ((A, B) : F × F) ^ 2 = A ∧ 2 * e4Cusp ((A, B) : F × F) ^ 3 = B := by
  simp only [e4Cusp]
  by_cases hA : A = 0
  · have hB2 : (27 : F) * B ^ 2 = 0 := by rw [hA] at hp; linear_combination hp
    have hB : B = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).mp
        ((mul_eq_zero.mp hB2).resolve_left (e4_27_ne h3))
    rw [if_pos hA, hA, hB]
    constructor <;> ring
  · rw [if_neg hA]
    have h2A : (2 : F) * A ≠ 0 := mul_ne_zero h2 hA
    have h1 : -3 * B / (2 * A) * (2 * A) = -3 * B := div_mul_cancel₀ _ h2A
    have h4A2 : (4 : F) * A ^ 2 ≠ 0 := mul_ne_zero (e4_four_ne h2) (pow_ne_zero 2 hA)
    have h4A3 : (4 : F) * A ^ 3 ≠ 0 := mul_ne_zero (e4_four_ne h2) (pow_ne_zero 3 hA)
    constructor
    · have e : (-3 * (-3 * B / (2 * A)) ^ 2 - A) * (4 * A ^ 2) = 0 := by
        linear_combination (-3 * (2 * A * (-3 * B / (2 * A)) - 3 * B)) * h1 - hp
      have e' := (mul_eq_zero.mp e).resolve_right h4A2
      linear_combination e'
    · have e : (2 * (-3 * B / (2 * A)) ^ 3 - B) * (4 * A ^ 3) = 0 := by
        linear_combination (4 * A ^ 2 * (-3 * B / (2 * A)) ^ 2 -
          6 * A * B * (-3 * B / (2 * A)) + 9 * B ^ 2) * h1 - B * hp
      have e' := (mul_eq_zero.mp e).resolve_right h4A3
      linear_combination e'

/-- The discriminant locus is a copy of `F`. -/
noncomputable def e4CuspEquiv (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} where
  toFun t := ⟨(-3 * t ^ 2, 2 * t ^ 3), by
    show 4 * (-3 * t ^ 2) ^ 3 + 27 * (2 * t ^ 3) ^ 2 = 0
    ring⟩
  invFun p := e4Cusp p.1
  left_inv t := e4_cusp_left h2 h3 t
  right_inv := by
    rintro ⟨⟨A, B⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · exact (e4_cusp_inv h2 h3 A B hp).1
    · exact (e4_cusp_inv h2 h3 A B hp).2

noncomputable instance e4Fintype [Fintype F] : Fintype (ShortWeierstrass F) := by
  classical
  exact (inferInstance : Fintype {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 ≠ 0})

theorem e4_card_sw [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (ShortWeierstrass F) = Fintype.card F * (Fintype.card F - 1) := by
  classical
  have hZ : Nat.card {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} = Fintype.card F := by
    rw [← Nat.card_congr (e4CuspEquiv h2 h3), Nat.card_eq_fintype_card]
  show Nat.card {p : F × F // ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_prod,
    ← Nat.card_eq_fintype_card (α := {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0}), hZ,
    Nat.mul_sub_one]

/-- Curves with `B = 0`. -/
def e4B0Equiv (h2 : (2 : F) ≠ 0) :
    {E : ShortWeierstrass F // E.1.2 = 0} ≃ {a : F // a ≠ 0} where
  toFun E := ⟨E.1.1.1, fun ha => e4_disc E.1 (by rw [ha, E.2]; ring)⟩
  invFun a := ⟨e4Mk a.1 0 (by
    intro h
    apply a.2
    have h' : (4 : F) * a.1 ^ 3 = 0 := by linear_combination h
    exact (pow_eq_zero_iff (n := 3) (by norm_num)).mp
      ((mul_eq_zero.mp h').resolve_left (e4_four_ne h2))), rfl⟩
  left_inv E := Subtype.ext (e4_ext rfl E.2.symm)
  right_inv a := Subtype.ext rfl

/-- Curves with `A = 0`. -/
def e4A0Equiv (h3 : (3 : F) ≠ 0) :
    {E : ShortWeierstrass F // E.1.1 = 0} ≃ {b : F // b ≠ 0} where
  toFun E := ⟨E.1.1.2, fun hb => e4_disc E.1 (by rw [hb, E.2]; ring)⟩
  invFun b := ⟨e4Mk 0 b.1 (by
    intro h
    apply b.2
    have h' : (27 : F) * b.1 ^ 2 = 0 := by linear_combination h
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp
      ((mul_eq_zero.mp h').resolve_left (e4_27_ne h3))), rfl⟩
  left_inv E := Subtype.ext (e4_ext E.2.symm rfl)
  right_inv b := Subtype.ext rfl

theorem e4_card_ne_zero [Fintype F] : Nat.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
  rw [← Nat.card_congr unitsEquivNeZero, Nat.card_units, Nat.card_eq_fintype_card]

theorem e4_card_b0 [Fintype F] (h2 : (2 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // E.1.2 = 0} = Fintype.card F - 1 := by
  rw [Nat.card_congr (e4B0Equiv h2), e4_card_ne_zero]

theorem e4_card_a0 [Fintype F] (h3 : (3 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // E.1.1 = 0} = Fintype.card F - 1 := by
  rw [Nat.card_congr (e4A0Equiv h3), e4_card_ne_zero]

theorem e4_arith (q : ℕ) (hq : 2 ≤ q) : q * (q - 1) = (q - 1) * (q - 2) + (q - 1) + (q - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  ring

theorem e4_fix_card [Fintype F] [DecidableEq Fˣ] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (u : Fˣ) :
    Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
      (if u ^ 2 = 1 then (Fintype.card F - 1) * (Fintype.card F - 2) else 0) +
      (if u ^ 4 = 1 then Fintype.card F - 1 else 0) +
      (if u ^ 6 = 1 then Fintype.card F - 1 else 0) := by
  have hmem : ∀ E : ShortWeierstrass F, E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔
      ((u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2) := fun E => by
    rw [MulAction.mem_fixedBy]
    exact e4_smul_eq_self_iff u E
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h42 : u ^ 4 = (u ^ 2) ^ 2 := pow_mul u 2 2
  have h62 : u ^ 6 = (u ^ 2) ^ 3 := pow_mul u 2 3
  have h642 : u ^ 6 = u ^ 4 * u ^ 2 := pow_add u 4 2
  by_cases hu2 : u ^ 2 = 1
  · have hu4 : u ^ 4 = 1 := by rw [h42, hu2, one_pow]
    have hu6 : u ^ 6 = 1 := by rw [h62, hu2, one_pow]
    rw [if_pos hu2, if_pos hu4, if_pos hu6]
    have hall : ∀ E : ShortWeierstrass F, E ∈ MulAction.fixedBy (ShortWeierstrass F) u := by
      intro E
      rw [hmem]
      rw [(e4_units_pow u 4).mp hu4, (e4_units_pow u 6).mp hu6, one_mul, one_mul]
      exact ⟨rfl, rfl⟩
    rw [show Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) = Nat.card (ShortWeierstrass F)
      from Nat.card_congr (Equiv.subtypeUnivEquiv hall), e4_card_sw h2 h3]
    exact e4_arith _ hq2
  · rw [if_neg hu2]
    by_cases hu4 : u ^ 4 = 1
    · have hu6 : ¬ u ^ 6 = 1 := by
        intro h
        apply hu2
        rw [h642, hu4, one_mul] at h
        exact h
      rw [if_pos hu4, if_neg hu6]
      simp only [zero_add, add_zero]
      have hiff : ∀ E : ShortWeierstrass F,
          E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔ E.1.2 = 0 := by
        intro E
        rw [hmem, e4_mul_eq_self_iff, e4_mul_eq_self_iff, ← e4_units_pow, ← e4_units_pow]
        constructor
        · rintro ⟨_, h | h⟩
          · exact h
          · exact absurd h hu6
        · intro h
          exact ⟨Or.inr hu4, Or.inl h⟩
      rw [show Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
          Nat.card {E : ShortWeierstrass F // E.1.2 = 0}
        from Nat.card_congr (Equiv.subtypeEquivRight hiff), e4_card_b0 h2]
    · rw [if_neg hu4]
      simp only [zero_add]
      by_cases hu6 : u ^ 6 = 1
      · rw [if_pos hu6]
        have hiff : ∀ E : ShortWeierstrass F,
            E ∈ MulAction.fixedBy (ShortWeierstrass F) u ↔ E.1.1 = 0 := by
          intro E
          rw [hmem, e4_mul_eq_self_iff, e4_mul_eq_self_iff, ← e4_units_pow,
            ← e4_units_pow]
          constructor
          · rintro ⟨h | h, _⟩
            · exact h
            · exact absurd h hu4
          · intro h
            exact ⟨Or.inl h, Or.inr hu6⟩
        rw [show Nat.card (MulAction.fixedBy (ShortWeierstrass F) u) =
            Nat.card {E : ShortWeierstrass F // E.1.1 = 0}
          from Nat.card_congr (Equiv.subtypeEquivRight hiff), e4_card_a0 h3]
      · rw [if_neg hu6]
        haveI : IsEmpty (MulAction.fixedBy (ShortWeierstrass F) u) := by
          constructor
          rintro ⟨E, hE⟩
          rw [hmem, e4_mul_eq_self_iff, e4_mul_eq_self_iff, ← e4_units_pow,
            ← e4_units_pow] at hE
          obtain ⟨hA | hA, hB | hB⟩ := hE
          · apply e4_disc E
            rw [hA, hB]
            ring
          · exact hu6 hB
          · exact hu4 hA
          · exact hu4 hA
        exact Nat.card_of_isEmpty

/-- In a finite cyclic group, `#{u | uⁿ = 1} = gcd n |G|`. -/
theorem e4_card_pow_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsCyclic G]
    (n : ℕ) (hn : 0 < n) :
    (Finset.univ.filter (fun u : G => u ^ n = 1)).card = Nat.gcd n (Fintype.card G) := by
  have hd : 0 < Nat.gcd n (Fintype.card G) := Nat.gcd_pos_of_pos_left _ hn
  have hfilt : (Finset.univ.filter (fun u : G => u ^ n = 1)) =
      (Finset.univ.filter (fun u : G => u ^ Nat.gcd n (Fintype.card G) = 1)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact pow_gcd_eq_one.mpr ⟨h, pow_card_eq_one⟩
    · intro h
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n (Fintype.card G)
      rw [hk, pow_mul, h, one_pow]
  rw [hfilt]
  apply le_antisymm
  · exact IsCyclic.card_pow_eq_one_le hd
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hog : orderOf g = Fintype.card G := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    obtain ⟨e, he⟩ := Nat.gcd_dvd_right n (Fintype.card G)
    set d := Nat.gcd n (Fintype.card G) with hdef
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exfalso
        rw [h, Nat.mul_zero] at he
        exact absurd he (Fintype.card_pos (α := G)).ne'
      · exact h
    have hsub : (Finset.range d).image (fun j => g ^ (e * j)) ⊆
        Finset.univ.filter (fun u : G => u ^ d = 1) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← pow_mul, show e * j * d = Fintype.card G * j by rw [he]; ring, pow_mul, ← hog,
        pow_orderOf_eq_one, one_pow]
    have hinj : Set.InjOn (fun j => g ^ (e * j)) (Finset.range d : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have ha' : e * a < orderOf g := by
        rw [hog, he, Nat.mul_comm d e]
        exact Nat.mul_lt_mul_of_pos_left ha he0
      have hb' : e * b < orderOf g := by
        rw [hog, he, Nat.mul_comm d e]
        exact Nat.mul_lt_mul_of_pos_left hb he0
      have := pow_injOn_Iio_orderOf ha' hb' hab
      exact Nat.eq_of_mul_eq_mul_left he0 this
    calc d = ((Finset.range d).image (fun j => g ^ (e * j))).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub

theorem e4_card_sq [Fintype F] [DecidableEq F] (h2 : (2 : F) ≠ 0) :
    (Finset.univ.filter (fun u : Fˣ => u ^ 2 = 1)).card = 2 := by
  apply le_antisymm
  · exact IsCyclic.card_pow_eq_one_le (by norm_num)
  · have hne : (1 : Fˣ) ≠ -1 := by
      intro h
      have h' : ((1 : Fˣ) : F) = ((-1 : Fˣ) : F) := congrArg Units.val h
      rw [Units.val_one, Units.val_neg, Units.val_one] at h'
      apply h2
      linear_combination h'
    have hsub : ({1, -1} : Finset Fˣ) ⊆ Finset.univ.filter (fun u : Fˣ => u ^ 2 = 1) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl
      · exact one_pow 2
      · exact neg_one_sq
    calc 2 = ({1, -1} : Finset Fˣ).card := (Finset.card_pair_eq_two_iff.mpr hne).symm
      _ ≤ _ := Finset.card_le_card hsub

end Count

section Main
variable {F : Type*} [Field F] [Fintype F]

theorem e4_orbits (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (EllipticModuli F) = 2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
      Nat.gcd 6 (Fintype.card F - 1) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Fˣ (ShortWeierstrass F)
  have hfix : ∀ u : Fˣ, Fintype.card (MulAction.fixedBy (ShortWeierstrass F) u) =
      (if u ^ 2 = 1 then (Fintype.card F - 1) * (Fintype.card F - 2) else 0) +
      (if u ^ 4 = 1 then Fintype.card F - 1 else 0) +
      (if u ^ 6 = 1 then Fintype.card F - 1 else 0) := by
    intro u
    rw [← Nat.card_eq_fintype_card]
    exact e4_fix_card h2 h3 u
  rw [Finset.sum_congr rfl (fun u _ => hfix u), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    e4_card_sq h2, e4_card_pow_cyclic 4 (by norm_num),
    e4_card_pow_cyclic 6 (by norm_num), Fintype.card_units,
    ← Nat.card_eq_fintype_card (α := Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F))),
    ← Nat.card_congr (e4ModEquiv (F := F))] at hB
  have hpos : 0 < Fintype.card F - 1 := by omega
  have key : Nat.card (Quotient (ellipticIsoSetoid F)) * (Fintype.card F - 1) =
      (2 * (Fintype.card F - 2) + Nat.gcd 4 (Fintype.card F - 1) +
        Nat.gcd 6 (Fintype.card F - 1)) * (Fintype.card F - 1) := by
    rw [← hB]
    ring
  have hkey := Nat.eq_of_mul_eq_mul_right hpos key
  show Nat.card (Quotient (ellipticIsoSetoid F)) = _
  rw [hkey]
  omega

/-- The class of a curve. -/
def e4Cls (E : ShortWeierstrass F) : EllipticModuli F := Quotient.mk (ellipticIsoSetoid F) E

theorem e4_stab_card (E : ShortWeierstrass F) :
    ellipticAutCard F E = Nat.card (MulAction.stabilizer Fˣ E) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun u => (e4_smul_eq_self_iff u E).symm.trans
    MulAction.mem_stabilizer_iff.symm)

theorem e4_fiber_card (E : ShortWeierstrass F) :
    Nat.card {E' : ShortWeierstrass F // e4Cls E' = e4Cls E} =
      Nat.card (MulAction.orbit Fˣ E) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun E' => ?_)
  rw [← MulAction.orbitRel_apply, ← e4_iso_iff]
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem e4_class_mul (C : EllipticModuli F) :
    Nat.card {E : ShortWeierstrass F // e4Cls E = C} * ellipticClassAutCard F C =
      Fintype.card F - 1 := by
  classical
  refine Quotient.inductionOn (motive := fun C : EllipticModuli F =>
    Nat.card {E : ShortWeierstrass F // e4Cls E = C} * ellipticClassAutCard F C =
      Fintype.card F - 1) C (fun b => ?_)
  show Nat.card {E : ShortWeierstrass F // e4Cls E = e4Cls b} *
    ellipticClassAutCard F (e4Cls b) = Fintype.card F - 1
  have hc : ellipticClassAutCard F (e4Cls b) = ellipticAutCard F b := rfl
  rw [hc, e4_stab_card, e4_fiber_card]
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Fˣ b
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_units, Nat.card_eq_fintype_card (α := F)] at h
  exact h

theorem e4_mass [Fintype (EllipticModuli F)] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
      (Fintype.card F : ℚ) := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hq0 : (Fintype.card F : ℚ) - 1 ≠ 0 := by
    rw [← hq1]
    exact_mod_cast (show Fintype.card F - 1 ≠ 0 by omega)
  have hsum : Nat.card (ShortWeierstrass F) = ∑ C : EllipticModuli F,
      Nat.card {E : ShortWeierstrass F // e4Cls E = C} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (e4Cls (F := F))), Nat.card_sigma]
  have hterm : ∀ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
      (Nat.card {E : ShortWeierstrass F // e4Cls E = C} : ℚ) * ((Fintype.card F : ℚ) - 1)⁻¹ := by
    intro C
    have h := e4_class_mul C
    have hs : (ellipticClassAutCard F C : ℚ) ≠ 0 := by
      intro h0
      have h0' : ellipticClassAutCard F C = 0 := by exact_mod_cast h0
      rw [h0', Nat.mul_zero] at h
      omega
    rw [← div_eq_mul_inv, div_eq_div_iff hs hq0, ← hq1, one_mul]
    exact_mod_cast h.symm
  rw [Finset.sum_congr rfl (fun C _ => hterm C), ← Finset.sum_mul, ← Nat.cast_sum, ← hsum,
    e4_card_sw h2 h3, Nat.cast_mul, hq1, mul_assoc, mul_inv_cancel₀ hq0, mul_one]

theorem e4_gcd_val (q a r g : ℕ) (h : (q - 1) % a = r) (hg : Nat.gcd r a = g) :
    Nat.gcd a (q - 1) = g := by
  rw [Nat.gcd_rec a (q - 1), h, hg]

theorem e4_char_ne (q : ℕ) (hq : Fintype.card F = q) (a b : ℤ)
    (hab : (a : F) * 2 + (b : F) * (q : F) = 1)
    (c d : ℤ) (hcd : (c : F) * 3 + (d : F) * (q : F) = 1) : (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 := by
  have hc : ((q : ℕ) : F) = 0 := by
    rw [← hq]
    exact FiniteField.cast_card_eq_zero F
  constructor
  · intro h
    rw [h, hc] at hab
    simp at hab
  · intro h
    rw [h, hc] at hcd
    simp at hcd

end Main

end OMA.S_mo_405856.Proof

open OMA.S_mo_405856 OMA.S_mo_405856.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  have p1 : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ellipticModuliCard F =
        2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
          Nat.gcd 6 (Fintype.card F - 1) := by
    intro F _ _ h2 h3
    exact e4_orbits h2 h3
  have p2 : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      (Fintype.card F % 12 = 1 → ellipticModuliCard F = 2 * Fintype.card F + 6) ∧
      (Fintype.card F % 12 = 5 → ellipticModuliCard F = 2 * Fintype.card F + 2) ∧
      (Fintype.card F % 12 = 7 → ellipticModuliCard F = 2 * Fintype.card F + 4) ∧
      (Fintype.card F % 12 = 11 → ellipticModuliCard F = 2 * Fintype.card F) := by
    intro F _ _ h2 h3
    have h := p1 F h2 h3
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rw [h, e4_gcd_val (Fintype.card F) 4 0 4 (by omega) (by decide),
        e4_gcd_val (Fintype.card F) 6 0 6 (by omega) (by decide)]
      omega
    · rw [h, e4_gcd_val (Fintype.card F) 4 0 4 (by omega) (by decide),
        e4_gcd_val (Fintype.card F) 6 4 2 (by omega) (by decide)]
      omega
    · rw [h, e4_gcd_val (Fintype.card F) 4 2 2 (by omega) (by decide),
        e4_gcd_val (Fintype.card F) 6 0 6 (by omega) (by decide)]
      omega
    · rw [h, e4_gcd_val (Fintype.card F) 4 2 2 (by omega) (by decide),
        e4_gcd_val (Fintype.card F) 6 4 2 (by omega) (by decide)]
      omega
  refine ⟨p1, p2, ?_, ?_⟩
  · intro F _ _ _ h2 h3
    exact e4_mass h2 h3
  · intro F _ _
    refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨h2, h3⟩ := e4_char_ne (F := F) 5 hq (-2) 1 (by push_cast; ring) 2 (-1)
        (by push_cast; ring)
      have e := (p2 F h2 h3).2.1 (by simp [hq])
      rw [e]
      omega
    · obtain ⟨h2, h3⟩ := e4_char_ne (F := F) 7 hq (-3) 1 (by push_cast; ring) (-2) 1
        (by push_cast; ring)
      have e := (p2 F h2 h3).2.2.1 (by simp [hq])
      rw [e]
      omega
    · obtain ⟨h2, h3⟩ := e4_char_ne (F := F) 11 hq (-5) 1 (by push_cast; ring) 4 (-1)
        (by push_cast; ring)
      have e := (p2 F h2 h3).2.2.2 (by simp [hq])
      rw [e]
      omega
    · obtain ⟨h2, h3⟩ := e4_char_ne (F := F) 13 hq (-6) 1 (by push_cast; ring) (-4) 1
        (by push_cast; ring)
      have e := (p2 F h2 h3).1 (by simp [hq])
      rw [e]
      omega
