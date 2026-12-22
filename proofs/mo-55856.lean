import OMAStatements.S_mo_55856
import Mathlib

/-!
A disproof at the Eisenstein prime. Take `N = 11` and `p = 5`. The map sending a matrix in
`Gamma0 11` to the square of its lower right entry modulo `11` is a character with values in a
group of order five. It is trivial on elliptic and parabolic elements, so it factors through the
homology group of the closed curve modulo `5`, and it is not trivial there. In the special element
attached to a character `χ` of modulus `D` every matrix that occurs has the same lower right entry
`D`, so the value of the map on the special element is a power whose exponent is the sum of all
values of `χ`. That sum is zero. Hence no special element ever hits a class on which the map is
nontrivial, while the homology group is finite, so the claimed limit for that class is positive.
-/

namespace OMA.mo_55856_proof

open CongruenceSubgroup Filter OMA.S_mo_55856

theorem sq_m2 : ∀ d : ZMod 11, (-2 - d) * d = 1 → d ^ 2 = 1 := by decide
theorem sq_m1 : ∀ d : ZMod 11, (-1 - d) * d = 1 → d ^ 2 = 1 := by decide
theorem sq_0 : ∀ d : ZMod 11, (0 - d) * d = 1 → d ^ 2 = 1 := by decide
theorem sq_1 : ∀ d : ZMod 11, (1 - d) * d = 1 → d ^ 2 = 1 := by decide
theorem sq_2 : ∀ d : ZMod 11, (2 - d) * d = 1 → d ^ 2 = 1 := by decide
theorem pow_ten : ∀ d : ZMod 11, d ≠ 0 → (d ^ 2) ^ 5 = 1 := by decide

/-- The square of the lower right entry modulo eleven. -/
noncomputable def phi : Gamma0 11 →* (ZMod 11)ˣ :=
  ((powMonoidHom 2).comp (Gamma0Map 11)).toHomUnits

theorem phi_val (g : Gamma0 11) :
    ((phi g : (ZMod 11)ˣ) : ZMod 11) = ((g.val 1 1 : ℤ) : ZMod 11) ^ 2 := rfl

theorem det_mod (g : Gamma0 11) :
    ((g.val 0 0 : ℤ) : ZMod 11) * ((g.val 1 1 : ℤ) : ZMod 11) = 1 := by
  have h1 : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have h : Matrix.det (g.val : Matrix (Fin 2) (Fin 2) ℤ) = 1 := g.val.2
    rw [Matrix.det_fin_two] at h
    exact h
  have h2 : ((g.val 1 0 : ℤ) : ZMod 11) = 0 := Gamma0_mem.mp g.property
  have h3 := congrArg (fun z : ℤ => (z : ZMod 11)) h1
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one, h2, mul_zero, sub_zero] at h3
  exact h3

theorem small_trace (g : Gamma0 11) (h : |g.val 0 0 + g.val 1 1| ≤ 2) :
    ((g.val 1 1 : ℤ) : ZMod 11) ^ 2 = 1 := by
  have hd := det_mod g
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have h5 : g.val 0 0 + g.val 1 1 = -2 ∨ g.val 0 0 + g.val 1 1 = -1 ∨
      g.val 0 0 + g.val 1 1 = 0 ∨ g.val 0 0 + g.val 1 1 = 1 ∨
      g.val 0 0 + g.val 1 1 = 2 := by omega
  rcases h5 with e | e | e | e | e
  · have e' : g.val 0 0 = -2 - g.val 1 1 := by omega
    rw [e'] at hd
    refine sq_m2 _ ?_
    simpa only [Int.cast_sub, Int.cast_neg, Int.cast_ofNat] using hd
  · have e' : g.val 0 0 = -1 - g.val 1 1 := by omega
    rw [e'] at hd
    refine sq_m1 _ ?_
    simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one] using hd
  · have e' : g.val 0 0 = 0 - g.val 1 1 := by omega
    rw [e'] at hd
    refine sq_0 _ ?_
    simpa only [Int.cast_sub, Int.cast_zero] using hd
  · have e' : g.val 0 0 = 1 - g.val 1 1 := by omega
    rw [e'] at hd
    refine sq_1 _ ?_
    simpa only [Int.cast_sub, Int.cast_one] using hd
  · have e' : g.val 0 0 = 2 - g.val 1 1 := by omega
    rw [e'] at hd
    refine sq_2 _ ?_
    simpa only [Int.cast_sub, Int.cast_ofNat] using hd

theorem rel_le : relations 11 5 ≤ phi.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  intro g hg
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  have hg' : |g.val 0 0 + g.val 1 1| ≤ 2 ∨
      (∃ a b : Gamma0 11, g = a * b * a⁻¹ * b⁻¹) ∨ (∃ a : Gamma0 11, g = a ^ 5) := hg
  rcases hg' with h | ⟨a, b, h⟩ | ⟨a, h⟩
  · apply Units.ext
    rw [phi_val, Units.val_one]
    exact small_trace g h
  · rw [h, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (phi a) (phi b),
      mul_inv_cancel_right, mul_inv_cancel]
  · rw [h, map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, phi_val, Units.val_one]
    refine pow_ten _ ?_
    intro h0
    have hd := det_mod a
    rw [h0, mul_zero] at hd
    exact absurd hd (by decide)

/-- The induced map on homology. -/
noncomputable def psi : H1 11 5 →* (ZMod 11)ˣ := QuotientGroup.lift (relations 11 5) phi rel_le

theorem psi_mk (g : Gamma0 11) : psi (QuotientGroup.mk g : H1 11 5) = phi g := rfl

theorem lift_entry (D i : ℕ) (hD : Nat.Coprime D 11) (hi : Nat.Coprime i D) :
    (liftCusp 11 D i).val 1 1 = (D : ℤ) := by
  have hc : IsCoprime (D : ℤ) ((i * 11 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_right hi.symm hD)
  obtain ⟨a, b, hab⟩ := hc
  have hdet : Matrix.det !![a, (i : ℤ); -(b * 11), (D : ℤ)] = 1 := by
    rw [Matrix.det_fin_two_of]
    push_cast at hab
    linarith
  let m : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![a, (i : ℤ); -(b * 11), (D : ℤ)], hdet⟩
  have hz : ((-(b * 11) : ℤ) : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (-(b * 11)) 11).mpr ⟨-b, by push_cast; ring⟩
  have hmem : m ∈ Gamma0 11 := Gamma0_mem.mpr hz
  have hex : ∃ g : Gamma0 11, g.val 0 1 = (i : ℤ) ∧ g.val 1 1 = (D : ℤ) :=
    ⟨⟨m, hmem⟩, rfl, rfl⟩
  exact (Classical.epsilon_spec hex).2

theorem factor (D : ℕ) (hD : Nat.Coprime D 11) (χ : DirichletCharacter ℤ D) (i : ℕ) :
    psi ((QuotientGroup.mk (liftCusp 11 D i) : H1 11 5) ^ (-(χ (i : ZMod D)))) =
      ((ZMod.unitOfCoprime D hD) ^ 2) ^ (-(χ (i : ZMod D))) := by
  by_cases hu : IsUnit ((i : ℕ) : ZMod D)
  · have hi : Nat.Coprime i D := (ZMod.isUnit_iff_coprime i D).mp hu
    have e : phi (liftCusp 11 D i) = (ZMod.unitOfCoprime D hD) ^ 2 := by
      apply Units.ext
      rw [phi_val, lift_entry D i hD hi, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
        Int.cast_natCast]
    rw [map_zpow, psi_mk, e]
  · have h0 : χ (i : ZMod D) = 0 := MulChar.map_nonunit χ hu
    rw [h0, neg_zero, zpow_zero, zpow_zero, map_one]

theorem prod_range {G : Type*} [CommGroup G] (u : G) (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map fun i => u ^ (-(f i))).prod = u ^ (-(∑ i ∈ Finset.range n, f i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.sum_range_succ, neg_add,
      zpow_add]
    simp

theorem sum_char (D : ℕ) (hD : 0 < D) (χ : DirichletCharacter ℤ D) (hχ : χ ≠ 1) :
    ∑ i ∈ Finset.range D, χ (i : ZMod D) = 0 := by
  haveI : NeZero D := ⟨hD.ne'⟩
  have h : ∑ a : ZMod D, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  refine Eq.trans (Finset.sum_nbij' (fun i : ℕ => (i : ZMod D)) (fun a : ZMod D => a.val)
    ?_ ?_ ?_ ?_ ?_) h
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha
    exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro a _
    rfl

theorem psi_special (D : ℕ) (h1 : 0 < D) (hD : Nat.Coprime D 11) (χ : DirichletCharacter ℤ D)
    (hχ : χ ≠ 1) : psi (special 11 5 D χ) = 1 := by
  have e : psi (special 11 5 D χ) =
      ((List.range D).map fun i : ℕ =>
        ((ZMod.unitOfCoprime D hD) ^ 2) ^ (-(χ (i : ZMod D)))).prod := by
    unfold special
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => factor D hD χ i)
  refine e.trans ((prod_range _ (fun i : ℕ => χ (i : ZMod D)) D).trans ?_)
  show ((ZMod.unitOfCoprime D hD) ^ 2) ^ (-(∑ i ∈ Finset.range D, χ (i : ZMod D))) = 1
  rw [sum_char D h1 χ hχ, neg_zero, zpow_zero]

theorem h1_comm (x y : H1 11 5) : x * y = y * x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine QuotientGroup.eq.mpr (Subgroup.subset_normalClosure ?_)
  exact Or.inr (Or.inl ⟨b⁻¹, a⁻¹, by group⟩)

theorem h1_pow (x : H1 11 5) : x ^ 5 = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inr (Or.inr ⟨a, rfl⟩)))

theorem sl_fg : Group.FG (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Group.fg_iff.mpr ⟨{ModularGroup.S, ModularGroup.T}, SpecialLinearGroup.SL2Z_generators,
    Set.toFinite _⟩

theorem h1_finite : Finite (H1 11 5) := by
  haveI := sl_fg
  haveI : NeZero (11 : ℕ) := ⟨by norm_num⟩
  haveI : (Gamma0 11).FiniteIndex := inferInstance
  haveI h2 : Group.FG (Gamma0 11) := inferInstance
  haveI h3 : Group.FG (H1 11 5) := inferInstance
  letI cg : CommGroup (H1 11 5) :=
    { (inferInstance : Group (H1 11 5)) with mul_comm := h1_comm }
  exact @CommGroup.finite_of_fg_isMulTorsion (H1 11 5) cg h3 (fun x =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, h1_pow x⟩)

/-- A matrix with lower right entry two. -/
def m0 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![6, 1; 11, 2], by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem m0_mem : m0 ∈ Gamma0 11 := by
  have hz : ((11 : ℤ) : ZMod 11) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (11 : ℤ) 11).mpr ⟨1, by norm_num⟩
  exact Gamma0_mem.mpr hz

/-- The same matrix as an element of the congruence group. -/
def g0 : Gamma0 11 := ⟨m0, m0_mem⟩

theorem phi_g0 : phi g0 ≠ 1 := by
  intro h
  have h1 : ((phi g0 : (ZMod 11)ˣ) : ZMod 11) = 1 := by rw [h, Units.val_one]
  have h2 : g0.val 1 1 = 2 := rfl
  rw [phi_val, h2, Int.cast_ofNat] at h1
  exact absurd h1 (by decide)

theorem refute : ¬ (∀ (N p : ℕ), 0 < N → p.Prime → ∀ a : H1 N p,
    Tendsto (fun B : ℕ =>
      (Nat.card {x : family N B // special N p x.val.1 x.val.2 = a} : ℝ) /
        (Nat.card (family N B) : ℝ))
      atTop (nhds (1 / (Nat.card (H1 N p) : ℝ)))) := by
  intro H
  have h := H 11 5 (by norm_num) (by norm_num) (QuotientGroup.mk g0)
  have e : (fun B : ℕ =>
      (Nat.card {x : family 11 B // special 11 5 x.val.1 x.val.2 =
        (QuotientGroup.mk g0 : H1 11 5)} : ℝ) / (Nat.card (family 11 B) : ℝ)) =
      fun _ => (0 : ℝ) := by
    funext B
    haveI : IsEmpty {x : family 11 B // special 11 5 x.val.1 x.val.2 =
        (QuotientGroup.mk g0 : H1 11 5)} := by
      refine ⟨fun x => ?_⟩
      obtain ⟨⟨⟨D, χ⟩, hx1, _, hx3, _, _, hx6⟩, hx⟩ := x
      have h1 : psi (special 11 5 D χ) = 1 :=
        psi_special D (lt_trans Nat.zero_lt_one hx1) hx3 χ hx6
      have h2 : special 11 5 D χ = (QuotientGroup.mk g0 : H1 11 5) := hx
      rw [h2, psi_mk] at h1
      exact phi_g0 h1
    have hc : Nat.card {x : family 11 B // special 11 5 x.val.1 x.val.2 =
        (QuotientGroup.mk g0 : H1 11 5)} = 0 := Nat.card_of_isEmpty
    rw [hc, Nat.cast_zero, zero_div]
  have h0 : (0 : ℝ) = 1 / (Nat.card (H1 11 5) : ℝ) := by
    refine tendsto_nhds_unique (f := fun _ : ℕ => (0 : ℝ)) (l := atTop) tendsto_const_nhds ?_
    rw [← e]
    exact h
  haveI := h1_finite
  have hp : 0 < Nat.card (H1 11 5) := Nat.card_pos
  have hq : (0 : ℝ) < 1 / (Nat.card (H1 11 5) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hp)
  exact absurd h0 hq.ne

end OMA.mo_55856_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55856.main) := OMA.mo_55856_proof.refute
