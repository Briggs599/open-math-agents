import OMAStatements.S_mo_277367

namespace P277367

theorem nt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (t : ℤ) :
    ¬ ((p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range p, (1 + (p : ℤ) * t) ^ (i + 1)) := by
  have hA : ∀ i : ℕ, ∃ q : ℤ, (1 + (p : ℤ) * t) ^ i = 1 + (i : ℤ) * p * t + (p : ℤ) ^ 2 * q := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨(i : ℤ) * t ^ 2 + q + q * p * t, ?_⟩
      rw [pow_succ, hq]
      push_cast
      ring
  have hB : ∀ n : ℕ, ∃ q : ℤ, 2 * ∑ i ∈ Finset.range n, (1 + (p : ℤ) * t) ^ (i + 1) =
      2 * (n : ℤ) + (p : ℤ) * t * n * (n + 1) + (p : ℤ) ^ 2 * q := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨q', hq'⟩ := hA (n + 1)
      refine ⟨q + 2 * q', ?_⟩
      rw [Finset.sum_range_succ, mul_add, hq, hq']
      push_cast
      ring
  rintro ⟨m, hm⟩
  obtain ⟨q, hq⟩ := hB p
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (p : ℤ) * ((p : ℤ) * (2 * m - t * (p + 1) - q)) = (p : ℤ) * 2 := by
    linear_combination hq - 2 * hm
  have h3 : (p : ℤ) * (2 * m - t * (p + 1) - q) = 2 := mul_left_cancel₀ hp0 h2
  have h4 : (p : ℤ) ∣ 2 := ⟨_, h3.symm⟩
  have h5 : p ∣ 2 := by exact_mod_cast h4
  have h6 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
  have h7 := hp.two_le
  omega



theorem oddcase (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (G : Type) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnc : ∃ a b : G, a * b ≠ b * a)
    (hcyc : IsCyclic (Subgroup.closure {x : G | orderOf x ≠ p})) : ∀ x : G, x ^ p = 1 := by
  by_contra hne
  push_neg at hne
  obtain ⟨y, hy⟩ := hne
  have mem : ∀ g : G, orderOf g ≠ p → g ∈ Subgroup.closure {x : G | orderOf x ≠ p} :=
    fun g hg => Subgroup.subset_closure (show g ∈ {x : G | orderOf x ≠ p} from hg)
  obtain ⟨⟨c, hcH⟩, hgen⟩ :=
    IsCyclic.exists_generator (α := ↥(Subgroup.closure {x : G | orderOf x ≠ p}))
  have hpow : ∀ h ∈ Subgroup.closure {x : G | orderOf x ≠ p}, ∃ k : ℤ, c ^ k = h := by
    intro h hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨h, hh⟩)
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  have hyo : orderOf y ≠ p := by
    intro h
    apply hy
    rw [← h]
    exact pow_orderOf_eq_one y
  obtain ⟨m, hm⟩ := hpow y (mem y hyo)
  have hcp : c ^ p ≠ 1 := by
    intro hc
    apply hy
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]
  have hco : orderOf c ≠ p := by
    intro h
    apply hcp
    rw [← h]
    exact pow_orderOf_eq_one c
  -- an element outside the cyclic subgroup
  obtain ⟨a, b, hab⟩ := hnc
  have hx : ∃ x : G, x ∉ Subgroup.closure {x : G | orderOf x ≠ p} := by
    by_contra hall
    push_neg at hall
    obtain ⟨i, hi⟩ := hpow a (hall a)
    obtain ⟨j, hj⟩ := hpow b (hall b)
    apply hab
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  obtain ⟨x, hxH⟩ := hx
  have hxo : orderOf x = p := by
    by_contra h
    exact hxH (mem x h)
  have hxp : x ^ p = 1 := by
    rw [← hxo]
    exact pow_orderOf_eq_one x
  have hxcH : x * c ∉ Subgroup.closure {x : G | orderOf x ≠ p} := by
    intro h
    apply hxH
    have := mul_mem h (inv_mem hcH)
    simpa using this
  have hxco : orderOf (x * c) = p := by
    by_contra h
    exact hxcH (mem _ h)
  have hxcp : (x * c) ^ p = 1 := by
    rw [← hxco]
    exact pow_orderOf_eq_one _
  have hconjo : orderOf (x * c * x⁻¹) ≠ p := by
    rw [← SemiconjBy.orderOf_eq x (show SemiconjBy x c (x * c * x⁻¹) by
      unfold SemiconjBy; group)]
    exact hco
  obtain ⟨r, hr⟩ := hpow _ (mem _ hconjo)
  have hconj : ∀ n : ℕ, x ^ n * c * (x ^ n)⁻¹ = c ^ (r ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : x ^ (n + 1) * c * (x ^ (n + 1))⁻¹ = x * (x ^ n * c * (x ^ n)⁻¹) * x⁻¹ := by
        group
      rw [e, ih, ← conj_zpow, ← hr, ← zpow_mul, pow_succ']
  have hprod : ∀ n : ℕ, (x * c) ^ n = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * x ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : x ^ (n + 1) * c = c ^ (r ^ (n + 1)) * x ^ (n + 1) := by
        rw [← hconj (n + 1), inv_mul_cancel_right]
      calc (x * c) ^ (n + 1) = (x * c) ^ n * (x * c) := pow_succ _ _
        _ = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * (x ^ (n + 1) * c) := by
          rw [ih, pow_succ]
          simp only [mul_assoc]
        _ = c ^ (∑ i ∈ Finset.range n, r ^ (i + 1)) * (c ^ (r ^ (n + 1)) * x ^ (n + 1)) := by
          rw [h1]
        _ = c ^ (∑ i ∈ Finset.range (n + 1), r ^ (i + 1)) * x ^ (n + 1) := by
          rw [Finset.sum_range_succ, zpow_add, mul_assoc]
  have hS : c ^ (∑ i ∈ Finset.range p, r ^ (i + 1)) = 1 := by
    have := hprod p
    rw [hxcp, hxp, mul_one] at this
    exact this.symm
  have hR : c ^ (r ^ p - 1) = 1 := by
    have := hconj p
    rw [hxp, one_mul, inv_one, mul_one] at this
    rw [zpow_sub, zpow_one, ← this, mul_inv_cancel]
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) c
  have hk2 : 2 ≤ k := by
    by_contra hk2
    apply hcp
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [hk]
    exact (pow_dvd_pow p (by omega : k ≤ 1)).trans (pow_one p).dvd
  have hp2d : ((p : ℤ) ^ 2) ∣ (orderOf c : ℤ) := by
    rw [hk]
    push_cast
    exact pow_dvd_pow _ hk2
  have hd1 : ((p : ℤ) ^ 2) ∣ ∑ i ∈ Finset.range p, r ^ (i + 1) :=
    hp2d.trans (orderOf_dvd_iff_zpow_eq_one.2 hS)
  have hd2 : (p : ℤ) ∣ r ^ p - 1 :=
    ((dvd_pow_self (p : ℤ) two_ne_zero).trans hp2d).trans
      (orderOf_dvd_iff_zpow_eq_one.2 hR)
  have hz : ((r ^ p - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd2
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hz2 : ((r - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    exact hz
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hz2
  have hrt : r = 1 + (p : ℤ) * t := by linear_combination ht
  rw [hrt] at hd1
  exact nt p (Fact.out) hp2 t hd1


theorem bot_of_exp (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (h : ∀ x : G, x ^ p = 1) :
    Subgroup.closure {x : G | orderOf x ≠ p} = ⊥ := by
  rw [Subgroup.closure_eq_bot_iff]
  intro g hg
  have hdvd : orderOf g ∣ p := orderOf_dvd_of_pow_eq_one (h g)
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · exact absurd h1 hg

theorem twocase (G : Type) [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hnc : ∃ a b : G, a * b ≠ b * a)
    (hcyc : IsCyclic (Subgroup.closure {x : G | orderOf x ≠ 2})) :
    (∃ m, 2 ≤ m ∧ Nonempty (G ≃* DihedralGroup (2 ^ m))) ∧
      (Subgroup.closure {x : G | orderOf x ≠ 2}).index = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set H := Subgroup.closure {x : G | orderOf x ≠ 2} with hHdef
  have mem : ∀ g : G, orderOf g ≠ 2 → g ∈ H :=
    fun g hg => Subgroup.subset_closure (show g ∈ {x : G | orderOf x ≠ 2} from hg)
  obtain ⟨⟨c, hcH⟩, hgen⟩ := IsCyclic.exists_generator (α := ↥H)
  have hpow : ∀ h ∈ H, ∃ k : ℤ, c ^ k = h := by
    intro h hh
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨h, hh⟩)
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa using this
  obtain ⟨a, b, hab⟩ := hnc
  have hy : ∃ y : G, y ^ 2 ≠ 1 := by
    by_contra hall
    push_neg at hall
    apply hab
    have ha : a * a = 1 := by rw [← pow_two]; exact hall a
    have hb : b * b = 1 := by rw [← pow_two]; exact hall b
    have hab2 : a * b * (a * b) = 1 := by rw [← pow_two]; exact hall _
    have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb
    have := eq_inv_of_mul_eq_one_left hab2
    rw [this, mul_inv_rev, ha', hb']
  obtain ⟨y, hy⟩ := hy
  have hyo : orderOf y ≠ 2 := by
    intro h
    apply hy
    rw [← h]
    exact pow_orderOf_eq_one y
  obtain ⟨m, hm⟩ := hpow y (mem y hyo)
  have hcp : c ^ 2 ≠ 1 := by
    intro hc
    apply hy
    rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]
  have hx : ∃ x : G, x ∉ H := by
    by_contra hall
    push_neg at hall
    obtain ⟨i, hi⟩ := hpow a (hall a)
    obtain ⟨j, hj⟩ := hpow b (hall b)
    apply hab
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  obtain ⟨x, hxH⟩ := hx
  have hord2 : ∀ g, g ∉ H → g * g = 1 := by
    intro g hg
    have : orderOf g = 2 := by
      by_contra h
      exact hg (mem g h)
    rw [← pow_two, ← this]
    exact pow_orderOf_eq_one g
  have key : ∀ g, g ∉ H → g * c * g⁻¹ = c⁻¹ := by
    intro g hg
    have hgc : g * c ∉ H := by
      intro h
      apply hg
      have := mul_mem h (inv_mem hcH)
      simpa using this
    have h1 := hord2 (g * c) hgc
    have h2 : g⁻¹ = g := inv_eq_of_mul_eq_one_left (hord2 g hg)
    rw [h2]
    have h3 : g * c * g * c = 1 := by simpa only [mul_assoc] using h1
    exact eq_inv_of_mul_eq_one_left h3
  have hxg : ∀ g, g ∉ H → x * g ∈ H := by
    intro g hg
    by_contra h
    have e1 := key (x * g) h
    have e2 := key g hg
    have e3 := key x hxH
    have e4 : x * g * c * (x * g)⁻¹ = c := by
      calc x * g * c * (x * g)⁻¹ = x * (g * c * g⁻¹) * x⁻¹ := by group
        _ = x * c⁻¹ * x⁻¹ := by rw [e2]
        _ = (x * c * x⁻¹)⁻¹ := by group
        _ = c := by rw [e3, inv_inv]
    rw [e1] at e4
    apply hcp
    rw [pow_two]
    nth_rewrite 1 [← e4]
    exact inv_mul_cancel c
  have hindex : H.index = 2 := by
    rw [Subgroup.index_eq_two_iff_exists_notMem_and']
    refine ⟨x, hxH, fun g => ?_⟩
    by_cases hg : g ∈ H
    · exact Or.inr hg
    · exact Or.inl (hxg g hg)
  refine ⟨?_, hindex⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 hG) c
  have hk2 : 2 ≤ k := by
    by_contra hk2
    apply hcp
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [hk]
    exact (pow_dvd_pow 2 (by omega : k ≤ 1)).trans (pow_one 2).dvd
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hxx : x * x = 1 := hord2 x hxH
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_left hxx
  let ψ : ZMod (2 ^ k) → G := fun i => c ^ i.val
  have hψmod : ∀ a b : ℕ, a ≡ b [MOD 2 ^ k] → c ^ a = c ^ b := by
    intro a b hab'
    apply pow_eq_pow_iff_modEq.2
    rw [hk]
    exact hab'
  have hadd : ∀ i j : ZMod (2 ^ k), ψ (i + j) = ψ i * ψ j := by
    intro i j
    show c ^ (i + j).val = c ^ i.val * c ^ j.val
    rw [← pow_add]
    apply hψmod
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have hsub : ∀ i j : ZMod (2 ^ k), ψ (j - i) = (ψ i)⁻¹ * ψ j := by
    intro i j
    apply eq_inv_mul_of_mul_eq
    rw [← hadd]
    first | rw [add_sub_cancel] | (congr 1; ring) | simp
  have hψH : ∀ i, ψ i ∈ H := fun i => pow_mem hcH _
  have hxψ : ∀ i, x * ψ i * x = (ψ i)⁻¹ := by
    intro i
    have h1 : x * ψ i * x⁻¹ = (x * c * x⁻¹) ^ i.val := by
      show x * c ^ i.val * x⁻¹ = _
      rw [conj_pow]
    calc x * ψ i * x = x * ψ i * x⁻¹ := by rw [hxinv]
      _ = (x * c * x⁻¹) ^ i.val := h1
      _ = (ψ i)⁻¹ := by rw [key x hxH, inv_pow]
  have hψx : ∀ i, ψ i * x = x * (ψ i)⁻¹ := by
    intro i
    rw [← hxψ i]
    simp only [← mul_assoc, hxx, one_mul]
  let φf : DihedralGroup (2 ^ k) → G := fun d => match d with
    | .r i => ψ i
    | .sr i => x * ψ i
  let φ : DihedralGroup (2 ^ k) →* G :=
    { toFun := φf
      map_one' := by
        show ψ 0 = 1
        show c ^ (0 : ZMod (2 ^ k)).val = 1
        rw [ZMod.val_zero, pow_zero]
      map_mul' := by
        rintro (i | i) (j | j)
        · show ψ (i + j) = ψ i * ψ j
          exact hadd i j
        · show x * ψ (j - i) = ψ i * (x * ψ j)
          rw [hsub, ← mul_assoc (ψ i), hψx, mul_assoc]
        · show x * ψ (i + j) = x * ψ i * ψ j
          rw [hadd, mul_assoc]
        · show ψ (j - i) = x * ψ i * (x * ψ j)
          rw [hsub, ← mul_assoc, hxψ] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) h
    · have h1 : c ^ i.val = 1 := h
      have h2 : 2 ^ k ∣ i.val := by
        have := orderOf_dvd_of_pow_eq_one h1
        rwa [hk] at this
      have h3 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt i)
      rw [ZMod.val_eq_zero] at h3
      rw [h3]
      rfl
    · exfalso
      have h1 : x * ψ i = 1 := h
      apply hxH
      have : x = (ψ i)⁻¹ := eq_inv_of_mul_eq_one_left h1
      rw [this]
      exact inv_mem (hψH i)
  have hHz : H = Subgroup.zpowers c := by
    apply le_antisymm
    · intro h hh
      obtain ⟨j, hj⟩ := hpow h hh
      exact Subgroup.mem_zpowers_iff.2 ⟨j, hj⟩
    · exact (Subgroup.zpowers_le).2 hcH
  have hcardH : Nat.card H = 2 ^ k := by
    rw [hHz, Nat.card_zpowers, hk]
  have hcardG : Nat.card G = 2 * 2 ^ k := by
    rw [← Subgroup.index_mul_card (H := H), hindex, hcardH]
  have hbij : Function.Bijective φ := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [DihedralGroup.nat_card, hcardG]
  exact ⟨k, hk2, ⟨(MulEquiv.ofBijective φ hbij).symm⟩⟩

end P277367

open P277367 OMA.S_mo_277367 in
theorem OMA.solution : type_of% @OMA.S_mo_277367.main := by
  intro p G _ _ hp hG hnc
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcyc
    have hc' : IsCyclic (Subgroup.closure {x : G | orderOf x ≠ p}) := hcyc
    by_cases hp2 : p = 2
    · subst hp2
      exact Or.inr ⟨rfl, twocase G hG hnc hc'⟩
    · have hexp := oddcase p hp2 G hG hnc hc'
      exact Or.inl ⟨hexp, bot_of_exp p G hexp⟩
  · rintro (⟨-, hbot⟩ | ⟨rfl, ⟨m, hm, ⟨e⟩⟩, -⟩)
    · rw [hbot]
      first | infer_instance | exact isCyclic_of_subsingleton
    · show IsCyclic (Subgroup.closure {x : G | orderOf x ≠ 2})
      have hle : (Subgroup.closure {x : G | orderOf x ≠ 2}).map e.toMonoidHom ≤
          Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m)) := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro g hg
        have hg' : orderOf (e g) ≠ 2 := by
          rw [MulEquiv.orderOf_eq]
          exact hg
        show e g ∈ Subgroup.zpowers (DihedralGroup.r 1)
        rcases hd : e g with i | i
        · rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow]
          exact Subgroup.npow_mem_zpowers _ _
        · exfalso
          apply hg'
          first
          | (rw [hd]; exact DihedralGroup.orderOf_sr i)
          | exact DihedralGroup.orderOf_sr i
      haveI : IsCyclic ↥((Subgroup.closure {x : G | orderOf x ≠ 2}).map e.toMonoidHom) := by
        haveI h1 : IsCyclic ↥(((Subgroup.closure {x : G | orderOf x ≠ 2}).map
            e.toMonoidHom).subgroupOf (Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup (2 ^ m)))) :=
          inferInstance
        exact isCyclic_of_surjective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
          (Subgroup.subgroupOfEquivOfLe hle).surjective
      exact isCyclic_of_surjective
        ((Subgroup.closure {x : G | orderOf x ≠ 2}).equivMapOfInjective e.toMonoidHom
          e.injective).symm.toMonoidHom
        ((Subgroup.closure {x : G | orderOf x ≠ 2}).equivMapOfInjective e.toMonoidHom
          e.injective).symm.surjective
