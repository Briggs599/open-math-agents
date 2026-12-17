import OMAStatements.S_mo_102531
import Mathlib

/-! Own proof (D140). Part 1: `G ⧸ ⋂ φᵢ⁻¹ Hᵢ` embeds in `∏ Lᵢ ⧸ Hᵢ`. Part 2: take `c` a non-square;
comparing leading coefficients in `x² = 1 + c t (t - 1) y²` forces `y = 0`, so the global points
are `±1`; gluing holds because the denominator ideal of a locally integral element of `k(t)` is
contained in no maximal ideal; all three indices are `2` via the `Xor` criterion with the point
`-1`, using `2 ∉ (t), (t - 1)` and `x² - 1 ∈ 𝔪` at the ramified primes. -/

namespace OMA.mo_102531_proof

open OMA.S_mo_102531 Polynomial

theorem part1 (G : Type) [Group G] (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Group (L i)]
    (φ : ∀ i, G →* L i) (H : ∀ i, Subgroup (L i)) [∀ i, (H i).Normal] :
    (⨅ i, (H i).comap (φ i)).index ∣ ∏ i : ι, (H i).index := by
  let f : G →* (∀ i, L i ⧸ H i) := Pi.monoidHom (fun i => (QuotientGroup.mk' (H i)).comp (φ i))
  have hker : f.ker = ⨅ i, (H i).comap (φ i) := by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_iInf]
    constructor
    · intro h i
      have h' := congrFun h i
      rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
      exact h'
    · intro h
      funext i
      have h' := h i
      rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff] at h'
      exact h'
  rw [← hker, Subgroup.index_ker]
  refine (Subgroup.card_subgroup_dvd_card f.range).trans ?_
  rw [Nat.card_pi]
  try exact dvd_rfl

variable (k : Type) [Field k]

theorem XsubOne : (X - 1 : k[X]) = X - C 1 := by rw [map_one]

theorem prime0 : (primeAtZero k).IsPrime :=
  (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X

theorem prime1 : (primeAtOne k).IsPrime := by
  unfold primeAtOne
  rw [XsubOne]
  exact (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero 1)).2 (Polynomial.prime_X_sub_C 1)

theorem two_ne_mem_zero (h2 : (2 : k) ≠ 0) : (2 : k[X]) ∉ primeAtZero k := by
  unfold primeAtZero
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  simpa using h2

theorem two_ne_mem_one (h2 : (2 : k) ≠ 0) : (2 : k[X]) ∉ primeAtOne k := by
  unfold primeAtOne
  rw [Ideal.mem_span_singleton, XsubOne, Polynomial.dvd_iff_isRoot]
  simpa using h2

theorem d_mem0 (c : k) : C c * X * (X - 1) ∈ primeAtZero k :=
  Ideal.mem_span_singleton.2 ⟨C c * (X - 1), by ring⟩

theorem d_mem1 (c : k) : C c * X * (X - 1) ∈ primeAtOne k :=
  Ideal.mem_span_singleton.2 ⟨C c * X, by ring⟩

theorem prime_ne : primeAtZero k ≠ primeAtOne k := by
  intro h
  have h0 : (X : k[X]) ∈ primeAtZero k := Ideal.mem_span_singleton_self X
  rw [h] at h0
  unfold primeAtOne at h0
  rw [Ideal.mem_span_singleton, XsubOne, Polynomial.dvd_iff_isRoot] at h0
  simp at h0

variable {k}

theorem map_mem_max (p : Ideal k[X]) [p.IsPrime] (r : k[X]) :
    algebraMap k[X] (Localization.AtPrime p) r ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) ↔ r ∈ p :=
  IsLocalization.AtPrime.to_map_mem_maximal_iff (S := Localization.AtPrime p) (I := p) r

theorem not_both (p : Ideal k[X]) [p.IsPrime] (h2 : (2 : k[X]) ∉ p) (u : Localization.AtPrime p)
    (h1 : u - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p))
    (h1' : -u - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)) : False := by
  have hs := Ideal.add_mem _ h1 h1'
  have e : u - 1 + (-u - 1) = -(algebraMap k[X] (Localization.AtPrime p) 2) := by
    rw [map_ofNat]; ring
  rw [e] at hs
  exact h2 ((map_mem_max p 2).1 (neg_mem_iff.1 hs))

theorem one_or (p : Ideal k[X]) [p.IsPrime] {d : k[X]}
    (hd : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p))
    (b : NormTorus d (Localization.AtPrime p)) :
    b.x - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) ∨
      -b.x - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have hn := b.norm_eq_one
  have e : (b.x - 1) * (b.x + 1) = algebraMap k[X] (Localization.AtPrime p) d * b.y ^ 2 := by
    linear_combination hn
  have hm : (b.x - 1) * (b.x + 1) ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [e]
    exact Ideal.mul_mem_right _ _ hd
  rcases Ideal.IsPrime.mem_or_mem inferInstance hm with h | h
  · exact Or.inl h
  · right
    have e2 : -b.x - 1 = -(b.x + 1) := by ring
    rw [e2]
    exact neg_mem h

def mOne (d : k[X]) (R : Type) [CommRing R] [Algebra k[X] R] : NormTorus d R :=
  ⟨-1, 0, by ring⟩

theorem mul_mOne_x {d : k[X]} {R : Type} [CommRing R] [Algebra k[X] R] (b : NormTorus d R) :
    (b * mOne d R).x = -b.x := by
  show b.x * -1 + algebraMap k[X] R d * b.y * 0 = -b.x
  ring

theorem local_index (p : Ideal k[X]) [p.IsPrime] (h2 : (2 : k[X]) ∉ p) {d : k[X]}
    (hd : algebraMap k[X] (Localization.AtPrime p) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    (localIdentityComponent d p hd).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨mOne d _, fun b => ?_⟩
  have hmem : ∀ a : NormTorus d (Localization.AtPrime p), a ∈ localIdentityComponent d p hd ↔
      a.x - 1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) := fun a => Iff.rfl
  rw [hmem, hmem, mul_mOne_x]
  rcases one_or p hd b with h | h
  · exact Or.inr ⟨h, fun h' => not_both p h2 b.x h h'⟩
  · exact Or.inl ⟨h, fun h' => not_both p h2 b.x h' h⟩

theorem nt_ext {d : k[X]} {R : Type} [CommRing R] [Algebra k[X] R] (a b : NormTorus d R)
    (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a
  cases b
  simp only at hx hy
  subst hx
  subst hy
  rfl

theorem global_pts (c : k) (hc : ¬ IsSquare c) (a : NormTorus (C c * X * (X - 1)) k[X]) :
    a.y = 0 ∧ (a.x = 1 ∨ a.x = -1) := by
  have hn := a.norm_eq_one
  change a.x ^ 2 - (C c * X * (X - 1)) * a.y ^ 2 = 1 at hn
  have hc0 : c ≠ 0 := fun h => hc ⟨0, by rw [h, mul_zero]⟩
  have hdlc : (C c * X * (X - 1) : k[X]).leadingCoeff = c := by
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, XsubOne,
      leadingCoeff_X_sub_C, mul_one, mul_one]
  have hd0 : (C c * X * (X - 1) : k[X]) ≠ 0 := by
    intro h
    rw [h, leadingCoeff_zero] at hdlc
    exact hc0 hdlc.symm
  have hdeg : 0 < (C c * X * (X - 1) : k[X]).natDegree := by
    by_contra hneg
    have h0 : (C c * X * (X - 1) : k[X]).natDegree = 0 := by omega
    have h1 := eq_C_of_natDegree_eq_zero h0
    rw [Polynomial.X_dvd_iff.1 ⟨C c * (X - 1), by ring⟩, map_zero] at h1
    exact hd0 h1
  have hy : a.y = 0 := by
    by_contra hy
    have hy2 : a.y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have hx : a.x ^ 2 = 1 + C c * X * (X - 1) * a.y ^ 2 := by linear_combination hn
    have hdeg2 : (1 : k[X]).degree < (C c * X * (X - 1) * a.y ^ 2).degree := by
      rw [degree_one]
      have : 0 < (C c * X * (X - 1) * a.y ^ 2).natDegree := by
        rw [natDegree_mul hd0 hy2]
        omega
      exact natDegree_pos_iff_degree_pos.1 this
    have hl := congrArg leadingCoeff hx
    rw [leadingCoeff_add_of_degree_lt hdeg2, leadingCoeff_pow, leadingCoeff_mul, leadingCoeff_pow,
      hdlc] at hl
    have hly : a.y.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hy
    apply hc
    refine ⟨a.x.leadingCoeff / a.y.leadingCoeff, ?_⟩
    rw [div_mul_div_comm, ← pow_two, ← pow_two, hl, mul_div_assoc, div_self (pow_ne_zero 2 hly),
      mul_one]
  refine ⟨hy, ?_⟩
  rw [hy] at hn
  have e : (a.x - 1) * (a.x + 1) = 0 := by linear_combination hn
  rcases mul_eq_zero.1 e with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem one_ok (p : Ideal k[X]) [p.IsPrime] :
    algebraMap k[X] (Localization.AtPrime p) 1 - 1 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  rw [map_one, sub_self]
  exact zero_mem _

theorem neg_two_not (p : Ideal k[X]) [p.IsPrime] (h2 : (2 : k[X]) ∉ p) :
    algebraMap k[X] (Localization.AtPrime p) (-1) - 1 ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  intro h
  apply h2
  rw [← map_mem_max p]
  have e : algebraMap k[X] (Localization.AtPrime p) 2 =
      -(algebraMap k[X] (Localization.AtPrime p) (-1) - 1) := by
    rw [map_neg, map_one, map_ofNat]
    ring
  rw [e]
  exact neg_mem h

theorem global_index (c : k) (hc : ¬ IsSquare c) (h2 : (2 : k) ≠ 0)
    [(primeAtZero k).IsPrime] [(primeAtOne k).IsPrime]
    (hd1 : algebraMap k[X] (Localization.AtPrime (primeAtZero k)) (C c * X * (X - 1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)))
    (hd2 : algebraMap k[X] (Localization.AtPrime (primeAtOne k)) (C c * X * (X - 1)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k))) :
    ((localIdentityComponent (C c * X * (X - 1)) (primeAtZero k) hd1).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtZero k)))) ⊓
      (localIdentityComponent (C c * X * (X - 1)) (primeAtOne k) hd2).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtOne k))))).index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨mOne _ _, fun b => ?_⟩
  obtain ⟨-, hx⟩ := global_pts c hc b
  have hmem : ∀ a : NormTorus (C c * X * (X - 1)) k[X],
      a ∈ (localIdentityComponent (C c * X * (X - 1)) (primeAtZero k) hd1).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtZero k)))) ⊓
      (localIdentityComponent (C c * X * (X - 1)) (primeAtOne k) hd2).comap
        (NormTorus.map (Algebra.ofId k[X] (Localization.AtPrime (primeAtOne k)))) ↔
      (algebraMap k[X] (Localization.AtPrime (primeAtZero k)) a.x - 1 ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) ∧
        algebraMap k[X] (Localization.AtPrime (primeAtOne k)) a.x - 1 ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k))) := fun a => Iff.rfl
  rw [hmem, hmem, mul_mOne_x]
  have h20 := two_ne_mem_zero k h2
  rcases hx with h | h
  · rw [h]
    exact Or.inr ⟨⟨one_ok _, one_ok _⟩, fun h' => neg_two_not _ h20 h'.1⟩
  · rw [h, neg_neg]
    exact Or.inl ⟨⟨one_ok _, one_ok _⟩, fun h' => neg_two_not _ h20 h'.1⟩

theorem glue (z : FractionRing k[X])
    (hz : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w : Localization.AtPrime p, atPrimeToFrac p w = z) :
    ∃ a : k[X], algebraMap k[X] (FractionRing k[X]) a = z := by
  let I : Ideal k[X] :=
    { carrier := {b | ∃ c, algebraMap k[X] (FractionRing k[X]) b * z =
        algebraMap k[X] (FractionRing k[X]) c}
      add_mem' := by
        rintro a b ⟨c1, h1⟩ ⟨c2, h2⟩
        exact ⟨c1 + c2, by rw [map_add, add_mul, h1, h2, map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r b ⟨c, h⟩
        exact ⟨r * c, by rw [smul_eq_mul, map_mul, mul_assoc, h, map_mul]⟩ }
  by_cases hI : I = ⊤
  · have h1 : (1 : k[X]) ∈ I := by rw [hI]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [← hc, map_one, one_mul]⟩
  · obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
    haveI := hp.isPrime
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := k[X]) z
    have hy0 : algebraMap k[X] (FractionRing k[X]) y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have hyI : y ∈ I := ⟨x, by rw [← hxy]; field_simp⟩
    have hp0 : p ≠ ⊥ := by
      intro h
      have := hIp hyI
      rw [h, Ideal.mem_bot] at this
      exact nonZeroDivisors.ne_zero hy this
    obtain ⟨w, hw⟩ := hz p hp0
    obtain ⟨⟨u, s⟩, hus⟩ := IsLocalization.mk'_surjective p.primeCompl w
    have key : algebraMap k[X] (FractionRing k[X]) (s : k[X]) * z =
        algebraMap k[X] (FractionRing k[X]) u := by
      rw [← hw, ← hus]
      have h3 := congrArg (atPrimeToFrac p)
        (IsLocalization.mk'_spec (Localization.AtPrime p) u s)
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h3
      rw [mul_comm]
      exact h3
    exact ((Ideal.mem_primeCompl_iff.1 s.2) (hIp ⟨u, key⟩)).elim

theorem glue_pt (d : k[X]) (z : NormTorus d (FractionRing k[X]))
    (hz : ∀ (p : Ideal k[X]) [p.IsPrime], p ≠ ⊥ →
      ∃ w : NormTorus d (Localization.AtPrime p), NormTorus.map (atPrimeToFrac p) w = z) :
    ∃ a : NormTorus d k[X], NormTorus.map (Algebra.ofId k[X] (FractionRing k[X])) a = z := by
  obtain ⟨u, hu⟩ := glue z.x (fun p _ hp => by
    obtain ⟨w, hw⟩ := hz p hp
    exact ⟨w.x, by rw [← hw]; rfl⟩)
  obtain ⟨v, hv⟩ := glue z.y (fun p _ hp => by
    obtain ⟨w, hw⟩ := hz p hp
    exact ⟨w.y, by rw [← hw]; rfl⟩)
  have hinj := IsFractionRing.injective k[X] (FractionRing k[X])
  refine ⟨⟨u, v, hinj ?_⟩, ?_⟩
  · show algebraMap k[X] (FractionRing k[X]) (u ^ 2 - d * v ^ 2) =
      algebraMap k[X] (FractionRing k[X]) 1
    rw [map_sub, map_one, map_mul, map_pow, map_pow, hu, hv]
    exact z.norm_eq_one
  · exact nt_ext _ _ hu hv

end OMA.mo_102531_proof

open OMA.mo_102531_proof OMA.S_mo_102531 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_102531.main := by
  classical
  refine ⟨fun G _ ι _ L _ φ H _ => part1 G ι L φ H, ?_⟩
  intro k _ _ h2
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := k) (by
    intro h
    apply h2
    have h' := ringChar.Nat.cast_ringChar (R := k)
    rw [h] at h'
    exact_mod_cast h')
  have hc0 : c ≠ 0 := fun h => hc ⟨0, by rw [h, mul_zero]⟩
  refine ⟨c, hc0, ?_⟩
  intro d
  haveI hp1 : (primeAtZero k).IsPrime := prime0 k
  haveI hp2 : (primeAtOne k).IsPrime := prime1 k
  have hd1 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtZero k)) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtZero k)) :=
    (map_mem_max _ d).2 (d_mem0 k c)
  have hd2 : algebraMap (Polynomial k) (Localization.AtPrime (primeAtOne k)) d ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (primeAtOne k)) :=
    (map_mem_max _ d).2 (d_mem1 k c)
  refine ⟨hp1, hp2, hd1, hd2, prime_ne k, fun z hz => glue_pt d z hz, ?_⟩
  intro loc1 loc2 H1 H2 G0
  have e1 : H1.index = 2 := local_index _ (two_ne_mem_zero k h2) hd1
  have e2 : H2.index = 2 := local_index _ (two_ne_mem_one k h2) hd2
  have e3 : G0.index = 2 := global_index c hc h2 hd1 hd2
  refine ⟨e1, e2, e3, ?_⟩
  rw [e1, e2, e3]
  norm_num
