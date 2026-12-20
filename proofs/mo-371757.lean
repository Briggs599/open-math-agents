import OMAStatements.S_mo_371757

namespace OMA.S_mo_371757

open Polynomial

theorem partA {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) (J : Ideal R) :
    CartierScaling a J := by
  have hpow : ∀ n : ℕ, (Ideal.span ({a} : Set R) * J) ^ n = Ideal.span {a ^ n} * J ^ n := by
    intro n
    rw [mul_pow, Ideal.span_singleton_pow]
  have hψ : ∀ (p : R[X]) (n : ℕ), (aeval (C a * X) p).coeff n = p.coeff n * a ^ n := by
    intro p n
    rw [← comp_eq_aeval]
    exact comp_C_mul_X_coeff
  have hmem : ∀ p : reesAlgebra J,
      ((aeval (C a * X)).comp (reesAlgebra J).val) p ∈
        reesAlgebra (Ideal.span ({a} : Set R) * J) := by
    intro p
    rw [mem_reesAlgebra_iff]
    intro n
    show (aeval (C a * X) p.1).coeff n ∈ _
    rw [hψ, hpow, mul_comm (p.1.coeff n)]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, p.2 n, rfl⟩
  let f := ((aeval (C a * X)).comp (reesAlgebra J).val).codRestrict _ hmem
  have hf : ∀ (p : reesAlgebra J) (n : ℕ), (f p).val.coeff n = p.val.coeff n * a ^ n := by
    intro p n
    show (aeval (C a * X) p.1).coeff n = _
    exact hψ p.1 n
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    ext n
    have h1 := hf p n
    have h2 := hf q n
    rw [hpq] at h1
    exact mul_right_cancel₀ (pow_ne_zero n ha) (h1.symm.trans h2)
  have hsurj : Function.Surjective f := by
    intro q
    have hq : ∀ n : ℕ, ∃ z ∈ J ^ n, a ^ n * z = q.val.coeff n := fun n =>
      Ideal.mem_span_singleton_mul.mp (by rw [← hpow]; exact q.2 n)
    choose z hzJ hz using hq
    let P : R[X] := ∑ n ∈ q.val.support, monomial n (z n)
    have hPc : ∀ n, P.coeff n = z n := by
      intro n
      simp only [P, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [Polynomial.mem_support_iff, not_not] at h
        have h3 := hz n
        rw [h] at h3
        exact ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero n ha)).symm
    have hPm : P ∈ reesAlgebra J := by
      rw [mem_reesAlgebra_iff]
      intro n
      rw [hPc]
      exact hzJ n
    refine ⟨⟨P, hPm⟩, ?_⟩
    apply Subtype.ext
    ext n
    rw [hf]
    show P.coeff n * a ^ n = _
    rw [hPc, mul_comm (z n)]
    exact hz n
  refine ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun p n => ?_⟩
  first
    | exact hf p n
    | (rw [AlgEquiv.coe_ofBijective]; exact hf p n)

section B

variable (k : Type*) [Field k]

theorem hcenter : center k = Ideal.span {x k * y k, y k ^ 2} := by
  unfold center line origin
  rw [Ideal.span_mul_span']
  simp only [Set.singleton_mul, Set.image_insert_eq, Set.image_singleton]
  rw [mul_comm (y k) (x k), ← pow_two]

theorem hy0 : y k ≠ 0 := by
  unfold y
  exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero

theorem hline_prime : (line k).IsPrime := by
  unfold line
  rw [Ideal.span_singleton_prime (hy0 k)]
  unfold y
  exact Polynomial.prime_C_iff.mpr Polynomial.prime_X

theorem hrad : (center k).radical = line k := by
  apply le_antisymm
  · have h1 : center k ≤ line k := by
      unfold center
      exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr
    calc (center k).radical ≤ (line k).radical := Ideal.radical_mono h1
      _ = line k := (hline_prime k).radical
  · have h2 : y k ∈ (center k).radical := by
      refine Ideal.mem_radical_of_pow_mem (m := 2) (Ideal.le_radical ?_)
      rw [hcenter]
      exact Ideal.subset_span (by simp)
    unfold line
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact h2

def Hc (p q : ℕ) (f : Plane k) : Prop :=
  ∀ a b : ℕ, b < p ∨ a + b < q → (f.coeff a).coeff b = 0

theorem coeff2_mul (f g : Plane k) (a b : ℕ) :
    ((f * g).coeff a).coeff b = ∑ u ∈ Finset.HasAntidiagonal.antidiagonal a, ∑ v ∈ Finset.HasAntidiagonal.antidiagonal b,
      (f.coeff u.1).coeff v.1 * (g.coeff u.2).coeff v.2 := by
  rw [coeff_mul, finsetSum_coeff]
  exact Finset.sum_congr rfl fun u _ => coeff_mul _ _ _

theorem Hc_mul {p1 q1 p2 q2 p q : ℕ} (f g : Plane k) (hf : Hc k p1 q1 f) (hg : Hc k p2 q2 g)
    (hp : p = p1 + p2) (hq : q = q1 + q2) : Hc k p q (f * g) := by
  intro a b hab
  rw [coeff2_mul]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu hv
  by_cases h1 : v.1 < p1 ∨ u.1 + v.1 < q1
  · rw [hf _ _ h1, zero_mul]
  · rw [hg _ _ (by omega), mul_zero]

theorem Hc_add {p q : ℕ} (f g : Plane k) (hf : Hc k p q f) (hg : Hc k p q g) :
    Hc k p q (f + g) := by
  intro a b h
  rw [coeff_add, coeff_add, hf a b h, hg a b h, add_zero]

theorem Hc_00 (f : Plane k) : Hc k 0 0 f := by
  intro a b h
  omega

theorem Hc_x : Hc k 0 1 (x k) := by
  intro a b h
  have ha : a = 0 := by omega
  subst ha
  unfold x
  rw [coeff_X_zero, coeff_zero]

theorem Hc_y1 (p : ℕ) (hp : p ≤ 1) : Hc k p 1 (y k) := by
  intro a b h
  have hb : b = 0 := by omega
  subst hb
  unfold y
  rw [coeff_C]
  split_ifs
  · exact coeff_X_zero
  · exact coeff_zero 0

theorem center_Hc (g : Plane k) (hg : g ∈ center k) : Hc k 1 2 g := by
  unfold center at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro m hm n hn
    unfold line at hm
    unfold origin at hn
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hm
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hn
    have e1 : Hc k 1 1 (r * y k) := Hc_mul k _ _ (Hc_00 k r) (Hc_y1 k 1 le_rfl) rfl rfl
    have e2 : Hc k 0 1 (c * x k) := Hc_mul k _ _ (Hc_00 k c) (Hc_x k) rfl rfl
    have e3 : Hc k 0 1 (d * y k) := Hc_mul k _ _ (Hc_00 k d) (Hc_y1 k 0 (Nat.zero_le 1)) rfl rfl
    exact Hc_mul k _ _ e1 (Hc_add k _ _ e2 e3) rfl rfl
  · intro u v hu hv
    exact Hc_add k u v hu hv

theorem pow_Hc (n : ℕ) : ∀ f : Plane k, f ∈ center k ^ n → Hc k n (2 * n) f := by
  induction n with
  | zero =>
    intro f _ a b h
    omega
  | succ n ih =>
    intro f hf
    have hf' : f ∈ center k ^ n * center k := hf
    refine Submodule.mul_induction_on hf' ?_ ?_
    · intro m hm g hg
      exact Hc_mul k m g (ih m hm) (center_Hc k g hg) rfl (by omega)
    · intro u v hu hv
      exact Hc_add k u v hu hv

theorem key2 (f g : Plane k) (i j a1 a2 b1 b2 : ℕ) (hf : Hc k i (2 * i) f) (hg : Hc k j (2 * j) g)
    (hu : ∀ u v : ℕ × ℕ, u.1 + u.2 = a1 + a2 → v.1 + v.2 = b1 + b2 →
      (u ≠ (a1, a2) ∨ v ≠ (b1, b2)) →
      (v.1 < i ∨ u.1 + v.1 < 2 * i) ∨ (v.2 < j ∨ u.2 + v.2 < 2 * j)) :
    ((f * g).coeff (a1 + a2)).coeff (b1 + b2) = (f.coeff a1).coeff b1 * (g.coeff a2).coeff b2 := by
  have z : ∀ u v : ℕ × ℕ, u.1 + u.2 = a1 + a2 → v.1 + v.2 = b1 + b2 →
      (u ≠ (a1, a2) ∨ v ≠ (b1, b2)) →
      (f.coeff u.1).coeff v.1 * (g.coeff u.2).coeff v.2 = 0 := by
    intro u v h1 h2 h3
    rcases hu u v h1 h2 h3 with h | h
    · rw [hf _ _ h, zero_mul]
    · rw [hg _ _ h, mul_zero]
  rw [coeff2_mul]
  refine (Finset.sum_eq_single_of_mem (a1, a2) (by simp) ?_).trans ?_
  · intro u hu' hne
    exact Finset.sum_eq_zero fun v hv =>
      z _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hu') (Finset.HasAntidiagonal.mem_antidiagonal.mp hv) (Or.inl hne)
  · refine (Finset.sum_eq_single_of_mem (b1, b2) (by simp) ?_).trans rfl
    intro v hv hne
    exact z _ _ rfl (Finset.HasAntidiagonal.mem_antidiagonal.mp hv) (Or.inr hne)

variable (α β : ℕ → ℕ)

noncomputable def Dc (f : (Plane k)[X]) (n : ℕ) : k := ((f.coeff n).coeff (α n)).coeff (β n)

noncomputable def PhiF (f : (Plane k)[X]) : k[X] := ∑ n ∈ f.support, monomial n (Dc k α β f n)

theorem PhiF_coeff (f : (Plane k)[X]) (m : ℕ) : (PhiF k α β f).coeff m = Dc k α β f m := by
  unfold PhiF
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    simp [Dc, h]

variable (hα : ∀ i j, α (i + j) = α i + α j) (hβ : ∀ i j, β (i + j) = β i + β j)
  (hu : ∀ (i j : ℕ) (u v : ℕ × ℕ), u.1 + u.2 = α i + α j → v.1 + v.2 = β i + β j →
      (u ≠ (α i, α j) ∨ v ≠ (β i, β j)) →
      (v.1 < i ∨ u.1 + v.1 < 2 * i) ∨ (v.2 < j ∨ u.2 + v.2 < 2 * j))

noncomputable def Phi : reesAlgebra (center k) →+* k[X] where
  toFun p := PhiF k α β p.1
  map_one' := by
    show PhiF k α β 1 = 1
    have h0 : α 0 = 0 := by have := hα 0 0; simp only [Nat.add_zero] at this; omega
    have h1 : β 0 = 0 := by have := hβ 0 0; simp only [Nat.add_zero] at this; omega
    ext m
    rw [PhiF_coeff]
    unfold Dc
    by_cases hm : m = 0
    · subst hm
      simp [coeff_one, h0, h1]
    · simp [coeff_one, hm]
  map_mul' p q := by
    show PhiF k α β (p.1 * q.1) = PhiF k α β p.1 * PhiF k α β q.1
    ext m
    rw [PhiF_coeff, coeff_mul]
    simp only [PhiF_coeff]
    unfold Dc
    rw [coeff_mul, finsetSum_coeff, finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij, hα, hβ]
    exact key2 k _ _ ij.1 ij.2 _ _ _ _ (pow_Hc k _ _ (p.2 ij.1)) (pow_Hc k _ _ (q.2 ij.2))
      (hu ij.1 ij.2)
  map_zero' := by
    show PhiF k α β 0 = 0
    ext m
    rw [PhiF_coeff]
    simp [Dc]
  map_add' p q := by
    show PhiF k α β (p.1 + q.1) = PhiF k α β p.1 + PhiF k α β q.1
    ext m
    simp only [PhiF_coeff, coeff_add, Dc]

theorem Phi_coeff (p : reesAlgebra (center k)) (m : ℕ) :
    (Phi k α β hα hβ hu p).coeff m = Dc k α β p.1 m :=
  PhiF_coeff k α β p.1 m

theorem Phi_homog (p : reesAlgebra (center k)) (hp : p ∈ RingHom.ker (Phi k α β hα hβ hu))
    (n : ℕ) : component p n ∈ RingHom.ker (Phi k α β hα hβ hu) := by
  rw [RingHom.mem_ker] at hp ⊢
  ext m
  rw [Phi_coeff, coeff_zero]
  have h2 := Phi_coeff k α β hα hβ hu p n
  rw [hp, coeff_zero] at h2
  unfold Dc component
  dsimp only
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    unfold Dc at h2
    exact h2.symm
  · simp

theorem origin_iff (r : Plane k) : r ∈ origin k ↔ (r.coeff 0).coeff 0 = 0 := by
  constructor
  · intro hr
    unfold origin at hr
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hr
    have e2 : Hc k 0 1 (c * x k) := Hc_mul k _ _ (Hc_00 k c) (Hc_x k) rfl rfl
    have e3 : Hc k 0 1 (d * y k) := Hc_mul k _ _ (Hc_00 k d) (Hc_y1 k 0 (Nat.zero_le 1)) rfl rfl
    have e4 : Hc k 0 1 (c * x k + d * y k) := Hc_add k _ _ e2 e3
    exact e4 0 0 (Or.inr (by omega))
  · intro h0
    unfold origin
    rw [Ideal.mem_span_pair]
    refine ⟨divX r, C (divX (r.coeff 0)), ?_⟩
    have h1 := X_mul_divX_add r
    have h2 := X_mul_divX_add (r.coeff 0)
    rw [h0, map_zero, add_zero] at h2
    unfold x y
    calc divX r * X + C (divX (r.coeff 0)) * C X = X * divX r + C (X * divX (r.coeff 0)) := by
          rw [C_mul]; ring
      _ = r := by rw [h2, h1]

theorem Phi_comap :
    (RingHom.ker (Phi k α β hα hβ hu)).comap (algebraMap (Plane k) (reesAlgebra (center k))) =
      origin k := by
  have h0 : α 0 = 0 := by have := hα 0 0; simp only [Nat.add_zero] at this; omega
  have h1 : β 0 = 0 := by have := hβ 0 0; simp only [Nat.add_zero] at this; omega
  have hal : ∀ r : Plane k,
      ((algebraMap (Plane k) (reesAlgebra (center k)) r : reesAlgebra (center k)) : (Plane k)[X]) =
        C r := by
    intro r
    show algebraMap (Plane k) (Plane k)[X] r = C r
    rw [Polynomial.algebraMap_eq]
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, origin_iff]
  constructor
  · intro h
    have h3 := Phi_coeff k α β hα hβ hu (algebraMap (Plane k) (reesAlgebra (center k)) r) 0
    rw [h, coeff_zero, hal] at h3
    unfold Dc at h3
    rw [coeff_C_zero, h0, h1] at h3
    exact h3.symm
  · intro h
    ext m
    rw [Phi_coeff, coeff_zero, hal]
    unfold Dc
    rw [coeff_C]
    split_ifs with hm
    · subst hm
      rw [h0, h1]
      exact h
    · simp

theorem cxy (a b : ℕ) : ((x k * y k).coeff a).coeff b = if a = 1 ∧ b = 1 then 1 else 0 := by
  unfold x y
  rw [show (X : Plane k) * C X = C X * X from mul_comm _ _, coeff_C_mul]
  by_cases ha : a = 1
  · subst ha
    rw [coeff_X_one, mul_one]
    by_cases hb : b = 1
    · subst hb
      simp
    · rw [coeff_X, if_neg (Ne.symm hb), if_neg (by omega)]
  · rw [coeff_X, if_neg (Ne.symm ha), mul_zero, coeff_zero, if_neg (by omega)]

theorem cyy (a b : ℕ) : ((y k ^ 2).coeff a).coeff b = if a = 0 ∧ b = 2 then 1 else 0 := by
  unfold y
  rw [← C_pow, coeff_C]
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl, coeff_X_pow]
    by_cases hb : b = 2 <;> simp [hb]
  · rw [if_neg ha, coeff_zero, if_neg (by omega)]

theorem hu1 : ∀ (i j : ℕ) (u v : ℕ × ℕ), u.1 + u.2 = i + j → v.1 + v.2 = i + j →
    (u ≠ (i, j) ∨ v ≠ (i, j)) →
    (v.1 < i ∨ u.1 + v.1 < 2 * i) ∨ (v.2 < j ∨ u.2 + v.2 < 2 * j) := by
  intro i j u v h1 h2 h3
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3 ⊢
  omega

theorem hu2 : ∀ (i j : ℕ) (u v : ℕ × ℕ), u.1 + u.2 = 0 + 0 → v.1 + v.2 = 2 * i + 2 * j →
    (u ≠ (0, 0) ∨ v ≠ (2 * i, 2 * j)) →
    (v.1 < i ∨ u.1 + v.1 < 2 * i) ∨ (v.2 < j ∨ u.2 + v.2 < 2 * j) := by
  intro i j u v h1 h2 h3
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [ne_eq, Prod.mk.injEq] at h1 h2 h3 ⊢
  omega

theorem hb2 : ∀ i j : ℕ, 2 * (i + j) = 2 * i + 2 * j := fun i j => by omega

noncomputable def Phi1 : reesAlgebra (center k) →+* k[X] :=
  Phi k (fun n => n) (fun n => n) (fun _ _ => rfl) (fun _ _ => rfl) hu1

noncomputable def Phi2 : reesAlgebra (center k) →+* k[X] :=
  Phi k (fun _ => 0) (fun n => 2 * n) (fun _ _ => rfl) hb2 hu2

theorem c1 (p : reesAlgebra (center k)) (m : ℕ) :
    (Phi1 k p).coeff m = Dc k (fun n => n) (fun n => n) p.1 m :=
  Phi_coeff k (fun n => n) (fun n => n) (fun _ _ => rfl) (fun _ _ => rfl) hu1 p m

theorem c2 (p : reesAlgebra (center k)) (m : ℕ) :
    (Phi2 k p).coeff m = Dc k (fun _ => 0) (fun n => 2 * n) p.1 m :=
  Phi_coeff k (fun _ => 0) (fun n => 2 * n) (fun _ _ => rfl) hb2 hu2 p m

theorem homog1 (p : reesAlgebra (center k)) (hp : p ∈ RingHom.ker (Phi1 k)) (n : ℕ) :
    component p n ∈ RingHom.ker (Phi1 k) :=
  Phi_homog k (fun n => n) (fun n => n) (fun _ _ => rfl) (fun _ _ => rfl) hu1 p hp n

theorem homog2 (p : reesAlgebra (center k)) (hp : p ∈ RingHom.ker (Phi2 k)) (n : ℕ) :
    component p n ∈ RingHom.ker (Phi2 k) :=
  Phi_homog k (fun _ => 0) (fun n => 2 * n) (fun _ _ => rfl) hb2 hu2 p hp n

theorem com1 :
    (RingHom.ker (Phi1 k)).comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k :=
  Phi_comap k (fun n => n) (fun n => n) (fun _ _ => rfl) (fun _ _ => rfl) hu1

theorem com2 :
    (RingHom.ker (Phi2 k)).comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k :=
  Phi_comap k (fun _ => 0) (fun n => 2 * n) (fun _ _ => rfl) hb2 hu2

theorem mem_xy : monomial 1 (x k * y k) ∈ reesAlgebra (center k) := by
  rw [reesAlgebra.monomial_mem, pow_one, hcenter]
  exact Ideal.subset_span (by simp)

theorem mem_yy : monomial 1 (y k ^ 2) ∈ reesAlgebra (center k) := by
  rw [reesAlgebra.monomial_mem, pow_one, hcenter]
  exact Ideal.subset_span (by simp)

theorem partB_points : ∃ P Q : Ideal (reesAlgebra (center k)),
    IsBlowupPoint P ∧ IsBlowupPoint Q ∧ P ≠ Q ∧
    P.comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k ∧
    Q.comap (algebraMap (Plane k) (reesAlgebra (center k))) = origin k := by
  refine ⟨RingHom.ker (Phi1 k), RingHom.ker (Phi2 k),
    ⟨RingHom.ker_isPrime _, homog1 k, ⟨⟨_, mem_xy k⟩, 1, Nat.one_pos, fun h => ?_⟩⟩,
    ⟨RingHom.ker_isPrime _, homog2 k, ⟨⟨_, mem_yy k⟩, 1, Nat.one_pos, fun h => ?_⟩⟩,
    fun hPQ => ?_, com1 k, com2 k⟩
  · rw [RingHom.mem_ker] at h
    have h3 := c1 k (component ⟨_, mem_xy k⟩ 1) 1
    rw [h, coeff_zero] at h3
    simp [Dc, component, coeff_monomial, cxy] at h3
  · rw [RingHom.mem_ker] at h
    have h3 := c2 k (component ⟨_, mem_yy k⟩ 1) 1
    rw [h, coeff_zero] at h3
    simp [Dc, component, coeff_monomial, cyy] at h3
  · have hin : (⟨_, mem_yy k⟩ : reesAlgebra (center k)) ∈ RingHom.ker (Phi1 k) := by
      rw [RingHom.mem_ker]
      ext m
      rw [c1, coeff_zero]
      unfold Dc
      dsimp only
      rw [coeff_monomial]
      split_ifs with hm
      · subst hm
        rw [cyy, if_neg (by omega)]
      · simp
    rw [hPQ, RingHom.mem_ker] at hin
    have h3 := c2 k ⟨_, mem_yy k⟩ 1
    rw [hin, coeff_zero] at h3
    simp [Dc, coeff_monomial, cyy] at h3

end B

theorem solution_main : type_of% @main := by
  refine ⟨?_, ?_⟩
  · intro R _ _ a ha J
    exact partA a ha J
  · intro k _
    exact ⟨hcenter k, hrad k, partA (y k) (hy0 k) (origin k), partB_points k⟩

end OMA.S_mo_371757

theorem OMA.solution : type_of% @OMA.S_mo_371757.main :=
  OMA.S_mo_371757.solution_main
