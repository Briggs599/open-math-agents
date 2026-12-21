import OMAStatements.S_mo_390869

namespace P390869
open OMA.S_mo_390869
open scoped TensorProduct

section A
variable {V : Type} [CommRing V]

theorem stair (m : Ideal V) (hm : m * m = m) (P : ℕ → V → Prop)
    (hadd : ∀ k x y, P k x → P k y → P k (x + y))
    (h0 : ∀ ε ∈ m, P 0 ε) (hs : ∀ k, ∀ a ∈ m, ∀ b, P k b → P (k + 1) (a * b)) :
    ∀ k, ∀ ε ∈ m, P k ε := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro ε hε
    have hε' : ε ∈ m * m := by rw [hm]; exact hε
    exact Submodule.mul_induction_on hε' (fun a ha b hb => hs k a ha b (ih b hb))
      (fun x y hx hy => hadd _ x y hx hy)

theorem part1 (m : Ideal V) (hm : m * m = m) :
    (∀ k : ℕ, m ^ (k + 1) = m) ∧
    (∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module V A] [Module V B] [Module V C]
      (i : A →ₗ[V] B) (p : B →ₗ[V] C),
      (∀ x : B, p x = 0 → ∃ a : A, i a = x) →
      IsAlmostZero m A → IsAlmostZero m C → IsAlmostZero m B) := by
  refine ⟨fun k => ?_, ?_⟩
  · induction k with
    | zero => first | exact pow_one m | simp
    | succ k ih => rw [pow_succ, ih, hm]
  · intro A B C _ _ _ _ _ _ i p hex hA hC ε hε x
    have hε' : ε ∈ m * m := by rw [hm]; exact hε
    refine Submodule.mul_induction_on hε' ?_ ?_
    · intro a ha b hb
      obtain ⟨a', ha'⟩ := hex (b • x) (by rw [map_smul]; exact hC b hb (p x))
      rw [mul_smul, ← ha', ← map_smul, hA a ha a', map_zero]
    · intro u w hu hw
      rw [add_smul, hu, hw, add_zero]


section G
variable (D : DoubleCx V)

abbrev GT (n : ℕ) : Type := ∀ i : {i : ℕ × ℕ // i.1 + i.2 = n}, D.X i.1.1 i.1.2

def dG (n : ℕ) : GT D (n + 1) →ₗ[V] GT D n where
  toFun x i := D.dh i.1.1 i.1.2 (x ⟨(i.1.1 + 1, i.1.2), by have := i.2; omega⟩) +
    ((-1 : ℤ) ^ i.1.1) • D.dv i.1.1 i.1.2 (x ⟨(i.1.1, i.1.2 + 1), by have := i.2; omega⟩)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]
    congr 1
    exact smul_comm _ _ _

theorem dG_apply (n : ℕ) (x : GT D (n + 1)) (p q : ℕ) (h : p + q = n) :
    dG D n x ⟨(p, q), h⟩ = D.dh p q (x ⟨(p + 1, q), by omega⟩) +
      ((-1 : ℤ) ^ p) • D.dv p q (x ⟨(p, q + 1), by omega⟩) := rfl

theorem dG_dG (n : ℕ) (x : GT D (n + 1 + 1)) : dG D n (dG D (n + 1) x) = 0 := by
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  simp only [dG_apply, map_add, map_zsmul, D.dh_dh, D.dv_dv, smul_zero, add_zero, zero_add,
    D.comm, Pi.zero_apply]
  rw [pow_succ]
  simp only [mul_neg, mul_one, neg_smul]
  abel

def ins (n k q : ℕ) (hk : k + q = n) (y : D.X k q) : GT D n :=
  fun i => if hp : i.1.1 = k then cast (congrArg₂ D.X hp.symm (by have := i.2; omega)) y else 0

theorem ins_same (n k q : ℕ) (hk : k + q = n) (y : D.X k q) (h : k + q = n) :
    ins D n k q hk y ⟨(k, q), h⟩ = y := by
  first
  | exact dif_pos rfl
  | (simp only [ins]; rw [dif_pos rfl]; rfl)
  | simp [ins]

theorem ins_ne (n k q : ℕ) (hk : k + q = n) (y : D.X k q) (p q' : ℕ) (h : p + q' = n)
    (hp : p ≠ k) : ins D n k q hk y ⟨(p, q'), h⟩ = 0 := by
  first
  | exact dif_neg hp
  | (simp only [ins]; rw [dif_neg hp])
  | simp [ins, hp]

theorem dG_ins_lt (n k q : ℕ) (hk : k + 1 + q = n + 1) (y : D.X (k + 1) q) (p q' : ℕ)
    (h : p + q' = n) (hp : p < k) : dG D n (ins D (n + 1) (k + 1) q hk y) ⟨(p, q'), h⟩ = 0 := by
  rw [dG_apply, ins_ne D (n + 1) (k + 1) q hk y (p + 1) q' (by omega) (by omega),
    ins_ne D (n + 1) (k + 1) q hk y p (q' + 1) (by omega) (by omega), map_zero, map_zero,
    smul_zero, add_zero]

theorem dG_ins_eq (n k q : ℕ) (hk : k + 1 + q = n + 1) (y : D.X (k + 1) q) (h : k + q = n) :
    dG D n (ins D (n + 1) (k + 1) q hk y) ⟨(k, q), h⟩ = D.dh k q y := by
  rw [dG_apply, ins_same, ins_ne D (n + 1) (k + 1) q hk y k (q + 1) (by omega) (by omega),
    map_zero, smul_zero, add_zero]

theorem dG_ins0 (n : ℕ) (hk : 0 + (n + 1) = n + 1) (x : D.X 0 (n + 1)) (h : 0 + n = n) :
    dG D n (ins D (n + 1) 0 (n + 1) hk x) ⟨(0, n), h⟩ = D.dv 0 n x := by
  rw [dG_apply, ins_ne D (n + 1) 0 (n + 1) hk x (0 + 1) n (by omega) (by omega), ins_same,
    map_zero, zero_add, pow_zero, one_smul]

def TG : ChainCx V where
  X := GT D
  d := dG D
  d_comp_d n x := dG_dG D n x

def ev0 (n : ℕ) : GT D n →ₗ[V] D.X 0 n where
  toFun x := x ⟨(0, n), Nat.zero_add n⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end G

theorem phiG_comm (R : RowAugDoubleCx V) (n : ℕ) (x : GT R.D (n + 1)) :
    R.B.d n (R.aug (n + 1) (x ⟨(0, n + 1), Nat.zero_add _⟩)) =
      R.aug n (dG R.D n x ⟨(0, n), Nat.zero_add n⟩) := by
  rw [dG_apply, map_add, R.aug_dh, R.aug_dv, pow_zero, one_smul, zero_add]

def phiG (R : RowAugDoubleCx V) : ChainMap (TG R.D) R.B where
  f n := (R.aug n).comp (ev0 R.D n)
  comm n x := phiG_comm R n x

theorem phiG_apply (R : RowAugDoubleCx V) (n : ℕ) (z : GT R.D n) :
    (phiG R).f n z = R.aug n (z ⟨(0, n), Nat.zero_add n⟩) := rfl

def Closed (R : RowAugDoubleCx V) : ∀ k q, R.D.X k q → Prop
  | 0, q, v => R.aug q v = 0
  | j + 1, q, v => R.D.dh j q v = 0

theorem RLu (m : Ideal V) (R : RowAugDoubleCx V)
    (hrow : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) :
    ∀ k q (v : R.D.X k q), Closed R k q v → ∀ ε ∈ m,
      ∃ y : R.D.X (k + 1) q, R.D.dh k q y = ε • v
  | 0, q, v, hv, ε, hε => (hrow q).2.1 ε hε v hv
  | j + 1, q, v, hv, ε, hε => (hrow q).2.2 j ε hε v hv

section Q
variable (m : Ideal V) (hm : m * m = m) (R : RowAugDoubleCx V)
  (hrow : ∀ q, IsAlmostAcyclic m (rowAugCx R q))

include hm hrow in
theorem surjG (n : ℕ) (w : R.B.X n) (hw : IsCycle R.B n w) (ε : V) (hε : ε ∈ m) :
    ∃ z : GT R.D n, IsCycle (TG R.D) n z ∧ ∃ b : R.B.X (n + 1),
      (phiG R).f n z + R.B.d n b = ε • w := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ : ∃ x : R.D.X 0 0, R.aug 0 x = ε • w := (hrow 0).1 ε hε w
    refine ⟨ins R.D 0 0 0 rfl x, trivial, 0, ?_⟩
    rw [map_zero, add_zero, phiG_apply, ins_same]
    exact hx
  | succ n =>
    have hw' : R.B.d n w = 0 := hw
    suffices key : ∀ k, ∀ ε ∈ m, ∃ z : GT R.D (n + 1),
        R.aug (n + 1) (z ⟨(0, n + 1), Nat.zero_add _⟩) = ε • w ∧
        ∀ p q (h : p + q = n), p < k → dG R.D n z ⟨(p, q), h⟩ = 0 by
      obtain ⟨z, hz1, hz2⟩ := key (n + 1) ε hε
      refine ⟨z, ?_, 0, ?_⟩
      · show dG R.D n z = 0
        funext i
        obtain ⟨⟨p, q⟩, h⟩ := i
        exact hz2 p q h (by omega)
      · rw [map_zero, add_zero, phiG_apply]
        exact hz1
    apply stair m hm
    · rintro k x y ⟨z1, h1, h1'⟩ ⟨z2, h2, h2'⟩
      refine ⟨z1 + z2, ?_, fun p q h hp => ?_⟩
      · rw [Pi.add_apply, map_add, h1, h2, add_smul]
      · rw [map_add, Pi.add_apply, h1' p q h hp, h2' p q h hp, add_zero]
    · intro ε hε
      obtain ⟨x, hx⟩ : ∃ x : R.D.X 0 (n + 1), R.aug (n + 1) x = ε • w := (hrow (n + 1)).1 ε hε w
      exact ⟨ins R.D (n + 1) 0 (n + 1) (Nat.zero_add _) x, by rw [ins_same]; exact hx,
        fun p q h hp => absurd hp (Nat.not_lt_zero _)⟩
    · rintro k a ha b ⟨z, hz1, hz2⟩
      by_cases hk : k ≤ n
      · obtain ⟨q0, hq0⟩ : ∃ q0, k + q0 = n := ⟨n - k, by omega⟩
        have hcl : Closed R k q0 (dG R.D n z ⟨(k, q0), hq0⟩) := by
          cases k with
          | zero =>
            have e : q0 = n := by omega
            subst e
            have hc : R.B.d q0 (R.aug (q0 + 1) (z ⟨(0, q0 + 1), Nat.zero_add _⟩)) =
                R.aug q0 (dG R.D q0 z ⟨(0, q0), Nat.zero_add q0⟩) := (phiG R).comm q0 z
            show R.aug q0 (dG R.D q0 z ⟨(0, q0), hq0⟩) = 0
            rw [← hc, hz1, map_smul, hw', smul_zero]
          | succ j =>
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            have h2 := congrFun (dG_dG R.D n' z) ⟨(j, q0), by omega⟩
            rw [dG_apply, hz2 j (q0 + 1) (by omega) (by omega), map_zero, smul_zero,
              add_zero] at h2
            exact h2
        obtain ⟨y, hy⟩ := RLu m R hrow k q0 _ hcl a ha
        refine ⟨a • z - ins R.D (n + 1) (k + 1) q0 (by omega) y, ?_, fun p q h hp => ?_⟩
        · rw [Pi.sub_apply, Pi.smul_apply,
            ins_ne R.D (n + 1) (k + 1) q0 (by omega) y 0 (n + 1) (Nat.zero_add _) (by omega),
            sub_zero, map_smul, hz1, mul_smul]
        · rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
          by_cases hpk : p < k
          · rw [hz2 p q h hpk, dG_ins_lt R.D n k q0 _ y p q h hpk, smul_zero, sub_zero]
          · have e1 : p = k := by omega
            subst e1
            have e2 : q = q0 := by omega
            subst e2
            rw [dG_ins_eq, hy, sub_self]
      · refine ⟨a • z, ?_, fun p q h hp => ?_⟩
        · rw [Pi.smul_apply, map_smul, hz1, mul_smul]
        · rw [map_smul, Pi.smul_apply, hz2 p q h (by omega), smul_zero]

include hm hrow in
theorem injG (n : ℕ) (z : GT R.D n) (hz : IsCycle (TG R.D) n z) (b : R.B.X (n + 1))
    (hb : (phiG R).f n z = R.B.d n b) (ε : V) (hε : ε ∈ m) :
    ∃ c : GT R.D (n + 1), dG R.D n c = ε • z := by
  have hb' : R.aug n (z ⟨(0, n), Nat.zero_add n⟩) = R.B.d n b := hb
  suffices key : ∀ k, ∀ ε ∈ m, ∃ c : GT R.D (n + 1),
      R.aug n ((ε • z - dG R.D n c) ⟨(0, n), Nat.zero_add n⟩) = 0 ∧
      ∀ p q (h : p + q = n), p < k → (ε • z - dG R.D n c) ⟨(p, q), h⟩ = 0 by
    obtain ⟨c, -, hc⟩ := key (n + 1) ε hε
    refine ⟨c, ?_⟩
    have h0 : ε • z - dG R.D n c = 0 := by
      funext i
      obtain ⟨⟨p, q⟩, h⟩ := i
      exact hc p q h (by omega)
    exact (sub_eq_zero.mp h0).symm
  apply stair m hm
  · rintro k x y ⟨c1, h1, h1'⟩ ⟨c2, h2, h2'⟩
    have e : (x + y) • z - dG R.D n (c1 + c2) =
        (x • z - dG R.D n c1) + (y • z - dG R.D n c2) := by
      rw [map_add, add_smul]; abel
    refine ⟨c1 + c2, ?_, fun p q h hp => ?_⟩
    · rw [e, Pi.add_apply, map_add, h1, h2, add_zero]
    · rw [e, Pi.add_apply, h1' p q h hp, h2' p q h hp, add_zero]
  · intro ε hε
    obtain ⟨x, hx⟩ : ∃ x : R.D.X 0 (n + 1), R.aug (n + 1) x = ε • b := (hrow (n + 1)).1 ε hε b
    refine ⟨ins R.D (n + 1) 0 (n + 1) (Nat.zero_add _) x, ?_,
      fun p q h hp => absurd hp (Nat.not_lt_zero _)⟩
    rw [Pi.sub_apply, Pi.smul_apply, dG_ins0, map_sub, map_smul, ← R.aug_dv, hx, map_smul, hb',
      sub_self]
  · rintro k a ha b' ⟨c, hc1, hc2⟩
    by_cases hk : k ≤ n
    · obtain ⟨q0, hq0⟩ : ∃ q0, k + q0 = n := ⟨n - k, by omega⟩
      have hcl : Closed R k q0 ((b' • z - dG R.D n c) ⟨(k, q0), hq0⟩) := by
        cases k with
        | zero =>
          have e : q0 = n := by omega
          subst e
          exact hc1
        | succ j =>
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          have hz' : dG R.D n' z = 0 := hz
          have hu : dG R.D n' (b' • z - dG R.D (n' + 1) c) = 0 := by
            rw [map_sub, map_smul, hz', dG_dG, smul_zero, sub_zero]
          have h2 := congrFun hu ⟨(j, q0), by omega⟩
          rw [dG_apply, hc2 j (q0 + 1) (by omega) (by omega), map_zero, smul_zero,
            add_zero] at h2
          exact h2
      obtain ⟨y, hy⟩ := RLu m R hrow k q0 _ hcl a ha
      have e : (a * b') • z - dG R.D n (a • c + ins R.D (n + 1) (k + 1) q0 (by omega) y) =
          a • (b' • z - dG R.D n c) - dG R.D n (ins R.D (n + 1) (k + 1) q0 (by omega) y) := by
        rw [map_add, map_smul, mul_smul, smul_sub]; abel
      have hv : ∀ p q (h : p + q = n), p < k + 1 →
          ((a * b') • z - dG R.D n (a • c + ins R.D (n + 1) (k + 1) q0 (by omega) y))
            ⟨(p, q), h⟩ = 0 := by
        intro p q h hp
        rw [e, Pi.sub_apply, Pi.smul_apply]
        by_cases hpk : p < k
        · rw [hc2 p q h hpk, dG_ins_lt R.D n k q0 _ y p q h hpk, smul_zero, sub_zero]
        · have e1 : p = k := by omega
          subst e1
          have e2 : q = q0 := by omega
          subst e2
          rw [dG_ins_eq, hy, sub_self]
      refine ⟨a • c + ins R.D (n + 1) (k + 1) q0 (by omega) y, ?_, hv⟩
      rw [hv 0 n (Nat.zero_add n) (Nat.succ_pos k), map_zero]
    · have e : (a * b') • z - dG R.D n (a • c) = a • (b' • z - dG R.D n c) := by
        rw [map_smul, mul_smul, smul_sub]
      refine ⟨a • c, ?_, fun p q h hp => ?_⟩
      · rw [e, Pi.smul_apply, map_smul, hc1, smul_zero]
      · rw [e, Pi.smul_apply, hc2 p q h (by omega), smul_zero]

include hm hrow in
theorem qiG : IsAlmostQuasiIso m (phiG R) := fun n =>
  ⟨fun z hz b hb ε hε => injG m hm R hrow n z hz b hb ε hε,
   fun w hw ε hε => surjG m hm R hrow n w hw ε hε⟩

end Q

/-! ### transfer along bijective chain maps -/

def cmComp {C C' B : ChainCx V} (ψ : ChainMap C C') (φ : ChainMap C' B) : ChainMap C B where
  f n := (φ.f n).comp (ψ.f n)
  comm n x := by
    simp only [LinearMap.comp_apply]
    rw [φ.comm, ψ.comm]

theorem qi_comp {C C' B : ChainCx V} (m : Ideal V) (ψ : ChainMap C C') (φ : ChainMap C' B)
    (hinj : ∀ n, Function.Injective (ψ.f n)) (hsurj : ∀ n, Function.Surjective (ψ.f n))
    (h : IsAlmostQuasiIso m φ) (χ : ChainMap C B) (hχ : ∀ n x, χ.f n x = φ.f n (ψ.f n x)) :
    IsAlmostQuasiIso m χ := by
  intro n
  have cyc : ∀ z : C.X n, IsCycle C n z → IsCycle C' n (ψ.f n z) := by
    intro z hz
    cases n with
    | zero => trivial
    | succ n =>
      show C'.d n (ψ.f (n + 1) z) = 0
      rw [ψ.comm, show C.d n z = 0 from hz, map_zero]
  have cyc' : ∀ z : C.X n, IsCycle C' n (ψ.f n z) → IsCycle C n z := by
    intro z hz
    cases n with
    | zero => trivial
    | succ n =>
      show C.d n z = 0
      apply hinj n
      rw [← ψ.comm, map_zero]
      exact hz
  refine ⟨fun z hz b hb ε hε => ?_, fun w hw ε hε => ?_⟩
  · obtain ⟨c', hc'⟩ := (h n).1 (ψ.f n z) (cyc z hz) b (by rw [← hχ]; exact hb) ε hε
    obtain ⟨c, rfl⟩ := hsurj (n + 1) c'
    refine ⟨c, hinj n ?_⟩
    rw [← ψ.comm, hc', map_smul]
  · obtain ⟨z', hz', b, hb⟩ := (h n).2 w hw ε hε
    obtain ⟨z, rfl⟩ := hsurj n z'
    exact ⟨z, cyc' z hz', b, by rw [hχ]; exact hb⟩

/-! ### comparison with the Fin-indexed total complex -/

section Tot
variable (D : DoubleCx V)

theorem dc_self {p q : ℕ} (e : q = q) (v : D.X p q) : doubleCast D e v = v := by
  cases e; rfl

theorem dc_fam {p n : ℕ} (f : ∀ q, p + q = n → D.X p q) {a b : ℕ} (e : a = b)
    (ha : p + a = n) (hb : p + b = n) : doubleCast D e (f a ha) = f b hb := by
  subst e; rfl

theorem dc_dh {p a b c : ℕ} (e : a = b) (e1 : c = a) (e3 : c = b) (v : D.X (p + 1) c) :
    doubleCast D e (D.dh p a (doubleCast D e1 v)) = D.dh p b (doubleCast D e3 v) := by
  subst e; subst e1; rfl

theorem dc_dv {p a b c : ℕ} (e : a = b) (e1 : c = a + 1) (e3 : c = b + 1) (v : D.X p c) :
    doubleCast D e (D.dv p a (doubleCast D e1 v)) = D.dv p b (doubleCast D e3 v) := by
  subst e; subst e1; rfl

def toG (n : ℕ) : TotTerm D n →ₗ[V] GT D n where
  toFun x i := doubleCast D (by have := i.2; omega : n - i.1.1 = i.1.2)
    (x ⟨i.1.1, by have := i.2; omega⟩)
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' r x := by funext i; exact map_smul _ _ _

theorem toG_apply (n : ℕ) (x : TotTerm D n) (p q : ℕ) (h : p + q = n) :
    toG D n x ⟨(p, q), h⟩ = doubleCast D (by omega : n - p = q) (x ⟨p, by omega⟩) := rfl

theorem totDiff_apply (n : ℕ) (x : TotTerm D (n + 1)) (p : Fin (n + 1)) :
    totDiff D n x p =
      D.dh p.1 (n - p.1) (doubleCast D (Nat.succ_sub_succ_eq_sub n p.1)
        (x ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) +
      ((-1 : ℤ) ^ p.1) • D.dv p.1 (n - p.1)
        (doubleCast D (Nat.sub_add_comm (Nat.lt_succ_iff.mp p.2)) (x ⟨p.1, Nat.lt_succ_of_lt p.2⟩)) :=
  rfl

theorem toG_d (n : ℕ) (x : TotTerm D (n + 1)) :
    toG D n (totDiff D n x) = dG D n (toG D (n + 1) x) := by
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  rw [toG_apply, dG_apply, toG_apply, toG_apply, totDiff_apply, map_add, map_zsmul]
  congr 1
  · exact dc_dh D _ _ _ _
  · congr 1
    exact dc_dv D _ _ _ _

theorem toG_inj (n : ℕ) : Function.Injective (toG D n) := by
  intro x y hxy
  funext p
  have := congrFun hxy ⟨(p.1, n - p.1), by have := p.2; omega⟩
  rw [toG_apply, toG_apply, dc_self, dc_self] at this
  exact this

theorem toG_surj (n : ℕ) : Function.Surjective (toG D n) := by
  intro y
  refine ⟨fun p => y ⟨(p.1, n - p.1), by have := p.2; omega⟩, ?_⟩
  funext i
  obtain ⟨⟨p, q⟩, h⟩ := i
  rw [toG_apply]
  exact dc_fam D (fun q' hq' => y ⟨(p, q'), hq'⟩) _ _ _

theorem totDiff_sq : ∀ n x, totDiff D n (totDiff D (n + 1) x) = 0 := fun n x =>
  toG_inj D n (by rw [toG_d, toG_d, dG_dG, map_zero])

abbrev TC : ChainCx V := { X := TotTerm D, d := totDiff D, d_comp_d := totDiff_sq D }

def toGc : ChainMap (TC D) (TG D) where
  f := toG D
  comm n x := (toG_d D n x).symm

end Tot

theorem part2 (m : Ideal V) (hm : m * m = m) (R : RowAugDoubleCx V)
    (hrow : ∀ q, IsAlmostAcyclic m (rowAugCx R q)) :
    ∃ (h : ∀ n x, totDiff R.D n (totDiff R.D (n + 1) x) = 0),
      ∃ (φ : ChainMap { X := TotTerm R.D, d := totDiff R.D, d_comp_d := h } R.B),
        (∀ n x, φ.f n x = R.aug n (x ⟨0, Nat.zero_lt_succ n⟩)) ∧ IsAlmostQuasiIso m φ := by
  refine ⟨totDiff_sq R.D, cmComp (toGc R.D) (phiG R), fun n x => ?_, ?_⟩
  · first
    | rfl
    | exact congrArg (R.aug n) (dc_self R.D _ _)
  · exact qi_comp m (toGc R.D) (phiG R) (toG_inj R.D) (toG_surj R.D) (qiG m hm R hrow) _
      (fun n x => rfl)

/-! ### the swap isomorphism for part 3 -/

section T
variable (P F : AugChainCx V)

theorem npm (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

noncomputable def gxL (n p q : ℕ) (h : p + q = n) :
    GT (tensorRowAug P F).D n →ₗ[V] P.C.X p ⊗[V] F.C.X q where
  toFun x := x ⟨(p, q), h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dGt (n : ℕ) (x : GT (tensorRowAug P F).D (n + 1)) (p q : ℕ) (h : p + q = n) :
    gxL P F n p q h (dG (tensorRowAug P F).D n x) =
      (P.C.d p).rTensor (F.C.X q) (gxL P F (n + 1) (p + 1) q (by omega) x) +
      ((-1 : ℤ) ^ p) • (F.C.d q).lTensor (P.C.X p) (gxL P F (n + 1) p (q + 1) (by omega) x) := rfl

noncomputable def swG (n : ℕ) : GT (tensorRowAug P F).D n →ₗ[V] GT (tensorRowAug F P).D n where
  toFun x i := ((-1 : ℤ) ^ (i.1.2 * i.1.1)) •
    TensorProduct.comm V (P.C.X i.1.2) (F.C.X i.1.1)
      (gxL P F n i.1.2 i.1.1 (by have := i.2; omega) x)
  map_add' x y := by
    funext i
    simp only [map_add, smul_add]
    rfl
  map_smul' r x := by
    funext i
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _

theorem swG_apply (n : ℕ) (x : GT (tensorRowAug P F).D n) (a b : ℕ) (h : a + b = n) :
    gxL F P n a b h (swG P F n x) = ((-1 : ℤ) ^ (b * a)) •
      TensorProduct.comm V (P.C.X b) (F.C.X a) (gxL P F n b a (by omega) x) := rfl

theorem sw_sw (n : ℕ) (x : GT (tensorRowAug P F).D n) : swG F P n (swG P F n x) = x := by
  funext i
  obtain ⟨⟨a, b⟩, h⟩ := i
  show gxL P F n a b h (swG F P n (swG P F n x)) = gxL P F n a b h x
  rw [swG_apply, swG_apply, map_zsmul, TensorProduct.comm_comm, smul_smul, mul_comm a b, npm,
    one_smul]

theorem sw_inj (n : ℕ) : Function.Injective (swG P F n) := by
  intro x y hxy
  have := congrArg (swG F P n) hxy
  rwa [sw_sw, sw_sw] at this

theorem sw_surj (n : ℕ) : Function.Surjective (swG P F n) := fun y =>
  ⟨swG F P n y, sw_sw F P n y⟩

theorem sw_comm (n : ℕ) (x : GT (tensorRowAug P F).D (n + 1)) :
    dG (tensorRowAug F P).D n (swG P F (n + 1) x) = swG P F n (dG (tensorRowAug P F).D n x) := by
  funext i
  obtain ⟨⟨a, b⟩, h⟩ := i
  show gxL F P n a b h (dG (tensorRowAug F P).D n (swG P F (n + 1) x)) =
    gxL F P n a b h (swG P F n (dG (tensorRowAug P F).D n x))
  rw [dGt, swG_apply, swG_apply, swG_apply, dGt]
  simp only [map_add, map_zsmul, LinearMap.rTensor_comm, LinearMap.lTensor_comm,
    smul_add, smul_smul]
  have e1 : (-1 : ℤ) ^ (b * (a + 1)) = (-1) ^ (b * a) * (-1) ^ b := by
    rw [mul_add, mul_one, pow_add]
  have e2 : (-1 : ℤ) ^ a * (-1) ^ ((b + 1) * a) = (-1) ^ (b * a) := by
    rw [add_mul, one_mul, pow_add, mul_left_comm, npm, mul_one]
  rw [e1, e2]
  exact add_comm _ _

noncomputable def swGc : ChainMap (TG (tensorRowAug P F).D) (TG (tensorRowAug F P).D) where
  f := swG P F
  comm n x := sw_comm P F n x

end T

theorem part3 (m : Ideal V) (hm : m * m = m) (P F : AugChainCx V)
    (h1 : ∀ q, IsAlmostAcyclic m (augTensorRight P (F.C.X q)))
    (h2 : ∀ p, IsAlmostAcyclic m (augTensorRight F (P.C.X p))) :
    ∃ (h : ∀ n x, totDiff (tensorRowAug P F).D n (totDiff (tensorRowAug P F).D (n + 1) x) = 0),
      let T : ChainCx V := { X := TotTerm (tensorRowAug P F).D, d := totDiff (tensorRowAug P F).D, d_comp_d := h }
      ∃ (φ₁ : ChainMap T (leftTensorCx P.M F.C))
        (φ₂ : ChainMap T (leftTensorCx F.M P.C)),
        IsAlmostQuasiIso m φ₁ ∧ IsAlmostQuasiIso m φ₂ := by
  have r1 : ∀ q, IsAlmostAcyclic m (rowAugCx (tensorRowAug P F) q) := fun q => h1 q
  have r2 : ∀ p, IsAlmostAcyclic m (rowAugCx (tensorRowAug F P) p) := fun p => h2 p
  refine ⟨totDiff_sq _, cmComp (toGc _) (phiG (tensorRowAug P F)),
    cmComp (cmComp (toGc _) (swGc P F)) (phiG (tensorRowAug F P)), ?_, ?_⟩
  · exact qi_comp m (toGc _) (phiG _) (toG_inj _) (toG_surj _) (qiG m hm _ r1) _
      (fun n x => rfl)
  · exact qi_comp m (cmComp (toGc _) (swGc P F)) (phiG _)
      (fun n => (sw_inj P F n).comp (toG_inj _ n)) (fun n => (sw_surj P F n).comp (toG_surj _ n))
      (qiG m hm _ r2) _ (fun n x => rfl)

end A

end P390869

open P390869 in
theorem OMA.solution : type_of% @OMA.S_mo_390869.main := by
  refine ⟨fun m hm => part1 m hm, fun m hm R hrow => part2 m hm R hrow,
    fun m hm P F h1 h2 => part3 m hm P F h1 h2⟩
