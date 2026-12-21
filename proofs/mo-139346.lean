import OMAStatements.S_mo_139346

namespace P139346
open OMA.S_mo_139346

section PA

theorem eMul {r : ℕ} (μ ν : Fin r → ℤ) :
    (expWt μ : WeightRing r) * expWt ν = expWt (μ + ν) := by
  simp only [expWt, AddMonoidAlgebra.single_mul_single, mul_one]

theorem eOne {r : ℕ} : (1 : WeightRing r) = expWt 0 := rfl

theorem eNe {r : ℕ} {ν : Fin r → ℤ} (h : ν ≠ 0) : (1 : WeightRing r) - expWt ν ≠ 0 := by
  rw [eOne, sub_ne_zero]
  intro h'
  unfold expWt at h'
  exact h ((AddMonoidAlgebra.single_left_inj one_ne_zero).1 h').symm

theorem canc {r : ℕ} {x y z : WeightRing r} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have h2 : x * (y - z) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hx)

theorem ext1 {r : ℕ} (F G : WeightRing r →+ WeightRing r) (h : ∀ μ, F (expWt μ) = G (expWt μ))
    (f : WeightRing r) : F f = G f := by
  have : F = G := by
    refine AddMonoidAlgebra.addMonoidHom_ext fun m z => ?_
    refine Int.induction_on z ?_ (fun n ih => ?_) (fun n ih => ?_)
    · rw [AddMonoidAlgebra.single_zero, map_zero, map_zero]
    · rw [AddMonoidAlgebra.single_add, map_add, map_add, ih,
        show F (AddMonoidAlgebra.single m 1) = G (AddMonoidAlgebra.single m 1) from h m]
    · rw [AddMonoidAlgebra.single_sub, map_sub, map_sub, ih,
        show F (AddMonoidAlgebra.single m 1) = G (AddMonoidAlgebra.single m 1) from h m]
  rw [this]

theorem rext {r : ℕ} (F G : WeightRing r →+* WeightRing r) (h : ∀ μ, F (expWt μ) = G (expWt μ))
    (f : WeightRing r) : F f = G f :=
  ext1 F.toAddMonoidHom G.toAddMonoidHom h f

theorem aM {r : ℕ} (α ν : Fin r → ℤ) :
    (expWt (-α) : WeightRing r) * expWt ν = expWt (ν - α) := by
  rw [eMul, neg_add_eq_sub]

theorem oS {r : ℕ} (α ν : Fin r → ℤ) :
    ((1 : WeightRing r) - expWt (-α)) * expWt ν = expWt ν - expWt (ν - α) := by
  rw [sub_mul, one_mul, aM]

theorem T1 {r : ℕ} (μ α : Fin r → ℤ) (n : ℕ) :
    ((1 : WeightRing r) - expWt (-α)) * ∑ k ∈ Finset.range n, expWt (μ - (k : ℤ) • α) =
      expWt μ - expWt (μ - (n : ℤ) • α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, oS, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
    abel

theorem T2 {r : ℕ} (μ α : Fin r → ℤ) (m : ℕ) :
    ((1 : WeightRing r) - expWt (-α)) * -∑ k ∈ Finset.range m, expWt (μ + ((k + 1 : ℕ) : ℤ) • α) =
      expWt μ - expWt (μ + (m : ℤ) • α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw : μ + ((m + 1 : ℕ) : ℤ) • α - α = μ + (m : ℤ) • α := by
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, add_sub_cancel_right]
    rw [Finset.sum_range_succ, neg_add, mul_add, ih, mul_neg, oS, hw]
    abel

variable (R : RootPairing)

theorem pZ (i : Fin R.r) : R.pair i 0 = 0 := by simpa using R.h_pair_smul i 0 0

theorem pN (i : Fin R.r) (u : Fin R.r → ℤ) : R.pair i (-u) = -R.pair i u := by
  have := R.h_pair_smul i (-1) u
  rwa [neg_one_smul, neg_one_mul] at this

theorem pS (i : Fin R.r) (u v : Fin R.r → ℤ) : R.pair i (u - v) = R.pair i u - R.pair i v := by
  rw [sub_eq_add_neg u v, R.h_pair_add, pN, ← sub_eq_add_neg]

theorem sE (i : Fin R.r) (μ : Fin R.r → ℤ) : reflOp R i (expWt μ) = expWt (reflWt R i μ) := by
  first
  | exact AddMonoidAlgebra.mapDomain_single (f := ⇑(reflAddHom R i)) (a := μ) (r := (1 : ℤ))
  | (simp only [reflOp, expWt, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]; rfl)
  | simp [reflOp, expWt, reflAddHom]

theorem dE (i : Fin R.r) (μ : Fin R.r → ℤ) : demazureOp R i (expWt μ) = demazureBasis R i μ := by
  first
  | (show Finsupp.lsum ℤ (fun μ => LinearMap.toSpanSingleton ℤ (WeightRing R.r)
      (demazureBasis R i μ)) (Finsupp.single μ 1) = _
     rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply_one])
  | simp [demazureOp, expWt, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply_one]

theorem K1 (i : Fin R.r) (μ : Fin R.r → ℤ) :
    (1 - expWt (-R.α i)) * demazureBasis R i μ =
      expWt μ - expWt (-R.α i) * expWt (reflWt R i μ) := by
  rw [aM]
  simp only [demazureBasis, reflWt]
  split_ifs with h1 h2
  · rw [T1]
    congr 2
    rw [Nat.cast_succ, Int.toNat_of_nonneg h1, add_smul, one_smul, sub_sub]
  · rw [mul_zero, h2, neg_one_smul, sub_neg_eq_add, add_sub_cancel_right, sub_self]
  · rw [T2]
    congr 2
    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ -R.pair i μ - 1 by omega), sub_smul, neg_smul, one_smul]
    abel

theorem F1 (i : Fin R.r) (f : WeightRing R.r) :
    (1 - expWt (-R.α i)) * demazureOp R i f = f - expWt (-R.α i) * reflOp R i f := by
  have h := ext1 ((AddMonoidHom.mulLeft (1 - expWt (-R.α i))).comp (demazureOp R i).toAddMonoidHom)
    (AddMonoidHom.id (WeightRing R.r) -
      (AddMonoidHom.mulLeft (expWt (-R.α i))).comp (reflOp R i).toAddMonoidHom)
    (fun μ => by
      show (1 - expWt (-R.α i)) * demazureOp R i (expWt μ) =
        expWt μ - expWt (-R.α i) * reflOp R i (expWt μ)
      rw [dE, sE, K1]) f
  first
  | exact h
  | simpa using h
  | (simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe, RingHom.coe_addMonoidHom] at h
     exact h)

theorem rr (i : Fin R.r) (μ : Fin R.r → ℤ) : reflWt R i (reflWt R i μ) = μ := by
  simp only [reflWt, pS, R.h_pair_smul, R.h_pair_self]
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem ss (i : Fin R.r) (f : WeightRing R.r) : reflOp R i (reflOp R i f) = f :=
  rext ((reflOp R i).comp (reflOp R i)) (RingHom.id _)
    (fun μ => by
      show reflOp R i (reflOp R i (expWt μ)) = expWt μ
      rw [sE, sE, rr]) f

theorem aNe (i : Fin R.r) : (1 : WeightRing R.r) - expWt (-R.α i) ≠ 0 :=
  eNe (neg_ne_zero.2 (R.h_α_ne i))

theorem F2 (i : Fin R.r) (f : WeightRing R.r) :
    reflOp R i (demazureOp R i f) = demazureOp R i f := by
  apply canc (aNe R i)
  have h := congrArg (reflOp R i) (F1 R i f)
  have hw : reflWt R i (-R.α i) = R.α i := by
    simp only [reflWt, pN, R.h_pair_self]
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [map_mul, map_sub, map_one, ss, sE, hw] at h
  have ha : expWt (-R.α i) * expWt (R.α i) = (1 : WeightRing R.r) := by
    rw [eMul, neg_add_cancel, eOne]
  rw [F1]
  linear_combination (-expWt (-R.α i)) * h + (f - reflOp R i (demazureOp R i f)) * ha

theorem F3 (i : Fin R.r) (f : WeightRing R.r) :
    demazureOp R i (demazureOp R i f) = demazureOp R i f := by
  apply canc (aNe R i)
  rw [F1 R i (demazureOp R i f), F2]
  ring

theorem F4 (i : Fin R.r) (f g : WeightRing R.r) :
    reflOp R i f = f → demazureOp R i (f * g) = f * demazureOp R i g := by
  intro hf
  apply canc (aNe R i)
  rw [F1 R i (f * g), map_mul, hf, show (1 - expWt (-R.α i)) * (f * demazureOp R i g) =
    f * ((1 - expWt (-R.α i)) * demazureOp R i g) by ring, F1 R i g]
  ring

theorem rw0 (i : Fin R.r) (u : Fin R.r → ℤ) (h : R.pair i u = 0) : reflWt R i u = u := by
  rw [reflWt, h, zero_smul, sub_zero]

theorem braid0 (i j : Fin R.r) (hij : R.pair j (R.α i) = 0) (hji : R.pair i (R.α j) = 0)
    (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
  have key : ∀ i j : Fin R.r, R.pair j (R.α i) = 0 → R.pair i (R.α j) = 0 →
      (1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * demazureOp R i (demazureOp R j f) =
        f - expWt (-R.α j) * reflOp R j f -
          expWt (-R.α i) * (reflOp R i f - expWt (-R.α j) * reflOp R i (reflOp R j f)) := by
    intro i j hij hji
    have h1 := F1 R i (demazureOp R j f)
    have h2 := F1 R j f
    have h3 := congrArg (reflOp R i) h2
    have hb : reflWt R i (-R.α j) = -R.α j := rw0 R i _ (by rw [pN, hji, neg_zero])
    simp only [map_mul, map_sub, map_one, sE, hb] at h3
    linear_combination (1 - expWt (-R.α j)) * h1 + h2 - expWt (-R.α i) * h3
  apply canc (mul_ne_zero (aNe R i) (aNe R j))
  have c : reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) :=
    rext ((reflOp R i).comp (reflOp R j)) ((reflOp R j).comp (reflOp R i)) (fun μ => by
      simp only [RingHom.comp_apply, sE]
      congr 1
      simp only [reflWt, pS, R.h_pair_smul, hij, hji, mul_zero, sub_zero]
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring) f
  linear_combination key i j hij hji - key j i hji hij +
    (expWt (-R.α i) * expWt (-R.α j)) * c

theorem weyl (i j : Fin R.r) (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1)
    (f : WeightRing R.r) :
    ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
      demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
  have w1 : reflWt R i (-R.α j) = -R.α i - R.α j := by
    simp only [reflWt, pN, hji]
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have w2 : reflWt R j (-R.α i) = -R.α i - R.α j := by
    simp only [reflWt, pN, hij]
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have w3 : reflWt R i (-R.α i - R.α j) = -R.α j := by
    simp only [reflWt, pS, pN, R.h_pair_self, hji]
    funext x
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Ec : expWt (-R.α i - R.α j) = expWt (-R.α i) * (expWt (-R.α j) : WeightRing R.r) := by
    rw [eMul, sub_eq_add_neg]
  have E1 := F1 R i (demazureOp R j (demazureOp R i f))
  have E2 := F1 R j (demazureOp R i f)
  have E3 := congrArg (reflOp R i) E2
  simp only [map_mul, map_sub, map_one, sE, w1, F2] at E3
  have E4 := F1 R i f
  have E5 := congrArg (reflOp R j) E4
  simp only [map_mul, map_sub, map_one, sE, w2] at E5
  have E6 := congrArg (reflOp R i) E5
  simp only [map_mul, map_sub, map_one, sE, w3] at E6
  simp only [weylSumA2]
  linear_combination (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j)) * E1 +
    (1 - expWt (-R.α i - R.α j)) * E2 - expWt (-R.α i) * (1 - expWt (-R.α j)) * E3 + E4 -
    expWt (-R.α j) * E5 + expWt (-R.α i) * expWt (-R.α i - R.α j) * E6 +
    (expWt (-R.α i) * reflOp R i (reflOp R j f) + expWt (-R.α j) * reflOp R j (reflOp R i f) -
        demazureOp R i f - expWt (-R.α i) * expWt (-R.α j) *
        reflOp R i (reflOp R j (reflOp R i f))) * Ec

theorem braidA2 (i j : Fin R.r) (hij : R.pair j (R.α i) = -1) (hji : R.pair i (R.α j) = -1)
    (f : WeightRing R.r) :
    demazureOp R i (demazureOp R j (demazureOp R i f)) =
      demazureOp R j (demazureOp R i (demazureOp R j f)) := by
  have hne : -R.α i - R.α j ≠ 0 := by
    intro h
    have := congrArg (R.pair i) h
    rw [pS, pN, R.h_pair_self, hji, pZ] at this
    omega
  apply canc (mul_ne_zero (mul_ne_zero (aNe R i) (aNe R j)) (eNe hne))
  have hc : expWt (-R.α j - R.α i) = (expWt (-R.α i - R.α j) : WeightRing R.r) := by
    congr 1; abel
  have h1 := weyl R i j hij hji f
  have h2 := weyl R j i hji hij f
  rw [hc] at h2
  simp only [weylSumA2] at h1 h2
  have br : reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) :=
    rext ((reflOp R i).comp ((reflOp R j).comp (reflOp R i)))
      ((reflOp R j).comp ((reflOp R i).comp (reflOp R j))) (fun μ => by
        simp only [RingHom.comp_apply, sE]
        congr 1
        simp only [reflWt, pS, R.h_pair_smul, R.h_pair_self, hij, hji]
        funext x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring) f
  linear_combination h1 - h2 - (expWt (-R.α i) * expWt (-R.α i) * expWt (-R.α j) *
    expWt (-R.α j)) * br

end PA

section PB

variable {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) (i : Fin R.r)

theorem iA (g : B → Option B) (m k : ℕ) (x : B) :
    iterOpt g (m + k) x = (iterOpt g m x).bind (iterOpt g k) := by
  induction m generalizing x with
  | zero => simp [iterOpt]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 k]
    simp only [iterOpt]
    cases g x with
    | none => rfl
    | some y => exact ih y

theorem iS (g : B → Option B) (k : ℕ) (x : B) :
    iterOpt g (k + 1) x = (iterOpt g k x).bind g := by
  rw [iA g k 1 x]
  cases iterOpt g k x with
  | none => rfl
  | some y =>
    show (g y).bind some = g y
    cases g y <;> rfl

theorem pE : ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y →
    C.eps i y = C.eps i x + k ∧ C.phi i x = C.phi i y + k := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [iterOpt, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro x y h
    cases hx : C.f i x with
    | none => simp [iterOpt, hx] at h
    | some x1 =>
      simp only [iterOpt, hx, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := ih x1 y h
      have := C.h_eps_f i x x1 hx
      have := C.h_phi_f i x x1 hx
      omega

theorem pW : ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y →
    C.wt y = C.wt x - (k : ℤ) • R.α i := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [iterOpt, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    intro x y h
    cases hx : C.f i x with
    | none => simp [iterOpt, hx] at h
    | some x1 =>
      simp only [iterOpt, hx, Option.bind_some] at h
      rw [ih x1 y h, C.h_wt_f i x x1 hx, Nat.cast_succ, add_smul, one_smul]
      abel

theorem pI : ∀ (k : ℕ) (x y : B), iterOpt (C.f i) k x = some y → iterOpt (C.e i) k y = some x := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simp only [iterOpt, Option.some.injEq] at h
    subst h
    rfl
  | succ k ih =>
    intro x y h
    cases hx : C.f i x with
    | none => simp [iterOpt, hx] at h
    | some x1 =>
      simp only [iterOpt, hx, Option.bind_some] at h
      rw [iS, ih x1 y h]
      exact (C.h_ef i x1 x).2 hx

theorem hS {k : ℕ} {h b : B} (h0 : C.eps i h = 0) (hk : iterOpt (C.f i) k h = some b) :
    stringHead C i b = h := by
  have e1 := (pE C i k h b hk).1
  unfold stringHead
  rw [e1, h0, Nat.zero_add, pI C i k h b hk, Option.getD_some]

theorem L1 {b b' : B} (h : C.e i b = some b') : C.eps i b = C.eps i b' + 1 :=
  C.h_eps_f i b' b ((C.h_ef i b b').1 h)

theorem exH : ∀ (n : ℕ) (b : B), C.eps i b = n → ∃ h, C.eps i h = 0 ∧ iterOpt (C.f i) n h = some b := by
  intro n
  induction n with
  | zero => intro b hb; exact ⟨b, hb, rfl⟩
  | succ n ih =>
    intro b hb
    cases he : C.e i b with
    | none =>
      have := (C.h_eps_zero i b).1 he
      omega
    | some b' =>
      obtain ⟨h, h0, hk⟩ := ih b' (by have := L1 C i he; omega)
      refine ⟨h, h0, ?_⟩
      rw [iS, hk]
      exact (C.h_ef i b b').1 he

theorem hP (b : B) : C.eps i (stringHead C i b) = 0 ∧
    iterOpt (C.f i) (C.eps i b) (stringHead C i b) = some b := by
  obtain ⟨h, h0, hk⟩ := exH C i _ b rfl
  rw [hS C i h0 hk]
  exact ⟨h0, hk⟩

theorem hF {b b' : B} (hb : C.f i b = some b') : stringHead C i b' = stringHead C i b := by
  obtain ⟨h0, hk⟩ := hP C i b
  apply hS C i h0 (k := C.eps i b + 1)
  rw [iS, hk]
  exact hb

theorem hFk : ∀ (k : ℕ) (b y : B), iterOpt (C.f i) k b = some y →
    stringHead C i y = stringHead C i b := by
  intro k
  induction k with
  | zero =>
    intro b y h
    simp only [iterOpt, Option.some.injEq] at h
    subst h
    rfl
  | succ k ih =>
    intro b y h
    cases hx : C.f i b with
    | none => simp [iterOpt, hx] at h
    | some b1 =>
      simp only [iterOpt, hx, Option.bind_some] at h
      rw [ih b1 y h, hF C i hx]

theorem hE0 {b : B} (h0 : C.eps i b = 0) : stringHead C i b = b :=
  hS C i (k := 0) h0 rfl

theorem hEe {b b' : B} (h : C.e i b = some b') : stringHead C i b = stringHead C i b' :=
  hF C i ((C.h_ef i b b').1 h)

theorem ex2 : ∀ (k : ℕ) (x : B), k ≤ C.phi i x → ∃ y, iterOpt (C.f i) k x = some y := by
  intro k
  induction k with
  | zero => intro x _; exact ⟨x, rfl⟩
  | succ k ih =>
    intro x hk
    cases hx : C.f i x with
    | none =>
      have := (C.h_phi_zero i x).1 hx
      omega
    | some x1 =>
      have := C.h_phi_f i x x1 hx
      obtain ⟨y, hy⟩ := ih x1 (by omega)
      refine ⟨y, ?_⟩
      simp only [iterOpt, hx, Option.bind_some]
      exact hy

variable [Fintype B] [DecidableEq B]

theorem memS {x b : B} : x ∈ iString C i b ↔ stringHead C i x = stringHead C i b := by
  simp [iString]

theorem cS {h : B} (h0 : C.eps i h = 0) :
    ∑ y ∈ iString C i h, expWt (C.wt y) = demazureBasis R i (C.wt h) := by
  have hp : R.pair i (C.wt h) = C.phi i h := by
    have := C.h_pair i h
    rw [h0] at this
    omega
  have hh : stringHead C i h = h := hE0 C i h0
  have hB : demazureBasis R i (C.wt h) =
      ∑ k ∈ Finset.range (C.phi i h + 1), expWt (C.wt h - (k : ℤ) • R.α i) := by
    simp [demazureBasis, hp]
  rw [hB]
  apply Finset.sum_nbij' (fun y => C.eps i y) (fun k => (iterOpt (C.f i) k h).getD h)
  · intro y hy
    rw [memS, hh] at hy
    have h2 := (hP C i y).2
    rw [hy] at h2
    have := pE C i _ _ _ h2
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := ex2 C i k h (by omega)
    rw [memS, hh, hy, Option.getD_some]
    exact hS C i h0 hy
  · intro y hy
    rw [memS, hh] at hy
    have h2 := (hP C i y).2
    rw [hy] at h2
    rw [h2, Option.getD_some]
  · intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨y, hy⟩ := ex2 C i k h (by omega)
    rw [hy, Option.getD_some, (pE C i _ _ _ hy).1, h0, Nat.zero_add]
  · intro y hy
    rw [memS, hh] at hy
    have h2 := (hP C i y).2
    rw [hy] at h2
    rw [pW C i _ _ _ h2]

theorem memD {S : Finset B} {y : B} :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k : ℕ, iterOpt (C.f i) k x = some y := by
  simp only [demazureSub, Finset.mem_filter, Finset.mem_univ, true_and]

theorem DSmem {S : Finset B} (hS : HasStringProp C i S) (y : B) :
    y ∈ demazureSub C i S ↔ ∃ x ∈ S, stringHead C i x = stringHead C i y := by
  rw [memD]
  constructor
  · rintro ⟨x, hx, k, hk⟩
    exact ⟨x, hx, (hFk C i k x y hk).symm⟩
  · rintro ⟨x, hx, hxy⟩
    have hm : x ∈ S ∩ iString C i y := Finset.mem_inter.2 ⟨hx, (memS C i).2 hxy⟩
    rcases hS y with h | h | h
    · rw [h] at hm
      simp at hm
    · rw [h, Finset.mem_singleton] at hm
      refine ⟨x, hx, C.eps i y, ?_⟩
      rw [hm]
      exact (hP C i y).2
    · have hy : y ∈ S ∩ iString C i y := by
        rw [h]
        exact (memS C i).2 rfl
      exact ⟨y, (Finset.mem_inter.1 hy).1, 0, rfl⟩

theorem Dsub (S : Finset B) : S ⊆ demazureSub C i S := fun x hx =>
  (memD C i).2 ⟨x, hx, 0, rfl⟩

theorem Didem (S : Finset B) : demazureSub C i (demazureSub C i S) = demazureSub C i S := by
  refine Finset.Subset.antisymm (fun y hy => ?_) (Dsub C i _)
  obtain ⟨x', hx', k, hk⟩ := (memD C i).1 hy
  obtain ⟨x, hx, m, hm⟩ := (memD C i).1 hx'
  refine (memD C i).2 ⟨x, hx, m + k, ?_⟩
  rw [iA, hm]
  exact hk

theorem DW {S : Finset B} (hS : HasStringProp C i S) {b : B}
    (hx : ∃ x ∈ S, stringHead C i x = stringHead C i b) :
    demazureSub C i S ∩ iString C i b = iString C i b := by
  apply Finset.inter_eq_right.2
  intro y hy
  rw [memS] at hy
  rw [DSmem C i hS]
  obtain ⟨x, hx, e⟩ := hx
  exact ⟨x, hx, e.trans hy.symm⟩

theorem DE {S : Finset B} (hS : HasStringProp C i S) {b : B}
    (hx : ¬ ∃ x ∈ S, stringHead C i x = stringHead C i b) :
    demazureSub C i S ∩ iString C i b = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  rw [Finset.mem_inter, DSmem C i hS, memS] at hy
  obtain ⟨⟨x, hx1, e⟩, hy2⟩ := hy
  exact hx ⟨x, hx1, e.trans hy2⟩

theorem Dstr {S : Finset B} (hS : HasStringProp C i S) (b : B) :
    demazureSub C i S ∩ iString C i b = ∅ ∨
      demazureSub C i S ∩ iString C i b = iString C i b := by
  by_cases hx : ∃ x ∈ S, stringHead C i x = stringHead C i b
  · exact Or.inr (DW C i hS hx)
  · exact Or.inl (DE C i hS hx)

theorem Dchar {S : Finset B} (hS : HasStringProp C i S) :
    crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
  unfold crystalChar
  rw [← Finset.sum_fiberwise_of_maps_to (s := demazureSub C i S) (t := Finset.univ)
      (g := stringHead C i) (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := stringHead C i) (fun _ _ => Finset.mem_univ _), map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : C.eps i h = 0
  · have hh := hE0 C i h0
    have fS : ∀ T : Finset B, T.filter (fun y => stringHead C i y = h) = T ∩ iString C i h :=
      fun T => by
        ext y
        rw [Finset.mem_filter, Finset.mem_inter, memS, hh]
    rw [fS, fS]
    have hmS : h ∈ iString C i h := (memS C i).2 rfl
    rcases hS h with H | H | H
    · have hn : ¬ ∃ x ∈ S, stringHead C i x = stringHead C i h := by
        rintro ⟨x, hx, e⟩
        have : x ∈ S ∩ iString C i h := Finset.mem_inter.2 ⟨hx, (memS C i).2 e⟩
        rw [H] at this
        simp at this
      rw [DE C i hS hn, H, Finset.sum_empty, map_zero]
    · have hm : h ∈ S := by
        have : stringHead C i h ∈ S ∩ iString C i h := by
          rw [H]
          exact Finset.mem_singleton_self _
        rw [hh] at this
        exact (Finset.mem_inter.1 this).1
      rw [DW C i hS ⟨h, hm, rfl⟩, H, hh, Finset.sum_singleton, dE, cS C i h0]
    · have hm : h ∈ S := by
        have : h ∈ S ∩ iString C i h := by
          rw [H]
          exact hmS
        exact (Finset.mem_inter.1 this).1
      rw [DW C i hS ⟨h, hm, rfl⟩, H, cS C i h0, ← dE, F3]
  · have em : ∀ T : Finset B, T.filter (fun y => stringHead C i y = h) = ∅ := fun T =>
      Finset.filter_false_of_mem fun y _ hy => h0 (by
        rw [← (show stringHead C i y = h from hy)]
        exact (hP C i y).1)
    simp only [em, Finset.sum_empty, map_zero]

theorem hwS {u : B} (hu : ∀ i, C.e i u = none) : HasStringProp C i {u} := by
  intro b
  have hh : stringHead C i u = u := hE0 C i ((C.h_eps_zero i u).1 (hu i))
  by_cases hb : stringHead C i u = stringHead C i b
  · right; left
    rw [Finset.singleton_inter_of_mem ((memS C i).2 hb), ← hb, hh]
  · left
    exact Finset.singleton_inter_of_notMem (fun h => hb ((memS C i).1 h))

theorem chain (w : List (Fin R.r)) : ∀ S : Finset B, StringChain C w S →
    S ⊆ iterDemazureSub C w S ∧
      crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
  induction w with
  | nil => intro S _; exact ⟨Finset.Subset.refl _, rfl⟩
  | cons i ws ih =>
    intro S hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨a1, a2⟩ := ih _ h2
    refine ⟨(Dsub C i S).trans a1, ?_⟩
    show crystalChar C (iterDemazureSub C ws (demazureSub C i S)) =
      iterDemazureOp R ws (demazureOp R i (crystalChar C S))
    rw [a2, Dchar C i h1]

theorem spC {S : Finset B} (H : ∀ b, (∀ s ∈ S, stringHead C i s ≠ stringHead C i b) ∨
    (∀ s, s ∈ S ∧ stringHead C i s = stringHead C i b ↔ s = stringHead C i b) ∨
    (∀ s, stringHead C i s = stringHead C i b → s ∈ S)) : HasStringProp C i S := by
  intro b
  rcases H b with H | H | H
  · left
    apply Finset.eq_empty_of_forall_notMem
    intro s hs
    rw [Finset.mem_inter, memS] at hs
    exact H s hs.1 hs.2
  · right; left
    ext s
    rw [Finset.mem_inter, memS, Finset.mem_singleton]
    exact H s
  · right; right
    ext s
    rw [Finset.mem_inter, memS]
    exact ⟨fun h => h.2, fun h => ⟨H s h, h⟩⟩

end PB

section PC

theorem sl2a : ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) := by
  first
  | (unfold HasStringProp; decide)
  | (intro H
     have hh : stringHead sl2Crystal2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
     have m1 : (⟨1, by decide⟩ : Fin 3) ∈ ({⟨1, by decide⟩} : Finset (Fin 3)) ∩
         iString sl2Crystal2 ⟨0, by decide⟩ ⟨1, by decide⟩ :=
       Finset.mem_inter.2 ⟨Finset.mem_singleton_self _, (memS _ _).2 rfl⟩
     have m0 : (⟨0, by decide⟩ : Fin 3) ∈ iString sl2Crystal2 ⟨0, by decide⟩ ⟨1, by decide⟩ :=
       (memS _ _).2 (by rw [hh]; decide)
     rcases H ⟨1, by decide⟩ with h | h | h
     · rw [h] at m1; simp at m1
     · rw [h, hh, Finset.mem_singleton] at m1; exact absurd m1 (by decide)
     · rw [← h, Finset.mem_inter, Finset.mem_singleton] at m0; exact absurd m0.1 (by decide))

theorem sl2b : crystalChar sl2Crystal2
      (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
    demazureOp sl2RootPairing ⟨0, by decide⟩
      (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
  have hD : demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext y
    rw [memD]
    simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : y.val = 1 + k := (pE sl2Crystal2 _ k _ y hk).1
      rcases y with ⟨_ | _ | _ | n, hy⟩
      · have : (0 : ℕ) = 1 + k := h1
        omega
      · left; rfl
      · right; rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hD]
  unfold crystalChar
  rw [Finset.sum_pair (show (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ by decide),
    Finset.sum_singleton, dE]
  have hp : sl2RootPairing.pair ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) = 0 := by
    first | rfl | decide | simp [sl2RootPairing, sl2Crystal2]
  have hB : demazureBasis sl2RootPairing ⟨0, by decide⟩ (sl2Crystal2.wt ⟨1, by decide⟩) =
      expWt (sl2Crystal2.wt ⟨1, by decide⟩) := by
    simp only [demazureBasis, hp]
    simp
  rw [hB]
  intro heq
  have h2 : (expWt (sl2Crystal2.wt ⟨2, by decide⟩) : WeightRing sl2RootPairing.r) = 0 := by
    linear_combination heq
  unfold expWt at h2
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 h2)

end PC

section PD

variable {a b : ℕ}

theorem tb (t : SL3Tab a b) : t.1.1 + t.1.2.1 ≤ a + t.1.2.2 ∧ t.1.2.1 ≤ a ∧ t.1.2.2 ≤ b := by
  have := t.2
  simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at this
  omega

def mk3 (x y z : ℕ) (h : x + y ≤ a + z ∧ y ≤ a ∧ z ≤ b) : SL3Tab a b :=
  ⟨(x, y, z), by
    simp only [sl3TabSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega⟩

theorem E0s {t t' : SL3Tab a b} (h : (sl3Crystal a b).e a2i0 t = some t') :
    t'.1.2.1 = t.1.2.1 ∧ t'.1.2.2 = t.1.2.2 := by
  change sl3E0 a b t = some t' at h
  unfold sl3E0 at h
  by_cases h1 : 0 < t.1.1
  · rw [dif_pos h1] at h
    cases h
    exact ⟨rfl, rfl⟩
  · rw [dif_neg h1] at h
    cases h

theorem E1s {t t' : SL3Tab a b} (h : (sl3Crystal a b).e a2i1 t = some t') :
    t'.1.1 + t'.1.2.1 = t.1.1 + t.1.2.1 ∧ min t'.1.1 t'.1.2.2 = min t.1.1 t.1.2.2 := by
  change sl3E1 a b t = some t' at h
  unfold sl3E1 at h
  by_cases h1 : t.1.1 < t.1.2.2
  · rw [dif_pos h1] at h
    cases h
    constructor <;> (try simp only) <;> omega
  · rw [dif_neg h1] at h
    by_cases h2 : 0 < t.1.2.1
    · rw [dif_pos h2] at h
      cases h
      constructor <;> (try simp only) <;> omega
    · rw [dif_neg h2] at h
      cases h

theorem h0f : ∀ (n : ℕ) (t : SL3Tab a b), (sl3Crystal a b).eps a2i0 t = n →
    (stringHead (sl3Crystal a b) a2i0 t).1 = (0, t.1.2.1, t.1.2.2) := by
  intro n
  induction n with
  | zero =>
    intro t hn
    rw [hE0 _ _ hn]
    have : t.1.1 = 0 := hn
    exact Prod.ext this rfl
  | succ n ih =>
    intro t hn
    cases he : (sl3Crystal a b).e a2i0 t with
    | none =>
      have := ((sl3Crystal a b).h_eps_zero a2i0 t).1 he
      omega
    | some t' =>
      have e1 := L1 _ _ he
      rw [hEe _ _ he, ih t' (by omega)]
      obtain ⟨s1, s2⟩ := E0s he
      rw [s1, s2]

theorem h1f : ∀ (n : ℕ) (t : SL3Tab a b), (sl3Crystal a b).eps a2i1 t = n →
    (stringHead (sl3Crystal a b) a2i1 t).1 = (t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2) := by
  intro n
  induction n with
  | zero =>
    intro t hn
    rw [hE0 _ _ hn]
    have : t.1.2.1 + (t.1.2.2 - t.1.1) = 0 := hn
    exact Prod.ext (show t.1.1 = t.1.1 + t.1.2.1 by omega)
      (Prod.ext (show t.1.2.1 = 0 by omega) (show t.1.2.2 = min t.1.1 t.1.2.2 by omega))
  | succ n ih =>
    intro t hn
    cases he : (sl3Crystal a b).e a2i1 t with
    | none =>
      have := ((sl3Crystal a b).h_eps_zero a2i1 t).1 he
      omega
    | some t' =>
      have e1 := L1 _ _ he
      rw [hEe _ _ he, ih t' (by omega)]
      obtain ⟨s1, s2⟩ := E1s he
      rw [s1, s2]

theorem s0 (s t : SL3Tab a b) :
    stringHead (sl3Crystal a b) a2i0 s = stringHead (sl3Crystal a b) a2i0 t ↔
      s.1.2.1 = t.1.2.1 ∧ s.1.2.2 = t.1.2.2 := by
  rw [Subtype.ext_iff, h0f _ s rfl, h0f _ t rfl]
  simp only [Prod.mk.injEq, true_and]

theorem s1 (s t : SL3Tab a b) :
    stringHead (sl3Crystal a b) a2i1 s = stringHead (sl3Crystal a b) a2i1 t ↔
      s.1.1 + s.1.2.1 = t.1.1 + t.1.2.1 ∧ min s.1.1 s.1.2.2 = min t.1.1 t.1.2.2 := by
  rw [Subtype.ext_iff, h1f _ s rfl, h1f _ t rfl]
  simp only [Prod.mk.injEq, true_and]

theorem sp0 {S : Finset (SL3Tab a b)} (H : ∀ t : SL3Tab a b,
    (∀ s ∈ S, ¬ (s.1.2.1 = t.1.2.1 ∧ s.1.2.2 = t.1.2.2)) ∨
    (∀ s, s ∈ S ∧ (s.1.2.1 = t.1.2.1 ∧ s.1.2.2 = t.1.2.2) ↔ s.1 = (0, t.1.2.1, t.1.2.2)) ∨
    (∀ s : SL3Tab a b, s.1.2.1 = t.1.2.1 ∧ s.1.2.2 = t.1.2.2 → s ∈ S)) :
    HasStringProp (sl3Crystal a b) a2i0 S := by
  apply spC
  intro t
  rcases H t with h | h | h
  · left
    intro s hs e
    exact h s hs ((s0 s t).1 e)
  · right; left
    intro s
    rw [s0, Subtype.ext_iff, h0f _ t rfl]
    exact h s
  · right; right
    intro s e
    exact h s ((s0 s t).1 e)

theorem sp1 {S : Finset (SL3Tab a b)} (H : ∀ t : SL3Tab a b,
    (∀ s ∈ S, ¬ (s.1.1 + s.1.2.1 = t.1.1 + t.1.2.1 ∧ min s.1.1 s.1.2.2 = min t.1.1 t.1.2.2)) ∨
    (∀ s, s ∈ S ∧ (s.1.1 + s.1.2.1 = t.1.1 + t.1.2.1 ∧ min s.1.1 s.1.2.2 = min t.1.1 t.1.2.2) ↔
      s.1 = (t.1.1 + t.1.2.1, 0, min t.1.1 t.1.2.2)) ∨
    (∀ s : SL3Tab a b, s.1.1 + s.1.2.1 = t.1.1 + t.1.2.1 ∧ min s.1.1 s.1.2.2 = min t.1.1 t.1.2.2 →
      s ∈ S)) :
    HasStringProp (sl3Crystal a b) a2i1 S := by
  apply spC
  intro t
  rcases H t with h | h | h
  · left
    intro s hs e
    exact h s hs ((s1 s t).1 e)
  · right; left
    intro s
    rw [s1, Subtype.ext_iff, h1f _ t rfl]
    exact h s
  · right; right
    intro s e
    exact h s ((s1 s t).1 e)

variable (a b) in
def A0 : Finset (SL3Tab a b) := Finset.univ.filter (fun t => t.1.2.1 = 0 ∧ t.1.2.2 = 0)
variable (a b) in
def A1 : Finset (SL3Tab a b) := Finset.univ.filter (fun t => t.1.1 = 0 ∧ t.1.2.1 = 0)
variable (a b) in
def A10 : Finset (SL3Tab a b) := Finset.univ.filter (fun t => t.1.2.2 = 0 ∨ t.1.1 = 0)
variable (a b) in
def A01 : Finset (SL3Tab a b) := Finset.univ.filter (fun t => t.1.2.1 = 0)

theorem mA0 {s : SL3Tab a b} : s ∈ A0 a b ↔ s.1.2.1 = 0 ∧ s.1.2.2 = 0 := by simp [A0]
theorem mA1 {s : SL3Tab a b} : s ∈ A1 a b ↔ s.1.1 = 0 ∧ s.1.2.1 = 0 := by simp [A1]
theorem mA10 {s : SL3Tab a b} : s ∈ A10 a b ↔ s.1.2.2 = 0 ∨ s.1.1 = 0 := by simp [A10]
theorem mA01 {s : SL3Tab a b} : s ∈ A01 a b ↔ s.1.2.1 = 0 := by simp [A01]
theorem mU {s : SL3Tab a b} : s ∈ ({sl3High a b} : Finset (SL3Tab a b)) ↔
    s.1.1 = 0 ∧ s.1.2.1 = 0 ∧ s.1.2.2 = 0 := by
  rw [Finset.mem_singleton, Subtype.ext_iff]
  obtain ⟨⟨x, y, z⟩, _⟩ := s
  simp [sl3High]

theorem hiU : ∀ i, (sl3Crystal a b).e i (sl3High a b) = none := by
  intro i
  rcases i with ⟨_ | _ | n, h⟩
  · rfl
  · rfl
  · exfalso; change n + 1 + 1 < 2 at h; omega

theorem fin2 (i : Fin a2RootPairing.r) : i = a2i0 ∨ i = a2i1 := by
  rcases i with ⟨_ | _ | n, h⟩
  · left; rfl
  · right; rfl
  · exfalso; change n + 1 + 1 < 2 at h; omega

theorem spU (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i {sl3High a b} := hwS _ i hiU

theorem spA0 : HasStringProp (sl3Crystal a b) a2i0 (A0 a b) ∧
    HasStringProp (sl3Crystal a b) a2i1 (A0 a b) := by
  constructor
  · apply sp0; intro t
    by_cases c : t.1.2.1 = 0 ∧ t.1.2.2 = 0
    · right; right; intro s e; rw [mA0]; omega
    · left; intro s hs e; rw [mA0] at hs; omega
  · apply sp1; intro t
    by_cases c : min t.1.1 t.1.2.2 = 0
    · right; left; intro s; rw [mA0]
      obtain ⟨⟨x, y, z⟩, _⟩ := s
      simp only [Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · left; intro s hs e; rw [mA0] at hs; omega

theorem spA1 : HasStringProp (sl3Crystal a b) a2i0 (A1 a b) ∧
    HasStringProp (sl3Crystal a b) a2i1 (A1 a b) := by
  constructor
  · apply sp0; intro t
    by_cases c : t.1.2.1 = 0
    · right; left; intro s; rw [mA1]
      obtain ⟨⟨x, y, z⟩, _⟩ := s
      simp only [Prod.mk.injEq]
      constructor <;> intro h <;> omega
    · left; intro s hs e; rw [mA1] at hs; omega
  · apply sp1; intro t
    by_cases c : t.1.1 + t.1.2.1 = 0
    · right; right; intro s e; rw [mA1]; omega
    · left; intro s hs e; rw [mA1] at hs; omega

theorem spA10 : HasStringProp (sl3Crystal a b) a2i0 (A10 a b) ∧
    HasStringProp (sl3Crystal a b) a2i1 (A10 a b) := by
  constructor
  · apply sp0; intro t
    by_cases c : t.1.2.2 = 0
    · right; right; intro s e; rw [mA10]; omega
    · right; left; intro s; rw [mA10]
      obtain ⟨⟨x, y, z⟩, _⟩ := s
      simp only [Prod.mk.injEq]
      constructor <;> intro h <;> omega
  · apply sp1; intro t
    by_cases c : min t.1.1 t.1.2.2 = 0
    · right; right; intro s e; rw [mA10]; omega
    · left; intro s hs e; rw [mA10] at hs; omega

theorem spA01 : HasStringProp (sl3Crystal a b) a2i0 (A01 a b) ∧
    HasStringProp (sl3Crystal a b) a2i1 (A01 a b) := by
  constructor
  · apply sp0; intro t
    by_cases c : t.1.2.1 = 0
    · right; right; intro s e; rw [mA01]; omega
    · left; intro s hs e; rw [mA01] at hs; omega
  · apply sp1; intro t
    by_cases c : t.1.1 + t.1.2.1 = min t.1.1 t.1.2.2
    · right; right; intro s e; rw [mA01]; omega
    · right; left; intro s; rw [mA01]
      obtain ⟨⟨x, y, z⟩, _⟩ := s
      simp only [Prod.mk.injEq]
      constructor <;> intro h <;> omega

theorem spUn (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i (Finset.univ : Finset (SL3Tab a b)) :=
  spC _ i fun _ => Or.inr (Or.inr fun s _ => Finset.mem_univ s)

theorem tU0 : demazureSub (sl3Crystal a b) a2i0 {sl3High a b} = A0 a b := by
  ext y
  rw [DSmem _ _ (spU a2i0), mA0]
  constructor
  · rintro ⟨s, hs, e⟩
    rw [s0] at e
    rw [mU] at hs
    omega
  · intro h
    refine ⟨sl3High a b, Finset.mem_singleton_self _, ?_⟩
    rw [s0]
    exact ⟨h.1.symm, h.2.symm⟩

theorem tU1 : demazureSub (sl3Crystal a b) a2i1 {sl3High a b} = A1 a b := by
  ext y
  rw [DSmem _ _ (spU a2i1), mA1]
  constructor
  · rintro ⟨s, hs, e⟩
    rw [s1] at e
    rw [mU] at hs
    omega
  · intro h
    refine ⟨sl3High a b, Finset.mem_singleton_self _, ?_⟩
    rw [s1]
    show 0 + 0 = y.1.1 + y.1.2.1 ∧ min 0 0 = min y.1.1 y.1.2.2
    omega

theorem tA0 : demazureSub (sl3Crystal a b) a2i1 (A0 a b) = A10 a b := by
  ext y
  rw [DSmem _ _ spA0.2, mA10]
  constructor
  · rintro ⟨s, hs, e⟩
    rw [s1] at e
    rw [mA0] at hs
    omega
  · intro h
    have hy := tb y
    refine ⟨mk3 (y.1.1 + y.1.2.1) 0 0 (by omega), mA0.2 ⟨rfl, rfl⟩, ?_⟩
    rw [s1]
    show y.1.1 + y.1.2.1 + 0 = y.1.1 + y.1.2.1 ∧ min (y.1.1 + y.1.2.1) 0 = min y.1.1 y.1.2.2
    omega

theorem tA1 : demazureSub (sl3Crystal a b) a2i0 (A1 a b) = A01 a b := by
  ext y
  rw [DSmem _ _ spA1.1, mA01]
  constructor
  · rintro ⟨s, hs, e⟩
    rw [s0] at e
    rw [mA1] at hs
    omega
  · intro h
    have hy := tb y
    refine ⟨mk3 0 0 y.1.2.2 (by omega), mA1.2 ⟨rfl, rfl⟩, ?_⟩
    rw [s0]
    exact ⟨h.symm, rfl⟩

theorem tA10 : demazureSub (sl3Crystal a b) a2i0 (A10 a b) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro y
  rw [DSmem _ _ spA10.1]
  have hy := tb y
  refine ⟨mk3 0 y.1.2.1 y.1.2.2 (by omega), mA10.2 (Or.inr rfl), ?_⟩
  rw [s0]
  exact ⟨rfl, rfl⟩

theorem tA01 : demazureSub (sl3Crystal a b) a2i1 (A01 a b) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro y
  rw [DSmem _ _ spA01.2]
  have hy := tb y
  refine ⟨mk3 (y.1.1 + y.1.2.1) 0 (min y.1.1 y.1.2.2) (by omega), mA01.2 rfl, ?_⟩
  rw [s1]
  show y.1.1 + y.1.2.1 + 0 = y.1.1 + y.1.2.1 ∧
    min (y.1.1 + y.1.2.1) (min y.1.1 y.1.2.2) = min y.1.1 y.1.2.2
  omega

theorem tUn (i : Fin a2RootPairing.r) :
    demazureSub (sl3Crystal a b) i (Finset.univ : Finset (SL3Tab a b)) = Finset.univ :=
  Finset.univ_subset_iff.1 (Dsub _ i _)

def Six (T : Finset (SL3Tab a b)) : Prop :=
  T = {sl3High a b} ∨ T = A0 a b ∨ T = A1 a b ∨ T = A10 a b ∨ T = A01 a b ∨ T = Finset.univ

theorem sixSP {T : Finset (SL3Tab a b)} (hT : Six T) (i : Fin a2RootPairing.r) :
    HasStringProp (sl3Crystal a b) i T := by
  rcases fin2 i with rfl | rfl <;>
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · exact spU _
  · exact spA0.1
  · exact spA1.1
  · exact spA10.1
  · exact spA01.1
  · exact spUn _
  · exact spU _
  · exact spA0.2
  · exact spA1.2
  · exact spA10.2
  · exact spA01.2
  · exact spUn _

theorem sixD {T : Finset (SL3Tab a b)} (hT : Six T) (i : Fin a2RootPairing.r) :
    Six (demazureSub (sl3Crystal a b) i T) := by
  unfold Six
  rcases fin2 i with rfl | rfl <;>
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [tU0]; simp
  · rw [← tU0, Didem, tU0]; simp
  · rw [tA1]; simp
  · rw [tA10]; simp
  · rw [← tA1, Didem, tA1]; simp
  · rw [tUn]; simp
  · rw [tU1]; simp
  · rw [tA0]; simp
  · rw [← tU1, Didem, tU1]; simp
  · rw [← tA0, Didem, tA0]; simp
  · rw [tA01]; simp
  · rw [tUn]; simp

theorem sixW (w : List (Fin a2RootPairing.r)) : ∀ T : Finset (SL3Tab a b), Six T →
    Six (iterDemazureSub (sl3Crystal a b) w T) ∧ StringChain (sl3Crystal a b) w T := by
  induction w with
  | nil => intro T hT; exact ⟨hT, trivial⟩
  | cons i ws ih =>
    intro T hT
    obtain ⟨h1, h2⟩ := ih _ (sixD hT i)
    exact ⟨h1, sixSP hT i, h2⟩

theorem six0 : Six ({sl3High a b} : Finset (SL3Tab a b)) := Or.inl rfl

theorem wtU : (sl3Crystal a b).wt (sl3High a b) = ![(a : ℤ), (b : ℤ)] := by
  show ![(a : ℤ) - 2 * ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ),
    (b : ℤ) + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)] = ![(a : ℤ), (b : ℤ)]
  simp

theorem chU (w : List (Fin a2RootPairing.r)) :
    crystalChar (sl3Crystal a b) (iterDemazureSub (sl3Crystal a b) w {sl3High a b}) =
      iterDemazureOp a2RootPairing w (expWt ![(a : ℤ), (b : ℤ)]) := by
  rw [(chain _ w _ (sixW w _ six0).2).2]
  unfold crystalChar
  rw [Finset.sum_singleton, wtU]

theorem w010 : iterDemazureSub (sl3Crystal a b) [a2i0, a2i1, a2i0] {sl3High a b} =
    Finset.univ := by
  show demazureSub (sl3Crystal a b) a2i0 (demazureSub (sl3Crystal a b) a2i1
    (demazureSub (sl3Crystal a b) a2i0 {sl3High a b})) = Finset.univ
  rw [tU0, tA0, tA10]

theorem w101 : iterDemazureSub (sl3Crystal a b) [a2i1, a2i0, a2i1] {sl3High a b} =
    Finset.univ := by
  show demazureSub (sl3Crystal a b) a2i1 (demazureSub (sl3Crystal a b) a2i0
    (demazureSub (sl3Crystal a b) a2i1 {sl3High a b})) = Finset.univ
  rw [tU1, tA1, tA01]

theorem wyl : ((1 - expWt (-a2RootPairing.α a2i0)) * (1 - expWt (-a2RootPairing.α a2i1)) *
      (1 - expWt (-a2RootPairing.α a2i0 - a2RootPairing.α a2i1))) *
      crystalChar (sl3Crystal a b) Finset.univ =
    weylSumA2 a2RootPairing a2i0 a2i1 (expWt ![(a : ℤ), (b : ℤ)]) := by
  rw [← w010, chU]
  exact weyl a2RootPairing a2i0 a2i1 rfl rfl _

end PD

end P139346

open P139346 in
theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  refine ⟨fun R i f g => ⟨F1 R i f, F2 R i f, F3 R i f, F4 R i f g⟩,
    fun R i j f => ⟨fun h1 h2 => braid0 R i j h1 h2 f,
      fun h1 h2 => ⟨weyl R i j h1 h2 f, braidA2 R i j h1 h2 f⟩⟩,
    fun R B _ _ C => ⟨fun i S => ⟨Dsub C i S, Didem C i S⟩,
      fun i S hS => ⟨Dstr C i hS, Dchar C i hS⟩,
      fun u hu i => hwS C i hu, fun w S h => chain C w S h⟩,
    ⟨sl2a, sl2b⟩, fun a b => ⟨fun w i => sixSP (sixW w _ six0).1 i,
      fun w => ⟨(sixW w _ six0).2, chU w⟩, w010, w101, wyl⟩⟩
