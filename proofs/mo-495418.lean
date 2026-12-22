import OMAStatements.S_mo_495418
import Mathlib

/-!
# Proof of mo-495418 (own work, lane D110)

* Thurston-type norm: `intDot` is bilinear and `finMaxNat` is a maximum, giving homogeneity and
  the triangle inequality; a bounded injective sequence would give, by pigeonhole on the bounded
  values `L_i v`, two distinct vectors with the same `L`-values, i.e. a nonzero vector of norm 0.
* Hyperbolic isometry: polynomial identities; on the positive cone the last coordinate strictly
  increases, so the orbit is injective. Bounded positive-definite values: pigeonhole again.
* `ℤ² → ⟨g₀⟩ ≅ ℤ` (via `Group.ofLeftAxioms` and `zpow`) is a linear map `(n, m) ↦ an + bm`,
  so `(b, -a)` (or `(1, 0)` if `a = b = 0`) is a nonzero kernel element.
-/

namespace OMA.S_mo_495418.Proof

/-! ### `intDot` and `finMaxNat` -/

theorem intDot_smul : ∀ {r : ℕ} (u v : Fin r → ℤ) (c : ℤ),
    intDot u (fun i => c * v i) = c * intDot u v
  | 0, _, _, _ => by simp [intDot]
  | r + 1, u, v, c => by
    simp only [intDot]
    rw [intDot_smul (fun i => u i.castSucc) (fun i => v i.castSucc) c]
    ring

theorem intDot_add : ∀ {r : ℕ} (u v w : Fin r → ℤ),
    intDot u (fun i => v i + w i) = intDot u v + intDot u w
  | 0, _, _, _ => by simp [intDot]
  | r + 1, u, v, w => by
    simp only [intDot]
    rw [intDot_add (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => w i.castSucc)]
    ring

theorem intDot_sub : ∀ {r : ℕ} (u v w : Fin r → ℤ),
    intDot u (fun i => v i - w i) = intDot u v - intDot u w
  | 0, _, _, _ => by simp [intDot]
  | r + 1, u, v, w => by
    simp only [intDot]
    rw [intDot_sub (fun i => u i.castSucc) (fun i => v i.castSucc) (fun i => w i.castSucc)]
    ring

theorem le_finMax : ∀ {m : ℕ} (f : Fin m → ℕ) (i : Fin m), f i ≤ finMaxNat f
  | 0, _, i => i.elim0
  | m + 1, f, i => by
    simp only [finMaxNat]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_max_right _ _
    · exact (le_finMax (fun k => f k.castSucc) j).trans (le_max_left _ _)

theorem finMax_le : ∀ {m : ℕ} (f : Fin m → ℕ) (B : ℕ), (∀ i, f i ≤ B) → finMaxNat f ≤ B
  | 0, _, _, _ => by simp [finMaxNat]
  | m + 1, f, B, h => by
    simp only [finMaxNat]
    exact max_le (finMax_le (fun k => f k.castSucc) B (fun k => h _)) (h _)

theorem finMax_mul : ∀ {m : ℕ} (f : Fin m → ℕ) (k : ℕ),
    finMaxNat (fun i => k * f i) = k * finMaxNat f
  | 0, _, _ => by simp [finMaxNat]
  | m + 1, f, k => by
    simp only [finMaxNat]
    rw [finMax_mul (fun i => f i.castSucc) k]
    exact (mul_max_of_nonneg _ _ (Nat.zero_le k)).symm

theorem norm_smul' {m r : ℕ} (L : Fin m → Fin r → ℤ) (c : ℤ) (v : Fin r → ℤ) :
    thurstonNorm L (fun i => c * v i) = c.natAbs * thurstonNorm L v := by
  unfold thurstonNorm
  simp only [intDot_smul, Int.natAbs_mul]
  exact finMax_mul _ _

theorem norm_add' {m r : ℕ} (L : Fin m → Fin r → ℤ) (u v : Fin r → ℤ) :
    thurstonNorm L (fun i => u i + v i) ≤ thurstonNorm L u + thurstonNorm L v := by
  unfold thurstonNorm
  apply finMax_le
  intro i
  show (intDot (L i) (fun j => u j + v j)).natAbs ≤ _
  rw [intDot_add]
  have h1 : (intDot (L i) u).natAbs ≤ finMaxNat (fun i => (intDot (L i) u).natAbs) :=
    le_finMax (fun i => (intDot (L i) u).natAbs) i
  have h2 : (intDot (L i) v).natAbs ≤ finMaxNat (fun i => (intDot (L i) v).natAbs) :=
    le_finMax (fun i => (intDot (L i) v).natAbs) i
  have h3 := Int.natAbs_add_le (intDot (L i) u) (intDot (L i) v)
  omega

theorem dot_bound {m r : ℕ} (L : Fin m → Fin r → ℤ) (v : Fin r → ℤ) (i : Fin m) :
    (intDot (L i) v).natAbs ≤ thurstonNorm L v :=
  le_finMax (fun i => (intDot (L i) v).natAbs) i

/-- Encoding of an integer in `[-C, C]`. -/
def enc (C : ℕ) (t : ℤ) : Fin (2 * C + 1) :=
  ⟨min (t + C).toNat (2 * C), by omega⟩

theorem enc_inj (C : ℕ) {s t : ℤ} (hs : s.natAbs ≤ C) (ht : t.natAbs ≤ C)
    (h : enc C s = enc C t) : s = t := by
  have h' := congrArg Fin.val h
  simp only [enc] at h'
  omega

theorem norm_finite {m r : ℕ} (L : Fin m → Fin r → ℤ) (C : ℕ)
    (hnd : ∀ v : Fin r → ℤ, thurstonNorm L v = 0 → v = fun _ => 0) :
    ¬ ∃ f : ℕ → (Fin r → ℤ), (∀ i j : ℕ, f i = f j → i = j) ∧
        (∀ k : ℕ, thurstonNorm L (f k) ≤ C) := by
  rintro ⟨f, hf, hC⟩
  obtain ⟨x, y, hxy, hF⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => fun i : Fin m => enc C (intDot (L i) (f k)))
  have heq : ∀ i, intDot (L i) (f x) = intDot (L i) (f y) := by
    intro i
    exact enc_inj C ((dot_bound L _ i).trans (hC x)) ((dot_bound L _ i).trans (hC y))
      (congrFun hF i)
  have h0 : thurstonNorm L (fun j => f x j - f y j) = 0 := by
    apply Nat.le_zero.mp
    unfold thurstonNorm
    apply finMax_le
    intro i
    show (intDot (L i) (fun j => f x j - f y j)).natAbs ≤ 0
    rw [intDot_sub, heq i, sub_self] <;> simp
  have h1 := congrFun (hnd _ h0)
  apply hxy
  apply hf
  funext j
  have := h1 j
  omega

/-! ### Hyperbolic part -/

theorem hyp_cone (v : ℤ × ℤ × ℤ) (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2.1) (h3 : 0 < v.2.2) :
    0 ≤ (hypIso v).1 ∧ 0 ≤ (hypIso v).2.1 ∧ 0 < (hypIso v).2.2 ∧ v.2.2 < (hypIso v).2.2 := by
  simp only [hypIso]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem iter_cone (v0 : ℤ × ℤ × ℤ) (h1 : 0 ≤ v0.1) (h2 : 0 ≤ v0.2.1) (h3 : 0 < v0.2.2) :
    ∀ k, 0 ≤ (iterHyp k v0).1 ∧ 0 ≤ (iterHyp k v0).2.1 ∧ 0 < (iterHyp k v0).2.2 := by
  intro k
  induction k with
  | zero => exact ⟨h1, h2, h3⟩
  | succ k ih =>
    obtain ⟨a, b, c, _⟩ := hyp_cone _ ih.1 ih.2.1 ih.2.2
    exact ⟨a, b, c⟩

theorem hyp_q (u v : ℤ × ℤ × ℤ) : Qindef (hypIso u) (hypIso v) = Qindef u v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨d, e, f⟩ := v
  simp only [Qindef, hypIso]
  ring

theorem part2 : (∀ u v : ℤ × ℤ × ℤ, Qindef u v = Qindef v u) ∧
     (∀ v : ℤ × ℤ × ℤ, hypIsoInv (hypIso v) = v ∧ hypIso (hypIsoInv v) = v) ∧
     (∀ u v : ℤ × ℤ × ℤ, Qindef (hypIso u) (hypIso v) = Qindef u v) ∧
     (∀ v0 : ℤ × ℤ × ℤ, 0 ≤ v0.1 → 0 ≤ v0.2.1 → 0 < v0.2.2 →
       (∀ k : ℕ, Qindef (iterHyp k v0) (iterHyp k v0) = Qindef v0 v0) ∧
       (∀ i j : ℕ, iterHyp i v0 = iterHyp j v0 → i = j)) := by
  refine ⟨?_, ?_, hyp_q, ?_⟩
  · intro u v
    simp only [Qindef]
    ring
  · intro v
    obtain ⟨a, b, c⟩ := v
    simp only [hypIso, hypIsoInv, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩
  · intro v0 h1 h2 h3
    refine ⟨fun k => ?_, ?_⟩
    · induction k with
      | zero => rfl
      | succ k ih =>
        show Qindef (hypIso (iterHyp k v0)) (hypIso (iterHyp k v0)) = _
        rw [hyp_q, ih]
    · have hmono : StrictMono (fun k => (iterHyp k v0).2.2) := by
        apply strictMono_nat_of_lt_succ
        intro k
        have hc := iter_cone v0 h1 h2 h3 k
        exact (hyp_cone _ hc.1 hc.2.1 hc.2.2).2.2.2
      intro i j hij
      exact hmono.injective (congrArg (fun v => v.2.2) hij)

theorem part3 (C : ℕ) : ¬ ∃ f : ℕ → ℤ × ℤ × ℤ,
          (∀ i j : ℕ, f i = f j → i = j) ∧
          (∀ k : ℕ, Qpos (f k) (f k) ≤ (C : ℤ)) := by
  rintro ⟨f, hf, hC⟩
  have hb : ∀ k, (f k).1.natAbs ≤ C ∧ (f k).2.1.natAbs ≤ C ∧ (f k).2.2.natAbs ≤ C := by
    intro k
    have h := hC k
    simp only [Qpos] at h
    have e1 := sq_nonneg ((f k).1)
    have e2 := sq_nonneg ((f k).2.1)
    have e3 := sq_nonneg ((f k).2.2)
    have a1 := Int.natAbs_le_self_sq ((f k).1)
    have a2 := Int.natAbs_le_self_sq ((f k).2.1)
    have a3 := Int.natAbs_le_self_sq ((f k).2.2)
    have b1 : (((f k).1.natAbs : ℕ) : ℤ) ≤ (C : ℤ) := by nlinarith
    have b2 : (((f k).2.1.natAbs : ℕ) : ℤ) ≤ (C : ℤ) := by nlinarith
    have b3 : (((f k).2.2.natAbs : ℕ) : ℤ) ≤ (C : ℤ) := by nlinarith
    exact ⟨by exact_mod_cast b1, by exact_mod_cast b2, by exact_mod_cast b3⟩
  obtain ⟨x, y, hxy, hF⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (enc C (f k).1, enc C (f k).2.1, enc C (f k).2.2))
  simp only [Prod.mk.injEq] at hF
  apply hxy
  apply hf
  have q1 := enc_inj C (hb x).1 (hb y).1 hF.1
  have q2 := enc_inj C (hb x).2.1 (hb y).2.1 hF.2.1
  have q3 := enc_inj C (hb x).2.2 (hb y).2.2 hF.2.2
  exact Prod.ext q1 (Prod.ext q2 q3)

theorem part4 (G : Type) (grp : Grp G) (psi : ℤ × ℤ → G) (g0 : G)
    (hadd : ∀ a b c d : ℤ, psi (a + c, b + d) = grp.mul (psi (a, b)) (psi (c, d)))
    (hcyc : ∀ x : ℤ × ℤ, ∃ k : ℤ, psi x = gPow grp g0 k)
    (hinj : ∀ k l : ℤ, gPow grp g0 k = gPow grp g0 l → k = l) :
    ∃ w : ℤ × ℤ, w ≠ (0, 0) ∧ psi w = grp.one := by
  letI : Mul G := ⟨grp.mul⟩
  letI : One G := ⟨grp.one⟩
  letI : Inv G := ⟨grp.inv⟩
  letI : Group G := Group.ofLeftAxioms grp.mul_assoc grp.one_mul grp.mul_left_inv
  have hpowN : ∀ n : ℕ, gPowNat grp g0 n = g0 ^ n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ← ih]
      rfl
  have hpow : ∀ k : ℤ, gPow grp g0 k = g0 ^ k := by
    intro k
    cases k with
    | ofNat n =>
      show gPowNat grp g0 n = _
      rw [hpowN]
      exact (zpow_natCast g0 n).symm
    | negSucc n =>
      show grp.inv (gPowNat grp g0 (n + 1)) = _
      rw [hpowN, zpow_negSucc]
      rfl
  choose φ hφ using hcyc
  have hφadd : ∀ x y : ℤ × ℤ, φ (x + y) = φ x + φ y := by
    intro x y
    apply hinj
    rw [← hφ, hpow, zpow_add, ← hpow, ← hpow, ← hφ, ← hφ]
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    exact hadd a b c d
  let Φ : ℤ × ℤ →+ ℤ := AddMonoidHom.mk' φ hφadd
  have hlin : ∀ n m : ℤ, φ (n, m) = n * φ (1, 0) + m * φ (0, 1) := by
    intro n m
    have e : ((n, m) : ℤ × ℤ) = n • ((1 : ℤ), (0 : ℤ)) + m • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp
    have h1 : Φ (n, m) = n * Φ (1, 0) + m * Φ (0, 1) := by
      rw [e, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    exact h1
  have hone : ∀ w : ℤ × ℤ, φ w = 0 → psi w = grp.one := by
    intro w hw
    rw [hφ w, hw]
    rfl
  by_cases h0 : φ (1, 0) = 0 ∧ φ (0, 1) = 0
  · refine ⟨(1, 0), by simp, hone _ h0.1⟩
  · refine ⟨(φ (0, 1), -φ (1, 0)), ?_, hone _ ?_⟩
    · intro h
      simp only [Prod.mk.injEq, neg_eq_zero] at h
      exact h0 ⟨h.2, h.1⟩
    · rw [hlin (φ (0, 1)) (-φ (1, 0))]
      ring

theorem main_proof : type_of% @OMA.S_mo_495418.main :=
  ⟨⟨fun L c v => norm_smul' L c v, fun L u v => norm_add' L u v,
      fun L C hnd => norm_finite L C hnd⟩,
    part2, part3, part4⟩

end OMA.S_mo_495418.Proof

theorem OMA.solution : type_of% @OMA.S_mo_495418.main :=
  OMA.S_mo_495418.Proof.main_proof
