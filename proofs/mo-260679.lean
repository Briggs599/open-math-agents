import OMAStatements.S_mo_260679

open MvPolynomial OMA.S_mo_260679

namespace D284M

section

variable {k : Type*} [Field k]

theorem act (g : GL (Fin 2) k) (v : SymPow k 3) :
    ((weylRep k 3 0 g v : SymPow k 3) : MvPolynomial (Fin 2) k) =
      aeval (subst k g) (v : MvPolynomial (Fin 2) k) := by
  have h1 : detScalar k 0 g = 1 := by simp [detScalar]
  first
  | (show ((detScalar k 0 g • (symPowRep k 3) g) v : MvPolynomial (Fin 2) k) = _
     rw [h1, one_smul]
     rfl)
  | simp [weylRep, symPowRep, symPowAct, h1]

def U (s : k) : GL (Fin 2) k :=
  ⟨!![1, 0; s, 1], !![1, 0; -s, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def L (s : k) : GL (Fin 2) k :=
  ⟨!![1, s; 0, 1], !![1, -s; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem sU0 (s : k) : subst k (U s) 0 = X 0 + C s * X 1 := by
  rw [subst_zero]; simp [U]

theorem sU1 (s : k) : subst k (U s) 1 = X 1 := by
  rw [subst_one]; simp [U]

theorem sL0 (s : k) : subst k (L s) 0 = X 0 := by
  rw [subst_zero]; simp [L]

theorem sL1 (s : k) : subst k (L s) 1 = C s * X 0 + X 1 := by
  rw [subst_one]; simp [L]

noncomputable def sv (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

theorem mono_eq (c : k) (i j : ℕ) :
    monomial (sv i j) c = C c * (X 0 ^ i * X 1 ^ j) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, sv]
  simp

theorem sv_eq_iff (i j i' j' : ℕ) : sv i j = sv i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    simp [sv] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem decomp (p : MvPolynomial (Fin 2) k) (hp : p.IsHomogeneous 3) :
    p = C (coeff (sv 3 0) p) * (X 0 ^ 3 * X 1 ^ 0) + C (coeff (sv 2 1) p) * (X 0 ^ 2 * X 1 ^ 1)
      + C (coeff (sv 1 2) p) * (X 0 ^ 1 * X 1 ^ 2) + C (coeff (sv 0 3) p) * (X 0 ^ 0 * X 1 ^ 3) := by
  rw [← mono_eq, ← mono_eq, ← mono_eq, ← mono_eq]
  ext m
  simp only [coeff_add, coeff_monomial]
  by_cases hm : coeff m p = 0
  · have hz : ∀ n, (if n = m then coeff n p else 0) = 0 := by
      intro n
      split_ifs with h
      · rw [h, hm]
      · rfl
    rw [hz, hz, hz, hz, hm]
    simp
  · have h3 : 3 = m.degree := by
      rw [Finsupp.degree_apply]
      exact hp.degree_eq_sum_deg_support (mem_support_iff.mpr hm)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h3
    have hms : m = sv (m 0) (m 1) := by
      ext i
      fin_cases i <;> simp [sv]
    rw [hms]
    simp only [sv_eq_iff]
    rcases (by omega : (m 0 = 0 ∧ m 1 = 3) ∨ (m 0 = 1 ∧ m 1 = 2) ∨ (m 0 = 2 ∧ m 1 = 1) ∨
        (m 0 = 3 ∧ m 1 = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [h0, h1]

variable (k) in
noncomputable def E (i j : ℕ) (h : i + j = 3) : SymPow k 3 :=
  ⟨X 0 ^ i * X 1 ^ j, by
    rw [mem_homogeneousSubmodule, ← h]
    exact (isHomogeneous_X_pow (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)⟩

theorem coeE (i j : ℕ) (h : i + j = 3) :
    ((E k i j h : SymPow k 3) : MvPolynomial (Fin 2) k) = X 0 ^ i * X 1 ^ j := rfl

theorem E03_ne : E k 0 3 rfl ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  rw [coeE] at h'
  simp only [pow_zero, one_mul, ZeroMemClass.coe_zero] at h'
  exact pow_ne_zero 3 (X_ne_zero (1 : Fin 2)) h'

theorem simple3 (h2 : (2 : k) = 0) (t : k) (ht : t * t + t + 1 = 0) :
    Representation.IsIrreducible (weylRep k 3 0) := by
  have H2 : (2 : MvPolynomial (Fin 2) k) = 0 := by
    have e2 : (2 : MvPolynomial (Fin 2) k) = C (2 : k) :=
      (map_ofNat (C : k →+* MvPolynomial (Fin 2) k) 2).symm
    rw [e2, h2, map_zero]
  have HT : C t * C t + C t + 1 = (0 : MvPolynomial (Fin 2) k) := by
    rw [← map_mul, ← map_add, ← map_one (C : k →+* MvPolynomial (Fin 2) k), ← map_add, ht,
      map_zero]
  -- membership of all of `SymPow k 3` once the four monomials are in
  have top_of : ∀ W : Submodule k (SymPow k 3), E k 3 0 rfl ∈ W → E k 2 1 rfl ∈ W →
      E k 1 2 rfl ∈ W → E k 0 3 rfl ∈ W → W = ⊤ := by
    intro W h30 h21 h12 h03
    refine (Submodule.eq_top_iff'.mpr fun v => ?_)
    have hv := decomp (v : MvPolynomial (Fin 2) k) v.2
    have hveq : v = coeff (sv 3 0) (v : MvPolynomial (Fin 2) k) • E k 3 0 rfl
        + coeff (sv 2 1) (v : MvPolynomial (Fin 2) k) • E k 2 1 rfl
        + coeff (sv 1 2) (v : MvPolynomial (Fin 2) k) • E k 1 2 rfl
        + coeff (sv 0 3) (v : MvPolynomial (Fin 2) k) • E k 0 3 rfl := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, coeE, smul_eq_C_mul]
      linear_combination hv
    rw [hveq]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h30) (W.smul_mem _ h21))
      (W.smul_mem _ h12)) (W.smul_mem _ h03)
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h' := congrArg Subrepresentation.toSubmodule h
    change (⊥ : Submodule k (SymPow k 3)) = ⊤ at h'
    have hm : E k 0 3 rfl ∈ (⊥ : Submodule k (SymPow k 3)) := by
      rw [h']; exact Submodule.mem_top
    exact E03_ne ((Submodule.mem_bot k).mp hm)
  intro W
  by_cases hW : W.toSubmodule = ⊥
  · left
    exact Subrepresentation.ext hW
  right
  obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff _).mp hW
  have gm : ∀ (g : GL (Fin 2) k) (x : SymPow k 3), x ∈ W.toSubmodule →
      weylRep k 3 0 g x ∈ W.toSubmodule := fun g x hx => W.apply_mem_toSubmodule g hx
  obtain ⟨a, b, c, d, hv⟩ : ∃ a b c d : k, (v : MvPolynomial (Fin 2) k) =
      C a * (X 0 ^ 3 * X 1 ^ 0) + C b * (X 0 ^ 2 * X 1 ^ 1)
      + C c * (X 0 ^ 1 * X 1 ^ 2) + C d * (X 0 ^ 0 * X 1 ^ 3) :=
    ⟨_, _, _, _, decomp _ v.2⟩
  -- Step A: the monomial `X₁³` lies in `W`
  have hN1 : weylRep k 3 0 (U 1) v - v ∈ W.toSubmodule :=
    W.toSubmodule.sub_mem (gm _ _ hvW) hvW
  have hNt : weylRep k 3 0 (U t) v - v ∈ W.toSubmodule :=
    W.toSubmodule.sub_mem (gm _ _ hvW) hvW
  have h03 : E k 0 3 rfl ∈ W.toSubmodule := by
    by_cases ha : a = 0
    · by_cases hbc : b + c = 0
      · by_cases hbt : b * t * t + c * t = 0
        · have hb : b = 0 := by linear_combination b * ht - hbt + t * hbc - b * t * h2
          have hc : c = 0 := by linear_combination hbc - hb
          have hd : d ≠ 0 := by
            intro hd
            apply hv0
            apply Subtype.ext
            rw [hv, ha, hb, hc, hd]
            simp
          have key : v = d • E k 0 3 rfl := by
            apply Subtype.ext
            rw [Submodule.coe_smul, coeE, smul_eq_C_mul, hv, ha, hb, hc]
            simp
          have : E k 0 3 rfl = d⁻¹ • v := by
            rw [key, smul_smul, inv_mul_cancel₀ hd, one_smul]
          rw [this]
          exact W.toSubmodule.smul_mem _ hvW
        · have key : weylRep k 3 0 (U t) v - v = (b * t * t + c * t) • E k 0 3 rfl := by
            apply Subtype.ext
            simp only [Submodule.coe_sub, Submodule.coe_smul, act, hv, ha, coeE, smul_eq_C_mul,
              map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
              algebraMap_eq, sU0, sU1]
            linear_combination (C b * C t * X 0 * X 1 ^ 2) * H2
          have : E k 0 3 rfl = (b * t * t + c * t)⁻¹ • (weylRep k 3 0 (U t) v - v) := by
            rw [key, smul_smul, inv_mul_cancel₀ hbt, one_smul]
          rw [this]
          exact W.toSubmodule.smul_mem _ hNt
      · have key : weylRep k 3 0 (U 1) v - v = (b + c) • E k 0 3 rfl := by
          apply Subtype.ext
          simp only [Submodule.coe_sub, Submodule.coe_smul, act, hv, ha, coeE, smul_eq_C_mul,
            map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
            algebraMap_eq, sU0, sU1]
          linear_combination (C b * X 0 * X 1 ^ 2) * H2
        have : E k 0 3 rfl = (b + c)⁻¹ • (weylRep k 3 0 (U 1) v - v) := by
          rw [key, smul_smul, inv_mul_cancel₀ hbc, one_smul]
        rw [this]
        exact W.toSubmodule.smul_mem _ hN1
    · have hw : weylRep k 3 0 (U t) (weylRep k 3 0 (U 1) v - v) - (weylRep k 3 0 (U 1) v - v)
          ∈ W.toSubmodule := W.toSubmodule.sub_mem (gm _ _ hN1) hN1
      have key : weylRep k 3 0 (U t) (weylRep k 3 0 (U 1) v - v) - (weylRep k 3 0 (U 1) v - v)
          = a • E k 0 3 rfl := by
        apply Subtype.ext
        simp only [Submodule.coe_sub, Submodule.coe_smul, act, hv, coeE, smul_eq_C_mul,
          map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
          algebraMap_eq, sU0, sU1]
        linear_combination (3 * C a * X 1 ^ 3) * HT +
          (3 * C a * C t * X 0 * X 1 ^ 2 - 2 * C a * X 1 ^ 3 + C b * C t * X 1 ^ 3) * H2
      have : E k 0 3 rfl = a⁻¹ • (weylRep k 3 0 (U t) (weylRep k 3 0 (U 1) v - v)
          - (weylRep k 3 0 (U 1) v - v)) := by
        rw [key, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [this]
      exact W.toSubmodule.smul_mem _ hw
  -- Step B: the other monomials
  have hF : ∀ s : k, weylRep k 3 0 (L s) (E k 0 3 rfl) - E k 0 3 rfl ∈ W.toSubmodule :=
    fun s => W.toSubmodule.sub_mem (gm _ _ h03) h03
  have h30 : E k 3 0 rfl ∈ W.toSubmodule := by
    have key : E k 3 0 rfl = (weylRep k 3 0 (L 1) (E k 0 3 rfl) - E k 0 3 rfl)
        + (weylRep k 3 0 (L t) (E k 0 3 rfl) - E k 0 3 rfl)
        + (weylRep k 3 0 (L (t * t)) (E k 0 3 rfl) - E k 0 3 rfl) := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_add, act, coeE,
        map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
        algebraMap_eq, sL0, sL1]
      linear_combination (-(C t) ^ 4 * X 0 ^ 3 + C t ^ 3 * X 0 ^ 3 - 3 * C t ^ 2 * X 0 ^ 2 * X 1
        - 2 * C t * X 0 ^ 3 + 3 * C t * X 0 ^ 2 * X 1 + 2 * X 0 ^ 3 - 3 * X 0 ^ 2 * X 1
        - 3 * X 0 * X 1 ^ 2) * HT + (-X 0 ^ 3) * H2
    rw [key]
    exact W.toSubmodule.add_mem (W.toSubmodule.add_mem (hF 1) (hF t)) (hF (t * t))
  have h21 : E k 2 1 rfl ∈ W.toSubmodule := by
    have key : E k 2 1 rfl = (weylRep k 3 0 (L t) (E k 0 3 rfl) - E k 0 3 rfl) - E k 3 0 rfl
        - t • ((weylRep k 3 0 (L 1) (E k 0 3 rfl) - E k 0 3 rfl) - E k 3 0 rfl) := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, act, coeE,
        smul_eq_C_mul, map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
        algebraMap_eq, sL0, sL1]
      linear_combination (-(C t) * X 0 ^ 3 + X 0 ^ 3 - 3 * X 0 ^ 2 * X 1) * HT +
        (3 * C t * X 0 ^ 2 * X 1 + 2 * X 0 ^ 2 * X 1) * H2
    rw [key]
    exact W.toSubmodule.sub_mem (W.toSubmodule.sub_mem (hF t) h30)
      (W.toSubmodule.smul_mem _ (W.toSubmodule.sub_mem (hF 1) h30))
  have h12 : E k 1 2 rfl ∈ W.toSubmodule := by
    have key : E k 1 2 rfl = (weylRep k 3 0 (L 1) (E k 0 3 rfl) - E k 0 3 rfl) - E k 3 0 rfl
        - E k 2 1 rfl := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_add, act, coeE,
        map_sub, map_add, map_mul, map_pow, map_zero, map_one, aeval_C, aeval_X,
        algebraMap_eq, sL0, sL1]
      linear_combination (-X 0 ^ 2 * X 1 - X 0 * X 1 ^ 2) * H2
    rw [key]
    exact W.toSubmodule.sub_mem (W.toSubmodule.sub_mem (hF 1) h30) h21
  apply Subrepresentation.ext
  exact top_of _ h30 h21 h12 h03

end

end D284M

universe w

namespace OMA.S_mo_260679

theorem d284DisproofAux : ¬ (type_of% @main.{w}) := by
  intro h
  haveI hc0 : CharP (ULift.{w} (ZMod 2)) 2 :=
    charP_of_injective_ringHom (f := (ULift.ringEquiv (R := ZMod 2)).symm.toRingHom)
      (ULift.ringEquiv (R := ZMod 2)).symm.injective 2
  haveI hc : CharP (AlgebraicClosure (ULift.{w} (ZMod 2))) 2 :=
    charP_of_injective_algebraMap (algebraMap (ULift.{w} (ZMod 2))
      (AlgebraicClosure (ULift.{w} (ZMod 2)))).injective 2
  have hall := h (AlgebraicClosure (ULift.{w} (ZMod 2))) 2
  have h2 : (2 : AlgebraicClosure (ULift.{w} (ZMod 2))) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ULift.{w} (ZMod 2))) 2
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : AlgebraicClosure (ULift.{w} (ZMod 2))) * Polynomial.X ^ 2
      + Polynomial.C 1 * Polynomial.X + Polynomial.C 1)
    (by rw [Polynomial.degree_quadratic one_ne_zero]; first | decide | simp | exact ne_of_gt (by norm_num))
  have ht' : t * t + t + 1 = 0 := by
    have := ht.eq_zero
    simp at this
    linear_combination this
  have hirr := D284M.simple3 h2 t ht'
  have hs := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
  have hlt := (hall.2 3 0).mp hs
  omega

end OMA.S_mo_260679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260679.main) := OMA.S_mo_260679.d284DisproofAux
