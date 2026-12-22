import OMAStatements.S_mo_118546
import Mathlib

/- P(D) is onto on tempered distributions for every P ≠ 0 (a theorem of Hörmander, 1958); own proof.
1. `lts_bern`: Bernstein's functional equation b(t) Q^(t-1) = Σ c_w(t) w(Q^t) for a real polynomial Q ≠ 0,
   words w in x_i and ∂_i, by a dimension count for the Weyl algebra acting on K(x), K = ℝ(s).
2. `pb4_integrable`: |Q|^(-δ) is integrable against ∏ (1 + x_i²)⁻¹ for some δ > 0, by induction on n.
3. `lts_L2`: with Q = |P|², integration by parts and analytic continuation in t give the division
   estimate ‖f‖₂ ≤ C q(P f) for a Schwartz seminorm q.
4. Fourier transform and Hahn-Banach (`pc_extend`) turn the estimate into surjectivity. -/

noncomputable section P6_defs
section BernsteinDefs
variable {n : ℕ} {R : Type*} [CommRing R]

/-- One letter acting on the numerator `p` of `p * Q ^ t`, written over `Q ^ (t - 1)`:
`inl i` is multiplication by `x_i`, `inr i` is the derivative in the direction `i`. -/
noncomputable def pa_step (Q : MvPolynomial (Fin n) R) (t : R) :
    Fin n ⊕ Fin n → MvPolynomial (Fin n) R → MvPolynomial (Fin n) R
  | Sum.inl i, p => Q * MvPolynomial.X i * p
  | Sum.inr i, p => Q * MvPolynomial.pderiv i p + MvPolynomial.C t * p * MvPolynomial.pderiv i Q

/-- The numerator of the word `w` applied to `Q ^ t`, over `Q ^ (t - w.length)`.
The head of the list acts last. -/
noncomputable def pa_num (Q : MvPolynomial (Fin n) R) (t : R) :
    List (Fin n ⊕ Fin n) → MvPolynomial (Fin n) R
  | [] => 1
  | l :: w => pa_step Q (t - (w.length : R)) l (pa_num Q t w)

end BernsteinDefs


end P6_defs

noncomputable section P6_A1
section PA1
open MvPolynomial Module TensorProduct
open scoped IsMulCommutative

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

structure pa_W (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) where
 x : Fin n → Module.End K V
 d : Fin n → Module.End K V
 xx : ∀ i j, x i * x j = x j * x i
 dd : ∀ i j, d i * d j = d j * d i
 dx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0

noncomputable def pa_ph (y : Fin n → Module.End K V) (h : ∀ i j, y i * y j = y j * y i) :
   MvPolynomial (Fin n) K →ₐ[K] Module.End K V :=
 haveI : IsMulCommutative (Algebra.adjoin K (Set.range y)) :=
   Algebra.isMulCommutative_adjoin K (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
 (Algebra.adjoin K (Set.range y)).val.comp
   (aeval fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

theorem pa_ph_X (y : Fin n → Module.End K V) (h) (i : Fin n) : pa_ph y h (X i) = y i := by
 simp [pa_ph]

def pa_F (x d : Fin n → Module.End K V) (u : V) (k : ℕ) : Submodule K V :=
 Submodule.span K {v | ∃ w : List (Fin n ⊕ Fin n), w.length ≤ k ∧ (w.map (Sum.elim x d)).prod u = v}

theorem pa_F_l (x d : Fin n → Module.End K V) (u : V) (k : ℕ) (l : Fin n ⊕ Fin n) {v : V}
   (hv : v ∈ pa_F x d u k) : Sum.elim x d l v ∈ pa_F x d u (k + 1) := by
 have : pa_F x d u k ≤ (pa_F x d u (k + 1)).comap (Sum.elim x d l) := by
   refine Submodule.span_le.mpr ?_
   rintro _ ⟨w, hw, rfl⟩
   refine Submodule.mem_comap.mpr (Submodule.subset_span ⟨l :: w, ?_, ?_⟩)
   · simp only [List.length_cons]; omega
   · simp [Module.End.mul_apply]
 exact this hv

theorem pa_F_mono (x d : Fin n → Module.End K V) (u : V) (k : ℕ) :
   pa_F x d u k ≤ pa_F x d u (k + 1) :=
 Submodule.span_mono fun _ ⟨w, hw, h⟩ => ⟨w, by omega, h⟩

theorem pa_F_u (x d : Fin n → Module.End K V) (u : V) (k : ℕ) : u ∈ pa_F x d u k :=
 Submodule.subset_span ⟨[], by simp, by simp⟩

theorem pa_s1 {σ : Type*} (m : σ →₀ ℕ) (w : σ) (b : ℕ) :
   ((m + Finsupp.single w b).sum fun _ e => e) = (m.sum fun _ e => e) + b := by
 rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem pa_pd {σ : Type*} (w : σ) (F : MvPolynomial σ K) (k : ℕ) (h : F.totalDegree ≤ k + 1) :
   (pderiv w F).totalDegree ≤ k := by
 rw [totalDegree, Finset.sup_le_iff]
 intro m hm
 have h1 : m + Finsupp.single w 1 ∈ F.support := by
   rw [MvPolynomial.mem_support_iff] at hm ⊢
   rw [coeff_pderiv] at hm
   exact left_ne_zero_of_mul hm
 have h2 := (le_totalDegree h1).trans h
 rw [pa_s1] at h2
 omega

theorem pa_pd0 {σ : Type*} (w : σ) (F : MvPolynomial σ K) (h : F.totalDegree ≤ 0) :
   pderiv w F = 0 := by
 ext m
 rw [coeff_pderiv, coeff_zero]
 by_contra hc
 have h2 := (le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))).trans h
 rw [pa_s1] at h2
 omega

theorem pa_const [CharZero K] {σ : Type*} [DecidableEq σ] (F : MvPolynomial σ K)
   (h : ∀ w, pderiv w F = 0) : F = C (coeff 0 F) := by
 ext m
 rw [coeff_C]
 split_ifs with hm
 · rw [hm]
 · obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp (Ne.symm hm)
   have hw' : m w ≠ 0 := by simpa using hw
   have := congrArg (coeff (m - Finsupp.single w 1)) (h w)
   rw [coeff_pderiv, coeff_zero, Finsupp.sub_add_single_one_cancel hw'] at this
   exact (mul_eq_zero.mp this).resolve_right (Nat.cast_add_one_ne_zero _)

namespace pa_W
variable (W : pa_W K V n)

noncomputable def Om : MvPolynomial (Fin n ⊕ Fin n) K →ₗ[K] Module.End K V :=
 TensorProduct.lift ((LinearMap.mul K (Module.End K V)).compl₁₂
     (pa_ph W.x W.xx).toLinearMap (pa_ph W.d W.dd).toLinearMap) ∘ₗ
   (tensorEquivSum K (Fin n) (Fin n) K).symm.toLinearMap

theorem Om_t (f g : MvPolynomial (Fin n) K) :
   W.Om (tensorEquivSum K (Fin n) (Fin n) K (f ⊗ₜ g)) = pa_ph W.x W.xx f * pa_ph W.d W.dd g := by
 simp [Om]

theorem Om_C (c : K) : W.Om (C c) = algebraMap K _ c := by
 rw [show (C c : MvPolynomial (Fin n ⊕ Fin n) K) = tensorEquivSum K (Fin n) (Fin n) K (C c ⊗ₜ 1)
   by simp, Om_t]
 simp

theorem Om_xl (i : Fin n) (F : MvPolynomial (Fin n ⊕ Fin n) K) :
   W.Om (X (Sum.inl i) * F) = W.x i * W.Om F := by
 obtain ⟨t, rfl⟩ := (tensorEquivSum K (Fin n) (Fin n) K).surjective F
 induction t using TensorProduct.induction_on with
 | zero => simp
 | tmul f g =>
   rw [show (X (Sum.inl i) : MvPolynomial (Fin n ⊕ Fin n) K) =
     tensorEquivSum K (Fin n) (Fin n) K (X i ⊗ₜ 1) by simp, ← map_mul,
     Algebra.TensorProduct.tmul_mul_tmul, one_mul, Om_t, Om_t, map_mul, pa_ph_X, mul_assoc]
 | add a b ha hb => simp only [map_add, mul_add, ha, hb]

theorem Om_dr (i : Fin n) (F : MvPolynomial (Fin n ⊕ Fin n) K) :
   W.Om (F * X (Sum.inr i)) = W.Om F * W.d i := by
 obtain ⟨t, rfl⟩ := (tensorEquivSum K (Fin n) (Fin n) K).surjective F
 induction t using TensorProduct.induction_on with
 | zero => simp
 | tmul f g =>
   rw [show (X (Sum.inr i) : MvPolynomial (Fin n ⊕ Fin n) K) =
     tensorEquivSum K (Fin n) (Fin n) K (1 ⊗ₜ X i) by simp, ← map_mul,
     Algebra.TensorProduct.tmul_mul_tmul, mul_one, Om_t, Om_t, map_mul, pa_ph_X, mul_assoc]
 | add a b ha hb => simp only [map_add, add_mul, ha, hb]

theorem Om_xl' (j : Fin n) (p : MvPolynomial (Fin n ⊕ Fin n) K) :
   W.Om (p * X (Sum.inl j)) = W.x j * W.Om p := by
 rw [mul_comm, Om_xl]

theorem Lx (i : Fin n) (F : MvPolynomial (Fin n ⊕ Fin n) K) :
   W.Om F * W.x i = W.x i * W.Om F + W.Om (pderiv (Sum.inr i) F) := by
 induction F using MvPolynomial.induction_on with
 | C c => rw [Om_C, pderiv_C, map_zero, add_zero, Algebra.commutes]
 | add p q hp hq => rw [map_add, add_mul, hp, hq, map_add, map_add, mul_add]; abel
 | mul_X p v hp =>
   rw [pderiv_mul, map_add]
   cases v with
   | inl j =>
     rw [pderiv_X_of_ne Sum.inl_ne_inr, mul_zero, map_zero, add_zero, Om_xl', Om_xl', mul_assoc,
       hp, mul_add, ← mul_assoc, ← mul_assoc, W.xx j i]
   | inr j =>
     rw [Om_dr, Om_dr, mul_assoc, W.dx j i, mul_add, ← mul_assoc, hp]
     by_cases hij : j = i
     · subst hij
       simp only [eq_self_iff_true, if_true, pderiv_X_self, mul_one]
       noncomm_ring
     · simp only [hij, if_false, pderiv_X_of_ne (Sum.inr_injective.ne hij), mul_zero, map_zero,
         add_zero]
       noncomm_ring

theorem Ld (i : Fin n) (F : MvPolynomial (Fin n ⊕ Fin n) K) :
   W.d i * W.Om F = W.Om F * W.d i + W.Om (pderiv (Sum.inl i) F) := by
 induction F using MvPolynomial.induction_on with
 | C c => rw [Om_C, pderiv_C, map_zero, add_zero]; exact (Algebra.commutes c _).symm
 | add p q hp hq => rw [map_add, mul_add, hp, hq, map_add, map_add, add_mul]; abel
 | mul_X p v hp =>
   rw [pderiv_mul, map_add]
   cases v with
   | inl j =>
     rw [Om_xl', Om_xl', ← mul_assoc, W.dx i j, add_mul, mul_assoc, hp]
     by_cases hij : i = j
     · subst hij
       simp only [eq_self_iff_true, if_true, pderiv_X_self, mul_one, one_mul]
       noncomm_ring
     · simp only [hij, if_false, pderiv_X_of_ne (Sum.inl_injective.ne (Ne.symm hij)), mul_zero,
         zero_mul, map_zero, add_zero]
       noncomm_ring
   | inr j =>
     rw [Om_dr, Om_dr, pderiv_X_of_ne Sum.inr_ne_inl, mul_zero, map_zero, add_zero, ← mul_assoc,
       hp, add_mul, mul_assoc, mul_assoc, W.dd i j]

theorem raise (G : ℕ → Submodule K V) (hG : ∀ m, G m ≤ G (m + 1))
   (hx : ∀ i m, ∀ v ∈ G m, W.x i v ∈ G (m + 1)) (hd : ∀ i m, ∀ v ∈ G m, W.d i v ∈ G (m + 1))
   (F : MvPolynomial (Fin n ⊕ Fin n) K) (e : ℕ) (hF : F.totalDegree ≤ e) (m : ℕ) (v : V)
   (hv : v ∈ G m) : W.Om F v ∈ G (m + e) := by
 have mono : Monotone G := monotone_nat_of_le_succ hG
 have hX : ∀ (w : Fin n ⊕ Fin n) (H : MvPolynomial (Fin n ⊕ Fin n) K) (b : ℕ),
     (∀ m, ∀ v ∈ G m, W.Om H v ∈ G (m + b)) →
     ∀ m, ∀ v ∈ G m, W.Om (X w * H) v ∈ G (m + (b + 1)) := by
   intro w H b hH m v hv
   cases w with
   | inl i =>
     rw [Om_xl, Module.End.mul_apply, show m + (b + 1) = m + b + 1 by omega]
     exact hx i _ _ (hH m v hv)
   | inr i =>
     rw [mul_comm, Om_dr, Module.End.mul_apply, show m + (b + 1) = m + 1 + b by omega]
     exact hH _ _ (hd i m v hv)
 have hpow : ∀ (w : Fin n ⊕ Fin n) (k : ℕ) (H : MvPolynomial (Fin n ⊕ Fin n) K) (b : ℕ),
     (∀ m, ∀ v ∈ G m, W.Om H v ∈ G (m + b)) →
     ∀ m, ∀ v ∈ G m, W.Om (X w ^ k * H) v ∈ G (m + (b + k)) := by
   intro w k
   induction k with
   | zero => intro H b hH; simpa using hH
   | succ k ih =>
     intro H b hH m v hv
     rw [pow_succ', mul_assoc, show b + (k + 1) = b + k + 1 by omega]
     exact hX w _ _ (ih H b hH) m v hv
 have hmon : ∀ s : Fin n ⊕ Fin n →₀ ℕ, ∀ m, ∀ v ∈ G m,
     W.Om (monomial s 1) v ∈ G (m + s.sum fun _ e => e) := by
   intro s
   induction s using Finsupp.induction with
   | zero =>
     intro m v hv
     rw [← C_apply, Om_C, Module.algebraMap_end_apply, one_smul, Finsupp.sum_zero_index,
       add_zero]
     exact hv
   | single_add a b f _ _ ih =>
     intro m v hv
     rw [monomial_single_add, add_comm (Finsupp.single a b), pa_s1]
     exact hpow a b _ _ ih m v hv
 rw [as_sum F, map_sum]
 refine Finset.sum_induction _ (fun T : Module.End K V => T v ∈ G (m + e))
   (fun A B hA hB => by
     simp only [LinearMap.add_apply] at hA hB ⊢; exact Submodule.add_mem _ hA hB)
   (by simp) ?_
 intro s hs
 show W.Om (monomial s (coeff s F)) v ∈ G (m + e)
 rw [show monomial s (coeff s F) = coeff s F • monomial s (1 : K) by
   rw [smul_monomial, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply]
 exact Submodule.smul_mem _ _ (mono (by have := le_totalDegree hs; omega) (hmon s m v hv))

theorem F_x (u : V) (i : Fin n) (k : ℕ) {v : V} (hv : v ∈ pa_F W.x W.d u k) :
   W.x i v ∈ pa_F W.x W.d u (k + 1) :=
 pa_F_l W.x W.d u k (Sum.inl i) hv

theorem F_d (u : V) (i : Fin n) (k : ℕ) {v : V} (hv : v ∈ pa_F W.x W.d u k) :
   W.d i v ∈ pa_F W.x W.d u (k + 1) :=
 pa_F_l W.x W.d u k (Sum.inr i) hv

theorem t3a [CharZero K] (u : V) (hu : u ≠ 0) : ∀ (k : ℕ) (F : MvPolynomial (Fin n ⊕ Fin n) K),
   F.totalDegree ≤ k → (∀ v ∈ pa_F W.x W.d u k, W.Om F v = 0) → F = 0 := by
 have fin : ∀ (k : ℕ) (F : MvPolynomial (Fin n ⊕ Fin n) K), (∀ w, pderiv w F = 0) →
     (∀ v ∈ pa_F W.x W.d u k, W.Om F v = 0) → F = 0 := by
   intro k F h0 hk
   rw [pa_const F h0] at hk ⊢
   have := hk u (pa_F_u _ _ u k)
   rw [Om_C, Module.algebraMap_end_apply] at this
   rw [(smul_eq_zero.mp this).resolve_right hu, map_zero]
 intro k
 induction k with
 | zero => intro F hF hk; exact fin 0 F (fun w => pa_pd0 w F hF) hk
 | succ k ih =>
   intro F hF hk
   refine fin (k + 1) F (fun w => ?_) hk
   cases w with
   | inl i =>
     refine ih _ (pa_pd _ F k hF) fun v hv => ?_
     have h := LinearMap.congr_fun (W.Ld i F) v
     simp only [Module.End.mul_apply, LinearMap.add_apply] at h
     rw [hk v (pa_F_mono _ _ u k hv), hk _ (W.F_d u i k hv), map_zero, zero_add] at h
     exact h.symm
   | inr i =>
     refine ih _ (pa_pd _ F k hF) fun v hv => ?_
     have h := LinearMap.congr_fun (W.Lx i F) v
     simp only [Module.End.mul_apply, LinearMap.add_apply] at h
     rw [hk v (pa_F_mono _ _ u k hv), hk _ (W.F_x u i k hv), map_zero, zero_add] at h
     exact h.symm

end pa_W

theorem pa_bin {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {n : ℕ} (x d : Fin n → Module.End K V) (hxx : ∀ i j, x i * x j = x j * x i) (hdd : ∀ i j, d i * d j = d j * d i) (hdx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0) (u : V) (hu : u ≠ 0) (m : ℕ) (hf : Module.Finite K (Submodule.span K {v | ∃ w : List (Fin n ⊕ Fin n), w.length ≤ 4 * n * m ∧ (w.map (Sum.elim x d)).prod u = v})) : (m + 1) ^ (2 * n) ≤ Module.finrank K (Submodule.span K {v | ∃ w : List (Fin n ⊕ Fin n), w.length ≤ 2 * n * m ∧ (w.map (Sum.elim x d)).prod u = v}) * Module.finrank K (Submodule.span K {v | ∃ w : List (Fin n ⊕ Fin n), w.length ≤ 4 * n * m ∧ (w.map (Sum.elim x d)).prod u = v}) := by
 let W : pa_W K V n := ⟨x, d, hxx, hdd, hdx⟩
 set k := 2 * n * m with hk
 have h4 : 4 * n * m = k + k := by rw [hk]; ring
 change (m + 1) ^ (2 * n) ≤ finrank K (pa_F W.x W.d u k) * finrank K (pa_F W.x W.d u (4 * n * m))
 rw [h4]
 haveI hf2 : Module.Finite K (pa_F W.x W.d u (k + k)) := by rw [← h4]; exact hf
 have hle : pa_F W.x W.d u k ≤ pa_F W.x W.d u (k + k) :=
   (monotone_nat_of_le_succ (pa_F_mono W.x W.d u)) (Nat.le_add_right k k)
 haveI hf1 : Module.Finite K (pa_F W.x W.d u k) :=
   Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
 let Rt := restrictTotalDegree (Fin n ⊕ Fin n) K k
 have hmap : ∀ F : Rt, ∀ v ∈ pa_F W.x W.d u k, W.Om F v ∈ pa_F W.x W.d u (k + k) :=
   fun F v hv => W.raise (pa_F W.x W.d u) (pa_F_mono _ _ u) (fun i m v hv => W.F_x u i m hv)
     (fun i m v hv => W.F_d u i m hv) F k ((mem_restrictTotalDegree _ _ _).mp F.2) k v hv
 let Φ : Rt →ₗ[K] (pa_F W.x W.d u k →ₗ[K] pa_F W.x W.d u (k + k)) :=
   { toFun := fun F => (W.Om F).restrict (hmap F)
     map_add' := fun F G => by ext v; simp
     map_smul' := fun c F => by ext v; simp }
 have hΦ : Function.Injective Φ := by
   rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
   intro F hF
   refine Subtype.ext (W.t3a u hu k F ((mem_restrictTotalDegree _ _ _).mp F.2) fun v hv => ?_)
   have := congrArg Subtype.val (LinearMap.congr_fun hF ⟨v, hv⟩)
   simpa [Φ] using this
 have h1 := LinearMap.finrank_le_finrank_of_injective hΦ
 rw [Module.finrank_linearMap] at h1
 refine le_trans ?_ h1
 let ef : (Fin n ⊕ Fin n → Fin (m + 1)) → (Fin n ⊕ Fin n →₀ ℕ) :=
   fun c => Finsupp.equivFunOnFinite.symm fun i => (c i : ℕ)
 have hef : Function.Injective ef := by
   intro c c' h
   funext i
   have := congrArg (fun f : Fin n ⊕ Fin n →₀ ℕ => f i) h
   simp only [ef, Finsupp.coe_equivFunOnFinite_symm] at this
   exact Fin.ext this
 have hdeg : ∀ c, (monomial (ef c) (1 : K)).totalDegree ≤ k := by
   intro c
   rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
   simp only [ef, Finsupp.coe_equivFunOnFinite_symm]
   calc ∑ i, (c i : ℕ) ≤ ∑ _i : Fin n ⊕ Fin n, m :=
         Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (c i).isLt
     _ = k := by
         rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul,
           hk]; ring
 let g : (Fin n ⊕ Fin n → Fin (m + 1)) → Rt :=
   fun c => ⟨monomial (ef c) 1, (mem_restrictTotalDegree _ _ _).mpr (hdeg c)⟩
 have hli : LinearIndependent K g := by
   apply LinearIndependent.of_comp Rt.subtype
   have := (basisMonomials (Fin n ⊕ Fin n) K).linearIndependent.comp ef hef
   simpa [Function.comp_def, g] using this
 have := hli.fintype_card_le_finrank
 simpa [Fintype.card_fun, Fintype.card_sum, two_mul] using this

end PA1


end P6_A1

noncomputable section P6_Abs
section PartAbs
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

abbrev pr_ev (x d : Fin n → Module.End K V) (w : List (Fin n ⊕ Fin n)) : Module.End K V :=
 (w.map (Sum.elim x d)).prod

abbrev pr_N (x d : Fin n → Module.End K V) (u : V) : Submodule K V :=
 Submodule.span K (Set.range fun w : List (Fin n ⊕ Fin n) => (w.map (Sum.elim x d)).prod u)

abbrev pr_F (x d : Fin n → Module.End K V) (u : V) (k : ℕ) : Submodule K V :=
 Submodule.span K {v | ∃ w : List (Fin n ⊕ Fin n), w.length ≤ k ∧
   (w.map (Sum.elim x d)).prod u = v}

theorem pr_inv (x d : Fin n → Module.End K V) (u : V) (w : List (Fin n ⊕ Fin n)) :
   pr_N x d u ≤ (pr_N x d u).comap (pr_ev x d w) := by
 refine Submodule.span_le.2 ?_
 rintro _ ⟨w', rfl⟩
 refine Submodule.subset_span ⟨w ++ w', ?_⟩
 show ((w ++ w').map (Sum.elim x d)).prod u =
   (w.map (Sum.elim x d)).prod ((w'.map (Sum.elim x d)).prod u)
 rw [List.map_append, List.prod_append]
 rfl

theorem pr_inv_letter (x d : Fin n → Module.End K V) (u : V) (l : Fin n ⊕ Fin n) :
   pr_N x d u ≤ (pr_N x d u).comap (Sum.elim x d l) := by
 have h := pr_inv x d u [l]
 have h1 : pr_ev x d [l] = Sum.elim x d l := by
   show ([l].map (Sum.elim x d)).prod = _
   rw [List.map_singleton, List.prod_singleton]
 rwa [h1] at h

theorem pr_step [CharZero K] (x d : Fin n → Module.End K V)
   (hxx : ∀ i j, x i * x j = x j * x i) (hdd : ∀ i j, d i * d j = d j * d i)
   (hdx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0) (W : Submodule K V)
   (hx : ∀ i, W ≤ W.comap (x i)) (hd : ∀ i, W ≤ W.comap (d i)) (u : V) (hu : u ∉ W) (m : ℕ)
   (hf : Module.Finite K (pr_F x d u (4 * n * m))) :
   (m + 1) ^ (2 * n) ≤ Module.finrank K ((pr_F x d u (2 * n * m)).map W.mkQ) *
     Module.finrank K (pr_F x d u (4 * n * m)) := by
 obtain ⟨x', hx'⟩ : ∃ x' : Fin n → Module.End K (V ⧸ W), ∀ i v, x' i (W.mkQ v) = W.mkQ (x i v) :=
   ⟨fun i => W.mapQ W (x i) (hx i), fun _ _ => rfl⟩
 obtain ⟨d', hd'⟩ : ∃ d' : Fin n → Module.End K (V ⧸ W), ∀ i v, d' i (W.mkQ v) = W.mkQ (d i v) :=
   ⟨fun i => W.mapQ W (d i) (hd i), fun _ _ => rfl⟩
 have hext : ∀ f g : Module.End K (V ⧸ W), (∀ v, f (W.mkQ v) = g (W.mkQ v)) → f = g := by
   intro f g h
   refine LinearMap.ext fun z => ?_
   obtain ⟨v, rfl⟩ := W.mkQ_surjective z
   exact h v
 have hw : ∀ (w : List (Fin n ⊕ Fin n)) (v : V),
     (w.map (Sum.elim x' d')).prod (W.mkQ v) = W.mkQ ((w.map (Sum.elim x d)).prod v) := by
   intro w v
   induction w with
   | nil => rfl
   | cons l w ih =>
     rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
       Module.End.mul_apply, ih]
     rcases l with i | i
     · exact hx' i _
     · exact hd' i _
 have hF : ∀ k, pr_F x' d' (W.mkQ u) k = (pr_F x d u k).map W.mkQ := by
   intro k
   show Submodule.span K _ = Submodule.map W.mkQ (Submodule.span K _)
   rw [Submodule.map_span]
   congr 1
   ext z
   constructor
   · rintro ⟨w, h1, h2⟩
     exact ⟨_, ⟨w, h1, rfl⟩, by rw [← h2, hw]⟩
   · rintro ⟨_, ⟨w, h1, rfl⟩, h2⟩
     exact ⟨w, h1, by rw [← h2, hw]⟩
 have hu' : W.mkQ u ≠ 0 := by
   intro h
   exact hu ((Submodule.Quotient.mk_eq_zero W).1 h)
 have hf' : Module.Finite K (pr_F x' d' (W.mkQ u) (4 * n * m)) := by
   rw [hF]
   infer_instance
 have hmain := pa_bin x' d'
   (fun i j => hext _ _ fun v => by
     rw [Module.End.mul_apply, Module.End.mul_apply, hx', hx', hx', hx']
     exact congrArg W.mkQ (LinearMap.congr_fun (hxx i j) v))
   (fun i j => hext _ _ fun v => by
     rw [Module.End.mul_apply, Module.End.mul_apply, hd', hd', hd', hd']
     exact congrArg W.mkQ (LinearMap.congr_fun (hdd i j) v))
   (fun i j => hext _ _ fun v => by
     have h := congrArg W.mkQ (LinearMap.congr_fun (hdx i j) v)
     by_cases hij : i = j
     · rw [if_pos hij] at h ⊢
       rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.one_apply,
         hx', hd', hd', hx', ← map_add]
       exact h
     · rw [if_neg hij, add_zero] at h ⊢
       rw [Module.End.mul_apply, Module.End.mul_apply, hx', hd', hd', hx']
       exact h)
   (W.mkQ u) hu' m hf'
 have h3 : (m + 1) ^ (2 * n) ≤ Module.finrank K (pr_F x' d' (W.mkQ u) (2 * n * m)) *
     Module.finrank K (pr_F x' d' (W.mkQ u) (4 * n * m)) := hmain
 rw [hF, hF] at h3
 exact h3.trans (Nat.mul_le_mul le_rfl (Submodule.finrank_map_le _ _))

theorem pr_tel (U A B F : Submodule K V) [Module.Finite K U] (hBA : B ≤ A) (hF : F ≤ U ⊓ A) :
   Module.finrank K (F.map B.mkQ) + Module.finrank K (U ⊓ B : Submodule K V) ≤
     Module.finrank K (U ⊓ A : Submodule K V) := by
 obtain ⟨T, hT⟩ : ∃ T : Submodule K V, T = U ⊓ A := ⟨_, rfl⟩
 have hTf : Module.Finite K T := by
   rw [hT]
   exact Submodule.finiteDimensional_of_le (inf_le_left : U ⊓ A ≤ U)
 rw [← hT] at hF ⊢
 have hBT : U ⊓ B ≤ T := by
   rw [hT]
   exact inf_le_inf_left U hBA
 obtain ⟨g, hg⟩ : ∃ g : T →ₗ[K] V ⧸ B, g = B.mkQ ∘ₗ T.subtype := ⟨_, rfl⟩
 have h1 : F.map B.mkQ ≤ LinearMap.range g := by
   rintro _ ⟨v, hv, rfl⟩
   exact ⟨⟨v, hF hv⟩, by rw [hg]; rfl⟩
 have h2 : ∀ v : (U ⊓ B : Submodule K V), Submodule.inclusion hBT v ∈ LinearMap.ker g := by
   intro v
   rw [LinearMap.mem_ker, hg]
   exact (Submodule.Quotient.mk_eq_zero B).2 v.2.2
 have h3 : Module.finrank K (U ⊓ B : Submodule K V) ≤ Module.finrank K (LinearMap.ker g) := by
   refine LinearMap.finrank_le_finrank_of_injective
     (f := (Submodule.inclusion hBT).codRestrict (LinearMap.ker g) h2) ?_
   intro a b hab
   have h4 := congrArg (fun z : LinearMap.ker g => ((z : T) : V)) hab
   exact Subtype.ext h4
 have h5 := Submodule.finrank_mono h1
 have h6 := LinearMap.finrank_range_add_finrank_ker g
 omega

theorem pr_arith (n C : ℕ) : ∃ m N : ℕ, 1 ≤ N ∧ 2 * n * m ≤ N ∧
   (C * N ^ n) * (C * (2 * N) ^ n) < N * (m + 1) ^ (2 * n) := by
 rcases Nat.eq_zero_or_pos C with hC | hC
 · refine ⟨0, 1, le_rfl, by omega, ?_⟩
   rw [hC, zero_mul, zero_mul]
   positivity
 · obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 * n + C ^ 2 + 2 := ⟨_, rfl⟩
   obtain ⟨m, hm⟩ : ∃ m : ℕ, m = C ^ 2 * 2 ^ n * A ^ (2 * n) := ⟨_, rfl⟩
   have hm1 : 1 ≤ m := by
     rw [hm]
     have : 0 < A := by omega
     exact Nat.succ_le_of_lt (by positivity)
   refine ⟨m, (2 * n + 1) * m + C ^ 2 + 1, by omega, ?_, ?_⟩
   · have : (2 * n + 1) * m = 2 * n * m + m := by ring
     omega
   · obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * n + 1) * m + C ^ 2 + 1 := ⟨_, rfl⟩
     rw [← hN]
     have h1 : m < N := by
       have : (2 * n + 1) * m = 2 * n * m + m := by ring
       omega
     have h2 : N ≤ A * m := by
       have h3 : C ^ 2 + 1 ≤ (C ^ 2 + 1) * m := Nat.le_mul_of_pos_right _ hm1
       have h4 : A * m = (2 * n + 1) * m + (C ^ 2 + 1) * m := by
         rw [hA]
         ring
       omega
     calc (C * N ^ n) * (C * (2 * N) ^ n) = C ^ 2 * 2 ^ n * N ^ (2 * n) := by
           rw [mul_pow, pow_mul' N 2 n, sq, sq]
           ring
       _ ≤ C ^ 2 * 2 ^ n * (A * m) ^ (2 * n) :=
           Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 _)
       _ = C ^ 2 * 2 ^ n * A ^ (2 * n) * m ^ (2 * n) := by
           rw [mul_pow]
           ring
       _ = m * m ^ (2 * n) := by rw [← hm]
       _ < N * (m + 1) ^ (2 * n) := by
           have h5 : m ^ (2 * n) ≤ (m + 1) ^ (2 * n) := Nat.pow_le_pow_left (Nat.le_succ m) _
           have h6 : 0 < (m + 1) ^ (2 * n) := by positivity
           calc m * m ^ (2 * n) ≤ m * (m + 1) ^ (2 * n) := Nat.mul_le_mul le_rfl h5
             _ < N * (m + 1) ^ (2 * n) := Nat.mul_lt_mul_of_pos_right h1 h6

end PartAbs

theorem pa_abs {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {n : ℕ} (x d : Fin n → Module.End K V) (hxx : ∀ i j, x i * x j = x j * x i) (hdd : ∀ i j, d i * d j = d j * d i) (hdx : ∀ i j, d i * x j = x j * d i + if i = j then 1 else 0) (q : ℕ → V) (hq : ∀ j, q (j+1) ∈ Submodule.span K (Set.range fun w : List (Fin n ⊕ Fin n) => (w.map (Sum.elim x d)).prod (q j))) (C : ℕ) (hC : ∀ J k, J ≤ k → 1 ≤ k → ∃ U : Submodule K V, Module.Finite K U ∧ Module.finrank K U ≤ C * k ^ n ∧ ∀ j ≤ J, ∀ w : List (Fin n ⊕ Fin n), w.length ≤ k → (w.map (Sum.elim x d)).prod (q j) ∈ U) : ∃ j, q j ∈ Submodule.span K (Set.range fun w : List (Fin n ⊕ Fin n) => (w.map (Sum.elim x d)).prod (q (j+1))) := by
 by_contra hcon
 have hno : ∀ j, q j ∉ pr_N x d (q (j + 1)) := fun j hj => hcon ⟨j, hj⟩
 obtain ⟨m, N, hN1, hmN, har⟩ := pr_arith n C
 obtain ⟨U₁, hU₁, hr₁, hm₁⟩ := hC N N le_rfl hN1
 obtain ⟨U₂, hU₂, hr₂, hm₂⟩ := hC N (2 * N) (by omega) (by omega)
 have h4 : 4 * n * m ≤ 2 * N := by
   have : 4 * n * m = 2 * (2 * n * m) := by ring
   omega
 have hnest : ∀ j, pr_N x d (q (j + 1)) ≤ pr_N x d (q j) := by
   intro j
   refine Submodule.span_le.2 ?_
   rintro _ ⟨w, rfl⟩
   exact pr_inv x d (q j) w (hq j)
 have hstep : ∀ j ≤ N, (m + 1) ^ (2 * n) +
     Module.finrank K (U₁ ⊓ pr_N x d (q (j + 1)) : Submodule K V) * (C * (2 * N) ^ n) ≤
     Module.finrank K (U₁ ⊓ pr_N x d (q j) : Submodule K V) * (C * (2 * N) ^ n) := by
   intro j hj
   have hF2 : pr_F x d (q j) (4 * n * m) ≤ U₂ := by
     refine Submodule.span_le.2 ?_
     rintro _ ⟨w, hw, rfl⟩
     exact hm₂ j hj w (hw.trans h4)
   have hF1 : pr_F x d (q j) (2 * n * m) ≤ U₁ ⊓ pr_N x d (q j) := by
     refine Submodule.span_le.2 ?_
     rintro _ ⟨w, hw, rfl⟩
     exact ⟨hm₁ j hj w (hw.trans hmN), Submodule.subset_span ⟨w, rfl⟩⟩
   have hfin : Module.Finite K (pr_F x d (q j) (4 * n * m)) :=
     Submodule.finiteDimensional_of_le hF2
   have h5 := pr_step x d hxx hdd hdx (pr_N x d (q (j + 1)))
     (fun i => pr_inv_letter x d _ (Sum.inl i)) (fun i => pr_inv_letter x d _ (Sum.inr i))
     (q j) (hno j) m hfin
   have h6 := pr_tel U₁ (pr_N x d (q j)) (pr_N x d (q (j + 1))) _ (hnest j) hF1
   have h7 := h5.trans (Nat.mul_le_mul le_rfl ((Submodule.finrank_mono hF2).trans hr₂))
   calc _ ≤ _ := Nat.add_le_add_right h7 _
     _ = _ := (Nat.add_mul _ _ _).symm
     _ ≤ _ := Nat.mul_le_mul h6 le_rfl
 have hsum : ∀ J ≤ N, J * (m + 1) ^ (2 * n) +
     Module.finrank K (U₁ ⊓ pr_N x d (q J) : Submodule K V) * (C * (2 * N) ^ n) ≤
     Module.finrank K (U₁ ⊓ pr_N x d (q 0) : Submodule K V) * (C * (2 * N) ^ n) := by
   intro J
   induction J with
   | zero => intro _; rw [Nat.zero_mul, Nat.zero_add]
   | succ J ih =>
     intro hJ
     have h5 := ih (by omega)
     have h6 := hstep J (by omega)
     rw [Nat.succ_mul]
     omega
 have h8 := hsum N le_rfl
 have h9 : Module.finrank K (U₁ ⊓ pr_N x d (q 0) : Submodule K V) ≤ C * N ^ n :=
   (Submodule.finrank_mono (inf_le_left : U₁ ⊓ pr_N x d (q 0) ≤ U₁)).trans hr₁
 have h10 := Nat.mul_le_mul h9 (le_refl (C * (2 * N) ^ n))
 omega


end P6_Abs

noncomputable section P6_A2
section PQ
open MvPolynomial

theorem pq_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
   (Q : MvPolynomial (Fin n) R) (t : R) (w : List (Fin n ⊕ Fin n)) :
   map φ (pa_num Q t w) = pa_num (map φ Q) (φ t) w := by
 induction w with
 | nil => simp [pa_num]
 | cons l w ih => cases l <;> simp [pa_num, pa_step, ← ih, pderiv_map]

variable {K : Type*} [Field K] {n : ℕ}

theorem pq_pd (i : Fin n) (p : MvPolynomial (Fin n) K) :
   (pderiv i p).totalDegree ≤ p.totalDegree := by
 rw [totalDegree]
 refine Finset.sup_le fun m hm => ?_
 have h1 : m + Finsupp.single i 1 ∈ p.support := by
   rw [mem_support_iff] at hm ⊢
   intro h
   exact hm (by rw [coeff_pderiv, h, zero_mul])
 refine le_trans ?_ (le_totalDegree h1)
 rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
 exact Nat.le_add_right _ _

theorem pq_deg (Q : MvPolynomial (Fin n) K) (a : K) (l : Fin n ⊕ Fin n)
   (p : MvPolynomial (Fin n) K) :
   (pa_step Q a l p).totalDegree ≤ p.totalDegree + Q.totalDegree + 1 := by
 cases l with
 | inl i =>
   have h1 := totalDegree_mul (Q * X i) p
   have h2 := totalDegree_mul Q (X i)
   have h3 := totalDegree_X (R := K) i
   simp only [pa_step]
   omega
 | inr i =>
   simp only [pa_step]
   refine (totalDegree_add _ _).trans (max_le ?_ ?_)
   · have h1 := totalDegree_mul Q (pderiv i p)
     have h2 := pq_pd i p
     omega
   · have h1 := totalDegree_mul (C a * p) (pderiv i Q)
     have h2 := totalDegree_mul (C a) p
     have h3 := pq_pd i Q
     rw [totalDegree_C] at h2
     omega

theorem pq_ndeg (Q : MvPolynomial (Fin n) K) (t : K) (w : List (Fin n ⊕ Fin n)) :
   (pa_num Q t w).totalDegree ≤ w.length * (Q.totalDegree + 1) := by
 induction w with
 | nil => simp [pa_num]
 | cons l w ih =>
   refine (pq_deg Q _ l _).trans ?_
   rw [List.length_cons, Nat.succ_mul]
   omega

variable {L : Type*} [Field L] [Algebra K L] [Algebra (MvPolynomial (Fin n) K) L]
 [IsScalarTower K (MvPolynomial (Fin n) K) L]

theorem pq_C (a : K) : (algebraMap (MvPolynomial (Fin n) K) L) (C a) = algebraMap K L a :=
 (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) L a).symm

theorem pq_U (N : ℕ) (u : L) : ∃ U : Submodule K L, Module.Finite K U ∧
   Module.finrank K U ≤ (N + 1) ^ n ∧
   ∀ p : MvPolynomial (Fin n) K, p.totalDegree ≤ N → (algebraMap (MvPolynomial (Fin n) K) L) p * u ∈ U := by
 let b : (Fin n → Fin (N + 1)) → L := fun e =>
   (algebraMap (MvPolynomial (Fin n) K) L) (monomial (Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)) 1) * u
 refine ⟨Submodule.span K (Set.range b), Module.Finite.span_of_finite K (Set.finite_range b),
   (finrank_range_le_card b).trans (by simp), fun p hp => ?_⟩
 rw [← support_sum_monomial_coeff p, map_sum, Finset.sum_mul]
 refine Submodule.sum_mem _ fun v hv => ?_
 have h2 : ∀ i, v i < N + 1 := fun i =>
   Nat.lt_succ_of_le ((degreeOf_le_iff.mp (degreeOf_le_totalDegree p i) v hv).trans hp)
 have h3 : b (fun i => ⟨v i, h2 i⟩) = (algebraMap (MvPolynomial (Fin n) K) L) (monomial v 1) * u :=
   congrArg (fun m => (algebraMap (MvPolynomial (Fin n) K) L) (monomial m 1) * u) (Finsupp.ext fun i => rfl)
 have h4 : (algebraMap (MvPolynomial (Fin n) K) L) (monomial v (coeff v p)) * u = coeff v p • b (fun i => ⟨v i, h2 i⟩) := by
   rw [h3, Algebra.smul_def, ← pq_C (n := n), ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
 rw [h4]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem pq_span {x d : Fin n → Module.End K L} (hx : ∀ i v, x i v = (algebraMap (MvPolynomial (Fin n) K) L) (X i) * v)
   (p : MvPolynomial (Fin n) K) (v : L) :
   (algebraMap (MvPolynomial (Fin n) K) L) p * v ∈ Submodule.span K
     (Set.range fun w : List (Fin n ⊕ Fin n) => (w.map (Sum.elim x d)).prod v) := by
 induction p using MvPolynomial.induction_on with
 | C a =>
   rw [pq_C, ← Algebra.smul_def]
   exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp⟩)
 | add p q hp hq =>
   rw [map_add, add_mul]
   exact Submodule.add_mem _ hp hq
 | mul_X p i h =>
   have h1 : (algebraMap (MvPolynomial (Fin n) K) L) (p * X i) * v = x i ((algebraMap (MvPolynomial (Fin n) K) L) p * v) := by
     rw [hx, map_mul]
     ring
   have h2 := Submodule.mem_map_of_mem (f := x i) h
   rw [Submodule.map_span] at h2
   rw [h1]
   refine Submodule.span_mono ?_ h2
   rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
   exact ⟨Sum.inl i :: w, by simp⟩

omit [IsScalarTower K (MvPolynomial (Fin n) K) L] in
theorem pq_word {Q : MvPolynomial (Fin n) K} (hq : (algebraMap (MvPolynomial (Fin n) K) L) Q ≠ 0) {s : K} {x d : Fin n → Module.End K L}
   (hx : ∀ i v, x i v = (algebraMap (MvPolynomial (Fin n) K) L) (X i) * v)
   (hd : ∀ i p (z : ℤ), d i ((algebraMap (MvPolynomial (Fin n) K) L) p * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ z) =
     (algebraMap (MvPolynomial (Fin n) K) L) (pa_step Q (s + z) (Sum.inr i) p) * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ (z - 1))
   (z : ℤ) (w : List (Fin n ⊕ Fin n)) :
   (w.map (Sum.elim x d)).prod ((algebraMap (MvPolynomial (Fin n) K) L) Q ^ z) = (algebraMap (MvPolynomial (Fin n) K) L) (pa_num Q (s + z) w) * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ (z - w.length) := by
 induction w with
 | nil => simp [pa_num]
 | cons l w ih =>
   have h2 : (s + (z : K) - (w.length : K)) = s + ((z - w.length : ℤ) : K) := by
     push_cast
     ring
   have h3 : (z - ((l :: w).length : ℤ)) = (z - w.length) - 1 := by
     rw [List.length_cons]
     push_cast
     ring
   rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, h3]
   simp only [pa_num]
   rw [h2]
   generalize (z - (w.length : ℤ)) = y
   cases l with
   | inl i =>
     rw [Sum.elim_inl, hx, zpow_sub_one₀ hq]
     simp only [pa_step, map_mul]
     linear_combination (-((algebraMap (MvPolynomial (Fin n) K) L) (X i) * (algebraMap (MvPolynomial (Fin n) K) L) (pa_num Q (s + z) w) * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ y)) * mul_inv_cancel₀ hq
   | inr i => rw [Sum.elim_inr, hd]

variable [IsFractionRing (MvPolynomial (Fin n) K) L]

variable (K L n) in
theorem pq_der : ∃ D : Fin n → Derivation K L L, ∀ i p, D i ((algebraMap (MvPolynomial (Fin n) K) L) p) = (algebraMap (MvPolynomial (Fin n) K) L) (pderiv i p) := by
 have : Algebra.FormallyEtale (MvPolynomial (Fin n) K) L :=
   Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin n) K))
 let D0 : Fin n → Derivation K (MvPolynomial (Fin n) K) L := fun i =>
   (Algebra.linearMap (MvPolynomial (Fin n) K) L).compDer (pderiv i)
 refine ⟨fun i => (((D0 i).liftKaehlerDifferential.liftBaseChange L).comp
   (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin n) K)
     L).symm.toLinearMap).compDer (KaehlerDifferential.D K L), fun i p => ?_⟩
 change ((D0 i).liftKaehlerDifferential.liftBaseChange L)
   ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial (Fin n) K) L).symm
     (KaehlerDifferential.D K L ((algebraMap (MvPolynomial (Fin n) K) L) p))) = _
 rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
   LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
 rfl

theorem pq_comm {D : Fin n → Derivation K L L} (hD : ∀ i p, D i ((algebraMap (MvPolynomial (Fin n) K) L) p) = (algebraMap (MvPolynomial (Fin n) K) L) (pderiv i p))
   (i j : Fin n) (v : L) : D i (D j v) = D j (D i v) := by
 obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) K) v
 have h1 : ⁅(pderiv i : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
     (pderiv j : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))⁆ =
     (0 : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)) := by
   refine derivation_ext fun k => ?_
   rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
   split_ifs <;> simp
 have h0 : ∀ p, ⁅D i, D j⁆ ((algebraMap (MvPolynomial (Fin n) K) L) p) = 0 := by
   intro p
   rw [Derivation.commutator_apply, hD, hD, hD, hD, ← map_sub, ← Derivation.commutator_apply, h1]
   simp
 have h2 := Derivation.leibniz_div ⁅D i, D j⁆ ((algebraMap (MvPolynomial (Fin n) K) L) a) ((algebraMap (MvPolynomial (Fin n) K) L) b)
 rw [h0, h0, smul_zero, smul_zero, sub_zero, smul_zero, Derivation.commutator_apply] at h2
 exact sub_eq_zero.1 h2

omit [Algebra K L] [IsScalarTower K (MvPolynomial (Fin n) K) L] in
variable (L) in
theorem pq_ne {Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0) : (algebraMap (MvPolynomial (Fin n) K) L) Q ≠ 0 := fun h =>
 hQ (IsFractionRing.injective (MvPolynomial (Fin n) K) L (by rw [h, map_zero]))

variable (L) in
theorem pq_ops {Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0) (s : K) :
   ∃ x d : Fin n → Module.End K L, (∀ i j, x i * x j = x j * x i) ∧
     (∀ i j, d i * d j = d j * d i) ∧
     (∀ i j, d i * x j = x j * d i + if i = j then 1 else 0) ∧
     (∀ i v, x i v = (algebraMap (MvPolynomial (Fin n) K) L) (X i) * v) ∧
     ∀ i p (z : ℤ), d i ((algebraMap (MvPolynomial (Fin n) K) L) p * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ z) =
       (algebraMap (MvPolynomial (Fin n) K) L) (pa_step Q (s + z) (Sum.inr i) p) * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ (z - 1) := by
 obtain ⟨D, hD⟩ := pq_der (K := K) (L := L) (n := n)
 have hq := pq_ne L hQ
 have hc := pq_comm hD
 obtain ⟨G, hG⟩ : ∃ G : Fin n → L, ∀ i, G i = s • ((algebraMap (MvPolynomial (Fin n) K) L) (pderiv i Q) * ((algebraMap (MvPolynomial (Fin n) K) L) Q)⁻¹) :=
   ⟨_, fun _ => rfl⟩
 have hDG : ∀ i j, D i (G j) = D j (G i) := by
   intro i j
   have h := hc i j ((algebraMap (MvPolynomial (Fin n) K) L) Q)
   rw [hD, hD, hD, hD] at h
   rw [hG, hG, (D i).map_smul, (D j).map_smul, (D i).leibniz, (D j).leibniz, (D i).leibniz_inv,
     (D j).leibniz_inv, hD, hD, hD, hD, h]
   refine congrArg (s • ·) ?_
   simp only [smul_eq_mul]
   ring
 refine ⟨fun i => LinearMap.mulLeft K ((algebraMap (MvPolynomial (Fin n) K) L) (X i)),
   fun i => ((D i : L →ₗ[K] L) + LinearMap.mulLeft K (G i)), fun i j => LinearMap.ext fun v => ?_,
   fun i j => LinearMap.ext fun v => ?_, fun i j => ?_, fun i v => rfl, fun i p z => ?_⟩
 · change (algebraMap (MvPolynomial (Fin n) K) L) (X i) * ((algebraMap (MvPolynomial (Fin n) K) L) (X j) * v) = (algebraMap (MvPolynomial (Fin n) K) L) (X j) * ((algebraMap (MvPolynomial (Fin n) K) L) (X i) * v)
   ring
 · change D i (D j v + G j * v) + G i * (D j v + G j * v) =
     D j (D i v + G i * v) + G j * (D i v + G i * v)
   rw [(D i).map_add, (D j).map_add, (D i).leibniz, (D j).leibniz, hDG i j, hc i j v]
   simp only [smul_eq_mul]
   ring
 · by_cases h : i = j
   · subst h
     rw [if_pos rfl]
     refine LinearMap.ext fun v => ?_
     change D i ((algebraMap (MvPolynomial (Fin n) K) L) (X i) * v) + G i * ((algebraMap (MvPolynomial (Fin n) K) L) (X i) * v) = (algebraMap (MvPolynomial (Fin n) K) L) (X i) * (D i v + G i * v) + v
     rw [(D i).leibniz, hD, pderiv_X_self, map_one]
     simp only [smul_eq_mul]
     ring
   · rw [if_neg h, add_zero]
     refine LinearMap.ext fun v => ?_
     change D i ((algebraMap (MvPolynomial (Fin n) K) L) (X j) * v) + G i * ((algebraMap (MvPolynomial (Fin n) K) L) (X j) * v) = (algebraMap (MvPolynomial (Fin n) K) L) (X j) * (D i v + G i * v)
     rw [(D i).leibniz, hD, pderiv_X_of_ne (fun e => h e.symm), map_zero]
     simp only [smul_eq_mul]
     ring
 · change D i ((algebraMap (MvPolynomial (Fin n) K) L) p * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ z) + G i * ((algebraMap (MvPolynomial (Fin n) K) L) p * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ z) = _
   rw [(D i).leibniz, (D i).leibniz_zpow, hD, hD, hG, zpow_sub_one₀ hq]
   simp only [pa_step, smul_eq_mul, zsmul_eq_mul, map_add, map_mul, pq_C, Algebra.smul_def,
     map_intCast]
   linear_combination (-((algebraMap (MvPolynomial (Fin n) K) L) (pderiv i p) * (algebraMap (MvPolynomial (Fin n) K) L) Q ^ z)) * mul_inv_cancel₀ hq

theorem pq_K [CharZero K] {Q : MvPolynomial (Fin n) K} (hQ : Q ≠ 0) (s : K) :
   ∃ (j M : ℕ) (c : List (Fin n ⊕ Fin n) →₀ K), 1 ≤ M ∧ (∀ w ∈ c.support, w.length ≤ M) ∧
     ∑ w ∈ c.support, C (c w) * pa_num Q (s + (((j + 1 : ℕ) : ℤ) : K)) w * Q ^ (M - w.length) =
       Q ^ (M - 1) := by
 let L := FractionRing (MvPolynomial (Fin n) K)
 obtain ⟨x, d, hxx, hdd, hdx, hx, hd⟩ := pq_ops L hQ s
 have hq : algebraMap _ L Q ≠ 0 := pq_ne L hQ
 have key := pa_abs x d hxx hdd hdx (fun j : ℕ => algebraMap _ L Q ^ (j : ℤ)) (fun j => by
   have h := pq_span (d := d) hx Q (algebraMap _ L Q ^ (j : ℤ))
   have e : algebraMap _ L Q ^ ((j + 1 : ℕ) : ℤ) =
       algebraMap _ L Q * algebraMap _ L Q ^ (j : ℤ) := by
     rw [Nat.cast_succ, zpow_add_one₀ hq, mul_comm]
   rw [e]
   exact h) ((2 * Q.totalDegree + 2) ^ n) (fun J k hJ hk => by
   obtain ⟨U, h1, h2, h3⟩ := pq_U (L := L) (n := n) (K := K) (k * (2 * Q.totalDegree + 1))
     (algebraMap _ L Q ^ (-(k : ℤ)))
   refine ⟨U, h1, h2.trans ?_, fun j hj w hw => ?_⟩
   · rw [← mul_pow]
     refine Nat.pow_le_pow_left ?_ n
     nlinarith
   · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hw
     have e : algebraMap _ L (pa_num Q (s + ((j : ℤ) : K)) w) *
         algebraMap _ L Q ^ ((j : ℤ) - w.length) =
         algebraMap _ L (pa_num Q (s + ((j : ℤ) : K)) w * Q ^ (j + r)) *
           algebraMap _ L Q ^ (-(k : ℤ)) := by
       rw [map_mul, map_pow, mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]
       congr 2
       rw [hr]
       push_cast
       ring
     rw [pq_word hq hx hd, e]
     refine h3 _ ((totalDegree_mul _ _).trans ?_)
     have a1 := pq_ndeg Q (s + ((j : ℤ) : K)) w
     have a2 := totalDegree_pow Q (j + r)
     have a3 : (j + r) * Q.totalDegree ≤ (k + r) * Q.totalDegree :=
       Nat.mul_le_mul_right _ (by omega)
     have a4 : w.length * (Q.totalDegree + 1) + (k + r) * Q.totalDegree ≤
         k * (2 * Q.totalDegree + 1) := by
       rw [hr]
       nlinarith
     omega)
 obtain ⟨j, hj⟩ := key
 rw [Finsupp.mem_span_range_iff_exists_finsupp] at hj
 obtain ⟨c, hc⟩ := hj
 have hc' : ∑ w ∈ c.support, c w • (w.map (Sum.elim x d)).prod
     (algebraMap _ L Q ^ ((j + 1 : ℕ) : ℤ)) = algebraMap _ L Q ^ (j : ℤ) := hc
 have hM : ∀ w ∈ c.support, w.length ≤ c.support.sup List.length + 1 := fun w hw =>
   (Finset.le_sup (f := List.length) hw).trans (Nat.le_succ _)
 refine ⟨j, c.support.sup List.length + 1, c, Nat.le_add_left _ _, hM, ?_⟩
 generalize c.support.sup List.length = S at hM ⊢
 apply IsFractionRing.injective (MvPolynomial (Fin n) K) L
 have h1 : ∀ w ∈ c.support, algebraMap _ L (C (c w) * pa_num Q (s + (((j + 1 : ℕ) : ℤ) : K)) w *
     Q ^ (S + 1 - w.length)) = (c w • (w.map (Sum.elim x d)).prod
     (algebraMap _ L Q ^ ((j + 1 : ℕ) : ℤ))) * algebraMap _ L Q ^ ((S : ℤ) - j) := by
   intro w hw
   have e : algebraMap _ L Q ^ (S + 1 - w.length) = algebraMap _ L Q ^
       (((j + 1 : ℕ) : ℤ) - w.length) * algebraMap _ L Q ^ ((S : ℤ) - j) := by
     rw [← zpow_add₀ hq, ← zpow_natCast, Nat.cast_sub (hM w hw)]
     congr 1
     push_cast
     ring
   rw [pq_word hq hx hd, map_mul, map_mul, map_pow, pq_C, Algebra.smul_def, e]
   ring
 rw [map_sum, Finset.sum_congr rfl h1, ← Finset.sum_mul, hc', map_pow, ← zpow_natCast,
   ← zpow_add₀ hq, Nat.add_sub_cancel]
 congr 1
 ring

end PQ

theorem lts_bern {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : Q ≠ 0) :
   ∃ (b : Polynomial ℝ) (M : ℕ) (W : List (Polynomial ℝ × List (Fin n ⊕ Fin n))),
     b ≠ 0 ∧ 1 ≤ M ∧ (∀ w ∈ W, w.2.length ≤ M) ∧
     ∀ t : ℝ, (W.map fun w =>
         MvPolynomial.C (w.1.eval t) * pa_num Q t w.2 * Q ^ (M - w.2.length)).sum =
       MvPolynomial.C (b.eval t) * Q ^ (M - 1) := by
 let A := Polynomial ℝ
 let K := FractionRing A
 have hi : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
 have : CharZero K := charZero_of_injective_algebraMap hi
 let q : MvPolynomial (Fin n) A := MvPolynomial.map Polynomial.C Q
 have hqK : MvPolynomial.map (algebraMap A K) q ≠ 0 := fun h => hQ
   (MvPolynomial.map_injective _ Polynomial.C_injective
     (MvPolynomial.map_injective _ hi (by rw [h, map_zero, map_zero])))
 obtain ⟨j, M, c, hM, hl, hs⟩ := pq_K hqK (algebraMap A K Polynomial.X)
 obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) c.support c
 have he : ∀ w, ∃ a : A, w ∈ c.support → algebraMap A K a = algebraMap A K (b : A) * c w := by
   intro w
   by_cases hw : w ∈ c.support
   · obtain ⟨a, ha⟩ := hb w hw
     exact ⟨a, fun _ => by rw [ha, Algebra.smul_def]⟩
   · exact ⟨0, fun h => absurd h hw⟩
 choose e he using he
 have hA : ∑ w ∈ c.support, MvPolynomial.C (e w) *
     pa_num q (Polynomial.X + (((j + 1 : ℕ) : ℤ) : A)) w * q ^ (M - w.length) =
     MvPolynomial.C (b : A) * q ^ (M - 1) := by
   apply MvPolynomial.map_injective _ hi
   rw [map_sum, map_mul, map_pow, ← hs, MvPolynomial.map_C, Finset.mul_sum]
   refine Finset.sum_congr rfl fun w hw => ?_
   rw [map_mul, map_mul, map_pow, MvPolynomial.map_C, he w hw, pq_map, map_add, map_intCast,
     MvPolynomial.C_mul]
   ring
 let r : ℝ := (j + 1 : ℕ)
 refine ⟨(b : A).comp (Polynomial.X + Polynomial.C (-r)), M,
   c.support.toList.map fun w => ((e w).comp (Polynomial.X + Polynomial.C (-r)), w),
   Polynomial.comp_X_add_C_ne_zero_iff.2 (nonZeroDivisors.coe_ne_zero b), hM, ?_, fun t => ?_⟩
 · intro w hw
   obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
   exact hl v (Finset.mem_toList.1 hv)
 · have h := congrArg (MvPolynomial.map (Polynomial.evalRingHom (t + -r))) hA
   have h1 : MvPolynomial.map (Polynomial.evalRingHom (t + -r)) q = Q := by
     have h2 : (Polynomial.evalRingHom (t + -r)).comp Polynomial.C = RingHom.id ℝ :=
       RingHom.ext fun a => Polynomial.eval_C
     rw [MvPolynomial.map_map, h2, MvPolynomial.map_id]
   have h3 : Polynomial.evalRingHom (t + -r) (Polynomial.X + (((j + 1 : ℕ) : ℤ) : A)) = t := by
     rw [map_add, map_intCast, Polynomial.coe_evalRingHom, Polynomial.eval_X, Int.cast_natCast]
     exact neg_add_cancel_right t r
   rw [map_sum, map_mul, map_pow, MvPolynomial.map_C, h1] at h
   rw [List.map_map, Finset.sum_map_toList, Polynomial.eval_comp, Polynomial.eval_add,
     Polynomial.eval_X, Polynomial.eval_C]
   refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) h
   rw [map_mul, map_mul, map_pow, MvPolynomial.map_C, pq_map, h1, h3]
   simp only [Function.comp_apply, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
     Polynomial.eval_C, Polynomial.coe_evalRingHom]


end P6_A2

noncomputable section P6_B1
section StepFour
open MeasureTheory Set
open ENNReal (ofReal)
open MvPolynomial (eval)
open scoped ENNReal

theorem pb4_rpow_le {y : ℝ} (hy : 0 < y) (τ η : ℝ) (hη : 0 ≤ η) :
   y ^ τ ≤ y ^ (τ - η) + y ^ (τ + η) := by
 have h1 : 0 < y ^ (τ - η) := Real.rpow_pos_of_pos hy _
 have h2 : 0 < y ^ (τ + η) := Real.rpow_pos_of_pos hy _
 rcases le_total 1 y with h | h
 · have h3 : y ^ τ ≤ y ^ (τ + η) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
   linarith
 · have h3 : y ^ τ ≤ y ^ (τ - η) := Real.rpow_le_rpow_of_exponent_ge hy h (by linarith)
   linarith

theorem pb4_log_le {y : ℝ} (hy : 0 < y) (τ η : ℝ) (hη : 0 < η) :
   |Real.log y| * y ^ τ ≤ (y ^ (τ - η) + y ^ (τ + η)) / η := by
 have h0 : 0 < y ^ τ := Real.rpow_pos_of_pos hy _
 have h1 : 0 < y ^ (-η) := Real.rpow_pos_of_pos hy _
 have h2 : 0 < y ^ η := Real.rpow_pos_of_pos hy _
 have h3 : Real.log y ≤ y ^ η / η := Real.log_le_rpow_div hy.le hη
 have h4 : -Real.log y ≤ y ^ (-η) / η := by
   have h5 := Real.log_le_rpow_div (inv_pos.2 hy).le hη
   rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at h5
   exact h5
 have h6 : 0 < y ^ η / η := div_pos h2 hη
 have h7 : 0 < y ^ (-η) / η := div_pos h1 hη
 have h8 : |Real.log y| ≤ (y ^ (-η) + y ^ η) / η := by
   rw [add_div, abs_le]
   constructor <;> linarith
 have h9 : (y ^ (τ - η) + y ^ (τ + η)) / η = (y ^ (-η) + y ^ η) / η * y ^ τ := by
   rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_add hy]
   ring
 rw [h9]
 exact mul_le_mul_of_nonneg_right h8 h0.le

theorem pb4_prod_le_sum (d : ℕ) (hd : 1 ≤ d) (s : Multiset ℝ≥0∞) (hs : Multiset.card s ≤ d) :
   s.prod ≤ 1 + (s.map fun v => v ^ d).sum := by
 have hd0 : (d : ℝ) ≠ 0 := by
   have : 0 < d := hd
   positivity
 obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = 1 + (s.map fun v => v ^ d).sum := ⟨_, rfl⟩
 have h1S : 1 ≤ S := by rw [hS]; exact le_self_add
 have hv : ∀ v ∈ s, v ≤ S ^ (1 / (d : ℝ)) := by
   intro v hv
   have h1 : v ^ d ≤ S := by
     rw [hS]
     refine le_trans ?_ le_add_self
     exact Multiset.single_le_sum (fun _ _ => by simp) _
       (Multiset.mem_map_of_mem (fun v : ℝ≥0∞ => v ^ d) hv)
   calc v = (v ^ (d : ℝ)) ^ (1 / (d : ℝ)) := by
           rw [← ENNReal.rpow_mul, mul_one_div_cancel hd0, ENNReal.rpow_one]
     _ ≤ S ^ (1 / (d : ℝ)) := by
           rw [ENNReal.rpow_natCast]
           exact ENNReal.rpow_le_rpow h1 (by positivity)
 have h1c : 1 ≤ S ^ (1 / (d : ℝ)) := by
   calc (1 : ℝ≥0∞) = 1 ^ (1 / (d : ℝ)) := (ENNReal.one_rpow _).symm
     _ ≤ _ := ENNReal.rpow_le_rpow h1S (by positivity)
 calc s.prod ≤ (S ^ (1 / (d : ℝ))) ^ Multiset.card s := Multiset.prod_le_pow_card s _ hv
   _ ≤ (S ^ (1 / (d : ℝ))) ^ d := pow_le_pow_right₀ h1c hs
   _ = S := by
       rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd0, ENNReal.rpow_one]
   _ = _ := hS

theorem pb4_neg_anti {a b : ℝ≥0∞} (h : a ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) :
   b ^ (-θ) ≤ a ^ (-θ) := by
 rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
 exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h hθ)

noncomputable def pb4_w (t : ℝ) : ℝ≥0∞ := ofReal (1 + t ^ 2)⁻¹

theorem pb4_w_meas : Measurable pb4_w := by
 unfold pb4_w
 exact ENNReal.measurable_ofReal.comp (((measurable_id.pow_const 2).const_add 1).inv)

theorem pb4_w_le (t : ℝ) : pb4_w t ≤ 1 := by
 unfold pb4_w
 rw [← ENNReal.ofReal_one]
 exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]))

theorem pb4_w_ne (t : ℝ) : pb4_w t ≠ 0 := by
 unfold pb4_w
 have h : 0 < (1 + t ^ 2)⁻¹ := by positivity
 exact (ENNReal.ofReal_pos.2 h).ne'

theorem pb4_w_int : ∫⁻ t, pb4_w t < ⊤ := by
 unfold pb4_w
 exact Integrable.lintegral_lt_top integrable_inv_one_add_sq

noncomputable def pb4_G : ℝ → ℝ≥0∞ :=
 (Ioc (0 : ℝ) 1).indicator fun y => ofReal (y ^ (-(1 / 2) : ℝ))

theorem pb4_G_meas : Measurable pb4_G := by
 unfold pb4_G
 refine Measurable.indicator ?_ measurableSet_Ioc
 exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(1 / 2) : ℝ))

theorem pb4_G_int : ∫⁻ y, pb4_G y < ⊤ := by
 unfold pb4_G
 rw [lintegral_indicator measurableSet_Ioc]
 have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
   intervalIntegral.intervalIntegrable_rpow' (by norm_num)
 have h2 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) (Ioc 0 1) volume := h.1
 exact Integrable.lintegral_lt_top h2

theorem pb4_sing (y θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hy : y ≠ 0) :
   ofReal |y| ^ (-θ) ≤ 1 + (pb4_G y + pb4_G (-y)) := by
 rcases le_total 1 |y| with h | h
 · have h2 : (1 : ℝ≥0∞) ≤ ofReal |y| := by
     rw [← ENNReal.ofReal_one]
     exact ENNReal.ofReal_le_ofReal h
   calc ofReal |y| ^ (-θ) ≤ ofReal |y| ^ (0 : ℝ) :=
         ENNReal.rpow_le_rpow_of_exponent_le h2 (by linarith)
     _ = 1 := ENNReal.rpow_zero
     _ ≤ _ := le_self_add
 · have h2 : ofReal |y| ≤ 1 := by
     rw [← ENNReal.ofReal_one]
     exact ENNReal.ofReal_le_ofReal h
   have hpos : 0 < |y| := abs_pos.2 hy
   have h3 : ofReal |y| ^ (-θ) ≤ ofReal (|y| ^ (-(1 / 2) : ℝ)) := by
     rw [← ENNReal.ofReal_rpow_of_pos hpos]
     exact ENNReal.rpow_le_rpow_of_exponent_ge h2 (by linarith)
   refine h3.trans (le_trans ?_ le_add_self)
   rcases lt_or_gt_of_ne hy with hneg | hp
   · have h4 : pb4_G (-y) = ofReal (|y| ^ (-(1 / 2) : ℝ)) := by
       unfold pb4_G
       rw [abs_of_neg hneg] at h ⊢
       exact Set.indicator_of_mem (show -y ∈ Ioc (0 : ℝ) 1 from ⟨by linarith, h⟩) _
     rw [h4]
     exact le_add_self
   · have h4 : pb4_G y = ofReal (|y| ^ (-(1 / 2) : ℝ)) := by
       unfold pb4_G
       rw [abs_of_pos hp] at h ⊢
       exact Set.indicator_of_mem (show y ∈ Ioc (0 : ℝ) 1 from ⟨hp, h⟩) _
     rw [h4]
     exact le_self_add

noncomputable def pb4_K : ℝ≥0∞ :=
 1 + ((∫⁻ t, pb4_w t) + ((∫⁻ y, pb4_G y) + ∫⁻ y, pb4_G y))

theorem pb4_K_lt : pb4_K < ⊤ := by
 unfold pb4_K
 have h1 := pb4_w_int
 have h2 := pb4_G_int
 exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.2
   ⟨h1, ENNReal.add_lt_top.2 ⟨h2, h2⟩⟩⟩

theorem pb4_one_root (z : ℂ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
   ∫⁻ t : ℝ, ofReal ‖(t : ℂ) - z‖ ^ (-θ) * pb4_w t ≤ pb4_K := by
 have hsub : Measurable fun t : ℝ => t - z.re := measurable_id.sub_const _
 have hG1 : Measurable fun t : ℝ => pb4_G (t - z.re) := pb4_G_meas.comp hsub
 have hG2 : Measurable fun t : ℝ => pb4_G (-(t - z.re)) := pb4_G_meas.comp hsub.neg
 have hae : ∀ᵐ t : ℝ, t ≠ z.re := by
   have : ({z.re} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
     rw [mem_ae_iff, compl_compl]
     exact Real.volume_singleton
   filter_upwards [this] with t ht
   simpa using ht
 have hle : ∀ᵐ t : ℝ, ofReal ‖(t : ℂ) - z‖ ^ (-θ) * pb4_w t ≤
     pb4_w t + (pb4_G (t - z.re) + pb4_G (-(t - z.re))) := by
   filter_upwards [hae] with t ht
   have h2 : |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
     have := Complex.abs_re_le_norm ((t : ℂ) - z)
     simpa using this
   have h3 : ofReal ‖(t : ℂ) - z‖ ^ (-θ) ≤
       1 + (pb4_G (t - z.re) + pb4_G (-(t - z.re))) :=
     (pb4_neg_anti (ENNReal.ofReal_le_ofReal h2) h0).trans
       (pb4_sing _ θ h0 h1 (sub_ne_zero.2 ht))
   calc ofReal ‖(t : ℂ) - z‖ ^ (-θ) * pb4_w t
       ≤ (1 + (pb4_G (t - z.re) + pb4_G (-(t - z.re)))) * pb4_w t := mul_le_mul' h3 le_rfl
     _ = pb4_w t + (pb4_G (t - z.re) + pb4_G (-(t - z.re))) * pb4_w t := by
         rw [add_mul, one_mul]
     _ ≤ pb4_w t + (pb4_G (t - z.re) + pb4_G (-(t - z.re))) * 1 :=
         add_le_add le_rfl (mul_le_mul' le_rfl (pb4_w_le t))
     _ = _ := by rw [mul_one]
 refine (lintegral_mono_ae hle).trans ?_
 rw [lintegral_add_left pb4_w_meas, lintegral_add_left hG1]
 have e1 : ∫⁻ t : ℝ, pb4_G (t - z.re) = ∫⁻ y, pb4_G y :=
   lintegral_sub_right_eq_self pb4_G z.re
 have e2 : ∫⁻ t : ℝ, pb4_G (-(t - z.re)) = ∫⁻ y, pb4_G y := by
   rw [lintegral_sub_right_eq_self (fun y => pb4_G (-y)) z.re]
   exact lintegral_neg_eq_self pb4_G
 rw [e1, e2]
 unfold pb4_K
 exact le_add_self

theorem pb4_term_meas (z : ℂ) (θ : ℝ) :
   Measurable fun t : ℝ => ofReal ‖(t : ℂ) - z‖ ^ (-θ) := by
 have h : Continuous fun t : ℝ => ‖(t : ℂ) - z‖ :=
   (Complex.continuous_ofReal.sub continuous_const).norm
 exact (ENNReal.measurable_ofReal.comp h.measurable).pow_const (-θ)

theorem pb4_roots (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (s : Multiset ℂ) :
   ∫⁻ t : ℝ, (1 + (s.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-θ)).sum) * pb4_w t ≤
     pb4_K * (1 + (Multiset.card s : ℝ≥0∞)) := by
 induction s using Multiset.induction_on with
 | empty =>
   simp only [Multiset.map_zero, Multiset.sum_zero, add_zero, one_mul, Multiset.card_zero,
     Nat.cast_zero, mul_one]
   unfold pb4_K
   exact le_trans le_self_add le_add_self
 | cons a s ih =>
   have h2 : ∀ t : ℝ,
       (1 + ((a ::ₘ s).map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-θ)).sum) * pb4_w t =
       ofReal ‖(t : ℂ) - a‖ ^ (-θ) * pb4_w t +
       (1 + (s.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-θ)).sum) * pb4_w t := by
     intro t
     rw [Multiset.map_cons, Multiset.sum_cons]
     ring
   rw [lintegral_congr h2, lintegral_add_left
     (f := fun t : ℝ => ofReal ‖(t : ℂ) - a‖ ^ (-θ) * pb4_w t)
     ((pb4_term_meas a θ).mul pb4_w_meas)]
   refine (add_le_add (pb4_one_root a θ h0 h1) ih).trans (le_of_eq ?_)
   rw [Multiset.card_cons]
   push_cast
   ring

theorem pb4_prod_rpow (ε x : ℝ) (s : Multiset ℂ) :
   ofReal ‖(s.map fun z => (x : ℂ) - z).prod‖ ^ (-ε) =
     (s.map fun z => ofReal ‖(x : ℂ) - z‖ ^ (-ε)).prod := by
 induction s using Multiset.induction_on with
 | empty => simp
 | cons a s ih =>
   rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul,
     ENNReal.ofReal_mul (norm_nonneg _),
     ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ih]

theorem pb4_one_var (d : ℕ) (q : Polynomial ℝ) (hq : q.natDegree ≤ d) (hq0 : q ≠ 0) (ε : ℝ)
   (h0 : 0 ≤ ε) (h1 : ((d + 1 : ℕ) : ℝ) * ε ≤ 1 / 2) :
   ∫⁻ t : ℝ, ofReal |q.eval t| ^ (-ε) * pb4_w t ≤
     ofReal |q.leadingCoeff| ^ (-ε) * (pb4_K * (1 + (d : ℝ≥0∞))) := by
 obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℂ, Q = q.map Complex.ofRealHom := ⟨_, rfl⟩
 have hdeg : Q.natDegree ≤ d := by
   rw [hQ]
   exact Polynomial.natDegree_map_le.trans hq
 have hlead : Q.leadingCoeff = (q.leadingCoeff : ℂ) := by
   rw [hQ, Polynomial.leadingCoeff_map]
   rfl
 have hev : ∀ t : ℝ, |q.eval t| = ‖Q.eval (t : ℂ)‖ := by
   intro t
   have h : Q.eval (t : ℂ) = ((q.eval t : ℝ) : ℂ) := by
     rw [hQ, Polynomial.eval_map]
     exact Polynomial.eval₂_at_apply Complex.ofRealHom t
   rw [h, Complex.norm_real, Real.norm_eq_abs]
 have hcard : Multiset.card Q.roots ≤ d := (Polynomial.card_roots' Q).trans hdeg
 obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((d + 1 : ℕ) : ℝ) * ε := ⟨_, rfl⟩
 have hθ0 : 0 ≤ θ := by
   rw [hθ]
   exact mul_nonneg (Nat.cast_nonneg _) h0
 have hcne : ofReal |q.leadingCoeff| ^ (-ε) ≠ ⊤ := by
   have h2 : 0 < |q.leadingCoeff| := abs_pos.2 (Polynomial.leadingCoeff_ne_zero.2 hq0)
   rw [ENNReal.ofReal_rpow_of_pos h2]
   exact ENNReal.ofReal_ne_top
 have hpt : ∀ t : ℝ, ofReal |q.eval t| ^ (-ε) * pb4_w t ≤
     ofReal |q.leadingCoeff| ^ (-ε) *
       ((1 + (Q.roots.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-θ)).sum) * pb4_w t) := by
   intro t
   have h2 : ofReal |q.eval t| ^ (-ε) = ofReal |q.leadingCoeff| ^ (-ε) *
       (Q.roots.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-ε)).prod := by
     rw [hev t, (IsAlgClosed.splits Q).eval_eq_prod_roots (t : ℂ), norm_mul,
       ENNReal.ofReal_mul (norm_nonneg _),
       ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
       pb4_prod_rpow, hlead, Complex.norm_real, Real.norm_eq_abs]
   have h3 : (Q.roots.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-ε)).prod ≤
       1 + (Q.roots.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-θ)).sum := by
     have h4 := pb4_prod_le_sum (d + 1) (Nat.le_add_left 1 d)
       (Q.roots.map fun z => ofReal ‖(t : ℂ) - z‖ ^ (-ε))
       (by rw [Multiset.card_map]; omega)
     rw [Multiset.map_map] at h4
     have h5 : ((fun v : ℝ≥0∞ => v ^ (d + 1)) ∘ fun z : ℂ =>
         ofReal ‖(t : ℂ) - z‖ ^ (-ε)) =
         fun z : ℂ => ofReal ‖(t : ℂ) - z‖ ^ (-θ) := by
       funext z
       show (ofReal ‖(t : ℂ) - z‖ ^ (-ε)) ^ (d + 1) = _
       rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
       congr 1
       rw [hθ]
       ring
     rw [h5] at h4
     exact h4
   rw [h2, mul_assoc]
   exact mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
 refine (lintegral_mono_ae (Filter.Eventually.of_forall hpt)).trans ?_
 rw [lintegral_const_mul' _ _ hcne]
 refine mul_le_mul' le_rfl ((pb4_roots θ hθ0 (by rw [hθ]; exact h1) Q.roots).trans ?_)
 refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
 exact_mod_cast hcard

theorem pb4_F_meas {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (ε : ℝ) :
   Measurable fun x : Fin n → ℝ =>
     ofReal |eval x P| ^ (-ε) * ∏ i, pb4_w (x i) := by
 have h1 : Continuous fun x : Fin n → ℝ => |eval x P| :=
   (MvPolynomial.continuous_eval P).abs
 have h2 : Measurable fun x : Fin n → ℝ => ofReal |eval x P| ^ (-ε) :=
   (ENNReal.measurable_ofReal.comp h1.measurable).pow_const (-ε)
 have h3 : Measurable fun x : Fin n → ℝ => ∏ i, pb4_w (x i) :=
   Finset.measurable_prod _ fun i _ => pb4_w_meas.comp (measurable_pi_apply i)
 exact h2.mul h3

theorem pb4_cons (n : ℕ) : MeasurePreserving
   (fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ)) := by
 have h : MeasurePreserving
     (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
     (volume : Measure (ℝ × (Fin n → ℝ))) (volume : Measure (Fin (n + 1) → ℝ)) :=
   (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
 have h2 : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm) =
     fun z : ℝ × (Fin n → ℝ) => (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) := by
   funext z i
   refine Fin.cases ?_ (fun j => ?_) i <;>
     simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
 rwa [h2] at h

theorem pb4_strong (n : ℕ) : ∀ P : MvPolynomial (Fin n) ℝ, P ≠ 0 →
   ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
     ∫⁻ x : Fin n → ℝ, ofReal |eval x P| ^ (-ε) * ∏ i, pb4_w (x i)
       < ⊤ := by
 induction n with
 | zero =>
   intro P hP
   refine ⟨1, one_pos, fun ε _ _ => ?_⟩
   obtain ⟨e, hvol⟩ : ∃ e : Fin 0 → ℝ, (volume : Measure (Fin 0 → ℝ)) = Measure.dirac e :=
     ⟨_, Measure.volume_pi_eq_dirac isEmptyElim⟩
   rw [hvol, lintegral_dirac' _ (pb4_F_meas P ε)]
   have hc : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
   have hc0 : P.coeff 0 ≠ 0 := by
     intro h
     apply hP
     rw [hc, h, MvPolynomial.C_0]
   have hev : eval e P = P.coeff 0 := by
     conv_lhs => rw [hc]
     exact MvPolynomial.eval_C _
   rw [hev, Fin.prod_univ_zero, mul_one, ENNReal.ofReal_rpow_of_pos (abs_pos.2 hc0)]
   exact ENNReal.ofReal_lt_top
 | succ n ih =>
   intro P hP
   obtain ⟨p, hp⟩ : ∃ p : Polynomial (MvPolynomial (Fin n) ℝ),
       p = MvPolynomial.finSuccEquiv ℝ n P := ⟨_, rfl⟩
   have hp0 : p ≠ 0 := by
     intro h
     apply hP
     apply (MvPolynomial.finSuccEquiv ℝ n).injective
     rw [← hp, h, map_zero]
   have hl0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
   obtain ⟨ε₁, hε₁, hI⟩ := ih p.leadingCoeff hl0
   obtain ⟨d, hd⟩ : ∃ d : ℕ, d = p.natDegree := ⟨_, rfl⟩
   have hdpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
   refine ⟨min ε₁ (1 / 2 / ((d + 1 : ℕ) : ℝ)), lt_min hε₁ (by positivity), ?_⟩
   intro ε hε hle
   have hεd : ((d + 1 : ℕ) : ℝ) * ε ≤ 1 / 2 := by
     have h := hle.trans (min_le_right _ _)
     rw [le_div_iff₀ hdpos] at h
     linarith
   have hFm := pb4_F_meas P ε
   have hstep : ∀ z : ℝ × (Fin n → ℝ),
       ofReal |eval (Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) P| ^ (-ε) *
         ∏ i, pb4_w ((Fin.cons z.1 z.2 : Fin (n + 1) → ℝ) i) =
       (ofReal |(p.map (eval z.2)).eval z.1| ^ (-ε) * pb4_w z.1) *
         ∏ i, pb4_w (z.2 i) := by
     intro z
     rw [MvPolynomial.eval_eq_eval_mv_eval', ← hp, Fin.prod_univ_succ]
     simp only [Fin.cons_zero, Fin.cons_succ]
     ring
   refine lt_of_eq_of_lt (((pb4_cons n).lintegral_comp hFm).symm.trans
     (lintegral_congr hstep)) ?_
   rw [Measure.volume_eq_prod, lintegral_prod_symm' _
     (Eq.mp (congrArg (fun F : ℝ × (Fin n → ℝ) → ℝ≥0∞ => Measurable F) (funext hstep))
       (hFm.comp (pb4_cons n).measurable))]
   obtain ⟨K, hK⟩ : ∃ K : ℝ≥0∞, K = pb4_K * (1 + (d : ℝ≥0∞)) := ⟨_, rfl⟩
   have hKt : K < ⊤ := by
     rw [hK]
     exact ENNReal.mul_lt_top pb4_K_lt
       (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.natCast_lt_top d⟩)
   have hK0 : K ≠ 0 := by
     have h1 : (1 : ℝ≥0∞) ≤ K := by
       rw [hK]
       unfold pb4_K
       calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
         _ ≤ _ := mul_le_mul' le_self_add le_self_add
     intro h
     rw [h] at h1
     exact absurd h1 (by simp)
   have hinner : ∀ y : Fin n → ℝ,
       ∫⁻ t : ℝ, (ofReal |(p.map (eval y)).eval t| ^ (-ε) * pb4_w t) *
         ∏ i, pb4_w (y i) ≤
       K * (ofReal |eval y p.leadingCoeff| ^ (-ε) *
         ∏ i, pb4_w (y i)) := by
     intro y
     have hW0 : ∏ i, pb4_w (y i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pb4_w_ne _
     have hWt : ∏ i, pb4_w (y i) ≠ ⊤ :=
       ((Finset.prod_le_one' fun i _ => pb4_w_le (y i)).trans_lt ENNReal.one_lt_top).ne
     by_cases hy : eval y p.leadingCoeff = 0
     · rw [hy, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
         ENNReal.top_mul hW0, ENNReal.mul_top hK0]
       exact le_top
     · have hld : (p.map (eval y)).leadingCoeff =
           eval y p.leadingCoeff :=
         Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hy
       have hne : p.map (eval y) ≠ 0 := by
         intro h
         rw [h, Polynomial.leadingCoeff_zero] at hld
         exact hy hld.symm
       have hdeg : (p.map (eval y)).natDegree ≤ d := by
         rw [hd]
         exact Polynomial.natDegree_map_le
       have h1 := pb4_one_var d _ hdeg hne ε hε.le hεd
       rw [hld, ← hK] at h1
       rw [lintegral_mul_const' _ _ hWt]
       refine (mul_le_mul' h1 le_rfl).trans (le_of_eq ?_)
       ring
   refine (lintegral_mono_ae (Filter.Eventually.of_forall hinner)).trans_lt ?_
   rw [lintegral_const_mul' _ _ hKt.ne]
   exact ENNReal.mul_lt_top hKt (hI ε hε (hle.trans (min_le_left _ _)))

theorem pb4_integrable {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
   ∃ ε : ℝ, 0 < ε ∧
     ∫⁻ x : Fin n → ℝ, (ofReal |eval x P|) ^ (-ε) *
       ∏ i, ofReal (1 + x i ^ 2)⁻¹ < ⊤ := by
 obtain ⟨ε, hε, h⟩ := pb4_strong n P hP
 exact ⟨ε, hε, h ε hε le_rfl⟩

end StepFour

section StepFiveInt
open MeasureTheory Set
open ENNReal (ofReal)
open MvPolynomial (eval)

noncomputable def pb_cQ {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℂ) (x : Fin n → ℝ) : ℂ :=
 if 0 < eval x Q then
   Complex.exp (t * (Real.log (eval x Q) : ℂ)) else 0

noncomputable def pb_K {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (u v : SchwartzMap (Fin n → ℝ) ℂ)
   (t : ℂ) : ℂ :=
 ∫ x, pb_cQ Q t x * (u x * (starRingEnd ℂ) (v x))

noncomputable def pb5_W {n : ℕ} (x : Fin n → ℝ) : ℝ := ∏ i, (1 + x i ^ 2)⁻¹

theorem pb5_W_pos {n : ℕ} (x : Fin n → ℝ) : 0 < pb5_W x := by
 unfold pb5_W
 exact Finset.prod_pos fun i _ => by positivity

theorem pb5_W_lower {n : ℕ} (x : Fin n → ℝ) : 1 ≤ pb5_W x * (1 + ‖x‖) ^ (2 * n) := by
 have h1 : ∏ i : Fin n, (1 + x i ^ 2) ≤ (1 + ‖x‖) ^ (2 * n) := by
   calc ∏ i : Fin n, (1 + x i ^ 2) ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ 2 := by
         refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
         have h2 : |x i| ≤ ‖x‖ := by
           have := norm_le_pi_norm x i
           rwa [Real.norm_eq_abs] at this
         have h3 : x i ^ 2 ≤ ‖x‖ ^ 2 := by
           rw [← sq_abs (x i)]
           exact pow_le_pow_left₀ (abs_nonneg _) h2 2
         nlinarith [norm_nonneg x]
     _ = (1 + ‖x‖) ^ (2 * n) := by
         rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
 have h4 : pb5_W x * ∏ i : Fin n, (1 + x i ^ 2) = 1 := by
   unfold pb5_W
   rw [← Finset.prod_mul_distrib]
   refine Finset.prod_eq_one fun i _ => inv_mul_cancel₀ ?_
   positivity
 calc (1 : ℝ) = pb5_W x * ∏ i : Fin n, (1 + x i ^ 2) := h4.symm
   _ ≤ _ := mul_le_mul_of_nonneg_left h1 (pb5_W_pos x).le

theorem pb5_W_int (n : ℕ) : Integrable (fun x : Fin n → ℝ => pb5_W x) := by
 unfold pb5_W
 exact Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) => (1 + t ^ 2)⁻¹)
   fun _ => integrable_inv_one_add_sq

theorem pb5_poly {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
   ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x : Fin n → ℝ,
     |eval x Q| ≤ C * (1 + ‖x‖) ^ m := by
 induction Q using MvPolynomial.induction_on with
 | C a =>
   refine ⟨|a|, 0, abs_nonneg a, fun x => ?_⟩
   rw [MvPolynomial.eval_C, pow_zero, mul_one]
 | add p q hp hq =>
   obtain ⟨C, m, hC, h⟩ := hp
   obtain ⟨D, k, hD, h'⟩ := hq
   refine ⟨C + D, m + k, add_nonneg hC hD, fun x => ?_⟩
   have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
   have h2 : (1 + ‖x‖) ^ m ≤ (1 + ‖x‖) ^ (m + k) :=
     pow_le_pow_right₀ h1 (Nat.le_add_right m k)
   have h3 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (m + k) :=
     pow_le_pow_right₀ h1 (Nat.le_add_left k m)
   rw [map_add, add_mul]
   exact (abs_add_le _ _).trans (add_le_add
     ((h x).trans (mul_le_mul_of_nonneg_left h2 hC))
     ((h' x).trans (mul_le_mul_of_nonneg_left h3 hD)))
 | mul_X p i hp =>
   obtain ⟨C, m, hC, h⟩ := hp
   refine ⟨C, m + 1, hC, fun x => ?_⟩
   have h2 : |x i| ≤ 1 + ‖x‖ := by
     have := norm_le_pi_norm x i
     rw [Real.norm_eq_abs] at this
     linarith
   rw [map_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
   exact mul_le_mul (h x) h2 (abs_nonneg _) (by positivity)

noncomputable def pb5_G {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
 (eval x Q) ^ (-δ) * pb5_W x + pb5_W x

theorem pb5_G_nonneg {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
   (hQ : ∀ x, 0 ≤ eval x Q) (δ : ℝ) (x : Fin n → ℝ) : 0 ≤ pb5_G Q δ x := by
 unfold pb5_G
 have h1 := pb5_W_pos x
 have h2 : 0 ≤ (eval x Q) ^ (-δ) := Real.rpow_nonneg (hQ x) _
 positivity

theorem pb5_W_meas (n : ℕ) : Measurable fun x : Fin n → ℝ => pb5_W x := by
 unfold pb5_W
 exact Finset.measurable_prod _ fun i _ =>
   (((measurable_pi_apply i).pow_const 2).const_add 1).inv

theorem pb5_G_int {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
   (hQ : ∀ x, 0 ≤ eval x Q) (δ : ℝ) (hδ : 0 < δ)
   (hint : ∫⁻ x : Fin n → ℝ, (ofReal |eval x Q|) ^ (-δ) *
     ∏ i, ofReal (1 + x i ^ 2)⁻¹ < ⊤) :
   Integrable (pb5_G Q δ) := by
 have hm : Measurable fun x : Fin n → ℝ => (eval x Q) ^ (-δ) * pb5_W x :=
   ((MvPolynomial.continuous_eval Q).measurable.pow_const (-δ)).mul (pb5_W_meas n)
 have h1 : Integrable fun x : Fin n → ℝ => (eval x Q) ^ (-δ) * pb5_W x := by
   refine ⟨hm.aestronglyMeasurable, ?_⟩
   rw [hasFiniteIntegral_iff_enorm]
   refine lt_of_le_of_lt (lintegral_mono_ae (Filter.Eventually.of_forall fun x => ?_)) hint
   have hW : ofReal (pb5_W x) = ∏ i, ofReal (1 + x i ^ 2)⁻¹ := by
     unfold pb5_W
     exact ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity
   have h2 : 0 ≤ (eval x Q) ^ (-δ) := Real.rpow_nonneg (hQ x) _
   rw [Real.enorm_eq_ofReal (mul_nonneg h2 (pb5_W_pos x).le), ENNReal.ofReal_mul h2, hW]
   refine mul_le_mul' ?_ le_rfl
   rcases (hQ x).eq_or_lt with h0 | h0
   · rw [← h0, Real.zero_rpow (neg_ne_zero.2 hδ.ne'), ENNReal.ofReal_zero]
     exact bot_le
   · rw [abs_of_pos h0, ENNReal.ofReal_rpow_of_pos h0]
 exact h1.add (pb5_W_int n)

theorem pb5_dom {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
   (hQ : ∀ x, 0 ≤ eval x Q) (δ : ℝ) (N : ℕ) :
   ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ (x : Fin n → ℝ) (e : ℝ), 0 < eval x Q →
     -δ ≤ e → e ≤ N → (eval x Q) ^ e ≤ A * (1 + ‖x‖) ^ k * pb5_G Q δ x := by
 obtain ⟨C, m, hC, hp⟩ := pb5_poly Q
 refine ⟨1 + C ^ N, m * N + 2 * n, by positivity, fun x e h0 h1 h2 => ?_⟩
 obtain ⟨y, hy⟩ : ∃ y : ℝ, y = eval x Q := ⟨_, rfl⟩
 obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 + ‖x‖ := ⟨_, rfl⟩
 have hr1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg x]
 have hr0 : 0 < r := by linarith
 have hyC : y ≤ C * r ^ m := by
   rw [hy, hr]
   exact (le_abs_self _).trans (hp x)
 have hWx := pb5_W_pos x
 have hWl := pb5_W_lower x
 unfold pb5_G
 rw [← hy] at h0 ⊢
 rw [← hr] at hWl ⊢
 have hyd : 0 < y ^ (-δ) := Real.rpow_pos_of_pos h0 _
 have e1 : y ^ e ≤ y ^ (-δ) + y ^ N := by
   have hyN : 0 < y ^ N := pow_pos h0 N
   rcases le_total 1 y with h | h
   · have h3 : y ^ e ≤ y ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h h2
     rw [Real.rpow_natCast] at h3
     linarith
   · have h3 : y ^ e ≤ y ^ (-δ) := Real.rpow_le_rpow_of_exponent_ge h0 h h1
     linarith
 have e2 : y ^ N ≤ C ^ N * r ^ (m * N) := by
   calc y ^ N ≤ (C * r ^ m) ^ N := pow_le_pow_left₀ h0.le hyC N
     _ = C ^ N * r ^ (m * N) := by rw [mul_pow, ← pow_mul]
 have hrk : 1 ≤ r ^ (m * N) := one_le_pow₀ hr1
 have hWr : 1 ≤ pb5_W x * r ^ (m * N + 2 * n) := by
   calc (1 : ℝ) ≤ pb5_W x * r ^ (2 * n) := hWl
     _ ≤ pb5_W x * r ^ (m * N + 2 * n) := mul_le_mul_of_nonneg_left
         (pow_le_pow_right₀ hr1 (Nat.le_add_left _ _)) hWx.le
 have e3 : y ^ (-δ) ≤ y ^ (-δ) * (pb5_W x * r ^ (m * N + 2 * n)) :=
   le_mul_of_one_le_right hyd.le hWr
 have e4 : r ^ (m * N) ≤ pb5_W x * r ^ (m * N + 2 * n) := by
   calc r ^ (m * N) = 1 * r ^ (m * N) := (one_mul _).symm
     _ ≤ (pb5_W x * r ^ (2 * n)) * r ^ (m * N) :=
         mul_le_mul_of_nonneg_right hWl (by positivity)
     _ = _ := by rw [pow_add]; ring
 have hCN : 0 ≤ C ^ N := pow_nonneg hC N
 have e5 : C ^ N * r ^ (m * N) ≤ C ^ N * (pb5_W x * r ^ (m * N + 2 * n)) :=
   mul_le_mul_of_nonneg_left e4 hCN
 obtain ⟨R, hR⟩ : ∃ R : ℝ, R = pb5_W x * r ^ (m * N + 2 * n) := ⟨_, rfl⟩
 have hR0 : 0 ≤ R := by linarith
 have e6 : (1 + C ^ N) * r ^ (m * N + 2 * n) * (y ^ (-δ) * pb5_W x + pb5_W x) =
     y ^ (-δ) * R + C ^ N * R + (R + C ^ N * (y ^ (-δ) * R)) := by
   rw [hR]
   ring
 rw [e6]
 rw [← hR] at e3 e5
 have e7 : 0 ≤ R + C ^ N * (y ^ (-δ) * R) := by positivity
 linarith

theorem pb5_cQ_norm {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℂ) (x : Fin n → ℝ)
   (h : 0 < eval x Q) : ‖pb_cQ Q t x‖ = (eval x Q) ^ t.re := by
 unfold pb_cQ
 rw [if_pos h, Complex.norm_exp, Complex.re_mul_ofReal, Real.rpow_def_of_pos h, mul_comm]

theorem pb5_cQ_zero {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℂ) (x : Fin n → ℝ)
   (h : ¬ 0 < eval x Q) : pb_cQ Q t x = 0 := by
 unfold pb_cQ
 rw [if_neg h]

theorem pb5_cQ_meas {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℂ) :
   Measurable (pb_cQ Q t) := by
 have h1 : Measurable fun x : Fin n → ℝ => eval x Q :=
   (MvPolynomial.continuous_eval Q).measurable
 have h2 : Measurable fun x : Fin n → ℝ =>
     Complex.exp (t * (Real.log (eval x Q) : ℂ)) :=
   Complex.measurable_exp.comp
     ((Complex.measurable_ofReal.comp (Real.measurable_log.comp h1)).const_mul t)
 exact Measurable.ite (measurableSet_lt measurable_const h1) h2 measurable_const

noncomputable def pb5_p (n k : ℕ) : Seminorm ℂ (SchwartzMap (Fin n → ℝ) ℂ) :=
 (Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)

theorem pb5_decay {n : ℕ} (k : ℕ) (u : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
   (1 + ‖x‖) ^ k * ‖u x‖ ≤ 2 ^ k * pb5_p n k u := by
 have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (k := k) (n := 0)
   le_rfl le_rfl u x
 rw [norm_iteratedFDeriv_zero] at h
 exact h

theorem pb5_uv_meas {n : ℕ} (u v : SchwartzMap (Fin n → ℝ) ℂ) :
   Measurable fun x : Fin n → ℝ => u x * (starRingEnd ℂ) (v x) :=
 (u.continuous.mul (Complex.continuous_conj.comp v.continuous)).measurable

section
variable {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) (δ : ℝ)
 (hδ : 0 < δ) (hint : ∫⁻ x : Fin n → ℝ, (ofReal |eval x Q|) ^ (-δ) *
   ∏ i, ofReal (1 + x i ^ 2)⁻¹ < ⊤)
include hQ

theorem pb5_key (N : ℕ) : ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧
   ∀ (u v : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) (c : ℂ) (L e₁ e₂ : ℝ), 0 ≤ L →
     -δ ≤ e₁ → e₁ ≤ N → -δ ≤ e₂ → e₂ ≤ N →
     (0 < eval x Q →
       ‖c‖ ≤ L * (eval x Q ^ e₁ + eval x Q ^ e₂)) →
     (¬ 0 < eval x Q → c = 0) →
     ‖c * (u x * (starRingEnd ℂ) (v x))‖ ≤
       L * (B * pb5_p n k u * pb5_p n k v) * pb5_G Q δ x := by
 obtain ⟨A, k, hA, hdom⟩ := pb5_dom Q hQ δ N
 refine ⟨k, 2 * A * 2 ^ k * 2 ^ k, by positivity, ?_⟩
 intro u v x c L e₁ e₂ hL h1 h2 h3 h4 hc hc0
 have hu := pb5_decay k u x
 have hv := pb5_decay k v x
 have hG := pb5_G_nonneg Q hQ δ x
 have hr1 : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
 have hv3 := (le_mul_of_one_le_left (norm_nonneg (v x)) hr1).trans hv
 have hpu : 0 ≤ (1 + ‖x‖) ^ k * ‖u x‖ := by positivity
 have hLG : 0 ≤ L * (2 * A * pb5_G Q δ x) := by positivity
 have ha : ‖c‖ ≤ L * (2 * A * pb5_G Q δ x) * (1 + ‖x‖) ^ k := by
   by_cases h : 0 < eval x Q
   · have h5 := mul_le_mul_of_nonneg_left
       (add_le_add (hdom x e₁ h h1 h2) (hdom x e₂ h h3 h4)) hL
     refine ((hc h).trans h5).trans (le_of_eq ?_)
     ring
   · rw [hc0 h, norm_zero]
     positivity
 rw [norm_mul, norm_mul, RCLike.norm_conj]
 calc ‖c‖ * (‖u x‖ * ‖v x‖)
     ≤ (L * (2 * A * pb5_G Q δ x) * (1 + ‖x‖) ^ k) * (‖u x‖ * ‖v x‖) :=
       mul_le_mul_of_nonneg_right ha (by positivity)
   _ = L * (2 * A * pb5_G Q δ x) * (((1 + ‖x‖) ^ k * ‖u x‖) * ‖v x‖) := by ring
   _ ≤ L * (2 * A * pb5_G Q δ x) * ((2 ^ k * pb5_p n k u) * (2 ^ k * pb5_p n k v)) :=
       mul_le_mul_of_nonneg_left (mul_le_mul hu hv3 (norm_nonneg _) (hpu.trans hu)) hLG
   _ = _ := by ring

include hδ hint

theorem pb5_F (N : ℕ) : ∃ (k : ℕ) (B : ℝ), 0 ≤ B ∧
   ∀ (u v : SchwartzMap (Fin n → ℝ) ℂ) (t : ℂ), -δ ≤ t.re → t.re ≤ N →
     ∀ x, ‖pb_cQ Q t x * (u x * (starRingEnd ℂ) (v x))‖ ≤
       B * pb5_p n k u * pb5_p n k v * pb5_G Q δ x := by
 obtain ⟨k, B, hB, h⟩ := pb5_key Q hQ δ N
 refine ⟨k, B, hB, fun u v t h1 h2 x => ?_⟩
 have h3 := h u v x (pb_cQ Q t x) 1 t.re t.re zero_le_one h1 h2 h1 h2
   (fun h0 => by
     rw [pb5_cQ_norm Q t x h0]
     linarith [Real.rpow_pos_of_pos h0 t.re]) (pb5_cQ_zero Q t x)
 rwa [one_mul] at h3

theorem pb_K_integrable (t : ℂ) (ht : -(δ / 2) < t.re) (u v : SchwartzMap (Fin n → ℝ) ℂ) :
   Integrable (fun x => pb_cQ Q t x * (u x * (starRingEnd ℂ) (v x))) := by
 obtain ⟨k, B, -, h⟩ := pb5_F Q hQ δ hδ hint ⌈|t.re|⌉₊
 exact Integrable.mono' ((pb5_G_int Q hQ δ hδ hint).const_mul _)
   ((pb5_cQ_meas Q t).mul (pb5_uv_meas u v)).aestronglyMeasurable
   (Filter.Eventually.of_forall
     (h u v t (by linarith) ((le_abs_self _).trans (Nat.le_ceil _))))

theorem pb_K_bound : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ σ : ℝ, |σ| ≤ δ / 2 →
     ∀ u v : SchwartzMap (Fin n → ℝ) ℂ,
     ‖pb_K Q u v σ‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ) u) *
       (s.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ) v) := by
 obtain ⟨k, B, hB, h⟩ := pb5_F Q hQ δ hδ hint ⌈δ⌉₊
 refine ⟨Finset.Iic (k, 0), B * ∫ x, pb5_G Q δ x,
   mul_nonneg hB (integral_nonneg fun x => pb5_G_nonneg Q hQ δ x), ?_⟩
 intro σ hσ u v
 obtain ⟨h1, h2⟩ := abs_le.1 hσ
 have h3 : δ ≤ (⌈δ⌉₊ : ℝ) := Nat.le_ceil δ
 have h4 := norm_integral_le_of_norm_le ((pb5_G_int Q hQ δ hδ hint).const_mul _)
   (Filter.Eventually.of_forall (h u v σ
     (by rw [Complex.ofReal_re]; linarith) (by rw [Complex.ofReal_re]; linarith)))
 rw [integral_const_mul] at h4
 refine h4.trans (le_of_eq ?_)
 show B * pb5_p n k u * pb5_p n k v * _ = B * _ * pb5_p n k u * pb5_p n k v
 ring

theorem pb_K_analytic (u v : SchwartzMap (Fin n → ℝ) ℂ) :
   AnalyticOnNhd ℂ (pb_K Q u v) {t : ℂ | -(δ / 2) < t.re} := by
 have hopen : IsOpen {t : ℂ | -(δ / 2) < t.re} :=
   isOpen_lt continuous_const Complex.continuous_re
 refine DifferentiableOn.analyticOnNhd (fun t₀ ht₀ => ?_) hopen
 have hN : |t₀.re| + 1 + δ ≤ (⌈|t₀.re| + 1 + δ⌉₊ : ℝ) := Nat.le_ceil _
 obtain ⟨k, B, hB, hkey⟩ := pb5_key Q hQ δ ⌈|t₀.re| + 1 + δ⌉₊
 have hs : {t : ℂ | -(δ / 2) < t.re} ∩ {t : ℂ | t.re < |t₀.re| + 1} ∈ nhds t₀ := by
   refine Filter.inter_mem (hopen.mem_nhds ht₀)
     ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_)
   show t₀.re < |t₀.re| + 1
   linarith [le_abs_self t₀.re]
 have hF' : ∀ (x : Fin n → ℝ) (t : ℂ),
     t ∈ {t : ℂ | -(δ / 2) < t.re} ∩ {t : ℂ | t.re < |t₀.re| + 1} →
     ‖(Real.log (eval x Q) : ℂ) * pb_cQ Q t x *
       (u x * (starRingEnd ℂ) (v x))‖ ≤
     1 / (δ / 2) * (B * pb5_p n k u * pb5_p n k v) * pb5_G Q δ x := by
   intro x t ht
   have h1 : -(δ / 2) < t.re := ht.1
   have h2 : t.re < |t₀.re| + 1 := ht.2
   refine hkey u v x _ _ (t.re - δ / 2) (t.re + δ / 2) (by positivity) (by linarith)
     (by linarith) (by linarith) (by linarith) (fun h => ?_) fun h => ?_
   · rw [norm_mul, pb5_cQ_norm Q _ x h, Complex.norm_real, Real.norm_eq_abs]
     refine (pb4_log_le h t.re (δ / 2) (by linarith)).trans (le_of_eq ?_)
     ring
   · rw [pb5_cQ_zero Q _ x h, mul_zero]
 have hlogm : Measurable fun x : Fin n → ℝ => (Real.log (eval x Q) : ℂ) :=
   Complex.measurable_ofReal.comp
     (Real.measurable_log.comp (MvPolynomial.continuous_eval Q).measurable)
 have hderiv : ∀ (x : Fin n → ℝ) (t : ℂ),
     HasDerivAt (fun z : ℂ => pb_cQ Q z x * (u x * (starRingEnd ℂ) (v x)))
       ((Real.log (eval x Q) : ℂ) * pb_cQ Q t x *
         (u x * (starRingEnd ℂ) (v x))) t := by
   intro x t
   refine HasDerivAt.mul_const ?_ _
   by_cases h : 0 < eval x Q
   · have h1 : ∀ z : ℂ, pb_cQ Q z x =
         Complex.exp (z * (Real.log (eval x Q) : ℂ)) := fun z => if_pos h
     rw [funext h1, h1 t]
     refine (((hasDerivAt_id' t).mul_const
       (Real.log (eval x Q) : ℂ)).cexp).congr_deriv ?_
     ring
   · rw [funext fun z => pb5_cQ_zero Q z x h, pb5_cQ_zero Q t x h, mul_zero]
     exact hasDerivAt_const t (0 : ℂ)
 have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
   (F := fun (t : ℂ) (x : Fin n → ℝ) => pb_cQ Q t x * (u x * (starRingEnd ℂ) (v x)))
   (F' := fun (t : ℂ) (x : Fin n → ℝ) =>
     (Real.log (eval x Q) : ℂ) * pb_cQ Q t x * (u x * (starRingEnd ℂ) (v x)))
   hs (Filter.Eventually.of_forall fun t =>
     ((pb5_cQ_meas Q t).mul (pb5_uv_meas u v)).aestronglyMeasurable)
   (pb_K_integrable Q hQ δ hδ hint t₀ ht₀ u v)
   ((hlogm.mul (pb5_cQ_meas Q t₀)).mul (pb5_uv_meas u v)).aestronglyMeasurable
   (Filter.Eventually.of_forall hF') ((pb5_G_int Q hQ δ hδ hint).const_mul _)
   (Filter.Eventually.of_forall fun x t _ => hderiv x t)
 exact hmain.2.differentiableAt.differentiableWithinAt

theorem pb_Q_pos_ae : ∀ᵐ x : Fin n → ℝ, 0 < eval x Q := by
 have hm : Measurable fun x : Fin n → ℝ => (ofReal |eval x Q|) ^ (-δ) *
     ∏ i, ofReal (1 + x i ^ 2)⁻¹ := pb4_F_meas Q δ
 filter_upwards [ae_lt_top hm hint.ne] with x hx
 refine lt_of_le_of_ne (hQ x) fun h0 => ?_
 have hW : ∏ i, ofReal (1 + x i ^ 2)⁻¹ ≠ 0 :=
   Finset.prod_ne_zero_iff.2 fun i _ => pb4_w_ne (x i)
 rw [← h0, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
   ENNReal.top_mul hW] at hx
 exact lt_irrefl _ hx

end

theorem pb_clm_bound {n : ℕ}
   (A : SchwartzMap (Fin n → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → ℝ) ℂ) (s : Finset (ℕ × ℕ)) :
   ∃ (C : ℝ) (s' : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ g,
     (s.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) (A g) ≤
       C * (s'.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g := by
 induction s using Finset.induction_on with
 | empty =>
   refine ⟨0, ∅, le_rfl, fun g => ?_⟩
   rw [zero_mul, Finset.sup_empty]
   exact le_rfl
 | insert i s hi ih =>
   obtain ⟨C₁, s₁, hC₁, h₁⟩ := ih
   have hw := schwartz_withSeminorms ℂ (Fin n → ℝ) ℂ
   obtain ⟨q, hq⟩ : ∃ q : Seminorm ℂ (SchwartzMap (Fin n → ℝ) ℂ),
       q = (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ i).comp A.toLinearMap := ⟨_, rfl⟩
   have hqa : ∀ g, q g = schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ i (A g) := by
     intro g
     rw [hq]
     rfl
   have hqc : Continuous ⇑q := by
     have h : ⇑q = fun g => schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ i (A g) := funext hqa
     rw [h]
     exact (hw.continuous_seminorm i).comp A.continuous
   obtain ⟨s₂, C₂, _, h₂⟩ := Seminorm.bound_of_continuous hw q hqc
   refine ⟨C₁ + (C₂ : ℝ), s₁ ∪ s₂, add_nonneg hC₁ C₂.coe_nonneg, fun g => ?_⟩
   have hs₁ : (s₁.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g ≤
       ((s₁ ∪ s₂).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g :=
     (Finset.sup_mono Finset.subset_union_left :
       s₁.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ) ≤ _) g
   have hs₂ : (s₂.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g ≤
       ((s₁ ∪ s₂).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g :=
     (Finset.sup_mono Finset.subset_union_right :
       s₂.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ) ≤ _) g
   have h3 : schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ i (A g) ≤
       (C₂ : ℝ) * (s₂.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g := by
     rw [← hqa g]
     exact h₂ g
   have h4 : 0 ≤ ((s₁ ∪ s₂).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g :=
     apply_nonneg _ g
   have h5 := (h₁ g).trans (mul_le_mul_of_nonneg_left hs₁ hC₁)
   have h6 := h3.trans (mul_le_mul_of_nonneg_left hs₂ C₂.coe_nonneg)
   have h7 : 0 ≤ C₁ * ((s₁ ∪ s₂).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g :=
     mul_nonneg hC₁ h4
   have h8 : 0 ≤ (C₂ : ℝ) * ((s₁ ∪ s₂).sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g :=
     mul_nonneg C₂.coe_nonneg h4
   refine Seminorm.finset_sup_apply_le (by rw [add_mul]; exact add_nonneg h7 h8)
     fun j hj => ?_
   rw [add_mul]
   rcases Finset.mem_insert.1 hj with rfl | hj
   · linarith
   · have h9 : schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ j (A g) ≤
         (s.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) (A g) :=
       (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ) hj) (A g)
     linarith

end StepFiveInt

section StepReim
open MvPolynomial (eval)

theorem pb6_eval_map {n : ℕ} (R : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
   eval (fun i => (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom R) =
     ((eval x R : ℝ) : ℂ) := by
 induction R using MvPolynomial.induction_on with
 | C a =>
   rw [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.eval_C]
   rfl
 | add p q hp hq =>
   rw [map_add, map_add, map_add, hp, hq, Complex.ofReal_add]
 | mul_X p i hp =>
   rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval_X,
     MvPolynomial.eval_X, Complex.ofReal_mul]

theorem pb6_split {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
   ∃ R I : MvPolynomial (Fin n) ℝ,
     P = MvPolynomial.map Complex.ofRealHom R +
       MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom I := by
 induction P using MvPolynomial.induction_on with
 | C a =>
   refine ⟨MvPolynomial.C a.re, MvPolynomial.C a.im, ?_⟩
   rw [MvPolynomial.map_C, MvPolynomial.map_C, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
   congr 1
   show a = (a.re : ℂ) + Complex.I * (a.im : ℂ)
   rw [mul_comm]
   exact (Complex.re_add_im a).symm
 | add p q hp hq =>
   obtain ⟨R, I, h⟩ := hp
   obtain ⟨R', I', h'⟩ := hq
   refine ⟨R + R', I + I', ?_⟩
   rw [map_add, map_add, h, h']
   ring
 | mul_X p i hp =>
   obtain ⟨R, I, h⟩ := hp
   refine ⟨R * MvPolynomial.X i, I * MvPolynomial.X i, ?_⟩
   rw [map_mul, map_mul, MvPolynomial.map_X, h]
   ring

theorem pb_reim {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
   ∃ Q : MvPolynomial (Fin n) ℝ, Q ≠ 0 ∧ (∀ x, 0 ≤ eval x Q) ∧
     ∀ x : Fin n → ℝ, ((eval x Q : ℝ) : ℂ) =
       eval (fun i => (x i : ℂ)) P *
         (starRingEnd ℂ) (eval (fun i => (x i : ℂ)) P) := by
 obtain ⟨R, I, h⟩ := pb6_split P
 have hev : ∀ x : Fin n → ℝ, eval x (R ^ 2 + I ^ 2) =
     (eval x R) ^ 2 + (eval x I) ^ 2 := by
   intro x
   rw [map_add, map_pow, map_pow]
 refine ⟨R ^ 2 + I ^ 2, ?_, ?_, ?_⟩
 · intro h0
   apply hP
   have h1 : ∀ x : Fin n → ℝ, eval x R = 0 ∧ eval x I = 0 := by
     intro x
     have h2 := hev x
     rw [h0, map_zero] at h2
     have h3 := sq_nonneg (eval x R)
     have h4 := sq_nonneg (eval x I)
     exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith),
       pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)⟩
   have hR : R = 0 := MvPolynomial.funext fun x => by rw [(h1 x).1, map_zero]
   have hI : I = 0 := MvPolynomial.funext fun x => by rw [(h1 x).2, map_zero]
   rw [h, hR, hI, map_zero, mul_zero, add_zero]
 · intro x
   rw [hev x]
   positivity
 · intro x
   have h2 : eval (fun i => (x i : ℂ)) P =
       ((eval x R : ℝ) : ℂ) + Complex.I * ((eval x I : ℝ) : ℂ) := by
     rw [h, map_add, map_mul, MvPolynomial.eval_C, pb6_eval_map, pb6_eval_map]
   rw [h2, hev x, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
   push_cast
   linear_combination (((eval x I : ℝ) : ℂ) ^ 2) * Complex.I_sq

end StepReim


end P6_B1

noncomputable section P6_B2
open MeasureTheory MvPolynomial

noncomputable section

theorem pb_poly_bound {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
   ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, |eval x p| ≤ C * (1 + ‖x‖) ^ D := by
 induction p using MvPolynomial.induction_on with
 | C a => exact ⟨|a|, 0, abs_nonneg a, fun x => by simp⟩
 | add p q hp hq =>
   obtain ⟨C1, D1, hC1, h1⟩ := hp
   obtain ⟨C2, D2, hC2, h2⟩ := hq
   refine ⟨C1 + C2, D1 + D2, add_nonneg hC1 hC2, fun x => ?_⟩
   have hx : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
   have e1 : (1 + ‖x‖) ^ D1 ≤ (1 + ‖x‖) ^ (D1 + D2) := pow_le_pow_right₀ hx (Nat.le_add_right _ _)
   have e2 : (1 + ‖x‖) ^ D2 ≤ (1 + ‖x‖) ^ (D1 + D2) := pow_le_pow_right₀ hx (Nat.le_add_left _ _)
   rw [map_add]
   calc |eval x p + eval x q| ≤ |eval x p| + |eval x q| := abs_add_le _ _
     _ ≤ C1 * (1 + ‖x‖) ^ D1 + C2 * (1 + ‖x‖) ^ D2 := add_le_add (h1 x) (h2 x)
     _ ≤ C1 * (1 + ‖x‖) ^ (D1 + D2) + C2 * (1 + ‖x‖) ^ (D1 + D2) := by
         gcongr
     _ = (C1 + C2) * (1 + ‖x‖) ^ (D1 + D2) := by ring
 | mul_X p i hp =>
   obtain ⟨C1, D1, hC1, h1⟩ := hp
   refine ⟨C1, D1 + 1, hC1, fun x => ?_⟩
   have hxi : |x i| ≤ 1 + ‖x‖ := by
     have := norm_le_pi_norm x i
     rw [Real.norm_eq_abs] at this
     linarith [norm_nonneg x]
   rw [map_mul, eval_X, abs_mul, pow_succ]
   calc |eval x p| * |x i| ≤ (C1 * (1 + ‖x‖) ^ D1) * (1 + ‖x‖) :=
         mul_le_mul (h1 x) hxi (abs_nonneg _) (by positivity)
     _ = C1 * ((1 + ‖x‖) ^ D1 * (1 + ‖x‖)) := by ring

theorem pb_hasFDerivAt_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
   ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => eval y p) L x ∧
     ∀ i, L (Pi.single i 1) = eval x (pderiv i p) := by
 induction p using MvPolynomial.induction_on with
 | C a =>
   refine ⟨0, ?_, fun i => by simp⟩
   simp only [eval_C]
   exact hasFDerivAt_const a x
 | add p q hp hq =>
   obtain ⟨L1, h1, hi1⟩ := hp
   obtain ⟨L2, h2, hi2⟩ := hq
   refine ⟨L1 + L2, ?_, fun i => by simp [hi1, hi2]⟩
   simp only [map_add]
   exact h1.add h2
 | mul_X p i hp =>
   obtain ⟨L1, h1, hi1⟩ := hp
   refine ⟨eval x p • ContinuousLinearMap.proj i + x i • L1, ?_, fun j => ?_⟩
   · have h := h1.mul (hasFDerivAt_apply i x)
     refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
     simp
   · rw [Derivation.leibniz, pderiv_X]
     simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
       ContinuousLinearMap.proj_apply, smul_eq_mul, hi1, map_add, map_mul, eval_X]
     rcases eq_or_ne j i with rfl | hij
     · simp
       try ring
     · simp [Pi.single_apply, hij, Ne.symm hij]
       try ring

def pb_F {n : ℕ} (Q p : MvPolynomial (Fin n) ℝ) (s : ℝ) (x : Fin n → ℝ) : ℝ :=
 eval x p * (eval x Q) ^ s

theorem pb_rpow_split {y s : ℝ} (hy : 0 ≤ y) (hs : 1 ≤ s) : y ^ s = y * y ^ (s - 1) := by
 have h := Real.rpow_add' hy (show (1 : ℝ) + (s - 1) ≠ 0 by linarith)
 rw [show (1 : ℝ) + (s - 1) = s by ring, Real.rpow_one] at h
 exact h

theorem pb_F_hasFDerivAt {n : ℕ} (Q p : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q)
   {s : ℝ} (hs : 1 ≤ s) (x : Fin n → ℝ) :
   ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (pb_F Q p s) L x ∧ ∀ i, L (Pi.single i 1) =
     pb_F Q (Q * pderiv i p + C s * p * pderiv i Q) (s - 1) x := by
 obtain ⟨Lp, hp, hpi⟩ := pb_hasFDerivAt_eval p x
 obtain ⟨LQ, hQd, hQi⟩ := pb_hasFDerivAt_eval Q x
 have hrp := hQd.rpow_const (p := s) (Or.inr hs)
 refine ⟨eval x p • ((s * eval x Q ^ (s - 1)) • LQ) + eval x Q ^ s • Lp, hp.mul hrp,
   fun i => ?_⟩
 simp only [pb_F, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
   hpi, hQi, map_add, map_mul, eval_C]
 rw [pb_rpow_split (hQ x) hs]
 ring

def pb_wordF {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℝ) (w : List (Fin n ⊕ Fin n)) :
   (Fin n → ℝ) → ℝ :=
 pb_F Q (pa_num Q t w) (t - w.length)

theorem pb_wordF_nil {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
   pb_wordF Q t [] x = eval x Q ^ t := by
 simp [pb_wordF, pb_F, pa_num]

theorem pb_wordF_inl {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) (t : ℝ)
   (w : List (Fin n ⊕ Fin n)) (i : Fin n) (ht : 1 ≤ t - w.length) (x : Fin n → ℝ) :
   pb_wordF Q t (Sum.inl i :: w) x = x i * pb_wordF Q t w x := by
 simp only [pb_wordF, pb_F, pa_num, pa_step, List.length_cons, map_mul, eval_X]
 rw [show t - ((w.length + 1 : ℕ) : ℝ) = t - w.length - 1 by push_cast; ring,
   pb_rpow_split (hQ x) ht]
 ring

theorem pb_wordF_inr {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) (t : ℝ)
   (w : List (Fin n ⊕ Fin n)) (i : Fin n) (ht : 1 ≤ t - w.length) (x : Fin n → ℝ) :
   ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (pb_wordF Q t w) L x ∧
     L (Pi.single i 1) = pb_wordF Q t (Sum.inr i :: w) x := by
 obtain ⟨L, hL, hLi⟩ := pb_F_hasFDerivAt Q (pa_num Q t w) hQ ht x
 refine ⟨L, hL, ?_⟩
 rw [hLi]
 simp only [pb_wordF, pa_num, pa_step, List.length_cons]
 congr 1
 push_cast
 ring

theorem pb_list_sum_mul {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
   (L.map f).sum * c = (L.map fun a => f a * c).sum := by
 induction L with
 | nil => simp
 | cons a L ih => simp [add_mul, ih]

theorem pb_list_sum_neg {α : Type*} (L : List α) (f : α → ℂ) :
   (L.map fun a => -f a).sum = -(L.map f).sum := by
 induction L with
 | nil => simp
 | cons a L ih => simp [ih]; ring

theorem pb_bern_pointwise {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q)
   (b : Polynomial ℝ) (M : ℕ) (W : List (Polynomial ℝ × List (Fin n ⊕ Fin n)))
   (hM : 1 ≤ M) (hW : ∀ w ∈ W, w.2.length ≤ M)
   (hid : ∀ t : ℝ, (W.map fun w =>
         MvPolynomial.C (w.1.eval t) * pa_num Q t w.2 * Q ^ (M - w.2.length)).sum =
       MvPolynomial.C (b.eval t) * Q ^ (M - 1))
   (t : ℝ) (ht : (M : ℝ) + 1 ≤ t) (x : Fin n → ℝ) :
   (W.map fun w => w.1.eval t * pb_wordF Q t w.2 x).sum = b.eval t * eval x Q ^ (t - 1) := by
 have hx := congrArg (eval x) (hid t)
 simp only [map_list_sum, List.map_map, Function.comp_def, map_mul, eval_C, map_pow] at hx
 have key : ∀ k : ℕ, k ≤ M → eval x Q ^ (M - k) * eval x Q ^ (t - M) = eval x Q ^ (t - k) := by
   intro k hk
   have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
   rw [← Real.rpow_natCast, ← Real.rpow_add' (hQ x)]
   · congr 1
     rw [Nat.cast_sub hk]
     ring
   · rw [Nat.cast_sub hk]
     linarith
 calc (W.map fun w => w.1.eval t * pb_wordF Q t w.2 x).sum
     = (W.map fun w => w.1.eval t * eval x (pa_num Q t w.2) * eval x Q ^ (M - w.2.length) *
         eval x Q ^ (t - M)).sum := by
       congr 1
       apply List.map_congr_left
       intro w hw
       rw [mul_assoc (w.1.eval t * eval x (pa_num Q t w.2)), key _ (hW w hw)]
       simp only [pb_wordF, pb_F]
       ring
   _ = (W.map fun w => w.1.eval t * eval x (pa_num Q t w.2) *
         eval x Q ^ (M - w.2.length)).sum * eval x Q ^ (t - M) := by
       rw [pb_list_sum_mul]
   _ = b.eval t * eval x Q ^ (M - 1) * eval x Q ^ (t - M) := by rw [hx]
   _ = b.eval t * eval x Q ^ (t - 1) := by
       rw [mul_assoc, key 1 hM]
       norm_num

abbrev PbS (n : ℕ) := SchwartzMap (Fin n → ℝ) ℂ →L[ℂ] SchwartzMap (Fin n → ℝ) ℂ

theorem pb_coord_growth {n : ℕ} (i : Fin n) :
   (fun x : Fin n → ℝ => ((x i : ℝ) : ℂ)).HasTemperateGrowth :=
 by
 have h := (Complex.ofRealCLM.comp
   (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).hasTemperateGrowth
 exact h

def pb_X {n : ℕ} (i : Fin n) : PbS n :=
 SchwartzMap.smulLeftCLM ℂ (fun x : Fin n → ℝ => ((x i : ℝ) : ℂ))

theorem pb_X_apply {n : ℕ} (i : Fin n) (u : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
   pb_X i u x = ((x i : ℝ) : ℂ) * u x := by
 simp [pb_X, SchwartzMap.smulLeftCLM_apply_apply (pb_coord_growth i)]

def pb_D {n : ℕ} (i : Fin n) : PbS n :=
 (SchwartzMap.evalCLM ℂ (Fin n → ℝ) ℂ (Pi.single i (1 : ℝ))).comp
   (SchwartzMap.fderivCLM ℂ (Fin n → ℝ) ℂ)

theorem pb_D_apply {n : ℕ} (i : Fin n) (u : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
   pb_D i u x = fderiv ℝ u x (Pi.single i 1) := rfl

def pb_T {n : ℕ} : List (Fin n ⊕ Fin n) → List (ℂ × PbS n × PbS n)
 | [] => [(1, ContinuousLinearMap.id ℂ _, ContinuousLinearMap.id ℂ _)]
 | Sum.inl i :: w => (pb_T w).map fun e => (e.1, e.2.1.comp (pb_X i), e.2.2)
 | Sum.inr i :: w => (pb_T w).map (fun e => (-e.1, e.2.1.comp (pb_D i), e.2.2)) ++
     (pb_T w).map (fun e => (-e.1, e.2.1, e.2.2.comp (pb_D i)))

def pb_pair {n : ℕ} (u v : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) : ℂ :=
 u x * (starRingEnd ℂ) (v x)

theorem pb_one_add_pow (a : ℝ) (ha : 0 ≤ a) (D : ℕ) : (1 + a) ^ D ≤ 2 ^ D * (1 + a ^ D) := by
 rcases le_total a 1 with h | h
 · calc (1 + a) ^ D ≤ 2 ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
     _ ≤ 2 ^ D * (1 + a ^ D) := by
       have : 0 ≤ a ^ D := pow_nonneg ha D
       nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) D]
 · calc (1 + a) ^ D ≤ (2 * a) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
     _ = 2 ^ D * a ^ D := mul_pow _ _ _
     _ ≤ 2 ^ D * (1 + a ^ D) := by
       have : (0 : ℝ) ≤ 2 ^ D := by positivity
       nlinarith

theorem pb_rpow_le_one_add_pow {y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
   y ^ s ≤ 1 + y ^ (⌈s⌉₊ : ℕ) := by
 rcases le_total y 1 with h | h
 · have := Real.rpow_le_one hy h hs
   have : 0 ≤ y ^ (⌈s⌉₊ : ℕ) := pow_nonneg hy _
   linarith
 · have h1 : y ^ s ≤ y ^ ((⌈s⌉₊ : ℕ) : ℝ) :=
     Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil s)
   rw [Real.rpow_natCast] at h1
   linarith

theorem pb_continuous_F {n : ℕ} (Q p : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q)
   {s : ℝ} (hs : 0 ≤ s) : Continuous (pb_F Q p s) := by
 have h1 : Continuous fun x : Fin n → ℝ => eval x p := MvPolynomial.continuous_eval p
 have h2 : Continuous fun x : Fin n → ℝ => eval x Q := MvPolynomial.continuous_eval Q
 exact h1.mul (h2.rpow_const fun x => Or.inr hs)

theorem pb_continuous_pair {n : ℕ} (u v : SchwartzMap (Fin n → ℝ) ℂ) :
   Continuous (pb_pair u v) :=
 u.continuous.mul (Complex.continuous_conj.comp v.continuous)

theorem pb_norm_pair_le {n : ℕ} (u v : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
   ‖pb_pair u v x‖ ≤ ‖u x‖ * SchwartzMap.seminorm ℂ 0 0 v := by
 rw [pb_pair, norm_mul, Complex.norm_conj]
 exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ v x) (norm_nonneg _)

theorem pb_int {n : ℕ} (Q p : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) {s : ℝ}
   (hs : 0 ≤ s) (u v : SchwartzMap (Fin n → ℝ) ℂ) :
   Integrable (fun x => ((pb_F Q p s x : ℝ) : ℂ) * pb_pair u v x) := by
 set N : ℕ := ⌈s⌉₊
 obtain ⟨C, D, hC, hb⟩ := pb_poly_bound (p * (1 + Q ^ N))
 set Sv := SchwartzMap.seminorm ℂ 0 0 v
 have hSv : 0 ≤ Sv := apply_nonneg _ _
 have hg : Integrable (fun x : Fin n → ℝ =>
     (C * 2 ^ D * Sv) * (‖u x‖ + ‖x‖ ^ D * ‖u x‖)) :=
   ((u.integrable (μ := volume)).norm.add (u.integrable_pow_mul volume D)).const_mul _
 refine hg.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
 · exact ((Complex.continuous_ofReal.comp (pb_continuous_F Q p hQ hs)).mul
     (pb_continuous_pair u v)).aestronglyMeasurable
 · have hF : |pb_F Q p s x| ≤ C * (1 + ‖x‖) ^ D := by
     have h1 : |pb_F Q p s x| ≤ |eval x (p * (1 + Q ^ N))| := by
       rw [pb_F, abs_mul, map_mul, abs_mul, Real.abs_rpow_of_nonneg (hQ x)]
       gcongr
       rw [abs_of_nonneg (hQ x)]
       have h3 : 0 ≤ eval x (1 + Q ^ N) := by
         rw [map_add, map_one, map_pow]
         exact add_nonneg zero_le_one (pow_nonneg (hQ x) N)
       rw [abs_of_nonneg h3, map_add, map_one, map_pow]
       exact pb_rpow_le_one_add_pow (hQ x) hs
     exact h1.trans (hb x)
   have hp2 := pb_one_add_pow ‖x‖ (norm_nonneg x) D
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
   calc |pb_F Q p s x| * ‖pb_pair u v x‖ ≤ (C * (1 + ‖x‖) ^ D) * (‖u x‖ * Sv) :=
         mul_le_mul hF (pb_norm_pair_le u v x) (norm_nonneg _) (by positivity)
     _ ≤ (C * (2 ^ D * (1 + ‖x‖ ^ D))) * (‖u x‖ * Sv) := by gcongr
     _ = (C * 2 ^ D * Sv) * (‖u x‖ + ‖x‖ ^ D * ‖u x‖) := by ring

theorem pb_hasFDerivAt_pair {n : ℕ} (u v : SchwartzMap (Fin n → ℝ) ℂ) (x : Fin n → ℝ) :
   ∃ L : (Fin n → ℝ) →L[ℝ] ℂ, HasFDerivAt (pb_pair u v) L x ∧ ∀ i,
     L (Pi.single i 1) = pb_pair (pb_D i u) v x + pb_pair u (pb_D i v) x := by
 have hv : HasFDerivAt (fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (v y))
     ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ v x)) x :=
   (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (v.hasFDerivAt x)
 have hu := u.hasFDerivAt x
 have h := hu.mul hv
 refine ⟨u x • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ v x)) +
   (Complex.conjCLE : ℂ →L[ℝ] ℂ) (v x) • fderiv ℝ u x, ?_, fun i => ?_⟩
 · refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
   show pb_pair u v y = u y * _
   simp [pb_pair, Complex.conjCLE_apply]
 · simp [pb_pair, pb_D_apply, Complex.conjCLE_apply]
   ring

theorem pb_ibp {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) (t : ℝ) :
   ∀ w : List (Fin n ⊕ Fin n), (w.length : ℝ) ≤ t → ∀ u v : SchwartzMap (Fin n → ℝ) ℂ,
     ∫ x, ((pb_wordF Q t w x : ℝ) : ℂ) * pb_pair u v x =
       ((pb_T w).map fun e => e.1 * ∫ x, ((eval x Q ^ t : ℝ) : ℂ) *
         pb_pair (e.2.1 u) (e.2.2 v) x).sum := by
 intro w
 induction w with
 | nil =>
   intro _ u v
   simp [pb_T, pb_wordF_nil]
 | cons l w ih =>
   intro hlen u v
   have hlen' : (w.length : ℝ) + 1 ≤ t := by simpa using hlen
   have hw : (w.length : ℝ) ≤ t := by linarith
   have h1 : 1 ≤ t - w.length := by linarith
   rcases l with i | i
   · have hfun : (fun x => ((pb_wordF Q t (Sum.inl i :: w) x : ℝ) : ℂ) * pb_pair u v x) =
         fun x => ((pb_wordF Q t w x : ℝ) : ℂ) * pb_pair (pb_X i u) v x := by
       funext x
       rw [pb_wordF_inl Q hQ t w i h1 x, pb_pair, pb_pair, pb_X_apply]
       push_cast
       ring
     rw [hfun, ih hw]
     simp only [pb_T, List.map_map, Function.comp_def, ContinuousLinearMap.comp_apply]
   · -- the derivative letter
     have hs0 : (0 : ℝ) ≤ t - w.length := by linarith
     have hs1 : (0 : ℝ) ≤ t - ((Sum.inr i :: w).length : ℝ) := by simp; linarith
     have hdF : ∀ x, ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (pb_wordF Q t w) L x ∧
         L (Pi.single i 1) = pb_wordF Q t (Sum.inr i :: w) x :=
       fun x => pb_wordF_inr Q hQ t w i h1 x
     set f : (Fin n → ℝ) → ℂ := fun x => ((pb_wordF Q t w x : ℝ) : ℂ) with hf
     have hfd : ∀ x, HasFDerivAt f
         ((Complex.ofRealCLM).comp (Classical.choose (hdF x))) x := fun x =>
       Complex.ofRealCLM.hasFDerivAt.comp x (Classical.choose_spec (hdF x)).1
     have hf' : ∀ x, fderiv ℝ f x (Pi.single i 1) =
         ((pb_wordF Q t (Sum.inr i :: w) x : ℝ) : ℂ) := by
       intro x
       rw [(hfd x).fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
         (Classical.choose_spec (hdF x)).2]
     have hgd : ∀ x, ∃ L : (Fin n → ℝ) →L[ℝ] ℂ, HasFDerivAt (pb_pair u v) L x ∧ ∀ j,
         L (Pi.single j 1) = pb_pair (pb_D j u) v x + pb_pair u (pb_D j v) x :=
       fun x => pb_hasFDerivAt_pair u v x
     have hg' : ∀ x, fderiv ℝ (pb_pair u v) x (Pi.single i 1) =
         pb_pair (pb_D i u) v x + pb_pair u (pb_D i v) x := by
       intro x
       obtain ⟨L, hL, hLi⟩ := hgd x
       rw [hL.fderiv, hLi]
     have hI1 : Integrable (fun x => fderiv ℝ f x (Pi.single i 1) * pb_pair u v x) := by
       simp only [hf']
       exact pb_int Q _ hQ hs1 u v
     have hI2 : Integrable (fun x => f x * fderiv ℝ (pb_pair u v) x (Pi.single i 1)) := by
       simp only [hg', mul_add]
       exact (pb_int Q _ hQ hs0 (pb_D i u) v).add (pb_int Q _ hQ hs0 u (pb_D i v))
     have hI3 : Integrable (fun x => f x * pb_pair u v x) := by
       exact pb_int Q _ hQ hs0 u v
     have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
       hI1 hI2 hI3 (fun x _ => (hfd x).differentiableAt)
       (fun x _ => (Classical.choose_spec (hgd x)).1.differentiableAt)
     have hlhs : (fun x => ((pb_wordF Q t (Sum.inr i :: w) x : ℝ) : ℂ) * pb_pair u v x) =
         fun x => fderiv ℝ f x (Pi.single i 1) * pb_pair u v x := by
       funext x
       rw [hf']
     have hsplit : (fun x => f x * fderiv ℝ (pb_pair u v) x (Pi.single i 1)) =
         fun x => (f x * pb_pair (pb_D i u) v x) + (f x * pb_pair u (pb_D i v) x) := by
       funext x
       rw [hg', mul_add]
     have hA : Integrable (fun x => f x * pb_pair (pb_D i u) v x) := by
       exact pb_int Q _ hQ hs0 (pb_D i u) v
     have hB : Integrable (fun x => f x * pb_pair u (pb_D i v) x) := by
       exact pb_int Q _ hQ hs0 u (pb_D i v)
     rw [hlhs, (neg_eq_iff_eq_neg.mpr hparts).symm, hsplit, integral_add hA hB]
     rw [show (∫ x, f x * pb_pair (pb_D i u) v x) =
         ∫ x, ((pb_wordF Q t w x : ℝ) : ℂ) * pb_pair (pb_D i u) v x from rfl,
       show (∫ x, f x * pb_pair u (pb_D i v) x) =
         ∫ x, ((pb_wordF Q t w x : ℝ) : ℂ) * pb_pair u (pb_D i v) x from rfl,
       ih hw, ih hw]
     simp only [pb_T, List.map_append, List.sum_append, List.map_map, Function.comp_def,
       ContinuousLinearMap.comp_apply, neg_mul]
     rw [pb_list_sum_neg, pb_list_sum_neg, neg_add]

end

end P6_B2

noncomputable section P6_B3
section PartB2
open MeasureTheory MvPolynomial

abbrev PbSch (n : ℕ) := SchwartzMap (Fin n → ℝ) ℂ
noncomputable abbrev pbN (n : ℕ) := schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ

theorem pb_cQ_real {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) {t : ℝ}
   (ht : t ≠ 0) (x : Fin n → ℝ) : pb_cQ Q t x = ((eval x Q ^ t : ℝ) : ℂ) := by
 unfold pb_cQ
 split_ifs with h
 · rw [Real.rpow_def_of_pos h, Complex.ofReal_exp]
   push_cast
   ring_nf
 · have h0 : eval x Q = 0 := le_antisymm (not_lt.mp h) (hQ x)
   rw [h0, Real.zero_rpow ht]
   simp

theorem pb_K_real {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q) {t : ℝ}
   (ht : t ≠ 0) (u v : PbSch n) :
   pb_K Q u v t = ∫ x, ((eval x Q ^ t : ℝ) : ℂ) * pb_pair u v x := by
 unfold pb_K pb_pair
 congr 1
 funext x
 rw [pb_cQ_real Q hQ ht x]

theorem pb_coe_list {α : Type*} (L : List α) (f : α → ℝ) (c : ℂ) :
   (((L.map f).sum : ℝ) : ℂ) * c = (L.map fun a => ((f a : ℝ) : ℂ) * c).sum := by
 induction L with
 | nil => simp
 | cons a L ih =>
   simp only [List.map_cons, List.sum_cons]
   rw [Complex.ofReal_add, add_mul, ih]

theorem pb_integrable_list_sum {n : ℕ} {α : Type*} (L : List α) (F : α → (Fin n → ℝ) → ℂ)
   (hF : ∀ a ∈ L, Integrable (F a)) : Integrable (fun x => (L.map fun a => F a x).sum) := by
 induction L with
 | nil =>
   simp only [List.map_nil, List.sum_nil]
   exact integrable_zero _ _ _
 | cons a L ih =>
   simp only [List.map_cons, List.sum_cons]
   exact (hF a (by simp)).add (ih fun b hb => hF b (by simp [hb]))

theorem pb_integral_list_sum {n : ℕ} {α : Type*} (L : List α) (F : α → (Fin n → ℝ) → ℂ)
   (hF : ∀ a ∈ L, Integrable (F a)) :
   ∫ x, (L.map fun a => F a x).sum = (L.map fun a => ∫ x, F a x).sum := by
 induction L with
 | nil => simp
 | cons a L ih =>
   simp only [List.map_cons, List.sum_cons]
   rw [integral_add (hF a (by simp))
     (pb_integrable_list_sum L F fun b hb => hF b (by simp [hb])),
     ih fun b hb => hF b (by simp [hb])]

theorem pb_rel {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (hQ : ∀ x, 0 ≤ eval x Q)
   (b : Polynomial ℝ) (M : ℕ) (W : List (Polynomial ℝ × List (Fin n ⊕ Fin n)))
   (hM : 1 ≤ M) (hW : ∀ w ∈ W, w.2.length ≤ M)
   (hid : ∀ t : ℝ, (W.map fun w =>
         MvPolynomial.C (w.1.eval t) * pa_num Q t w.2 * Q ^ (M - w.2.length)).sum =
       MvPolynomial.C (b.eval t) * Q ^ (M - 1))
   (f g : PbSch n) (hfg : ∀ x, pb_pair g g x = ((eval x Q : ℝ) : ℂ) * pb_pair f f x)
   (t : ℝ) (ht : (M : ℝ) + 1 ≤ t) :
   ((b.eval t : ℝ) : ℂ) * ∫ x, ((eval x Q ^ t : ℝ) : ℂ) * pb_pair f f x =
     (W.map fun w => ((w.1.eval t : ℝ) : ℂ) * ((pb_T w.2).map fun e => e.1 *
       ∫ x, ((eval x Q ^ t : ℝ) : ℂ) * pb_pair (e.2.1 g) (e.2.2 g) x).sum).sum := by
 have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
 have ht1 : 1 ≤ t := by linarith
 have hpt : ∀ x, ((b.eval t : ℝ) : ℂ) * (((eval x Q ^ t : ℝ) : ℂ) * pb_pair f f x) =
     (W.map fun w => ((w.1.eval t : ℝ) : ℂ) *
       (((pb_wordF Q t w.2 x : ℝ) : ℂ) * pb_pair g g x)).sum := by
   intro x
   have hb := pb_bern_pointwise Q hQ b M W hM hW hid t ht x
   have hl : (W.map fun w => ((w.1.eval t : ℝ) : ℂ) *
       (((pb_wordF Q t w.2 x : ℝ) : ℂ) * pb_pair g g x)) =
       (W.map fun w => (((w.1.eval t * pb_wordF Q t w.2 x : ℝ)) : ℂ) * pb_pair g g x) :=
     List.map_congr_left (fun w _ => by push_cast; ring)
   rw [hl, ← pb_coe_list W (fun w => w.1.eval t * pb_wordF Q t w.2 x), hb, hfg x,
     pb_rpow_split (hQ x) ht1]
   push_cast
   ring
 rw [← integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall hpt)]
 have hint : ∀ w ∈ W, Integrable (fun x => ((w.1.eval t : ℝ) : ℂ) *
     (((pb_wordF Q t w.2 x : ℝ) : ℂ) * pb_pair g g x)) := by
   intro w hw
   have hl : ((w.2.length : ℕ) : ℝ) ≤ M := by exact_mod_cast hW w hw
   exact (pb_int Q (pa_num Q t w.2) hQ (s := t - w.2.length) (by linarith) g g).const_mul _
 rw [pb_integral_list_sum W (fun w x => ((w.1.eval t : ℝ) : ℂ) *
     (((pb_wordF Q t w.2 x : ℝ) : ℂ) * pb_pair g g x)) hint]
 congr 1
 apply List.map_congr_left
 intro w hw
 have hl : ((w.2.length : ℕ) : ℝ) ≤ M := by exact_mod_cast hW w hw
 rw [integral_const_mul, pb_ibp Q hQ t w.2 (by linarith) g g]

theorem pb_extend {F G : ℂ → ℂ} {U : Set ℂ} (hF : AnalyticOnNhd ℂ F U)
   (hG : AnalyticOnNhd ℂ G U) (hU : IsPreconnected U) (c : ℝ)
   (hc : ∀ t : ℝ, c ≤ t → (t : ℂ) ∈ U) (heq : ∀ t : ℝ, c ≤ t → F t = G t) :
   Set.EqOn F G U := by
 have hz : ((c + 1 : ℝ) : ℂ) ∈ U := hc _ (by linarith)
 refine hF.eqOn_of_preconnected_of_frequently_eq hG hU hz ?_
 have ht : Filter.Tendsto (fun k : ℕ => (((c + 1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ))
     Filter.atTop (nhdsWithin ((c + 1 : ℝ) : ℂ) {((c + 1 : ℝ) : ℂ)}ᶜ) := by
   apply tendsto_nhdsWithin_iff.2
   constructor
   · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (c + 1)
     rw [add_zero] at h1
     exact (Complex.continuous_ofReal.tendsto _).comp h1
   · refine Filter.Eventually.of_forall fun k => ?_
     refine Set.mem_compl_singleton_iff.mpr ?_
     intro h
     have h' := Complex.ofReal_injective h
     have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
     linarith
 refine ht.frequently (Filter.Frequently.of_forall fun k => heq _ ?_)
 have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
 linarith

theorem pb_an_list {α : Type*} (L : List α) (F : α → ℂ → ℂ) (U : Set ℂ)
   (h : ∀ a ∈ L, AnalyticOnNhd ℂ (F a) U) :
   AnalyticOnNhd ℂ (fun t => (L.map fun a => F a t).sum) U := by
 induction L with
 | nil =>
   simp only [List.map_nil, List.sum_nil]
   exact analyticOnNhd_const
 | cons a L ih =>
   simp only [List.map_cons, List.sum_cons]
   exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem pb_an_poly (p : Polynomial ℝ) (U : Set ℂ) (hU : IsOpen U) :
   AnalyticOnNhd ℂ (fun t : ℂ => Polynomial.aeval t p) U :=
 (Polynomial.differentiable_aeval p).differentiableOn.analyticOnNhd hU

theorem pb_aeval_real (p : Polynomial ℝ) (t : ℝ) :
   Polynomial.aeval (t : ℂ) p = ((p.eval t : ℝ) : ℂ) := by
 have h := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) t p
 simpa using h

noncomputable def pb_LH {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (b : Polynomial ℝ) (f : PbSch n) (t : ℂ) : ℂ :=
 Polynomial.aeval t b * pb_K Q f f t

noncomputable def pb_RH {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
   (W : List (Polynomial ℝ × List (Fin n ⊕ Fin n))) (g : PbSch n) (t : ℂ) : ℂ :=
 (W.map fun w => Polynomial.aeval t w.1 *
   ((pb_T w.2).map fun e => e.1 * pb_K Q (e.2.1 g) (e.2.2 g) t).sum).sum

theorem pb_sup_mono {n : ℕ} {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) (g : PbSch n) :
   (s.sup (pbN n)) g ≤ (t.sup (pbN n)) g :=
 Seminorm.le_def.mp (Finset.sup_mono h) g

theorem pb_list_bound {n : ℕ} {β : Type*} (L : List β) (T : β → PbSch n → ℂ)
   (h : ∀ a ∈ L, ∃ (K : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ K ∧
     ∀ g, ‖T a g‖ ≤ K * ((s.sup (pbN n)) g) ^ 2) :
   ∃ (K : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ K ∧
     ∀ g, ‖(L.map fun a => T a g).sum‖ ≤ K * ((s.sup (pbN n)) g) ^ 2 := by
 induction L with
 | nil => exact ⟨0, ∅, le_rfl, fun g => by simp⟩
 | cons a L ih =>
   obtain ⟨K1, s1, hK1, h1⟩ := h a (by simp)
   obtain ⟨K2, s2, hK2, h2⟩ := ih fun b hb => h b (by simp [hb])
   refine ⟨K1 + K2, s1 ∪ s2, add_nonneg hK1 hK2, fun g => ?_⟩
   have e1 := pb_sup_mono (Finset.subset_union_left (s₁ := s1) (s₂ := s2)) g
   have e2 := pb_sup_mono (Finset.subset_union_right (s₁ := s1) (s₂ := s2)) g
   have p1 : ((s1.sup (pbN n)) g) ^ 2 ≤ (((s1 ∪ s2).sup (pbN n)) g) ^ 2 :=
     pow_le_pow_left₀ (apply_nonneg _ _) e1 2
   have p2 : ((s2.sup (pbN n)) g) ^ 2 ≤ (((s1 ∪ s2).sup (pbN n)) g) ^ 2 :=
     pow_le_pow_left₀ (apply_nonneg _ _) e2 2
   simp only [List.map_cons, List.sum_cons]
   calc ‖T a g + (L.map fun a => T a g).sum‖
       ≤ ‖T a g‖ + ‖(L.map fun a => T a g).sum‖ := norm_add_le _ _
     _ ≤ K1 * ((s1.sup (pbN n)) g) ^ 2 + K2 * ((s2.sup (pbN n)) g) ^ 2 :=
       add_le_add (h1 g) (h2 g)
     _ ≤ K1 * (((s1 ∪ s2).sup (pbN n)) g) ^ 2 + K2 * (((s1 ∪ s2).sup (pbN n)) g) ^ 2 := by
       gcongr
     _ = (K1 + K2) * (((s1 ∪ s2).sup (pbN n)) g) ^ 2 := by ring

theorem pb_RH_bound {n : ℕ} (Q : MvPolynomial (Fin n) ℝ)
   (W : List (Polynomial ℝ × List (Fin n ⊕ Fin n))) (σ : ℂ) (C : ℝ) (s : Finset (ℕ × ℕ))
   (hC : 0 ≤ C) (hK : ∀ u v : PbSch n,
     ‖pb_K Q u v σ‖ ≤ C * ((s.sup (pbN n)) u) * ((s.sup (pbN n)) v)) :
   ∃ (K : ℝ) (s' : Finset (ℕ × ℕ)), 0 ≤ K ∧
     ∀ g, ‖pb_RH Q W g σ‖ ≤ K * ((s'.sup (pbN n)) g) ^ 2 := by
 unfold pb_RH
 apply pb_list_bound
 intro w _
 obtain ⟨K, s', hK0, hin⟩ := pb_list_bound (pb_T w.2)
   (fun e g => e.1 * pb_K Q (e.2.1 g) (e.2.2 g) σ) (by
     intro e _
     obtain ⟨C1, s1, hC1, h1⟩ := pb_clm_bound e.2.1 s
     obtain ⟨C2, s2, hC2, h2⟩ := pb_clm_bound e.2.2 s
     refine ⟨‖e.1‖ * C * C1 * C2, s1 ∪ s2, by positivity, fun g => ?_⟩
     have e1 := pb_sup_mono (Finset.subset_union_left (s₁ := s1) (s₂ := s2)) g
     have e2 := pb_sup_mono (Finset.subset_union_right (s₁ := s1) (s₂ := s2)) g
     have a1 : (s.sup (pbN n)) (e.2.1 g) ≤ C1 * (((s1 ∪ s2).sup (pbN n)) g) :=
       (h1 g).trans (mul_le_mul_of_nonneg_left e1 hC1)
     have a2 : (s.sup (pbN n)) (e.2.2 g) ≤ C2 * (((s1 ∪ s2).sup (pbN n)) g) :=
       (h2 g).trans (mul_le_mul_of_nonneg_left e2 hC2)
     have hS : 0 ≤ ((s1 ∪ s2).sup (pbN n)) g := apply_nonneg _ _
     have hu0 : 0 ≤ (s.sup (pbN n)) (e.2.1 g) := apply_nonneg _ _
     have hv0 : 0 ≤ (s.sup (pbN n)) (e.2.2 g) := apply_nonneg _ _
     rw [norm_mul]
     calc ‖e.1‖ * ‖pb_K Q (e.2.1 g) (e.2.2 g) σ‖
         ≤ ‖e.1‖ * (C * ((s.sup (pbN n)) (e.2.1 g)) * ((s.sup (pbN n)) (e.2.2 g))) :=
           mul_le_mul_of_nonneg_left (hK _ _) (norm_nonneg _)
       _ ≤ ‖e.1‖ * (C * (C1 * (((s1 ∪ s2).sup (pbN n)) g)) *
             (C2 * (((s1 ∪ s2).sup (pbN n)) g))) := by
           gcongr
       _ = ‖e.1‖ * C * C1 * C2 * (((s1 ∪ s2).sup (pbN n)) g) ^ 2 := by ring)
 refine ⟨‖Polynomial.aeval σ w.1‖ * K, s', by positivity, fun g => ?_⟩
 rw [norm_mul, mul_assoc]
 exact mul_le_mul_of_nonneg_left (hin g) (norm_nonneg _)

theorem pb_two_le {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) (r : ℝ) (x : Fin n → ℝ)
   (h : 0 < eval x Q) : 2 ≤ (pb_cQ Q r x).re + (pb_cQ Q (-r : ℝ) x).re := by
 unfold pb_cQ
 rw [if_pos h, if_pos h, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_re,
   Complex.exp_ofReal_re]
 have h1 := Real.add_one_le_exp (r * Real.log (eval x Q))
 have h2 := Real.add_one_le_exp (-r * Real.log (eval x Q))
 linarith

theorem pb_pair_self {n : ℕ} (f : PbSch n) (x : Fin n → ℝ) :
   f x * (starRingEnd ℂ) (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
 rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem pb_sq_integrable {n : ℕ} (f : PbSch n) : Integrable (fun x => ‖f x‖ ^ 2) := by
 refine ((f.integrable (μ := volume)).norm.const_mul (SchwartzMap.seminorm ℂ 0 0 f)).mono'
   ((f.continuous.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
 rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
 exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ f x) (norm_nonneg _)

theorem lts_L2 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
   ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ f g : SchwartzMap (Fin n → ℝ) ℂ,
     (∀ x, g x = MvPolynomial.eval (fun i => (x i : ℂ)) P * f x) →
     ∫ x, ‖f x‖ ^ 2 ≤ (C * (s.sup (schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ)) g) ^ 2 := by
 obtain ⟨Q, hQ0, hQ, hQe⟩ := pb_reim P hP
 obtain ⟨b, M, W, hb, hM, hW, hid⟩ := lts_bern Q hQ0
 obtain ⟨δ, hδ, hint⟩ := pb4_integrable Q hQ0
 obtain ⟨r, hr, hbr⟩ : ∃ r ∈ Set.Ioo (0 : ℝ) (δ / 2),
     r ∉ b.roots.toFinset ∪ b.roots.toFinset.image Neg.neg :=
   (Set.Ioo_infinite (by linarith : (0 : ℝ) < δ / 2)).exists_notMem_finset _
 have hb1 : b.eval r ≠ 0 := by
   intro h0
   exact hbr (Finset.mem_union_left _ (by simp [Polynomial.mem_roots hb, h0]))
 have hb2 : b.eval (-r) ≠ 0 := by
   intro h0
   refine hbr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-r, ?_, by simp⟩))
   simp [Polynomial.mem_roots hb, h0]
 set U : Set ℂ := {t : ℂ | -(δ / 2) < t.re} with hUdef
 have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
 have hUc : IsPreconnected U := (convex_halfSpace_re_gt (-(δ / 2))).isPreconnected
 obtain ⟨sK, CK, hCK, hKb⟩ := pb_K_bound Q hQ δ hδ hint
 have hr' : |r| ≤ δ / 2 := by rw [abs_of_pos hr.1]; exact hr.2.le
 have hmr' : |-r| ≤ δ / 2 := by rw [abs_neg]; exact hr'
 obtain ⟨K1, s1, hK1, hB1⟩ := pb_RH_bound Q W ((r : ℝ) : ℂ) CK sK hCK (hKb r hr')
 obtain ⟨K2, s2, hK2, hB2⟩ := pb_RH_bound Q W ((-r : ℝ) : ℂ) CK sK hCK (hKb (-r) hmr')
 set c1 : ℝ := ‖((b.eval r : ℝ) : ℂ)‖
 set c2 : ℝ := ‖((b.eval (-r) : ℝ) : ℂ)‖
 have hc1 : 0 < c1 := norm_pos_iff.mpr (by exact_mod_cast hb1)
 have hc2 : 0 < c2 := norm_pos_iff.mpr (by exact_mod_cast hb2)
 set Kt : ℝ := (K1 / c1 + K2 / c2) / 2
 have hKt : 0 ≤ Kt := by positivity
 refine ⟨Real.sqrt Kt, s1 ∪ s2, Real.sqrt_nonneg _, fun f g hfg0 => ?_⟩
 have hfg : ∀ x, pb_pair g g x = ((eval x Q : ℝ) : ℂ) * pb_pair f f x := by
   intro x
   unfold pb_pair
   rw [hfg0 x, hQe x, map_mul]
   ring
 have hLan : AnalyticOnNhd ℂ (pb_LH Q b f) U :=
   (pb_an_poly b U hUo).mul (pb_K_analytic Q hQ δ hδ hint f f)
 have hRan : AnalyticOnNhd ℂ (pb_RH Q W g) U := by
   unfold pb_RH
   refine pb_an_list W _ U fun w _ => (pb_an_poly w.1 U hUo).mul ?_
   exact pb_an_list (pb_T w.2) _ U fun e _ =>
     analyticOnNhd_const.mul (pb_K_analytic Q hQ δ hδ hint _ _)
 have hEq : Set.EqOn (pb_LH Q b f) (pb_RH Q W g) U := by
   refine pb_extend hLan hRan hUc ((M : ℝ) + 1) (fun t ht => ?_) (fun t ht => ?_)
   · show -(δ / 2) < (t : ℂ).re
     rw [Complex.ofReal_re]
     have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
     linarith
   · have ht0 : t ≠ 0 := by
       have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
       intro h; rw [h] at ht; linarith
     simp only [pb_LH, pb_RH, pb_aeval_real, pb_K_real Q hQ ht0]
     exact pb_rel Q hQ b M W hM hW hid f g hfg t ht
 have hUr : ((r : ℝ) : ℂ) ∈ U := by
   show -(δ / 2) < ((r : ℝ) : ℂ).re
   rw [Complex.ofReal_re]; linarith [hr.1]
 have hUmr : ((-r : ℝ) : ℂ) ∈ U := by
   show -(δ / 2) < ((-r : ℝ) : ℂ).re
   rw [Complex.ofReal_re]; linarith [hr.2]
 have hJ : ∀ σ : ℝ, ((σ : ℝ) : ℂ) ∈ U → b.eval σ ≠ 0 →
     ‖pb_K Q f f σ‖ = ‖pb_RH Q W g σ‖ / ‖((b.eval σ : ℝ) : ℂ)‖ := by
   intro σ hσ hbσ
   have h := hEq hσ
   simp only [pb_LH, pb_aeval_real] at h
   have hne : ((b.eval σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hbσ
   rw [← h, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hne)]
 have hJr := hJ r hUr hb1
 have hJmr := hJ (-r) hUmr hb2
 have hIr := pb_K_integrable Q hQ δ hδ hint ((r : ℝ) : ℂ) hUr f f
 have hImr := pb_K_integrable Q hQ δ hδ hint ((-r : ℝ) : ℂ) hUmr f f
 have hpos := pb_Q_pos_ae Q hQ δ hδ hint
 have hmono : ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, ((pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re +
     (pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re) / 2 := by
   have h1 : Integrable (fun x => (pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re) := hIr.re
   have h2 : Integrable (fun x => (pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re) :=
     hImr.re
   refine integral_mono_ae (pb_sq_integrable f) ((h1.add h2).div_const 2) ?_
   filter_upwards [hpos] with x hx
   have h2 := pb_two_le Q r x hx
   rw [pb_pair_self f x, Complex.re_mul_ofReal, Complex.re_mul_ofReal]
   have : 0 ≤ ‖f x‖ ^ 2 := by positivity
   nlinarith
 have hval : ∫ x, ((pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re +
     (pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re) / 2 =
     ((pb_K Q f f r).re + (pb_K Q f f (-r : ℝ)).re) / 2 := by
   have h1 : Integrable (fun x => (pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re) := hIr.re
   have h2 : Integrable (fun x => (pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re) :=
     hImr.re
   have h3 : ∫ x, (pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re =
       (∫ x, pb_cQ Q r x * (f x * (starRingEnd ℂ) (f x))).re := integral_re hIr
   have h4 : ∫ x, (pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re =
       (∫ x, pb_cQ Q (-r : ℝ) x * (f x * (starRingEnd ℂ) (f x))).re := integral_re hImr
   rw [integral_div, integral_add h1 h2, h3, h4]
   rfl
 have hS1 := pb_sup_mono (Finset.subset_union_left (s₁ := s1) (s₂ := s2)) g
 have hS2 := pb_sup_mono (Finset.subset_union_right (s₁ := s1) (s₂ := s2)) g
 set S := ((s1 ∪ s2).sup (pbN n)) g
 have hS : 0 ≤ S := apply_nonneg _ _
 have q1 : ((s1.sup (pbN n)) g) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (apply_nonneg _ _) hS1 2
 have q2 : ((s2.sup (pbN n)) g) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (apply_nonneg _ _) hS2 2
 have k1 : (pb_K Q f f r).re ≤ K1 / c1 * S ^ 2 := by
   refine (Complex.re_le_norm _).trans ?_
   rw [hJr, div_le_iff₀ hc1]
   calc ‖pb_RH Q W g r‖ ≤ K1 * ((s1.sup (pbN n)) g) ^ 2 := hB1 g
     _ ≤ K1 * S ^ 2 := mul_le_mul_of_nonneg_left q1 hK1
     _ = K1 / c1 * S ^ 2 * c1 := by field_simp
 have k2 : (pb_K Q f f (-r : ℝ)).re ≤ K2 / c2 * S ^ 2 := by
   refine (Complex.re_le_norm _).trans ?_
   rw [hJmr, div_le_iff₀ hc2]
   calc ‖pb_RH Q W g ((-r : ℝ) : ℂ)‖ ≤ K2 * ((s2.sup (pbN n)) g) ^ 2 := hB2 g
     _ ≤ K2 * S ^ 2 := mul_le_mul_of_nonneg_left q2 hK2
     _ = K2 / c2 * S ^ 2 * c2 := by field_simp
 rw [mul_pow, Real.sq_sqrt hKt]
 calc ∫ x, ‖f x‖ ^ 2 ≤ ((pb_K Q f f r).re + (pb_K Q f f (-r : ℝ)).re) / 2 :=
       hmono.trans_eq hval
   _ ≤ (K1 / c1 * S ^ 2 + K2 / c2 * S ^ 2) / 2 := by linarith
   _ = Kt * S ^ 2 := by ring

end PartB2


end P6_B3

noncomputable section P6_C
noncomputable section PartC
open MvPolynomial (C X pderiv eval eval_C eval_X induction_on)
open MeasureTheory SchwartzMap LineDeriv FourierTransform

abbrev pc_S (n : ℕ) := SchwartzMap (Fin n → ℝ) ℂ

variable {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (i j : Fin n) (f g : pc_S n) (x : Fin n → ℝ)

def pc_e : Fin n → ℝ := fun j => if i = j then (1 : ℝ) else 0

def pc_ev : ℂ := eval (fun i => (x i : ℂ)) Q

theorem pc_ev_add : pc_ev (P + Q) x = pc_ev P x + pc_ev Q x := by simp [pc_ev]

theorem pc_ev_mul : pc_ev (P * Q) x = pc_ev P x * pc_ev Q x := by simp [pc_ev]

theorem pc_ev_growth : Function.HasTemperateGrowth (pc_ev Q) := by
 induction Q using induction_on with
 | C a =>
   rw [show pc_ev (C a) = fun _ : Fin n → ℝ => a from funext fun x => by simp [pc_ev]]
   exact Function.HasTemperateGrowth.const a
 | add p q hp hq =>
   rw [show pc_ev (p + q) = pc_ev p + pc_ev q from funext fun x => pc_ev_add p q x]
   exact hp.add hq
 | mul_X p i hp =>
   rw [show pc_ev (p * X i) = pc_ev p * ⇑(Complex.ofRealCLM.comp
       (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) from
     funext fun x => by simp [pc_ev]]
   exact hp.mul (ContinuousLinearMap.hasTemperateGrowth _)

def pc_M : pc_S n →L[ℂ] pc_S n := smulLeftCLM ℂ (pc_ev Q)

theorem pc_M_apply : pc_M Q f x = pc_ev Q x * f x := by
 rw [pc_M, smulLeftCLM_apply_apply (pc_ev_growth Q), smul_eq_mul]

def pc_D : pc_S n →L[ℂ] pc_S n := lineDerivOpCLM ℂ (pc_S n) (pc_e i)

theorem pc_D_hd : HasDerivAt (fun t : ℝ => f (x + t • pc_e i)) (pc_D i f x) 0 :=
 (f.hasFDerivAt x).hasLineDerivAt (pc_e i)

theorem pc_ev_hd :
   HasDerivAt (fun t : ℝ => pc_ev Q (x + t • pc_e i)) (pc_ev (pderiv i Q) x) 0 := by
 induction Q using induction_on with
 | C a => simpa [pc_ev] using hasDerivAt_const (0 : ℝ) a
 | add p q hp hq =>
   simp only [map_add, pc_ev_add]
   exact hp.add hq
 | mul_X p j hp =>
   have h2 : HasDerivAt (fun t : ℝ => x j + t * pc_e i j) (pc_e i j) 0 := by
     have h := ((hasDerivAt_id (0 : ℝ)).mul_const (pc_e i j)).const_add (x j)
     rw [one_mul] at h
     exact h
   have h4 : pc_ev (pderiv i (X j)) x = ((pc_e i j : ℝ) : ℂ) := by
     by_cases hij : i = j
     · subst hij
       simp [pc_ev, pc_e]
     · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
       simp [pc_ev, pc_e, hij]
   have h5 : pc_ev (pderiv i (p * X j)) x =
       pc_ev (pderiv i p) x * ((x j + (0 : ℝ) * pc_e i j : ℝ) : ℂ) +
         pc_ev p (x + (0 : ℝ) • pc_e i) * ((pc_e i j : ℝ) : ℂ) := by
     rw [MvPolynomial.pderiv_mul, pc_ev_add, pc_ev_mul, pc_ev_mul, h4]
     simp [pc_ev]
   rw [h5, show (fun t : ℝ => pc_ev (p * X j) (x + t • pc_e i)) =
       (fun t : ℝ => pc_ev p (x + t • pc_e i)) *
         fun t : ℝ => ((x j + t * pc_e i j : ℝ) : ℂ) from funext fun t => by simp [pc_ev]]
   exact hp.mul h2.ofReal_comp

theorem pc_D_M :
   pc_D i (pc_M Q f) x = pc_ev (pderiv i Q) x * f x + pc_ev Q x * pc_D i f x := by
 have h2 := pc_D_hd i (pc_M Q f) x
 simp only [pc_M_apply] at h2
 have h4 := h2.unique ((pc_ev_hd Q i x).mul (pc_D_hd i f x))
 rw [zero_smul, add_zero] at h4
 exact h4

def pc_H (p : pc_S n → ℝ) : Prop := ∀ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 →
 ∃ q : Seminorm ℂ (pc_S n), Continuous q ∧ ∀ f, p f ≤ q (pc_M Q f)

variable {p p' : pc_S n → ℝ}

theorem pc_mono (h : ∀ f, p f ≤ p' f) (hp : pc_H p') : pc_H p := fun Q hQ =>
 let ⟨q, hq, hb⟩ := hp Q hQ
 ⟨q, hq, fun f => (h f).trans (hb f)⟩

theorem pc_add (hp : pc_H p) (hp' : pc_H p') : pc_H (fun f => p f + p' f) := fun Q hQ =>
 let ⟨q, hq, hb⟩ := hp Q hQ
 let ⟨q', hq', hb'⟩ := hp' Q hQ
 ⟨q + q', hq.add hq', fun f => add_le_add (hb f) (hb' f)⟩

theorem pc_sum {ι : Type*} (s : Finset ι) (p : ι → pc_S n → ℝ) (hp : ∀ i, pc_H (p i)) :
   pc_H (fun f => ∑ i ∈ s, p i f) := by
 classical
 induction s using Finset.induction_on with
 | empty => exact fun Q _ => ⟨0, continuous_const, fun f => by simp⟩
 | insert a s ha ih =>
   simp only [Finset.sum_insert ha]
   exact pc_add (hp a) ih

theorem pc_mul (c : NNReal) (hp : pc_H p) : pc_H (fun f => (c : ℝ) * p f) := fun Q hQ =>
 let ⟨q, hq, hb⟩ := hp Q hQ
 have hc : Continuous fun f => (c : ℝ) * q f := continuous_const.mul hq
 ⟨c • q, hc, fun f => mul_le_mul_of_nonneg_left (hb f) c.2⟩

theorem pc_HM (hp : pc_H p) : pc_H (fun f => p (pc_M P f)) := by
 intro Q hQ
 obtain ⟨q, hq, hb⟩ := hp Q hQ
 refine ⟨q.comp (pc_M P).toLinearMap, hq.comp (pc_M P).continuous, fun f => ?_⟩
 have h2 := hb (pc_M P f)
 rw [show pc_M Q (pc_M P f) = pc_M P (pc_M Q f) by ext; simp only [pc_M_apply]; ring] at h2
 exact h2

theorem pc_HD (hp : pc_H p) : pc_H (fun f => p (pc_D i f)) := by
 intro Q hQ
 obtain ⟨q, hq, hb⟩ := hp (Q * Q) (mul_ne_zero hQ hQ)
 let T : pc_S n →L[ℂ] pc_S n := (pc_M Q).comp (pc_D i) - pc_M (pderiv i Q)
 refine ⟨q.comp T.toLinearMap, hq.comp T.continuous, fun f => ?_⟩
 have h2 := hb (pc_D i f)
 rw [show pc_M (Q * Q) (pc_D i f) = T (pc_M Q f) by
   ext x
   show _ = pc_M Q (pc_D i (pc_M Q f)) x - pc_M (pderiv i Q) (pc_M Q f) x
   simp only [pc_M_apply, pc_D_M, pc_ev_mul]
   ring] at h2
 exact h2

abbrev pc_A (n : ℕ) := schwartzSeminormFamily ℂ (Fin n → ℝ) ℂ

theorem pc_W (n : ℕ) : WithSeminorms (pc_A n) := schwartz_withSeminorms ℂ (Fin n → ℝ) ℂ

theorem pc_L2 : pc_H (fun f : pc_S n => √(∫ x, ‖f x‖ ^ 2)) := by
 intro Q hQ
 obtain ⟨C, s, hC, h⟩ := lts_L2 Q hQ
 let q : Seminorm ℂ (pc_S n) := s.sup (pc_A n)
 have hc : Continuous fun f => q f := Seminorm.continuous_finsetSup fun i _ =>
   (pc_W n).continuous_seminorm i
 have hc' : Continuous fun f => C * q f := continuous_const.mul hc
 let c : NNReal := ⟨C, hC⟩
 exact ⟨c • q, hc', fun f => Real.sqrt_le_iff.2 ⟨mul_nonneg hC (apply_nonneg q _),
   h f (pc_M Q f) fun x => pc_M_apply Q f x⟩⟩

def pc_u : ℂ := ((∏ i, (1 + x i ^ 2)⁻¹ : ℝ) : ℂ)

theorem pc_u_mem : MemLp (pc_u (n := n)) 2 := by
 have hc : Continuous (pc_u (n := n)) := by
   refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ => ?_)
   exact Continuous.inv₀ (by fun_prop) fun x => by positivity
 rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
 have h1 : Integrable (fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2) := by
   refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable
     ((Continuous.inv₀ (by fun_prop) fun t => by positivity).pow 2))
     (Filter.Eventually.of_forall fun t => ?_)
   have h0 : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
   have h2 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
   rw [Real.norm_of_nonneg (by positivity)]
   nlinarith
 refine (Integrable.fintype_prod (f := fun _ : Fin n => fun t : ℝ => ((1 + t ^ 2)⁻¹) ^ 2)
   (μ := fun _ => volume) fun _ => h1).congr (Filter.Eventually.of_forall fun x => ?_)
 show ∏ i, ((1 + x i ^ 2)⁻¹) ^ 2 = ‖((∏ i, (1 + x i ^ 2)⁻¹ : ℝ) : ℂ)‖ ^ 2
 rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => by positivity),
   Finset.prod_pow]

theorem pc_L1 : pc_H (fun f : pc_S n => ∫ x, ‖f x‖) := by
 let w : MvPolynomial (Fin n) ℂ := ∏ i, (1 + X i ^ 2)
 refine pc_mono (fun f => ?_) (pc_mul ⟨√(∫ x : Fin n → ℝ, ‖pc_u x‖ ^ 2), Real.sqrt_nonneg _⟩
   (pc_HM w pc_L2))
 have h2 : ENNReal.ofReal 2 = 2 := by simp
 have h := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := volume)
   (f := pc_u (n := n)) (g := fun x => pc_M w f x) Real.HolderConjugate.two_two
   (by rw [h2]; exact pc_u_mem) (by rw [h2]; exact (pc_M w f).memLp 2 volume)
 have h3 : ∀ x : Fin n → ℝ, ‖pc_u x‖ * ‖pc_M w f x‖ = ‖f x‖ := by
   intro x
   have h5 : pc_ev w x = ((∏ i, (1 + x i ^ 2) : ℝ) : ℂ) := by simp [pc_ev, w]
   have h4 : (∏ i, (1 + x i ^ 2)⁻¹ : ℝ) * ∏ i, (1 + x i ^ 2) = 1 := by
     rw [← Finset.prod_mul_distrib]
     exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (by positivity)
   rw [pc_M_apply, h5, pc_u, ← norm_mul, ← mul_assoc, ← Complex.ofReal_mul, h4,
     Complex.ofReal_one, one_mul]
 simp only [h3, Real.rpow_two, ← Real.sqrt_eq_rpow] at h
 exact h

abbrev pc_T (n : ℕ) := SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ

abbrev pc_L (n : ℕ) := EuclideanSpace.equiv (Fin n) ℝ

def pc_J (n : ℕ) : pc_S n →L[ℂ] pc_T n :=
 compCLMOfContinuousLinearEquiv ℂ (pc_L n)

def pc_K (n : ℕ) : pc_T n →L[ℂ] pc_S n :=
 compCLMOfContinuousLinearEquiv ℂ (pc_L n).symm

def pc_F (n : ℕ) : pc_S n →L[ℂ] pc_S n :=
 (pc_K n).comp ((fourierCLM ℂ (pc_T n)).comp (pc_J n))

def pc_G (n : ℕ) : pc_S n →L[ℂ] pc_S n :=
 (pc_K n).comp ((fourierInvCLM ℂ (pc_T n)).comp (pc_J n))

theorem pc_F_eq : pc_F n f = pc_K n (fourier (pc_J n f)) := rfl

theorem pc_G_F : pc_G n (pc_F n f) = f := by
 show pc_K n (fourierInv (pc_J n (pc_K n (fourier (pc_J n f))))) = f
 rw [show ∀ h, pc_J n (pc_K n h) = h from fun _ => rfl, fourierInv_fourier_eq]
 rfl

def pc_v : EuclideanSpace ℝ (Fin n) := (pc_L n).symm (pc_e i)

theorem pc_J_D : pc_J n (pc_D i f) = lineDerivOp (pc_v i) (pc_J n f) := by
 rw [pc_J, lineDerivOp_compCLMOfContinuousLinearEquiv, pc_v,
   ContinuousLinearEquiv.apply_symm_apply]
 rfl

theorem pc_D_K (h : pc_T n) : pc_D i (pc_K n h) = pc_K n (lineDerivOp (pc_v i) h) :=
 lineDerivOp_compCLMOfContinuousLinearEquiv ℂ (pc_e i) (pc_L n).symm h

theorem pc_inner (h : pc_T n) (y : EuclideanSpace ℝ (Fin n)) :
   smulLeftCLM ℂ (inner ℝ · (pc_v i)) h y = (y i : ℂ) * h y := by
 rw [smulLeftCLM_apply_apply (by fun_prop), EuclideanSpace.inner_eq_star_dotProduct,
   show WithLp.ofLp (pc_v i) = pc_e i from rfl, Complex.real_smul]
 simp [dotProduct, pc_e]

def pc_c : ℂ := 2 * Real.pi * Complex.I

theorem pc_c_ne : pc_c ≠ 0 := Complex.two_pi_I_ne_zero

theorem pc_F_D : pc_F n (pc_D i f) x = pc_c * x i * pc_F n f x := by
 rw [pc_F_eq, pc_J_D, fourier_lineDerivOp_eq]
 exact (congrArg (pc_c * ·) (pc_inner i (fourier (pc_J n f))
   ((pc_L n).symm x))).trans (mul_assoc _ _ _).symm

theorem pc_D_F : pc_D i (pc_F n f) = pc_F n (pc_M (C (-pc_c) * X i) f) := by
 rw [pc_F_eq f, pc_D_K, lineDerivOp_fourier_eq, pc_F_eq]
 refine congrArg (fun h => pc_K n (fourier h)) ?_
 ext y
 refine (congrArg (-pc_c * ·) (pc_inner i (pc_J n f) y)).trans ?_
 rw [show pc_J n (pc_M (C (-pc_c) * X i) f) y = pc_M (C (-pc_c) * X i) f y.ofLp from rfl,
   pc_M_apply, pc_ev_mul]
 simp only [pc_ev, eval_C, eval_X]
 exact (mul_assoc _ _ _).symm

theorem pc_F_norm : ‖pc_F n f x‖ ≤ ∫ y, ‖f y‖ := by
 refine (norm_fourier_apply_le_toLp_one (pc_J n f)
   ((pc_L n).symm x)).trans (le_of_eq ?_)
 rw [norm_toLp_one]
 exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp
   (MeasurableEquiv.measurableEmbedding _) fun y => ‖f y‖

theorem pc_FX (hp : pc_H fun f => p (pc_F n f)) :
   pc_H fun f => p (pc_M (X j) (pc_F n f)) := by
 have h : ∀ f, pc_M (X j) (pc_F n f) = pc_F n (pc_D j (pc_M (C pc_c⁻¹) f)) := by
   intro f
   have h1 : pc_M (C pc_c⁻¹) f = pc_c⁻¹ • f := by
     ext x
     simp [pc_M_apply, pc_ev]
   ext x
   rw [h1, pc_F_D, map_smul, smul_apply, pc_M_apply, smul_eq_mul]
   have := pc_c_ne
   simp only [pc_ev, eval_X]
   field_simp
 simp only [h]
 exact pc_HM _ (pc_HD j hp)

theorem pc_Fpow (k : ℕ) (p : pc_S n → ℝ) (hp : pc_H fun f => p (pc_F n f)) :
   pc_H fun f => p (pc_M (X j ^ k) (pc_F n f)) := by
 induction k generalizing p with
 | zero =>
   have h : ∀ g : pc_S n, pc_M (X j ^ 0) g = g := fun g => by
     ext x
     simp [pc_M_apply, pc_ev]
   simpa only [h] using hp
 | succ k ih =>
   have h : ∀ g : pc_S n, pc_M (X j ^ (k + 1)) g = pc_M (X j) (pc_M (X j ^ k) g) := fun g => by
     ext x
     simp only [pc_M_apply, pow_succ, pc_ev_mul]
     ring
   simp only [h]
   exact ih (fun g => p (pc_M (X j) g)) (pc_FX j hp)

theorem pc_Fit (m : ℕ) (b : Fin m → Fin n) (p : pc_S n → ℝ) (hp : pc_H fun f => p (pc_F n f)) :
   pc_H fun f => p (iteratedLineDerivOp (fun j => pc_e (b j)) (pc_F n f)) := by
 induction m generalizing p with
 | zero => exact hp
 | succ m ih =>
   refine ih (fun j => b j.succ) (fun g => p (pc_D (b 0) g)) ?_
   simp only [pc_D_F]
   exact pc_HM _ hp

abbrev pc_N (f : pc_S n) : ℝ := SchwartzMap.seminorm ℂ 0 0 f

theorem pc_Fsup : pc_H fun f : pc_S n => pc_N (pc_F n f) := by
 refine pc_mono (fun f => ?_) pc_L1
 refine seminorm_le_bound ℂ 0 0 _ (integral_nonneg fun x => norm_nonneg _) fun x => ?_
 rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
 exact pc_F_norm f x

theorem pc_multi {m : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℂ) :
   ‖T‖ ≤ ∑ b : Fin m → Fin n, ‖T fun j => pc_e (b j)‖ := by
 classical
 refine ContinuousMultilinearMap.opNorm_le_bound
   (Finset.sum_nonneg fun b _ => norm_nonneg _) fun v => ?_
 have h1 : v = fun j => ∑ i, v j i • pc_e i := funext fun j => pi_eq_sum_univ (v j)
 have h2 : T v = ∑ b : Fin m → Fin n, (∏ j, v j (b j)) • T fun j => pc_e (b j) := by
   conv_lhs => rw [h1]
   exact (T.toMultilinearMap.map_sum fun j i => v j i • pc_e i).trans
     (Finset.sum_congr rfl fun b _ =>
       T.toMultilinearMap.map_smul_univ (fun j => v j (b j)) fun j => pc_e (b j))
 rw [h2, Finset.sum_mul]
 refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
 rw [norm_smul, mul_comm, norm_prod]
 gcongr with j
 exact norm_le_pi_norm (v j) (b j)

theorem pc_npow (k : ℕ) : ‖x‖ ^ k ≤ 1 + ∑ j, ‖x j‖ ^ k := by
 have h0 : 0 ≤ ∑ j, ‖x j‖ ^ k := Finset.sum_nonneg fun j _ => by positivity
 rcases isEmpty_or_nonempty (Fin n) with h | h
 · rw [le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).2 fun j => (h.false j).elim)
     (norm_nonneg x)]
   linarith [pow_le_one₀ (n := k) (le_refl (0 : ℝ)) zero_le_one]
 · obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖x j‖
   linarith [pow_le_pow_left₀ (norm_nonneg x) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj) k,
     Finset.single_le_sum (f := fun j => ‖x j‖ ^ k) (fun j _ => by positivity)
       (Finset.mem_univ j)]

theorem pc_sem (k m : ℕ) : SchwartzMap.seminorm ℂ k m g ≤ ∑ b : Fin m → Fin n,
   (pc_N (iteratedLineDerivOp (fun j => pc_e (b j)) g) +
     ∑ j, pc_N (pc_M (X j ^ k)
       (iteratedLineDerivOp (fun j => pc_e (b j)) g))) := by
 refine seminorm_le_bound ℂ k m g (Finset.sum_nonneg fun b _ =>
   add_nonneg (apply_nonneg _ _) (Finset.sum_nonneg fun j _ => apply_nonneg _ _)) fun x => ?_
 refine (mul_le_mul_of_nonneg_left (pc_multi _) (by positivity)).trans ?_
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun b _ => ?_
 rw [← iteratedLineDerivOp_eq_iteratedFDeriv]
 generalize (iteratedLineDerivOp (fun j => pc_e (b j)) g : pc_S n) = h
 refine (mul_le_mul_of_nonneg_right (pc_npow x k) (norm_nonneg _)).trans ?_
 rw [add_mul, one_mul, Finset.sum_mul]
 refine add_le_add (norm_le_seminorm ℂ h x) (Finset.sum_le_sum fun j _ => ?_)
 rw [show ‖x j‖ ^ k * ‖h x‖ = ‖pc_M (X j ^ k) h x‖ by simp [pc_M_apply, pc_ev]]
 exact norm_le_seminorm ℂ _ x

theorem pc_Fsem (k m : ℕ) : pc_H fun f : pc_S n => SchwartzMap.seminorm ℂ k m (pc_F n f) := by
 refine pc_mono (fun f => pc_sem (pc_F n f) k m) (pc_sum _ _ fun b => pc_add
   (pc_Fit m b pc_N pc_Fsup) (pc_sum _ _ fun j => ?_))
 exact pc_Fit m b (fun g => pc_N (pc_M (X j ^ k) g))
   (pc_Fpow j k pc_N pc_Fsup)

theorem pc_all (p : Seminorm ℂ (pc_S n)) (hp : Continuous p) : pc_H fun f => p f := by
 obtain ⟨s, C, _, h⟩ := Seminorm.bound_of_continuous (pc_W n)
   (p.comp (pc_G n).toLinearMap) (hp.comp (pc_G n).continuous)
 refine pc_mono (fun f => ?_) (pc_mul C (pc_sum s (fun (i : ℕ × ℕ) f =>
   SchwartzMap.seminorm ℂ i.1 i.2 (pc_F n f)) fun i => pc_Fsem i.1 i.2))
 have h2 : p (pc_G n (pc_F n f)) ≤ (C : ℝ) * s.sup (pc_A n) (pc_F n f) :=
   Seminorm.le_def.1 h (pc_F n f)
 rw [pc_G_F] at h2
 refine h2.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
 refine (Seminorm.le_def.1 (Seminorm.finset_sup_le_sum _ s) (pc_F n f)).trans (le_of_eq ?_)
 rw [sum_apply]
 rfl

theorem pc_extend (hQ : Q ≠ 0) (u : pc_S n →L[ℂ] ℂ) :
   ∃ v : pc_S n →L[ℂ] ℂ, ∀ f, v (pc_M Q f) = u f := by
 obtain ⟨q, hq, hb⟩ := pc_all ((normSeminorm ℂ ℂ).comp u.toLinearMap)
   (continuous_norm.comp u.continuous) Q hQ
 have hb' : ∀ f, ‖u f‖ ≤ q (pc_M Q f) := hb
 have key : ∀ f g, pc_M Q f = pc_M Q g → u f = u g := by
   intro f g h
   have h1 := hb' (f - g)
   rw [map_sub, map_sub, h, sub_self, map_zero] at h1
   exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
 let S : Submodule ℂ (pc_S n) := LinearMap.range (pc_M Q).toLinearMap
 have hS : ∀ y : S, ∃ f, pc_M Q f = (y : pc_S n) := fun y => y.2
 choose r hr using hS
 let v0 : S →ₗ[ℂ] ℂ :=
   { toFun := fun y => u (r y)
     map_add' := fun y z => by
       rw [← map_add]
       exact key _ _ (by simp only [map_add, hr, Submodule.coe_add])
     map_smul' := fun c y => by
       rw [RingHom.id_apply, ← map_smul]
       exact key _ _ (by simp only [map_smul, hr, Submodule.coe_smul]) }
 haveI := (pc_W n).toPolynormableSpace
 obtain ⟨v, hv, _⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm S v0 hq
   fun y => by
     have h := hb' (r y)
     rw [hr] at h
     exact h
 exact ⟨v, fun f => (hv ⟨pc_M Q f, ⟨f, rfl⟩⟩).trans (key _ _ (hr _))⟩

open OMA.S_mo_118546

def pc_mon (a : Fin n → ℕ) (l : List (Fin n)) : pc_S n :=
 l.foldr (fun i g => (fun h : pc_S n => -pc_D i h)^[a i] g) f

theorem pc_it (k : ℕ) (u : TD n) :
   (partialOp i)^[k] u f = u ((fun h : pc_S n => -pc_D i h)^[k] f) := by
 induction k generalizing u with
 | zero => rfl
 | succ k ih =>
   rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']
   rfl

theorem pc_foldl (a : Fin n → ℕ) (l : List (Fin n)) (u : TD n) :
   (l.foldl (fun v i => (partialOp i)^[a i] v) u) f = u (pc_mon f a l) := by
 induction l generalizing u with
 | nil => rfl
 | cons i l ih =>
   rw [List.foldl_cons, ih, pc_it]
   rfl

theorem pc_F_it (k : ℕ) :
   pc_F n ((fun h : pc_S n => -pc_D i h)^[k] f) x = (-pc_c * x i) ^ k * pc_F n f x := by
 induction k with
 | zero => rw [Function.iterate_zero, id, pow_zero, one_mul]
 | succ k ih =>
   rw [Function.iterate_succ_apply', map_neg, neg_apply, pc_F_D, ih, pow_succ]
   ring

theorem pc_F_mon (a : Fin n → ℕ) (l : List (Fin n)) :
   pc_F n (pc_mon f a l) x = (l.map fun i => (-pc_c * x i) ^ a i).prod * pc_F n f x := by
 induction l with
 | nil => rw [List.map_nil, List.prod_nil, one_mul]; rfl
 | cons i l ih =>
   rw [show pc_mon f a (i :: l) = (fun h : pc_S n => -pc_D i h)^[a i] (pc_mon f a l) from rfl,
     pc_F_it, ih, List.map_cons, List.prod_cons, mul_assoc]

def pc_sym : MvPolynomial (Fin n) ℂ :=
 MvPolynomial.bind₁ (fun i => C (-pc_c) * X i) P

theorem pc_sym_eval (y : Fin n → ℂ) :
   eval y (pc_sym P) = eval (fun i => -pc_c * y i) P := by
 induction P using induction_on with
 | C a => simp [pc_sym]
 | add p q hp hq => simp only [pc_sym, map_add] at *; rw [hp, hq]
 | mul_X p i hp => simp only [pc_sym, map_mul] at *; rw [hp]; simp

theorem pc_sym_ne (hP : P ≠ 0) : pc_sym P ≠ 0 := by
 refine fun h => hP (MvPolynomial.funext fun y => ?_)
 have h1 := pc_sym_eval P fun i => (-pc_c)⁻¹ * y i
 rw [h, map_zero, show (fun i => -pc_c * ((-pc_c)⁻¹ * y i)) = y from funext fun i =>
   mul_inv_cancel_left₀ (neg_ne_zero.2 pc_c_ne) _] at h1
 rw [map_zero, ← h1]

def pc_op : pc_S n :=
 ∑ a ∈ P.support, P.coeff a • pc_mon f (fun i => a i) (List.finRange n)

theorem pc_F_op : pc_F n (pc_op P f) = pc_M (pc_sym P) (pc_F n f) := by
 ext x
 rw [pc_M_apply, pc_ev, pc_sym_eval, MvPolynomial.eval_eq', pc_op, map_sum, sum_apply,
   Finset.sum_mul]
 refine Finset.sum_congr rfl fun a _ => ?_
 rw [map_smul, smul_apply, pc_F_mon, Fin.prod_univ_def, smul_eq_mul, mul_assoc]

theorem pc_apply (u : TD n) : applySymbol P u f = u (pc_op P f) := by
 rw [applySymbol, pc_op, map_sum, sum_apply]
 refine Finset.sum_congr rfl fun a _ => ?_
 rw [map_smul, smul_apply, pc_foldl]

end PartC

theorem OMA.solution : type_of% @OMA.S_mo_118546.main := by
 intro n P hP u
 let u' : pc_S n →L[ℂ] ℂ := ContinuousLinearMap.comp (show pc_S n →L[ℂ] ℂ from u) (pc_G n)
 obtain ⟨v, hv⟩ := pc_extend (pc_sym P) (pc_sym_ne P hP) u'
 refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (v.comp (pc_F n)),
   DFunLike.ext _ _ fun f => ?_⟩
 rw [pc_apply]
 exact (congrArg v (pc_F_op P f)).trans ((hv _).trans (congrArg u (pc_G_F f)))


end P6_C
