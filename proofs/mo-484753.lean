import OMAStatements.S_mo_484753
import Mathlib

namespace OMA.S_mo_484753

open Module

theorem d_det_one {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hpos : ∀ x, B x x = 0 → x = 0)
    (S : E →ₗ[ℝ] E) (hS : ∀ x y, B (S x) (S y) = B x y)
    (hinj : ∀ x, S x + x = 0 → x = 0) : LinearMap.det S = 1 := by
  have hφ : Function.Injective B := by
    intro x y hxy
    have h1 : B (x - y) (x - y) = 0 := by
      rw [map_sub B x y, hxy, sub_self, LinearMap.zero_apply]
    exact sub_eq_zero.1 (hpos _ h1)
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    LinearMap.linearEquivOfInjective B hφ (Subspace.dual_finrank_eq).symm
  have he : ∀ x, e x = B x := fun x => rfl
  have hker : LinearMap.ker (S + LinearMap.id) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hinj x
    simpa using hx
  have hd : LinearMap.det (S + LinearMap.id) ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) hker
  have key : S.dualMap ∘ₗ ((e : E →ₗ[ℝ] Module.Dual ℝ E) ∘ₗ (S + LinearMap.id) ∘ₗ
      (e.symm : Module.Dual ℝ E →ₗ[ℝ] E)) = (S + LinearMap.id).dualMap := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
      LinearMap.add_apply, LinearMap.id_apply]
    rw [he]
    have hf : B (e.symm f) = f := by rw [← he, e.apply_symm_apply]
    generalize hx : e.symm f = x at hf ⊢
    subst hf
    have e1 : B (S x + x) (S v) = B x v + B x (S v) := by
      rw [map_add, LinearMap.add_apply, hS]
    have e2 : B x (S v + v) = B x (S v) + B x v := map_add (B x) _ _
    rw [e1, e2, add_comm]
  have h2 := congrArg LinearMap.det key
  rw [LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_dualMap,
    LinearMap.det_dualMap] at h2
  have h3 : (LinearMap.det S - 1) * LinearMap.det (S + LinearMap.id) = 0 := by
    rw [sub_mul, h2, one_mul, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hd

theorem d_det_orth {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hpos : ∀ x, B x x = 0 → x = 0)
    (S : E →ₗ[ℝ] E) (hS : ∀ x y, B (S x) (S y) = B x y) :
    LinearMap.det S = (-1 : ℝ) ^ Module.finrank ℝ (LinearMap.ker (S + LinearMap.id)) := by
  set K := LinearMap.ker (S + LinearMap.id) with hKdef
  have hKmem : ∀ x, x ∈ K ↔ S x + x = 0 := fun x => by
    rw [hKdef, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  let Φ : E →ₗ[ℝ] (K →ₗ[ℝ] ℝ) := B.compl₂ K.subtype
  have hΦ : ∀ x (k : K), Φ x k = B x k := fun x k => rfl
  set W := LinearMap.ker Φ with hWdef
  have hWmem : ∀ x, x ∈ W ↔ ∀ k ∈ K, B x k = 0 := by
    intro x
    rw [hWdef, LinearMap.mem_ker]
    constructor
    · intro h k hk
      have h1 := LinearMap.congr_fun h ⟨k, hk⟩
      rw [hΦ, LinearMap.zero_apply] at h1
      exact h1
    · intro h
      apply LinearMap.ext
      intro k
      rw [hΦ, LinearMap.zero_apply]
      exact h k k.2
  have hinf : K ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf] at hx
    rw [Submodule.mem_bot]
    exact hpos x ((hWmem x).1 hx.2 x hx.1)
  have hsup : K ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    have h1 : Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ W = Module.finrank ℝ E :=
      LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ K := by
      have h4 := Submodule.finrank_le (LinearMap.range Φ)
      have h5 : Module.finrank ℝ (K →ₗ[ℝ] ℝ) = Module.finrank ℝ K :=
        Subspace.dual_finrank_eq
      omega
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq K W
    rw [hinf, finrank_bot] at h3
    omega
  have hcompl : IsCompl K W := IsCompl.of_eq hinf hsup
  have hSK : ∀ x ∈ K, S x = -x := fun x hx => eq_neg_of_add_eq_zero_left ((hKmem x).1 hx)
  have hK : ∀ x ∈ K, S x ∈ K := by
    intro x hx
    rw [hKmem, hSK x hx, map_neg, hSK x hx, neg_neg, add_neg_cancel]
  have hW : ∀ x ∈ W, S x ∈ W := by
    intro x hx
    rw [hWmem]
    intro k hk
    have h1 : B (S x) (S k) = B x k := hS x k
    rw [hSK k hk, map_neg, (hWmem x).1 hx k hk, neg_eq_zero] at h1
    exact h1
  let e := Submodule.prodEquivOfIsCompl K W hcompl
  have hconj : S = (e : K × W →ₗ[ℝ] E) ∘ₗ (LinearMap.prodMap (S.restrict hK) (S.restrict hW)) ∘ₗ
      (e.symm : E →ₗ[ℝ] K × W) := by
    apply LinearMap.ext
    intro u
    conv_lhs => rw [← e.apply_symm_apply u]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.coe_prodEquivOfIsCompl',
      LinearMap.prodMap_apply, LinearMap.restrict_coe_apply, map_add]
  have hdetK : LinearMap.det (S.restrict hK) = (-1 : ℝ) ^ Module.finrank ℝ K := by
    have hr : S.restrict hK = (-1 : ℝ) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [LinearMap.restrict_coe_apply, hSK x x.2]
      simp
    rw [hr, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdetW : LinearMap.det (S.restrict hW) = 1 := by
    apply d_det_one (B.compl₁₂ W.subtype W.subtype)
    · intro x hx
      apply Subtype.ext
      exact hpos _ hx
    · intro x y
      show B (S x) (S y) = B x y
      exact hS x y
    · intro x hx
      have h1 : S x + x = 0 := congrArg Subtype.val hx
      have h2 : (x : E) ∈ K ⊓ W := Submodule.mem_inf.2 ⟨(hKmem x).2 h1, x.2⟩
      rw [hinf, Submodule.mem_bot] at h2
      exact Subtype.ext h2
  rw [congrArg LinearMap.det hconj, LinearMap.det_conj, LinearMap.det_prodMap, hdetK, hdetW,
    mul_one]

/-- The dot product as a bilinear form on a submodule. -/
noncomputable def d_dotB {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) : U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : U => dotProduct (x : Fin n → ℝ) (y : Fin n → ℝ))
    (fun x y z => by
      show dotProduct ((x : Fin n → ℝ) + (y : Fin n → ℝ)) (z : Fin n → ℝ) = _
      exact add_dotProduct _ _ _)
    (fun c x y => by
      show dotProduct (c • (x : Fin n → ℝ)) y = _
      exact smul_dotProduct _ _ _)
    (fun x y z => by
      show dotProduct (x : Fin n → ℝ) ((y : Fin n → ℝ) + (z : Fin n → ℝ)) = _
      exact dotProduct_add _ _ _)
    (fun c x y => by
      show dotProduct (x : Fin n → ℝ) (c • (y : Fin n → ℝ)) = _
      exact dotProduct_smul _ _ _)

theorem d_dotB_apply {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) (x y : U) :
    d_dotB U x y = dotProduct (x : Fin n → ℝ) (y : Fin n → ℝ) := rfl

theorem d_dotB_pos {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) (x : U) (h : d_dotB U x x = 0) :
    x = 0 := by
  rw [d_dotB_apply] at h
  apply Subtype.ext
  exact dotProduct_self_eq_zero.1 h

theorem d_dsr_left {G : Type} [Group G] {n m : ℕ} (V : OrthogonalRep G n)
    (W : OrthogonalRep G m) (g : G) (x : Fin (n + m) → ℝ) (j : Fin n) :
    (directSumRep V W).ρ g x (Fin.castAdd m j) = V.ρ g (fun k => x (Fin.castAdd m k)) j := by
  show (if h : (Fin.castAdd m j).1 < n then V.ρ g (fun k => x (Fin.castAdd m k)) ⟨(Fin.castAdd m j).1, h⟩
    else W.ρ g (fun k => x (Fin.natAdd n k)) ⟨(Fin.castAdd m j).1 - n, by omega⟩) = _
  simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]

theorem d_dsr_right {G : Type} [Group G] {n m : ℕ} (V : OrthogonalRep G n)
    (W : OrthogonalRep G m) (g : G) (x : Fin (n + m) → ℝ) (j : Fin m) :
    (directSumRep V W).ρ g x (Fin.natAdd n j) = W.ρ g (fun k => x (Fin.natAdd n k)) j := by
  show (if h : (Fin.natAdd n j).1 < n then V.ρ g (fun k => x (Fin.castAdd m k)) ⟨(Fin.natAdd n j).1, h⟩
    else W.ρ g (fun k => x (Fin.natAdd n k)) ⟨(Fin.natAdd n j).1 - n, by omega⟩) = _
  have hnot : ¬ (Fin.natAdd n j).1 < n := by simp [Fin.natAdd]
  simp only [hnot, ↓reduceDIte]
  have heq : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin m) = j := by
    ext
    simp [Fin.natAdd]
  rw [heq]

theorem d_fix_dsr {G : Type} [Group G] {n m : ℕ} (V : OrthogonalRep G n)
    (W : OrthogonalRep G m) (H : Subgroup G) :
    Module.finrank ℝ (fixedSubspace (directSumRep V W) H) =
      Module.finrank ℝ (fixedSubspace V H) + Module.finrank ℝ (fixedSubspace W H) := by
  have hl : ∀ x : fixedSubspace (directSumRep V W) H,
      (fun j => (x : Fin (n + m) → ℝ) (Fin.castAdd m j)) ∈ fixedSubspace V H := by
    intro x h hh
    funext j
    have h1 := congrFun (x.2 h hh) (Fin.castAdd m j)
    rw [d_dsr_left] at h1
    exact h1
  have hr : ∀ x : fixedSubspace (directSumRep V W) H,
      (fun j => (x : Fin (n + m) → ℝ) (Fin.natAdd n j)) ∈ fixedSubspace W H := by
    intro x h hh
    funext j
    have h1 := congrFun (x.2 h hh) (Fin.natAdd n j)
    rw [d_dsr_right] at h1
    exact h1
  have hinv : ∀ p : fixedSubspace V H × fixedSubspace W H,
      Fin.append (p.1 : Fin n → ℝ) (p.2 : Fin m → ℝ) ∈ fixedSubspace (directSumRep V W) H := by
    intro p h hh
    funext i
    induction i using Fin.addCases with
    | left j =>
      rw [d_dsr_left]
      simp only [Fin.append_left]
      exact congrFun (p.1.2 h hh) j
    | right j =>
      rw [d_dsr_right]
      simp only [Fin.append_right]
      exact congrFun (p.2.2 h hh) j
  let e : fixedSubspace (directSumRep V W) H ≃ₗ[ℝ] fixedSubspace V H × fixedSubspace W H :=
    { toFun := fun x => (⟨_, hl x⟩, ⟨_, hr x⟩)
      map_add' := fun x y => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c x => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      invFun := fun p => ⟨_, hinv p⟩
      left_inv := fun x => Subtype.ext (Fin.append_castAdd_natAdd)
      right_inv := fun p => Prod.ext (Subtype.ext (funext fun j => Fin.append_left _ _ j))
        (Subtype.ext (funext fun j => Fin.append_right _ _ j)) }
  rw [e.finrank_eq, Module.finrank_prod]

/-- The trivial representation. -/
def d_triv (G : Type) [Group G] (k : ℕ) : OrthogonalRep G k where
  ρ := 1
  isOrth g x y := rfl

theorem d_triv_sign (G : Type) [Group G] (k : ℕ) (H : Subgroup G) :
    tomDieckSign (d_triv G k) H = (-1 : ℤ) ^ k := by
  have htop : fixedSubspace (d_triv G k) H = ⊤ := by
    rw [eq_top_iff]
    intro x _ h _
    rfl
  unfold tomDieckSign
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- The sign representation of `C₂` on `ℝ`. -/
def d_sgnHom : C2 →* ((Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) where
  toFun g := match g with
    | C2.one => LinearMap.id
    | C2.neg => -LinearMap.id
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b
    · apply LinearMap.ext
      intro x
      rfl
    · apply LinearMap.ext
      intro x
      rfl
    · apply LinearMap.ext
      intro x
      rfl
    · apply LinearMap.ext
      intro x
      show x = -(-x)
      rw [neg_neg]

def d_sgn : OrthogonalRep C2 1 where
  ρ := d_sgnHom
  isOrth g x y := by
    cases g
    · rfl
    · show dotProduct (-x) (-y) = dotProduct x y
      rw [neg_dotProduct, dotProduct_neg, neg_neg]

theorem d_C2_top (H : Subgroup C2) (h : C2.neg ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  cases g
  · exact H.one_mem
  · exact h

theorem d_C2_bot (H : Subgroup C2) (h : C2.neg ∉ H) : H = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  cases g
  · exact Subgroup.one_mem _
  · exact absurd hg h

theorem d_sgn_sign_top : tomDieckSign d_sgn ⊤ = 1 := by
  have hbot : fixedSubspace d_sgn ⊤ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have h1 : d_sgn.ρ C2.neg x = x := hx C2.neg (Subgroup.mem_top _)
    have h2 : -x = x := h1
    funext i
    have h3 := congrFun h2 i
    simp only [Pi.neg_apply] at h3
    show x i = 0
    linarith
  unfold tomDieckSign
  rw [hbot, finrank_bot, pow_zero]

theorem d_sgn_sign_bot : tomDieckSign d_sgn ⊥ = -1 := by
  have htop : fixedSubspace d_sgn ⊥ = ⊤ := by
    rw [eq_top_iff]
    intro x _ h hh
    rw [Subgroup.mem_bot] at hh
    subst hh
    rfl
  unfold tomDieckSign
  rw [htop, finrank_top, Module.finrank_fin_fun, pow_one]

end OMA.S_mo_484753

open OMA.S_mo_484753 in
theorem OMA.solution : type_of% @OMA.S_mo_484753.main := by
  have P3 : ∀ (G : Type) [Group G] (n m : ℕ) (V : OrthogonalRep G n) (W : OrthogonalRep G m)
      (H : Subgroup G),
      tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
    intro G _ n m V W H
    unfold tomDieckSign
    rw [d_fix_dsr, pow_add]
  refine ⟨?_, ?_, P3, ?_, ?_, ?_⟩
  · -- part 1
    intro G _ n V T
    refine ⟨?_, ?_⟩
    · intro g x hx
      have hx' : T.toLinearMap x + x = 0 := by
        have := LinearMap.mem_ker.1 hx
        simpa using this
      show V.ρ g x ∈ LinearMap.ker (T.toLinearMap + LinearMap.id)
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, T.comm, ← map_add, hx',
        map_zero]
    · intro H
      set U := fixedSubspace V H
      have hS : ∀ x y : U, d_dotB U (fixedRestriction V T H x) (fixedRestriction V T H y) =
          d_dotB U x y := by
        intro x y
        rw [d_dotB_apply, d_dotB_apply]
        exact T.isOrth x y
      rw [d_det_orth (d_dotB U) (d_dotB_pos U) _ hS]
      congr 1
      have hmap : (LinearMap.ker (fixedRestriction V T H + LinearMap.id)).map U.subtype =
          negOneFixedSubspace V T H := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hx
          have h1 : T.toLinearMap (x : Fin n → ℝ) + (x : Fin n → ℝ) = 0 :=
            congrArg Subtype.val hx
          refine Submodule.mem_inf.2 ⟨?_, x.2⟩
          show (x : Fin n → ℝ) ∈ LinearMap.ker (T.toLinearMap + LinearMap.id)
          rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
          exact h1
        · intro hy
          rcases Submodule.mem_inf.1 hy with ⟨hy1, hy2⟩
          refine ⟨⟨y, hy2⟩, ?_, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
          apply Subtype.ext
          have h1 : (T.toLinearMap + LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) y = 0 :=
            LinearMap.mem_ker.1 hy1
          rw [LinearMap.add_apply, LinearMap.id_apply] at h1
          exact h1
      rw [← hmap]
      exact (Submodule.equivMapOfInjective U.subtype Subtype.val_injective _).finrank_eq
  · -- part 2
    intro G _ n V H
    have hr : fixedRestriction V (negIdAut V) H = (-1 : ℝ) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      show -(x : Fin n → ℝ) = _
      simp
    rw [hr, LinearMap.det_smul, LinearMap.det_id, mul_one]
    norm_num [tomDieckSign]
  · -- part 4
    intro G _ n V H
    rw [P3]
    unfold tomDieckSign
    rw [← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  · -- part 5
    rintro G _ n V ⟨J, hJJ, hJc⟩ H
    have hJ : ∀ x ∈ fixedSubspace V H, J x ∈ fixedSubspace V H := by
      intro x hx h hh
      show V.ρ h (J x) = J x
      rw [← hJc, hx h hh]
    have hJ2 : (J.restrict hJ).comp (J.restrict hJ) = (-1 : ℝ) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      rw [LinearMap.comp_apply, LinearMap.restrict_coe_apply, LinearMap.restrict_coe_apply]
      have h1 := LinearMap.congr_fun hJJ (x : Fin n → ℝ)
      rw [LinearMap.comp_apply] at h1
      rw [h1]
      simp
    have hd := congrArg LinearMap.det hJ2
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hd
    unfold tomDieckSign
    rcases Nat.even_or_odd (Module.finrank ℝ (fixedSubspace V H)) with he | ho
    · exact he.neg_one_pow
    · rw [ho.neg_one_pow] at hd
      have := mul_self_nonneg (LinearMap.det (J.restrict hJ))
      linarith
  · -- part 6
    intro u hu
    have key : ∀ (k : ℕ) (V : OrthogonalRep C2 k),
        tomDieckSign V ⊥ = u ⊥ → tomDieckSign V ⊤ = u ⊤ →
        ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H : Subgroup C2, tomDieckSign V H = u H := by
      intro k V h1 h2
      refine ⟨k, V, fun H => ?_⟩
      by_cases hH : C2.neg ∈ H
      · rw [d_C2_top H hH]
        exact h2
      · rw [d_C2_bot H hH]
        exact h1
    rcases hu ⊥ with hb | hb <;> rcases hu ⊤ with ht | ht
    · exact key _ (d_triv C2 0) (by simp [d_triv_sign, hb]) (by simp [d_triv_sign, ht])
    · exact key _ (directSumRep (d_triv C2 1) d_sgn) (by simp [P3, d_triv_sign, d_sgn_sign_bot, hb])
        (by simp [P3, d_triv_sign, d_sgn_sign_top, ht])
    · exact key _ d_sgn (by simp [d_sgn_sign_bot, hb]) (by simp [d_sgn_sign_top, ht])
    · exact key _ (d_triv C2 1) (by simp [d_triv_sign, hb]) (by simp [d_triv_sign, ht])
