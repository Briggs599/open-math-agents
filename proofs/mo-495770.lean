import OMAStatements.S_mo_495770
import Mathlib

namespace OMA.mo_495770_proof

open CategoryTheory OMA.S_mo_495770
open scoped Simplicial Manifold ContDiff

/-! ### Topological simplices and their faces -/

abbrev Simp (n : ℕ) : Type := ↥(_root_.stdSimplex ℝ (Fin (n + 1)))

theorem simp_lpc (n : ℕ) : LocallyPathConnectedSpace (Simp n) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

theorem simp_contr (n : ℕ) : ContractibleSpace (Simp n) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩

noncomputable def face {n : ℕ} (i : Fin (n + 2)) : C(Simp n, Simp (n + 1)) :=
  ⟨_root_.stdSimplex.map (Fin.succAbove i), _root_.stdSimplex.continuous_map _⟩

noncomputable def pt {n : ℕ} (i : Fin (n + 1)) : Simp n := _root_.stdSimplex.vertex i

theorem face_pt {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    face i (pt j) = pt (i.succAbove j) :=
  _root_.stdSimplex.map_vertex (S := ℝ) (Fin.succAbove i) j

theorem pt_val {n : ℕ} (i j : Fin (n + 1)) : (pt i : Simp n).1 j = if j = i then 1 else 0 := by
  show (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j = _
  rw [Pi.single_apply]

theorem simp0_eq (t : Simp 0) : t = pt 0 := by
  haveI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact Subsingleton.elim _ _

theorem face_val {n : ℕ} (i : Fin (n + 2)) (t : Simp n) (j : Fin (n + 2)) :
    (face i t).1 j = ∑ k : Fin (n + 1), if i.succAbove k = j then t.1 k else 0 := by
  have h := FunOnFinite.linearMap_apply_apply ℝ ℝ (Fin.succAbove i) t.1 j
  rw [Finset.sum_filter] at h
  exact h

theorem f00 (t : Simp 1) : (face 0 t).1 0 = 0 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_neg (by decide), add_zero]
theorem f01 (t : Simp 1) : (face 0 t).1 1 = t.1 0 := by
  rw [face_val, Fin.sum_univ_two, if_pos (by decide), if_neg (by decide), add_zero]
theorem f02 (t : Simp 1) : (face 0 t).1 2 = t.1 1 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_pos (by decide), zero_add]
theorem f10 (t : Simp 1) : (face 1 t).1 0 = t.1 0 := by
  rw [face_val, Fin.sum_univ_two, if_pos (by decide), if_neg (by decide), add_zero]
theorem f11 (t : Simp 1) : (face 1 t).1 1 = 0 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_neg (by decide), add_zero]
theorem f12 (t : Simp 1) : (face 1 t).1 2 = t.1 1 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_pos (by decide), zero_add]
theorem f20 (t : Simp 1) : (face 2 t).1 0 = t.1 0 := by
  rw [face_val, Fin.sum_univ_two, if_pos (by decide), if_neg (by decide), add_zero]
theorem f21 (t : Simp 1) : (face 2 t).1 1 = t.1 1 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_pos (by decide), zero_add]
theorem f22 (t : Simp 1) : (face 2 t).1 2 = 0 := by
  rw [face_val, Fin.sum_univ_two, if_neg (by decide), if_neg (by decide), add_zero]

theorem sum1 (t : Simp 1) : t.1 0 + t.1 1 = 1 := by
  have h := t.2.2
  rwa [Fin.sum_univ_two] at h

theorem sum2 (t : Simp 2) : t.1 0 + t.1 1 + t.1 2 = 1 := by
  have h := t.2.2
  rwa [Fin.sum_univ_three] at h

theorem cont_val {n : ℕ} (i : Fin (n + 1)) : Continuous (fun t : Simp n => t.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

/-! ### Singular chains -/

section chains

variable {X : Type} [TopologicalSpace X]

noncomputable abbrev Sing (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

noncomputable def sEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (Sing X) _⦋n⦌ ≃ C(Simp n, X) :=
  (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)

noncomputable def sx {n : ℕ} (σ : C(Simp n, X)) : (Sing X) _⦋n⦌ := (sEquiv X n).symm σ

theorem sx_surj {n : ℕ} (x : (Sing X) _⦋n⦌) : ∃ σ : C(Simp n, X), sx σ = x :=
  ⟨sEquiv X n x, (sEquiv X n).symm_apply_apply x⟩

theorem del_sx {n : ℕ} (i : Fin (n + 2)) (τ : C(Simp (n + 1), X)) :
    (Sing X).δ i (sx τ) = sx (τ.comp (face i)) := by
  apply (sEquiv X n).injective
  rw [sx, sx, Equiv.apply_symm_apply]
  ext t
  rfl

noncomputable abbrev K (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (Sing X).chainComplex (ModuleCat.of ℚ ℚ)

noncomputable abbrev io {n : ℕ} (x : (Sing X) _⦋n⦌) : ModuleCat.of ℚ ℚ ⟶ (K X).X n :=
  (Sing X).ιChainComplex x

noncomputable def gen {n : ℕ} (σ : C(Simp n, X)) : (K X).X n := (io (sx σ)).hom (1 : ℚ)

noncomputable def d21 (X : Type) [TopologicalSpace X] : (K X).X 2 →ₗ[ℚ] (K X).X 1 :=
  ((K X).d 2 1).hom

noncomputable def d10 (X : Type) [TopologicalSpace X] : (K X).X 1 →ₗ[ℚ] (K X).X 0 :=
  ((K X).d 1 0).hom

theorem d10_gen (σ : C(Simp 1, X)) :
    d10 X (gen σ) = gen (σ.comp (face 0)) - gen (σ.comp (face 1)) := by
  have h := (Sing X).ιChainComplex_d (R := ModuleCat.of ℚ ℚ) (n := 0) (sx σ)
  rw [Fin.sum_univ_two, del_sx, del_sx] at h
  have h1 : io (sx σ) ≫ (K X).d 1 0 =
      io (sx (σ.comp (face 0))) - io (sx (σ.comp (face 1))) := by
    refine h.trans ?_
    simp [sub_eq_add_neg]
  exact congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶ (K X).X 0 => φ.hom (1 : ℚ)) h1

theorem d21_gen (τ : C(Simp 2, X)) :
    d21 X (gen τ) =
      gen (τ.comp (face 0)) - gen (τ.comp (face 1)) + gen (τ.comp (face 2)) := by
  have h := (Sing X).ιChainComplex_d (R := ModuleCat.of ℚ ℚ) (n := 1) (sx τ)
  rw [Fin.sum_univ_three, del_sx, del_sx, del_sx] at h
  have h1 : io (sx τ) ≫ (K X).d 2 1 =
      io (sx (τ.comp (face 0))) - io (sx (τ.comp (face 1))) + io (sx (τ.comp (face 2))) := by
    refine h.trans ?_
    simp [sub_eq_add_neg]
  exact congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶ (K X).X 1 => φ.hom (1 : ℚ)) h1

theorem exists_lift {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V] (F : C(Simp n, X) → V) :
    ∃ φ : (K X).X n →ₗ[ℚ] V, ∀ σ, φ (gen σ) = F σ := by
  let hc := (Sing X).isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) n
  let s : Limits.Cofan (fun _ : (Sing X) _⦋n⦌ => ModuleCat.of ℚ ℚ) :=
    Limits.Cofan.mk (ModuleCat.of ℚ V)
      (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V (F (sEquiv X n x))))
  refine ⟨(hc.desc s).hom, fun σ => ?_⟩
  have h := hc.fac s ⟨sx σ⟩
  have h2 := congrArg (fun φ : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ V => φ.hom (1 : ℚ)) h
  refine Eq.trans h2 ?_
  show (1 : ℚ) • F (sEquiv X n (sx σ)) = F σ
  rw [one_smul, sx, Equiv.apply_symm_apply]

theorem lin_ext {n : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]
    {φ ψ : (K X).X n →ₗ[ℚ] V} (h : ∀ σ, φ (gen σ) = ψ (gen σ)) : φ = ψ := by
  have key : (ModuleCat.ofHom φ : (K X).X n ⟶ ModuleCat.of ℚ V) = ModuleCat.ofHom ψ := by
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨σ, rfl⟩ := sx_surj x
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h σ
  exact congrArg ModuleCat.Hom.hom key

/-! ### The rank of the first homology -/

theorem rank_H_le_one (S : ShortComplex (ModuleCat.{0} ℚ)) (z : S.X₂)
    (h : ∀ c : S.X₂, S.g.hom c = 0 → ∃ (a : ℚ) (b : S.X₁), c = a • z + S.f.hom b) :
    Module.rank ℚ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≤ 1 := by
  rw [rank_le_one_iff]
  by_cases hx : ∃ c0 : LinearMap.ker S.g.hom, ∃ (a : ℚ) (b : S.X₁),
      a ≠ 0 ∧ c0.1 = a • z + S.f.hom b
  · obtain ⟨c0, a0, b0, ha, hc⟩ := hx
    refine ⟨Submodule.Quotient.mk c0, fun v => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨a, b, hab⟩ := h c.1 (LinearMap.mem_ker.1 c.2)
    refine ⟨a / a0, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine ⟨(a / a0) • b0 - b, ?_⟩
    apply Subtype.ext
    show S.f.hom ((a / a0) • b0 - b) = (a / a0) • c0.1 - c.1
    rw [map_sub, map_smul, hc, hab, smul_add, smul_smul, div_mul_cancel₀ _ ha]
    abel
  · refine ⟨0, fun v => ⟨0, ?_⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨a, b, hab⟩ := h c.1 (LinearMap.mem_ker.1 c.2)
    have ha : a = 0 := by
      by_contra hne
      exact hx ⟨c, a, b, hne, hab⟩
    rw [ha, zero_smul, zero_add] at hab
    rw [smul_zero]
    symm
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨b, Subtype.ext hab.symm⟩

theorem two_le_rank_H (S : ShortComplex (ModuleCat.{0} ℚ)) {V : Type} [AddCommGroup V]
    [Module ℚ V] (Φ : S.X₂ →ₗ[ℚ] V) (hΦ : ∀ b : S.X₁, Φ (S.f.hom b) = 0) (c1 c2 : S.X₂)
    (h1 : S.g.hom c1 = 0) (h2 : S.g.hom c2 = 0)
    (hind : ∀ s t : ℚ, s • Φ c1 + t • Φ c2 = 0 → s = 0 ∧ t = 0) :
    2 ≤ Module.rank ℚ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) := by
  let k1 : LinearMap.ker S.g.hom := ⟨c1, LinearMap.mem_ker.2 h1⟩
  let k2 : LinearMap.ker S.g.hom := ⟨c2, LinearMap.mem_ker.2 h2⟩
  let q := (LinearMap.range S.moduleCatToCycles).mkQ
  have hli : LinearIndependent ℚ ![q k1, q k2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    apply hind
    have h0 : q (s • k1 + t • k2) = 0 := by
      rw [map_add, map_smul, map_smul]
      exact hst
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    have hb' : S.f.hom b = s • c1 + t • c2 := congrArg Subtype.val hb
    rw [← map_smul, ← map_smul, ← map_add, ← hb', hΦ]
  have h3 := hli.cardinal_le_rank
  simpa using h3

theorem betti_one (X : Type) [TopologicalSpace X] :
    betti 1 X = Module.rank ℚ (LinearMap.ker ((K X).sc' 2 1 0).g.hom ⧸
      LinearMap.range ((K X).sc' 2 1 0).moduleCatToCycles) := by
  have e := ((K X).homologyIsoSc' 2 1 0 (ChainComplex.prev ℕ 1)
    (ChainComplex.next_nat_succ 0)) ≪≫ ((K X).sc' 2 1 0).moduleCatHomologyIso
  exact e.toLinearEquiv.rank_eq

theorem betti_le_one (z : (K X).X 1)
    (h : ∀ c : (K X).X 1, d10 X c = 0 → ∃ (a : ℚ) (b : (K X).X 2), c = a • z + d21 X b) :
    betti 1 X ≤ 1 := by
  rw [betti_one]
  exact rank_H_le_one ((K X).sc' 2 1 0) z h

theorem two_le_betti {V : Type} [AddCommGroup V] [Module ℚ V] (Φ : (K X).X 1 →ₗ[ℚ] V)
    (hΦ : ∀ b, Φ (d21 X b) = 0) (c1 c2 : (K X).X 1) (h1 : d10 X c1 = 0) (h2 : d10 X c2 = 0)
    (hind : ∀ s t : ℚ, s • Φ c1 + t • Φ c2 = 0 → s = 0 ∧ t = 0) : 2 ≤ betti 1 X := by
  rw [betti_one]
  exact two_le_rank_H ((K X).sc' 2 1 0) Φ hΦ c1 c2 h1 h2 hind

end chains

/-! ### Lower bound: winding numbers -/

section lower

theorem circ_lift {n : ℕ} (ρ : C(Simp n, Circle)) :
    ∃ L : C(Simp n, ℝ), ∀ t, Circle.exp (L t) = ρ t := by
  haveI := simp_lpc n
  haveI := simp_contr n
  obtain ⟨e, he⟩ := Circle.exp_surjective (ρ (pt 0))
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ρ (pt 0) e he
  exact ⟨L, fun t => congrFun hL t⟩

noncomputable def wind (ρ : C(Simp 1, Circle)) : ℝ :=
  (circ_lift ρ).choose (pt 1) - (circ_lift ρ).choose (pt 0)

theorem wind_eq (ρ : C(Simp 1, Circle)) (L : C(Simp 1, ℝ)) (hL : ∀ t, Circle.exp (L t) = ρ t) :
    wind ρ = L (pt 1) - L (pt 0) := by
  haveI := simp_contr 1
  have hM := (circ_lift ρ).choose_spec
  set M := (circ_lift ρ).choose with hMdef
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL (pt 0)).trans (hM (pt 0)).symm)
  have key : (fun t => L t) = fun t => M t + m * (2 * Real.pi) := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq L.continuous
      (M.continuous.add continuous_const) ?_ (pt 0) hm
    funext t
    show Circle.exp (L t) = Circle.exp (M t + m * (2 * Real.pi))
    rw [hL t, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hM t]
  have k0 := congrFun key (pt 0)
  have k1 := congrFun key (pt 1)
  show M (pt 1) - M (pt 0) = _
  rw [k0, k1]
  ring

theorem wind_bdry (τ : C(Simp 2, Circle)) :
    wind (τ.comp (face 0)) - wind (τ.comp (face 1)) + wind (τ.comp (face 2)) = 0 := by
  obtain ⟨T, hT⟩ := circ_lift τ
  rw [wind_eq (τ.comp (face 0)) (T.comp (face 0)) (fun t => hT _),
    wind_eq (τ.comp (face 1)) (T.comp (face 1)) (fun t => hT _),
    wind_eq (τ.comp (face 2)) (T.comp (face 2)) (fun t => hT _)]
  have a1 : (T.comp (face 0)) (pt 1) = T (pt 2) := congrArg T (face_pt 0 1)
  have a2 : (T.comp (face 0)) (pt 0) = T (pt 1) := congrArg T (face_pt 0 0)
  have a3 : (T.comp (face 1)) (pt 1) = T (pt 2) := congrArg T (face_pt 1 1)
  have a4 : (T.comp (face 1)) (pt 0) = T (pt 0) := congrArg T (face_pt 1 0)
  have a5 : (T.comp (face 2)) (pt 1) = T (pt 1) := congrArg T (face_pt 2 1)
  have a6 : (T.comp (face 2)) (pt 0) = T (pt 0) := congrArg T (face_pt 2 0)
  rw [a1, a2, a3, a4, a5, a6]
  ring

variable {X : Type} [TopologicalSpace X]

theorem d10_loop (σ : C(Simp 1, X)) (h : σ (pt 0) = σ (pt 1)) : d10 X (gen σ) = 0 := by
  have e : σ.comp (face 0) = σ.comp (face 1) := by
    ext t
    rw [simp0_eq t]
    show σ (face 0 (pt 0)) = σ (face 1 (pt 0))
    rw [face_pt, face_pt]
    exact h.symm
  rw [d10_gen, e, sub_self]

theorem two_le_betti_of_loops (g1 g2 : C(X, Circle)) (σ1 σ2 : C(Simp 1, X))
    (h1 : σ1 (pt 0) = σ1 (pt 1)) (h2 : σ2 (pt 0) = σ2 (pt 1))
    (L11 L12 L21 L22 : C(Simp 1, ℝ))
    (e11 : ∀ t, Circle.exp (L11 t) = g1 (σ1 t)) (e12 : ∀ t, Circle.exp (L12 t) = g2 (σ1 t))
    (e21 : ∀ t, Circle.exp (L21 t) = g1 (σ2 t)) (e22 : ∀ t, Circle.exp (L22 t) = g2 (σ2 t))
    (hind : ∀ a b : ℝ, a * (L11 (pt 1) - L11 (pt 0)) + b * (L21 (pt 1) - L21 (pt 0)) = 0 →
      a * (L12 (pt 1) - L12 (pt 0)) + b * (L22 (pt 1) - L22 (pt 0)) = 0 → a = 0 ∧ b = 0) :
    2 ≤ betti 1 X := by
  obtain ⟨Φ, hΦ⟩ := exists_lift (X := X) (n := 1) (V := ℝ × ℝ)
    (fun σ => (wind (g1.comp σ), wind (g2.comp σ)))
  have hb : Φ.comp (d21 X) = 0 := by
    apply lin_ext
    intro τ
    show Φ (d21 X (gen τ)) = 0
    rw [d21_gen, map_add, map_sub, hΦ, hΦ, hΦ]
    exact Prod.ext (wind_bdry (g1.comp τ)) (wind_bdry (g2.comp τ))
  refine two_le_betti Φ (fun b => LinearMap.congr_fun hb b) (gen σ1) (gen σ2)
    (d10_loop σ1 h1) (d10_loop σ2 h2) ?_
  intro s t hst
  rw [hΦ, hΦ, wind_eq (g1.comp σ1) L11 e11, wind_eq (g2.comp σ1) L12 e12,
    wind_eq (g1.comp σ2) L21 e21, wind_eq (g2.comp σ2) L22 e22] at hst
  have r1 := congrArg Prod.fst hst
  have r2 := congrArg Prod.snd hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
    Prod.snd_zero, Rat.smul_def] at r1 r2
  obtain ⟨u1, u2⟩ := hind (s : ℝ) (t : ℝ) r1 r2
  exact ⟨by exact_mod_cast u1, by exact_mod_cast u2⟩

end lower

/-! ### Upper bound: straightening paths in a cover -/

section upper

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def seg (x y : E) : C(Simp 1, E) :=
  ⟨fun t => t.1 0 • x + t.1 1 • y,
    ((cont_val 0).smul continuous_const).add ((cont_val 1).smul continuous_const)⟩

noncomputable def tri (x y z : E) : C(Simp 2, E) :=
  ⟨fun t => t.1 0 • x + t.1 1 • y + t.1 2 • z,
    (((cont_val 0).smul continuous_const).add ((cont_val 1).smul continuous_const)).add
      ((cont_val 2).smul continuous_const)⟩

theorem tri0 (x y z : E) : (tri x y z).comp (face 0) = seg y z := by
  ext t
  show (face 0 t).1 0 • x + (face 0 t).1 1 • y + (face 0 t).1 2 • z = t.1 0 • y + t.1 1 • z
  rw [f00, f01, f02, zero_smul, zero_add]
theorem tri1 (x y z : E) : (tri x y z).comp (face 1) = seg x z := by
  ext t
  show (face 1 t).1 0 • x + (face 1 t).1 1 • y + (face 1 t).1 2 • z = t.1 0 • x + t.1 1 • z
  rw [f10, f11, f12, zero_smul, add_zero]
theorem tri2 (x y z : E) : (tri x y z).comp (face 2) = seg x y := by
  ext t
  show (face 2 t).1 0 • x + (face 2 t).1 1 • y + (face 2 t).1 2 • z = t.1 0 • x + t.1 1 • y
  rw [f20, f21, f22, zero_smul, add_zero]

theorem seg_self (x : E) : seg x x = ContinuousMap.const (Simp 1) x := by
  ext t
  show t.1 0 • x + t.1 1 • x = x
  rw [← add_smul, sum1, one_smul]

theorem seg_pt0 (x y : E) : seg x y (pt 0) = x := by
  show (pt 0 : Simp 1).1 0 • x + (pt 0 : Simp 1).1 1 • y = x
  rw [pt_val, pt_val, if_pos rfl, if_neg (by decide), one_smul, zero_smul, add_zero]

theorem seg_pt1 (x y : E) : seg x y (pt 1) = y := by
  show (pt 1 : Simp 1).1 0 • x + (pt 1 : Simp 1).1 1 • y = y
  rw [pt_val, pt_val, if_neg (by decide), if_pos rfl, one_smul, zero_smul, zero_add]

/-- The two collapses of the triangle onto the edge. -/
noncomputable def colA : C(Simp 2, Simp 1) :=
  ⟨fun t => ⟨![t.1 0, t.1 1 + t.1 2], by
      refine ⟨?_, ?_⟩
      · intro i
        have h0 := t.2.1 0
        have h1 := t.2.1 1
        have h2 := t.2.1 2
        fin_cases i
        · exact h0
        · exact add_nonneg h1 h2
      · have h := sum2 t
        rw [Fin.sum_univ_two]
        show t.1 0 + (t.1 1 + t.1 2) = 1
        rw [← add_assoc]
        exact h⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact cont_val 0
    · exact (cont_val 1).add (cont_val 2)⟩

noncomputable def colB : C(Simp 2, Simp 1) :=
  ⟨fun t => ⟨![t.1 0 + t.1 1, t.1 2], by
      refine ⟨?_, ?_⟩
      · intro i
        have h0 := t.2.1 0
        have h1 := t.2.1 1
        have h2 := t.2.1 2
        fin_cases i
        · exact add_nonneg h0 h1
        · exact h2
      · have h := sum2 t
        rw [Fin.sum_univ_two]
        exact h⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (cont_val 0).add (cont_val 1)
    · exact cont_val 2⟩

theorem simp1_ext {s t : Simp 1} (h0 : s.1 0 = t.1 0) (h1 : s.1 1 = t.1 1) : s = t := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem colA0 (t : Simp 1) : colA (face 0 t) = pt 1 := by
  apply simp1_ext
  · show (face 0 t).1 0 = _
    rw [f00, pt_val, if_neg (by decide)]
  · show (face 0 t).1 1 + (face 0 t).1 2 = _
    rw [f01, f02, sum1, pt_val, if_pos rfl]
theorem colA1 (t : Simp 1) : colA (face 1 t) = t := by
  apply simp1_ext
  · show (face 1 t).1 0 = _
    rw [f10]
  · show (face 1 t).1 1 + (face 1 t).1 2 = _
    rw [f11, f12, zero_add]
theorem colA2 (t : Simp 1) : colA (face 2 t) = t := by
  apply simp1_ext
  · show (face 2 t).1 0 = _
    rw [f20]
  · show (face 2 t).1 1 + (face 2 t).1 2 = _
    rw [f21, f22, add_zero]
theorem colB0 (t : Simp 1) : colB (face 0 t) = t := by
  apply simp1_ext
  · show (face 0 t).1 0 + (face 0 t).1 1 = _
    rw [f00, f01, zero_add]
  · show (face 0 t).1 2 = _
    rw [f02]
theorem colB1 (t : Simp 1) : colB (face 1 t) = t := by
  apply simp1_ext
  · show (face 1 t).1 0 + (face 1 t).1 1 = _
    rw [f10, f11, add_zero]
  · show (face 1 t).1 2 = _
    rw [f12]
theorem colB2 (t : Simp 1) : colB (face 2 t) = pt 0 := by
  apply simp1_ext
  · show (face 2 t).1 0 + (face 2 t).1 1 = _
    rw [f20, f21, sum1, pt_val, if_pos rfl]
  · show (face 2 t).1 2 = _
    rw [f22, pt_val, if_neg (by decide)]

/-- Straight line homotopy from `γ` to `δ` on the lower triangle. -/
noncomputable def homA (γ δ : C(Simp 1, E)) : C(Simp 2, E) :=
  ⟨fun t => (1 - t.1 2) • γ (colA t) + t.1 2 • δ (colA t),
    ((continuous_const.sub (cont_val 2)).smul (γ.continuous.comp colA.continuous)).add
      ((cont_val 2).smul (δ.continuous.comp colA.continuous))⟩

noncomputable def homB (γ δ : C(Simp 1, E)) : C(Simp 2, E) :=
  ⟨fun t => t.1 0 • γ (colB t) + (1 - t.1 0) • δ (colB t),
    ((cont_val 0).smul (γ.continuous.comp colB.continuous)).add
      ((continuous_const.sub (cont_val 0)).smul (δ.continuous.comp colB.continuous))⟩

noncomputable def diag (γ δ : C(Simp 1, E)) : C(Simp 1, E) :=
  ⟨fun t => t.1 0 • γ t + t.1 1 • δ t,
    ((cont_val 0).smul γ.continuous).add ((cont_val 1).smul δ.continuous)⟩

theorem one_sub1 (t : Simp 1) : 1 - t.1 1 = t.1 0 := by
  have h := sum1 t
  linarith

theorem one_sub0 (t : Simp 1) : 1 - t.1 0 = t.1 1 := by
  have h := sum1 t
  linarith

theorem homA0 (γ δ : C(Simp 1, E)) (h : γ (pt 1) = δ (pt 1)) :
    (homA γ δ).comp (face 0) = ContinuousMap.const (Simp 1) (γ (pt 1)) := by
  ext t
  show (1 - (face 0 t).1 2) • γ (colA (face 0 t)) + (face 0 t).1 2 • δ (colA (face 0 t)) = γ (pt 1)
  rw [colA0, ← h, ← add_smul, sub_add_cancel, one_smul]
theorem homA1 (γ δ : C(Simp 1, E)) : (homA γ δ).comp (face 1) = diag γ δ := by
  ext t
  show (1 - (face 1 t).1 2) • γ (colA (face 1 t)) + (face 1 t).1 2 • δ (colA (face 1 t)) =
    t.1 0 • γ t + t.1 1 • δ t
  rw [colA1, f12, one_sub1]
theorem homA2 (γ δ : C(Simp 1, E)) : (homA γ δ).comp (face 2) = γ := by
  ext t
  show (1 - (face 2 t).1 2) • γ (colA (face 2 t)) + (face 2 t).1 2 • δ (colA (face 2 t)) = γ t
  rw [colA2, f22, sub_zero, one_smul, zero_smul, add_zero]
theorem homB0 (γ δ : C(Simp 1, E)) : (homB γ δ).comp (face 0) = δ := by
  ext t
  show (face 0 t).1 0 • γ (colB (face 0 t)) + (1 - (face 0 t).1 0) • δ (colB (face 0 t)) = δ t
  rw [colB0, f00, sub_zero, one_smul, zero_smul, zero_add]
theorem homB1 (γ δ : C(Simp 1, E)) : (homB γ δ).comp (face 1) = diag γ δ := by
  ext t
  show (face 1 t).1 0 • γ (colB (face 1 t)) + (1 - (face 1 t).1 0) • δ (colB (face 1 t)) =
    t.1 0 • γ t + t.1 1 • δ t
  rw [colB1, f10, one_sub0]
theorem homB2 (γ δ : C(Simp 1, E)) (h : γ (pt 0) = δ (pt 0)) :
    (homB γ δ).comp (face 2) = ContinuousMap.const (Simp 1) (γ (pt 0)) := by
  ext t
  show (face 2 t).1 0 • γ (colB (face 2 t)) + (1 - (face 2 t).1 0) • δ (colB (face 2 t)) = γ (pt 0)
  rw [colB2, ← h, ← add_smul, add_sub_cancel, one_smul]

variable {X : Type} [TopologicalSpace X] (p : C(E, X))

theorem const_bdry {V : Type} [AddCommGroup V] [Module ℚ V] (q : (K X).X 1 →ₗ[ℚ] V)
    (hq : ∀ b, q (d21 X b) = 0) (x : X) : q (gen (ContinuousMap.const (Simp 1) x)) = 0 := by
  have h := hq (gen (ContinuousMap.const (Simp 2) x))
  rw [d21_gen] at h
  have e : ∀ i : Fin 3, (ContinuousMap.const (Simp 2) x).comp (face (n := 1) i) =
      ContinuousMap.const (Simp 1) x := fun i => rfl
  rw [e 0, e 1, e 2, sub_self, zero_add] at h
  exact h

theorem tri_rel {V : Type} [AddCommGroup V] [Module ℚ V] (q : (K X).X 1 →ₗ[ℚ] V)
    (hq : ∀ b, q (d21 X b) = 0) (x y z : E) :
    q (gen (p.comp (seg y z))) - q (gen (p.comp (seg x z))) + q (gen (p.comp (seg x y))) = 0 := by
  have h := hq (gen (p.comp (tri x y z)))
  rw [d21_gen, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    tri0, tri1, tri2, map_add, map_sub] at h
  exact h

theorem straighten {V : Type} [AddCommGroup V] [Module ℚ V] (q : (K X).X 1 →ₗ[ℚ] V)
    (hq : ∀ b, q (d21 X b) = 0) (γ : C(Simp 1, E)) :
    q (gen (p.comp γ)) = q (gen (p.comp (seg (γ (pt 0)) (γ (pt 1))))) := by
  set δ := seg (γ (pt 0)) (γ (pt 1)) with hδ
  have e0 : γ (pt 0) = δ (pt 0) := (seg_pt0 _ _).symm
  have e1 : γ (pt 1) = δ (pt 1) := (seg_pt1 _ _).symm
  have hA := hq (gen (p.comp (homA γ δ)))
  have hB := hq (gen (p.comp (homB γ δ)))
  rw [d21_gen, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    homA0 γ δ e1, homA1, homA2, map_add, map_sub] at hA
  rw [d21_gen, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
    homB0, homB1, homB2 γ δ e0, map_add, map_sub] at hB
  have c1 : q (gen (p.comp (ContinuousMap.const (Simp 1) (γ (pt 1))))) = 0 :=
    const_bdry q hq (p (γ (pt 1)))
  have c0 : q (gen (p.comp (ContinuousMap.const (Simp 1) (γ (pt 0))))) = 0 :=
    const_bdry q hq (p (γ (pt 0)))
  rw [c1, zero_sub, neg_add_eq_zero] at hA
  rw [c0, add_zero, sub_eq_zero] at hB
  rw [← hA, hB]

/-- `S` respects affine combinations. -/
def Aff (S : E → E) : Prop :=
  ∀ (a b : ℝ) (x y : E), a + b = 1 → S (a • x + b • y) = a • S x + b • S y

theorem seg_deck (S : E → E) (hS : Aff S) (hp : ∀ x, p (S x) = p x) (x y : E) :
    p.comp (seg (S x) (S y)) = p.comp (seg x y) := by
  ext t
  show p (t.1 0 • S x + t.1 1 • S y) = p (t.1 0 • x + t.1 1 • y)
  rw [← hS _ _ _ _ (sum1 t), hp]

theorem betti_le_one_of_cover (hsurj : Function.Surjective p)
    (hlift : ∀ σ : C(Simp 1, X), ∃ L : C(Simp 1, E), p.comp L = σ)
    (T : E → E) (hT : Aff T) (hpT : ∀ x, p (T x) = p x)
    (hinv : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (h : E → V), (∀ x, h (T x) = h x) →
      (∀ S : E → E, Aff S → (∀ x, p (S x) = p x) → ∃ c, ∀ x, h (S x) = h x + c) →
      ∀ x y, p x = p y → h x = h y) :
    betti 1 X ≤ 1 := by
  let z : (K X).X 1 := gen (p.comp (seg 0 (T 0)))
  let N : Submodule ℚ ((K X).X 1) := LinearMap.range (d21 X) ⊔ Submodule.span ℚ {z}
  let q : (K X).X 1 →ₗ[ℚ] ((K X).X 1 ⧸ N) := N.mkQ
  have hq : ∀ b, q (d21 X b) = 0 := fun b =>
    (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_sup_left (LinearMap.mem_range_self _ b))
  have hz : q z = 0 :=
    (Submodule.Quotient.mk_eq_zero N).2
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
  let h : E → ((K X).X 1 ⧸ N) := fun x => q (gen (p.comp (seg 0 x)))
  have hdiff : ∀ x y, q (gen (p.comp (seg x y))) = h y - h x := by
    intro x y
    have h1 := tri_rel p q hq 0 x y
    show _ = q (gen (p.comp (seg 0 y))) - q (gen (p.comp (seg 0 x)))
    rw [← sub_eq_zero]
    rw [← h1]
    abel
  have hdeck : ∀ S : E → E, Aff S → (∀ x, p (S x) = p x) → ∀ x, h (S x) = h x + h (S 0) := by
    intro S hS hp x
    have h1 := hdiff (S 0) (S x)
    rw [seg_deck p S hS hp, hdiff 0 x] at h1
    have h0 : h 0 = 0 := by
      show q (gen (p.comp (seg 0 0))) = 0
      rw [seg_self]
      exact const_bdry q hq (p 0)
    rw [h0, sub_zero] at h1
    rw [h1, sub_add_cancel]
  have hTh : ∀ x, h (T x) = h x := by
    intro x
    rw [hdeck T hT hpT x]
    have : h (T 0) = 0 := hz
    rw [this, add_zero]
  have hdesc := hinv _ h hTh (fun S hS hp => ⟨h (S 0), hdeck S hS hp⟩)
  let H : X → ((K X).X 1 ⧸ N) := fun x => h (hsurj x).choose
  have hH : ∀ x, H (p x) = h x := fun x => hdesc _ _ (hsurj (p x)).choose_spec
  obtain ⟨Ψ, hΨ⟩ := exists_lift (X := X) (n := 0) (fun σ => H (σ (pt 0)))
  have key : q = Ψ.comp (d10 X) := by
    apply lin_ext
    intro σ
    obtain ⟨L, rfl⟩ := hlift σ
    show q (gen (p.comp L)) = Ψ (d10 X (gen (p.comp L)))
    rw [straighten p q hq L, hdiff, d10_gen, map_sub, hΨ, hΨ]
    have a1 : H (((p.comp L).comp (face 0)) (pt 0)) = h (L (pt 1)) :=
      (congrArg (fun u => H (p (L u))) (face_pt 0 0)).trans (hH _)
    have a2 : H (((p.comp L).comp (face 1)) (pt 0)) = h (L (pt 0)) :=
      (congrArg (fun u => H (p (L u))) (face_pt 1 0)).trans (hH _)
    rw [a1, a2]
  refine betti_le_one z (fun c hc => ?_)
  have h1 : q c = 0 := by
    rw [key]
    show Ψ (d10 X c) = 0
    rw [hc, map_zero]
  have h2 : c ∈ N := (Submodule.Quotient.mk_eq_zero N).1 h1
  obtain ⟨u, ⟨b, hb⟩, v, hv, huv⟩ := Submodule.mem_sup.1 h2
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hv
  exact ⟨a, b, by rw [ha, hb, add_comm, huv]⟩

end upper

/-! ### The circle and the torus -/

theorem betti_circle : betti 1 Circle ≤ 1 := by
  refine betti_le_one_of_cover (E := ℝ) Circle.exp Circle.exp_surjective ?_
    (fun x => x + 2 * Real.pi) ?_ Circle.exp_add_two_pi ?_
  · intro σ
    obtain ⟨L, hL⟩ := circ_lift σ
    exact ⟨L, ContinuousMap.ext hL⟩
  · intro a b x y hab
    simp only [smul_eq_mul]
    linear_combination (- 2 * Real.pi) * hab
  · intro V _ _ h hT _ x y hxy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hxy
    have hper : Function.Periodic h (2 * Real.pi) := hT
    rw [hm]
    exact (hper.int_mul m) y

noncomputable def lin (a b : ℝ) : C(Simp 1, ℝ) :=
  ⟨fun t => a + b * t.1 1, continuous_const.add (continuous_const.mul (cont_val 1))⟩

theorem lin0 (a b : ℝ) : lin a b (pt 0) = a := by
  show a + b * (pt 0 : Simp 1).1 1 = a
  rw [pt_val, if_neg (by decide), mul_zero, add_zero]

theorem lin1 (a b : ℝ) : lin a b (pt 1) = a + b := by
  show a + b * (pt 1 : Simp 1).1 1 = a + b
  rw [pt_val, if_pos rfl, mul_one]

theorem betti_torus : 2 ≤ betti 1 (Circle × Circle) := by
  have hpi := Real.pi_pos
  refine two_le_betti_of_loops (X := Circle × Circle) ⟨Prod.fst, continuous_fst⟩
    ⟨Prod.snd, continuous_snd⟩
    ⟨fun t => (Circle.exp (lin 0 (2 * Real.pi) t), 1),
      (Circle.exp.continuous.comp (lin 0 (2 * Real.pi)).continuous).prodMk continuous_const⟩
    ⟨fun t => (1, Circle.exp (lin 0 (2 * Real.pi) t)),
      continuous_const.prodMk (Circle.exp.continuous.comp (lin 0 (2 * Real.pi)).continuous)⟩
    ?_ ?_ (lin 0 (2 * Real.pi)) (lin 0 0) (lin 0 0) (lin 0 (2 * Real.pi)) ?_ ?_ ?_ ?_ ?_
  · show (Circle.exp (lin 0 (2 * Real.pi) (pt 0)), (1 : Circle)) =
      (Circle.exp (lin 0 (2 * Real.pi) (pt 1)), 1)
    rw [lin0, lin1, zero_add, Circle.exp_zero, Circle.exp_two_pi]
  · show ((1 : Circle), Circle.exp (lin 0 (2 * Real.pi) (pt 0))) =
      (1, Circle.exp (lin 0 (2 * Real.pi) (pt 1)))
    rw [lin0, lin1, zero_add, Circle.exp_zero, Circle.exp_two_pi]
  · intro t; rfl
  · intro t
    show Circle.exp (0 + 0 * t.1 1) = 1
    rw [zero_mul, add_zero, Circle.exp_zero]
  · intro t
    show Circle.exp (0 + 0 * t.1 1) = 1
    rw [zero_mul, add_zero, Circle.exp_zero]
  · intro t; rfl
  · intro a b h1 h2
    simp only [lin0, lin1] at h1 h2
    constructor
    · have : a * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith
    · have : b * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · linarith

/-! ### Immersions -/

section immersion

theorem coe_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  haveI := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

theorem imm_of {E0 : Type} [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (c : E0 → M) (hc : ContMDiff 𝓘(ℝ, E0) I ∞ c) (hcs : Function.Surjective c)
    (f : M → W) (hf : ContMDiff I 𝓘(ℝ, W) ∞ f)
    (hdim : Module.finrank ℝ E0 = Module.finrank ℝ E)
    (hF : ∀ x v : E0, HasDerivAt (fun t : ℝ => f (c (x + t • v))) 0 0 → v = 0) :
    IsSmoothImmersion I (fun m => toEuclidean (f m)) := by
  have hf' : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) ∞
      (fun m => toEuclidean (f m)) :=
    (toEuclidean (E := W)).contDiff.contMDiff.comp hf
  refine ⟨hf', fun m => ?_⟩
  obtain ⟨x, rfl⟩ := hcs m
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hg1 := (hf' (c x)).mdifferentiableAt hne
  have hc1 := (hc x).mdifferentiableAt hne
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) (fun m => toEuclidean (f m)) (c x)
  let B : E0 →L[ℝ] E := mfderiv 𝓘(ℝ, E0) I c x
  have hcomp : HasFDerivAt (fun y => toEuclidean (f (c y))) (A.comp B) x := by
    have h1 := (HasMFDerivAt.comp x hg1.hasMFDerivAt hc1.hasMFDerivAt)
    exact hasMFDerivAt_iff_hasFDerivAt.1 h1
  have hinj : ∀ v, A (B v) = 0 → v = 0 := by
    intro v hv
    apply hF x v
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      simpa using h2
    have h0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
    have h3 : HasDerivAt (fun t : ℝ => toEuclidean (f (c (x + t • v)))) (A (B v)) 0 := by
      have hc' : HasFDerivAt (fun y => toEuclidean (f (c y))) (A.comp B) (x + (0 : ℝ) • v) := by
        rw [h0]
        exact hcomp
      exact hc'.comp_hasDerivAt (0 : ℝ) hl
    rw [hv] at h3
    have h4 := (toEuclidean (E := W)).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    simpa [Function.comp_def] using h4
  have hB : Function.Injective B := by
    intro u v huv
    have : u - v = 0 := hinj _ (by rw [map_sub, huv, sub_self, map_zero])
    exact sub_eq_zero.1 this
  have hBs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (B : E0 →ₗ[ℝ] E))).1 hB
  have hA : Function.Injective A := by
    intro u v huv
    obtain ⟨a, rfl⟩ := hBs u
    obtain ⟨b, rfl⟩ := hBs v
    have : a - b = 0 := hinj _ (by rw [map_sub, map_sub, huv, sub_self])
    rw [sub_eq_zero.1 this]
  exact hA

/-! #### The circle example -/

noncomputable def cpsi (u : ℂ) : ℂ × ℂ :=
  (u ^ 2, Complex.exp (((Real.pi * u.re : ℝ) : ℂ) * Complex.I))

theorem cpsi_smooth : ContDiff ℝ ∞ cpsi := by
  have h1 : ContDiff ℝ ∞ (fun u : ℂ => u ^ 2) := contDiff_id.pow 2
  have h2 : ContDiff ℝ ∞ (fun u : ℂ => Real.pi * u.re) :=
    contDiff_const.mul Complex.reCLM.contDiff
  have h3 : ContDiff ℝ ∞ (fun u : ℂ => ((Real.pi * u.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h2
  exact h1.prodMk (Complex.contDiff_exp.comp (h3.mul contDiff_const))

noncomputable def cf (z : Circle) : ℂ × ℂ := cpsi z

theorem cf_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ × ℂ) ∞ cf :=
  cpsi_smooth.contMDiff.comp coe_smooth

theorem deriv_sq (s a : ℝ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (s + t * a) : ℂ) ^ 2)
      (2 * (Circle.exp s : ℂ) ^ 2 * (a * Complex.I)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add s
  have h2 : HasDerivAt (fun t : ℝ => ((s + t * a : ℝ) : ℂ) * Complex.I) (a * Complex.I) 0 :=
    h1.ofReal_comp.mul_const Complex.I
  have h3 := (h2.cexp).pow 2
  have e : (s + 0 * a : ℝ) = s := by ring
  simp only [e] at h3
  refine h3.congr_deriv ?_
  rw [Circle.coe_exp]
  push_cast
  ring

theorem deriv_exp (s a : ℝ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (s + t * a) : ℂ))
      ((Circle.exp s : ℂ) * (a * Complex.I)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add s
  have h2 : HasDerivAt (fun t : ℝ => ((s + t * a : ℝ) : ℂ) * Complex.I) (a * Complex.I) 0 :=
    h1.ofReal_comp.mul_const Complex.I
  have h3 := h2.cexp
  have e : (s + 0 * a : ℝ) = s := by ring
  simp only [e] at h3
  exact h3

theorem sq_zero_imp (s a : ℝ)
    (h : HasDerivAt (fun t : ℝ => (Circle.exp (s + t * a) : ℂ) ^ 2) 0 0) : a = 0 := by
  have h1 := h.unique (deriv_sq s a)
  have h2 : (Circle.exp s : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h3 := h1.symm
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · norm_num at h5
    · exact absurd (pow_eq_zero_iff (two_ne_zero)|>.1 h5) h2
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact_mod_cast h5
    · exact absurd h5 Complex.I_ne_zero

theorem cf_imm : IsSmoothImmersion (𝓡 1) (fun m => toEuclidean (cf m)) := by
  refine imm_of (𝓡 1) (fun s : ℝ => Circle.exp s) contMDiff_circleExp Circle.exp_surjective cf
    cf_smooth ?_ ?_
  · rw [Module.finrank_self, finrank_euclideanSpace_fin]
  · intro x v h
    have h1 : HasDerivAt (fun t : ℝ => (cf (Circle.exp (x + t • v))).1) 0 0 := by
      have := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      simpa [Function.comp_def] using this
    exact sq_zero_imp x v h1

noncomputable abbrev CX : Type := ↥(Set.range (fun m => toEuclidean (cf m)))

noncomputable def toCirc {X : Type} [TopologicalSpace X] (G : X → ℂ) (hG : Continuous G)
    (h : ∀ x, ‖G x‖ = 1) : C(X, Circle) where
  toFun x := ⟨G x, by simp [Submonoid.unitSphere, h x]⟩
  continuous_toFun := Continuous.subtype_mk hG _

theorem cf_cont : Continuous (fun m => toEuclidean (cf m)) :=
  (toEuclidean (E := ℂ × ℂ)).continuous.comp cf_smooth.continuous

noncomputable def cg1 : C(CX, Circle) :=
  toCirc (fun x => ((toEuclidean (E := ℂ × ℂ)).symm x.1).1)
    (continuous_fst.comp ((toEuclidean (E := ℂ × ℂ)).symm.continuous.comp continuous_subtype_val))
    (by
      rintro ⟨_, m, rfl⟩
      show ‖((toEuclidean (E := ℂ × ℂ)).symm (toEuclidean (cf m))).1‖ = 1
      rw [ContinuousLinearEquiv.symm_apply_apply]
      show ‖(m : ℂ) ^ 2‖ = 1
      rw [norm_pow, Circle.norm_coe, one_pow])

noncomputable def cg2 : C(CX, Circle) :=
  toCirc (fun x => ((toEuclidean (E := ℂ × ℂ)).symm x.1).2)
    (continuous_snd.comp ((toEuclidean (E := ℂ × ℂ)).symm.continuous.comp continuous_subtype_val))
    (by
      rintro ⟨_, m, rfl⟩
      show ‖((toEuclidean (E := ℂ × ℂ)).symm (toEuclidean (cf m))).2‖ = 1
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Complex.norm_exp_ofReal_mul_I _)

noncomputable def cmk (m : Circle) : CX := ⟨toEuclidean (cf m), Set.mem_range_self m⟩

theorem cmk_cont : Continuous cmk := cf_cont.subtype_mk _

theorem cg1_mk (m : Circle) : (cg1 (cmk m) : ℂ) = (m : ℂ) ^ 2 := by
  show ((toEuclidean (E := ℂ × ℂ)).symm (toEuclidean (cf m))).1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem cg2_mk (m : Circle) : cg2 (cmk m) = Circle.exp (Real.pi * (m : ℂ).re) := by
  apply Circle.ext
  show ((toEuclidean (E := ℂ × ℂ)).symm (toEuclidean (cf m))).2 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem exp_re (s : ℝ) : (Circle.exp s : ℂ).re = Real.cos s := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem exp_im (s : ℝ) : (Circle.exp s : ℂ).im = Real.sin s := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

noncomputable def cloop (a : ℝ) : C(Simp 1, CX) :=
  ⟨fun t => cmk (Circle.exp (lin a Real.pi t)),
    cmk_cont.comp (Circle.exp.continuous.comp (lin a Real.pi).continuous)⟩

noncomputable def cL (a : ℝ) : C(Simp 1, ℝ) :=
  ⟨fun t => Real.pi * Real.cos (lin a Real.pi t),
    continuous_const.mul (Real.continuous_cos.comp (lin a Real.pi).continuous)⟩

theorem exp_double (s : ℝ) : Circle.exp (2 * s) = Circle.exp s ^ 2 := by
  rw [two_mul, Circle.exp_add, sq]

theorem cloop_closed (a : ℝ) (h : Real.cos (a + Real.pi) = Real.cos a ∨
    Circle.exp (Real.pi * Real.cos (a + Real.pi)) = Circle.exp (Real.pi * Real.cos a)) :
    cloop a (pt 0) = cloop a (pt 1) := by
  show cmk (Circle.exp (lin a Real.pi (pt 0))) = cmk (Circle.exp (lin a Real.pi (pt 1)))
  rw [lin0, lin1]
  apply Subtype.ext
  show toEuclidean (cf _) = toEuclidean (cf _)
  congr 1
  have h2 : Circle.exp (Real.pi * Real.cos (a + Real.pi)) =
      Circle.exp (Real.pi * Real.cos a) := by
    rcases h with h | h
    · rw [h]
    · exact h
  apply Prod.ext
  · show (Circle.exp a : ℂ) ^ 2 = (Circle.exp (a + Real.pi) : ℂ) ^ 2
    rw [← Circle.coe_pow, ← Circle.coe_pow, ← exp_double, ← exp_double, mul_add,
      Circle.exp_add_two_pi]
  · show Complex.exp (((Real.pi * (Circle.exp a : ℂ).re : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi * (Circle.exp (a + Real.pi) : ℂ).re : ℝ) : ℂ) * Complex.I)
    rw [exp_re, exp_re]
    exact (congrArg (fun z : Circle => (z : ℂ)) h2).symm

theorem exp_pi_neg : Circle.exp (Real.pi * 1) = Circle.exp (Real.pi * (- 1)) := by
  have h := Circle.exp_add_two_pi (Real.pi * (- 1))
  rw [← h]
  congr 1
  ring

theorem betti_cX : 2 ≤ betti 1 CX := by
  have hpi := Real.pi_pos
  refine two_le_betti_of_loops cg1 cg2 (cloop 0) (cloop Real.pi) ?_ ?_
    (lin 0 (2 * Real.pi)) (cL 0) (lin (2 * Real.pi) (2 * Real.pi)) (cL Real.pi) ?_ ?_ ?_ ?_ ?_
  · apply cloop_closed
    right
    rw [zero_add, Real.cos_pi, Real.cos_zero]
    exact exp_pi_neg.symm
  · apply cloop_closed
    right
    rw [← two_mul, Real.cos_two_pi, Real.cos_pi]
    exact exp_pi_neg
  · intro t
    apply Circle.ext
    show _ = (cg1 (cmk (Circle.exp (lin 0 Real.pi t))) : ℂ)
    rw [cg1_mk, ← Circle.coe_pow, ← exp_double]
    congr 2
    show 0 + 2 * Real.pi * t.1 1 = 2 * (0 + Real.pi * t.1 1)
    ring
  · intro t
    show _ = cg2 (cmk (Circle.exp (lin 0 Real.pi t)))
    rw [cg2_mk, exp_re]
    rfl
  · intro t
    apply Circle.ext
    show _ = (cg1 (cmk (Circle.exp (lin Real.pi Real.pi t))) : ℂ)
    rw [cg1_mk, ← Circle.coe_pow, ← exp_double]
    congr 2
    show 2 * Real.pi + 2 * Real.pi * t.1 1 = 2 * (Real.pi + Real.pi * t.1 1)
    ring
  · intro t
    show _ = cg2 (cmk (Circle.exp (lin Real.pi Real.pi t)))
    rw [cg2_mk, exp_re]
    rfl
  · intro a b h1 h2
    have e0 : cL 0 (pt 0) = Real.pi := by
      show Real.pi * Real.cos (lin 0 Real.pi (pt 0)) = _
      rw [lin0, Real.cos_zero, mul_one]
    have e1 : cL 0 (pt 1) = - Real.pi := by
      show Real.pi * Real.cos (lin 0 Real.pi (pt 1)) = _
      rw [lin1, zero_add, Real.cos_pi, mul_neg, mul_one]
    have e2 : cL Real.pi (pt 0) = - Real.pi := by
      show Real.pi * Real.cos (lin Real.pi Real.pi (pt 0)) = _
      rw [lin0, Real.cos_pi, mul_neg, mul_one]
    have e3 : cL Real.pi (pt 1) = Real.pi := by
      show Real.pi * Real.cos (lin Real.pi Real.pi (pt 1)) = _
      rw [lin1, ← two_mul, Real.cos_two_pi, mul_one]
    rw [e0, e1, e2, e3] at h2
    simp only [lin0, lin1] at h1
    have g1 : (a + b) * (2 * Real.pi) = 0 := by linear_combination h1
    have g2 : (b - a) * (2 * Real.pi) = 0 := by linear_combination h2
    have hne : 2 * Real.pi ≠ 0 := by positivity
    have k1 := (mul_eq_zero.1 g1).resolve_right hne
    have k2 := (mul_eq_zero.1 g2).resolve_right hne
    constructor <;> linarith

/-! #### The torus example: the image is a Klein bottle -/

noncomputable def kpsi (u : ℂ × ℂ) : ℂ × ℝ × ℂ := (u.1 ^ 2, u.2.re, u.1 * (u.2.im : ℂ))

theorem kpsi_smooth : ContDiff ℝ ∞ kpsi := by
  have h1 : ContDiff ℝ ∞ (fun u : ℂ × ℂ => u.1 ^ 2) := contDiff_fst.pow 2
  have h2 : ContDiff ℝ ∞ (fun u : ℂ × ℂ => u.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun u : ℂ × ℂ => u.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ (fun u : ℂ × ℂ => ((u.2.im : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h3
  exact h1.prodMk (h2.prodMk (contDiff_fst.mul h4))

noncomputable def kf (z : Circle × Circle) : ℂ × ℝ × ℂ := kpsi ((z.1 : ℂ), (z.2 : ℂ))

theorem kf_smooth : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℝ × ℂ) ∞ kf := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle × Circle => (z.1 : ℂ)) := coe_smooth.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle × Circle => (z.2 : ℂ)) := coe_smooth.comp contMDiff_snd
  exact kpsi_smooth.contMDiff.comp (h1.prodMk_space h2)

noncomputable def kc (x : ℝ × ℝ) : Circle × Circle := (Circle.exp x.1, Circle.exp x.2)

theorem kc_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ kc := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × ℝ => x.1) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × ℝ => x.2) := contDiff_snd.contMDiff
  have hx : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s : ℝ => Circle.exp s) := contMDiff_circleExp
  exact (hx.comp h1).prodMk (hx.comp h2)

theorem kc_surj : Function.Surjective kc := by
  rintro ⟨z, w⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective z
  obtain ⟨v, hv⟩ := Circle.exp_surjective w
  exact ⟨(s, v), Prod.ext hs hv⟩

theorem kf_imm : IsSmoothImmersion ((𝓡 1).prod (𝓡 1)) (fun m => toEuclidean (kf m)) := by
  refine imm_of ((𝓡 1).prod (𝓡 1)) kc kc_smooth kc_surj kf kf_smooth ?_ ?_
  · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace_fin]
  · rintro ⟨s, v⟩ ⟨a, b⟩ h
    have h1 : HasDerivAt (fun t : ℝ => (kf (kc ((s, v) + t • (a, b)))).1) 0 0 := by
      have := (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun t : ℝ => (kf (kc ((s, v) + t • (a, b)))).2.1) 0 0 := by
      have := ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      simpa [Function.comp_def] using this
    have h3 : HasDerivAt (fun t : ℝ => (kf (kc ((s, v) + t • (a, b)))).2.2) 0 0 := by
      have := ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℂ (ℝ × ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      simpa [Function.comp_def] using this
    have ha : a = 0 := sq_zero_imp s a h1
    subst ha
    have hl : HasDerivAt (fun t : ℝ => v + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add v
    have e0 : v + 0 * b = v := by ring
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (v + t * b)) (- Real.sin v * b) 0 := by
      have := hl.cos
      rwa [e0] at this
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (v + t * b)) (Real.cos v * b) 0 := by
      have := hl.sin
      rwa [e0] at this
    have h2' : HasDerivAt (fun t : ℝ => Real.cos (v + t * b)) 0 0 := by
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      exact (exp_re (v + t * b)).symm
    have h3' : HasDerivAt (fun t : ℝ => (Circle.exp s : ℂ) * ((Real.sin (v + t * b) : ℝ) : ℂ))
        0 0 := by
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      show _ = (Circle.exp (s + t * 0) : ℂ) * (((Circle.exp (v + t * b) : ℂ).im : ℝ) : ℂ)
      rw [exp_im, mul_zero, add_zero]
    have k1 : - Real.sin v * b = 0 := hcos.unique h2'
    have k2 : (Circle.exp s : ℂ) * ((Real.cos v * b : ℝ) : ℂ) = 0 :=
      (hsin.ofReal_comp.const_mul (Circle.exp s : ℂ)).unique h3'
    have k3 : Real.cos v * b = 0 := by
      have := (mul_eq_zero.1 k2).resolve_left (Circle.coe_ne_zero _)
      exact_mod_cast this
    have hb : b = 0 := by
      have h5 := Real.sin_sq_add_cos_sq v
      linear_combination (- b) * h5 + (- Real.sin v) * k1 + Real.cos v * k3
    rw [hb]
    rfl

noncomputable abbrev KX : Type := ↥(Set.range (fun m => toEuclidean (kf m)))

theorem kf_cont : Continuous (fun m => toEuclidean (kf m)) :=
  (toEuclidean (E := ℂ × ℝ × ℂ)).continuous.comp kf_smooth.continuous

theorem kc_cont : Continuous kc := kc_smooth.continuous

noncomputable def kp : C(ℝ × ℝ, KX) :=
  ⟨fun x => ⟨toEuclidean (kf (kc x)), Set.mem_range_self _⟩,
    (kf_cont.comp kc_cont).subtype_mk _⟩

theorem kp_eq_iff (x y : ℝ × ℝ) : kp x = kp y ↔ kf (kc x) = kf (kc y) := by
  constructor
  · intro h
    exact (toEuclidean (E := ℂ × ℝ × ℂ)).injective (congrArg Subtype.val h)
  · intro h
    apply Subtype.ext
    show toEuclidean (kf (kc x)) = toEuclidean (kf (kc y))
    rw [h]

theorem exp_add_pi (s : ℝ) : (Circle.exp (s + Real.pi) : ℂ) = - (Circle.exp s : ℂ) := by
  rw [Circle.coe_exp, Circle.coe_exp]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg, mul_one]

theorem kf_kc (s v : ℝ) : kf (kc (s, v)) =
    ((Circle.exp s : ℂ) ^ 2, Real.cos v, (Circle.exp s : ℂ) * ((Real.sin v : ℝ) : ℂ)) := by
  show ((Circle.exp s : ℂ) ^ 2, (Circle.exp v : ℂ).re,
    (Circle.exp s : ℂ) * (((Circle.exp v : ℂ).im : ℝ) : ℂ)) = _
  rw [exp_re, exp_im]

/-- Two points with the same cosine and sine differ by a multiple of `2π`. -/
theorem angle_eq {v w : ℝ} (hc : Real.cos v = Real.cos w) (hs : Real.sin v = Real.sin w) :
    ∃ m : ℤ, v = w + m * (2 * Real.pi) := by
  apply Circle.exp_eq_exp.1
  apply Circle.ext
  apply Complex.ext
  · rw [exp_re, exp_re, hc]
  · rw [exp_im, exp_im, hs]

theorem kp_lift (σ : C(Simp 1, KX)) : ∃ L : C(Simp 1, ℝ × ℝ), kp.comp L = σ := by
  let q : Simp 1 → ℂ × ℝ × ℂ := fun t => (toEuclidean (E := ℂ × ℝ × ℂ)).symm (σ t).1
  have hqc : Continuous q :=
    (toEuclidean (E := ℂ × ℝ × ℂ)).symm.continuous.comp
      (continuous_subtype_val.comp σ.continuous)
  have hq : ∀ t, ∃ s v : ℝ, q t = kf (kc (s, v)) := by
    intro t
    obtain ⟨m, hm⟩ := (σ t).2
    obtain ⟨⟨s, v⟩, rfl⟩ := kc_surj m
    refine ⟨s, v, ?_⟩
    show (toEuclidean (E := ℂ × ℝ × ℂ)).symm (σ t).1 = _
    rw [← hm]
    exact ContinuousLinearEquiv.symm_apply_apply _ _
  have hA : ∀ t, ‖(q t).1‖ = 1 := by
    intro t
    obtain ⟨s, v, h⟩ := hq t
    rw [h, kf_kc]
    show ‖(Circle.exp s : ℂ) ^ 2‖ = 1
    rw [norm_pow, Circle.norm_coe, one_pow]
  obtain ⟨α, hα⟩ := circ_lift (toCirc (fun t => (q t).1) (continuous_fst.comp hqc) hA)
  let s0 : C(Simp 1, ℝ) := ⟨fun t => α t / 2, α.continuous.div_const 2⟩
  have hs0 : ∀ t, (Circle.exp (s0 t) : ℂ) ^ 2 = (q t).1 := by
    intro t
    rw [← Circle.coe_pow, ← exp_double]
    have e : 2 * s0 t = α t := by
      show 2 * (α t / 2) = α t
      ring
    rw [e]
    exact congrArg (fun z : Circle => (z : ℂ)) (hα t)
  have hpm : ∀ t, ∃ v : ℝ, (q t).2.1 = Real.cos v ∧
      (q t).2.2 = (Circle.exp (s0 t) : ℂ) * ((Real.sin v : ℝ) : ℂ) := by
    intro t
    obtain ⟨s, v, h⟩ := hq t
    have h1 := hs0 t
    rw [h, kf_kc] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · refine ⟨v, ?_, ?_⟩
      · rw [h, kf_kc]
      · rw [h, kf_kc, h2]
    · refine ⟨- v, ?_, ?_⟩
      · rw [h, kf_kc, Real.cos_neg]
      · rw [h, kf_kc, h2, Real.sin_neg]
        push_cast
        ring
  let G : Simp 1 → ℂ := fun t =>
    (((q t).2.1 : ℝ) : ℂ) + (q t).2.2 * ((Circle.exp (s0 t))⁻¹ : Circle) * Complex.I
  have hG : ∀ t, ∃ v : ℝ, (q t).2.1 = Real.cos v ∧
      (q t).2.2 = (Circle.exp (s0 t) : ℂ) * ((Real.sin v : ℝ) : ℂ) ∧ G t = Circle.exp v := by
    intro t
    obtain ⟨v, h1, h2⟩ := hpm t
    refine ⟨v, h1, h2, ?_⟩
    show (((q t).2.1 : ℝ) : ℂ) + (q t).2.2 * ((Circle.exp (s0 t))⁻¹ : Circle) * Complex.I = _
    rw [h1, h2, Circle.coe_inv, Circle.coe_exp v, Complex.exp_mul_I]
    have hne : (Circle.exp (s0 t) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have h3 : (Circle.exp (s0 t) : ℂ) * ((Real.sin v : ℝ) : ℂ) * (Circle.exp (s0 t) : ℂ)⁻¹ =
        ((Real.sin v : ℝ) : ℂ) := by
      rw [mul_comm (Circle.exp (s0 t) : ℂ), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [h3]
    push_cast
    rfl
  have hGc : Continuous G := by
    have c1 : Continuous fun t => (((q t).2.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_snd.comp hqc))
    have c2 : Continuous fun t => (q t).2.2 := continuous_snd.comp (continuous_snd.comp hqc)
    have c3 : Continuous fun t => (((Circle.exp (s0 t))⁻¹ : Circle) : ℂ) :=
      continuous_subtype_val.comp ((Circle.exp.continuous.comp s0.continuous).inv)
    exact c1.add ((c2.mul c3).mul continuous_const)
  have hGn : ∀ t, ‖G t‖ = 1 := by
    intro t
    obtain ⟨v, _, _, h⟩ := hG t
    rw [h, Circle.norm_coe]
  obtain ⟨β, hβ⟩ := circ_lift (toCirc G hGc hGn)
  refine ⟨⟨fun t => (s0 t, β t), s0.continuous.prodMk β.continuous⟩, ?_⟩
  ext1 t
  apply Subtype.ext
  show toEuclidean (kf (kc (s0 t, β t))) = (σ t).1
  have e : kf (kc (s0 t, β t)) = q t := by
    obtain ⟨v, h1, h2, h3⟩ := hG t
    have h4 : (Circle.exp (β t) : ℂ) = Circle.exp v :=
      (congrArg (fun z : Circle => (z : ℂ)) (hβ t)).trans h3
    have hc : Real.cos (β t) = Real.cos v := by
      rw [← exp_re, ← exp_re, h4]
    have hs : Real.sin (β t) = Real.sin v := by
      rw [← exp_im, ← exp_im, h4]
    rw [kf_kc, hc, hs, hs0 t, ← h1, ← h2]
  rw [e]
  exact ContinuousLinearEquiv.apply_symm_apply _ _

theorem betti_kX : betti 1 KX ≤ 1 := by
  refine betti_le_one_of_cover (E := ℝ × ℝ) kp ?_ kp_lift
    (fun x => (x.1 + Real.pi, - x.2)) ?_ ?_ ?_
  · rintro ⟨_, m, rfl⟩
    obtain ⟨x, rfl⟩ := kc_surj m
    exact ⟨x, rfl⟩
  · intro a b x y hab
    apply Prod.ext
    · show a * x.1 + b * y.1 + Real.pi = a * (x.1 + Real.pi) + b * (y.1 + Real.pi)
      linear_combination (- Real.pi) * hab
    · show - (a * x.2 + b * y.2) = a * (- x.2) + b * (- y.2)
      ring
  · rintro ⟨s, v⟩
    rw [kp_eq_iff]
    show kf (kc (s + Real.pi, - v)) = kf (kc (s, v))
    rw [kf_kc, kf_kc, exp_add_pi, Real.cos_neg, Real.sin_neg, neg_sq]
    push_cast
    rw [neg_mul_neg]
  · intro V _ _ h hT hS x y hxy
    obtain ⟨c, hc⟩ := hS (fun x => (x.1, x.2 + 2 * Real.pi))
      (by
        intro a b x y hab
        apply Prod.ext
        · rfl
        · show a * x.2 + b * y.2 + 2 * Real.pi =
            a * (x.2 + 2 * Real.pi) + b * (y.2 + 2 * Real.pi)
          linear_combination (- 2 * Real.pi) * hab)
      (by
        rintro ⟨s, v⟩
        rw [kp_eq_iff]
        show kf (kc (s, v + 2 * Real.pi)) = kf (kc (s, v))
        rw [kf_kc, kf_kc, Real.cos_add_two_pi, Real.sin_add_two_pi])
    have hT' : ∀ s v, h (s + Real.pi, - v) = h (s, v) := fun s v => hT (s, v)
    have hc' : ∀ s v, h (s, v + 2 * Real.pi) = h (s, v) + c := fun s v => hc (s, v)
    have hc0 : c = 0 := by
      have r1 := hT' 0 0
      have r2 := hT' 0 (0 + 2 * Real.pi)
      have r3 := hc' (0 + Real.pi) (- (0 + 2 * Real.pi))
      have e : - (0 + 2 * Real.pi) + 2 * Real.pi = - 0 := by ring
      rw [e, r1, r2, hc' 0 0, add_assoc] at r3
      have r4 : c + c = 0 := by
        have r5 : h (0, 0) + 0 = h (0, 0) + (c + c) := by rw [add_zero]; exact r3
        exact (add_left_cancel r5).symm
      have r6 : (2 : ℚ) • c = 0 := by rw [two_smul]; exact r4
      exact (smul_eq_zero.1 r6).resolve_left two_ne_zero
    have hv : ∀ s, Function.Periodic (fun v => h (s, v)) (2 * Real.pi) := by
      intro s v
      show h (s, v + 2 * Real.pi) = h (s, v)
      rw [hc', hc0, add_zero]
    have hs : ∀ v, Function.Periodic (fun s => h (s, v)) (2 * Real.pi) := by
      intro v s
      show h (s + 2 * Real.pi, v) = h (s, v)
      have r1 := hT' (s + Real.pi) (- v)
      rw [hT' s v, neg_neg] at r1
      rw [← r1]
      congr 2
      ring
    obtain ⟨s, v⟩ := x
    obtain ⟨s', v'⟩ := y
    rw [kp_eq_iff, kf_kc, kf_kc] at hxy
    have q1 := congrArg Prod.fst hxy
    have q2 := congrArg (fun w : ℂ × ℝ × ℂ => w.2.1) hxy
    have q3 := congrArg (fun w : ℂ × ℝ × ℂ => w.2.2) hxy
    simp only at q1 q2 q3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 q1 with r | r
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext r)
      rw [r] at q3
      have q4 := mul_left_cancel₀ (Circle.coe_ne_zero _) q3
      have q5 : Real.sin v = Real.sin v' := by exact_mod_cast q4
      obtain ⟨n, hn⟩ := angle_eq q2 q5
      rw [hm, hn]
      exact ((hs _).int_mul m s').trans ((hv _).int_mul n v')
    · rw [← exp_add_pi] at r
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext r)
      rw [r, exp_add_pi] at q3
      have q4 : (Circle.exp s' : ℂ) * ((Real.sin v : ℝ) : ℂ) =
          (Circle.exp s' : ℂ) * ((Real.sin (- v') : ℝ) : ℂ) := by
        rw [Real.sin_neg]
        push_cast
        push_cast at q3
        linear_combination - q3
      have q5 := mul_left_cancel₀ (Circle.coe_ne_zero _) q4
      have q6 : Real.sin v = Real.sin (- v') := by exact_mod_cast q5
      obtain ⟨n, hn⟩ := angle_eq (q2.trans (Real.cos_neg v').symm) q6
      rw [hm, hn]
      exact (((hs _).int_mul m (s' + Real.pi)).trans ((hv _).int_mul n (- v'))).trans (hT' s' v')

end immersion

theorem one_lt_two_card : ¬ ((2 : Cardinal.{0}) ≤ 1) := by
  norm_num

theorem refute : ¬ (type_of% @OMA.S_mo_495770.main) := by
  rintro (h | h)
  · have h1 := h (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      ((𝓡 1).prod (𝓡 1)) (Circle × Circle) _ (fun m => toEuclidean (kf m)) kf_imm 1
    exact one_lt_two_card (betti_torus.trans (h1.trans betti_kX))
  · have h1 := h (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) (𝓡 1) Circle _
      (fun m => toEuclidean (cf m)) cf_imm 1
    exact one_lt_two_card (betti_cX.trans (h1.trans betti_circle))

end OMA.mo_495770_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495770.main) := OMA.mo_495770_proof.refute
