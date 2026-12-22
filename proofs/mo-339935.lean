import OMAStatements.S_mo_339935

namespace D248G2

open OMA.S_mo_339935
open scoped RealInnerProductSpace

section Lib

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem anti (u v : E) : c.m v u = -c.m u v := by
  have h := c.alt (u + v)
  simp only [map_add, LinearMap.add_apply, c.alt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem in_right (u v : E) : ⟪c.m u v, v⟫ = 0 := by
  rw [c.cyc, c.alt, inner_zero_right]

theorem in_left (u v : E) : ⟪c.m u v, u⟫ = 0 := by
  rw [anti c v u, inner_neg_left, in_right, neg_zero]

theorem skew (u v w : E) : ⟪c.m u v, w⟫ = -⟪v, c.m u w⟫ := by
  rw [anti c v u, inner_neg_left, c.cyc]

theorem d4 (u v w : E) : ⟪c.m u v, c.m u w⟫ = ⟪u, u⟫ * ⟪v, w⟫ - ⟪u, v⟫ * ⟪u, w⟫ := by
  have h1 := c.gram u (v + w)
  have h2 := c.gram u v
  have h3 := c.gram u w
  have e1 := real_inner_comm (c.m u v) (c.m u w)
  have e2 := real_inner_comm v w
  simp only [map_add, inner_add_left, inner_add_right] at h1
  linear_combination (1 / 2 : ℝ) * (h1 - h2 - h3 - e1 + ⟪u, u⟫ * e2)

theorem d4pol (p q r s : E) :
    ⟪c.m p q, c.m r s⟫ + ⟪c.m r q, c.m p s⟫ =
      2 * (⟪p, r⟫ * ⟪q, s⟫) - ⟪p, q⟫ * ⟪r, s⟫ - ⟪r, q⟫ * ⟪p, s⟫ := by
  have h1 := d4 c (p + r) q s
  have h2 := d4 c p q s
  have h3 := d4 c r q s
  have e := real_inner_comm p r
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at h1
  linear_combination h1 - h2 - h3 + ⟪q, s⟫ * e

theorem d3 (u v : E) (hu : ⟪u, u⟫ = 1) (huv : ⟪u, v⟫ = 0) : c.m u (c.m u v) = -v := by
  apply ext_inner_right ℝ
  intro z
  rw [skew c u (c.m u v) z, d4 c u v z, hu, huv, inner_neg_left]
  ring

theorem flip3 (u v w : E) (h1 : ⟪u, v⟫ = 0) (h2 : ⟪u, w⟫ = 0) (h3 : ⟪v, w⟫ = 0) :
    c.m u (c.m v w) = -c.m (c.m u v) w := by
  have h1' : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact h1
  have h2' : ⟪w, u⟫ = 0 := by rw [real_inner_comm]; exact h2
  have h3' : ⟪w, v⟫ = 0 := by rw [real_inner_comm]; exact h3
  apply ext_inner_right ℝ
  intro z
  have a1 := d4pol c v w u z
  have a2 := d4pol c w u v z
  rw [h1', h3, h2] at a1
  rw [h3', h2', h1'] at a2
  have b1 : ⟪c.m u w, c.m v z⟫ = -⟪c.m w u, c.m v z⟫ := by rw [anti c w u, inner_neg_left]
  have b2 : ⟪c.m v u, c.m w z⟫ = -⟪c.m u v, c.m w z⟫ := by rw [anti c u v, inner_neg_left]
  rw [skew c u (c.m v w) z, inner_neg_left, c.cyc (c.m u v) w z]
  linarith

theorem unit_of_norm {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

end Lib

section Parts

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem part2 (x : E) (hx : ‖x‖ = 1) :
    ∀ y : E, ⟪x, y⟫ = 0 → ⟪x, c.m x y⟫ = 0 ∧ c.m x (c.m x y) = -y := by
  intro y hy
  refine ⟨?_, d3 c x y (unit_of_norm hx) hy⟩
  rw [real_inner_comm]
  exact in_left c x y

theorem decomp (x : E) (hxx : ⟪x, x⟫ = 1) (u : E) :
    ∃ (a : ℝ) (u' : E), ⟪x, u'⟫ = 0 ∧ u = a • x + u' := by
  refine ⟨⟪x, u⟫, u - ⟪x, u⟫ • x, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, hxx, mul_one, sub_self]
  · rw [add_sub_cancel]

theorem part3 (x : E) (hx : ‖x‖ = 1) (F : E ≃ₗᵢ[ℝ] E) (hFx : F x = x) :
    Gtwo c F ↔ PlaneStructure c x F := by
  have hxx := unit_of_norm hx
  unfold Gtwo PlaneStructure
  constructor
  · intro hG
    refine ⟨fun v _ => ?_, fun u v w _ _ _ => ?_⟩
    · rw [hG x v, hFx]
    · rw [← hG u v, LinearIsometryEquiv.inner_map_map]
  · rintro ⟨P1, P2⟩
    have k2 : ∀ p : E, ⟪x, p⟫ = 0 → F (c.m p x) = c.m (F p) x := by
      intro p hp
      rw [anti c x p, map_neg, P1 p hp, ← anti c x (F p)]
    have kx : ∀ p q : E, ⟪x, p⟫ = 0 → ⟪x, q⟫ = 0 → ⟪c.m p q, x⟫ = -⟪p, c.m x q⟫ := by
      intro p q _ _
      rw [c.cyc, anti c x q, inner_neg_right]
    have hFperp : ∀ p : E, ⟪x, p⟫ = 0 → ⟪x, F p⟫ = 0 := by
      intro p hp
      rw [← hFx, LinearIsometryEquiv.inner_map_map]
      exact hp
    have k3 : ∀ p q : E, ⟪x, p⟫ = 0 → ⟪x, q⟫ = 0 → F (c.m p q) = c.m (F p) (F q) := by
      intro p q hp hq
      apply ext_inner_right ℝ
      intro z
      obtain ⟨t, w', hw', hw⟩ := decomp x hxx (F.symm z)
      have hz : z = t • x + F w' := by
        rw [← LinearIsometryEquiv.apply_symm_apply F z, hw, map_add, map_smul, hFx]
      have hxm : ⟪c.m (F p) (F q), x⟫ = ⟪c.m p q, x⟫ := by
        rw [kx (F p) (F q) (hFperp p hp) (hFperp q hq), ← P1 q hq,
          LinearIsometryEquiv.inner_map_map, kx p q hp hq]
      rw [hz, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        P2 p q w' hp hq hw', ← hFx, LinearIsometryEquiv.inner_map_map,
        LinearIsometryEquiv.inner_map_map, hFx, hxm]
    intro u v
    obtain ⟨a, u', hu', rfl⟩ := decomp x hxx u
    obtain ⟨b, v', hv', rfl⟩ := decomp x hxx v
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, c.alt, smul_zero,
      zero_add, hFx]
    rw [P1 v' hv', k2 u' hu', k3 u' v' hu' hv']

theorem gtwo_symm (G : E ≃ₗᵢ[ℝ] E) (hG : Gtwo c G) (a b : E) :
    G.symm (c.m a b) = c.m (G.symm a) (G.symm b) := by
  apply G.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hG (G.symm a) (G.symm b), LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem part4 (x : E) (hx : ‖x‖ = 1) :
    ∀ F G : E ≃ₗᵢ[ℝ] E, Gtwo c F → Gtwo c G →
      (F x = G x ↔ ∃ H : E ≃ₗᵢ[ℝ] E, H x = x ∧ PlaneStructure c x H ∧ H.trans G = F) := by
  intro F G hF hG
  constructor
  · intro hFG
    have hHx : (F.trans G.symm) x = x := by
      rw [LinearIsometryEquiv.trans_apply, hFG, LinearIsometryEquiv.symm_apply_apply]
    refine ⟨F.trans G.symm, hHx, ?_, ?_⟩
    · refine (part3 c x hx (F.trans G.symm) hHx).mp ?_
      unfold Gtwo
      intro u v
      simp only [LinearIsometryEquiv.trans_apply]
      rw [hF u v, gtwo_symm c G hG]
    · ext u
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨H, hHx, -, rfl⟩
    simp only [LinearIsometryEquiv.trans_apply, hHx]

end Parts

end D248G2

namespace D248G2

open OMA.S_mo_339935
open scoped RealInnerProductSpace

section Part1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem back {u v w : E} (h : c.m u v = w) : c.m v u = -w := by
  rw [anti c u v, h]

theorem d4r (u v w : E) : ⟪c.m u w, c.m v w⟫ = ⟪w, w⟫ * ⟪u, v⟫ - ⟪w, u⟫ * ⟪w, v⟫ := by
  rw [anti c w u, anti c w v, inner_neg_left, inner_neg_right, neg_neg, d4]

/-- The seven vectors attached to a triple. -/
def fam (x a b : E) : Fin 7 → E :=
  ![x, a, c.m x a, b, c.m x b, c.m a b, c.m (c.m x a) b]

def sgn : Fin 7 → Fin 7 → ℝ :=
  ![![0, 1, -1, 1, -1, -1, 1],
    ![-1, 0, 1, 1, 1, -1, -1],
    ![1, -1, 0, 1, -1, 1, -1],
    ![-1, -1, -1, 0, 1, 1, 1],
    ![1, -1, 1, -1, 0, -1, 1],
    ![1, 1, -1, -1, 1, 0, -1],
    ![-1, 1, 1, -1, -1, 1, 0]]

def idx : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 2, 1, 4, 3, 6, 5],
    ![2, 0, 0, 5, 6, 3, 4],
    ![1, 0, 0, 6, 5, 4, 3],
    ![4, 5, 6, 0, 0, 1, 2],
    ![3, 6, 5, 0, 0, 2, 1],
    ![6, 3, 4, 1, 2, 0, 0],
    ![5, 4, 3, 2, 1, 0, 0]]

theorem fam_orth (x a b : E) (hx : ⟪x, x⟫ = 1) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hxa : ⟪x, a⟫ = 0) (hxb : ⟪x, b⟫ = 0) (hab : ⟪a, b⟫ = 0) (hxab : ⟪c.m x a, b⟫ = 0) :
    ∀ i j, ⟪fam c x a b i, fam c x a b j⟫ = if i = j then 1 else 0 := by
  have hax : ⟪a, x⟫ = 0 := by rw [real_inner_comm]; exact hxa
  have hbx : ⟪b, x⟫ = 0 := by rw [real_inner_comm]; exact hxb
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hbxa : ⟪b, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact hxab
  have hmxa : c.m x (c.m x a) = -a := d3 c x a hx hxa
  have hmax : c.m a (c.m a x) = -x := d3 c a x ha hax
  -- norms
  have n2 : ⟪c.m x a, c.m x a⟫ = 1 := by rw [d4, hx, ha, hxa]; ring
  have n4 : ⟪c.m x b, c.m x b⟫ = 1 := by rw [d4, hx, hb, hxb]; ring
  have n5 : ⟪c.m a b, c.m a b⟫ = 1 := by rw [d4, ha, hb, hab]; ring
  have n6 : ⟪c.m (c.m x a) b, c.m (c.m x a) b⟫ = 1 := by rw [d4, n2, hb, hxab]; ring
  -- pairs (upper triangle)
  have o01 : ⟪x, a⟫ = 0 := hxa
  have o02 : ⟪x, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_left c x a
  have o03 : ⟪x, b⟫ = 0 := hxb
  have o04 : ⟪x, c.m x b⟫ = 0 := by rw [real_inner_comm]; exact in_left c x b
  have o05 : ⟪x, c.m a b⟫ = 0 := by
    rw [real_inner_comm, skew, anti c x a, inner_neg_right, real_inner_comm, hxab, neg_zero, neg_zero]
  have o06 : ⟪x, c.m (c.m x a) b⟫ = 0 := by
    rw [real_inner_comm, skew, anti c x (c.m x a), hmxa, neg_neg, hba, neg_zero]
  have o12 : ⟪a, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_right c x a
  have o13 : ⟪a, b⟫ = 0 := hab
  have o14 : ⟪a, c.m x b⟫ = 0 := by rw [real_inner_comm, skew, real_inner_comm, hxab, neg_zero]
  have o15 : ⟪a, c.m a b⟫ = 0 := by rw [real_inner_comm]; exact in_left c a b
  have o16 : ⟪a, c.m (c.m x a) b⟫ = 0 := by
    have h1 : c.m (c.m x a) a = -x := by
      rw [anti c a (c.m x a), anti c a x, map_neg, hmax, neg_neg]
    rw [real_inner_comm, skew, h1, inner_neg_right, neg_neg, hbx]
  have o23 : ⟪c.m x a, b⟫ = 0 := hxab
  have o24 : ⟪c.m x a, c.m x b⟫ = 0 := by rw [d4, hx, hab, hxa, hxb]; ring
  have o25 : ⟪c.m x a, c.m a b⟫ = 0 := by
    rw [anti c a x, inner_neg_left, d4, ha, hxb, hax, hab]; ring
  have o26 : ⟪c.m x a, c.m (c.m x a) b⟫ = 0 := by rw [real_inner_comm]; exact in_left c _ b
  have o34 : ⟪b, c.m x b⟫ = 0 := by rw [real_inner_comm]; exact in_right c x b
  have o35 : ⟪b, c.m a b⟫ = 0 := by rw [real_inner_comm]; exact in_right c a b
  have o36 : ⟪b, c.m (c.m x a) b⟫ = 0 := by rw [real_inner_comm]; exact in_right c _ b
  have o45 : ⟪c.m x b, c.m a b⟫ = 0 := by rw [d4r, hb, hxa, hbx, hba]; ring
  have o46 : ⟪c.m x b, c.m (c.m x a) b⟫ = 0 := by rw [d4r, hb, o02, hbx, hbxa]; ring
  have o56 : ⟪c.m a b, c.m (c.m x a) b⟫ = 0 := by rw [d4r, hb, o12, hba, hbxa]; ring
  have r := fun (u v : E) (h : ⟪u, v⟫ = 0) => (show ⟪v, u⟫ = 0 by rw [real_inner_comm]; exact h)
  have q := fun (u : E) (h : ⟪u, u⟫ = 1) => (show ‖u‖ ^ 2 = 1 by rw [← real_inner_self_eq_norm_sq]; exact h)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fam, hx, ha, hb, n2, n4, n5, n6, q _ hx, q _ ha, q _ hb, q _ n2, q _ n4, q _ n5, q _ n6, o01, o02, o03, o04, o05, o06, o12, o13, o14, o15, o16,
      o23, o24, o25, o26, o34, o35, o36, o45, o46, o56, r _ _ o01, r _ _ o02, r _ _ o03,
      r _ _ o04, r _ _ o05, r _ _ o06, r _ _ o12, r _ _ o13, r _ _ o14, r _ _ o15, r _ _ o16,
      r _ _ o23, r _ _ o24, r _ _ o25, r _ _ o26, r _ _ o34, r _ _ o35, r _ _ o36, r _ _ o45,
      r _ _ o46, r _ _ o56]

theorem fam_tbl (x a b : E) (hx : ⟪x, x⟫ = 1) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hxa : ⟪x, a⟫ = 0) (hxb : ⟪x, b⟫ = 0) (hab : ⟪a, b⟫ = 0) (hxab : ⟪c.m x a, b⟫ = 0) :
    ∀ i j, c.m (fam c x a b i) (fam c x a b j) = sgn i j • fam c x a b (idx i j) := by
  have horth := fam_orth c x a b hx ha hb hxa hxb hab hxab
  have ip : ∀ i j : Fin 7, i ≠ j → ⟪fam c x a b i, fam c x a b j⟫ = 0 := by
    intro i j hij
    rw [horth, if_neg hij]
  have hax : ⟪a, x⟫ = 0 := by rw [real_inner_comm]; exact hxa
  have hbx : ⟪b, x⟫ = 0 := by rw [real_inner_comm]; exact hxb
  have n2 : ⟪c.m x a, c.m x a⟫ = 1 := by rw [d4, hx, ha, hxa]; ring
  have i02 : ⟪x, c.m x a⟫ = 0 := ip 0 2 (by decide)
  have i12 : ⟪a, c.m x a⟫ = 0 := ip 1 2 (by decide)
  have i04 : ⟪x, c.m x b⟫ = 0 := ip 0 4 (by decide)
  have i14 : ⟪a, c.m x b⟫ = 0 := ip 1 4 (by decide)
  have i34 : ⟪b, c.m x b⟫ = 0 := ip 3 4 (by decide)
  have i24 : ⟪c.m x a, c.m x b⟫ = 0 := ip 2 4 (by decide)
  have i25 : ⟪c.m x a, c.m a b⟫ = 0 := ip 2 5 (by decide)
  have i35 : ⟪b, c.m a b⟫ = 0 := ip 3 5 (by decide)
  have i42 : ⟪c.m x b, c.m x a⟫ = 0 := ip 4 2 (by decide)
  have i43 : ⟪c.m x b, b⟫ = 0 := ip 4 3 (by decide)
  have i41 : ⟪c.m x b, a⟫ = 0 := ip 4 1 (by decide)
  have i52 : ⟪c.m a b, c.m x a⟫ = 0 := ip 5 2 (by decide)
  have i53 : ⟪c.m a b, b⟫ = 0 := ip 5 3 (by decide)
  have i21 : ⟪c.m x a, a⟫ = 0 := ip 2 1 (by decide)
  have i20 : ⟪c.m x a, x⟫ = 0 := ip 2 0 (by decide)
  have hmxa : c.m x (c.m x a) = -a := d3 c x a hx hxa
  have hmxb : c.m x (c.m x b) = -b := d3 c x b hx hxb
  have hmax : c.m a (c.m a x) = -x := d3 c a x ha hax
  have hmab : c.m a (c.m a b) = -b := d3 c a b ha hab
  have hbbx : c.m b (c.m b x) = -x := d3 c b x hb hbx
  have hbba : c.m b (c.m b a) = -a := d3 c b a hb (by rw [real_inner_comm]; exact hab)
  have hbbxa : c.m b (c.m b (c.m x a)) = -c.m x a := d3 c b _ hb (by rw [real_inner_comm]; exact hxab)
  -- forward products
  have f02 := hmxa
  have f04 := hmxb
  have f05 : c.m x (c.m a b) = -c.m (c.m x a) b := flip3 c x a b hxa hxb hab
  have f06 : c.m x (c.m (c.m x a) b) = c.m a b := by
    rw [flip3 c x (c.m x a) b i02 hxb hxab, hmxa, map_neg, LinearMap.neg_apply, neg_neg]
  have f12 : c.m a (c.m x a) = x := by
    rw [anti c a x, map_neg, hmax, neg_neg]
  have f14 : c.m a (c.m x b) = c.m (c.m x a) b := by
    rw [flip3 c a x b hax hab hxb, anti c x a, map_neg, LinearMap.neg_apply, neg_neg]
  have f15 := hmab
  have f16 : c.m a (c.m (c.m x a) b) = -c.m x b := by
    rw [flip3 c a (c.m x a) b i12 hab hxab, f12]
  have f24 : c.m (c.m x a) (c.m x b) = -c.m a b := by
    rw [flip3 c (c.m x a) x b i20 hxab hxb, anti c x (c.m x a), hmxa, neg_neg]
  have f25 : c.m (c.m x a) (c.m a b) = c.m x b := by
    rw [flip3 c (c.m x a) a b i21 hxab hab, anti c a (c.m x a), f12, map_neg,
      LinearMap.neg_apply, neg_neg]
  have f26 : c.m (c.m x a) (c.m (c.m x a) b) = -b := d3 c _ b n2 hxab
  have f34 : c.m b (c.m x b) = x := by rw [anti c b x, map_neg, hbbx, neg_neg]
  have f35 : c.m b (c.m a b) = a := by rw [anti c b a, map_neg, hbba, neg_neg]
  have f36 : c.m b (c.m (c.m x a) b) = c.m x a := by
    rw [anti c b (c.m x a), map_neg, hbbxa, neg_neg]
  have f45 : c.m (c.m x b) (c.m a b) = -c.m x a := by
    rw [flip3 c (c.m x b) a b i41 i43 hab, anti c a (c.m x b), f14, map_neg, LinearMap.neg_apply,
      neg_neg, anti c b (c.m (c.m x a) b), f36]
  have f46 : c.m (c.m x b) (c.m (c.m x a) b) = a := by
    rw [flip3 c (c.m x b) (c.m x a) b i42 i43 hxab, anti c (c.m x a) (c.m x b), f24, neg_neg,
      anti c b (c.m a b), f35, neg_neg]
  have f56 : c.m (c.m a b) (c.m (c.m x a) b) = -x := by
    rw [flip3 c (c.m a b) (c.m x a) b i52 i53 hxab, anti c (c.m x a) (c.m a b), f25, map_neg,
      LinearMap.neg_apply, neg_neg, anti c b (c.m x b), f34]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [fam, sgn, idx, c.alt, anti c x a, anti c x b, anti c a b, anti c (c.m x a) b, f02, f04, f05, f06, f12, f14, f15, f16, f24, f25, f26, f34, f35,
      f36, f45, f46, f56, back c f02, back c f04, back c f05, back c f06, back c f12, back c f14,
      back c f15, back c f16, back c f24, back c f25, back c f26, back c f34, back c f35,
      back c f36, back c f45, back c f46, back c f56]

end Part1

end D248G2

namespace D248G2

open OMA.S_mo_339935
open scoped RealInnerProductSpace

section Part1b

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem coeff {k : ℕ} (f : Fin k → E) (horth : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0)
    (g : Fin k → ℝ) (j : Fin k) : ⟪f j, ∑ i, g i • f i⟫ = g j := by
  rw [inner_sum]
  simp [real_inner_smul_right, horth]

theorem expand (h7 : Module.finrank ℝ E = 7) (f : Fin 7 → E)
    (horth : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0) (u : E) :
    u = ∑ i, ⟪f i, u⟫ • f i := by
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := coeff f horth g i
    rw [hg, inner_zero_right] at h
    exact h.symm
  have htop : Submodule.span ℝ (Set.range f) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, h7]
  have hu : u ∈ Submodule.span ℝ (Set.range f) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hc : ∀ i, g i = ⟪f i, u⟫ := by
    intro i
    rw [← hg, coeff f horth g i]
  calc u = ∑ i, g i • f i := hg.symm
    _ = ∑ i, ⟪f i, u⟫ • f i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hc i]

theorem exists_unit_perp (h7 : Module.finrank ℝ E = 7) {k : ℕ} (hk : k ≤ 3) (v : Fin k → E)
    (horth : ∀ i j, ⟪v i, v j⟫ = if i = j then 1 else 0) :
    ∃ b : E, ⟪b, b⟫ = 1 ∧ ∀ i, ⟪v i, b⟫ = 0 := by
  have hspan : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    have h1 := finrank_range_le_card (R := ℝ) v
    unfold Set.finrank at h1
    rw [htop, finrank_top, h7, Fintype.card_fin] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ (Set.range v) := by
    by_contra hall
    push_neg at hall
    exact hspan (Submodule.eq_top_iff'.mpr hall)
  have hperp : ∀ j, ⟪v j, w - ∑ i, ⟪v i, w⟫ • v i⟫ = 0 := by
    intro j
    rw [inner_sub_right, coeff v horth, sub_self]
  have hr0 : w - ∑ i, ⟪v i, w⟫ • v i ≠ 0 := by
    intro h0
    apply hw
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  refine ⟨‖w - ∑ i, ⟪v i, w⟫ • v i‖⁻¹ • (w - ∑ i, ⟪v i, w⟫ • v i), ?_, fun j => ?_⟩
  · have hn : ‖w - ∑ i, ⟪v i, w⟫ • v i‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [real_inner_smul_right, hperp j, mul_zero]

/-- The transfer map between two orthonormal 7-frames. -/
def tr (e e' : Fin 7 → E) : E →ₗ[ℝ] E where
  toFun := fun u => ∑ i, ⟪e i, u⟫ • e' i
  map_add' := fun u v => by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' := fun r u => by
    simp only [real_inner_smul_right, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem tr_apply (e e' : Fin 7 → E) (u : E) : tr e e' u = ∑ i, ⟪e i, u⟫ • e' i := rfl

theorem tr_basis (e e' : Fin 7 → E) (horth : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
    (k : Fin 7) : tr e e' (e k) = e' k := by
  rw [tr_apply]
  simp [horth]

theorem tr_inner (h7 : Module.finrank ℝ E = 7) (e e' : Fin 7 → E)
    (horth : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
    (horth' : ∀ i j, ⟪e' i, e' j⟫ = if i = j then 1 else 0) (u v : E) :
    ⟪tr e e' u, tr e e' v⟫ = ⟪u, v⟫ := by
  have h1 : ⟪tr e e' u, tr e e' v⟫ = ∑ i, ⟪e i, u⟫ * ⟪e i, v⟫ := by
    rw [tr_apply, tr_apply, sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left, coeff e' horth' (fun j => ⟪e j, v⟫) i]
  have h2 : ⟪u, v⟫ = ∑ i, ⟪e i, u⟫ * ⟪e i, v⟫ := by
    conv_lhs => rw [expand h7 e horth u]
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left]
  rw [h1, h2]

theorem tr_surj (h7 : Module.finrank ℝ E = 7) (e e' : Fin 7 → E)
    (horth : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0)
    (horth' : ∀ i j, ⟪e' i, e' j⟫ = if i = j then 1 else 0) :
    Function.Surjective (tr e e') := by
  intro z
  refine ⟨∑ j, ⟪e' j, z⟫ • e j, ?_⟩
  rw [tr_apply]
  have h : ∀ i, ⟪e i, ∑ j, ⟪e' j, z⟫ • e j⟫ = ⟪e' i, z⟫ := fun i =>
    coeff e horth (fun j => ⟪e' j, z⟫) i
  simp only [h]
  exact (expand h7 e' horth' z).symm

end Part1b

section Part1c

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (c : Cross E)

theorem triple_of (h7 : Module.finrank ℝ E = 7) (x : E) (hx : ⟪x, x⟫ = 1) :
    ∃ a b : E, ⟪a, a⟫ = 1 ∧ ⟪b, b⟫ = 1 ∧ ⟪x, a⟫ = 0 ∧ ⟪x, b⟫ = 0 ∧ ⟪a, b⟫ = 0 ∧
      ⟪c.m x a, b⟫ = 0 := by
  obtain ⟨a, ha, hxa⟩ := exists_unit_perp h7 (k := 1) (by norm_num) ![x] (by
    intro i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, if_pos rfl]
    exact hx)
  have hxa' : ⟪x, a⟫ = 0 := hxa 0
  have hax : ⟪a, x⟫ = 0 := by rw [real_inner_comm]; exact hxa'
  have n2 : ⟪c.m x a, c.m x a⟫ = 1 := by rw [d4, hx, ha, hxa']; ring
  have o02 : ⟪x, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_left c x a
  have o12 : ⟪a, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_right c x a
  have r := fun (u v : E) (h : ⟪u, v⟫ = 0) => (show ⟪v, u⟫ = 0 by rw [real_inner_comm]; exact h)
  have q := fun (u : E) (h : ⟪u, u⟫ = 1) => (show ‖u‖ ^ 2 = 1 by rw [← real_inner_self_eq_norm_sq]; exact h)
  obtain ⟨b, hb, hperp⟩ := exists_unit_perp h7 (k := 3) le_rfl ![x, a, c.m x a] (by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hx, ha, n2, q _ hx, q _ ha, q _ n2, hxa', o02, o12, r _ _ hxa', r _ _ o02, r _ _ o12])
  refine ⟨a, b, ha, hb, hxa', hperp 0, hperp 1, hperp 2⟩

theorem part1 (h7 : Module.finrank ℝ E = 7) (x : E) (hx : ‖x‖ = 1) :
    ∀ y : E, ‖y‖ = 1 → ∃ F : E ≃ₗᵢ[ℝ] E, Gtwo c F ∧ F x = y := by
  intro y hy
  have hxx := unit_of_norm hx
  have hyy := unit_of_norm hy
  obtain ⟨a, b, ha, hb, hxa, hxb, hab, hxab⟩ := triple_of c h7 x hxx
  obtain ⟨a', b', ha', hb', hya', hyb', hab', hyab'⟩ := triple_of c h7 y hyy
  have ho := fam_orth c x a b hxx ha hb hxa hxb hab hxab
  have ho' := fam_orth c y a' b' hyy ha' hb' hya' hyb' hab' hyab'
  have ht := fam_tbl c x a b hxx ha hb hxa hxb hab hxab
  have ht' := fam_tbl c y a' b' hyy ha' hb' hya' hyb' hab' hyab'
  set e := fam c x a b with he
  set e' := fam c y a' b' with he'
  let L := (tr e e').isometryOfInner (tr_inner h7 e e' ho ho')
  let F := LinearIsometryEquiv.ofSurjective L (tr_surj h7 e e' ho ho')
  have hF : ∀ u, F u = tr e e' u := fun u => rfl
  have hpair : ∀ i j, tr e e' (c.m (e i) (e j)) = c.m (tr e e' (e i)) (tr e e' (e j)) := by
    intro i j
    rw [ht i j, map_smul, tr_basis e e' ho, tr_basis e e' ho, tr_basis e e' ho, ht' i j]
  refine ⟨F, ?_, ?_⟩
  · unfold Gtwo
    intro u v
    rw [hF, hF, hF, expand h7 e ho u, expand h7 e ho v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hpair]
  · rw [hF]
    have h0 : tr e e' (e 0) = e' 0 := tr_basis e e' ho 0
    first | exact h0 | simpa [he, he', fam] using h0

end Part1c

end D248G2

theorem OMA.solution : type_of% @OMA.S_mo_339935.main := by
  intro E _ _ _ h7 c x hx
  exact ⟨D248G2.part1 c h7 x hx, D248G2.part2 c x hx, fun F hFx => D248G2.part3 c x hx F hFx,
    D248G2.part4 c x hx⟩
