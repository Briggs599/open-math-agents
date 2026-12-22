import OMAStatements.S_mo_339935
import Mathlib

/-!
Own proof. The imaginary octonions carry a vector cross product. A unit vector `x`, a unit vector
`a` orthogonal to `x` and a unit vector `b` orthogonal to `x`, `a` and `x a` generate an
orthonormal basis of seven vectors with a fixed multiplication table, so any two such triples are
exchanged by an automorphism. That gives transitivity on frames of length one and two.
Isotropy group of `(i, 0)`: write an octonion as `(c, u)` with `c` complex and `u` in `ℂ³`; then
`(a, u) (b, v) = (a b - h(u, v), a v + conj b u + conj (u × v))` with the hermitian form `h` and
the cross product, and an automorphism fixing `(i, 0)` is a unitary matrix with determinant one.
Isotropy group of the pair `(i, 0)`, `(j, 0)`: the maps `(a, b) ↦ (a, q b)` for unit quaternions.
-/

namespace OMA.mo_339935_proof

open scoped RealInnerProductSpace

noncomputable section

section Cross

variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A vector cross product. -/
structure Cross where
  m : V →ₗ[ℝ] V →ₗ[ℝ] V
  alt : ∀ x, m x x = 0
  cyc : ∀ x y z, ⟪m x y, z⟫ = ⟪x, m y z⟫
  gram : ∀ x y, ⟪m x y, m x y⟫ = ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2

end Cross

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


theorem move (h7 : Module.finrank ℝ E = 7) (x a b y a' b' : E)
    (hx : ⟪x, x⟫ = 1) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hxa : ⟪x, a⟫ = 0) (hxb : ⟪x, b⟫ = 0) (hab : ⟪a, b⟫ = 0) (hxab : ⟪c.m x a, b⟫ = 0)
    (hy : ⟪y, y⟫ = 1) (ha' : ⟪a', a'⟫ = 1) (hb' : ⟪b', b'⟫ = 1)
    (hya' : ⟪y, a'⟫ = 0) (hyb' : ⟪y, b'⟫ = 0) (hab' : ⟪a', b'⟫ = 0) (hyab' : ⟪c.m y a', b'⟫ = 0) :
    ∃ F : E ≃ₗᵢ[ℝ] E, (∀ u v, F (c.m u v) = c.m (F u) (F v)) ∧ F x = y ∧ F a = a' := by
  have ho := fam_orth c x a b hx ha hb hxa hxb hab hxab
  have ho' := fam_orth c y a' b' hy ha' hb' hya' hyb' hab' hyab'
  have ht := fam_tbl c x a b hx ha hb hxa hxb hab hxab
  have ht' := fam_tbl c y a' b' hy ha' hb' hya' hyb' hab' hyab'
  have h0 : tr (fam c x a b) (fam c y a' b') x = y := tr_basis _ (fam c y a' b') ho 0
  have h1 : tr (fam c x a b) (fam c y a' b') a = a' := tr_basis _ (fam c y a' b') ho 1
  set e := fam c x a b with he
  set e' := fam c y a' b' with he'
  let L := (tr e e').isometryOfInner (tr_inner h7 e e' ho ho')
  let F := LinearIsometryEquiv.ofSurjective L (tr_surj h7 e e' ho ho')
  have hF : ∀ u, F u = tr e e' u := fun u => rfl
  have hpair : ∀ i j, tr e e' (c.m (e i) (e j)) = c.m (tr e e' (e i)) (tr e e' (e j)) := by
    intro i j
    rw [ht i j, map_smul, tr_basis e e' ho, tr_basis e e' ho, tr_basis e e' ho, ht' i j]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro u v
    rw [hF, hF, hF, expand h7 e ho u, expand h7 e ho v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hpair]
  · rw [hF]; exact h0
  · rw [hF]; exact h1

theorem third (h7 : Module.finrank ℝ E = 7) (x a : E) (hx : ⟪x, x⟫ = 1) (ha : ⟪a, a⟫ = 1)
    (hxa : ⟪x, a⟫ = 0) :
    ∃ b : E, ⟪b, b⟫ = 1 ∧ ⟪x, b⟫ = 0 ∧ ⟪a, b⟫ = 0 ∧ ⟪c.m x a, b⟫ = 0 := by
  have n2 : ⟪c.m x a, c.m x a⟫ = 1 := by rw [d4, hx, ha, hxa]; ring
  have o02 : ⟪x, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_left c x a
  have o12 : ⟪a, c.m x a⟫ = 0 := by rw [real_inner_comm]; exact in_right c x a
  have r := fun (u v : E) (h : ⟪u, v⟫ = 0) => (show ⟪v, u⟫ = 0 by rw [real_inner_comm]; exact h)
  have q := fun (u : E) (h : ⟪u, u⟫ = 1) => (show ‖u‖ ^ 2 = 1 by
    rw [← real_inner_self_eq_norm_sq]; exact h)
  obtain ⟨b, hb, hperp⟩ := exists_unit_perp h7 (k := 3) le_rfl ![x, a, c.m x a] (by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hx, ha, n2, q _ hx, q _ ha, q _ n2, hxa, o02, o12, r _ _ hxa, r _ _ o02, r _ _ o12])
  exact ⟨b, hb, hperp 0, hperp 1, hperp 2⟩

end Part1c

open OMA.S_mo_339935 Quaternion

section Bridge

/-- The seven imaginary coordinates. -/
abbrev E7 : Type := EuclideanSpace ℝ (Fin 7)

theorem inner7 (u v : E7) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 +
    u 5 * v 5 + u 6 * v 6 := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Real part and imaginary coordinates to octonion. -/
def lift (r : ℝ) (u : E7) : Oct := (⟨r, u 0, u 1, u 2⟩, ⟨u 3, u 4, u 5, u 6⟩)

/-- Imaginary coordinates of an octonion. -/
def im (x : Oct) : E7 :=
  WithLp.toLp 2 ![x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK]

theorem im0 (x : Oct) : im x 0 = x.1.imI := rfl
theorem im1 (x : Oct) : im x 1 = x.1.imJ := rfl
theorem im2 (x : Oct) : im x 2 = x.1.imK := rfl
theorem im3 (x : Oct) : im x 3 = x.2.re := rfl
theorem im4 (x : Oct) : im x 4 = x.2.imI := rfl
theorem im5 (x : Oct) : im x 5 = x.2.imJ := rfl
theorem im6 (x : Oct) : im x 6 = x.2.imK := rfl

theorem oct_ext {x y : Oct} (h0 : x.1.re = y.1.re) (h1 : x.1.imI = y.1.imI)
    (h2 : x.1.imJ = y.1.imJ) (h3 : x.1.imK = y.1.imK) (h4 : x.2.re = y.2.re)
    (h5 : x.2.imI = y.2.imI) (h6 : x.2.imJ = y.2.imJ) (h7 : x.2.imK = y.2.imK) : x = y :=
  Prod.ext (QuaternionAlgebra.ext h0 h1 h2 h3) (QuaternionAlgebra.ext h4 h5 h6 h7)

theorem e7_ext {u v : E7} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3)
    (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem lift_im (x : Oct) : lift x.1.re (im x) = x := rfl

theorem im_lift (r : ℝ) (u : E7) : im (lift r u) = u :=
  e7_ext rfl rfl rfl rfl rfl rfl rfl

theorem om1 (x y : Oct) : (octMul x y).1.re = x.1.re * y.1.re - x.1.imI * y.1.imI -
    x.1.imJ * y.1.imJ - x.1.imK * y.1.imK - (y.2.re * x.2.re + y.2.imI * x.2.imI +
      y.2.imJ * x.2.imJ + y.2.imK * x.2.imK) := by
  simp [octMul]
theorem om2 (x y : Oct) : (octMul x y).1.imI = x.1.re * y.1.imI + x.1.imI * y.1.re +
    x.1.imJ * y.1.imK - x.1.imK * y.1.imJ - (y.2.re * x.2.imI - y.2.imI * x.2.re -
      y.2.imJ * x.2.imK + y.2.imK * x.2.imJ) := by
  simp [octMul]; ring
theorem om3 (x y : Oct) : (octMul x y).1.imJ = x.1.re * y.1.imJ - x.1.imI * y.1.imK +
    x.1.imJ * y.1.re + x.1.imK * y.1.imI - (y.2.re * x.2.imJ + y.2.imI * x.2.imK -
      y.2.imJ * x.2.re - y.2.imK * x.2.imI) := by
  simp [octMul]; ring
theorem om4 (x y : Oct) : (octMul x y).1.imK = x.1.re * y.1.imK + x.1.imI * y.1.imJ -
    x.1.imJ * y.1.imI + x.1.imK * y.1.re - (y.2.re * x.2.imK - y.2.imI * x.2.imJ +
      y.2.imJ * x.2.imI - y.2.imK * x.2.re) := by
  simp [octMul]; ring
theorem om5 (x y : Oct) : (octMul x y).2.re = y.2.re * x.1.re - y.2.imI * x.1.imI -
    y.2.imJ * x.1.imJ - y.2.imK * x.1.imK + (x.2.re * y.1.re + x.2.imI * y.1.imI +
      x.2.imJ * y.1.imJ + x.2.imK * y.1.imK) := by
  simp [octMul]
theorem om6 (x y : Oct) : (octMul x y).2.imI = y.2.re * x.1.imI + y.2.imI * x.1.re +
    y.2.imJ * x.1.imK - y.2.imK * x.1.imJ + (-(x.2.re * y.1.imI) + x.2.imI * y.1.re -
      x.2.imJ * y.1.imK + x.2.imK * y.1.imJ) := by
  simp [octMul]; ring
theorem om7 (x y : Oct) : (octMul x y).2.imJ = y.2.re * x.1.imJ - y.2.imI * x.1.imK +
    y.2.imJ * x.1.re + y.2.imK * x.1.imI + (-(x.2.re * y.1.imJ) + x.2.imI * y.1.imK +
      x.2.imJ * y.1.re - x.2.imK * y.1.imI) := by
  simp [octMul]; ring
theorem om8 (x y : Oct) : (octMul x y).2.imK = y.2.re * x.1.imK + y.2.imI * x.1.imJ -
    y.2.imJ * x.1.imI + y.2.imK * x.1.re + (-(x.2.re * y.1.imK) - x.2.imI * y.1.imJ +
      x.2.imJ * y.1.imI + x.2.imK * y.1.re) := by
  simp [octMul]; ring

theorem normMul (x y : Oct) : dot (octMul x y) (octMul x y) = dot x x * dot y y := by
  unfold dot
  rw [om1, om2, om3, om4, om5, om6, om7, om8]
  ring

theorem im_add (x y : Oct) : im (x + y) = im x + im y :=
  e7_ext rfl rfl rfl rfl rfl rfl rfl

theorem im_smul (r : ℝ) (x : Oct) : im (r • x) = r • im x := by
  apply e7_ext <;> simp [im0, im1, im2, im3, im4, im5, im6]

theorem lift_add (r s : ℝ) (u v : E7) : lift (r + s) (u + v) = lift r u + lift s v :=
  oct_ext rfl rfl rfl rfl rfl rfl rfl rfl

theorem lift_smul (t r : ℝ) (u : E7) : lift (t * r) (t • u) = t • lift r u := by
  exact oct_ext rfl rfl rfl rfl rfl rfl rfl rfl

theorem octMul_add (x y z : Oct) : octMul x (y + z) = octMul x y + octMul x z := by
  apply oct_ext <;> simp only [Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem add_octMul (x y z : Oct) : octMul (x + y) z = octMul x z + octMul y z := by
  apply oct_ext <;> simp only [Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem octMul_smul (r : ℝ) (x y : Oct) : octMul x (r • y) = r • octMul x y := by
  apply oct_ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul,
    om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem smul_octMul (r : ℝ) (x y : Oct) : octMul (r • x) y = r • octMul x y := by
  apply oct_ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul,
    Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul,
    om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem lift0_add (u v : E7) : lift 0 (u + v) = lift 0 u + lift 0 v := by
  rw [← lift_add, add_zero]

theorem lift0_smul (r : ℝ) (u : E7) : lift 0 (r • u) = r • lift 0 u := by
  rw [← lift_smul, mul_zero]

/-- The cross product of imaginary octonions. -/
def cr : Cross E7 where
  m := LinearMap.mk₂ ℝ (fun u v => im (octMul (lift 0 u) (lift 0 v)))
    (fun u v w => by rw [lift0_add, add_octMul, im_add])
    (fun r u v => by rw [lift0_smul, smul_octMul, im_smul])
    (fun u v w => by rw [lift0_add, octMul_add, im_add])
    (fun r u v => by rw [lift0_smul, octMul_smul, im_smul])
  alt u := by
    show im (octMul (lift 0 u) (lift 0 u)) = 0
    apply e7_ext <;> simp only [im0, im1, im2, im3, im4, im5, im6, om2, om3, om4, om5, om6, om7,
      om8, lift, PiLp.zero_apply] <;> ring
  cyc u v w := by
    show ⟪im (octMul (lift 0 u) (lift 0 v)), w⟫ = ⟪u, im (octMul (lift 0 v) (lift 0 w))⟫
    rw [inner7, inner7]
    simp only [im0, im1, im2, im3, im4, im5, im6, om2, om3, om4, om5, om6, om7, om8, lift]
    ring
  gram u v := by
    show ⟪im (octMul (lift 0 u) (lift 0 v)), im (octMul (lift 0 u) (lift 0 v))⟫ = _
    rw [inner7, inner7, inner7, inner7]
    simp only [im0, im1, im2, im3, im4, im5, im6, om2, om3, om4, om5, om6, om7, om8, lift]
    ring

theorem cr_m (u v : E7) : cr.m u v = im (octMul (lift 0 u) (lift 0 v)) := rfl

/-- The product in terms of real parts, inner product and cross product. -/
theorem octMul_eq (x y : Oct) : octMul x y =
    lift (x.1.re * y.1.re - ⟪im x, im y⟫)
      (x.1.re • im y + y.1.re • im x + cr.m (im x) (im y)) := by
  apply oct_ext <;> rw [cr_m] <;> simp only [inner7, lift, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, im0, im1, im2, im3, im4, im5, im6, om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem finrank7 : Module.finrank ℝ E7 = 7 := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- Extension of an isometry of the imaginary part to the octonions. -/
def ext8 (F : E7 ≃ₗᵢ[ℝ] E7) : Oct ≃ₗ[ℝ] Oct where
  toFun x := lift x.1.re (F (im x))
  map_add' x y := by
    show lift (x.1.re + y.1.re) (F (im (x + y))) = _
    rw [im_add, map_add, lift_add]
  map_smul' r x := by
    show lift (r * x.1.re) (F (im (r • x))) = _
    rw [im_smul, map_smul, lift_smul]
    rfl
  invFun x := lift x.1.re (F.symm (im x))
  left_inv x := by
    show lift x.1.re (F.symm (im (lift x.1.re (F (im x))))) = x
    rw [im_lift, F.symm_apply_apply, lift_im]
  right_inv x := by
    show lift x.1.re (F (im (lift x.1.re (F.symm (im x))))) = x
    rw [im_lift, F.apply_symm_apply, lift_im]

theorem ext8_apply (F : E7 ≃ₗᵢ[ℝ] E7) (x : Oct) : ext8 F x = lift x.1.re (F (im x)) := rfl

theorem ext8_mem (F : E7 ≃ₗᵢ[ℝ] E7) (hF : ∀ u v, F (cr.m u v) = cr.m (F u) (F v)) :
    ext8 F ∈ G₂ := by
  intro x y
  have hr : ∀ z : Oct, (ext8 F z).1.re = z.1.re := fun z => rfl
  have hi : ∀ z : Oct, im (ext8 F z) = F (im z) := fun z => im_lift _ _
  rw [octMul_eq (ext8 F x) (ext8 F y), hr, hr, hi, hi, F.inner_map_map, octMul_eq x y, ext8_apply,
    im_lift]
  show lift (x.1.re * y.1.re - ⟪im x, im y⟫) _ = _
  rw [map_add, map_add, map_smul, map_smul, hF]

theorem dot_im (x y : Oct) (hx : x.1.re = 0) : dot x y = ⟪im x, im y⟫ := by
  rw [inner7]
  simp only [im0, im1, im2, im3, im4, im5, im6, dot, hx]
  ring

theorem ext8_im (F : E7 ≃ₗᵢ[ℝ] E7) (x y : Oct) (hx : x.1.re = 0) (hy : y.1.re = 0)
    (h : F (im x) = im y) : ext8 F x = y := by
  rw [ext8_apply, h, hx, ← hy, lift_im]

theorem trans2 (p q : Oct × Oct) (hp : p ∈ V₂) (hq : q ∈ V₂) :
    ∃ F ∈ G₂, F p.1 = q.1 ∧ F p.2 = q.2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hp
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩ := hq
  rw [dot_im _ _ h1] at h2 h5
  rw [dot_im _ _ h3] at h4
  rw [dot_im _ _ k1] at k2 k5
  rw [dot_im _ _ k3] at k4
  obtain ⟨b, b1, b2, b3, b4⟩ := third cr finrank7 _ _ h2 h4 h5
  obtain ⟨d, d1, d2, d3, d4⟩ := third cr finrank7 _ _ k2 k4 k5
  obtain ⟨F, hF, e1, e2⟩ := move cr finrank7 _ _ b _ _ d h2 h4 b1 h5 b2 b3 b4 k2 k4 d1 k5 d2 d3 d4
  exact ⟨ext8 F, ext8_mem F hF, ext8_im F _ _ h1 k1 e1, ext8_im F _ _ h3 k3 e2⟩

theorem complete2 (x : Oct) (hx : x ∈ V₁) : ∃ y, (x, y) ∈ V₂ := by
  obtain ⟨h1, h2⟩ := hx
  have h2' := h2
  rw [dot_im _ _ h1] at h2'
  obtain ⟨a, b, ha, -, hxa, -⟩ := triple_of cr finrank7 _ h2'
  refine ⟨lift 0 a, ⟨h1, h2⟩, ⟨rfl, ?_⟩, ?_⟩
  · show dot (lift 0 a) (lift 0 a) = 1
    rw [dot_im _ _ rfl, im_lift]
    exact ha
  · show dot x (lift 0 a) = 0
    rw [dot_im _ _ h1, im_lift]
    exact hxa

end Bridge

section Invariance

/-- The unit of the octonions. -/
def e0 : Oct := (1, 0)

theorem e0_mul (x : Oct) : octMul e0 x = x := by simp [octMul, e0]

theorem mul_e0 (x : Oct) : octMul x e0 = x := by simp [octMul, e0]

theorem map_e0 {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) : F e0 = e0 := by
  have h := hF e0 (F.symm e0)
  rw [e0_mul, F.apply_symm_apply, mul_e0] at h
  exact h.symm

theorem sq_eq (y : Oct) : octMul y y = (2 * y.1.re) • y - dot y y • e0 := by
  apply oct_ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul,
    e0, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, dot,
    om1, om2, om3, om4, om5, om6, om7, om8] <;> ring

theorem pres {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) (x : Oct) (hx : x.1.re = 0) :
    (F x).1.re = 0 ∧ dot (F x) (F x) = dot x x := by
  have h1 : octMul (F x) (F x) = -(dot x x) • e0 := by
    rw [← hF x x, sq_eq x, hx, mul_zero, zero_smul, zero_sub, map_neg, map_smul, map_e0 hF,
      neg_smul]
  rw [sq_eq (F x)] at h1
  have h2 : (2 * (F x).1.re) • F x = (dot (F x) (F x) - dot x x) • e0 := by
    rw [sub_smul]
    have h3 := congrArg (fun z => z + dot (F x) (F x) • e0) h1
    simp only [sub_add_cancel] at h3
    rw [h3, neg_smul]
    abel
  have hre : (F x).1.re = 0 := by
    by_contra hne
    have h4 : F ((2 * (F x).1.re) • x) = F ((dot (F x) (F x) - dot x x) • e0) := by
      rw [map_smul, map_smul, map_e0 hF, h2]
    have h5 := F.injective h4
    have h6 : (2 * (F x).1.re) * x.1.re = (dot (F x) (F x) - dot x x) * 1 :=
      congrArg (fun z : Oct => z.1.re) h5
    rw [hx, mul_zero, mul_one] at h6
    rw [← h6, zero_smul] at h2
    rcases smul_eq_zero.1 h2 with h7 | h7
    · exact hne (by linarith)
    · exact hne (by rw [h7]; rfl)
  refine ⟨hre, ?_⟩
  rw [hre, mul_zero, zero_smul] at h2
  have h6 : (0 : ℝ) = (dot (F x) (F x) - dot x x) * 1 := congrArg (fun z : Oct => z.1.re) h2
  linarith

theorem dot_add (x y : Oct) : dot (x + y) (x + y) = dot x x + 2 * dot x y + dot y y := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add]
  ring

theorem pres2 {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) (x y : Oct) (hx : x.1.re = 0) (hy : y.1.re = 0) :
    dot (F x) (F y) = dot x y := by
  have hxy : (x + y).1.re = 0 := by
    show x.1.re + y.1.re = 0
    rw [hx, hy, add_zero]
  have h1 := (pres hF _ hxy).2
  rw [map_add, dot_add, dot_add, (pres hF x hx).2, (pres hF y hy).2] at h1
  linarith

theorem map_V₁ {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) {x : Oct} (hx : x ∈ V₁) : F x ∈ V₁ :=
  ⟨(pres hF x hx.1).1, by rw [(pres hF x hx.1).2]; exact hx.2⟩

theorem map_V₂ {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) {p : Oct × Oct} (hp : p ∈ V₂) :
    (F p.1, F p.2) ∈ V₂ :=
  ⟨map_V₁ hF hp.1, map_V₁ hF hp.2.1, by
    show dot (F p.1) (F p.2) = 0
    rw [pres2 hF _ _ hp.1.1 hp.2.1.1]; exact hp.2.2⟩

theorem orbit1 (x : Oct) (hx : x ∈ V₁) : MulAction.orbit G₂ x = V₁ := by
  ext y
  constructor
  · rintro ⟨F, rfl⟩
    exact map_V₁ F.2 hx
  · intro hy
    obtain ⟨a, ha⟩ := complete2 x hx
    obtain ⟨b, hb⟩ := complete2 y hy
    obtain ⟨F, hF, h1, -⟩ := trans2 _ _ ha hb
    exact ⟨⟨F, hF⟩, h1⟩

theorem orbit2 (p : Oct × Oct) (hp : p ∈ V₂) : MulAction.orbit G₂ p = V₂ := by
  ext q
  constructor
  · rintro ⟨F, rfl⟩
    exact map_V₂ F.2 hp
  · intro hq
    obtain ⟨F, hF, h1, h2⟩ := trans2 _ _ hp hq
    exact ⟨⟨F, hF⟩, Prod.ext h1 h2⟩

theorem orbit3 (p : Oct × Oct × Oct) (hp : p ∈ V₃) : MulAction.orbit G₂ p ⊆ V₃ := by
  rintro _ ⟨F, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨map_V₂ F.2 h1, map_V₁ F.2 h2, ?_, ?_⟩
  · exact (pres2 F.2 _ _ h1.1.1 h2.1).trans h3
  · exact (pres2 F.2 _ _ h1.2.1.1 h2.1).trans h4

/-- The imaginary quaternion units, and the new unit. -/
def ei : Oct := (⟨0, 1, 0, 0⟩, 0)
def ej : Oct := (⟨0, 0, 1, 0⟩, 0)
def ek : Oct := (⟨0, 0, 0, 1⟩, 0)
def el : Oct := (0, 1)

theorem ei_mem : ei ∈ V₁ := ⟨rfl, by simp [dot, ei]⟩
theorem ej_mem : ej ∈ V₁ := ⟨rfl, by simp [dot, ej]⟩
theorem ek_mem : ek ∈ V₁ := ⟨rfl, by simp [dot, ek]⟩
theorem el_mem : el ∈ V₁ := ⟨rfl, by simp [dot, el]⟩
theorem eij_mem : (ei, ej) ∈ V₂ := ⟨ei_mem, ej_mem, by simp [dot, ei, ej]⟩

theorem ei_ej : octMul ei ej = ek := by
  apply oct_ext <;> simp [om1, om2, om3, om4, om5, om6, om7, om8, ei, ej, ek]

theorem not3 : ∃ p ∈ V₃, ∃ q ∈ V₃, q ∉ MulAction.orbit G₂ p := by
  refine ⟨(ei, ej, ek), ⟨eij_mem, ek_mem, by simp [dot, ei, ek], by simp [dot, ej, ek]⟩,
    (ei, ej, el), ⟨eij_mem, el_mem, by simp [dot, ei, el], by simp [dot, ej, el]⟩, ?_⟩
  rintro ⟨F, hF⟩
  have h1 : (F : Oct ≃ₗ[ℝ] Oct) ei = ei := congrArg Prod.fst hF
  have h2 : (F : Oct ≃ₗ[ℝ] Oct) ej = ej := congrArg (fun z => z.2.1) hF
  have h3 : (F : Oct ≃ₗ[ℝ] Oct) ek = el := congrArg (fun z => z.2.2) hF
  have h4 := F.2 ei ej
  rw [h1, h2, ei_ej, h3] at h4
  have h5 : (0 : ℝ) = 1 := congrArg (fun z : Oct => z.1.imK) h4
  exact zero_ne_one h5

end Invariance

section SpOne

/-- Left multiplication of the second quaternion by a unit quaternion. -/
def spMap (q : unitary ℍ[ℝ]) : Oct ≃ₗ[ℝ] Oct where
  toFun x := (x.1, (q : ℍ[ℝ]) * x.2)
  map_add' x y := by
    show (x.1 + y.1, (q : ℍ[ℝ]) * (x.2 + y.2)) = (x.1 + y.1, (q : ℍ[ℝ]) * x.2 + q * y.2)
    rw [mul_add]
  map_smul' r x := by
    show (r • x.1, (q : ℍ[ℝ]) * (r • x.2)) = (r • x.1, r • ((q : ℍ[ℝ]) * x.2))
    rw [mul_smul_comm]
  invFun x := (x.1, star (q : ℍ[ℝ]) * x.2)
  left_inv x := by
    show (x.1, star (q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * x.2)) = x
    rw [← mul_assoc, (Unitary.mem_iff.1 q.2).1, one_mul]
  right_inv x := by
    show (x.1, (q : ℍ[ℝ]) * (star (q : ℍ[ℝ]) * x.2)) = x
    rw [← mul_assoc, (Unitary.mem_iff.1 q.2).2, one_mul]

theorem spMap_apply (q : unitary ℍ[ℝ]) (x : Oct) : spMap q x = (x.1, (q : ℍ[ℝ]) * x.2) := rfl

theorem spMap_mem (q : unitary ℍ[ℝ]) : spMap q ∈ G₂ := by
  intro x y
  rw [spMap_apply, spMap_apply, spMap_apply]
  unfold octMul
  have h : star ((q : ℍ[ℝ]) * y.2) * ((q : ℍ[ℝ]) * x.2) = star y.2 * x.2 := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (q : ℍ[ℝ])), (Unitary.mem_iff.1 q.2).1, one_mul]
  refine Prod.ext ?_ ?_
  · show _ = x.1 * y.1 - star ((q : ℍ[ℝ]) * y.2) * ((q : ℍ[ℝ]) * x.2)
    rw [h]
  · show (q : ℍ[ℝ]) * (y.2 * x.1 + x.2 * star y.1) =
      (q : ℍ[ℝ]) * y.2 * x.1 + (q : ℍ[ℝ]) * x.2 * star y.1
    rw [mul_add, mul_assoc, mul_assoc]

theorem quat_decomp (a : ℍ[ℝ]) :
    ((a, 0) : Oct) = a.re • e0 + a.imI • ei + a.imJ • ej + a.imK • ek := by
  apply oct_ext
  · show a.re = a.re * 1 + a.imI * 0 + a.imJ * 0 + a.imK * 0
    ring
  · show a.imI = a.re * 0 + a.imI * 1 + a.imJ * 0 + a.imK * 0
    ring
  · show a.imJ = a.re * 0 + a.imI * 0 + a.imJ * 1 + a.imK * 0
    ring
  · show a.imK = a.re * 0 + a.imI * 0 + a.imJ * 0 + a.imK * 1
    ring
  all_goals
    show (0 : ℝ) = a.re * 0 + a.imI * 0 + a.imJ * 0 + a.imK * 0
    ring

theorem mul_el (b : ℍ[ℝ]) : octMul (b, 0) el = (0, b) := by
  simp [octMul, el]

theorem fix_quat {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) (h1 : F ei = ei) (h2 : F ej = ej) (a : ℍ[ℝ]) :
    F (a, 0) = (a, 0) := by
  have h3 : F ek = ek := by rw [← ei_ej, hF, h1, h2]
  rw [quat_decomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_e0 hF,
    h1, h2, h3]

theorem fix_form {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) (h1 : F ei = ei) (h2 : F ej = ej) :
    ∃ q : unitary ℍ[ℝ], ∀ x, F x = spMap q x := by
  have h3 : F ek = ek := by rw [← ei_ej, hF, h1, h2]
  have r0 := (pres hF el rfl).1
  have n0 := (pres hF el rfl).2
  have r1 := pres2 hF el ei rfl rfl
  have r2 := pres2 hF el ej rfl rfl
  have r3 := pres2 hF el ek rfl rfl
  rw [h1] at r1
  rw [h2] at r2
  rw [h3] at r3
  have c1 : (F el).1.imI = 0 := by simpa [dot, el, ei] using r1
  have c2 : (F el).1.imJ = 0 := by simpa [dot, el, ej] using r2
  have c3 : (F el).1.imK = 0 := by simpa [dot, el, ek] using r3
  have hz : (F el).1 = 0 := QuaternionAlgebra.ext r0 c1 c2 c3
  have hn : (F el).2.re * (F el).2.re + (F el).2.imI * (F el).2.imI +
      (F el).2.imJ * (F el).2.imJ + (F el).2.imK * (F el).2.imK = 1 := by
    have e1 : dot el el = 1 := el_mem.2
    rw [e1] at n0
    simpa [dot, hz] using n0
  have u1 : star (F el).2 * (F el).2 = 1 := by
    apply QuaternionAlgebra.ext <;> simp <;> linarith
  have u2 : (F el).2 * star (F el).2 = 1 := by
    apply QuaternionAlgebra.ext <;> simp <;> linarith
  refine ⟨⟨(F el).2, Unitary.mem_iff.2 ⟨u1, u2⟩⟩, fun x => ?_⟩
  have hx : x = (x.1, 0) + octMul (x.2, 0) el := by
    rw [mul_el]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hel : F el = (0, (F el).2) := Prod.ext hz rfl
  conv_lhs => rw [hx, map_add, hF, fix_quat hF h1 h2, fix_quat hF h1 h2, hel]
  rw [spMap_apply]
  refine Prod.ext ?_ ?_
  · simp [octMul]
  · simp [octMul]

/-- The isotropy group of the standard pair. -/
theorem stab2 : Nonempty (MulAction.stabilizer G₂ ((ei, ej) : Oct × Oct) ≃* unitary ℍ[ℝ]) := by
  have hst : ∀ q, (⟨spMap q, spMap_mem q⟩ : G₂) ∈ MulAction.stabilizer G₂ ((ei, ej) : Oct × Oct) := by
    intro q
    rw [MulAction.mem_stabilizer_iff]
    refine Prod.ext ?_ ?_
    · show ((ei.1, (q : ℍ[ℝ]) * 0) : Oct) = ei
      rw [mul_zero]; rfl
    · show ((ej.1, (q : ℍ[ℝ]) * 0) : Oct) = ej
      rw [mul_zero]; rfl
  let Φ : unitary ℍ[ℝ] →* MulAction.stabilizer G₂ ((ei, ej) : Oct × Oct) :=
    { toFun := fun q => ⟨⟨spMap q, spMap_mem q⟩, hst q⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        apply LinearEquiv.ext
        intro x
        show ((x.1, (1 : ℍ[ℝ]) * x.2) : Oct) = x
        rw [one_mul]
      map_mul' := by
        intro p q
        apply Subtype.ext
        apply Subtype.ext
        apply LinearEquiv.ext
        intro x
        show ((x.1, ((p : ℍ[ℝ]) * q) * x.2) : Oct) = (x.1, (p : ℍ[ℝ]) * (q * x.2))
        rw [mul_assoc] }
  refine ⟨(MulEquiv.ofBijective Φ ⟨?_, ?_⟩).symm⟩
  · intro p q h
    have h1 : spMap p el = spMap q el :=
      congrArg (fun F : MulAction.stabilizer G₂ ((ei, ej) : Oct × Oct) => F.1.1 el) h
    have h2 : (p : ℍ[ℝ]) * 1 = q * 1 := congrArg Prod.snd h1
    rw [mul_one, mul_one] at h2
    exact Subtype.ext h2
  · rintro ⟨⟨F, hF⟩, hs⟩
    rw [MulAction.mem_stabilizer_iff] at hs
    obtain ⟨q, hq⟩ := fix_form hF (congrArg Prod.fst hs) (congrArg Prod.snd hs)
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact (hq x).symm

end SpOne

section SUThree

open Matrix

/-- Complex coordinates on the octonions. -/
def K (c : ℂ) (u : Fin 3 → ℂ) : Oct :=
  (⟨c.re, c.im, (u 0).re, (u 0).im⟩, ⟨(u 1).re, (u 1).im, (u 2).re, -(u 2).im⟩)

def Kc (x : Oct) : ℂ := ⟨x.1.re, x.1.imI⟩

def Ku (x : Oct) : Fin 3 → ℂ := ![⟨x.1.imJ, x.1.imK⟩, ⟨x.2.re, x.2.imI⟩, ⟨x.2.imJ, -x.2.imK⟩]

theorem K_eta (x : Oct) : K (Kc x) (Ku x) = x := by
  apply oct_ext <;> simp [K, Kc, Ku]

theorem vec3_ext {u v : Fin 3 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem Kc_K (c : ℂ) (u : Fin 3 → ℂ) : Kc (K c u) = c := rfl

theorem Ku_K (c : ℂ) (u : Fin 3 → ℂ) : Ku (K c u) = u := by
  apply vec3_ext
  · rfl
  · rfl
  · apply Complex.ext <;> simp [Ku, K]

/-- The hermitian form. -/
def hf (u v : Fin 3 → ℂ) : ℂ := u 0 * star (v 0) + u 1 * star (v 1) + u 2 * star (v 2)

/-- The conjugate of the cross product. -/
def cc (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![star (u 1 * v 2 - u 2 * v 1), star (u 2 * v 0 - u 0 * v 2), star (u 0 * v 1 - u 1 * v 0)]

theorem K_mul (a b : ℂ) (u v : Fin 3 → ℂ) :
    octMul (K a u) (K b v) = K (a * b - hf u v) (a • v + star b • u + cc u v) := by
  apply oct_ext <;>
    simp [om1, om2, om3, om4, om5, om6, om7, om8, K, hf, cc] <;> ring

theorem K_add (a b : ℂ) (u v : Fin 3 → ℂ) : K (a + b) (u + v) = K a u + K b v :=
  oct_ext rfl rfl rfl rfl rfl rfl rfl (neg_add _ _)

theorem K_smul (r : ℝ) (a : ℂ) (u : Fin 3 → ℂ) : K (r • a) (r • u) = r • K a u := by
  apply oct_ext <;> simp [K] <;> first | rfl | exact (mul_neg _ _).symm

theorem Kc_add (x y : Oct) : Kc (x + y) = Kc x + Kc y := by
  apply Complex.ext <;> simp [Kc]

theorem Ku_add (x y : Oct) : Ku (x + y) = Ku x + Ku y := by
  apply vec3_ext <;> apply Complex.ext <;> simp [Ku]
  ring

theorem Kc_smul (r : ℝ) (x : Oct) : Kc (r • x) = r • Kc x := by
  apply Complex.ext <;> simp [Kc]

theorem Ku_smul (r : ℝ) (x : Oct) : Ku (r • x) = r • Ku x := by
  apply vec3_ext <;> apply Complex.ext <;> simp [Ku]

theorem mulVec3 (A : Matrix (Fin 3) (Fin 3) ℂ) (u : Fin 3 → ℂ) (i : Fin 3) :
    (A *ᵥ u) i = A i 0 * u 0 + A i 1 * u 1 + A i 2 * u 2 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Entries of `star A * A = 1`. -/
theorem col (A : Matrix (Fin 3) (Fin 3) ℂ) (h : star A * A = 1) (i j : Fin 3) :
    star (A 0 i) * A 0 j + star (A 1 i) * A 1 j + star (A 2 i) * A 2 j = if i = j then 1 else 0 := by
  have h1 := congrFun (congrFun h i) j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h1
  exact h1

/-- Entries of `A * star A = 1`. -/
theorem row (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A * star A = 1) (i j : Fin 3) :
    A i 0 * star (A j 0) + A i 1 * star (A j 1) + A i 2 * star (A j 2) = if i = j then 1 else 0 := by
  have h1 := congrFun (congrFun h i) j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h1
  exact h1

theorem hf_unitary (A : Matrix (Fin 3) (Fin 3) ℂ) (h : star A * A = 1) (u v : Fin 3 → ℂ) :
    hf (A *ᵥ u) (A *ᵥ v) = hf u v := by
  have c := col A h
  have c00 := c 0 0
  have c01 := c 0 1
  have c02 := c 0 2
  have c10 := c 1 0
  have c11 := c 1 1
  have c12 := c 1 2
  have c20 := c 2 0
  have c21 := c 2 1
  have c22 := c 2 2
  norm_num [Fin.ext_iff] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  unfold hf
  simp only [mulVec3, star_add, star_mul']
  simp only [RCLike.star_def] at *
  linear_combination
    (u 0 * (starRingEnd ℂ) (v 0)) * c00 + (u 1 * (starRingEnd ℂ) (v 0)) * c01 +
    (u 2 * (starRingEnd ℂ) (v 0)) * c02 + (u 0 * (starRingEnd ℂ) (v 1)) * c10 +
    (u 1 * (starRingEnd ℂ) (v 1)) * c11 + (u 2 * (starRingEnd ℂ) (v 1)) * c12 +
    (u 0 * (starRingEnd ℂ) (v 2)) * c20 + (u 1 * (starRingEnd ℂ) (v 2)) * c21 +
    (u 2 * (starRingEnd ℂ) (v 2)) * c22

/-- The cross product without conjugation. -/
def cp (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cc_eq (u v : Fin 3 → ℂ) (i : Fin 3) : cc u v i = star (cp u v i) := by
  fin_cases i <;> rfl

/-- The cofactor identity. -/
theorem cof (A : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℂ) (j : Fin 3) :
    A 0 j * cp (A *ᵥ u) (A *ᵥ v) 0 + A 1 j * cp (A *ᵥ u) (A *ᵥ v) 1 +
      A 2 j * cp (A *ᵥ u) (A *ᵥ v) 2 = A.det * cp u v j := by
  rw [Matrix.det_fin_three]
  fin_cases j <;> simp [cp, mulVec3] <;> ring

theorem cp_unitary (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A * star A = 1) (u v : Fin 3 → ℂ)
    (i : Fin 3) : cp (A *ᵥ u) (A *ᵥ v) i =
      A.det * (star (A i 0) * cp u v 0 + star (A i 1) * cp u v 1 + star (A i 2) * cp u v 2) := by
  have r0 := row A h 0 i
  have r1 := row A h 1 i
  have r2 := row A h 2 i
  have k0 := cof A u v 0
  have k1 := cof A u v 1
  have k2 := cof A u v 2
  generalize cp (A *ᵥ u) (A *ᵥ v) = w at *
  have hw : w i = (if (0 : Fin 3) = i then 1 else 0) * w 0 + (if (1 : Fin 3) = i then 1 else 0) * w 1
      + (if (2 : Fin 3) = i then 1 else 0) * w 2 := by
    fin_cases i <;> simp
  rw [hw, ← r0, ← r1, ← r2]
  linear_combination star (A i 0) * k0 + star (A i 1) * k1 + star (A i 2) * k2

theorem cc_unitary (A : Matrix (Fin 3) (Fin 3) ℂ) (h : A * star A = 1) (hd : A.det = 1)
    (u v : Fin 3 → ℂ) : cc (A *ᵥ u) (A *ᵥ v) = A *ᵥ cc u v := by
  funext i
  rw [cc_eq, cp_unitary A h, hd, one_mul, mulVec3, cc_eq, cc_eq, cc_eq]
  simp only [star_add, star_mul', star_star]

abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

theorem su1 (A : SU3) : star (A : Matrix (Fin 3) (Fin 3) ℂ) * A = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1

theorem su2 (A : SU3) : (A : Matrix (Fin 3) (Fin 3) ℂ) * star (A : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1

/-- The action of a matrix on the octonions. -/
def suMap (A : SU3) : Oct ≃ₗ[ℝ] Oct where
  toFun x := K (Kc x) ((A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ Ku x)
  map_add' x y := by
    rw [Kc_add, Ku_add, Matrix.mulVec_add, K_add]
  map_smul' r x := by
    rw [Kc_smul, Ku_smul, Matrix.mulVec_smul, K_smul]
    rfl
  invFun x := K (Kc x) (star (A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ Ku x)
  left_inv x := by
    show K (Kc (K _ _)) (_ *ᵥ Ku (K _ _)) = x
    rw [Kc_K, Ku_K, Matrix.mulVec_mulVec, su1, Matrix.one_mulVec, K_eta]
  right_inv x := by
    show K (Kc (K _ _)) (_ *ᵥ Ku (K _ _)) = x
    rw [Kc_K, Ku_K, Matrix.mulVec_mulVec, su2, Matrix.one_mulVec, K_eta]

theorem suMap_K (A : SU3) (c : ℂ) (u : Fin 3 → ℂ) :
    suMap A (K c u) = K c ((A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u) := by
  show K (Kc (K c u)) (_ *ᵥ Ku (K c u)) = _
  rw [Kc_K, Ku_K]

theorem suMap_mem (A : SU3) : suMap A ∈ G₂ := by
  intro x y
  rw [← K_eta x, ← K_eta y, K_mul, suMap_K, suMap_K, suMap_K, K_mul, hf_unitary _ (su1 A),
    cc_unitary _ (su2 A) (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem K_re (c : ℂ) : K c 0 = c.re • e0 + c.im • ei := by
  apply oct_ext <;> simp [K, e0, ei] <;>
    first | exact mul_zero _ | exact (mul_one _).symm | exact (mul_zero _).symm

theorem K_zero_add (u v : Fin 3 → ℂ) : K 0 (u + v) = K 0 u + K 0 v := by
  rw [← K_add, add_zero]

section Converse

variable {F : Oct ≃ₗ[ℝ] Oct} (hF : F ∈ G₂) (h1 : F ei = ei)

include hF h1

theorem F_c (c : ℂ) : F (K c 0) = K c 0 := by
  rw [K_re, map_add, map_smul, map_smul, map_e0 hF, h1]

theorem F_u (u : Fin 3 → ℂ) : F (K 0 u) = K 0 (Ku (F (K 0 u))) := by
  have r0 := (pres hF (K 0 u) rfl).1
  have r1 := pres2 hF (K 0 u) ei rfl rfl
  rw [h1] at r1
  have c1 : (F (K 0 u)).1.imI = 0 := by simpa [dot, K, ei] using r1
  have hc : Kc (F (K 0 u)) = 0 := Complex.ext r0 c1
  conv_lhs => rw [← K_eta (F (K 0 u)), hc]

theorem F_smul (z : ℂ) (u : Fin 3 → ℂ) : Ku (F (K 0 (z • u))) = z • Ku (F (K 0 u)) := by
  have e : ∀ w : Fin 3 → ℂ, octMul (K z 0) (K 0 w) = K 0 (z • w) := by
    intro w
    rw [K_mul]
    have a1 : z * 0 - hf 0 w = 0 := by simp [hf]
    have a2 : z • w + star (0 : ℂ) • (0 : Fin 3 → ℂ) + cc 0 w = z • w := by
      apply vec3_ext <;> simp [cc]
    rw [a1, a2]
  rw [← e u, hF, F_c hF h1, F_u hF h1 u, e, Ku_K, Ku_K]

/-- The complex linear map on `ℂ³`. -/
def lin : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun u := Ku (F (K 0 u))
  map_add' u v := by rw [K_zero_add, map_add, Ku_add]
  map_smul' z u := F_smul hF h1 z u

theorem rels (u v : Fin 3 → ℂ) :
    hf (lin hF h1 u) (lin hF h1 v) = hf u v ∧ cc (lin hF h1 u) (lin hF h1 v) = lin hF h1 (cc u v) := by
  have e : ∀ w w' : Fin 3 → ℂ, octMul (K 0 w) (K 0 w') = K (-hf w w') 0 + K 0 (cc w w') := by
    intro w w'
    rw [K_mul, ← K_add]
    congr 1
    · ring
    · simp
  have h := hF (K 0 u) (K 0 v)
  rw [e, map_add, F_c hF h1, F_u hF h1 u, F_u hF h1 v, F_u hF h1 (cc u v), e, ← K_add, ← K_add] at h
  constructor
  · have k1 := congrArg Kc h
    rw [Kc_K, Kc_K, add_zero, add_zero] at k1
    exact (neg_injective k1).symm
  · have k2 := congrArg Ku h
    rw [Ku_K, Ku_K, zero_add, zero_add] at k2
    exact k2.symm

theorem exists_su : ∃ A : SU3, ∀ x, F x = suMap A x := by
  have hA : ∀ u, LinearMap.toMatrix' (lin hF h1) *ᵥ u = lin hF h1 u := fun u =>
    LinearMap.toMatrix'_mulVec _ u
  set A := LinearMap.toMatrix' (lin hF h1) with hAdef
  have H1 : ∀ u v, hf (A *ᵥ u) (A *ᵥ v) = hf u v := fun u v => by
    rw [hA, hA]; exact (rels hF h1 u v).1
  have H2 : ∀ u v, cc (A *ᵥ u) (A *ᵥ v) = A *ᵥ cc u v := fun u v => by
    rw [hA, hA, hA]; exact (rels hF h1 u v).2
  have sA : star A * A = 1 := by
    ext i j
    have h := H1 (Pi.single j 1) (Pi.single i 1)
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    simp only [Matrix.star_apply]
    simp only [hf, Matrix.mulVec_single_one, Matrix.col_apply] at h
    rw [mul_comm (star (A 0 i)), mul_comm (star (A 1 i)), mul_comm (star (A 2 i)), h]
    fin_cases i <;> fin_cases j <;> simp
  have sA' : A * star A = 1 := mul_eq_one_comm.1 sA
  have hd : A.det = 1 := by
    have k : ∀ i, cp (A *ᵥ ![1, 0, 0]) (A *ᵥ ![0, 1, 0]) i = star (A i 2) := by
      intro i
      have h := congrFun (H2 ![1, 0, 0] ![0, 1, 0]) i
      rw [cc_eq] at h
      have h' := congrArg star h
      rw [star_star] at h'
      rw [h', mulVec3]
      simp [cc]
    have c22 := col A sA 2 2
    have k2 := cof A ![1, 0, 0] ![0, 1, 0] 2
    rw [k, k, k] at k2
    have e : cp ![1, 0, 0] ![0, 1, 0] 2 = (1 : ℂ) := by simp [cp]
    rw [e, mul_one] at k2
    rw [← k2]
    rw [if_pos rfl] at c22
    linear_combination c22
  refine ⟨⟨A, Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 sA', hd⟩⟩,
    fun x => ?_⟩
  have hx : x = K (Kc x) 0 + K 0 (Ku x) := by rw [← K_add, add_zero, zero_add, K_eta]
  have e1 : F x = K (Kc x) (lin hF h1 (Ku x)) := by
    conv_lhs => rw [hx, map_add, F_c hF h1, F_u hF h1 (Ku x), ← K_add, add_zero, zero_add]
    rfl
  rw [e1, ← hA]
  rfl

end Converse

theorem suMap_ei (A : SU3) : suMap A ei = ei := by
  have e : ei = K Complex.I 0 := by
    apply oct_ext <;> simp [K, ei]
  rw [e, suMap_K, Matrix.mulVec_zero]

/-- The isotropy group of the standard imaginary unit. -/
theorem stab1 : Nonempty (MulAction.stabilizer G₂ ei ≃* SU3) := by
  have hst : ∀ A : SU3, (⟨suMap A, suMap_mem A⟩ : G₂) ∈ MulAction.stabilizer G₂ ei := by
    intro A
    rw [MulAction.mem_stabilizer_iff]
    exact suMap_ei A
  let Φ : SU3 →* MulAction.stabilizer G₂ ei :=
    { toFun := fun A => ⟨⟨suMap A, suMap_mem A⟩, hst A⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        apply LinearEquiv.ext
        intro x
        show K (Kc x) ((1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ Ku x) = x
        rw [Matrix.one_mulVec, K_eta]
      map_mul' := by
        intro A B
        apply Subtype.ext
        apply Subtype.ext
        apply LinearEquiv.ext
        intro x
        show K (Kc x) (((A : Matrix (Fin 3) (Fin 3) ℂ) * (B : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ Ku x) = suMap A (suMap B x)
        have e : suMap B x = K (Kc x) ((B : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ Ku x) := rfl
        rw [e, suMap_K, Matrix.mulVec_mulVec] }
  refine ⟨(MulEquiv.ofBijective Φ ⟨?_, ?_⟩).symm⟩
  · intro A B h
    apply Subtype.ext
    have h1 : ∀ u, (A : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u = (B : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u := by
      intro u
      have h2 : suMap A (K 0 u) = suMap B (K 0 u) :=
        congrArg (fun F : MulAction.stabilizer G₂ ei => F.1.1 (K 0 u)) h
      rw [suMap_K, suMap_K] at h2
      have h3 := congrArg Ku h2
      rwa [Ku_K, Ku_K] at h3
    ext i j
    have h4 := congrFun (h1 (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h4
    exact h4
  · rintro ⟨⟨F, hF⟩, hs⟩
    rw [MulAction.mem_stabilizer_iff] at hs
    obtain ⟨A, hA⟩ := exists_su hF hs
    refine ⟨A, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact (hA x).symm

end SUThree

theorem part1 (x : Oct) (hx : x ∈ V₁) : MulAction.orbit G₂ x = V₁ ∧
    Nonempty (MulAction.stabilizer G₂ x ≃* Matrix.specialUnitaryGroup (Fin 3) ℂ) := by
  refine ⟨orbit1 x hx, ?_⟩
  have h : ei ∈ MulAction.orbit G₂ x := by rw [orbit1 x hx]; exact ei_mem
  obtain ⟨F, hF⟩ := h
  obtain ⟨e⟩ := stab1
  exact ⟨(MulAction.stabilizerEquivStabilizer (hF.symm : ei = F • x)).trans e⟩

theorem part2 (p : Oct × Oct) (hp : p ∈ V₂) : MulAction.orbit G₂ p = V₂ ∧
    Nonempty (MulAction.stabilizer G₂ p ≃* unitary ℍ[ℝ]) := by
  refine ⟨orbit2 p hp, ?_⟩
  have h : (ei, ej) ∈ MulAction.orbit G₂ p := by rw [orbit2 p hp]; exact eij_mem
  obtain ⟨F, hF⟩ := h
  obtain ⟨e⟩ := stab2
  exact ⟨(MulAction.stabilizerEquivStabilizer (hF.symm : (ei, ej) = F • p)).trans e⟩

end

end OMA.mo_339935_proof

theorem OMA.solution : type_of% @OMA.S_mo_339935.main :=
  ⟨OMA.mo_339935_proof.normMul, OMA.mo_339935_proof.part1, OMA.mo_339935_proof.part2,
    OMA.mo_339935_proof.orbit3, OMA.mo_339935_proof.not3⟩
