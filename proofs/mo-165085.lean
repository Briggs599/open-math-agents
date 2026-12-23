import OMAStatements.S_mo_165085
import Mathlib

namespace OMA.mo_165085_proof

open TopologicalSpace OMA.S_mo_165085

section Nerve

variable {X : Type} [TopologicalSpace X] {G : Type} [AddCommGroup G]

/-- The edge from `a` to `b`. -/
def mk1 (𝒰 : Cover X) (a b : 𝒰.ι) (h : ∃ x : X, x ∈ 𝒰.U a ∧ x ∈ 𝒰.U b) : 𝒰.Simplex 1 :=
  ⟨![a, b], h.elim fun x hx => ⟨x, fun k => by fin_cases k; exacts [hx.1, hx.2]⟩⟩

/-- The triangle with vertices `a`, `b`, `c`. -/
def mk2 (𝒰 : Cover X) (a b c : 𝒰.ι) (h : ∃ x : X, x ∈ 𝒰.U a ∧ x ∈ 𝒰.U b ∧ x ∈ 𝒰.U c) :
    𝒰.Simplex 2 :=
  ⟨![a, b, c], h.elim fun x hx => ⟨x, fun k => by fin_cases k; exacts [hx.1, hx.2.1, hx.2.2]⟩⟩

/-- The vertex `a`. -/
def mk0 (𝒰 : Cover X) (a : 𝒰.ι) (h : ∃ x : X, x ∈ 𝒰.U a) : 𝒰.Simplex 0 :=
  ⟨fun _ => a, h.elim fun x hx => ⟨x, fun _ => hx⟩⟩

theorem edge_common {𝒰 : Cover X} (s : 𝒰.Simplex 1) :
    ∃ x : X, x ∈ 𝒰.U (s.1 0) ∧ x ∈ 𝒰.U (s.1 1) :=
  s.2.elim fun x hx => ⟨x, hx 0, hx 1⟩

theorem edge_eta {𝒰 : Cover X} (s : 𝒰.Simplex 1) : mk1 𝒰 (s.1 0) (s.1 1) (edge_common s) = s :=
  Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem bd0 (𝒰 : Cover X) (s : 𝒰.Simplex 1) (g : G) :
    𝒰.boundary G 0 (Finsupp.single s g)
      = Finsupp.single (mk0 𝒰 (s.1 1) ((edge_common s).imp fun _ h => h.2)) g
        - Finsupp.single (mk0 𝒰 (s.1 0) ((edge_common s).imp fun _ h => h.1)) g := by
  have f0 : 𝒰.face 0 s = mk0 𝒰 (s.1 1) ((edge_common s).imp fun _ h => h.2) :=
    Subtype.ext (funext fun k => by fin_cases k; rfl)
  have f1 : 𝒰.face 1 s = mk0 𝒰 (s.1 0) ((edge_common s).imp fun _ h => h.1) :=
    Subtype.ext (funext fun k => by fin_cases k; rfl)
  unfold Cover.boundary
  rw [Finsupp.liftAddHom_apply_single, Fin.sum_univ_two, AddMonoidHom.add_apply, f0, f1]
  simp [sub_eq_add_neg]

theorem bd1 (𝒰 : Cover X) (a b c : 𝒰.ι) (h : ∃ x : X, x ∈ 𝒰.U a ∧ x ∈ 𝒰.U b ∧ x ∈ 𝒰.U c)
    (g : G) :
    𝒰.boundary G 1 (Finsupp.single (mk2 𝒰 a b c h) g)
      = Finsupp.single (mk1 𝒰 b c (h.imp fun _ h => ⟨h.2.1, h.2.2⟩)) g
        - Finsupp.single (mk1 𝒰 a c (h.imp fun _ h => ⟨h.1, h.2.2⟩)) g
        + Finsupp.single (mk1 𝒰 a b (h.imp fun _ h => ⟨h.1, h.2.1⟩)) g := by
  have f0 : 𝒰.face 0 (mk2 𝒰 a b c h) = mk1 𝒰 b c (h.imp fun _ h => ⟨h.2.1, h.2.2⟩) :=
    Subtype.ext (funext fun k => by fin_cases k <;> rfl)
  have f1 : 𝒰.face 1 (mk2 𝒰 a b c h) = mk1 𝒰 a c (h.imp fun _ h => ⟨h.1, h.2.2⟩) :=
    Subtype.ext (funext fun k => by fin_cases k <;> rfl)
  have f2 : 𝒰.face 2 (mk2 𝒰 a b c h) = mk1 𝒰 a b (h.imp fun _ h => ⟨h.1, h.2.1⟩) :=
    Subtype.ext (funext fun k => by fin_cases k <;> rfl)
  unfold Cover.boundary
  rw [Finsupp.liftAddHom_apply_single, Fin.sum_univ_three, AddMonoidHom.add_apply,
    AddMonoidHom.add_apply, f0, f1, f2]
  simp [sub_eq_add_neg]

theorem tri_eta {𝒰 : Cover X} (t : 𝒰.Simplex 2) :
    ∃ (a b c : 𝒰.ι) (h : ∃ x : X, x ∈ 𝒰.U a ∧ x ∈ 𝒰.U b ∧ x ∈ 𝒰.U c), t = mk2 𝒰 a b c h :=
  ⟨t.1 0, t.1 1, t.1 2, t.2.elim fun x hx => ⟨x, hx 0, hx 1, hx 2⟩,
    Subtype.ext (funext fun k => by fin_cases k <;> rfl)⟩

/-- The map of chains induced by a refinement map. -/
noncomputable def cmap (G : Type) [AddCommGroup G] {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι}
    (h : IsRefinement 𝒱 𝒰 π) (n : ℕ) : 𝒱.Chain G n →+ 𝒰.Chain G n :=
  Finsupp.mapDomain.addMonoidHom h.simplex

theorem cmap_single {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) {n : ℕ}
    (s : 𝒱.Simplex n) (g : G) :
    cmap G h n (Finsupp.single s g) = Finsupp.single (h.simplex s) g :=
  Finsupp.mapDomain_single

theorem cmap_comm {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) (n : ℕ)
    (z : 𝒱.Chain G (n + 1)) : 𝒰.boundary G n (cmap G h (n + 1) z)
      = cmap G h n (𝒱.boundary G n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s g =>
    rw [cmap_single]
    unfold Cover.boundary
    rw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
      AddMonoidHom.finset_sum_apply, AddMonoidHom.finset_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.single (𝒰.face k (h.simplex s)) g
      = cmap G h n (((-1 : ℤ) ^ (k : ℕ)) • Finsupp.single (𝒱.face k s) g)
    rw [map_zsmul, cmap_single]
    rfl

theorem cmap_range {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) {z : 𝒱.Chain G 1}
    (hz : z ∈ (𝒱.boundary G 1).range) : cmap G h 1 z ∈ (𝒰.boundary G 1).range := by
  obtain ⟨y, rfl⟩ := hz
  exact ⟨cmap G h 2 y, cmap_comm h 1 y⟩

theorem cmap_ker {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π) {z : 𝒱.Chain G 1}
    (hz : 𝒱.boundary G 0 z = 0) : 𝒰.boundary G 0 (cmap G h 1 z) = 0 := by
  rw [cmap_comm, hz, map_zero]

theorem refine_comp {𝒲 𝒱 𝒰 : Cover X} {ρ : 𝒲.ι → 𝒱.ι} {π : 𝒱.ι → 𝒰.ι}
    (h' : IsRefinement 𝒲 𝒱 ρ) (h : IsRefinement 𝒱 𝒰 π) : IsRefinement 𝒲 𝒰 (π ∘ ρ) :=
  fun i => (h' i).trans (h (ρ i))

theorem cmap_comp {𝒲 𝒱 𝒰 : Cover X} {ρ : 𝒲.ι → 𝒱.ι} {π : 𝒱.ι → 𝒰.ι}
    (h' : IsRefinement 𝒲 𝒱 ρ) (h : IsRefinement 𝒱 𝒰 π) (z : 𝒲.Chain G 1) :
    cmap G h 1 (cmap G h' 1 z) = cmap G (refine_comp h' h) 1 z :=
  (Finsupp.mapDomain_comp (f := h'.simplex (n := 1)) (g := h.simplex (n := 1)) (v := z)).symm

/-- Two refinement maps induce the same map in homology. -/
theorem contiguous {𝒱 𝒰 : Cover X} {p q : 𝒱.ι → 𝒰.ι} (hp : IsRefinement 𝒱 𝒰 p)
    (hq : IsRefinement 𝒱 𝒰 q) {z : 𝒱.Chain G 1} (hz : 𝒱.boundary G 0 z = 0) :
    cmap G hp 1 z - cmap G hq 1 z ∈ (𝒰.boundary G 1).range := by
  have hP1 : ∀ s : 𝒱.Simplex 1, ∃ x : X, x ∈ 𝒰.U (p (s.1 0)) ∧ x ∈ 𝒰.U (p (s.1 1)) ∧
      x ∈ 𝒰.U (q (s.1 1)) := fun s => (edge_common s).imp fun x hx =>
    ⟨hp _ hx.1, hp _ hx.2, hq _ hx.2⟩
  have hP2 : ∀ s : 𝒱.Simplex 1, ∃ x : X, x ∈ 𝒰.U (p (s.1 0)) ∧ x ∈ 𝒰.U (q (s.1 0)) ∧
      x ∈ 𝒰.U (q (s.1 1)) := fun s => (edge_common s).imp fun x hx =>
    ⟨hp _ hx.1, hq _ hx.1, hq _ hx.2⟩
  let P : 𝒱.Chain G 1 →+ 𝒰.Chain G 2 := Finsupp.liftAddHom fun s =>
    Finsupp.singleAddHom (mk2 𝒰 _ _ _ (hP1 s)) - Finsupp.singleAddHom (mk2 𝒰 _ _ _ (hP2 s))
  let K : 𝒱.Chain G 0 →+ 𝒰.Chain G 1 := Finsupp.liftAddHom fun s =>
    Finsupp.singleAddHom (mk1 𝒰 (p (s.1 0)) (q (s.1 0))
      (s.2.elim fun x hx => ⟨x, hp _ (hx 0), hq _ (hx 0)⟩))
  have key : ∀ y : 𝒱.Chain G 1,
      𝒰.boundary G 1 (P y) = cmap G hp 1 y - cmap G hq 1 y + K (𝒱.boundary G 0 y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, sub_zero, add_zero]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      abel
    | single s g =>
      have e1 : P (Finsupp.single s g) = Finsupp.single (mk2 𝒰 _ _ _ (hP1 s)) g
          - Finsupp.single (mk2 𝒰 _ _ _ (hP2 s)) g := Finsupp.liftAddHom_apply_single _ _ _
      have e2 : ∀ (a : 𝒱.ι) (h : ∃ x : X, x ∈ 𝒱.U a), K (Finsupp.single (mk0 𝒱 a h) g)
          = Finsupp.single (mk1 𝒰 (p a) (q a)
            (h.elim fun x hx => ⟨x, hp _ hx, hq _ hx⟩)) g := fun a h =>
        Finsupp.liftAddHom_apply_single _ _ _
      have e3 : hp.simplex s = mk1 𝒰 (p (s.1 0)) (p (s.1 1))
          ((edge_common s).imp fun _ hx => ⟨hp _ hx.1, hp _ hx.2⟩) :=
        Subtype.ext (funext fun k => by fin_cases k <;> rfl)
      have e4 : hq.simplex s = mk1 𝒰 (q (s.1 0)) (q (s.1 1))
          ((edge_common s).imp fun _ hx => ⟨hq _ hx.1, hq _ hx.2⟩) :=
        Subtype.ext (funext fun k => by fin_cases k <;> rfl)
      rw [e1, map_sub, bd1, bd1, bd0, map_sub, e2, e2, cmap_single, cmap_single, e3, e4]
      abel
  refine ⟨P z, ?_⟩
  rw [key, hz, map_zero, add_zero]

/-- The homomorphism on `1`-chains given by integer weights of the edges. -/
noncomputable def weight (G : Type) [AddCommGroup G] (𝒰 : Cover X) (c : 𝒰.ι → 𝒰.ι → ℤ) :
    𝒰.Chain G 1 →+ G :=
  Finsupp.liftAddHom fun s => c (s.1 0) (s.1 1) • AddMonoidHom.id G

theorem weight_single (𝒰 : Cover X) (c : 𝒰.ι → 𝒰.ι → ℤ) (s : 𝒰.Simplex 1) (g : G) :
    weight G 𝒰 c (Finsupp.single s g) = c (s.1 0) (s.1 1) • g :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem weight_boundary (𝒰 : Cover X) (c : 𝒰.ι → 𝒰.ι → ℤ)
    (hc : ∀ u v w, (∃ x : X, x ∈ 𝒰.U u ∧ x ∈ 𝒰.U v ∧ x ∈ 𝒰.U w) → c u v + c v w = c u w)
    {z : 𝒰.Chain G 1} (hz : z ∈ (𝒰.boundary G 1).range) : weight G 𝒰 c z = 0 := by
  obtain ⟨y, rfl⟩ := hz
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single t g =>
    obtain ⟨u, v, w, h, rfl⟩ := tri_eta t
    rw [bd1, map_add, map_sub, weight_single, weight_single, weight_single]
    change c v w • g - c u w • g + c u v • g = 0
    rw [← hc u v w h, add_smul]
    abel

theorem weight_natural {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι} (h : IsRefinement 𝒱 𝒰 π)
    (c : 𝒱.ι → 𝒱.ι → ℤ) (c' : 𝒰.ι → 𝒰.ι → ℤ) (d : 𝒱.ι → ℤ)
    (hd : ∀ u v, (∃ x : X, x ∈ 𝒱.U u ∧ x ∈ 𝒱.U v) → c u v + d v = d u + c' (π u) (π v))
    {z : 𝒱.Chain G 1} (hz : 𝒱.boundary G 0 z = 0) :
    weight G 𝒰 c' (cmap G h 1 z) = weight G 𝒱 c z := by
  let K : 𝒱.Chain G 0 →+ G := Finsupp.liftAddHom fun s => d (s.1 0) • AddMonoidHom.id G
  have key : ∀ y : 𝒱.Chain G 1,
      weight G 𝒰 c' (cmap G h 1 y) = weight G 𝒱 c y + K (𝒱.boundary G 0 y) := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      abel
    | single s g =>
      have e2 : ∀ (a : 𝒱.ι) (h : ∃ x : X, x ∈ 𝒱.U a),
          K (Finsupp.single (mk0 𝒱 a h) g) = d a • g := fun a h =>
        Finsupp.liftAddHom_apply_single _ _ _
      rw [cmap_single, weight_single, weight_single, bd0, map_sub, e2, e2]
      change c' (π (s.1 0)) (π (s.1 1)) • g = _
      have h2 : c' (π (s.1 0)) (π (s.1 1)) = c (s.1 0) (s.1 1) + (d (s.1 1) - d (s.1 0)) := by
        linarith [hd _ _ (edge_common s)]
      rw [h2, add_smul, sub_smul]
  rw [key, hz, map_zero, add_zero]

end Nerve

/-! ### Circular chains -/

section Circular

variable {X : Type} [TopologicalSpace X] {G : Type} [AddCommGroup G]

/-- A circular chain of open sets, indexed by `ZMod n`. -/
structure Circular (n : ℕ) (U : ZMod n → Opens X) : Prop where
  four : 4 ≤ n
  covers : ∀ x : X, ∃ i, x ∈ U i
  near : ∀ i j, (∃ x : X, x ∈ U i ∧ x ∈ U j) → j = i ∨ j = i + 1 ∨ i = j + 1
  next : ∀ i, ∃ x : X, x ∈ U i ∧ x ∈ U (i + 1)

/-- The cover of a circular chain. -/
def Circular.cover {n : ℕ} {U : ZMod n → Opens X} (h : Circular n U) : Cover X :=
  ⟨ZMod n, U, h.covers⟩

theorem zmod_facts {n : ℕ} (h : 4 ≤ n) (i : ZMod n) : i ≠ i + 1 ∧ i ≠ i + 1 + 1 := by
  have h1 : ((1 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => by have := Nat.le_of_dvd one_pos hd; omega
  have h2 : ((2 : ℕ) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => by have := Nat.le_of_dvd two_pos hd; omega
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · push_cast
    linear_combination -h
  · push_cast
    linear_combination -h

variable {n : ℕ} {U : ZMod n → Opens X} (h : Circular n U)

theorem vert (j : ZMod n) (h : Circular n U) : ∃ x : X, x ∈ U j := (h.next j).imp fun _ h => h.1

theorem bd1c (a b c : ZMod n) (hx : ∃ x : X, x ∈ U a ∧ x ∈ U b ∧ x ∈ U c) (g : G) :
    h.cover.boundary G 1 (Finsupp.single (mk2 h.cover a b c hx) g)
      = Finsupp.single (mk1 h.cover b c (hx.imp fun _ h => ⟨h.2.1, h.2.2⟩)) g
        - Finsupp.single (mk1 h.cover a c (hx.imp fun _ h => ⟨h.1, h.2.2⟩)) g
        + Finsupp.single (mk1 h.cover a b (hx.imp fun _ h => ⟨h.1, h.2.1⟩)) g :=
  bd1 h.cover a b c hx g

/-- The edge from `i` to `i + 1`. -/
def nextEdge (i : ZMod n) : h.cover.Simplex 1 := mk1 h.cover i (i + 1) (h.next i)

/-- The ends of an edge, as elements of `ZMod n`. -/
def src (s : h.cover.Simplex 1) : ZMod n := s.1 0
/-- The second end. -/
def tgt (s : h.cover.Simplex 1) : ZMod n := s.1 1

open Classical in
/-- The coefficients of a chain on the edges `(i, i + 1)`, opposite edges counted negatively. -/
noncomputable def coef (G : Type) [AddCommGroup G] : h.cover.Chain G 1 →+ (ZMod n → G) :=
  Finsupp.liftAddHom fun s =>
    if tgt h s = src h s + 1 then AddMonoidHom.single (fun _ => G) (src h s)
    else if src h s = tgt h s + 1 then -AddMonoidHom.single (fun _ => G) (tgt h s) else 0

open Classical in
theorem coef_single (s : h.cover.Simplex 1) (g : G) :
    (tgt h s = src h s + 1 → coef h G (Finsupp.single s g) = Pi.single (src h s) g) ∧
    (src h s = tgt h s + 1 → coef h G (Finsupp.single s g) = -Pi.single (tgt h s) g) ∧
    (tgt h s = src h s → coef h G (Finsupp.single s g) = 0) := by
  have e0 : coef h G (Finsupp.single s g) =
      (if tgt h s = src h s + 1 then AddMonoidHom.single (fun _ => G) (src h s)
      else if src h s = tgt h s + 1 then -AddMonoidHom.single (fun _ => G) (tgt h s) else 0) g :=
    Finsupp.liftAddHom_apply_single _ _ _
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [e0, if_pos h1]
    rfl
  · rw [e0, if_neg fun h3 => (zmod_facts h.four _).2 (h1 ▸ h3), if_pos h1]
    rfl
  · rw [e0, if_neg fun h3 => (zmod_facts h.four _).1 (h1 ▸ h3),
      if_neg fun h3 => (zmod_facts h.four _).1 (h1 ▸ h3)]
    rfl

variable [Fintype (ZMod n)]

open Classical in
/-- Modulo boundaries every chain is a sum of edges `(i, i + 1)`. -/
theorem reduce_chain (z : h.cover.Chain G 1) :
    z - ∑ i, Finsupp.single (nextEdge h i) (coef h G z i) ∈ (h.cover.boundary G 1).range := by
  induction z using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Pi.zero_apply, Finsupp.single_zero, Finset.sum_const_zero, sub_zero]
    exact AddSubgroup.zero_mem _
  | add a b ha hb =>
    have e : a + b - ∑ i, Finsupp.single (nextEdge h i) (coef h G (a + b) i)
        = (a - ∑ i, Finsupp.single (nextEdge h i) (coef h G a i))
          + (b - ∑ i, Finsupp.single (nextEdge h i) (coef h G b i)) := by
      simp only [map_add, Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
      abel
    rw [e]
    exact AddSubgroup.add_mem _ ha hb
  | single s g =>
    obtain ⟨c1, c2, c3⟩ := coef_single (G := G) h s g
    have hco := edge_common s
    have hloop : ∀ (i : ZMod n) (hi : ∃ x : X, x ∈ U i ∧ x ∈ U i),
        Finsupp.single (mk1 h.cover i i hi) g ∈ (h.cover.boundary G 1).range := by
      intro i hi
      refine ⟨Finsupp.single (mk2 h.cover i i i (hi.imp fun _ h => ⟨h.1, h.1, h.1⟩)) g, ?_⟩
      exact (bd1c h i i i (hi.imp fun _ h => ⟨h.1, h.1, h.1⟩) g).trans
        (by rw [sub_self, zero_add])
    have hsum : ∀ (i : ZMod n), ∑ j, Finsupp.single (nextEdge h j) ((Pi.single i g : ZMod n → G) j)
        = Finsupp.single (nextEdge h i) g := by
      intro i
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, Finsupp.single_zero]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rcases h.near (src h s) (tgt h s) hco with h1 | h1 | h1
    · rw [c3 h1]
      simp only [Pi.zero_apply, Finsupp.single_zero, Finset.sum_const_zero, sub_zero]
      have e : s = mk1 h.cover (src h s) (src h s) (hco.imp fun _ h => ⟨h.1, h.1⟩) :=
        Subtype.ext (funext fun k => by fin_cases k; exacts [rfl, h1])
      rw [e]
      exact hloop _ _
    · have e : nextEdge h (src h s) = s :=
        Subtype.ext (funext fun k => by fin_cases k; exacts [rfl, h1.symm])
      rw [c1 h1, hsum, e, sub_self]
      exact AddSubgroup.zero_mem _
    · have hx : ∃ x : X, x ∈ U (tgt h s) ∧ x ∈ U (src h s) ∧ x ∈ U (tgt h s) :=
        hco.imp fun _ h => ⟨h.2, h.1, h.2⟩
      have e : nextEdge h (tgt h s)
          = mk1 h.cover (tgt h s) (src h s) (hco.imp fun _ h => ⟨h.2, h.1⟩) :=
        Subtype.ext (funext fun k => by fin_cases k; exacts [rfl, h1.symm])
      have e' : mk1 h.cover (src h s) (tgt h s) hco = s := edge_eta s
      have h2 : Finsupp.single s g + Finsupp.single (nextEdge h (tgt h s)) g
          = h.cover.boundary G 1 (Finsupp.single (mk2 h.cover (tgt h s) (src h s) (tgt h s) hx) g)
            + Finsupp.single (mk1 h.cover (tgt h s) (tgt h s) (hco.imp fun _ h => ⟨h.2, h.2⟩)) g := by
        rw [bd1c, e', e]
        abel
      rw [c2 h1]
      simp only [Pi.neg_apply, Finsupp.single_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [hsum, h2]
      exact AddSubgroup.add_mem _ ⟨_, rfl⟩ (hloop _ _)

omit [Fintype (ZMod n)] in
open Classical in
/-- For a cycle all coefficients agree. -/
theorem coef_const {z : h.cover.Chain G 1} (hz : h.cover.boundary G 0 z = 0) (i : ZMod n) :
    coef h G z i = coef h G z 0 := by
  have key : ∀ (y : h.cover.Chain G 1) (j : ZMod n),
      h.cover.boundary G 0 y (mk0 h.cover (j + 1) (vert (j + 1) h))
        = coef h G y j - coef h G y (j + 1) := by
    intro y j
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, sub_zero]
    | add a b ha hb =>
      rw [map_add, map_add, Finsupp.add_apply, ha, hb, Pi.add_apply, Pi.add_apply]
      abel
    | single s g =>
      have hs : ∀ (a : ZMod n) (ha : ∃ x : X, x ∈ U a),
          (Finsupp.single (mk0 h.cover a ha) g : h.cover.Chain G 0)
            (mk0 h.cover (j + 1) (vert (j + 1) h)) = if j + 1 = a then g else 0 := by
        intro a ha
        by_cases h1 : j + 1 = a
        · subst h1
          rw [if_pos rfl]
          exact Finsupp.single_eq_same
        · rw [if_neg h1]
          exact Finsupp.single_eq_of_ne fun h2 => h1 (congrFun (congrArg Subtype.val h2) 0)
      obtain ⟨c1, c2, c3⟩ := coef_single (G := G) h s g
      have e : h.cover.boundary G 0 (Finsupp.single s g) (mk0 h.cover (j + 1) (vert (j + 1) h))
          = (if j + 1 = tgt h s then g else 0) - if j + 1 = src h s then g else 0 := by
        rw [bd0, Finsupp.sub_apply]
        exact congrArg₂ (· - ·) (hs _ _) (hs _ _)
      rw [e]
      rcases h.near (src h s) (tgt h s) (edge_common s) with h1 | h1 | h1
      · rw [c3 h1, h1, sub_self, Pi.zero_apply, Pi.zero_apply, sub_zero]
      · rw [c1 h1, h1, Pi.single_apply, Pi.single_apply]
        simp only [add_left_inj]
      · rw [c2 h1, h1, Pi.neg_apply, Pi.neg_apply, Pi.single_apply, Pi.single_apply]
        simp only [add_left_inj]
        abel
  have hstep : ∀ j : ZMod n, coef h G z (j + 1) = coef h G z j := by
    intro j
    have h1 := key z j
    rw [hz, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  have hall : ∀ m : ℕ, coef h G z (m : ZMod n) = coef h G z 0 := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih => rw [Nat.cast_succ, hstep, ih]
  haveI : NeZero n := ⟨by have := h.four; omega⟩
  rw [← ZMod.natCast_zmod_val i]
  exact hall _

/-- The fundamental cycle. -/
noncomputable def fund (g : G) : h.cover.Chain G 1 := ∑ i, Finsupp.single (nextEdge h i) g

theorem fund_cycle (g : G) : h.cover.boundary G 0 (fund h g) = 0 := by
  let F : ZMod n → h.cover.Chain G 0 := fun i => Finsupp.single (mk0 h.cover i (vert i h)) g
  have e : ∀ i : ZMod n, h.cover.boundary G 0 (Finsupp.single (nextEdge h i) g)
      = F (i + 1) - F i := fun i => bd0 _ _ _
  unfold fund
  rw [map_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) F

theorem weight_fund (c : ZMod n → ZMod n → ℤ) (hc : ∑ i, c i (i + 1) = 1) (g : G) :
    weight G h.cover c (fund h g) = g := by
  have e : ∀ i : ZMod n, weight G h.cover c (Finsupp.single (nextEdge h i) g)
      = c i (i + 1) • g := fun i => weight_single _ _ _ _
  unfold fund
  rw [map_sum, Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul, hc, one_smul]

/-- A cycle of weight zero is a boundary. -/
theorem weight_injective (c : ZMod n → ZMod n → ℤ) (hc : ∑ i, c i (i + 1) = 1)
    (hco : ∀ u v w, (∃ x : X, x ∈ U u ∧ x ∈ U v ∧ x ∈ U w) → c u v + c v w = c u w)
    {z : h.cover.Chain G 1} (hz : h.cover.boundary G 0 z = 0) (hw : weight G h.cover c z = 0) :
    z ∈ (h.cover.boundary G 1).range := by
  have h1 := reduce_chain (G := G) h z
  have h2 : ∑ i, Finsupp.single (nextEdge h i) (coef h G z i) = fund h (coef h G z 0) :=
    Finset.sum_congr rfl fun i _ => by rw [coef_const h hz i]
  rw [h2] at h1
  have h3 := weight_boundary h.cover c hco h1
  rw [map_sub, hw, weight_fund h c hc, zero_sub, neg_eq_zero] at h3
  have h4 : fund h (0 : G) = 0 := by
    unfold fund
    simp only [Finsupp.single_zero, Finset.sum_const_zero]
  rwa [h3, h4, sub_zero] at h1

end Circular

/-! ### The inverse limit -/

section Limit

variable {X : Type} {G : Type} [AddCommGroup G]

theorem mk_eq [TopologicalSpace X] {𝒰 : Cover X} (z w : (𝒰.boundary G 0).ker) :
    (QuotientAddGroup.mk z : 𝒰.H1 G) = QuotientAddGroup.mk w ↔
      (z : 𝒰.Chain G 1) - w ∈ (𝒰.boundary G 1).range := by
  refine (eq_comm.trans QuotientAddGroup.eq).trans ?_
  have e : -w + z = z - w := neg_add_eq_sub _ _
  rw [e] <;> exact Iff.rfl

theorem mapsTo_mk [TopologicalSpace X] {𝒱 𝒰 : Cover X} {π : 𝒱.ι → 𝒰.ι}
    (h : IsRefinement 𝒱 𝒰 π) (z : (𝒱.boundary G 0).ker) {b : 𝒰.H1 G}
    (hb : h.MapsTo G (QuotientAddGroup.mk z) b) :
    b = QuotientAddGroup.mk ⟨cmap G h 1 z, cmap_ker h z.2⟩ := by
  obtain ⟨z', w', h1, h2, rfl⟩ := hb
  rw [mk_eq]
  change (w' : 𝒰.Chain G 1) - cmap G h 1 z ∈ _
  have h3 : (w' : 𝒰.Chain G 1) = cmap G h 1 z' := h1
  rw [h3, ← map_sub]
  exact cmap_range h ((mk_eq _ _).1 h2)

/-- The common refinement of two covers. -/
def meet [TopologicalSpace X] (𝒰 𝒱 : Cover X) : Cover X :=
  ⟨𝒰.ι × 𝒱.ι, fun p => 𝒰.U p.1 ⊓ 𝒱.U p.2, fun x => by
    obtain ⟨i, hi⟩ := 𝒰.covers x
    obtain ⟨j, hj⟩ := 𝒱.covers x
    exact ⟨(i, j), hi, hj⟩⟩

variable [PseudoMetricSpace X]

/-- A circular chain of small open sets that goes once around, measured by the function `cr`. -/
structure Loop (cr : X → X → ℤ) (r : ℝ) where
  n : ℕ
  U : ZMod n → Opens X
  circ : Circular n U
  small : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, dist a b < r / 2
  q : ZMod n → X
  hq : ∀ i, q i ∈ U i
  sum : ∀ [Fintype (ZMod n)], ∑ i, cr (q i) (q (i + 1)) = 1

variable {cr : X → X → ℤ} {r : ℝ}

/-- The winding number of a chain. -/
noncomputable def Loop.wt (G : Type) [AddCommGroup G] (D : Loop cr r) : D.circ.cover.Chain G 1 →+ G :=
  weight G D.circ.cover fun i j => cr (D.q i) (D.q j)

theorem dist_via {a b x : X} (h1 : dist a x < r / 2) (h2 : dist x b < r / 2) : dist a b < r :=
  (dist_triangle a x b).trans_lt (by linarith)

theorem cech_iso (hco : ∀ a b c, dist a b < r → dist b c < r → dist a c < r →
      cr a b + cr b c = cr a c)
    (hex : ∀ 𝒰 : Cover X, ∃ (D : Loop cr r) (π : _), IsRefinement D.circ.cover 𝒰 π) :
    Nonempty (CechH1 X G ≃+ G) := by
  classical
  have hF : ∀ D : Loop cr r, NeZero D.n := fun D => ⟨by have := D.circ.four; omega⟩
  have hbd : ∀ D : Loop cr r, ∀ z ∈ (D.circ.cover.boundary G 1).range, D.wt G z = 0 := by
    intro D z hz
    refine weight_boundary _ _ (fun u v w hx => ?_) hz
    obtain ⟨x, h1, h2, h3⟩ := hx
    exact hco _ _ _ (dist_via (D.small u _ (D.hq u) _ h1) (D.small v _ h2 _ (D.hq v)))
      (dist_via (D.small v _ (D.hq v) _ h2) (D.small w _ h3 _ (D.hq w)))
      (dist_via (D.small u _ (D.hq u) _ h1) (D.small w _ h3 _ (D.hq w)))
  have hinj : ∀ D : Loop cr r, ∀ z, D.circ.cover.boundary G 0 z = 0 → D.wt G z = 0 →
      z ∈ (D.circ.cover.boundary G 1).range := by
    intro D z hz hw
    haveI := hF D
    refine weight_injective D.circ (fun i j => cr (D.q i) (D.q j)) D.sum (fun u v w hx => ?_) hz hw
    obtain ⟨x, h1, h2, h3⟩ := hx
    exact hco _ _ _ (dist_via (D.small u _ (D.hq u) _ h1) (D.small v _ h2 _ (D.hq v)))
      (dist_via (D.small v _ (D.hq v) _ h2) (D.small w _ h3 _ (D.hq w)))
      (dist_via (D.small u _ (D.hq u) _ h1) (D.small w _ h3 _ (D.hq w)))
  have hnat : ∀ (D' D : Loop cr r) (π : D'.circ.cover.ι → D.circ.cover.ι)
      (h : IsRefinement D'.circ.cover D.circ.cover π) (z),
      D'.circ.cover.boundary G 0 z = 0 → D.wt G (cmap G h 1 z) = D'.wt G z := by
    intro D' D π h z hz
    refine weight_natural h _ _ (fun u => cr (D'.q u) (D.q (π u))) (fun u v hx => ?_) hz
    obtain ⟨x, h1, h2⟩ := hx
    have a1 := D'.small u _ (D'.hq u) _ h1
    have a2 := D'.small v _ (D'.hq v) _ h2
    have a3 := D.small (π u) _ (D.hq (π u)) _ (h u h1)
    have a4 := D.small (π v) _ (D.hq (π v)) _ (h v h2)
    have b2 := a2
    have b3 := a3
    have b4 := a4
    rw [dist_comm] at b2 b3 b4
    exact (hco _ _ _ (dist_via a1 b2) (dist_via a2 b4) (dist_via a1 b4)).trans
      (hco _ _ _ (dist_via a1 b3) (dist_via a3 b4) (dist_via a1 b4)).symm
  -- a cycle of each weight
  have hfund : ∀ (D : Loop cr r) (g : G), ∃ e : (D.circ.cover.boundary G 0).ker,
      D.wt G (e : D.circ.cover.Chain G 1) = g := by
    intro D g
    haveI := hF D
    exact ⟨⟨fund D.circ g, fund_cycle D.circ g⟩, weight_fund D.circ _ D.sum g⟩
  choose e he using hfund
  choose D π hπ using hex
  let D₀ : Loop cr r := D ⟨Unit, fun _ => ⊤, fun x => ⟨(), trivial⟩⟩
  let w₀ : D₀.circ.cover.H1 G →+ G := QuotientAddGroup.lift _
    ((D₀.wt G).comp (D₀.circ.cover.boundary G 0).ker.subtype) fun z hz => hbd D₀ _ hz
  have hw₀ : ∀ z, w₀ (QuotientAddGroup.mk z) = D₀.wt G (z : D₀.circ.cover.Chain G 1) :=
    fun z => rfl
  let Ψ : CechH1 X G →+ G := w₀.comp
    ((Pi.evalAddMonoidHom (fun 𝒰 : Cover X => 𝒰.H1 G) D₀.circ.cover).comp (CechH1 X G).subtype)
  have hΨ : ∀ c, Ψ c = w₀ ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) D₀.circ.cover) := fun c => rfl
  refine ⟨AddEquiv.ofBijective Ψ ⟨(injective_iff_map_eq_zero Ψ).2 fun c hc => ?_, fun g => ?_⟩⟩
  · refine Subtype.ext (funext fun 𝒰 => ?_)
    let M := meet D₀.circ.cover 𝒰
    let E := D M
    have r1 : IsRefinement E.circ.cover D₀.circ.cover (fun i => (π M i).1) :=
      fun i => (hπ M i).trans inf_le_left
    have r2 : IsRefinement E.circ.cover 𝒰 (fun i => (π M i).2) :=
      fun i => (hπ M i).trans inf_le_right
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective
      ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) E.circ.cover)
    have m1 : r1.MapsTo G ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) E.circ.cover)
        ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) D₀.circ.cover) := c.2 _ _ _ r1
    have m2 : r2.MapsTo G ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) E.circ.cover)
        ((c : ∀ 𝒰 : Cover X, 𝒰.H1 G) 𝒰) := c.2 _ _ _ r2
    rw [← hz] at m1 m2
    have h1 : E.wt G (z : E.circ.cover.Chain G 1) = 0 := by
      have h0 := hΨ c
      rw [hc, mapsTo_mk r1 z m1, hw₀] at h0
      exact (hnat E D₀ _ r1 _ z.2).symm.trans h0.symm
    have h2 := cmap_range r2 (hinj E _ z.2 h1)
    rw [mapsTo_mk r2 z m2]
    refine (mk_eq _ 0).2 ?_
    change cmap G r2 1 z - 0 ∈ _
    rwa [sub_zero]
  · let c : ∀ 𝒰 : Cover X, 𝒰.H1 G := fun 𝒰 =>
      QuotientAddGroup.mk ⟨cmap G (hπ 𝒰) 1 (e (D 𝒰) g), cmap_ker (hπ 𝒰) (e (D 𝒰) g).2⟩
    have hc : c ∈ CechH1 X G := by
      change ∀ (𝒱 𝒰 : Cover X) (ρ : 𝒱.ι → 𝒰.ι) (h : IsRefinement 𝒱 𝒰 ρ), h.MapsTo G (c 𝒱) (c 𝒰)
      intro 𝒱 𝒰 ρ h
      refine ⟨⟨cmap G (hπ 𝒱) 1 (e (D 𝒱) g), cmap_ker (hπ 𝒱) (e (D 𝒱) g).2⟩, ⟨cmap G h 1 (cmap G (hπ 𝒱) 1 (e (D 𝒱) g)),
        cmap_ker h (cmap_ker (hπ 𝒱) (e (D 𝒱) g).2)⟩, rfl, rfl, (mk_eq _ _).2 ?_⟩
      change cmap G h 1 (cmap G (hπ 𝒱) 1 (e (D 𝒱) g)) - cmap G (hπ 𝒰) 1 (e (D 𝒰) g) ∈ _
      let M := meet (D 𝒱).circ.cover (D 𝒰).circ.cover
      have r1 : IsRefinement (D M).circ.cover (D 𝒱).circ.cover (fun i => (π M i).1) :=
        fun i => (hπ M i).trans inf_le_left
      have r2 : IsRefinement (D M).circ.cover (D 𝒰).circ.cover (fun i => (π M i).2) :=
        fun i => (hπ M i).trans inf_le_right
      -- both fundamental cycles come from the common refinement
      have key : ∀ (E : Loop cr r) (ρ : (D M).circ.cover.ι → E.circ.cover.ι)
          (r' : IsRefinement (D M).circ.cover E.circ.cover ρ),
          (e E g : E.circ.cover.Chain G 1) - cmap G r' 1 (e (D M) g) ∈
            (E.circ.cover.boundary G 1).range := by
        intro E ρ r'
        refine hinj E _ ?_ ?_
        · rw [map_sub, cmap_ker r' (e (D M) g).2, sub_zero]
          exact (e E g).2
        · rw [map_sub, hnat _ _ _ r' _ (e (D M) g).2, he, he, sub_self]
      have k1 := cmap_range h (cmap_range (hπ 𝒱) (key _ _ r1))
      have k2 := cmap_range (hπ 𝒰) (key _ _ r2)
      have k3 := contiguous (refine_comp (refine_comp r1 (hπ 𝒱)) h) (refine_comp r2 (hπ 𝒰))
        (e (D M) g).2
      rw [map_sub, map_sub, cmap_comp r1 (hπ 𝒱), cmap_comp (refine_comp r1 (hπ 𝒱)) h] at k1
      rw [map_sub, cmap_comp r2 (hπ 𝒰)] at k2
      have := AddSubgroup.sub_mem _ (AddSubgroup.add_mem _ k1 k3) k2
      convert this using 1
      abel
    refine ⟨⟨c, hc⟩, ?_⟩
    rw [hΨ]
    change D₀.wt G (cmap G (hπ D₀.circ.cover) 1 (e (D D₀.circ.cover) g)) = g
    rw [hnat _ _ _ (hπ D₀.circ.cover) _ (e (D D₀.circ.cover) g).2, he]

end Limit

/-! ### Arcs of a circle -/

section Arcs

variable (T : ℝ) (n : ℕ)

theorem coe_norm_le (hT : 0 < T) (x : ℝ) : ‖(x : AddCircle T)‖ ≤ |x| := by
  have h := round_le (T⁻¹ * x) 0
  rw [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hT)] at h
  rw [AddCircle.norm_eq' T hT]
  exact (mul_le_mul_of_nonneg_left h hT.le).trans_eq (mul_inv_cancel_left₀ hT.ne' _)

variable [NeZero n]

/-- The `n` equidistant points of the circle. -/
noncomputable def pt : ZMod n →+ AddCircle T :=
  ZMod.lift n ⟨zmultiplesHom (AddCircle T) ((T / n : ℝ) : AddCircle T), by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    change ((n : ℕ) : ℤ) • ((T / n : ℝ) : AddCircle T) = 0
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn,
      AddCircle.coe_period]⟩

theorem pt_int (m : ℤ) : pt T n (m : ZMod n) = ((m * (T / n) : ℝ) : AddCircle T) := by
  unfold pt
  rw [ZMod.lift_coe]
  change m • ((T / n : ℝ) : AddCircle T) = _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem pt_nat (m : ℕ) : pt T n (m : ZMod n) = ((m * (T / n) : ℝ) : AddCircle T) := by
  have h := pt_int T n m
  rwa [Int.cast_natCast, Int.cast_natCast] at h

theorem pt_near (hT : 0 < T) {d : ZMod n} (h : ‖pt T n d‖ < 3 / 2 * (T / n)) :
    d = 0 ∨ d = 1 ∨ d = -1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : 0 < T / n := div_pos hT hn
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective d
  rw [pt_int, AddCircle.norm_eq] at h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round (T⁻¹ * (m * (T / n))) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = m - k * n := ⟨_, rfl⟩
  have e : (m : ℝ) * (T / n) - k * T = (j : ℝ) * (T / n) := by
    have e0 : (n : ℝ) * (T / n) = T := mul_div_cancel₀ _ hn.ne'
    rw [hj, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℝ) * e0
  rw [← hk, e, abs_mul, abs_of_pos hp] at h
  have h2 : |(j : ℝ)| < 3 / 2 := lt_of_mul_lt_mul_right h hp.le
  have h3 : |j| < 2 := by
    have h4 : ((|j| : ℤ) : ℝ) < 2 := by
      rw [Int.cast_abs]
      linarith
    exact_mod_cast h4
  have h5 : (m : ZMod n) = (j : ZMod n) := by
    rw [hj, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
  rw [abs_lt] at h3
  have h6 : j = 0 ∨ j = 1 ∨ j = -1 := by omega
  rw [h5]
  rcases h6 with rfl | rfl | rfl
  · exact Or.inl Int.cast_zero
  · exact Or.inr (Or.inl Int.cast_one)
  · exact Or.inr (Or.inr (by rw [Int.cast_neg, Int.cast_one]))

theorem pt_cover (hT : 0 < T) (x : AddCircle T) : ∃ i, ‖x - pt T n i‖ < 3 / 4 * (T / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : 0 < T / n := div_pos hT hn
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples T) x
  refine ⟨((round (x / (T / n)) : ℤ) : ZMod n), ?_⟩
  rw [pt_int]
  change ‖((x - round (x / (T / n)) * (T / n) : ℝ) : AddCircle T)‖ < _
  refine (coe_norm_le T hT _).trans_lt ?_
  have e : x - round (x / (T / n)) * (T / n) = (x / (T / n) - round (x / (T / n))) * (T / n) := by
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [e, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (abs_sub_round (x / (T / n))) hp.le).trans_lt (by linarith)

variable {X : Type} [TopologicalSpace X]

/-- The preimages of the arcs. -/
noncomputable def arcs {θ : X → AddCircle T} (hθ : Continuous θ) (i : ZMod n) : Opens X :=
  ⟨{p | ‖θ p - pt T n i‖ < 3 / 4 * (T / n)},
    isOpen_lt (hθ.sub continuous_const).norm continuous_const⟩

theorem arcs_circular (hT : 0 < T) (hn4 : 4 ≤ n) {θ : X → AddCircle T} (hθ : Continuous θ)
    (hs : Function.Surjective θ) : Circular n (arcs T n hθ) where
  four := hn4
  covers x := pt_cover T n hT (θ x)
  near i j h := by
    obtain ⟨x, h1, h2⟩ := h
    have h1' : ‖θ x - pt T n i‖ < 3 / 4 * (T / n) := h1
    have h2' : ‖θ x - pt T n j‖ < 3 / 4 * (T / n) := h2
    have e : pt T n (j - i) = (θ x - pt T n i) - (θ x - pt T n j) := by
      rw [map_sub]
      abel
    have h3 : ‖pt T n (j - i)‖ < 3 / 2 * (T / n) := by
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    rcases pt_near T n hT h3 with h4 | h4 | h4
    · exact Or.inl (sub_eq_zero.1 h4)
    · exact Or.inr (Or.inl (by linear_combination h4))
    · exact Or.inr (Or.inr (by linear_combination -h4))
  next i := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hp : 0 < T / n := div_pos hT hn
    obtain ⟨x, hx⟩ := hs (pt T n i + ((T / n / 2 : ℝ) : AddCircle T))
    have h1 : pt T n 1 = ((T / n : ℝ) : AddCircle T) := by
      have h := pt_nat T n 1
      rwa [Nat.cast_one, Nat.cast_one, one_mul] at h
    refine ⟨x, ?_, ?_⟩
    · change ‖θ x - pt T n i‖ < _
      rw [hx, add_sub_cancel_left]
      refine (coe_norm_le T hT _).trans_lt ?_
      rw [abs_of_pos (by linarith)]
      linarith
    · change ‖θ x - pt T n (i + 1)‖ < _
      have e : θ x - pt T n (i + 1) = ((T / n / 2 - T / n : ℝ) : AddCircle T) := by
        rw [hx, map_add, h1, AddCircle.coe_sub]
        abel
      rw [e]
      refine (coe_norm_le T hT _).trans_lt ?_
      rw [abs_of_neg (by linarith)]
      linarith

end Arcs

/-! ### The Warsaw circle -/

/-- First coordinate of the loop that approximates the Warsaw circle. -/
noncomputable def PX (δ t : ℝ) : ℝ :=
  min (max (t - 3) 0) (1 - δ) - max (t - (6 - δ + Real.sin 1)) 0

/-- Second coordinate of the loop. -/
noncomputable def PY (δ t : ℝ) : ℝ :=
  min t 3 - 3 + Real.sin (1 / (min (max (t - 3) 0) (1 - δ) + δ))
    - min (max (t - (4 - δ)) 0) (2 + Real.sin 1)

/-- The length of the loop. -/
noncomputable def per (δ : ℝ) : ℝ := 7 - 2 * δ + Real.sin 1

section Loop

variable {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hδ : Real.sin (1 / δ) = 1)
include h0 h1

omit h0 in
include hδ in
theorem reg1 {t : ℝ} (ht : t ≤ 3) : PX δ t = 0 ∧ PY δ t = t - 2 := by
  have s1 := Real.neg_one_le_sin 1
  have e1 : max (t - 3) 0 = 0 := max_eq_right (by linarith)
  have e2 : min 0 (1 - δ) = 0 := min_eq_left (by linarith)
  have e3 : max (t - (6 - δ + Real.sin 1)) 0 = 0 := max_eq_right (by linarith)
  have e4 : min t 3 = t := min_eq_left ht
  have e5 : max (t - (4 - δ)) 0 = 0 := max_eq_right (by linarith)
  have e6 : min 0 (2 + Real.sin 1) = 0 := min_eq_left (by linarith)
  unfold PX PY
  rw [e1, e2, e3, e4, e5, e6, zero_add, hδ]
  constructor <;> ring

omit h0 in
theorem reg2 {t : ℝ} (ht : 3 ≤ t) (ht' : t ≤ 4 - δ) :
    PX δ t = t - 3 ∧ PY δ t = Real.sin (1 / (t - 3 + δ)) := by
  have s1 := Real.neg_one_le_sin 1
  have e1 : max (t - 3) 0 = t - 3 := max_eq_left (by linarith)
  have e2 : min (t - 3) (1 - δ) = t - 3 := min_eq_left (by linarith)
  have e3 : max (t - (6 - δ + Real.sin 1)) 0 = 0 := max_eq_right (by linarith)
  have e4 : min t 3 = 3 := min_eq_right ht
  have e5 : max (t - (4 - δ)) 0 = 0 := max_eq_right (by linarith)
  have e6 : min 0 (2 + Real.sin 1) = 0 := min_eq_left (by linarith)
  unfold PX PY
  rw [e1, e2, e3, e4, e5, e6, sub_self, zero_add, sub_zero, sub_zero]
  exact ⟨rfl, rfl⟩

theorem reg3 {t : ℝ} (ht : 4 - δ ≤ t) (ht' : t ≤ 6 - δ + Real.sin 1) :
    PX δ t = 1 - δ ∧ PY δ t = Real.sin 1 - (t - (4 - δ)) := by
  have e1 : max (t - 3) 0 = t - 3 := max_eq_left (by linarith)
  have e2 : min (t - 3) (1 - δ) = 1 - δ := min_eq_right (by linarith)
  have e3 : max (t - (6 - δ + Real.sin 1)) 0 = 0 := max_eq_right (by linarith)
  have e4 : min t 3 = 3 := min_eq_right (by linarith)
  have e5 : max (t - (4 - δ)) 0 = t - (4 - δ) := max_eq_left (by linarith)
  have e6 : min (t - (4 - δ)) (2 + Real.sin 1) = t - (4 - δ) := min_eq_left (by linarith)
  unfold PX PY
  rw [e1, e2, e3, e4, e5, e6, sub_add_cancel, div_one, sub_self, zero_add, sub_zero]
  exact ⟨rfl, rfl⟩

theorem reg4 {t : ℝ} (ht : 6 - δ + Real.sin 1 ≤ t) : PX δ t = per δ - t ∧ PY δ t = -2 := by
  have s1 := Real.neg_one_le_sin 1
  have e1 : max (t - 3) 0 = t - 3 := max_eq_left (by linarith)
  have e2 : min (t - 3) (1 - δ) = 1 - δ := min_eq_right (by linarith)
  have e3 : max (t - (6 - δ + Real.sin 1)) 0 = t - (6 - δ + Real.sin 1) :=
    max_eq_left (by linarith)
  have e4 : min t 3 = 3 := min_eq_right (by linarith)
  have e5 : max (t - (4 - δ)) 0 = t - (4 - δ) := max_eq_left (by linarith)
  have e6 : min (t - (4 - δ)) (2 + Real.sin 1) = 2 + Real.sin 1 := min_eq_right (by linarith)
  unfold PX PY per
  rw [e1, e2, e3, e4, e5, e6, sub_add_cancel, div_one]
  constructor <;> ring

include hδ

theorem vals (t : ℝ) :
    (t ≤ 3 ∧ PX δ t = 0 ∧ PY δ t = t - 2) ∨
    (3 < t ∧ t < 4 - δ ∧ PX δ t = t - 3 ∧ -1 ≤ PY δ t) ∨
    (4 - δ ≤ t ∧ t < 6 - δ + Real.sin 1 ∧ PX δ t = 1 - δ ∧
      PY δ t = Real.sin 1 - (t - (4 - δ))) ∨
    (6 - δ + Real.sin 1 ≤ t ∧ PX δ t = per δ - t ∧ PY δ t = -2) := by
  rcases le_or_gt t 3 with h | h
  · exact Or.inl ⟨h, reg1 h1 hδ h⟩
  rcases lt_or_ge t (4 - δ) with h' | h'
  · obtain ⟨a, b⟩ := reg2 h1 h.le h'.le
    exact Or.inr (Or.inl ⟨h, h', a, by rw [b]; exact Real.neg_one_le_sin _⟩)
  rcases lt_or_ge t (6 - δ + Real.sin 1) with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨h', h'', reg3 h0 h1 h' h''.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h'', reg4 h0 h1 h''⟩))

theorem loop_inj {t t' : ℝ} (ht : t < per δ) (ht' : t' < per δ) (hx : PX δ t = PX δ t')
    (hy : PY δ t = PY δ t') : t = t' := by
  rcases vals h0 h1 hδ t with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩ <;>
  rcases vals h0 h1 hδ t' with ⟨d, e, f⟩ | ⟨d, d', e, f⟩ | ⟨d, d', e, f⟩ | ⟨d, e, f⟩ <;>
  linarith

theorem exists_param {p : ℝ × ℝ} (hp : p ∈ warsawCircle) :
    ∃ t, 0 ≤ t ∧ t < per δ ∧ max (p.1 - δ) 0 = PX δ t ∧ p.2 = PY δ t := by
  have s1 := Real.neg_one_le_sin 1
  have hper : per δ = 7 - 2 * δ + Real.sin 1 := rfl
  rcases hp with ⟨x0, x1, y⟩ | ⟨x0, y0, y1⟩ | ⟨x0, x1, y⟩ | ⟨x1, y0, y1⟩
  · have y0 := Real.neg_one_le_sin (1 / p.1)
    have y1 := Real.sin_le_one (1 / p.1)
    rcases le_total p.1 δ with h | h
    · obtain ⟨a, b⟩ := reg1 (t := p.2 + 2) h1 hδ (by linarith)
      exact ⟨p.2 + 2, by linarith, by linarith, by rw [a, max_eq_right (by linarith)],
        by rw [b]; ring⟩
    · obtain ⟨a, b⟩ := reg2 (t := 3 + (p.1 - δ)) h1 (by linarith) (by linarith)
      refine ⟨3 + (p.1 - δ), by linarith, by linarith, ?_, ?_⟩
      · rw [a, max_eq_left (by linarith)]
        ring
      · rw [b, y]
        congr 2
        ring
  · obtain ⟨a, b⟩ := reg1 (t := p.2 + 2) h1 hδ (by linarith)
    exact ⟨p.2 + 2, by linarith, by linarith, by rw [a, max_eq_right (by linarith)],
      by rw [b]; ring⟩
  · rcases le_total p.1 δ with h | h
    · obtain ⟨a, b⟩ := reg1 (t := 0) h1 hδ (by norm_num)
      exact ⟨0, le_rfl, by linarith, by rw [a, max_eq_right (by linarith)], by rw [b, y]; ring⟩
    · rcases h.eq_or_lt with h' | h'
      · obtain ⟨a, b⟩ := reg1 (t := 0) h1 hδ (by norm_num)
        exact ⟨0, le_rfl, by linarith, by rw [a, max_eq_right (by linarith)], by rw [b, y]; ring⟩
      · obtain ⟨a, b⟩ := reg4 (t := per δ - (p.1 - δ)) h0 h1 (by linarith)
        refine ⟨per δ - (p.1 - δ), by linarith, by linarith, ?_, by rw [b, y]⟩
        rw [a, max_eq_left (by linarith)]
        ring
  · obtain ⟨a, b⟩ := reg3 (t := Real.sin 1 - p.2 + (4 - δ)) h0 h1 (by linarith) (by linarith)
    refine ⟨Real.sin 1 - p.2 + (4 - δ), by linarith, by linarith, ?_, ?_⟩
    · rw [a, x1, max_eq_left (by linarith)]
    · rw [b]
      ring

theorem exists_point {t : ℝ} (ht : 0 ≤ t) (ht' : t < per δ) :
    ∃ p ∈ warsawCircle, max (p.1 - δ) 0 = PX δ t ∧ p.2 = PY δ t := by
  have hper : per δ = 7 - 2 * δ + Real.sin 1 := rfl
  rcases vals h0 h1 hδ t with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩
  · refine ⟨(0, t - 2), Or.inr (Or.inl ⟨rfl, ?_, ?_⟩), ?_, c.symm⟩
    · change -2 ≤ t - 2
      linarith
    · change t - 2 ≤ 1
      linarith
    · rw [b]
      change max (0 - δ) 0 = 0
      exact max_eq_right (by linarith)
  · refine ⟨(t - 3 + δ, Real.sin (1 / (t - 3 + δ))), Or.inl ⟨?_, ?_, rfl⟩, ?_,
      (reg2 h1 a.le a'.le).2.symm⟩
    · change 0 < t - 3 + δ
      linarith
    · change t - 3 + δ ≤ 1
      linarith
    · rw [b]
      change max (t - 3 + δ - δ) 0 = t - 3
      rw [add_sub_cancel_right]
      exact max_eq_left (by linarith)
  · refine ⟨(1, Real.sin 1 - (t - (4 - δ))), Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)), ?_, c.symm⟩
    · change -2 ≤ Real.sin 1 - (t - (4 - δ))
      linarith
    · change Real.sin 1 - (t - (4 - δ)) ≤ Real.sin 1
      linarith
    · rw [b]
      change max (1 - δ) 0 = 1 - δ
      exact max_eq_left (by linarith)
  · refine ⟨(per δ - t + δ, -2), Or.inr (Or.inr (Or.inl ⟨?_, ?_, rfl⟩)), ?_, c.symm⟩
    · change 0 ≤ per δ - t + δ
      linarith
    · change per δ - t + δ ≤ 1
      linarith
    · rw [b]
      change max (per δ - t + δ - δ) 0 = per δ - t
      rw [add_sub_cancel_right]
      exact max_eq_left (by linarith)

end Loop

/-- Which half of the bottom a point lies on. -/
noncomputable def chi (p : ℝ × ℝ) : ℤ := if p.1 ≤ 1 / 2 then 1 else 0

/-- The integer function that counts passages through the middle of the bottom. -/
noncomputable def cr (a b : warsawCircle) : ℤ :=
  if a.1.2 < -3 / 2 ∧ b.1.2 < -3 / 2 then chi b.1 - chi a.1 else 0

/-- The step function along the loop. -/
noncomputable def stp (δ t : ℝ) : ℤ := if 13 / 2 - δ + Real.sin 1 ≤ t then 1 else 0

theorem gate {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hδ : Real.sin (1 / δ) = 1) {t : ℝ}
    {p : ℝ × ℝ} (hx : max (p.1 - δ) 0 = PX δ t) (hy : p.2 = PY δ t) :
    (t < 1 / 2 ∧ p.2 < -3 / 2 ∧ chi p = 1 ∧ stp δ t = 0) ∨
    (1 / 2 ≤ t ∧ t ≤ 11 / 2 - δ + Real.sin 1 ∧ ¬ p.2 < -3 / 2 ∧ stp δ t = 0) ∨
    (11 / 2 - δ + Real.sin 1 < t ∧ p.2 < -3 / 2 ∧ chi p = stp δ t) := by
  have s1 := Real.neg_one_le_sin 1
  have hper : per δ = 7 - 2 * δ + Real.sin 1 := rfl
  have l1 := le_max_left (p.1 - δ) 0
  have l2 : 0 < max (p.1 - δ) 0 → max (p.1 - δ) 0 = p.1 - δ := fun h =>
    (max_choice (p.1 - δ) 0).resolve_right h.ne'
  unfold chi stp
  rcases vals h0 h1 hδ t with ⟨a, b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, a', b, c⟩ | ⟨a, b, c⟩
  · rw [hx, b] at l1
    rcases lt_or_ge t (1 / 2) with h | h
    · exact Or.inl ⟨h, by linarith, if_pos (by linarith), if_neg (by linarith)⟩
    · exact Or.inr (Or.inl ⟨h, by linarith, by linarith, if_neg (by linarith)⟩)
  · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, if_neg (by linarith)⟩)
  · rcases le_or_gt t (11 / 2 - δ + Real.sin 1) with h | h
    · exact Or.inr (Or.inl ⟨by linarith, h, by linarith, if_neg (by linarith)⟩)
    · rw [hx, b] at l2
      have l3 := l2 (by linarith)
      exact Or.inr (Or.inr ⟨h, by linarith, by
        rw [if_neg (by linarith), if_neg (by linarith)]⟩)
  · refine Or.inr (Or.inr ⟨by linarith, by linarith, ?_⟩)
    rw [hx, b] at l1 l2
    rcases le_or_gt (13 / 2 - δ + Real.sin 1) t with h | h
    · rw [if_pos h, if_pos (by linarith)]
    · have l3 := l2 (by linarith)
      rw [if_neg (not_le.2 h), if_neg (by linarith)]

theorem cr_step {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hδ : Real.sin (1 / δ) = 1) {t t' : ℝ}
    (htt : t ≤ t') (htt' : t' < t + 1 / 4) {p p' : warsawCircle}
    (hx : max (p.1.1 - δ) 0 = PX δ t) (hy : p.1.2 = PY δ t)
    (hx' : max (p'.1.1 - δ) 0 = PX δ t') (hy' : p'.1.2 = PY δ t') :
    cr p p' = stp δ t' - stp δ t := by
  have s1 := Real.neg_one_le_sin 1
  unfold cr
  rcases gate h0 h1 hδ hx hy with ⟨a, b, c, d⟩ | ⟨a, a', b, d⟩ | ⟨a, b, c⟩ <;>
  rcases gate h0 h1 hδ hx' hy' with ⟨a2, b2, c2, d2⟩ | ⟨a2, a2', b2, d2⟩ | ⟨a2, b2, c2⟩
  · rw [if_pos (And.intro b b2), c, c2, d, d2, sub_self, sub_self]
  · rw [if_neg (not_and_of_not_right _ b2), d, d2, sub_self]
  · exact absurd htt' (by linarith)
  · exact absurd htt (by linarith)
  · rw [if_neg (not_and_of_not_left _ b), d, d2, sub_self]
  · have h3 : stp δ t' = 0 := if_neg (by linarith)
    rw [if_neg (not_and_of_not_left _ b), d, h3, sub_self]
  · exact absurd htt (by linarith)
  · exact absurd htt (by linarith)
  · rw [if_pos (And.intro b b2), c, c2]

theorem coords (u v : warsawCircle) :
    |u.1.1 - v.1.1| ≤ dist u v ∧ |u.1.2 - v.1.2| ≤ dist u v := by
  have e : dist u v = max (dist u.1.1 v.1.1) (dist u.1.2 v.1.2) := rfl
  rw [e, Real.dist_eq, Real.dist_eq]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem side {u : ℝ × ℝ} (hu : u ∈ warsawCircle) (h : -2 < u.2) (h' : u.2 < -3 / 2) :
    u.1 = 0 ∨ u.1 = 1 := by
  rcases hu with ⟨_, _, y⟩ | ⟨x, _, _⟩ | ⟨_, _, y⟩ | ⟨x, _, _⟩
  · have := Real.neg_one_le_sin (1 / u.1)
    exact absurd h' (by linarith)
  · exact Or.inl x
  · exact absurd h (by linarith)
  · exact Or.inr x

theorem cr_zero {u v w : warsawCircle} (h1 : dist u v < 1 / 4) (h2 : dist u w < 1 / 4)
    (h3 : dist v w < 1 / 4) (hw : ¬ w.1.2 < -3 / 2) : cr u v = 0 := by
  have a1 := abs_lt.1 ((coords u v).1.trans_lt h1)
  have a2 := abs_lt.1 ((coords u w).2.trans_lt h2)
  have a3 := abs_lt.1 ((coords v w).2.trans_lt h3)
  unfold cr
  split_ifs with h
  · unfold chi
    rcases side u.2 (by linarith [a2.1]) h.1 with hu | hu <;>
    rcases side v.2 (by linarith [a3.1]) h.2 with hv | hv
    · rw [hu, hv, sub_self]
    · exact absurd a1.1 (by rw [hu, hv]; norm_num)
    · exact absurd a1.2 (by rw [hu, hv]; norm_num)
    · rw [hu, hv, sub_self]
  · rfl

theorem cr_add (a b c : warsawCircle) (h1 : dist a b < 1 / 4) (h2 : dist b c < 1 / 4)
    (h3 : dist a c < 1 / 4) : cr a b + cr b c = cr a c := by
  by_cases ha : a.1.2 < -3 / 2
  · by_cases hb : b.1.2 < -3 / 2
    · by_cases hc : c.1.2 < -3 / 2
      · unfold cr
        rw [if_pos (And.intro ha hb), if_pos (And.intro hb hc), if_pos (And.intro ha hc)]
        ring
      · have e1 : cr b c = 0 := if_neg (not_and_of_not_right _ hc)
        have e2 : cr a c = 0 := if_neg (not_and_of_not_right _ hc)
        rw [cr_zero h1 h3 h2 hc, e1, e2, add_zero]
    · have e1 : cr b c = 0 := if_neg (not_and_of_not_left _ hb)
      have e2 : cr a b = 0 := if_neg (not_and_of_not_right _ hb)
      rw [cr_zero h3 h1 (by rwa [dist_comm]) hb, e1, e2, add_zero]
  · have e1 : cr a b = 0 := if_neg (not_and_of_not_left _ ha)
    have e2 : cr a c = 0 := if_neg (not_and_of_not_left _ ha)
    rw [cr_zero (w := a) h2 (by rwa [dist_comm]) (by rwa [dist_comm]) ha, e1, e2, add_zero]

theorem warsaw_compact : IsCompact warsawCircle := by
  have hcont : Continuous fun x : ℝ => x * Real.sin (1 / x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · change Filter.Tendsto _ _ (nhds (0 * Real.sin (1 / 0)))
      rw [zero_mul]
      refine squeeze_zero_norm (a := fun x : ℝ => |x|) (fun x => ?_) ?_
      · change ‖x * Real.sin (1 / x)‖ ≤ |x|
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      · have h : Filter.Tendsto (fun x : ℝ => |x|) (nhds 0) (nhds |(0 : ℝ)|) :=
          continuous_abs.tendsto 0
        rwa [abs_zero] at h
    · have c1 : ContinuousAt (fun x : ℝ => 1 / x) x := continuousAt_const.div continuousAt_id hx
      have c2 : ContinuousAt (fun x : ℝ => Real.sin (1 / x)) x :=
        Real.continuous_sin.continuousAt.comp c1
      exact continuousAt_id.mul c2
  have hset : warsawCircle = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 1) ∩
      ({p : ℝ × ℝ | p.1 * p.2 = p.1 * Real.sin (1 / p.1)} ∪
        ({p : ℝ × ℝ | p.2 = -2} ∪ ({p : ℝ × ℝ | p.1 = 1} ∩ {p : ℝ × ℝ | p.2 ≤ Real.sin 1}))) := by
    ext p
    have s2 := Real.sin_le_one 1
    constructor
    · rintro (⟨x0, x1, y⟩ | ⟨x0, y0, y1⟩ | ⟨x0, x1, y⟩ | ⟨x1, y0, y1⟩)
      · have y0 := Real.neg_one_le_sin (1 / p.1)
        have y1 := Real.sin_le_one (1 / p.1)
        exact ⟨⟨⟨x0.le, x1⟩, ⟨by linarith, by linarith⟩⟩, Or.inl (congrArg (p.1 * ·) y)⟩
      · refine ⟨⟨⟨x0.ge, by linarith⟩, ⟨y0, y1⟩⟩, Or.inl ?_⟩
        change p.1 * p.2 = p.1 * Real.sin (1 / p.1)
        rw [x0, zero_mul, zero_mul]
      · exact ⟨⟨⟨x0, x1⟩, ⟨by linarith, by linarith⟩⟩, Or.inr (Or.inl y)⟩
      · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨y0, by linarith⟩⟩, Or.inr (Or.inr ⟨x1, y1⟩)⟩
    · rintro ⟨⟨⟨x0, x1⟩, ⟨y0, y1⟩⟩, h | h | ⟨h, h'⟩⟩
      · rcases x0.eq_or_lt with h2 | h2
        · exact Or.inr (Or.inl ⟨h2.symm, y0, y1⟩)
        · exact Or.inl ⟨h2, x1, mul_left_cancel₀ h2.ne' h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨x0, x1, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, y0, h'⟩))
  rw [hset]
  refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.union ?_ (IsClosed.union ?_
    (IsClosed.inter ?_ ?_)))
  · exact isClosed_eq (continuous_fst.mul continuous_snd) (hcont.comp continuous_fst)
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_eq continuous_fst continuous_const
  · exact isClosed_le continuous_snd continuous_const

/-- There are arbitrarily small `δ` with `sin (1 / δ) = 1`. -/
theorem exists_peak {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ δ < ε ∧ Real.sin (1 / δ) = 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := (one_div_pos.2 hε).trans hk
  have hpi := Real.pi_gt_three
  have h1 : (k : ℝ) < Real.pi / 2 + k * (2 * Real.pi) := by nlinarith
  have h2 : 0 < Real.pi / 2 + k * (2 * Real.pi) := hk0.trans h1
  refine ⟨1 / (Real.pi / 2 + k * (2 * Real.pi)), one_div_pos.2 h2, ?_, ?_⟩
  · rw [div_lt_iff₀ h2]
    exact ((div_lt_iff₀ hε).1 (hk.trans h1)).trans_eq (mul_comm _ _)
  · rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

/-- For small `δ` the Warsaw circle maps onto a circle with small fibres. -/
theorem exists_theta {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) (hδ : Real.sin (1 / δ) = 1) :
    ∃ (γ : AddCircle (per δ) → ℝ × ℝ) (θ : warsawCircle → AddCircle (per δ)),
      (∀ ε > 0, ∃ η > 0, ∀ ⦃x y⦄, dist x y < η → dist (γ x) (γ y) < ε) ∧ Continuous θ ∧ Function.Surjective θ ∧
      (∀ p : warsawCircle, γ (θ p) = (max (p.1.1 - δ) 0, p.1.2)) ∧
      ∀ t, 0 ≤ t → t ≤ per δ → γ (t : AddCircle (per δ)) = (PX δ t, PY δ t) := by
  have s1 := Real.neg_one_le_sin 1
  have hper : per δ = 7 - 2 * δ + Real.sin 1 := rfl
  haveI hf : Fact (0 < per δ) := ⟨by linarith⟩
  have hv0 := reg1 h1 hδ (t := 0) (by norm_num)
  have hvT := reg4 h0 h1 (t := per δ) (by linarith)
  have hends : ((PX δ 0, PY δ 0) : ℝ × ℝ) = (PX δ (per δ), PY δ (per δ)) := by
    rw [hv0.1, hv0.2, hvT.1, hvT.2, sub_self, zero_sub]
  have hX : Continuous (PX δ) := by
    change Continuous fun t : ℝ =>
      min (max (t - 3) 0) (1 - δ) - max (t - (6 - δ + Real.sin 1)) 0
    fun_prop
  have hY : Continuous (PY δ) := by
    have hd : Continuous fun t : ℝ => min (max (t - 3) 0) (1 - δ) + δ := by fun_prop
    have hd' : ∀ t : ℝ, min (max (t - 3) 0) (1 - δ) + δ ≠ 0 := fun t =>
      (add_pos_of_nonneg_of_pos (le_min (le_max_right _ _) (by linarith)) h0).ne'
    have c1 : Continuous fun t : ℝ => min t 3 - 3 := by fun_prop
    have c2 : Continuous fun t : ℝ => Real.sin (1 / (min (max (t - 3) 0) (1 - δ) + δ)) :=
      Real.continuous_sin.comp (continuous_const.div hd hd')
    have c3 : Continuous fun t : ℝ => min (max (t - (4 - δ)) 0) (2 + Real.sin 1) := by fun_prop
    exact (c1.add c2).sub c3
  let γ : AddCircle (per δ) → ℝ × ℝ := AddCircle.liftIco (per δ) 0 fun t => (PX δ t, PY δ t)
  have hγc : Continuous γ :=
    AddCircle.liftIco_zero_continuous (f := fun t => (PX δ t, PY δ t)) hends (hX.prodMk hY).continuousOn
  have hγv : ∀ t, 0 ≤ t → t < per δ → γ (t : AddCircle (per δ)) = (PX δ t, PY δ t) :=
    fun t ht ht' => AddCircle.liftIco_zero_coe_apply (f := fun t => (PX δ t, PY δ t)) ⟨ht, ht'⟩
  have hrep : ∀ x : AddCircle (per δ), ∃ t : ℝ, 0 ≤ t ∧ t < per δ ∧ (t : AddCircle (per δ)) = x := by
    intro x
    have h := (AddCircle.equivIco (per δ) 0 x).2
    exact ⟨AddCircle.equivIco (per δ) 0 x, h.1, h.2.trans_eq (zero_add _),
      (AddCircle.equivIco (per δ) 0).symm_apply_apply x⟩
  have hinj : Function.Injective γ := by
    intro x y hxy
    obtain ⟨t, a, b, rfl⟩ := hrep x
    obtain ⟨t', a', b', rfl⟩ := hrep y
    rw [hγv t a b, hγv t' a' b'] at hxy
    rw [loop_inj h0 h1 hδ b b' (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)]
  have hθ : ∀ p : warsawCircle, ∃ x, γ x = (max (p.1.1 - δ) 0, p.1.2) := by
    intro p
    obtain ⟨t, a, b, c, d⟩ := exists_param h0 h1 hδ p.2
    exact ⟨t, by rw [hγv t a b, c, d]⟩
  choose θ hθ using hθ
  refine ⟨γ, θ, Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hγc), ?_, ?_, hθ, ?_⟩
  · refine (hγc.isClosedEmbedding hinj).isInducing.continuous_iff.2 ?_
    rw [show γ ∘ θ = fun p : warsawCircle => ((max (p.1.1 - δ) 0, p.1.2) : ℝ × ℝ) from funext hθ]
    fun_prop
  · intro x
    obtain ⟨t, a, b, rfl⟩ := hrep x
    obtain ⟨p, hp, c, d⟩ := exists_point h0 h1 hδ a b
    refine ⟨⟨p, hp⟩, hinj ?_⟩
    rw [hθ, hγv t a b, ← c, ← d]
  · intro t ht ht'
    rcases ht'.eq_or_lt with rfl | h
    · rw [AddCircle.coe_period, ← AddCircle.coe_zero, hγv 0 le_rfl hf.out, hends]
    · exact hγv t ht h

theorem exists_loop (𝒰 : Cover warsawCircle) :
    ∃ (D : Loop cr (1 / 4)) (π : _), IsRefinement D.circ.cover 𝒰 π := by
  haveI : CompactSpace warsawCircle := isCompact_iff_compactSpace.1 warsaw_compact
  obtain ⟨l, hl, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := warsawCircle))
    (c := fun i => (𝒰.U i : Set warsawCircle)) (fun i => (𝒰.U i).isOpen)
    (fun x _ => Set.mem_iUnion.2 (𝒰.covers x))
  obtain ⟨ε, hε, hεl, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ l ∧ ε ≤ 1 / 8 :=
    ⟨min l (1 / 8), lt_min hl (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, h0, hδε, hδ⟩ := exists_peak (half_pos hε)
  have h1 : δ < 1 / 2 := by linarith
  obtain ⟨γ, θ, hγ, hθc, hθs, hγθ, hγv⟩ := exists_theta h0 h1 hδ
  have s1 := Real.neg_one_le_sin 1
  have hper : per δ = 7 - 2 * δ + Real.sin 1 := rfl
  have hTpos : 0 < per δ := by linarith
  obtain ⟨η, hη, hγη⟩ := hγ (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / 2 * per δ / η + 4 * per δ + 4)
  have hq0 : 0 < 3 / 2 * per δ / η := div_pos (mul_pos (by norm_num) hTpos) hη
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) < n := by linarith
    exact_mod_cast this.le
  haveI : NeZero n := ⟨by omega⟩
  have hnpos : (0 : ℝ) < n := by linarith
  have hp : 0 < per δ / n := div_pos hTpos hnpos
  have hp1 : 3 / 2 * (per δ / n) < η := by
    have h2 : 3 / 2 * per δ / η < n := by linarith
    rw [div_lt_iff₀ hη] at h2
    rw [← mul_div_assoc, div_lt_iff₀ hnpos]
    linarith
  have hp2 : per δ / n < 1 / 4 := by
    rw [div_lt_iff₀ hnpos]
    linarith
  have hsmall : ∀ i, ∀ a ∈ arcs (per δ) n hθc i, ∀ b ∈ arcs (per δ) n hθc i, dist a b < ε := by
    intro i a ha b hb
    have ha' : ‖θ a - pt (per δ) n i‖ < 3 / 4 * (per δ / n) := ha
    have hb' : ‖θ b - pt (per δ) n i‖ < 3 / 4 * (per δ / n) := hb
    have h2 : dist (θ a) (θ b) < η := by
      rw [dist_eq_norm, ← sub_sub_sub_cancel_right (θ a) (θ b) (pt (per δ) n i)]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h3 := hγη h2
    rw [hγθ, hγθ, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h3
    have h5 : |max (a.1.1 - δ) 0 - max (b.1.1 - δ) 0| < ε / 2 := h3.1
    have h6 : |a.1.2 - b.1.2| < ε / 2 := h3.2
    have e : dist a b = max (dist a.1.1 b.1.1) (dist a.1.2 b.1.2) := rfl
    have pos : ∀ p : warsawCircle, 0 ≤ p.1.1 := by
      rintro ⟨p, h | h | h | h⟩
      exacts [h.1.le, h.1.ge, h.1, zero_le_one.trans_eq h.1.symm]
    rw [e, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, h6.trans (by linarith)⟩
    have h4 := abs_lt.1 h5
    have pa := pos a
    have pb := pos b
    have a1 := le_max_left (a.1.1 - δ) 0
    have b1 := le_max_left (b.1.1 - δ) 0
    have a2 : max (a.1.1 - δ) 0 ≤ a.1.1 := max_le (by linarith) pa
    have b2 : max (b.1.1 - δ) 0 ≤ b.1.1 := max_le (by linarith) pb
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2]
  choose q hq using fun i => hθs (pt (per δ) n i)
  have hqm : ∀ i, q i ∈ arcs (per δ) n hθc i := by
    intro i
    change ‖θ (q i) - pt (per δ) n i‖ < 3 / 4 * (per δ / n)
    rw [hq, sub_self, norm_zero]
    linarith
  have hcirc := arcs_circular (per δ) n hTpos hn4 hθc hθs
  have hrel : ∀ j : ℕ, j ≤ n → max ((q (j : ZMod n)).1.1 - δ) 0 = PX δ (j * (per δ / n)) ∧
      (q (j : ZMod n)).1.2 = PY δ (j * (per δ / n)) := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := Nat.cast_le.2 hj
    have h2 : (j : ℝ) * (per δ / n) ≤ per δ := by
      calc (j : ℝ) * (per δ / n) ≤ n * (per δ / n) := mul_le_mul_of_nonneg_right hj' hp.le
        _ = per δ := mul_div_cancel₀ _ hnpos.ne'
    have h3 := hγθ (q (j : ZMod n))
    rw [hq, pt_nat, hγv _ (mul_nonneg (Nat.cast_nonneg j) hp.le) h2] at h3
    exact ⟨(congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
  have hsum : ∀ [Fintype (ZMod n)], ∑ i, cr (q i) (q (i + 1)) = 1 := by
    intro _
    trans ∑ j ∈ Finset.range n, cr (q (j : ZMod n)) (q ((j : ZMod n) + 1))
    · refine Finset.sum_nbij' (fun i : ZMod n => i.val) (fun j : ℕ => (j : ZMod n)) ?_ ?_ ?_ ?_ ?_
      · exact fun i _ => Finset.mem_range.2 (ZMod.val_lt i)
      · exact fun j _ => Finset.mem_univ _
      · exact fun i _ => ZMod.natCast_zmod_val i
      · exact fun j hj => ZMod.val_natCast_of_lt (Finset.mem_range.1 hj)
      · intro i _
        change cr (q i) (q (i + 1))
          = cr (q ((i.val : ℕ) : ZMod n)) (q (((i.val : ℕ) : ZMod n) + 1))
        rw [ZMod.natCast_zmod_val]
    have h3 : ∀ j ∈ Finset.range n, cr (q (j : ZMod n)) (q ((j : ZMod n) + 1))
        = stp δ (((j + 1 : ℕ) : ℝ) * (per δ / n)) - stp δ ((j : ℝ) * (per δ / n)) := by
      intro j hj
      have hjn := Finset.mem_range.1 hj
      obtain ⟨a, b⟩ := hrel j hjn.le
      obtain ⟨c, d⟩ := hrel (j + 1) hjn
      have e1 : ((j + 1 : ℕ) : ℝ) * (per δ / n) = j * (per δ / n) + per δ / n := by
        push_cast
        ring
      have e2 : (j : ZMod n) + 1 = ((j + 1 : ℕ) : ZMod n) :=
        (Nat.cast_succ j).symm
      rw [e2]
      exact cr_step h0 h1 hδ (by rw [e1]; linarith) (by rw [e1]; linarith) a b c d
    refine (Finset.sum_congr rfl h3).trans ((Finset.sum_range_sub
      (fun j : ℕ => stp δ ((j : ℝ) * (per δ / n))) n).trans ?_)
    change stp δ ((n : ℝ) * (per δ / n)) - stp δ (((0 : ℕ) : ℝ) * (per δ / n)) = 1
    have e1 : stp δ ((n : ℝ) * (per δ / n)) = 1 := by
      rw [mul_div_cancel₀ _ hnpos.ne']
      exact if_pos (by linarith)
    have e2 : stp δ (((0 : ℕ) : ℝ) * (per δ / n)) = 0 := by
      rw [Nat.cast_zero, zero_mul]
      exact if_neg (by linarith)
    rw [e1, e2, sub_zero]
  choose π hπ using fun i => hleb (q i) (Set.mem_univ _)
  exact ⟨⟨n, _, hcirc, fun i a ha b hb => (hsmall i a ha b hb).trans_le (by linarith), q, hqm, hsum⟩,
    π, fun i x hx => hπ i (Metric.mem_ball.2 ((hsmall i x hx (q i) (hqm i)).trans_le hεl))⟩

theorem not_real : ¬ Nonempty (CechH1 warsawCircle ℤ ≃+ ℝ) := by
  rintro ⟨e⟩
  obtain ⟨e'⟩ := cech_iso (G := ℤ) cr_add exists_loop
  haveI : Countable ℝ := (e.symm.trans e').injective.countable
  exact not_countable (α := ℝ) this

end OMA.mo_165085_proof

theorem OMA.solution : type_of% @OMA.S_mo_165085.main :=
  ⟨fun G _ => OMA.mo_165085_proof.cech_iso OMA.mo_165085_proof.cr_add
    OMA.mo_165085_proof.exists_loop, OMA.mo_165085_proof.not_real⟩
