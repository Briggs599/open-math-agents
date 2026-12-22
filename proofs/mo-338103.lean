import OMAStatements.S_mo_338103
import Mathlib

/-! Own proof of mo-338103 (lane D201). All parts are explicit linear algebra: the path
projective map is `x ↦ x.1 • u + x.2 • v` with `y ↦ y • f v`; the cover uses coordinates
`row t x = x.1 + t * x.2`, `col t z = (-t * z, z)`; thin homs are `x ↦ x * h 1`; for the chain of
three steps, `Y 0 = 0` forces `P' 0 = 0`, hence `Z 1 = 0`, and then `P'' 0 = P'' 1 = 0`, so
`W 0 = W 1 = W 2 = 0`; finally `W 3` gets `Module.finBasis`. -/

namespace OMA.S_mo_338103.Proof

open OMA.S_mo_338103 Module

theorem pathProj : PathProjective := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [A, a]
  · simp [B, b]
  · simp [A, B, a, b]
  · simp [A, b]
  · intro V W _ _ _ _ f g u v hu hv hfg
    refine ⟨((LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v,
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [a]
    · simp [b]
    · intro x
      simp [A, hu]
    · intro x
      simp [B, hv, hfg]
    · rintro ⟨h1, h2⟩ ⟨ha, hb, hA, _⟩
      have ha' : h1 (1, 0) = u := ha
      have hb' : h1 (0, 1) = v := hb
      have e1 : h1 = (LinearMap.fst ℂ ℂ ℂ).smulRight u + (LinearMap.snd ℂ ℂ ℂ).smulRight v := by
        apply LinearMap.prod_ext
        · apply LinearMap.ext_ring
          simp [ha']
        · apply LinearMap.ext_ring
          simp [hb']
      have hA1 : A b = 1 := by simp [A, b]
      have h3 : f (h1 b) = h2 (A b) := hA b
      rw [hA1] at h3
      have hb'' : h1 b = v := hb
      rw [hb''] at h3
      have e2 : h2 = (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f v) := by
        apply LinearMap.ext_ring
        rw [LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
        exact h3.symm
      rw [e1, e2]

theorem cover (t : ℂ) : Cover t := by
  have hrow : ∀ x : ℂ × ℂ, row t x = x.1 + t * x.2 := by
    intro x
    simp [row, A, B]
  have hcol : ∀ z : ℂ, col t z = (-t * z, z) := by
    intro z
    simp [col]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrow]
    simp [a]
  · rw [hrow]
    simp [b]
  · intro y
    exact ⟨(y, 0), by rw [hrow]; simp⟩
  · intro z1 z2 h
    rw [hcol, hcol] at h
    exact (Prod.mk_inj.mp h).2
  · intro x
    rw [hrow]
    constructor
    · intro h
      refine ⟨x.2, ?_⟩
      rw [hcol]
      refine Prod.ext ?_ rfl
      show -t * x.2 = x.1
      linear_combination -h
    · rintro ⟨z, rfl⟩
      rw [hcol]
      show -t * z + t * z = 0
      ring
  · intro z
    rw [hcol]
    exact ⟨by simp [A], by simp [B]⟩

theorem thin (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ) (hh : ThinHom s t h j) :
    (h = 0 ∧ j = 0) ∨ (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x * c ∧ j x = x * c) := by
  obtain ⟨hjh, hs⟩ := hh
  have hx : ∀ x, h x = x * h 1 := by
    intro x
    have := map_smul h x (1 : ℂ)
    simpa [smul_eq_mul] using this
  by_cases hc : h 1 = 0
  · left
    constructor
    · apply LinearMap.ext_ring
      simp [hc]
    · apply LinearMap.ext_ring
      rw [hjh]
      simp [hc]
  · right
    refine ⟨?_, h 1, hc, fun x => ⟨hx x, (hjh x).trans (hx x)⟩⟩
    have e := hs 1
    rw [hjh, hx (s * 1)] at e
    simp only [mul_one] at e
    exact mul_right_cancel₀ hc e

section steps

variable {X Y : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

theorem sub_inc0 (S : Step X Y) : Subsingleton (Y 0) := by
  letI : ∀ i, AddCommGroup (S.P i) := S.addP
  refine ⟨fun y1 y2 => S.inj 0 ?_⟩
  rw [S.first _ (S.zero 0 y1), S.first _ (S.zero 0 y2)]

theorem sub_P0 (S : Step X Y) (hX : Subsingleton (X 0)) : Subsingleton (S.P 0) := by
  letI : ∀ i, AddCommGroup (S.P i) := S.addP
  refine ⟨fun p q => ?_⟩
  rw [S.first p (Subsingleton.elim _ _), S.first q (Subsingleton.elim _ _)]

theorem sub_Y (S : Step X Y) (i : ℕ) (hP : Subsingleton (S.P i)) :
    Subsingleton (Y (i + 1)) := by
  letI : ∀ i, AddCommGroup (S.P i) := S.addP
  have key : ∀ y, S.inc (i + 1) y = 0 := by
    intro y
    obtain ⟨u, v, huv⟩ := S.radical i _ (S.zero (i + 1) y)
    rw [huv, Subsingleton.elim u 0, Subsingleton.elim v 0,
      (S.left i).map_zero, (S.right i).map_zero, add_zero]
  refine ⟨fun y1 y2 => S.inj (i + 1) ?_⟩
  rw [key, key]

theorem sub_P (S : Step X Y) (i : ℕ) (hP : Subsingleton (S.P i))
    (hX : Subsingleton (X (i + 1))) : Subsingleton (S.P (i + 1)) := by
  letI : ∀ i, AddCommGroup (S.P i) := S.addP
  have key : ∀ p : S.P (i + 1), p = 0 := by
    intro p
    obtain ⟨u, v, huv⟩ := S.radical i p (Subsingleton.elim _ _)
    rw [huv, Subsingleton.elim u 0, Subsingleton.elim v 0,
      (S.left i).map_zero, (S.right i).map_zero, add_zero]
  exact ⟨fun p q => by rw [key p, key q]⟩

end steps

theorem starts {X Y Z W : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
    (S1 : Step X Y) (S2 : Step Y Z) (S3 : Step Z W) : Starts W 3 := by
  have hY0 : Subsingleton (Y 0) := sub_inc0 S1
  have hP20 : Subsingleton (S2.P 0) := sub_P0 S2 hY0
  have hZ0 : Subsingleton (Z 0) := sub_inc0 S2
  have hZ1 : Subsingleton (Z 1) := sub_Y S2 0 hP20
  have hP30 : Subsingleton (S3.P 0) := sub_P0 S3 hZ0
  have hP31 : Subsingleton (S3.P 1) := sub_P S3 0 hP30 hZ1
  have hW0 : Subsingleton (W 0) := sub_inc0 S3
  have hW1 : Subsingleton (W 1) := sub_Y S3 0 hP30
  have hW2 : Subsingleton (W 2) := sub_Y S3 1 hP31
  intro i hi
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact hW0
  · exact hW1
  · exact hW2

end OMA.S_mo_338103.Proof

open OMA.S_mo_338103.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_338103.main := by
  refine ⟨pathProj, fun t => ⟨cover t, cover (-t), neg_neg t⟩, thin, ?_⟩
  intro X Y Z W _ _ _ _ _ _ S1 S2 S3
  exact ⟨starts S1 S2 S3, ⟨(Module.finBasis (R := ℂ) (M := W 3)).equivFun⟩⟩
