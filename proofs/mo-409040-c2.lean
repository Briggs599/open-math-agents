import OMAStatements.S_mo_409040_c2
import Mathlib

/-!
`E₂ = snd ∘ E` is onto since `E` is an equivalence. `range A = ker E₂`: if `(E y).2 = 0`, pick `x`
with `(E (A x)).1 = (E y).1`; then `E (A x) = E y`. For `T ∘ A = 0` put `U z = T (E⁻¹ (0, z))`;
`y - E⁻¹ (0, (E y).2) = E⁻¹ ((E y).1, 0) ∈ ker E₂ = range A`, so `U ∘ E₂ = T`, and `U` is unique
since `E₂` is onto. Cost identity termwise: with `a = m-k-1`, `b = n-k-1`,
`(a+n)(1+2b) = b(1+2a) + m + 2nb`, and `2 ∑_{k<r} (n-k-1) = r(r-1) + 2rs` for `n = r+s`.
-/

namespace MH1D

open OMA.S_mo_409040_c2

theorem termw (m n k : ℕ) (hm : k + 1 ≤ m) (hn : k + 1 ≤ n) :
    (m - (k + 1) + n) * (1 + 2 * (n - (k + 1))) =
      (n - (k + 1)) * (1 + 2 * (m - (k + 1))) + m + 2 * n * (n - (k + 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + (k + 1) := ⟨m - (k + 1), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + (k + 1) := ⟨n - (k + 1), by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem sumL (r s : ℕ) :
    2 * ∑ k ∈ Finset.range r, (r + s - (k + 1)) + r = r * r + 2 * r * s := by
  induction r with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have hc : ∑ k ∈ Finset.range t, (t + 1 + s - (k + 1 + 1)) =
        ∑ k ∈ Finset.range t, (t + s - (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k _
      omega
    have e1 : t + 1 + s - (0 + 1) = t + s := by omega
    rw [hc, e1]
    nlinarith [ih]

theorem rr (r : ℕ) : r * (r - 1) + r = r * r := by
  cases r with
  | zero => simp
  | succ u =>
    rw [Nat.add_sub_cancel]
    ring

theorem arith (m r s : ℕ) (hrm : r ≤ m) :
    forward (r + s) m (r + s) r =
      forward m (r + s) 0 r + r * m + (r + s) * (r * (r - 1) + 2 * r * s) := by
  unfold forward
  have hterm : ∀ k ∈ Finset.range r,
      (m - (k + 1) + (r + s)) * (1 + 2 * (r + s - (k + 1))) =
        (r + s - (k + 1) + 0) * (1 + 2 * (m - (k + 1))) + m +
          2 * (r + s) * (r + s - (k + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.add_zero]
    exact termw m (r + s) k (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  have h2 := sumL r s
  have h3 := rr r
  have h4 : 2 * ∑ k ∈ Finset.range r, (r + s - (k + 1)) = r * (r - 1) + 2 * r * s := by
    omega
  rw [show 2 * (r + s) * ∑ k ∈ Finset.range r, (r + s - (k + 1)) =
      (r + s) * (2 * ∑ k ∈ Finset.range r, (r + s - (k + 1))) by ring, h4]

theorem aux1 (D P Q S : ℕ) (hP : 0 < P) : D < D + P + Q + S := by omega

theorem aux2 (D P Q S : ℕ) (hS : 0 < S) : D < D + P + Q + S := by omega

theorem mainProof :
    ∀ {m r s : ℕ} (A : (Fin m → ℝ) →ₗ[ℝ] (Fin (r + s) → ℝ))
      (E : (Fin (r + s) → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin s → ℝ))),
      r ≤ m →
      Function.Surjective (fun x => (E (A x)).1) →
      (∀ x, (E (A x)).2 = 0) →
      let E₂ := (LinearMap.snd ℝ (Fin r → ℝ) (Fin s → ℝ)).comp E.toLinearMap
      Function.Surjective E₂ ∧ A.range = E₂.ker ∧
      (∀ (W : Type) [AddCommGroup W] [Module ℝ W]
        (T : (Fin (r + s) → ℝ) →ₗ[ℝ] W), T.comp A = 0 →
          ∃! U : (Fin s → ℝ) →ₗ[ℝ] W, U.comp E₂ = T) ∧
      let n := r + s
      let direct := forward m n 0 r
      let viaKernel := forward n m n r + solveCost n s
      viaKernel = direct + r * m + n * (r * (r - 1) + 2 * r * s) + solveCost n s ∧
      (direct < viaKernel ↔ 0 < n) := by
  intro m r s A E hrm hsurj hsnd E₂
  have hE₂ : ∀ y, E₂ y = (E y).2 := fun y => rfl
  have hsurj2 : Function.Surjective E₂ := by
    intro z
    refine ⟨E.symm (0, z), ?_⟩
    rw [hE₂, LinearEquiv.apply_symm_apply]
  have hrange : LinearMap.range A = LinearMap.ker E₂ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
      rw [LinearMap.mem_ker, hE₂]
      exact hsnd x
    · intro hy
      have h0 : (E y).2 = 0 := by
        rw [← hE₂]
        exact LinearMap.mem_ker.mp hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      have hx' : (E (A x)).1 = (E y).1 := hx
      have hxy : E (A x) = E y := Prod.ext hx' (by rw [hsnd x, h0])
      exact LinearMap.mem_range.mpr ⟨x, E.injective hxy⟩
  refine ⟨hsurj2, hrange, ?_, ?_⟩
  · intro W _ _ T hT
    let U : (Fin s → ℝ) →ₗ[ℝ] W :=
      T.comp (E.symm.toLinearMap.comp (LinearMap.inr ℝ (Fin r → ℝ) (Fin s → ℝ)))
    have hU : ∀ z, U z = T (E.symm (0, z)) := fun z => rfl
    have key : ∀ y, T y = U (E₂ y) := by
      intro y
      have hdecomp : y = E.symm ((E y).1, 0) + E.symm (0, (E y).2) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
          LinearEquiv.symm_apply_apply]
      have hker : E.symm ((E y).1, 0) ∈ LinearMap.range A := by
        rw [hrange, LinearMap.mem_ker, hE₂, LinearEquiv.apply_symm_apply]
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hker
      have hTx : T (A x) = 0 := by
        have h' := LinearMap.congr_fun hT x
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at h'
        exact h'
      calc T y = T (E.symm ((E y).1, 0)) + T (E.symm (0, (E y).2)) := by
            rw [← map_add, ← hdecomp]
        _ = T (E.symm (0, (E y).2)) := by rw [← hx, hTx, zero_add]
        _ = U (E₂ y) := by rw [hU, hE₂]
    refine ⟨U, ?_, ?_⟩
    · apply LinearMap.ext
      intro y
      exact (key y).symm
    · intro U' hU'
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := hsurj2 z
      have h1 : U' (E₂ y) = T y := LinearMap.congr_fun hU' y
      rw [h1, key y]
  · dsimp only
    have h := arith m r s hrm
    refine ⟨by rw [h], ?_⟩
    rw [h]
    constructor
    · intro hlt
      by_contra h0
      have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hr0
      subst hs0
      simp [solveCost, forward] at hlt
    · intro hpos
      rcases Nat.eq_zero_or_pos r with hr0 | hr
      · have hs : 0 < s := by omega
        apply aux2
        unfold solveCost
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have h5 : 0 < s * ((r + s) * (1 + 2 * (s - 1))) :=
          Nat.mul_pos hs (Nat.mul_pos hpos (by omega))
        omega
      · apply aux1
        exact Nat.mul_pos hr (by omega)

end MH1D

theorem OMA.solution : type_of% @OMA.S_mo_409040_c2.main :=
  MH1D.mainProof
