import OMAStatements.S_mo_277892
import Mathlib

/-! Own proof of mo-277892 (lane D109).
1. If `H^{i+1}(X, m-i-1) = 0` then `conn` vanishes on `H^i(X∩H, m-i)`, which is therefore the
   image of `H^i(X, m-i) = 0`.
2. `H^i(X∩H, k) = 0` iff `res = 0` and `conn = 0`, i.e. iff multiplication by `H` is onto in
   degree `i` and injective in degree `i+1` (exactness at both ends).
3. Explicit example: `H¹(X, k) = ℤ/2` for `k ≤ m-2` (identities between them), `H⁰(X∩H, m-1) = ℤ/2`
   mapping isomorphically onto `H¹(X, m-2)`, all other groups `0`. -/

namespace OMA.S_mo_277892.Proof

theorem part1 (S : HyperplaneCohomSeq) (m : ℤ) (hX : IsCMRegular S.HX S.addX m) :
    IsCMRegular S.HXH S.addXH m := by
  have zX : ∀ j : ℕ, 1 ≤ j → ∀ k' : ℤ, k' = m - j → ∀ z : S.HX j k', z = (S.addX j k').zero := by
    intro j hj k' hk' z
    subst hk'
    exact hX j hj z
  intro i hi y
  have hc : S.conn i (m - i) y = (S.addX (i + 1) (m - i - 1)).zero :=
    zX (i + 1) (by omega) _ (by push_cast; omega) _
  obtain ⟨x, hx⟩ := (S.exact_XH i (m - i) y).1 hc
  have hx0 : x = (S.addX i (m - i)).zero := hX i hi x
  rw [← hx, hx0]
  letI := S.addX i (m - i)
  letI := S.addXH i (m - i)
  exact map_zero (S.res i (m - i))

theorem part2 (S : HyperplaneCohomSeq) (m : ℤ) :
    IsCMRegular S.HXH S.addXH (m - 1) ↔
      (∀ i : ℕ, 1 ≤ i →
        Function.Surjective (S.mulH i (m - 1 - i)) ∧
        Function.Injective (S.mulH (i + 1) (m - 1 - i))) := by
  constructor
  · intro hreg i hi
    constructor
    · intro x
      exact (S.exact_X i (m - 1 - i) x).1 (hreg i hi _)
    · letI := S.addX (i + 1) (m - 1 - i - 1)
      letI := S.addX (i + 1) (m - 1 - i)
      intro z1 z2 h
      have hsub : S.mulH (i + 1) (m - 1 - i) (z1 - z2) = (S.addX (i + 1) (m - 1 - i)).zero := by
        rw [map_sub, h, sub_self]
        rfl
      obtain ⟨y, hy⟩ := (S.exact_conn i (m - 1 - i) (z1 - z2)).1 hsub
      have y0 := hreg i hi y
      rw [y0] at hy
      have h0 : z1 - z2 = 0 := by
        rw [← hy]
        letI := S.addXH i (m - 1 - i)
        exact map_zero (S.conn i (m - 1 - i))
      exact sub_eq_zero.mp h0
  · intro h i hi y
    obtain ⟨hs, hinj⟩ := h i hi
    have hc : S.conn i (m - 1 - i) y = (S.addX (i + 1) (m - 1 - i - 1)).zero := by
      apply hinj
      rw [(S.exact_conn i (m - 1 - i) _).2 ⟨y, rfl⟩]
      letI := S.addX (i + 1) (m - 1 - i - 1)
      letI := S.addX (i + 1) (m - 1 - i)
      exact (map_zero (S.mulH (i + 1) (m - 1 - i))).symm
    obtain ⟨x, hx⟩ := (S.exact_XH i (m - 1 - i) y).1 hc
    obtain ⟨w, hw⟩ := hs x
    have hres : S.res i (m - 1 - i) x = (S.addXH i (m - 1 - i)).zero :=
      (S.exact_X i (m - 1 - i) x).2 ⟨w, hw⟩
    rw [← hx, hres]

/-! ## Part 3: an explicit sharp example -/

def nX (m : ℤ) (i : ℕ) (k : ℤ) : ℕ := if i = 1 ∧ k ≤ m - 2 then 2 else 1

def nXH (m : ℤ) (i : ℕ) (k : ℤ) : ℕ := if i = 0 ∧ k = m - 1 then 2 else 1

noncomputable def F (a b : ℕ) : ZMod a →+ ZMod b :=
  if h : b ∣ a then (ZMod.castHom h (ZMod b)).toAddMonoidHom else 0

theorem keyS (a b : ℕ) (hab : b = 1 ∨ (a = 2 ∧ b = 2)) (x : ZMod b) :
    ∃ y : ZMod a, F a b y = x := by
  rcases hab with rfl | ⟨rfl, rfl⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · revert x; decide

theorem keyI (c d : ℕ) (hcd : c = 1 ∨ (c = 2 ∧ d = 2)) (y : ZMod c) :
    F c d y = 0 ↔ y = 0 := by
  rcases hcd with rfl | ⟨rfl, rfl⟩
  · have : y = 0 := Subsingleton.elim _ _
    subst this
    exact ⟨fun _ => rfl, fun _ => map_zero _⟩
  · revert y; decide

theorem keyC (a b c : ℕ) (h : a = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2))
    (z : ZMod a) : F a b z = 0 ↔ ∃ y : ZMod c, F c a y = z := by
  rcases h with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have : z = 0 := Subsingleton.elim _ _
    subst this
    exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
  · revert z; decide
  · revert z; decide

theorem key0 (n : ℕ) (h : n = 1) (x : ZMod n) : x = 0 := by
  subst h; exact Subsingleton.elim _ _

theorem key1 (n : ℕ) (h : n = 2) : (1 : ZMod n) ≠ 0 := by
  subst h; decide

noncomputable def S0 (m : ℤ) : HyperplaneCohomSeq where
  HX i k := ZMod (nX m i k)
  HXH i k := ZMod (nXH m i k)
  addX _ _ := inferInstance
  addXH _ _ := inferInstance
  mulH i k := F (nX m i (k - 1)) (nX m i k)
  res _ _ := 0
  conn i k := F (nXH m i k) (nX m (i + 1) (k - 1))
  exact_X i k x := by
    constructor
    · intro _
      by_cases h : i = 1 ∧ k ≤ m - 2
      · exact keyS (nX m i (k - 1)) (nX m i k)
          (Or.inr ⟨if_pos ⟨h.1, by omega⟩, if_pos h⟩) x
      · exact keyS (nX m i (k - 1)) (nX m i k) (Or.inl (if_neg h)) x
    · intro _
      rfl
  exact_XH i k y := by
    have hr : (∃ x : ZMod (nX m i k), (0 : ZMod (nX m i k) →+ ZMod (nXH m i k)) x = y) ↔ y = 0 :=
      ⟨fun ⟨x, hx⟩ => hx.symm, fun hy => ⟨0, hy.symm⟩⟩
    refine Iff.trans ?_ hr.symm
    by_cases h : i = 0 ∧ k = m - 1
    · exact keyI (nXH m i k) (nX m (i + 1) (k - 1))
        (Or.inr ⟨if_pos h, if_pos ⟨by omega, by omega⟩⟩) y
    · exact keyI (nXH m i k) (nX m (i + 1) (k - 1)) (Or.inl (if_neg h)) y
  exact_conn i k z := by
    by_cases ha : i + 1 = 1 ∧ k - 1 ≤ m - 2
    · by_cases hk : k ≤ m - 2
      · exact keyC (nX m (i + 1) (k - 1)) (nX m (i + 1) k) (nXH m i k)
          (Or.inr (Or.inl ⟨if_pos ha, if_pos ⟨ha.1, hk⟩, if_neg (by omega)⟩)) z
      · exact keyC (nX m (i + 1) (k - 1)) (nX m (i + 1) k) (nXH m i k)
          (Or.inr (Or.inr ⟨if_pos ha, if_neg (by omega), if_pos ⟨by omega, by omega⟩⟩)) z
    · exact keyC (nX m (i + 1) (k - 1)) (nX m (i + 1) k) (nXH m i k) (Or.inl (if_neg ha)) z

theorem part3 (m : ℤ) :
    ∃ S : HyperplaneCohomSeq,
      IsCMRegular S.HX S.addX m ∧
      ¬ IsCMRegular S.HX S.addX (m - 1) ∧
      IsCMRegular S.HXH S.addXH (m - 1) := by
  refine ⟨S0 m, ?_, ?_, ?_⟩
  · intro j hj x
    exact key0 (nX m j (m - j)) (if_neg (by omega)) x
  · intro h
    have h1 := h 1 (Nat.le_refl 1) (1 : ZMod (nX m 1 (m - 1 - ((1 : ℕ) : ℤ))))
    exact key1 (nX m 1 (m - 1 - ((1 : ℕ) : ℤ))) (if_pos ⟨rfl, by omega⟩) h1
  · intro j hj x
    exact key0 (nXH m j (m - 1 - j)) (if_neg (by omega)) x

end OMA.S_mo_277892.Proof

open OMA.S_mo_277892 in
theorem OMA.solution : type_of% @OMA.S_mo_277892.main :=
  ⟨OMA.S_mo_277892.Proof.part1, OMA.S_mo_277892.Proof.part2, OMA.S_mo_277892.Proof.part3⟩
