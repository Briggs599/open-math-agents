import OMAStatements.S_mo_391490
import Mathlib

namespace OMA.mo_391490_proof

open Polynomial OMA.S_mo_391490 WeierstrassCurve

section Base

variable (p : ℕ) [hp : Fact p.Prime]

theorem bpoly_ne : (X * (X - 1728) : (ZMod p)[X]) ≠ 0 := by
  refine mul_ne_zero X_ne_zero ?_
  rw [show (1728 : (ZMod p)[X]) = C 1728 from (map_ofNat C 1728).symm]
  exact X_sub_C_ne_zero _

theorem bpowers_le : Submonoid.powers (X * (X - 1728) : (ZMod p)[X]) ≤ nonZeroDivisors _ :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (bpoly_ne p)

theorem binj : Function.Injective (algebraMap (ZMod p)[X] (BaseRing p)) :=
  IsLocalization.injective (S := BaseRing p) (bpowers_le p)

theorem bdomain : IsDomain (BaseRing p) :=
  IsLocalization.isDomain_localization (bpowers_le p)

theorem bsmooth : Algebra.Smooth (ZMod p) (BaseRing p) := by
  haveI : Algebra.Smooth (ZMod p) (ZMod p)[X] := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth (ZMod p)[X] (BaseRing p) :=
    Algebra.Smooth.of_isLocalization_Away (X * (X - 1728) : (ZMod p)[X])
  exact Algebra.Smooth.comp (ZMod p) (ZMod p)[X] (BaseRing p)

theorem bcharP : CharP (BaseRing p) p :=
  charP_of_injective_algebraMap (binj p) p

theorem unit_prod : IsUnit (jParam p * (jParam p - 1728)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := BaseRing p)
    (X * (X - 1728) : (ZMod p)[X])
  rw [map_mul, map_sub, map_ofNat] at h
  exact h

theorem unit_j : IsUnit (jParam p) := isUnit_of_mul_isUnit_left (unit_prod p)

theorem unit_j1728 : IsUnit (jParam p - 1728) := isUnit_of_mul_isUnit_right (unit_prod p)

theorem curve_Δ : IsUnit (curve p).Δ := by
  rw [curve, ofJNe0Or1728_Δ]
  exact ((unit_j p).pow 2).mul ((unit_j1728 p).pow 9)

theorem twist_eq :
    haveI := bcharP p
    twist p = (curve p).map (frobenius (BaseRing p) p) := by
  haveI := bcharP p
  rfl

theorem twist_Δ : IsUnit (twist p).Δ := by
  haveI := bcharP p
  rw [twist_eq p, map_Δ]
  exact (curve_Δ p).map _

theorem curve_ell : (curve p).IsElliptic := ⟨curve_Δ p⟩

theorem twist_ell : (twist p).IsElliptic := ⟨twist_Δ p⟩

theorem j_congr {R : Type*} [CommRing R] {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic]
    [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h
  rfl

theorem curve_j [(curve p).IsElliptic] : (curve p).j = jParam p := by
  haveI : Fact (IsUnit (jParam p)) := ⟨unit_j p⟩
  haveI : Fact (IsUnit (jParam p - 1728)) := ⟨unit_j1728 p⟩
  exact ofJNe0Or1728_j (jParam p)

theorem twist_j [(curve p).IsElliptic] [(twist p).IsElliptic] :
    (twist p).j = jParam p ^ p := by
  haveI := bcharP p
  rw [j_congr (twist_eq p), map_j, curve_j, frobenius_def]

theorem bc_j {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (W : WeierstrassCurve R)
    [W.IsElliptic] [(W.baseChange T).IsElliptic] : (W.baseChange T).j = algebraMap R T W.j :=
  WeierstrassCurve.map_j (W := W) (f := algebraMap R T)

theorem bc_ell {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] (W : WeierstrassCurve R)
    [W.IsElliptic] : (W.baseChange T).IsElliptic :=
  inferInstanceAs (W.map (algebraMap R T)).IsElliptic

theorem X_pow_ne {m n : ℕ} (h : m ≠ n) : (X ^ m : (ZMod p)[X]) ≠ X ^ n := fun e => by
  have := congrArg (fun q : (ZMod p)[X] => q.coeff m) e
  simp only [coeff_X_pow, if_pos rfl, if_neg h] at this
  exact one_ne_zero this

theorem jpow_ne {m n : ℕ} (h : m ≠ n) : jParam p ^ m ≠ jParam p ^ n := fun e => by
  rw [jParam, ← map_pow, ← map_pow] at e
  exact X_pow_ne p h (binj p e)

/-- `E` and `E'` stay non-isomorphic after an injective base change. -/
theorem noniso {T : Type} [CommRing T] [Algebra (BaseRing p) T]
    (hinj : Function.Injective (algebraMap (BaseRing p) T)) (C : VariableChange T) :
    C • (curve p).baseChange T ≠ (twist p).baseChange T := by
  intro h
  haveI := curve_ell p
  haveI := twist_ell p
  haveI := bc_ell (T := T) (curve p)
  haveI := bc_ell (T := T) (twist p)
  have h1 := j_congr h
  rw [variableChange_j, bc_j, bc_j, curve_j, twist_j] at h1
  have h2 := hinj h1
  exact jpow_ne p (Nat.Prime.one_lt hp.out).ne (by rw [pow_one]; exact h2)

/-- A curve over `R` whose j-invariant is a positive power of `j` is not constant, also after an
injective base change. -/
theorem noncst {T : Type} [CommRing T] [Algebra (BaseRing p) T]
    (hinj : Function.Injective (algebraMap (BaseRing p) T)) (F : Type) [Field F] [Finite F]
    [Algebra F T] (W₀ : WeierstrassCurve F) (C : VariableChange T)
    (W : WeierstrassCurve (BaseRing p)) [W.IsElliptic] (m : ℕ) (hm : 1 ≤ m)
    (hW : W.j = jParam p ^ m) : C • W₀.baseChange T ≠ W.baseChange T := by
  intro h
  haveI := bdomain p
  haveI : Nontrivial T :=
    nontrivial_of_ne _ _ (hinj.ne (zero_ne_one (α := BaseRing p)))
  haveI := bc_ell (T := T) W
  have hΔ : IsUnit (C • W₀.baseChange T).Δ := by
    rw [h]
    exact (inferInstance : (W.baseChange T).IsElliptic).isUnit
  rw [variableChange_Δ] at hΔ
  have hΔ0 : IsUnit (W₀.baseChange T).Δ := isUnit_of_mul_isUnit_right hΔ
  have hΔ1 : W₀.Δ ≠ 0 := fun h0 => by
    rw [WeierstrassCurve.baseChange, map_Δ, h0, map_zero] at hΔ0
    exact not_isUnit_zero hΔ0
  haveI : W₀.IsElliptic := ⟨hΔ1.isUnit⟩
  haveI := bc_ell (T := T) W₀
  have h1 := j_congr h
  rw [variableChange_j, bc_j, bc_j, hW] at h1
  haveI := Fintype.ofFinite F
  have hq := FiniteField.pow_card W₀.j
  have h2 : algebraMap (BaseRing p) T ((jParam p ^ m) ^ Fintype.card F) =
      algebraMap (BaseRing p) T (jParam p ^ m) := by
    rw [map_pow, ← h1, ← map_pow, hq]
  have h3 := hinj h2
  rw [← pow_mul] at h3
  have hc : 1 < Fintype.card F := Fintype.one_lt_card
  have hlt : m < m * Fintype.card F := by nlinarith
  exact jpow_ne p hlt.ne' h3

end Base

section Points

open WeierstrassCurve.Affine

variable {K : Type} [Field K] [DecidableEq K]

/-- The map on points along a ring homomorphism `g : K → K`. -/
def mapPt (g : K →+* K) (W₁ : Affine K) : W₁.Point → (W₁.map g).Point
  | .zero => .zero
  | .some x y h => .some (g x) (g y) ((map_nonsingular W₁ g.injective x y).2 h)

theorem mapPt_add (g : K →+* K) (W₁ : Affine K) (P Q : W₁.Point) :
    mapPt g W₁ (P + Q) = mapPt g W₁ P + mapPt g W₁ Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  any_goals rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W₁.negY x₂ y₂
  · have e1 : (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ : W₁.Point) = 0 :=
      Point.add_of_Y_eq hxy.1 hxy.2
    have e2 : (Point.some (g x₁) (g y₁) ((map_nonsingular W₁ g.injective x₁ y₁).2 h₁) +
        Point.some (g x₂) (g y₂) ((map_nonsingular W₁ g.injective x₂ y₂).2 h₂) :
          (W₁.map g).Point) = 0 :=
      Point.add_of_Y_eq (congrArg g hxy.1) (by rw [hxy.2, map_negY])
    rw [e1]
    exact e2.symm
  · have hxy' : ¬(g x₁ = g x₂ ∧ g y₁ = (W₁.map g).negY (g x₂) (g y₂)) := fun h =>
      hxy ⟨g.injective h.1, g.injective (h.2.trans (map_negY g x₂ y₂))⟩
    rw [Point.add_some hxy]
    change Point.some _ _ _ =
      (Point.some (g x₁) (g y₁) ((map_nonsingular W₁ g.injective x₁ y₁).2 h₁) +
        Point.some (g x₂) (g y₂) ((map_nonsingular W₁ g.injective x₂ y₂).2 h₂) :
          (W₁.map g).Point)
    rw [Point.add_some hxy', Point.some.injEq]
    constructor <;> simp only [map_slope, map_addX, map_addY]

theorem map_add_of_eq (g : K →+* K) (W₁ W₂ : Affine K) (hW : W₂ = W₁.map g)
    (φ : W₁.Point → W₂.Point) (h0 : φ 0 = 0)
    (hs : ∀ x y (h : W₁.Nonsingular x y), ∃ h', φ (.some x y h) = .some (g x) (g y) h')
    (P Q : W₁.Point) : φ (P + Q) = φ P + φ Q := by
  subst hW
  have hφ : ∀ P, φ P = mapPt g W₁ P := by
    rintro (_ | ⟨x, y, h⟩)
    · exact h0
    · obtain ⟨h', e⟩ := hs x y h
      rw [e]
      rfl
  rw [hφ, hφ, hφ]
  exact mapPt_add g W₁ P Q

end Points

section Frob

open WeierstrassCurve.Affine

variable (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [Algebra (BaseRing p) K]

theorem charK : CharP K p := by
  haveI := bcharP p
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (algebraMap (BaseRing p) K) p,
    CharP.cast_eq_zero, map_zero]

theorem hcur :
    haveI := charK p K
    Affine.baseChange (twist p).toAffine K =
      (Affine.baseChange (curve p).toAffine K).map (frobenius K p) := by
  haveI := charK p K
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp only [twist, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    Affine.baseChange, WeierstrassCurve.baseChange, map_pow, frobenius_def]

theorem frob_ns {x y : K} (h : (Affine.baseChange (curve p).toAffine K).Nonsingular x y) :
    (Affine.baseChange (twist p).toAffine K).Nonsingular (x ^ p) (y ^ p) := by
  haveI := charK p K
  have h2 := (map_nonsingular (Affine.baseChange (curve p).toAffine K)
    (frobenius K p).injective x y).2 h
  rw [← hcur p K, frobenius_def, frobenius_def] at h2
  exact h2

variable [DecidableEq K]

/-- The relative Frobenius on points: `(x, y) ↦ (x^p, y^p)`. -/
def frobFun : Pts (curve p) K → Pts (twist p) K
  | .zero => .zero
  | .some x y h => .some (x ^ p) (y ^ p) (frob_ns p K h)

/-- The relative Frobenius as a group homomorphism on points. -/
noncomputable def frobHom : Pts (curve p) K →+ Pts (twist p) K where
  toFun := frobFun p K
  map_zero' := rfl
  map_add' := by
    haveI := charK p K
    refine map_add_of_eq (frobenius K p) _ _ (hcur p K) (frobFun p K) rfl ?_
    intro x y h
    refine ⟨by simpa only [frobenius_def] using frob_ns p K h, ?_⟩
    rfl

theorem frobHom_some {x y : K} (h : (Affine.baseChange (curve p).toAffine K).Nonsingular x y) :
    frobHom p K (.some x y h) = .some (x ^ p) (y ^ p) (frob_ns p K h) :=
  rfl

end Frob

open WeierstrassCurve.Affine

theorem frob_isog (p : ℕ) [hp : Fact p.Prime] :
    IsPointIsogeny (curve p) (twist p) (fun K _ _ _ => frobHom p K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ _ _ _ f P
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · change Point.some _ _ _ = Point.some _ _ _
      rw [Point.some.injEq]
      exact ⟨(map_pow f x p).symm, (map_pow f y p).symm⟩
  · refine ⟨1, fun _ => p, fun _ k => MvPolynomial.X k ^ p,
      fun _ k => MvPolynomial.isHomogeneous_X_pow k p, ?_⟩
    intro K _ _ _ P
    rcases P with _ | ⟨x, y, h⟩
    · refine ⟨⟨0, 1, ?_⟩, fun _ _ => ⟨1, one_ne_zero, fun k => ?_⟩⟩
      · simp [ptCoords]
      · change _ = 1 * (![0, 1, 0] : Fin 3 → K) k
        fin_cases k <;> simp [ptCoords, hp.out.ne_zero]
    · refine ⟨⟨0, 2, ?_⟩, fun _ _ => ⟨1, one_ne_zero, fun k => ?_⟩⟩
      · simp [ptCoords]
      · change _ = 1 * (![x ^ p, y ^ p, 1] : Fin 3 → K) k
        fin_cases k <;> simp [ptCoords]
  · intro K _ _ _
    refine (Set.finite_singleton (0 : Pts (curve p) K)).subset ?_
    rintro (_ | ⟨x, y, h⟩) hP
    · exact Set.mem_singleton _
    · have h0 : frobHom p K (Point.some x y h) = 0 := hP
      rw [frobHom_some] at h0
      exact absurd h0 (Point.some_ne_zero _)
  · intro K _ _ _ _
    rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨0, rfl⟩
    · haveI := charK p K
      obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x' hp.out.pos
      obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y' hp.out.pos
      have h : (Affine.baseChange (curve p).toAffine K).Nonsingular x y :=
        (map_nonsingular (Affine.baseChange (curve p).toAffine K)
          (frobenius K p).injective x y).1 (by rw [← hcur p K]; exact h')
      exact ⟨.some x y h, rfl⟩

theorem main_proof : type_of% @OMA.S_mo_391490.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨bsmooth p, bdomain p, curve_Δ p, twist_Δ p,
    ⟨fun K _ _ _ => frobHom p K, frob_isog p, fun K _ _ _ x y h => ⟨frob_ns p K h, rfl⟩⟩,
    fun C => noniso p (T := BaseRing p) (fun _ _ h => h) C, fun T _ _ hinj => ⟨noniso p hinj,
    fun F _ _ _ W₀ C => ?_⟩⟩
  haveI := curve_ell p
  haveI := twist_ell p
  exact ⟨noncst p hinj F W₀ C (curve p) 1 le_rfl (by rw [curve_j, pow_one]),
    noncst p hinj F W₀ C (twist p) p hp.one_lt.le (twist_j p)⟩

end OMA.mo_391490_proof

theorem OMA.solution : type_of% @OMA.S_mo_391490.main := @OMA.mo_391490_proof.main_proof
