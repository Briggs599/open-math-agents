import OMAStatements.S_mo_134345
import Mathlib


namespace OMA.D263M134345
open OMA.S_mo_134345 Topology

abbrev SymProd (m n : ℕ) : Type := Quotient (symProdSetoid m n)

/-! Own proof (own): the straight-line contraction `x ↦ (1 - t) • x` commutes with
permutations, descends to the quotient (continuity via the quotient map times the locally
compact unit interval), so `Sym^m(ℂ^n)` is contractible, hence simply connected. -/

def scale {m n : ℕ} (t : ℝ) (x : Fin m → Fin n → ℂ) : Fin m → Fin n → ℂ :=
  fun i j => (t : ℂ) * x i j

theorem scale_cont {m n : ℕ} :
    Continuous fun p : unitInterval × (Fin m → Fin n → ℂ) => scale (1 - (p.1 : ℝ)) p.2 :=
  continuous_pi fun i => continuous_pi fun j =>
    (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))

def Hf (m n : ℕ) (p : unitInterval × SymProd m n) : SymProd m n :=
  Quotient.lift (s := symProdSetoid m n)
    (fun x => (Quotient.mk (symProdSetoid m n) (scale (1 - (p.1 : ℝ)) x) : SymProd m n))
    (by
      intro x y h
      obtain ⟨σ, hσ⟩ := h
      apply Quotient.sound
      exact ⟨σ, fun i => by funext j; simp only [scale, ← hσ i]⟩) p.2

def hom (m n : ℕ) : ContinuousMap.Homotopy (ContinuousMap.id (SymProd m n))
    (ContinuousMap.const (SymProd m n) (Quotient.mk (symProdSetoid m n) 0)) where
  toFun := Hf m n
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := symProdSetoid m n)).continuous_lift_prod_right
    exact continuous_quot_mk.comp scale_cont
  map_zero_left x := by
    induction x using Quotient.inductionOn with
    | h x =>
      show Quotient.mk (symProdSetoid m n) (scale (1 - ((0 : unitInterval) : ℝ)) x) =
        Quotient.mk (symProdSetoid m n) x
      congr 1
      funext i j
      simp [scale]
  map_one_left x := by
    induction x using Quotient.inductionOn with
    | h x =>
      show Quotient.mk (symProdSetoid m n) (scale (1 - ((1 : unitInterval) : ℝ)) x) =
        Quotient.mk (symProdSetoid m n) 0
      congr 1
      funext i j
      simp [scale]

theorem mainProof (m n : ℕ) : SimplyConnectedSpace (SymProd m n) := by
  haveI : ContractibleSpace (SymProd m n) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨hom m n⟩⟩
  infer_instance

end OMA.D263M134345

theorem OMA.solution : type_of% @OMA.S_mo_134345.main :=
  fun m n _ => OMA.D263M134345.mainProof m n
