import OMAStatements.S_mo_326956
import Mathlib.Analysis.Complex.Polynomial.Basic

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro G _ _ V W _ _
  haveI : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [FDRep.char_orthonormal V W]
