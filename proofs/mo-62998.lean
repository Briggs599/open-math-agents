import OMAStatements.S_mo_62998
import Mathlib

namespace OMA.mo_62998_proof

open OMA.S_mo_62998
open scoped Manifold ContDiff

abbrev E0 := Fin 0 → ℝ
abbrev G0 := E0ˣ

theorem alt_zero {n : ℕ} (f : E0 [⋀^Fin (n + 1)]→L[ℝ] ℝ) : f = 0 := by
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  exact f.map_zero

theorem alt_subsingleton (n : ℕ) : Subsingleton (E0 [⋀^Fin (n + 1)]→L[ℝ] ℝ) :=
  ⟨fun f g => (alt_zero f).trans (alt_zero g).symm⟩

theorem smooth_all {k : ℕ} (α : Form E0 G0 (k + 1)) : Smooth α := by
  intro p
  have h : inChart α p = fun _ => 0 :=
    funext fun _ => @Subsingleton.elim _ (alt_subsingleton k) _ _
  rw [h]
  exact contDiffOn_const

theorem closed_all (η : Form E0 G0 3) : Closed η :=
  ⟨smooth_all η, fun _ _ _ => @Subsingleton.elim _ (alt_subsingleton 3) _ _⟩

theorem exact_all (α : Form E0 G0 3) : Exact α :=
  ⟨0, smooth_all 0, fun _ _ _ => @Subsingleton.elim _ (alt_subsingleton 2) _ _⟩

end OMA.mo_62998_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62998.main) := by
  intro hmain
  obtain ⟨α, -, -, huniq⟩ := hmain OMA.mo_62998_proof.E0 OMA.mo_62998_proof.G0 0
    (fun u v => by simp)
    (fun u hu => absurd (show u = 0 from Subsingleton.elim (α := OMA.mo_62998_proof.E0) u 0) hu)
    (fun u v w => by simp)
  obtain ⟨r, -, hr⟩ := huniq 0 (OMA.mo_62998_proof.closed_all 0)
  have h0 := hr 0 (OMA.mo_62998_proof.exact_all _)
  have h1 := hr 1 (OMA.mo_62998_proof.exact_all _)
  exact zero_ne_one (h0.trans h1.symm)
