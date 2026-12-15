import OMAStatements.S_mo_308400
import Mathlib

/-! Own proof. A realizing map is determined by its vertex map: every point of `|K|` is a convex
combination of the vertices of a face, and the realization prescribes the image of every such
combination. Choosing, for each homotopy class, a vertex map realizing a representative gives an
injection of the classes into the finite set of vertex maps, so there are at most `w^v` classes;
then `clog_w q ≤ v ≤ #faces` (each vertex is a 0-face). -/

namespace OMA.P_mo_308400
open OMA.S_mo_308400

lemma fin_vertices {d : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc d)) (hK : K.faces.Finite) :
    K.vertices.Finite := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact hK.biUnion fun s _ => s.finite_toSet

lemma realizes_unique {a b n m : ℕ} {K : Geometry.SimplicialComplex ℝ (Euc a)}
    {L : Geometry.SimplicialComplex ℝ (Euc b)} {eK : ↥K.space ≃ₜ Sphere n}
    {eL : ↥L.space ≃ₜ Sphere m} {p : ↥K.vertices → ↥L.vertices}
    {g₁ g₂ : C(Sphere n, Sphere m)} (h₁ : Realizes eK eL p g₁) (h₂ : Realizes eK eL p g₂) :
    g₁ = g₂ := by
  apply ContinuousMap.ext
  intro y
  have hx : ((eK.symm y : ↥K.space) : Euc a) ∈ K.space := (eK.symm y).2
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull.mp hxs
  rw [Finset.centerMass, hw1, inv_one, one_smul] at hwx
  have hwx' : ∑ i ∈ s, w i • i = ((eK.symm y : ↥K.space) : Euc a) := by simpa using hwx
  have hsum : ∑ i : ↥s, w i = 1 := (Finset.sum_coe_sort s w).trans hw1
  have hcomb : ∑ i : ↥s, w i • (i : Euc a) = ((eK.symm y : ↥K.space) : Euc a) :=
    (Finset.sum_coe_sort s (fun i => w i • i)).trans hwx'
  have e₁ := h₁ s hs ↥s (fun i => w i) (fun i => (i : Euc a)) (fun i => i.2) (eK.symm y)
    (fun i => hw0 _ i.2) hsum hcomb
  have e₂ := h₂ s hs ↥s (fun i => w i) (fun i => (i : Euc a)) (fun i => i.2) (eK.symm y)
    (fun i => hw0 _ i.2) hsum hcomb
  have h := eL.symm.injective (Subtype.ext (e₁.trans e₂.symm))
  rwa [eK.apply_symm_apply] at h

end OMA.P_mo_308400

open OMA.S_mo_308400 OMA.P_mo_308400

theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  classical
  intro a b n m K L hK hL eK eL h
  haveI : Finite K.vertices := (fin_vertices K hK).to_subtype
  haveI : Finite L.vertices := (fin_vertices L hL).to_subtype
  haveI : Finite K.faces := hK.to_subtype
  choose P G hT hR hH using h
  let F : SphereMapClasses n m → (↥K.vertices → ↥L.vertices) := fun c => P (Quotient.out c)
  have hF : Function.Injective F := by
    intro c₁ c₂ hc
    have hc' : P (Quotient.out c₁) = P (Quotient.out c₂) := hc
    have hR₂ : Realizes eK eL (P (Quotient.out c₁)) (G (Quotient.out c₂)) := by
      rw [hc']
      exact hR (Quotient.out c₂)
    have hg : G (Quotient.out c₁) = G (Quotient.out c₂) := realizes_unique (hR (Quotient.out c₁)) hR₂
    have h₂ : (G (Quotient.out c₁)).Homotopic (Quotient.out c₂) := by
      rw [hg]
      exact (hH (Quotient.out c₂)).symm
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    exact Quotient.sound ((hH (Quotient.out c₁)).trans h₂)
  have hcard : Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices := by
    rw [← Nat.card_fun]
    exact Nat.card_le_card_of_injective F hF
  have hclog := Nat.clog_le_of_le_pow hcard
  have hvf : Nat.card ↥K.vertices ≤ Nat.card ↥K.faces := by
    refine Nat.card_le_card_of_injective (fun v => (⟨{(v : Euc a)}, v.2⟩ : ↥K.faces)) ?_
    intro v₁ v₂ hv
    have h1 : ({(v₁ : Euc a)} : Finset (Euc a)) = {(v₂ : Euc a)} := congrArg Subtype.val hv
    exact Subtype.ext (Finset.singleton_injective h1)
  exact ⟨Finite.of_injective F hF, hcard, hclog, hclog.trans hvf⟩
