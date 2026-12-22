import OMAStatements.S_arxiv_2611_12751

namespace PA2611

open OMA.S_arxiv_2611_12751

section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem memB {dual : V → (V → ℤ) →ₗ[ℤ] ℤ} {I J : Finset V} {x : V → ℤ} :
    x ∈ B dual I J ↔ (∀ i ∈ I, x i = 0) ∧ (∀ j ∈ J, dual j x = 0) := Iff.rfl

def proj (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (x : V → ℤ) : V → ℤ :=
  ∑ j ∈ S, dual j x • c j

theorem proj_apply (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (x : V → ℤ)
    (i : V) : proj c dual S x i = ∑ j ∈ S, dual j x * c j i := by
  simp [proj, Finset.sum_apply]

theorem proj_add (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (y z : V → ℤ) :
    proj c dual S (y + z) = proj c dual S y + proj c dual S z := by
  simp [proj, Finset.sum_add_distrib, add_smul]

theorem proj_smul (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (a : ℤ)
    (y : V → ℤ) : proj c dual S (a • y) = a • proj c dual S y := by
  unfold proj
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_assoc]

theorem proj_mem (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (S : Finset V) (x : V → ℤ) :
    proj c dual S x ∈ C c S :=
  Submodule.sum_mem _ fun j hj =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)

theorem dual_proj (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (mutable : Finset V)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0)
    (S : Finset V) (hS : S ⊆ mutable) (k : V) (hk : k ∈ mutable) (x : V → ℤ) :
    dual k (proj c dual S x) = if k ∈ S then dual k x else 0 := by
  rw [proj, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j hj => by rw [hd k hk j (hS hj)])]
  simp [mul_ite]

theorem eq_proj (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (mutable : Finset V)
    (hd : ∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0)
    (S : Finset V) (hS : S ⊆ mutable) (x : V → ℤ) (hx : x ∈ C c S) :
    x = proj c dual S x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := hy
    have hk' : k ∈ S := Finset.mem_coe.mp hk
    funext i
    rw [proj_apply, Finset.sum_congr rfl (fun j hj => by rw [hd j (hS hj) k (hS hk')])]
    simp [ite_mul, hk']
  | zero => simp [proj]
  | add y z _ _ hy hz =>
    rw [proj_add]
    calc y + z = proj c dual S y + proj c dual S z := by rw [← hy, ← hz]
      _ = _ := rfl
  | smul a y _ hy =>
    rw [proj_smul]
    calc a • y = a • proj c dual S y := by rw [← hy]
      _ = _ := rfl

end

theorem main' : type_of% @OMA.S_arxiv_2611_12751.main := by
  intro V _ _ mutable c dual I J I' J' hIm hJI hI'I hJ'J _ hc0 hd
  have hJm : J ⊆ mutable := hJI.trans hIm
  have hCB : ∀ S T : Finset V, S ⊆ I → S ⊆ mutable → T ⊆ mutable → (∀ k ∈ T, k ∉ S) →
      C c S ≤ B dual I T := by
    intro S T hSI hSm hTm hST
    rw [C, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j ∈ S := Finset.mem_coe.mp hj
    refine memB.mpr ⟨fun i hi => hc0 i hi j (hSI hj'), fun k hk => ?_⟩
    rw [hd k (hTm hk) j (hSm hj'), if_neg (fun e => hST k hk (by rw [e]; exact hj'))]
  have hdisj : ∀ S : Finset V, S ⊆ J → Disjoint (C c S) (B dual I J) := by
    intro S hS
    rw [Submodule.disjoint_def]
    intro x hx hxB
    rw [eq_proj c dual mutable hd S (hS.trans hJm) x hx, proj]
    exact Finset.sum_eq_zero fun j hj => by rw [(memB.mp hxB).2 j (hS hj), zero_smul]
  have hsup : ∀ S T : Finset V, S ⊆ J → T ⊆ J → S ∪ T = J → (∀ k ∈ T, k ∉ S) →
      C c S ⊔ B dual I J = B dual I T := by
    intro S T hS hT hU hST
    apply le_antisymm
    · refine sup_le (hCB S T (hS.trans hJI) (hS.trans hJm) (hT.trans hJm) hST) ?_
      intro x hx
      exact memB.mpr ⟨(memB.mp hx).1, fun k hk => (memB.mp hx).2 k (hT hk)⟩
    · intro x hx
      have hx' := memB.mp hx
      have hy : x - proj c dual S x ∈ B dual I J := by
        refine memB.mpr ⟨fun i hi => ?_, fun k hk => ?_⟩
        · rw [Pi.sub_apply, hx'.1 i hi, proj_apply,
            Finset.sum_eq_zero fun j hj => by rw [hc0 i hi j (hJI (hS hj)), mul_zero], sub_zero]
        · rw [map_sub, dual_proj c dual mutable hd S (hS.trans hJm) k (hJm hk)]
          by_cases hkS : k ∈ S
          · rw [if_pos hkS, sub_self]
          · rw [if_neg hkS, sub_zero]
            have hkT : k ∈ T := by
              rw [← hU] at hk
              exact (Finset.mem_union.mp hk).resolve_left hkS
            exact hx'.2 k hkT
      have e : x = proj c dual S x + (x - proj c dual S x) := by abel
      rw [e]
      exact Submodule.add_mem_sup (proj_mem c dual S x) hy
  refine ⟨hCB J ∅ hJI hJm (Finset.empty_subset _) (by simp),
    hsup J ∅ subset_rfl (Finset.empty_subset _) (Finset.union_empty _) (by simp),
    hdisj J subset_rfl, ?_,
    hsup (J \ J') J' Finset.sdiff_subset hJ'J (Finset.sdiff_union_of_subset hJ'J)
      (fun k hk h => (Finset.mem_sdiff.mp h).2 hk),
    hdisj _ Finset.sdiff_subset, ?_⟩
  · intro x hx
    exact memB.mpr ⟨fun i hi => (memB.mp hx).1 i (hI'I hi), fun j hj => (memB.mp hx).2 j (hJ'J hj)⟩
  · apply le_antisymm
    · intro x hx
      have h1 := memB.mp (Submodule.mem_inf.mp hx).1
      have h2 := memB.mp (Submodule.mem_inf.mp hx).2
      exact memB.mpr ⟨h2.1, h1.2⟩
    · intro x hx
      have h := memB.mp hx
      exact Submodule.mem_inf.mpr ⟨memB.mpr ⟨fun i hi => h.1 i (hI'I hi), h.2⟩,
        memB.mpr ⟨h.1, fun j hj => absurd hj (Finset.notMem_empty j)⟩⟩

end PA2611

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_12751.main := PA2611.main'
