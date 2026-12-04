import OMAStatements.S_arxiv_2303_07691

namespace OMA.Aux2303_07691
open Set
open scoped Pointwise
open OMA.S_arxiv_2303_07691

theorem int_mono {X : Type*} (α β : Set X → Set X) (hαMono : Monotone α)
    (hβMono : Monotone β) (finite : Bool) {A A' : Set X} (h : A ⊆ A') :
    intermediate α β finite A ⊆ intermediate α β finite A' := by
  intro x hx D hD hfin
  have hU : (⋃ n, (D n ∩ A)) = A := by
    rw [← iUnion_inter, hD]; exact inter_eq_right.mpr h
  have := hx (fun n => D n ∩ A) hU
    (fun hf => by
      obtain ⟨N, hN⟩ := hfin hf
      exact ⟨N, fun n hn => by simp [hN n hn]⟩)
  exact hβMono (iUnion_mono fun n => hαMono inter_subset_left) this

theorem add_left_mem {X : Type*} [AddCommGroup X] (α β : Set X → Set X)
    (hαMono : Monotone α) (hβMono : Monotone β)
    (hαTr : ∀ x A, α (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (α A))
    (hβTr : ∀ x A, β (OMA.S_arxiv_2303_07691.translate x A) = OMA.S_arxiv_2303_07691.translate x (β A))
    (finite : Bool) {A B : Set X} {a y : X} (ha : a ∈ A)
    (hy : y ∈ intermediate α β finite B) :
    a + y ∈ intermediate α β finite (A + B) := by
  intro D hD hfin
  let E : ℕ → Set X := fun n => {b | b ∈ B ∧ a + b ∈ D n}
  have hE : (⋃ n, E n) = B := by
    ext b
    simp only [mem_iUnion, E, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hb, _⟩; exact hb
    · intro hb
      have : a + b ∈ ⋃ n, D n := by rw [hD]; exact Set.add_mem_add ha hb
      obtain ⟨n, hn⟩ := mem_iUnion.mp this
      exact ⟨n, hb, hn⟩
  have hEfin : finite = true → ∃ N, ∀ n ≥ N, E n = ∅ := by
    intro hf
    obtain ⟨N, hN⟩ := hfin hf
    refine ⟨N, fun n hn => ?_⟩
    ext b
    simp [E, hN n hn]
  have h1 := hy E hE hEfin
  have h2 : a + y ∈ OMA.S_arxiv_2303_07691.translate a (β (⋃ n, α (E n))) := by
    unfold OMA.S_arxiv_2303_07691.translate; exact ⟨y, h1, rfl⟩
  rw [← hβTr] at h2
  refine hβMono ?_ h2
  intro w hw
  unfold OMA.S_arxiv_2303_07691.translate at hw
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨n, ?_⟩
  have h3 : a + z ∈ OMA.S_arxiv_2303_07691.translate a (α (E n)) := by
    unfold OMA.S_arxiv_2303_07691.translate; exact ⟨z, hn, rfl⟩
  rw [← hαTr] at h3
  refine hαMono ?_ h3
  intro w hw
  unfold OMA.S_arxiv_2303_07691.translate at hw
  obtain ⟨b, hb, rfl⟩ := hw
  exact hb.2

end OMA.Aux2303_07691

open Set in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_07691.main := by
  intro 𝕜 X _ _ _ α β _ _ _ _ hαMono hβUnion _ hαTr hβTr finite A B
  have hβMono : Monotone β := by
    intro S T hST
    have : β T = β S ∪ β T := by rw [← hβUnion, Set.union_eq_right.mpr hST]
    rw [this]; exact Set.subset_union_left
  intro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hw
  have h1 := OMA.Aux2303_07691.add_left_mem α β hαMono hβMono hαTr hβTr finite
    (A := OMA.S_arxiv_2303_07691.intermediate α β finite A) (B := B) hx hy
  refine OMA.Aux2303_07691.int_mono α β hαMono hβMono finite ?_ h1
  intro z hz
  obtain ⟨x', hx', b, hb, rfl⟩ := Set.mem_add.mp hz
  have h2 := OMA.Aux2303_07691.add_left_mem α β hαMono hβMono hαTr hβTr finite
    (A := B) (B := A) hb hx'
  rw [add_comm b x', add_comm B A] at h2
  exact h2
