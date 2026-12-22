import OMAStatements.S_mo_423477

namespace OMA.S_mo_423477.Proof
open OMA.S_mo_423477

/-! Own proof of mo-423477 (lane D179). Part 1: if `d e = 1` then every cycle `z` bounds
`e * z`; an augmentation would send `d e = 1` to both `false` and `true`. Part 2: induction on
words; the degree-`N` words are enumerated by strong recursion on `N`. Part 3: with generators
of degree `≥ 2` no word of any `d`-image is empty, so the empty word has parity `0`. Part 4:
direct computation (`d = 0` for the unknot, `d a = 1` for the stabilization). -/

theorem part1 {A : Type} (D : DGAF2 A) :
    ((∀ z : A, D.d z = D.zero → ∃ y : A, D.d y = z) ↔ (∃ e : A, D.d e = D.one)) ∧
      ((∃ e : A, D.d e = D.one) → ¬ Nonempty (Augmentation D)) := by
  refine ⟨⟨fun h => h D.one D.d_one, fun ⟨e, he⟩ z hz => ⟨D.mul e z, ?_⟩⟩, ?_⟩
  · rw [D.d_leibniz, he, hz, D.one_mul, D.mul_zero, D.add_comm, D.zero_add]
  · rintro ⟨e, he⟩ ⟨ε⟩
    have h := ε.eval_d e
    rw [he, ε.eval_one] at h
    exact Bool.noConfusion h

section P2
variable {n : Nat} (deg : Fin n → Nat) (hdeg : ∀ i : Fin n, deg i ≥ 1)
include hdeg

theorem len_le (w : List (Fin n)) : w.length ≤ wordDeg deg w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons i rest ih =>
    show rest.length + 1 ≤ deg i + wordDeg deg rest
    have := hdeg i; omega

theorem deg_zero (w : List (Fin n)) : wordDeg deg w = 0 ↔ w = [] := by
  cases w with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons i rest =>
    refine ⟨fun h => ?_, fun h => absurd h (List.cons_ne_nil i rest)⟩
    have h1 : deg i + wordDeg deg rest = 0 := h
    have := hdeg i; omega

theorem enum (N : Nat) : ∃ L : List (List (Fin n)), ∀ w : List (Fin n), w ∈ L ↔ wordDeg deg w = N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases hN : N = 0
    · subst hN
      refine ⟨[[]], fun w => ?_⟩
      rw [deg_zero deg hdeg]
      exact List.mem_singleton
    · let Li : Fin n → List (List (Fin n)) := fun i =>
        Classical.choose (ih (N - deg i) (by have := hdeg i; omega))
      have hLi : ∀ i w, w ∈ Li i ↔ wordDeg deg w = N - deg i := fun i =>
        Classical.choose_spec (ih (N - deg i) (by have := hdeg i; omega))
      refine ⟨(List.finRange n).flatMap
        (fun i => if deg i ≤ N then (Li i).map (fun r => i :: r) else []), fun w => ?_⟩
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨i, _, hw⟩
        by_cases hi : deg i ≤ N
        · rw [if_pos hi, List.mem_map] at hw
          obtain ⟨r, hr, rfl⟩ := hw
          have := (hLi i r).mp hr
          show deg i + wordDeg deg r = N
          omega
        · rw [if_neg hi] at hw; exact absurd hw (List.not_mem_nil)
      · intro hw
        cases w with
        | nil => exact absurd hw (by show (0 : Nat) ≠ N; omega)
        | cons i r =>
          have h1 : deg i + wordDeg deg r = N := hw
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [if_pos (by omega), List.mem_map]
          exact ⟨r, (hLi i r).mpr (by omega), rfl⟩

end P2

theorem parity_false {n : Nat} (w : List (Fin n)) :
    ∀ p : FreeAlg n, (∀ v ∈ p, v ≠ w) → parityIn w p = false := by
  intro p
  induction p with
  | nil => intro _; rfl
  | cons u rest ih =>
    intro h
    have hu : (u == w) = false := by
      cases e : (u == w) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp e) (h u (List.mem_cons_self))
    show (if u == w then !(parityIn w rest) else parityIn w rest) = false
    rw [hu]
    exact ih (fun v hv => h v (List.mem_cons_of_mem u hv))

theorem dWord_ne {n : Nat} (deg : Fin n → Nat) (genDiff : Fin n → FreeAlg n)
    (hdeg : ∀ i : Fin n, deg i ≥ 2)
    (hgd : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → wordDeg deg u + 1 = deg i) :
    ∀ w : List (Fin n), ∀ v ∈ dWord genDiff w, v ≠ [] := by
  intro w
  induction w with
  | nil => intro v hv; exact absurd hv List.not_mem_nil
  | cons i rest _ =>
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨u, hu, hv'⟩ := List.mem_flatMap.mp h
      rw [List.mem_map] at hv'
      obtain ⟨r, hr, rfl⟩ := hv'
      intro he
      have hu0 : u = [] := (List.append_eq_nil_iff.mp he).1
      have := hgd i u hu; have := hdeg i
      subst hu0
      have h0 : wordDeg deg ([] : List (Fin n)) = 0 := rfl
      omega
    · obtain ⟨u, hu, hv'⟩ := List.mem_flatMap.mp h
      rw [List.mem_map] at hv'
      obtain ⟨r, _, rfl⟩ := hv'
      have : u = [i] := List.mem_singleton.mp hu
      subst this
      exact List.cons_ne_nil i r

theorem part3 {n : Nat} (deg : Fin n → Nat) (genDiff : Fin n → FreeAlg n)
    (hdeg : ∀ i : Fin n, deg i ≥ 2)
    (hgd : ∀ (i : Fin n) (u : List (Fin n)), u ∈ genDiff i → wordDeg deg u + 1 = deg i) :
    (∀ p : FreeAlg n, parityIn [] (dAlg genDiff p) = false) ∧
      ¬ ∃ p : FreeAlg n, AlgEq (dAlg genDiff p) [[]] := by
  have h1 : ∀ p : FreeAlg n, parityIn [] (dAlg genDiff p) = false := by
    intro p
    apply parity_false
    intro v hv
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp hv
    exact dWord_ne deg genDiff hdeg hgd w v hw
  refine ⟨h1, fun ⟨p, hp⟩ => ?_⟩
  have := hp []
  rw [h1 p] at this
  exact Bool.noConfusion this

theorem dWord_unknot (w : List (Fin 1)) : dWord (fun _ : Fin 1 => ([] : FreeAlg 1)) w = [] := by
  induction w with
  | nil => rfl
  | cons i rest ih =>
    show freeMul [] [rest] ++ freeMul [[i]] (dWord _ rest) = []
    rw [ih]; rfl

theorem dAlg_unknot (p : FreeAlg 1) : dAlg (fun _ : Fin 1 => ([] : FreeAlg 1)) p = [] := by
  induction p with
  | nil => rfl
  | cons u rest ih =>
    show dWord _ u ++ rest.flatMap _ = []
    rw [dWord_unknot]
    exact ih

theorem main_proof : type_of% @OMA.S_mo_423477.main := by
  refine ⟨fun D => part1 D, fun n deg hdeg => ⟨len_le deg hdeg, deg_zero deg hdeg, enum deg hdeg⟩,
    fun n deg genDiff hdeg hgd => part3 deg genDiff hdeg hgd, ?_⟩
  refine ⟨fun _ => Nat.le_refl 1, fun _ u hu => absurd hu List.not_mem_nil, ?_,
    fun _ u hu => ?_, ⟨[[0]], fun _ => rfl⟩⟩
  · rintro ⟨p, hp⟩
    have := hp []
    rw [dAlg_unknot] at this
    exact Bool.noConfusion this
  · rw [List.mem_singleton.mp hu]; rfl

end OMA.S_mo_423477.Proof

theorem OMA.solution : type_of% @OMA.S_mo_423477.main := OMA.S_mo_423477.Proof.main_proof
