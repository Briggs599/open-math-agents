import OMAStatements.S_mo_231065

/-! Own proof of mo-231065 (lane D162). Linear dependence of two vectors is equivalent to the
  vanishing of all 2 x 2 minors (if u /= 0 at i0, use (v i0, -u i0)); for three vectors, a
  relation a u + b v + c w = 0 multiplies every 3 x 3 minor by a, b and c to zero (Cramer
  identities), and conversely if some 2 x 2 minor of (u, v) is nonzero the cofactor vector
  (P(v,w), -P(u,w), P(u,v)) at those two coordinates is a relation (Laplace expansion).
  All remaining statements are polynomial identities, closed by grind. -/

namespace OMA.S_mo_231065.Proof
open OMA.S_mo_231065

theorem dep2_iff {K I : Type} [Field K] (u v : I → K) :
    LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a, b, hab, h⟩ i j
    have hi := h i
    have hj := h j
    unfold plucker2
    have h1 : a * (u i * v j - u j * v i) = 0 := by grind
    have h2 : b * (u i * v j - u j * v i) = 0 := by grind
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hab
        rw [ha, hb]
      grind
    · grind
  · intro h
    by_cases hu : ∀ i, u i = 0
    · refine ⟨1, 0, ?_, fun i => ?_⟩
      · intro h0
        have h1 : (1 : K) = 0 := congrArg Prod.fst h0
        grind
      · rw [hu i]
        grind
    · have ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 :=
        Classical.byContradiction fun hc => hu (fun i => Classical.byContradiction fun hi => hc ⟨i, hi⟩)
      refine ⟨v i0, -u i0, ?_, fun j => ?_⟩
      · intro h0
        have h1 : -u i0 = 0 := congrArg Prod.snd h0
        apply hi0
        grind
      · have := h i0 j
        unfold plucker2 at this
        grind

theorem dep3_iff {K I : Type} [Field K] (u v w : I → K) :
    LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a, b, c, habc, h⟩ i j k
    have hi := h i
    have hj := h j
    have hk := h k
    unfold plucker3
    have ea : a * (u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
        u k * (v i * w j - v j * w i)) =
        (a * u i + b * v i + c * w i) * (v j * w k - v k * w j) -
        (a * u j + b * v j + c * w j) * (v i * w k - v k * w i) +
        (a * u k + b * v k + c * w k) * (v i * w j - v j * w i) := by grind
    have eb : b * (u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
        u k * (v i * w j - v j * w i)) =
        -((a * u i + b * v i + c * w i) * (u j * w k - u k * w j)) +
        (a * u j + b * v j + c * w j) * (u i * w k - u k * w i) -
        (a * u k + b * v k + c * w k) * (u i * w j - u j * w i) := by grind
    have ec : c * (u i * (v j * w k - v k * w j) - u j * (v i * w k - v k * w i) +
        u k * (v i * w j - v j * w i)) =
        (a * u i + b * v i + c * w i) * (u j * v k - u k * v j) -
        (a * u j + b * v j + c * w j) * (u i * v k - u k * v i) +
        (a * u k + b * v k + c * w k) * (u i * v j - u j * v i) := by grind
    rw [hi, hj, hk] at ea eb ec
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc : c ≠ 0 := by
          intro hc
          apply habc
          rw [ha, hb, hc]
        grind
      · grind
    · grind
  · intro h
    by_cases h2 : LinDep2 u v
    · obtain ⟨a, b, hab, hl⟩ := h2
      refine ⟨a, b, 0, ?_, fun i => ?_⟩
      · intro h0
        apply hab
        have h1 : a = 0 := congrArg Prod.fst h0
        have h2 : b = 0 := congrArg (fun p => p.2.1) h0
        rw [h1, h2]
      · have := hl i
        grind
    · have ⟨i0, j0, hij⟩ : ∃ i j, plucker2 u v i j ≠ 0 :=
        Classical.byContradiction fun hc => h2 ((dep2_iff u v).mpr fun i j =>
          Classical.byContradiction fun hne => hc ⟨i, j, hne⟩)
      refine ⟨plucker2 v w i0 j0, -plucker2 u w i0 j0, plucker2 u v i0 j0, ?_, fun k => ?_⟩
      · intro h0
        have h1 : plucker2 u v i0 j0 = 0 := congrArg (fun p => p.2.2) h0
        exact hij h1
      · have := h i0 j0 k
        unfold plucker3 at this
        unfold plucker2
        grind

theorem part1c {K I : Type} [Field K] (u v : I → K) (hnd : ¬ LinDep2 u v) :
    ¬ LinDep2 u (fun i => u i + v i) ∧
    ¬ LinDep2 v (fun i => u i + v i) ∧
    (∀ i j k : I, plucker3 u v (fun r => u r + v r) i j k = 0) := by
  refine ⟨?_, ?_, fun i j k => ?_⟩
  · rintro ⟨a, b, hab, h⟩
    apply hnd
    refine ⟨a + b, b, ?_, fun i => ?_⟩
    · intro h0
      apply hab
      have h1 : a + b = 0 := congrArg Prod.fst h0
      have h2 : b = 0 := congrArg Prod.snd h0
      have h3 : a = 0 := by grind
      rw [h3, h2]
    · have := h i
      grind
  · rintro ⟨a, b, hab, h⟩
    apply hnd
    refine ⟨b, a + b, ?_, fun i => ?_⟩
    · intro h0
      apply hab
      have h1 : b = 0 := congrArg Prod.fst h0
      have h2 : a + b = 0 := congrArg Prod.snd h0
      have h3 : a = 0 := by grind
      rw [h3, h1]
    · have := h i
      grind
  · unfold plucker3
    grind

end OMA.S_mo_231065.Proof

open OMA.S_mo_231065 OMA.S_mo_231065.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨fun K I _ u v w => ⟨dep2_iff u v, dep3_iff u v w, fun h => part1c u v h⟩,
    fun K I _ u0 w v3 t i j k => ?_, fun K I _ p0 w1 w2 q1 q2 ε lam i j k => ⟨?_, ?_⟩,
    fun K I _ p0 w q t1 t2 t3 i j k => ?_⟩
  · unfold plucker3
    grind
  · unfold plucker3
    grind
  · unfold plucker3
    grind
  · unfold plucker3
    grind
