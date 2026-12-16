import OMAStatements.S_mo_474295
import Mathlib

/-! Own disproof of the first conjunct: no additively optimal oracle prefix machine exists in the
stated sense, because `OraclePrefixMachine` only asks each section `V A` to be recursive in `A`
separately (no uniformity in the oracle). Given any `U`, let `V A` halt only on the empty program,
printing a word `s A` that `U A` does not print on any program of length `≤ sInf A` (outputs of
the finitely many short programs form a finite set). Each `V A` is a computable constant-like
function, prefix-free trivially. Optimality gives a constant `c`; the oracle `A = {c}` then
yields a `U A`-program of length `≤ c` printing `s A`, a contradiction. -/

open OMA.S_mo_474295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474295.main) := by
  intro H
  obtain ⟨U, hUopt⟩ := H.1
  have hfin : ∀ (A : Set ℕ) (n : ℕ),
      {x : List Bool | ∃ q : List Bool, x ∈ U A q ∧ q.length ≤ n}.Finite := by
    intro A n
    refine ((List.finite_length_le Bool n).biUnion fun q _ =>
      Set.Subsingleton.finite (s := {x : List Bool | x ∈ U A q})
        (fun x hx y hy => Part.mem_unique hx hy)).subset ?_
    rintro x ⟨q, hxq, hq⟩
    exact Set.mem_biUnion (x := q) hq hxq
  have hex : ∀ (A : Set ℕ) (n : ℕ), ∃ s : List Bool,
      s ∉ {x : List Bool | ∃ q : List Bool, x ∈ U A q ∧ q.length ≤ n} := by
    intro A n
    by_contra h
    push_neg at h
    exact absurd ((hfin A n).subset (fun x _ => h x)) (Set.infinite_univ (α := List Bool))
  choose s hs using fun A : Set ℕ => hex A (sInf A)
  let V : Set ℕ → List Bool →. List Bool := fun A p =>
    ((Option.casesOn (motive := fun _ => Option (List Bool)) p.head? (some (s A))
      (fun _ => none) : Option (List Bool)) : Part (List Bool))
  have hV : OraclePrefixMachine V := by
    unfold OraclePrefixMachine
    intro A
    refine ⟨?_, ?_⟩
    · apply Partrec.recursiveIn
      exact Computable.ofOption (Computable.option_casesOn Primrec.list_head?.to_comp
        (Computable.const _) (Computable.const _))
    · intro p q hp hq _
      have key : ∀ r : List Bool, (V A r).Dom → r = [] := by
        intro r hr
        cases r with
        | nil => rfl
        | cons b t =>
          exfalso
          first
            | simp [V] at hr
            | exact hr
      rw [key p hp, key q hq]
  obtain ⟨c, hc⟩ := hUopt.2 V hV
  have hmem : s {c} ∈ V {c} [] := by
    first
      | simp [V]
      | exact Part.mem_some _
  obtain ⟨q, hq, hlen⟩ := hc {c} [] (s {c}) hmem
  apply hs {c}
  simp only [Set.mem_setOf_eq]
  refine ⟨q, hq, ?_⟩
  rw [csInf_singleton]
  simpa using hlen
