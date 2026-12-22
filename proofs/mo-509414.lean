import OMAStatements.S_mo_509414
import Mathlib

/-! Own proof of mo-509414 (lane D142). The basic axioms of the small-set theory are
inconsistent: `dualProject x ∅` contains every object (a universal set `V`), and
`dualProject (pseudocomplement (membershipTable V) ∅ (product V V)) (equalityTable V)`
is a Russell set `{a | a ∉ a}`. Hence the extension theories have no models, every sentence
(in particular falsum) holds in all of their small reducts, while the von Neumann universe
`ZFSet` is a model of the Zermelo axioms and of ZFA (no atoms), in which falsum fails. -/

namespace OMA.D142_509414
open OMA.S_mo_509414

theorem basic_false (M : SmallSetStructure) (h : BasicAxioms M) : False := by
  have hV : ∀ a, M.mem a (M.dualProject M.emptySet M.emptySet) := fun a =>
    ((h.dualProject M.emptySet M.emptySet).2 a).2 (fun b hb => ((h.emptySet.2 _).1 hb).elim)
  generalize M.dualProject M.emptySet M.emptySet = V at hV
  have key : ∀ a, M.mem a (M.dualProject
      (M.pseudocomplement (M.membershipTable V) M.emptySet (M.product V V))
      (M.equalityTable V)) ↔ ¬ M.mem a a := by
    intro a
    rw [(h.dualProject _ _).2 a]
    constructor
    · intro hR haa
      have hE : M.mem (M.orderedPair a a) (M.equalityTable V) :=
        ((h.equalityTable V).2 _).2 ⟨a, rfl, hV a⟩
      have hX := ((h.pseudocomplement _ _ _).2 _).1 (hR a hE)
      have hMt : M.mem (M.orderedPair a a) (M.membershipTable V) :=
        ((h.membershipTable V).2 _).2 ⟨a, a, rfl, haa, hV a⟩
      exact (h.emptySet.2 _).1 (hX.1 hMt)
    · intro hn b hb
      obtain ⟨c, hc, -⟩ := ((h.equalityTable V).2 _).1 hb
      have hp := h.orderedPairInjective _ _ _ _ hc
      have hba : b = a := hp.2.trans hp.1.symm
      rw [hba]
      refine ((h.pseudocomplement _ _ _).2 _).2 ⟨fun hm => ?_, ((h.product V V).2 _).2
        ⟨a, a, rfl, hV a, hV a⟩⟩
      obtain ⟨a', b', he, hab, -⟩ := ((h.membershipTable V).2 _).1 hm
      have hq := h.orderedPairInjective _ _ _ _ he
      rw [← hq.1, ← hq.2] at hab
      exact absurd hab hn
  generalize M.dualProject
      (M.pseudocomplement (M.membershipTable V) M.emptySet (M.product V V))
      (M.equalityTable V) = R at key
  have k := key R
  by_cases hRR : M.mem R R
  · exact (k.1 hRR) hRR
  · exact hRR (k.2 hRR)

/-- The von Neumann universe as a set structure without atoms. -/
def zfModel : SetStructure where
  Carrier := ZFSet.{0}
  atom _ := False
  mem a b := a ∈ b

theorem zf_isZermelo : IsZermelo zfModel where
  atomsEmpty := fun _ h => False.elim h
  extensionality := fun _ _ _ _ h => ZFSet.ext h
  emptySet := ⟨(∅ : ZFSet.{0}), fun h => h, fun z => ZFSet.notMem_empty z⟩
  pairing := fun a b => ⟨({a, b} : ZFSet.{0}), fun h => h, fun _ => ZFSet.mem_pair⟩
  union := fun a _ => ⟨ZFSet.sUnion a, fun h => h, fun _ => ZFSet.mem_sUnion⟩
  powerSet := fun a _ => ⟨ZFSet.powerset a, fun h => h, fun z =>
    ⟨fun hz => ⟨fun h => h, fun w hw => ZFSet.subset_def.1 (ZFSet.mem_powerset.1 hz) hw⟩,
     fun hz => ZFSet.mem_powerset.2 (ZFSet.subset_def.2 fun w hw => hz.2 w hw)⟩⟩
  infinity := ⟨ZFSet.omega, fun h => h,
    ⟨(∅ : ZFSet.{0}), ⟨fun h => h, fun z => ZFSet.notMem_empty z⟩, ZFSet.omega_zero⟩,
    fun a ha => ⟨(insert (a : ZFSet.{0}) a : ZFSet.{0}), ⟨fun h => h, fun _ => ZFSet.mem_insert_iff.trans or_comm⟩,
      ZFSet.omega_succ ha⟩⟩
  separation := fun _ φ v a _ =>
    ⟨ZFSet.sep (fun z => zfModel.realize φ (fun x => x.elim z v)) a, fun h => h,
     fun _ => ZFSet.mem_sep⟩
  foundation := fun (a : ZFSet.{0}) hne => by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨b, hb, hmin⟩ := WellFounded.has_min ZFSet.mem_wf {x : ZFSet.{0} | x ∈ a} ⟨z, hz⟩
    exact ⟨b, hb, fun x hx hxb => hmin x hx hxb⟩

theorem zf_isZFA : IsZFA zfModel where
  toIsZermelo := zf_isZermelo
  replacement := by
    intro n φ v (a : ZFSet.{0}) _ hφ
    let f : ZFSet.{0} → ZFSet.{0} := fun x =>
      Classical.epsilon (fun y : ZFSet.{0} => zfModel.realize φ (replacementAssignment v x y))
    letI : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
    refine ⟨ZFSet.image f a, fun h => h, fun (y : ZFSet.{0}) => ?_⟩
    show y ∈ ZFSet.image f a ↔ _
    rw [ZFSet.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, Classical.epsilon_spec (hφ x hx).exists⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨x, hx, (hφ x hx).unique (Classical.epsilon_spec (hφ x hx).exists) hr⟩

theorem not_sat_bot (N : SetStructure) : ¬ N.satisfies ⊥ := by
  intro h
  first
    | exact h
    | exact (FirstOrder.Language.Formula.realize_bot).1 h
    | simpa [SetStructure.satisfies, SetStructure.realize] using h

theorem part1 : ¬ Conservative IsZermelo (fun M => SmallAxioms M ∧ TransitiveInduction M) :=
  fun hC => not_sat_bot zfModel
    (hC ⊥ (fun M hM => (basic_false M hM.1.toBasicAxioms).elim) zfModel zf_isZermelo)

theorem part2 (Extra : SmallSetStructure → Prop) :
    ¬ Conservative IsZFA (fun M => SmallAxioms M ∧ TransitiveInduction M ∧ Extra M) :=
  fun hC => not_sat_bot zfModel
    (hC ⊥ (fun M hM => (basic_false M hM.1.toBasicAxioms).elim) zfModel zf_isZFA)

end OMA.D142_509414

theorem OMA.solution : type_of% @OMA.S_mo_509414.main :=
  ⟨OMA.D142_509414.part1, OMA.D142_509414.part2⟩
