import OMAStatements.S_mo_322351

/-!
# Proof of mo-322351 (D124, own work)
-/


namespace OMA.mo_322351_proof

open OMA.S_mo_322351

/-! ## Group facts -/

section Gp
variable (G : Grp)

theorem inv_unique (a b : G.Carrier) (h : G.mul a b = G.one) : b = G.inv a := by
  have := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at this
  exact this

theorem inv_inv' (a : G.Carrier) : G.inv (G.inv a) = a :=
  (inv_unique G (G.inv a) a (G.inv_mul a)).symm

theorem mul_inv_rev' (a b : G.Carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply inv_unique
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]

theorem inv_one' : G.inv G.one = G.one := by
  symm; apply inv_unique; rw [G.one_mul]

theorem cl1 (a b : G.Carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem cl2 (a b : G.Carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

end Gp

/-! ## Commensurability -/

theorem fi_mono {G : Grp} {A B B' : Subgrp G} (h : ∀ x, B.mem x → B'.mem x) :
    FiniteIndex A B → FiniteIndex A B' := by
  intro ⟨R, hR, hc⟩
  exact ⟨R, hR, fun a ha => by
    obtain ⟨r, hr, hb⟩ := hc a ha
    exact ⟨r, hr, h _ hb⟩⟩

theorem fi_trans {G : Grp} {A B C : Subgrp G} (h1 : FiniteIndex A (subgrpInter A B))
    (h2 : FiniteIndex B (subgrpInter B C)) : FiniteIndex A (subgrpInter A C) := by
  classical
  obtain ⟨R, hR, hc1⟩ := h1
  obtain ⟨S, _, hc2⟩ := h2
  let P : G.Carrier → G.Carrier → Prop := fun s t =>
    (A.mem t ∧ B.mem t) ∧ (B.mem (G.mul (G.inv s) t) ∧ C.mem (G.mul (G.inv s) t))
  let tf : G.Carrier → G.Carrier := fun s => if h : ∃ t, P s t then Classical.choose h else G.one
  have htA : ∀ s, A.mem (tf s) := by
    intro s
    show A.mem (if h : ∃ t, P s t then Classical.choose h else G.one)
    split
    · next h => exact (Classical.choose_spec h).1.1
    · exact A.one_mem
  refine ⟨R.flatMap (fun r => S.map (fun s => G.mul r (tf s))), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨r, hr, s, _, rfl⟩ := hx
    exact A.mul_mem (hR r hr) (htA s)
  · intro a ha
    obtain ⟨r, hr, hb⟩ := hc1 a ha
    obtain ⟨s, hs, hsc⟩ := hc2 _ hb.2
    have hex : ∃ t, P s t := ⟨_, hb, hsc⟩
    have htf : tf s = Classical.choose hex := dif_pos hex
    have spec := Classical.choose_spec hex
    rw [← htf] at spec
    refine ⟨G.mul r (tf s), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, s, hs, rfl⟩
    · have e : G.mul (G.inv (G.mul r (tf s))) a =
          G.mul (G.inv (G.mul (G.inv s) (tf s))) (G.mul (G.inv s) (G.mul (G.inv r) a)) := by
        simp only [mul_inv_rev', inv_inv', G.mul_assoc, cl1, cl2]
      refine ⟨?_, ?_⟩
      · rw [mul_inv_rev', G.mul_assoc]
        exact A.mul_mem (A.inv_mem (htA s)) (A.mul_mem (A.inv_mem (hR r hr)) ha)
      · rw [e]
        exact C.mul_mem (C.inv_mem spec.2.2) hsc.2

theorem inter_comm {G : Grp} (A B : Subgrp G) (x : G.Carrier) :
    (subgrpInter A B).mem x → (subgrpInter B A).mem x := fun h => ⟨h.2, h.1⟩

theorem comm_refl {G : Grp} (A : Subgrp G) : Commensurable A A := by
  have : FiniteIndex A (subgrpInter A A) :=
    ⟨[G.one], fun r hr => by
      rw [List.mem_singleton] at hr; rw [hr]; exact A.one_mem,
     fun a ha => ⟨G.one, List.mem_singleton_self _, by
      rw [inv_one', G.one_mul]; exact ⟨ha, ha⟩⟩⟩
  exact ⟨this, this⟩

theorem comm_symm {G : Grp} {A B : Subgrp G} (h : Commensurable A B) : Commensurable B A :=
  ⟨fi_mono (inter_comm A B) h.2, fi_mono (inter_comm A B) h.1⟩

theorem comm_trans {G : Grp} {A B C : Subgrp G} (h1 : Commensurable A B) (h2 : Commensurable B C) :
    Commensurable A C :=
  ⟨fi_trans h1.1 h2.1,
   fi_mono (inter_comm C A) (fi_trans (fi_mono (inter_comm B C) h2.2) (fi_mono (inter_comm A B) h1.2))⟩

theorem part1 : ∀ (G : Grp),
      (∀ A : Subgrp G, Commensurable A A) ∧
      (∀ A B : Subgrp G, Commensurable A B → Commensurable B A) ∧
      (∀ A B C : Subgrp G, Commensurable A B → Commensurable B C → Commensurable A C) :=
  fun _ => ⟨comm_refl, fun _ _ h => comm_symm h, fun _ _ _ h1 h2 => comm_trans h1 h2⟩

/-! ## Images -/

theorem fi_image {G Q : Grp} (π : GrpHom G Q) {A B : Subgrp G} (h : FiniteIndex A (subgrpInter A B)) :
    FiniteIndex (subgrpImage π A) (subgrpInter (subgrpImage π A) (subgrpImage π B)) := by
  obtain ⟨R, hR, hc⟩ := h
  refine ⟨R.map π.toFun, ?_, ?_⟩
  · intro y hy
    rw [List.mem_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    exact ⟨r, hR r hr, rfl⟩
  · intro y ⟨a, ha, hay⟩
    obtain ⟨r, hr, hb⟩ := hc a ha
    refine ⟨π.toFun r, List.mem_map_of_mem hr, ?_, ?_⟩
    · exact ⟨_, hb.1, by rw [π.map_mul, π.map_inv, hay]⟩
    · exact ⟨_, hb.2, by rw [π.map_mul, π.map_inv, hay]⟩

theorem fi_reflect {G Q : Grp} (π : GrpHom G Q) (K : List G.Carrier)
    (hK : ∀ x, π.toFun x = Q.one ↔ x ∈ K) {A B : Subgrp G}
    (h : FiniteIndex (subgrpImage π A) (subgrpInter (subgrpImage π A) (subgrpImage π B))) :
    FiniteIndex A (subgrpInter A B) := by
  classical
  obtain ⟨Y, hY, hc⟩ := h
  let ay : Q.Carrier → G.Carrier := fun y =>
    if h : ∃ a, A.mem a ∧ π.toFun a = y then Classical.choose h else G.one
  let P : Q.Carrier → G.Carrier → G.Carrier → Prop := fun y k w =>
    A.mem w ∧ B.mem (G.mul (G.inv (G.mul (ay y) k)) w)
  let wf : Q.Carrier → G.Carrier → G.Carrier := fun y k =>
    if h : ∃ w, P y k w then Classical.choose h else G.one
  have hwA : ∀ y k, A.mem (wf y k) := by
    intro y k
    show A.mem (if h : ∃ w, P y k w then Classical.choose h else G.one)
    split
    · next h => exact (Classical.choose_spec h).1
    · exact A.one_mem
  refine ⟨Y.flatMap (fun y => K.map (fun k => wf y k)), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, _, k, _, rfl⟩ := hx
    exact hwA y k
  · intro a ha
    obtain ⟨y, hy, ⟨u, hu, hu'⟩, ⟨b, hb, hb'⟩⟩ := hc (π.toFun a) ⟨a, ha, rfl⟩
    have hex : ∃ a', A.mem a' ∧ π.toFun a' = y := by
      obtain ⟨a', ha', e⟩ := hY y hy
      exact ⟨a', ha', e⟩
    have hay : ay y = Classical.choose hex := dif_pos hex
    have hspec := Classical.choose_spec hex
    rw [← hay] at hspec
    let k := G.mul (G.mul (G.inv (ay y)) a) (G.inv b)
    have hk : π.toFun k = Q.one := by
      show π.toFun (G.mul (G.mul (G.inv (ay y)) a) (G.inv b)) = Q.one
      rw [π.map_mul, π.map_mul, π.map_inv, π.map_inv, hspec.2, hb']
      simp only [mul_inv_rev', inv_inv', Q.mul_assoc, cl1, cl2, Q.inv_mul]
    have hkK : k ∈ K := (hK k).mp hk
    have eb : G.mul (G.inv (G.mul (ay y) k)) a = b := by
      show G.mul (G.inv (G.mul (ay y) (G.mul (G.mul (G.inv (ay y)) a) (G.inv b)))) a = b
      simp only [mul_inv_rev', inv_inv', G.mul_assoc, cl1, cl2, G.inv_mul, G.mul_one]
    have hex2 : ∃ w, P y k w := ⟨a, ha, by rw [eb]; exact hb⟩
    have hw : wf y k = Classical.choose hex2 := dif_pos hex2
    have wspec := Classical.choose_spec hex2
    rw [← hw] at wspec
    refine ⟨wf y k, ?_, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨y, hy, k, hkK, rfl⟩
    · exact A.mul_mem (A.inv_mem (hwA y k)) ha
    · have e : G.mul (G.inv (wf y k)) a =
          G.mul (G.inv (G.mul (G.inv (G.mul (ay y) k)) (wf y k)))
            (G.mul (G.inv (G.mul (ay y) k)) a) := by
        simp only [mul_inv_rev', inv_inv', G.mul_assoc, cl1, cl2]
      rw [e, eb]
      exact B.mul_mem (B.inv_mem wspec.2) hb

theorem part2 : ∀ (G Q : Grp) (π : GrpHom G Q) (A B : Subgrp G),
      (Commensurable A B → Commensurable (subgrpImage π A) (subgrpImage π B)) ∧
      (IsFiniteSubgrp (kerHom π) →
        (Commensurable A B ↔ Commensurable (subgrpImage π A) (subgrpImage π B))) := by
  intro G Q π A B
  have fwd : Commensurable A B → Commensurable (subgrpImage π A) (subgrpImage π B) := by
    intro h
    exact ⟨fi_image π h.1, fi_mono (inter_comm _ _) (fi_image π (fi_mono (inter_comm A B) h.2))⟩
  refine ⟨fwd, fun ⟨K, hK⟩ => ⟨fwd, fun h => ⟨fi_reflect π K hK h.1, ?_⟩⟩⟩
  exact fi_mono (inter_comm B A) (fi_reflect π K hK (fi_mono (inter_comm _ _) h.2))

end OMA.mo_322351_proof

namespace OMA.mo_322351_proof

open OMA.S_mo_322351

/-! ## Compact kernels -/

theorem part3 : ∀ (F G Q : TopGrp) (τ : ContGrpHom F G) (α : ContGrpHom G Q),
      Function.Surjective τ.hom.toFun →
      IsCompactSubgrp F (kerHom τ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsCompactSubgrp F (kerHom (compContHom α τ).hom) := by
  classical
  intro F G Q τ α hsurj hcomp ⟨Kα, hK⟩ C hCo hCcov
  -- lifts of the kernel elements of `α`
  let lift : G.grp.Carrier → F.grp.Carrier := fun k => Classical.choose (hsurj k)
  have hlift : ∀ k, τ.hom.toFun (lift k) = k := fun k => Classical.choose_spec (hsurj k)
  let Ck : G.grp.Carrier → (F.grp.Carrier → Prop) → Prop := fun k U =>
    ∃ V, C V ∧ U = fun x => V (F.grp.mul (lift k) x)
  have hCkO : ∀ k U, Ck k U → F.isOpen U := by
    intro k U ⟨V, hV, hU⟩
    rw [hU]; exact F.isOpen_leftMul _ V (hCo V hV)
  have hCkcov : ∀ k, k ∈ Kα → ∀ x, (kerHom τ.hom).mem x → ∃ U, Ck k U ∧ U x := by
    intro k hk x hx
    have hmem : (kerHom (compContHom α τ).hom).mem (F.grp.mul (lift k) x) := by
      show α.hom.toFun (τ.hom.toFun (F.grp.mul (lift k) x)) = Q.grp.one
      have hx' : τ.hom.toFun x = G.grp.one := hx
      rw [τ.hom.map_mul, hlift, hx', G.grp.mul_one]
      exact (hK k).mpr hk
    obtain ⟨V, hV, hVx⟩ := hCcov _ hmem
    exact ⟨fun y => V (F.grp.mul (lift k) y), ⟨V, hV, rfl⟩, hVx⟩
  let sub : G.grp.Carrier → List (F.grp.Carrier → Prop) := fun k =>
    if h : k ∈ Kα then Classical.choose (hcomp (Ck k) (hCkO k) (hCkcov k h)) else []
  have hsub : ∀ k, k ∈ Kα → (∀ U, U ∈ sub k → Ck k U) ∧
      (∀ x, (kerHom τ.hom).mem x → ∃ U, U ∈ sub k ∧ U x) := by
    intro k hk
    have e : sub k = Classical.choose (hcomp (Ck k) (hCkO k) (hCkcov k hk)) := dif_pos hk
    rw [e]
    exact Classical.choose_spec (hcomp (Ck k) (hCkO k) (hCkcov k hk))
  let back : G.grp.Carrier → (F.grp.Carrier → Prop) → (F.grp.Carrier → Prop) := fun k U =>
    if h : Ck k U then Classical.choose h else fun _ => True
  have hback : ∀ k U, Ck k U → C (back k U) ∧ U = fun x => (back k U) (F.grp.mul (lift k) x) := by
    intro k U h
    have e : back k U = Classical.choose h := dif_pos h
    rw [e]
    exact Classical.choose_spec h
  refine ⟨Kα.flatMap (fun k => (sub k).map (back k)), ?_, ?_⟩
  · intro W hW
    simp only [List.mem_flatMap, List.mem_map] at hW
    obtain ⟨k, hk, U, hU, rfl⟩ := hW
    exact (hback k U ((hsub k hk).1 U hU)).1
  · intro x hx
    have hx' : α.hom.toFun (τ.hom.toFun x) = Q.grp.one := hx
    let k := τ.hom.toFun x
    have hk : k ∈ Kα := (hK k).mp hx'
    have hy : (kerHom τ.hom).mem (F.grp.mul (F.grp.inv (lift k)) x) := by
      show τ.hom.toFun (F.grp.mul (F.grp.inv (lift k)) x) = G.grp.one
      rw [τ.hom.map_mul, τ.hom.map_inv, hlift]
      exact G.grp.inv_mul _
    obtain ⟨U, hU, hUy⟩ := (hsub k hk).2 _ hy
    have hb := hback k U ((hsub k hk).1 U hU)
    refine ⟨back k U, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map]
      exact ⟨k, hk, U, hU, rfl⟩
    · have := hUy
      rw [hb.2] at this
      simp only [cl2] at this
      exact this

theorem fe_ext {F G Q : Grp} {ψ : GrpHom F Q} {α : GrpHom G Q} (x y : FiberElem ψ α)
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y
  simp only at h1 h2
  subst h1 h2
  rfl

theorem part4 : ∀ (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q),
      IsCompactSubgrp F (kerHom ψ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsFiniteSubgrp (kerHom (fiberProdProj1 ψ α).hom) ∧
      IsCompactSubgrp (fiberProdTopGrp ψ α) (kerHom (fiberProdProj2 ψ α).hom) ∧
      (Function.Surjective ψ.hom.toFun → Function.Surjective (fiberProdProj2 ψ α).hom.toFun) := by
  classical
  intro F G Q ψ α hcomp ⟨Kα, hK⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨Kα.attach.map (fun g => (⟨F.grp.one, g.1, by
        rw [ψ.hom.map_one]
        exact (show α.hom.toFun g.1 = Q.grp.one from (hK g.1).mpr g.2).symm⟩ :
          FiberElem ψ.hom α.hom)), ?_⟩
    intro x
    constructor
    · intro hx
      have hx' : x.fst = F.grp.one := hx
      have hg : α.hom.toFun x.snd = Q.grp.one := by rw [← x.compat, hx', ψ.hom.map_one]
      exact List.mem_map.mpr ⟨⟨x.snd, (hK _).mp hg⟩, List.mem_attach _ _,
        fe_ext _ _ hx'.symm rfl⟩
    · intro hx
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      rfl
  · intro C hCo hCcov
    let C' : (F.grp.Carrier → Prop) → Prop := fun U =>
      ∃ W V, C W ∧ G.isOpen V ∧ V G.grp.one ∧ F.isOpen U ∧
        ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y
    have hC'o : ∀ U, C' U → F.isOpen U := fun U ⟨_, _, _, _, _, hU, _⟩ => hU
    have hC'cov : ∀ f, (kerHom ψ.hom).mem f → ∃ U, C' U ∧ U f := by
      intro f hf
      have hf' : ψ.hom.toFun f = Q.grp.one := hf
      let x : FiberElem ψ.hom α.hom := ⟨f, G.grp.one, by rw [hf', α.hom.map_one]⟩
      obtain ⟨W, hW, hWx⟩ := hCcov x rfl
      obtain ⟨U, V, hU, hV, hUf, hV1, hsub⟩ := hCo W hW x hWx
      exact ⟨U, ⟨W, V, hW, hV, hV1, hU, hsub⟩, hUf⟩
    obtain ⟨sub, hsubC, hsubcov⟩ := hcomp C' hC'o hC'cov
    let back : (F.grp.Carrier → Prop) → ((fiberProdTopGrp ψ α).grp.Carrier → Prop) := fun U =>
      if h : C' U then Classical.choose h else fun _ => True
    have hback : ∀ U, C' U → ∃ V, C (back U) ∧ G.isOpen V ∧ V G.grp.one ∧ F.isOpen U ∧
        ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → (back U) y := by
      intro U h
      have e : back U = Classical.choose h := dif_pos h
      rw [e]
      exact Classical.choose_spec h
    refine ⟨sub.map back, ?_, ?_⟩
    · intro W hW
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hW
      obtain ⟨V, hC, _⟩ := hback U (hsubC U hU)
      exact hC
    · intro x hx
      have hx' : x.snd = G.grp.one := hx
      have hf : (kerHom ψ.hom).mem x.fst := by
        show ψ.hom.toFun x.fst = Q.grp.one
        rw [x.compat, hx', α.hom.map_one]
      obtain ⟨U, hU, hUx⟩ := hsubcov _ hf
      obtain ⟨V, _, _, hV1, _, hrect⟩ := hback U (hsubC U hU)
      refine ⟨back U, List.mem_map_of_mem hU, ?_⟩
      apply hrect x hUx
      rw [hx']; exact hV1
  · intro hs g
    obtain ⟨f, hf⟩ := hs (α.hom.toFun g)
    exact ⟨⟨f, g, hf⟩, rfl⟩

/-! ## The two definitions of arithmeticity -/

theorem fi_congr {G : Grp} {A A' B B' : Subgrp G} (hA : ∀ x, A.mem x ↔ A'.mem x)
    (hB : ∀ x, B.mem x ↔ B'.mem x) : FiniteIndex A B → FiniteIndex A' B' := by
  intro ⟨R, hR, hc⟩
  exact ⟨R, fun r hr => (hA r).mp (hR r hr), fun a ha => by
    obtain ⟨r, hr, hb⟩ := hc a ((hA a).mpr ha)
    exact ⟨r, hr, (hB _).mp hb⟩⟩

theorem comm_congr {G : Grp} {A A' B : Subgrp G} (hA : ∀ x, A.mem x ↔ A'.mem x) :
    Commensurable A B → Commensurable A' B := by
  intro ⟨h1, h2⟩
  have hI : ∀ x, (subgrpInter A B).mem x ↔ (subgrpInter A' B).mem x := fun x =>
    ⟨fun h => ⟨(hA x).mp h.1, h.2⟩, fun h => ⟨(hA x).mpr h.1, h.2⟩⟩
  exact ⟨fi_congr hA hI h1, fi_congr (fun _ => Iff.rfl) hI h2⟩

theorem part5 : ∀ (C : QModel → Prop) (G Q : TopGrp) (α : ContGrpHom G Q) (Γ : Subgrp G.grp),
      ClosedUnderFiniteFiberLifts C →
      Function.Surjective α.hom.toFun →
      IsFiniteSubgrp (kerHom α.hom) →
      (IsArithmeticDef1 C G Γ ↔ IsArithmeticDef2 C α Γ) := by
  intro C G Q α Γ hC hαs hαf
  constructor
  · intro ⟨M, τ, hM, hτs, hτc, hcomm⟩
    refine ⟨M, compContHom α τ, hM, ?_, part3 M.grp G Q τ α hτs hτc hαf, ?_⟩
    · intro y
      obtain ⟨g, hg⟩ := hαs y
      obtain ⟨m, hm⟩ := hτs g
      exact ⟨m, by show α.hom.toFun (τ.hom.toFun m) = y; rw [hm, hg]⟩
    · have := ((part2 _ _ α.hom _ _).1 hcomm)
      refine comm_congr ?_ this
      intro y
      constructor
      · intro ⟨g, ⟨m, hm, hmg⟩, hgy⟩
        exact ⟨m, hm, by show α.hom.toFun (τ.hom.toFun m) = y; rw [hmg, hgy]⟩
      · intro ⟨m, hm, hmy⟩
        exact ⟨τ.hom.toFun m, ⟨m, hm, rfl⟩, hmy⟩
  · intro ⟨M, τ', hM, hτs, hτc, hcomm⟩
    let M' : QModel := ⟨fiberProdTopGrp τ' α, subgrpPreimage (fiberProdProj1 τ' α).hom M.arith⟩
    have hM' : C M' := hC M G Q τ' α hM hτs hαs hαf
    obtain ⟨_, hcomp2, hsurj2⟩ := part4 M.grp G Q τ' α hτc hαf
    refine ⟨M', fiberProdProj2 τ' α, hM', hsurj2 hτs, hcomp2, ?_⟩
    have himg : ∀ y, (subgrpImage τ'.hom M.arith).mem y ↔
        (subgrpImage α.hom (subgrpImage (fiberProdProj2 τ' α).hom M'.arith)).mem y := by
      intro y
      constructor
      · intro ⟨m, hm, hmy⟩
        obtain ⟨g, hg⟩ := hαs (τ'.hom.toFun m)
        exact ⟨g, ⟨⟨m, g, hg.symm⟩, hm, rfl⟩, by rw [hg, hmy]⟩
      · intro ⟨g, ⟨x, hx, hxg⟩, hgy⟩
        refine ⟨x.fst, hx, ?_⟩
        rw [x.compat]
        show α.hom.toFun x.snd = y
        rw [← hgy, ← hxg]
        rfl
    have hc2 := comm_congr himg hcomm
    exact ((part2 _ _ α.hom _ _).2 hαf).mpr hc2

/-! ## Sharpness -/

theorem part6 : ∀ (G0 : Grp) (Γ0 : Subgrp G0),
      ¬ IsFiniteSubgrp (kerHom (intProdProj G0)) ∧
      subgrpImage (intProdProj G0) (fullLiftSubgrp Γ0) =
        subgrpImage (intProdProj G0) (zeroLiftSubgrp Γ0) ∧
      ¬ Commensurable (fullLiftSubgrp Γ0) (zeroLiftSubgrp Γ0) := by
  intro G0 Γ0
  have big : ∀ L : List (Int × G0.Carrier), ∃ N : Int, ∀ x, x ∈ L → x.1 < N := by
    intro L
    induction L with
    | nil => exact ⟨0, fun x hx => absurd hx (List.not_mem_nil)⟩
    | cons a L ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max N (a.1 + 1), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := hN x hx
        omega
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨L, hL⟩
    obtain ⟨N, hN⟩ := big L
    have hmem : ((N, G0.one) : Int × G0.Carrier) ∈ L := (hL (N, G0.one)).mp rfl
    have := hN _ hmem
    exact Int.lt_irrefl _ this
  · have ext : ∀ (A B : Subgrp G0), (∀ x, A.mem x ↔ B.mem x) → A = B := by
      intro A B h
      cases A; cases B
      simp only [Subgrp.mk.injEq]
      funext x
      exact propext (h x)
    apply ext
    intro y
    constructor
    · intro ⟨x, hx, hxy⟩
      exact ⟨(0, x.2), ⟨rfl, hx⟩, hxy⟩
    · intro ⟨x, hx, hxy⟩
      exact ⟨x, hx.2, hxy⟩
  · intro ⟨⟨R, _, hc⟩, _⟩
    obtain ⟨N, hN⟩ := big R
    obtain ⟨r, hr, hm⟩ := hc ((N, G0.one) : Int × G0.Carrier) Γ0.one_mem
    have h0 : -r.1 + N = 0 := hm.2.1
    have := hN r hr
    omega

end OMA.mo_322351_proof

theorem OMA.solution : type_of% @OMA.S_mo_322351.main :=
  ⟨OMA.mo_322351_proof.part1, OMA.mo_322351_proof.part2, OMA.mo_322351_proof.part3,
    fun F G Q ψ α h1 h2 => OMA.mo_322351_proof.part4 F G Q ψ α h1 h2,
    OMA.mo_322351_proof.part5, OMA.mo_322351_proof.part6⟩

