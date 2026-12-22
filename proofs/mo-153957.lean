import OMAStatements.S_mo_153957
import Mathlib

open OMA.S_mo_153957

namespace D221M153

open OMA.S_mo_153957

/-! Counterexample to `Complete aInfData`: the two A-infinity functors `fF = 0` and
`gF` (with `gF₂(x, y) = x.1 * y.2`) from `A` (one object, `K²` in degree `0`) to `B`
(one object, `K` in degree `-1`) have no equalizer. An equalizer would have exactly
one object (test with the zero category), both lines `t ↦ (t, 0)` and `t ↦ (0, t)`
factor through it, and then `gF ∘ i` is nonzero on a word of length two while
`fF ∘ i = 0`. -/

section general

variable {O P Q : Type} {M : HomFamily O} {N : HomFamily P} {L : HomFamily Q}

theorem smz {α β : Type*} [AddMonoid β] (l : List α) :
    (l.map fun _ => (0 : β)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

def zeroTaylor (f : O → P) : Taylor M N f := fun _ => 0

theorem zlin (f : O → P) : Taylor.linear (zeroTaylor (M := M) (N := N) f) :=
  ⟨fun _ _ => rfl, fun _ _ _ _ c => ⟨(add_zero 0).symm, (smul_zero c).symm⟩⟩

def allP (R : ∀ {X Y : P}, N X Y → Prop) : {X Y : P} → Word N X Y → Prop
  | _, _, .nil _ => True
  | _, _, .cons x xs => R x ∧ allP R xs

theorem expand_allP {f : O → P} (F : Taylor M N f) (R : ∀ {X Y : P}, N X Y → Prop)
    (hF : ∀ {X Y : O} (u : Word M X Y), R (F u)) :
    ∀ (r : ℕ) {X Y : O} (w : Word M X Y), ∀ v ∈ w.expand F r, allP R v := by
  intro r
  induction r with
  | zero =>
    intro X Y w v hv
    cases w with
    | nil X =>
      simp only [Word.expand, List.mem_singleton] at hv
      subst hv
      exact True.intro
    | cons x xs =>
      simp [Word.expand] at hv
  | succ r ih =>
    intro X Y w v hv
    cases w with
    | nil X =>
      simp only [Word.expand, List.mem_singleton] at hv
      subst hv
      exact True.intro
    | cons x xs =>
      simp only [Word.expand] at hv
      obtain ⟨⟨Z, p, q⟩, -, hv'⟩ := List.mem_flatMap.1 hv
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.1 hv'
      exact And.intro (hF _) (ih q tail htail)

theorem convZ {f : O → P} {g : P → Q} (G : Taylor N L g) (F : Taylor M N f)
    (R : ∀ {X Y : P}, N X Y → Prop) (hF : ∀ {X Y : O} (u : Word M X Y), R (F u))
    (hG : ∀ {X Y : P} (v : Word N X Y), allP R v → G v = 0) {X Y : O} (w : Word M X Y) :
    Taylor.convolve G F w = 0 := by
  unfold Taylor.convolve
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  exact hG v (expand_allP F R hF _ w v hv)

theorem convZL {f : O → P} {g : P → Q} (G : Taylor N L g)
    (hG : ∀ {X Y : P} (v : Word N X Y), G v = 0) (F : Taylor M N f) {X Y : O}
    (w : Word M X Y) : Taylor.convolve G F w = 0 := by
  unfold Taylor.convolve
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  exact hG v

theorem convZR {f : O → P} {g : P → Q} (G : Taylor N L g) (hG1 : Taylor.linear G)
    (hG2 : Taylor.uncurved G) (F : Taylor M N f) (hF : ∀ {X Y : O} (u : Word M X Y), F u = 0)
    {X Y : O} (w : Word M X Y) : Taylor.convolve G F w = 0 := by
  refine convZ G F (fun z => z = 0) (fun u => hF u) ?_ w
  intro X' Y' v hv
  cases v with
  | nil => exact hG2 _
  | cons a r =>
    obtain ⟨ha, -⟩ := hv
    exact hG1.1 _ (Or.inl ha)

theorem insTermsZ (b : Taylor M M id) (hb : ∀ {X Y : O} (u : Word M X Y), b u = 0) :
    ∀ {X Y : O} (w : Word M X Y), ∀ v ∈ w.insertTerms b, v.hasZero
  | _, _, .nil _ => by
    intro v hv
    simp [Word.insertTerms] at hv
  | _, _, .cons x xs => by
    intro v hv
    simp only [Word.insertTerms, List.mem_append] at hv
    rcases hv with hv | hv
    · obtain ⟨⟨Z, p, q⟩, -, rfl⟩ := List.mem_map.1 hv
      exact Or.inl (hb _)
    · obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
      exact Or.inr (insTermsZ b hb xs v' hv')

theorem insZ {f : O → P} (F : Taylor M N f) (hF : Taylor.linear F) (b : Taylor M M id)
    (hb : ∀ {X Y : O} (u : Word M X Y), b u = 0) {X Y : O} (w : Word M X Y) :
    Taylor.insert F b w = 0 := by
  unfold Taylor.insert
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
  exact hF.1 v (insTermsZ b hb w v hv)

theorem insZL {f : O → P} (F : Taylor M N f) (hF : ∀ {X Y : O} (u : Word M X Y), F u = 0)
    (b : Taylor M M id) {X Y : O} (w : Word M X Y) : Taylor.insert F b w = 0 := by
  unfold Taylor.insert
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  exact hF v

theorem convS {f : O → P} {g : P → Q} (G : Taylor N L g) (F : Taylor M N f)
    {X Y : O} (t : M X Y) :
    Taylor.convolve G F (Word.cons t (Word.nil Y)) =
      G (Word.cons (F (Word.cons t (Word.nil Y))) (Word.nil (f Y))) := by
  show (([Word.cons (F (Word.cons t (Word.nil Y))) (Word.nil (f Y))]).map
    (fun v => G v)).sum = _
  simp

theorem convT {f : O → P} {g : P → Q} (G : Taylor N L g) (F : Taylor M N f)
    {X Y Z : O} (a : M X Y) (b : M Y Z) :
    Taylor.convolve G F (Word.cons a (Word.cons b (Word.nil Z))) =
      G (Word.cons (F (Word.cons a (Word.nil Y)))
          (Word.cons (F (Word.cons b (Word.nil Z))) (Word.nil (f Z)))) +
      G (Word.cons (F (Word.cons a (Word.cons b (Word.nil Z)))) (Word.nil (f Z))) := by
  show (([Word.cons (F (Word.cons a (Word.nil Y)))
          (Word.cons (F (Word.cons b (Word.nil Z))) (Word.nil (f Z))),
        Word.cons (F (Word.cons a (Word.cons b (Word.nil Z)))) (Word.nil (f Z))]).map
    (fun v => G v)).sum = _
  simp

end general

/-! Gradings concentrated in one degree. -/

def sgrade (Mo : ModuleCat.{0} K) (d0 : ℤ) : ℤ → Submodule K Mo :=
  fun d => if d = d0 then ⊤ else ⊥

theorem intS (Mo : ModuleCat.{0} K) (d0 : ℤ) :
    DirectSum.IsInternal (sgrade Mo d0) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    by_cases h : i = d0
    · subst h
      have hb : (⨆ (j : ℤ) (_ : j ≠ i), sgrade Mo i j) = ⊥ := by
        refine iSup₂_eq_bot.2 ?_
        intro j hj
        simp [sgrade, hj]
      rw [hb]
      exact disjoint_bot_right
    · have h0 : sgrade Mo d0 i = ⊥ := by simp [sgrade, h]
      rw [h0]
      exact disjoint_bot_left
  · apply eq_top_iff.2
    refine le_iSup_of_le d0 ?_
    simp [sgrade]

theorem memS {Mo : ModuleCat.{0} K} {d0 d : ℤ} {v : Mo} (h : v = 0 ∨ d = d0) :
    v ∈ sgrade Mo d0 d := by
  rcases h with h | h
  · rw [h]
    exact Submodule.zero_mem _
  · simp [sgrade, h]

theorem ofMemS {Mo : ModuleCat.{0} K} {d0 d : ℤ} {v : Mo} (h : v ∈ sgrade Mo d0 d) :
    v = 0 ∨ d = d0 := by
  by_cases hd : d = d0
  · exact Or.inr hd
  · left
    have h' : v ∈ (⊥ : Submodule K Mo) := by simpa [sgrade, hd] using h
    exact (Submodule.mem_bot K).1 h'

/-! The one-object categories with zero operations. -/

abbrev homOf (Mo : ModuleCat.{0} K) : HomFamily Unit := fun _ _ => Mo

theorem stash0 (Mo : ModuleCat.{0} K) {X Y : Unit} (w : Word (homOf Mo) X Y) :
    Taylor.insert (zeroTaylor (M := homOf Mo) (N := homOf Mo) id)
      (zeroTaylor (M := homOf Mo) (N := homOf Mo) id) w = 0 :=
  smz _

theorem zlin0 (Mo : ModuleCat.{0} K) :
    Taylor.linear (zeroTaylor (M := homOf Mo) (N := homOf Mo) id) :=
  zlin id

def mkCat (Mo : ModuleCat.{0} K) (d0 : ℤ) : AInfCat where
  Obj := Unit
  hom := homOf Mo
  grade := fun _ _ => sgrade Mo d0
  internal := fun _ _ => intS Mo d0
  m := zeroTaylor (M := homOf Mo) (N := homOf Mo) id
  linear := zlin0 Mo
  uncurved := fun _ => rfl
  degree := fun _ _ _ => Submodule.zero_mem _
  stasheff := fun w => stash0 Mo w

abbrev Mod2 : ModuleCat.{0} K := ModuleCat.of K (K × K)
abbrev Mod1 : ModuleCat.{0} K := ModuleCat.of K K
abbrev Mod0 : ModuleCat.{0} K := ModuleCat.of K PUnit

def Acat : AInfCat := mkCat Mod2 0
def Bcat : AInfCat := mkCat Mod1 (-1)
def Lcat : AInfCat := mkCat Mod1 0
def P0cat : AInfCat := mkCat Mod0 0

def toP {X Y : Unit} (x : Acat.hom X Y) : K × K := x

def toK {X Y : Unit} (x : Lcat.hom X Y) : K := x

/-! The functor `gF`. -/

def gfun : {X Y : Unit} → Word Acat.hom X Y → K
  | _, _, .nil _ => 0
  | _, _, .cons x xs =>
    match xs with
    | .nil _ => 0
    | .cons y ys =>
      match ys with
      | .nil _ => (toP x).1 * (toP y).2
      | .cons _ _ => 0

theorem gfun_hasZero {X Y : Unit} (w : Word Acat.hom X Y) (hw : w.hasZero) : gfun w = 0 := by
  cases w with
  | nil X => rfl
  | cons x xs =>
    cases xs with
    | nil Y => rfl
    | cons y ys =>
      cases ys with
      | nil Z =>
        show (toP x).1 * (toP y).2 = 0
        rcases hw with h | h | h
        · rw [h]
          exact zero_mul _
        · rw [h]
          exact mul_zero _
        · exact h.elim
      | cons z zs => rfl

theorem gfun_lin {A0 X Y B0 : Unit} (p : Word Acat.hom A0 X) (q : Word Acat.hom Y B0)
    (x y : Acat.hom X Y) (c : K) :
    gfun (p.append (.cons (x + y) q)) = gfun (p.append (.cons x q)) +
        gfun (p.append (.cons y q)) ∧
      gfun (p.append (.cons (c • x) q)) = c • gfun (p.append (.cons x q)) := by
  cases p with
  | nil =>
    cases q with
    | nil => exact ⟨(add_zero (0 : K)).symm, (smul_zero c).symm⟩
    | cons b q' =>
      cases q' with
      | nil =>
        constructor
        · show ((toP x).1 + (toP y).1) * (toP b).2 =
            (toP x).1 * (toP b).2 + (toP y).1 * (toP b).2
          exact add_mul _ _ _
        · show (c * (toP x).1) * (toP b).2 = c * ((toP x).1 * (toP b).2)
          exact mul_assoc _ _ _
      | cons b' q'' => exact ⟨(add_zero (0 : K)).symm, (smul_zero c).symm⟩
  | cons a p' =>
    cases p' with
    | nil =>
      cases q with
      | nil =>
        constructor
        · show (toP a).1 * ((toP x).2 + (toP y).2) =
            (toP a).1 * (toP x).2 + (toP a).1 * (toP y).2
          exact mul_add _ _ _
        · show (toP a).1 * (c * (toP x).2) = c * ((toP a).1 * (toP x).2)
          exact mul_left_comm _ _ _
      | cons b q' => exact ⟨(add_zero (0 : K)).symm, (smul_zero c).symm⟩
    | cons a' p'' =>
      cases p'' with
      | nil => exact ⟨(add_zero (0 : K)).symm, (smul_zero c).symm⟩
      | cons a'' p''' => exact ⟨(add_zero (0 : K)).symm, (smul_zero c).symm⟩

def gT : Taylor Acat.hom Bcat.hom (fun _ => ()) := fun w => gfun w

def zT : Taylor Acat.hom Bcat.hom (fun _ => ()) := fun _ => 0

theorem zT_lin : Taylor.linear zT := zlin _

theorem gfun_linear : Taylor.linear gT :=
  ⟨fun w hw => gfun_hasZero w hw, fun p q x y c => gfun_lin p q x y c⟩

theorem gfun_degree {X Y : Unit} (w : Word Acat.hom X Y) (d : ℤ)
    (hw : w.Graded Acat.grade d) :
    gfun w ∈ Bcat.grade () () (d + 1 - (w.length : ℤ)) := by
  apply memS
  cases hw with
  | nil X => exact Or.inl rfl
  | cons hx hs =>
    cases hs with
    | nil Y => exact Or.inl rfl
    | cons hy hs2 =>
      cases hs2 with
      | nil Z =>
        rcases ofMemS hx with hx0 | hd1
        · left
          show (toP _).1 * (toP _).2 = 0
          rw [hx0]
          exact zero_mul _
        · rcases ofMemS hy with hy0 | hd2
          · left
            show (toP _).1 * (toP _).2 = 0
            rw [hy0]
            exact mul_zero _
          · right
            simp [Word.length, hd1, hd2]
      | cons hz hs3 => exact Or.inl rfl

theorem fF_comm {X Y : Unit} (w : Word Acat.hom X Y) :
    Taylor.convolve Bcat.m zT w = Taylor.insert zT Acat.m w :=
  (convZL Bcat.m (fun _ => rfl) zT w).trans (insZL zT (fun _ => rfl) Acat.m w).symm

theorem gF_comm {X Y : Unit} (w : Word Acat.hom X Y) :
    Taylor.convolve Bcat.m gT w = Taylor.insert gT Acat.m w :=
  (convZL Bcat.m (fun _ => rfl) gT w).trans (insZ gT gfun_linear Acat.m (fun _ => rfl) w).symm

def fF : AInfFunctor Acat Bcat where
  obj := fun _ => ()
  map := zT
  linear := zT_lin
  uncurved := fun _ => rfl
  degree := fun _ _ _ => Submodule.zero_mem _
  commutes := fun w => fF_comm w

def gF : AInfFunctor Acat Bcat where
  obj := fun _ => ()
  map := gT
  linear := gfun_linear
  uncurved := fun _ => rfl
  degree := fun w d hw => gfun_degree w d hw
  commutes := fun w => gF_comm w

/-! The two lines `t ↦ (t, 0)` and `t ↦ (0, t)`. -/

def e1fun : {X Y : Unit} → Word Lcat.hom X Y → K × K
  | _, _, .nil _ => 0
  | _, _, .cons t xs =>
    match xs with
    | .nil _ => (toK t, 0)
    | .cons _ _ => 0

def e2fun : {X Y : Unit} → Word Lcat.hom X Y → K × K
  | _, _, .nil _ => 0
  | _, _, .cons t xs =>
    match xs with
    | .nil _ => (0, toK t)
    | .cons _ _ => 0

def e1T : Taylor Lcat.hom Acat.hom (fun _ => ()) := fun w => e1fun w

def e2T : Taylor Lcat.hom Acat.hom (fun _ => ()) := fun w => e2fun w

theorem e1_linear : Taylor.linear e1T := by
  refine ⟨?_, ?_⟩
  · intro X Y w hw
    cases w with
    | nil X => rfl
    | cons t xs =>
      cases xs with
      | nil Y =>
        show ((toK t, 0) : K × K) = 0
        rcases hw with h | h
        · rw [h]
          rfl
        · exact h.elim
      | cons _ _ => rfl
  · intro A0 X Y B0 p q x y c
    cases p with
    | nil =>
      cases q with
      | nil =>
        constructor
        · show ((toK x + toK y, 0) : K × K) = (toK x, 0) + (toK y, 0)
          exact Prod.ext rfl (add_zero (0 : K)).symm
        · show ((c * toK x, 0) : K × K) = c • ((toK x, 0) : K × K)
          exact Prod.ext rfl (smul_zero c).symm
      | cons _ _ => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩
    | cons a p' =>
      cases p' with
      | nil => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩
      | cons _ _ => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩

theorem e2_linear : Taylor.linear e2T := by
  refine ⟨?_, ?_⟩
  · intro X Y w hw
    cases w with
    | nil X => rfl
    | cons t xs =>
      cases xs with
      | nil Y =>
        show ((0, toK t) : K × K) = 0
        rcases hw with h | h
        · rw [h]
          rfl
        · exact h.elim
      | cons _ _ => rfl
  · intro A0 X Y B0 p q x y c
    cases p with
    | nil =>
      cases q with
      | nil =>
        constructor
        · show ((0, toK x + toK y) : K × K) = (0, toK x) + (0, toK y)
          exact Prod.ext (add_zero (0 : K)).symm rfl
        · show ((0, c * toK x) : K × K) = c • ((0, toK x) : K × K)
          exact Prod.ext (smul_zero c).symm rfl
      | cons _ _ => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩
    | cons a p' =>
      cases p' with
      | nil => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩
      | cons _ _ => exact ⟨(add_zero (0 : K × K)).symm, (smul_zero c : c • (0 : K × K) = 0).symm⟩

theorem e1_degree {X Y : Unit} (w : Word Lcat.hom X Y) (d : ℤ) (hw : w.Graded Lcat.grade d) :
    e1fun w ∈ Acat.grade () () (d + 1 - (w.length : ℤ)) := by
  apply memS
  cases hw with
  | nil X => exact Or.inl rfl
  | cons hx hs =>
    cases hs with
    | nil Y =>
      rcases ofMemS hx with hx0 | hd1
      · left
        show ((toK _, 0) : K × K) = 0
        rw [hx0]
        rfl
      · right
        simp [Word.length, hd1]
    | cons hy hs2 => exact Or.inl rfl

theorem e2_degree {X Y : Unit} (w : Word Lcat.hom X Y) (d : ℤ) (hw : w.Graded Lcat.grade d) :
    e2fun w ∈ Acat.grade () () (d + 1 - (w.length : ℤ)) := by
  apply memS
  cases hw with
  | nil X => exact Or.inl rfl
  | cons hx hs =>
    cases hs with
    | nil Y =>
      rcases ofMemS hx with hx0 | hd1
      · left
        show ((0, toK _) : K × K) = 0
        rw [hx0]
        rfl
      · right
        simp [Word.length, hd1]
    | cons hy hs2 => exact Or.inl rfl

theorem e1_comm {X Y : Unit} (w : Word Lcat.hom X Y) :
    Taylor.convolve Acat.m e1T w = Taylor.insert e1T Lcat.m w :=
  (convZL Acat.m (fun _ => rfl) e1T w).trans (insZ e1T e1_linear Lcat.m (fun _ => rfl) w).symm

theorem e2_comm {X Y : Unit} (w : Word Lcat.hom X Y) :
    Taylor.convolve Acat.m e2T w = Taylor.insert e2T Lcat.m w :=
  (convZL Acat.m (fun _ => rfl) e2T w).trans (insZ e2T e2_linear Lcat.m (fun _ => rfl) w).symm

def e1 : AInfFunctor Lcat Acat where
  obj := fun _ => ()
  map := e1T
  linear := e1_linear
  uncurved := fun _ => rfl
  degree := fun w d hw => e1_degree w d hw
  commutes := fun w => e1_comm w

def e2 : AInfFunctor Lcat Acat where
  obj := fun _ => ()
  map := e2T
  linear := e2_linear
  uncurved := fun _ => rfl
  degree := fun w d hw => e2_degree w d hw
  commutes := fun w => e2_comm w

/-! Zero functors out of the zero category. -/

def jT : Taylor P0cat.hom Acat.hom (fun _ => ()) := fun _ => 0

theorem jT_lin : Taylor.linear jT := zlin _

theorem jpt_comm {X Y : Unit} (w : Word P0cat.hom X Y) :
    Taylor.convolve Acat.m jT w = Taylor.insert jT P0cat.m w :=
  (convZL Acat.m (fun _ => rfl) jT w).trans (insZL jT (fun _ => rfl) P0cat.m w).symm

def jpt : AInfFunctor P0cat Acat where
  obj := fun _ => ()
  map := jT
  linear := jT_lin
  uncurved := fun _ => rfl
  degree := fun _ _ _ => Submodule.zero_mem _
  commutes := fun w => jpt_comm w

def kT (E : AInfCat) (x : E.Obj) : Taylor P0cat.hom E.hom (fun _ => x) := fun _ => 0

theorem kT_lin (E : AInfCat) (x : E.Obj) : Taylor.linear (kT E x) := zlin _

theorem kk_comm (E : AInfCat) (x : E.Obj) {X Y : Unit} (w : Word P0cat.hom X Y) :
    Taylor.convolve E.m (kT E x) w = Taylor.insert (kT E x) P0cat.m w :=
  (convZR E.m E.linear E.uncurved (kT E x) (fun _ => rfl) w).trans
    (insZL (kT E x) (fun _ => rfl) P0cat.m w).symm

def kkOf (E : AInfCat) (x : E.Obj) : AInfFunctor P0cat E where
  obj := fun _ => x
  map := kT E x
  linear := kT_lin E x
  uncurved := fun _ => rfl
  degree := fun _ _ _ => Submodule.zero_mem _
  commutes := fun w => kk_comm E x w

/-! Equalities of Taylor data. -/

theorem tdEq {S T : AInfCat} {o : S.Obj → T.Obj} {m1 m2 : Taylor S.hom T.hom o}
    (h : ∀ {X Y : S.Obj} (w : Word S.hom X Y), m1 w = m2 w) :
    (TaylorData.mk o m1 : TaylorData S T) = TaylorData.mk o m2 := by
  have e : (@m1) = (@m2) := by
    funext X Y w
    exact h w
  subst e
  rfl

theorem g_e1 {X Y : Unit} (w : Word Lcat.hom X Y) :
    Taylor.convolve gF.map e1.map w = 0 := by
  refine convZ gF.map e1.map (fun z => (toP z).2 = 0) ?_ ?_ w
  · intro X' Y' u
    cases u with
    | nil _ => rfl
    | cons t r =>
      cases r with
      | nil _ => rfl
      | cons _ _ => rfl
  · intro X' Y' v hv
    cases v with
    | nil _ => rfl
    | cons a r =>
      cases r with
      | nil _ => rfl
      | cons b r' =>
        cases r' with
        | nil _ =>
          obtain ⟨-, hb, -⟩ := hv
          have hb' : (toP b).2 = 0 := hb
          show (toP a).1 * (toP b).2 = 0
          rw [hb']
          exact mul_zero _
        | cons _ _ => rfl

theorem g_e2 {X Y : Unit} (w : Word Lcat.hom X Y) :
    Taylor.convolve gF.map e2.map w = 0 := by
  refine convZ gF.map e2.map (fun z => (toP z).1 = 0) ?_ ?_ w
  · intro X' Y' u
    cases u with
    | nil _ => rfl
    | cons t r =>
      cases r with
      | nil _ => rfl
      | cons _ _ => rfl
  · intro X' Y' v hv
    cases v with
    | nil _ => rfl
    | cons a r =>
      cases r with
      | nil _ => rfl
      | cons b r' =>
        cases r' with
        | nil _ =>
          obtain ⟨ha, -, -⟩ := hv
          have ha' : (toP a).1 = 0 := ha
          show (toP a).1 * (toP b).2 = 0
          rw [ha']
          exact zero_mul _
        | cons _ _ => rfl

theorem same_e1 : aInfData.SameComp fF e1 gF e1 :=
  tdEq (fun w => (convZL fF.map (fun _ => rfl) e1.map w).trans (g_e1 w).symm)

theorem same_e2 : aInfData.SameComp fF e2 gF e2 :=
  tdEq (fun w => (convZL fF.map (fun _ => rfl) e2.map w).trans (g_e2 w).symm)

theorem same_jpt : aInfData.SameComp fF jpt gF jpt :=
  tdEq (fun w => (convZL fF.map (fun _ => rfl) jpt.map w).trans
    (convZR gF.map gfun_linear (fun _ => rfl) jpt.map (fun _ => rfl) w).symm)

theorem comp_kk (E : AInfCat) (i : AInfFunctor E Acat) (x : E.Obj) :
    aInfData.Comp i (kkOf E x) jpt :=
  tdEq (fun w => convZR i.map i.linear i.uncurved (kkOf E x).map (fun _ => rfl) w)

def w1 : Word Lcat.hom () () := Word.cons (X := ()) (Y := ()) (Z := ()) (1 : K) (Word.nil ())

theorem final_contra (E : AInfCat) (i : AInfFunctor E Acat)
    (hfg : ∀ {X Y : E.Obj} (w : Word E.hom X Y),
      Taylor.convolve fF.map i.map w = Taylor.convolve gF.map i.map w)
    (x : E.Obj) (u1 u2 : E.hom x x)
    (h1 : toP (i.map (Word.cons u1 (Word.nil x))) = ((1 : K), (0 : K)))
    (h2 : toP (i.map (Word.cons u2 (Word.nil x))) = ((0 : K), (1 : K))) : False := by
  have hw0 : Taylor.convolve fF.map i.map (Word.cons u1 (Word.cons u2 (Word.nil x))) = 0 :=
    convZL fF.map (fun _ => rfl) i.map _
  have key : Taylor.convolve gF.map i.map (Word.cons u1 (Word.cons u2 (Word.nil x))) =
      (1 : K) := by
    rw [convT]
    show (toP (i.map (Word.cons u1 (Word.nil x)))).1 *
      (toP (i.map (Word.cons u2 (Word.nil x)))).2 + 0 = 1
    rw [h1, h2]
    simp
  have h01 : (0 : K) = 1 := hw0.symm.trans ((hfg _).trans key)
  exact absurd h01 (by decide)

theorem final_contra' (E : AInfCat) (i : AInfFunctor E Acat)
    (hfg : ∀ {X Y : E.Obj} (w : Word E.hom X Y),
      Taylor.convolve fF.map i.map w = Taylor.convolve gF.map i.map w)
    (x1 x2 : E.Obj) (hx : x1 = x2) (u1 : E.hom x1 x1) (u2 : E.hom x2 x2)
    (h1 : toP (i.map (Word.cons u1 (Word.nil x1))) = ((1 : K), (0 : K)))
    (h2 : toP (i.map (Word.cons u2 (Word.nil x2))) = ((0 : K), (1 : K))) : False := by
  subst hx
  exact final_contra E i hfg x1 u1 u2 h1 h2

theorem no_equalizer : ¬ HasEqualizer aInfData fF gF := by
  rintro ⟨(E : AInfCat), (i : AInfFunctor E Acat), hfg, huniv⟩
  have hfg' : ∀ {X Y : E.Obj} (w : Word E.hom X Y),
      Taylor.convolve fF.map i.map w = Taylor.convolve gF.map i.map w := by
    intro X Y w
    exact congrArg (fun T : TaylorData E Bcat => (T.map w : K)) hfg
  obtain ⟨(k1 : AInfFunctor Lcat E), hk1, -⟩ := huniv Lcat e1 same_e1
  obtain ⟨(k2 : AInfFunctor Lcat E), hk2, -⟩ := huniv Lcat e2 same_e2
  obtain ⟨kk, -, huniq⟩ := huniv P0cat jpt same_jpt
  have ha := huniq (kkOf E (k1.obj ())) (comp_kk E i _)
  have hb := huniq (kkOf E (k2.obj ())) (comp_kk E i _)
  have hx : k1.obj () = k2.obj () := by
    have := congrArg (fun k : AInfFunctor P0cat E => k.obj ()) (ha.trans hb.symm)
    exact this
  have h1 : toP (i.map (Word.cons (k1.map w1) (Word.nil (k1.obj ())))) =
      ((1 : K), (0 : K)) :=
    (congrArg toP (convS i.map k1.map (1 : K) (X := ()) (Y := ()))).symm.trans
      (congrArg (fun T : TaylorData Lcat Acat => toP (T.map w1)) hk1)
  have h2 : toP (i.map (Word.cons (k2.map w1) (Word.nil (k2.obj ())))) =
      ((0 : K), (1 : K)) :=
    (congrArg toP (convS i.map k2.map (1 : K) (X := ()) (Y := ()))).symm.trans
      (congrArg (fun T : TaylorData Lcat Acat => toP (T.map w1)) hk2)
  exact final_contra' E i hfg' _ _ hx _ _ h1 h2

end D221M153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_153957.main) := by
  intro h
  exact D221M153.no_equalizer (h.2.2.1.2 D221M153.fF D221M153.gF)
