import OMAStatements.S_mo_315734

/-! Own proof of mo-315734 (lane D102). Multiplicativity: `allF2 n` lists every vector exactly
once, so `allF2 (n1 + n2)` is a permutation of the list of all `jn a b`; since
`i^(q1 + q2) = i^q1 i^q2`, the Gauss sum factors. The concrete Gauss sums, Wu vectors,
`Z/4`, `Z/8` statements are finite checks; the Klein-bottle lift uses `b = 1`. -/

namespace OMA.S_mo_315734.Proof

theorem g_ext {x y : GaussianInt} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

theorem mem_allF2 : ∀ (n : Nat) (x : Fin n → Bool), x ∈ allF2 n
  | 0, x => by
    have : x = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [this]
    exact List.mem_cons_self
  | n + 1, x => by
    simp only [allF2, List.mem_append, List.mem_map]
    have e : (fun i : Fin (n + 1) => (Fin.cases (x 0) (fun j => x j.succ) i : Bool)) = x := by
      funext i
      cases i using Fin.cases <;> simp
    cases h0 : x 0
    · left
      refine ⟨fun j => x j.succ, mem_allF2 n _, ?_⟩
      rw [← h0]; exact e
    · right
      refine ⟨fun j => x j.succ, mem_allF2 n _, ?_⟩
      rw [← h0]; exact e

theorem nodup_allF2 : ∀ n : Nat, (allF2 n).Nodup
  | 0 => by simp [allF2]
  | n + 1 => by
    simp only [allF2]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab e => hab (funext fun j => by
        have := congrFun e j.succ; simpa using this)) (nodup_allF2 n)
    · exact List.Pairwise.map _ (fun a b hab e => hab (funext fun j => by
        have := congrFun e j.succ; simpa using this)) (nodup_allF2 n)
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨u, _, rfl⟩ := ha
      obtain ⟨w, _, rfl⟩ := hb
      have := congrFun e 0
      simp at this

def jn {n1 n2 : Nat} (a : Fin n1 → Bool) (b : Fin n2 → Bool) : Fin (n1 + n2) → Bool :=
  fun i => if h : i.val < n1 then a ⟨i.val, h⟩ else b ⟨i.val - n1, by omega⟩

theorem projLeft_join {n1 n2 : Nat} (a : Fin n1 → Bool) (b : Fin n2 → Bool) :
    projLeft (jn a b) = a := by
  funext i
  simp [projLeft, jn, i.isLt]

theorem projRight_join {n1 n2 : Nat} (a : Fin n1 → Bool) (b : Fin n2 → Bool) :
    projRight (jn a b) = b := by
  funext j
  simp only [projRight, jn]
  rw [dif_neg (by omega)]
  exact congrArg b (Fin.ext (by simp))

theorem join_proj {n1 n2 : Nat} (x : Fin (n1 + n2) → Bool) :
    jn (projLeft x) (projRight x) = x := by
  funext i
  simp only [jn, projLeft, projRight]
  split
  · rfl
  · exact congrArg x (Fin.ext (by simp only; omega))

theorem perm_join (n1 n2 : Nat) :
    ((allF2 n1).flatMap (fun a => (allF2 n2).map (fun b => jn a b))).Perm (allF2 (n1 + n2)) := by
  apply (List.perm_ext_iff_of_nodup ?_ (nodup_allF2 _)).mpr
  · intro x
    simp only [List.mem_flatMap, List.mem_map]
    refine ⟨fun _ => mem_allF2 _ x, fun _ => ?_⟩
    exact ⟨projLeft x, mem_allF2 _ _, projRight x, mem_allF2 _ _, join_proj x⟩
  · unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · exact List.Pairwise.map _ (fun b b' hb e => hb (by
        have := congrArg projRight e; rw [projRight_join, projRight_join] at this; exact this))
        (nodup_allF2 n2)
    · refine List.Pairwise.imp (fun {a a'} ha => ?_) (nodup_allF2 n1)
      intro x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨b, _, rfl⟩ := hx
      obtain ⟨b', _, rfl⟩ := hy
      apply ha
      have := congrArg projLeft e
      rw [projLeft_join, projLeft_join] at this
      exact this

theorem gsum_perm {l1 l2 : List GaussianInt} (p : l1.Perm l2) : gsum l1 = gsum l2 := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [gsum, ih]
  | swap x y l =>
    simp only [gsum, gadd]
    apply g_ext <;> simp only <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem gsum_append (l1 l2 : List GaussianInt) : gsum (l1 ++ l2) = gadd (gsum l1) (gsum l2) := by
  induction l1 with
  | nil => apply g_ext <;> simp [gsum, gadd, gzero]
  | cons x l ih =>
    simp only [List.cons_append, gsum, ih, gadd]
    apply g_ext <;> simp only <;> omega

theorem gsum_flatMap {α : Type} (l : List α) (g : α → List GaussianInt) :
    gsum (l.flatMap g) = gsum (l.map (fun a => gsum (g a))) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, gsum_append, ih, List.map_cons, gsum]

theorem gsum_mul_left {α : Type} (l : List α) (c : GaussianInt) (g : α → GaussianInt) :
    gsum (l.map (fun b => gmul c (g b))) = gmul c (gsum (l.map g)) := by
  induction l with
  | nil => apply g_ext <;> simp [gsum, gmul, gzero]
  | cons a l ih =>
    simp only [List.map_cons, gsum, ih]
    apply g_ext <;> simp only [gadd, gmul] <;> grind

theorem gsum_mul_right {α : Type} (l : List α) (c : GaussianInt) (g : α → GaussianInt) :
    gsum (l.map (fun a => gmul (g a) c)) = gmul (gsum (l.map g)) c := by
  induction l with
  | nil => apply g_ext <;> simp [gsum, gmul, gzero]
  | cons a l ih =>
    simp only [List.map_cons, gsum, ih]
    apply g_ext <;> simp only [gadd, gmul] <;> grind

theorem powI_add : ∀ a b : Fin 4, powI (z4Add a b) = gmul (powI a) (powI b) := by decide

theorem gauss_mul {n1 n2 : Nat} (Q1 : PinMinusQuadForm n1) (Q2 : PinMinusQuadForm n2) :
    gaussSum (quadDirectSum Q1 Q2) = gmul (gaussSum Q1) (gaussSum Q2) := by
  have h0 : gaussSum (quadDirectSum Q1 Q2) =
      gsum ((allF2 (n1 + n2)).map (fun x => gmul (powI (Q1.q (projLeft x))) (powI (Q2.q (projRight x))))) := by
    unfold gaussSum quadDirectSum
    simp only [powI_add]
  rw [h0, ← gsum_perm ((perm_join n1 n2).map _), List.map_flatMap, gsum_flatMap]
  simp only [List.map_map, Function.comp_def, projLeft_join, projRight_join]
  have inner : ∀ a, gsum (List.map (fun x => gmul (powI (Q1.q a)) (powI (Q2.q x))) (allF2 n2)) =
      gmul (powI (Q1.q a)) (gaussSum Q2) := fun a => gsum_mul_left _ _ (fun x => powI (Q2.q x))
  simp only [inner]
  exact gsum_mul_right (allF2 n1) (gaussSum Q2) (fun a => powI (Q1.q a))

theorem fin1_cases (P : (Fin 1 → Bool) → Prop) (h : ∀ a : Bool, P (fun _ => a)) : ∀ x, P x := by
  intro x
  have : x = fun _ => x 0 := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
  rw [this]
  exact h _

theorem fin2_cases (P : (Fin 2 → Bool) → Prop)
    (h : ∀ a b : Bool, P (fun i => if i.val = 0 then a else b)) : ∀ x, P x := by
  intro x
  have : x = fun i => if i.val = 0 then x 0 else x 1 := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [this]
  exact h _ _

theorem part1 :
    (∀ {n1 n2 : Nat} (Q1 : PinMinusQuadForm n1) (Q2 : PinMinusQuadForm n2),
        gaussSum (quadDirectSum Q1 Q2) = gmul (gaussSum Q1) (gaussSum Q2)) ∧
      gaussSum rp2Plus = ⟨1, 1⟩ ∧
      gaussSum rp2Minus = ⟨1, -1⟩ ∧
      gaussSum kleinPlus = ⟨0, 2⟩ ∧
      gaussSum torusArf1 = ⟨-2, 0⟩ ∧
      gpow (gaussSum rp2Plus) 8 = ⟨16, 0⟩ ∧
      (∃ w, IsWuVector rp2Plus w ∧ rp2Plus.B w w = true) ∧
      (∃ w, IsWuVector kleinPlus w ∧ kleinPlus.B w w = false) ∧
      (∃ w, IsWuVector torusArf1 w ∧ (∀ i, w i = false) ∧ torusArf1.B w w = false) := by
  refine ⟨fun Q1 Q2 => gauss_mul Q1 Q2, by decide, by decide, by decide, by decide, by decide,
    ⟨fun _ => true, ?_, by decide⟩, ⟨fun _ => true, ?_, by decide⟩,
    ⟨fun _ => false, ?_, fun _ => rfl, by decide⟩⟩
  · unfold IsWuVector
    apply fin1_cases
    intro a; cases a <;> decide
  · unfold IsWuVector
    apply fin2_cases
    intro a b; cases a <;> cases b <;> decide
  · unfold IsWuVector
    apply fin2_cases
    intro a b; cases a <;> cases b <;> decide

theorem z2_one {G : Type} (gG : GroupData G) (pi : SurjGroupHom gG z2Group) :
    pi.toFun gG.one = ⟨0, by decide⟩ := by
  have h := pi.map_mul gG.one gG.one
  rw [gG.one_mul] at h
  apply Fin.ext
  have h2 : (pi.toFun gG.one).val = ((pi.toFun gG.one).val + (pi.toFun gG.one).val) % 2 :=
    congrArg Fin.val h
  have h3 := (pi.toFun gG.one).isLt
  show (pi.toFun gG.one).val = 0
  omega

theorem part3a : ∀ (G : Type) (gG : GroupData G) (pi : SurjGroupHom gG z2Group),
        ∃ a b : G,
          gG.mul (gG.mul a b) (gG.inv a) = gG.inv b ∧
          pi.toFun a = ⟨1, by decide⟩ ∧ pi.toFun b = ⟨0, by decide⟩ := by
  intro G gG pi
  obtain ⟨a, ha⟩ := pi.surjective ⟨1, by decide⟩
  refine ⟨a, gG.one, ?_, ha, z2_one gG pi⟩
  have hi : gG.inv gG.one = gG.one := by
    have := gG.mul_right_inv gG.one
    rw [gG.one_mul] at this
    exact this
  rw [gG.mul_one, gG.mul_right_inv, hi]

end OMA.S_mo_315734.Proof

open OMA.S_mo_315734 OMA.S_mo_315734.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_315734.main := by
  refine ⟨part1, ⟨by decide, ⟨1, 0, by decide⟩, by unfold abkCharTrivialOn; decide⟩,
    ⟨part3a, ?_, by unfold abkCharTrivialOn; decide, by unfold abkCharTrivialOn; decide⟩,
    by unfold abkCharTrivialOn; decide⟩
  intro H h2 hev k
  unfold abkCharTrivialOn
  constructor
  · intro h
    have := h _ h2
    simp only at this
    omega
  · intro hk m hm
    have := Nat.mul_dvd_mul hk (hev m hm)
    exact this
