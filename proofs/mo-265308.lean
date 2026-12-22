import OMAStatements.S_mo_265308

namespace OMA.S_mo_265308

/-! ## D207 proof, Part 1: normal forms -/

theorem d207_normList_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    normList S (c :: cs) = normChild S c ++ normList S cs := by
  rw [normList]

theorem d207_normList_append {L : Type} (S : EdgeScale L) :
    ∀ a b : List (Child L), normList S (a ++ b) = normList S a ++ normList S b := by
  intro a b
  induction a with
  | nil => rw [List.nil_append, normList, List.nil_append]
  | cons c cs ih => rw [List.cons_append, d207_normList_cons, d207_normList_cons, ih, List.append_assoc]

theorem d207_normList_single {L : Type} (S : EdgeScale L) (c : Child L) :
    normList S [c] = normChild S c := by
  rw [d207_normList_cons, normList, List.append_nil]

/-- `normChild` of an edge only depends on the normal form of the children. -/
def d207_ne {L : Type} (S : EdgeScale L) (t : L) : List (Child L) → List (Child L)
  | [] => []
  | [d] =>
    match d with
    | .leaf => [.leaf]
    | .edge t₂ es => [.edge (S.max t t₂) es]
  | d₁ :: d₂ :: ds₂ =>
    match S.decEq t S.zero with
    | isTrue _ => d₁ :: d₂ :: ds₂
    | isFalse _ => [.edge t (d₁ :: d₂ :: ds₂)]

theorem d207_normChild_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    normChild S (.edge t ds) = d207_ne S t (normList S ds) := by
  rw [normChild]
  generalize normList S ds = l
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · rfl
  · cases d <;> rfl
  · rfl

/-- `normalize` of a node only depends on the normal form of the children. -/
def d207_nn {L : Type} : List (Child L) → PTree L
  | [] => .node []
  | [c] =>
    match c with
    | .leaf => .leaf
    | .edge _ ds => .node ds
  | c₁ :: c₂ :: cs₂ => .node (c₁ :: c₂ :: cs₂)

theorem d207_normalize_node {L : Type} (S : EdgeScale L) (cs : List (Child L)) :
    normalize S (.node cs) = d207_nn (normList S cs) := by
  rw [normalize]
  generalize normList S cs = l
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · rfl
  · cases d <;> rfl
  · rfl

theorem d207_ne_zero {L : Type} (S : EdgeScale L) (l : List (Child L)) : d207_ne S S.zero l = l := by
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · rfl
  · cases d with
    | leaf => rfl
    | edge t₂ es => show [Child.edge (S.max S.zero t₂) es] = _; rw [S.max_zero_left]
  · simp only [d207_ne]
    split
    · rfl
    · rename_i h _; exact absurd rfl h

theorem d207_ne_ne {L : Type} (S : EdgeScale L) (t₁ t₂ : L) (l : List (Child L)) :
    d207_ne S t₁ (d207_ne S t₂ l) = d207_ne S (S.max t₁ t₂) l := by
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · rfl
  · cases d with
    | leaf => rfl
    | edge t₃ es => show [Child.edge (S.max t₁ (S.max t₂ t₃)) es] = [Child.edge (S.max (S.max t₁ t₂) t₃) es]; rw [S.max_assoc]
  · by_cases e2 : t₂ = S.zero
    · subst e2
      rw [S.max_zero_right]
      have : d207_ne S S.zero (d :: d₂ :: ds₂) = d :: d₂ :: ds₂ := d207_ne_zero S _
      rw [this]
    · have h1 : d207_ne S t₂ (d :: d₂ :: ds₂) = [Child.edge t₂ (d :: d₂ :: ds₂)] := by
        simp only [d207_ne]
        split
        · rename_i h _; exact absurd h e2
        · rfl
      have h2 : d207_ne S (S.max t₁ t₂) (d :: d₂ :: ds₂) = [Child.edge (S.max t₁ t₂) (d :: d₂ :: ds₂)] := by
        simp only [d207_ne]
        split
        · rename_i h _; exact absurd (S.max_eq_zero _ _ h).2 e2
        · rfl
      rw [h1, h2]
      rfl

theorem d207_rel_norm {L : Type} (S : EdgeScale L) (p : Bool) {a b : List (Child L)}
    (h : ListRel S p a b) : normList S a = normList S b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [d207_normList_append, d207_normList_append, ih1, ih2]
  | edge_congr t _ ih => rw [d207_normList_single, d207_normList_single, d207_normChild_edge,
      d207_normChild_edge, ih]
  | contract_zero ds => rw [d207_normList_single, d207_normChild_edge, d207_ne_zero]
  | elim_unary_leaf t =>
    rw [d207_normList_single, d207_normChild_edge, d207_normList_single]
    rfl
  | elim_unary_edge t₁ t₂ ds =>
    rw [d207_normList_single, d207_normChild_edge, d207_normList_single, d207_normChild_edge,
      d207_normList_single, d207_normChild_edge, d207_ne_ne]
  | prune_stump t _ =>
    rw [d207_normList_single, d207_normChild_edge]
    rfl

theorem d207_tree_norm {L : Type} (S : EdgeScale L) (p : Bool) {T₁ T₂ : PTree L}
    (h : TreeRel S p T₁ T₂) : normalize S T₁ = normalize S T₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr hl => rw [d207_normalize_node, d207_normalize_node, d207_rel_norm S p hl]
  | elim_root_leaf => rw [d207_normalize_node, d207_normList_single]; rfl
  | elim_root_edge t ds =>
    rw [d207_normalize_node, d207_normList_single, d207_normChild_edge, d207_normalize_node]
    generalize normList S ds = l
    rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
    · rfl
    · cases d <;> rfl
    · simp only [d207_ne]
      split <;> rfl

theorem d207_rel_ne {L : Type} (S : EdgeScale L) (t : L) (l : List (Child L)) :
    ListRel S true [.edge t l] (d207_ne S t l) := by
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · exact ListRel.prune_stump t rfl
  · cases d with
    | leaf => exact ListRel.elim_unary_leaf t
    | edge t₂ es => exact ListRel.elim_unary_edge t t₂ es
  · by_cases e : t = S.zero
    · subst e
      rw [d207_ne_zero]
      exact ListRel.contract_zero _
    · have h1 : d207_ne S t (d :: d₂ :: ds₂) = [Child.edge t (d :: d₂ :: ds₂)] := by
        simp only [d207_ne]
        split
        · rename_i h _; exact absurd h e
        · rfl
      rw [h1]
      exact ListRel.refl _

mutual
theorem d207_relChild {L : Type} (S : EdgeScale L) : ∀ c : Child L, ListRel S true [c] (normChild S c)
  | .leaf => ListRel.refl _
  | .edge t ds => by
    rw [d207_normChild_edge]
    exact ListRel.trans (ListRel.edge_congr t (d207_relList S ds)) (d207_rel_ne S t _)
theorem d207_relList {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L), ListRel S true cs (normList S cs)
  | [] => ListRel.refl _
  | c :: cs => by
    rw [d207_normList_cons]
    exact ListRel.append (pre₁ := [c]) (d207_relChild S c) (d207_relList S cs)
end

theorem d207_tree_rel_norm {L : Type} (S : EdgeScale L) (T : PTree L) : TreeRel S true T (normalize S T) := by
  cases T with
  | leaf => exact TreeRel.refl _
  | node cs =>
    rw [d207_normalize_node]
    refine TreeRel.trans (TreeRel.node_congr (d207_relList S cs)) ?_
    generalize normList S cs = l
    rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
    · exact TreeRel.refl _
    · cases d with
      | leaf => exact TreeRel.elim_root_leaf
      | edge t es => exact TreeRel.elim_root_edge t es
    · exact TreeRel.refl _

theorem d207_iff {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L) :
    TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂ := by
  constructor
  · exact d207_tree_norm S true
  · intro h
    refine TreeRel.trans (d207_tree_rel_norm S T₁) ?_
    rw [h]
    exact TreeRel.symm (d207_tree_rel_norm S T₂)

/-! ### leaves -/

theorem d207_leaves_append {L : Type} : ∀ a b : List (Child L),
    leavesList (a ++ b) = leavesList a + leavesList b := by
  intro a b
  induction a with
  | nil => rw [List.nil_append, leavesList]; omega
  | cons c cs ih => rw [List.cons_append, leavesList, leavesList, ih]; omega

theorem d207_leaves_cons {L : Type} (c : Child L) (cs : List (Child L)) :
    leavesList (c :: cs) = c.leaves + leavesList cs := by rw [leavesList]

theorem d207_leaves_single {L : Type} (c : Child L) : leavesList [c] = c.leaves := by
  rw [leavesList, leavesList]; omega

theorem d207_leaves_edge {L : Type} (t : L) (ds : List (Child L)) :
    (Child.edge t ds).leaves = leavesList ds := by rw [Child.leaves]

theorem d207_rel_leaves {L : Type} (S : EdgeScale L) (p : Bool) {a b : List (Child L)}
    (h : ListRel S p a b) : leavesList a = leavesList b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [d207_leaves_append, d207_leaves_append, ih1, ih2]
  | edge_congr t _ ih => rw [d207_leaves_single, d207_leaves_single, d207_leaves_edge, d207_leaves_edge, ih]
  | contract_zero ds => rw [d207_leaves_single, d207_leaves_edge]
  | elim_unary_leaf t => rw [d207_leaves_single, d207_leaves_single, d207_leaves_edge, d207_leaves_single]
  | elim_unary_edge t₁ t₂ ds =>
    rw [d207_leaves_single, d207_leaves_single, d207_leaves_edge, d207_leaves_edge, d207_leaves_single,
      d207_leaves_edge]
  | prune_stump t _ => rw [d207_leaves_single, d207_leaves_edge]

theorem d207_tree_leaves {L : Type} (S : EdgeScale L) (p : Bool) {T₁ T₂ : PTree L}
    (h : TreeRel S p T₁ T₂) : T₁.leaves = T₂.leaves := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr hl => exact d207_rel_leaves S p hl
  | elim_root_leaf => show leavesList [Child.leaf] = 1; rw [d207_leaves_single]; rfl
  | elim_root_edge t ds => show leavesList [Child.edge t ds] = leavesList ds; rw [d207_leaves_single, d207_leaves_edge]

/-! ### reduced normal forms -/

theorem d207_red_append {L : Type} (S : EdgeScale L) : ∀ a b : List (Child L),
    IsReducedList S a → IsReducedList S b → IsReducedList S (a ++ b) := by
  intro a b ha hb
  induction a with
  | nil => exact hb
  | cons c cs ih =>
    rw [List.cons_append, IsReducedList]
    rw [IsReducedList] at ha
    exact ⟨ha.1, ih ha.2⟩

theorem d207_red_ne {L : Type} (S : EdgeScale L) (t : L) (l : List (Child L))
    (h : IsReducedList S l) : IsReducedList S (d207_ne S t l) := by
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · exact h
  · cases d with
    | leaf => exact h
    | edge t₂ es =>
      show IsReducedList S [Child.edge (S.max t t₂) es]
      simp only [IsReducedList, IsReducedChild] at h ⊢
      refine ⟨⟨fun e => h.1.1 (S.max_eq_zero _ _ e).2, h.1.2.1, h.1.2.2⟩, trivial⟩
  · by_cases e : t = S.zero
    · subst e; rw [d207_ne_zero]; exact h
    · have h1 : d207_ne S t (d :: d₂ :: ds₂) = [Child.edge t (d :: d₂ :: ds₂)] := by
        simp only [d207_ne]
        split
        · rename_i h _; exact absurd h e
        · rfl
      rw [h1]
      simp only [IsReducedList, IsReducedChild] at h ⊢
      refine ⟨⟨e, by simp, h⟩, trivial⟩

mutual
theorem d207_redChild {L : Type} (S : EdgeScale L) : ∀ c : Child L, IsReducedList S (normChild S c)
  | .leaf => by simp [normChild, IsReducedList, IsReducedChild]
  | .edge t ds => by
    rw [d207_normChild_edge]
    exact d207_red_ne S t _ (d207_redList S ds)
theorem d207_redList {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S (normList S cs)
  | [] => by rw [normList]; exact trivial
  | c :: cs => by
    rw [d207_normList_cons]
    exact d207_red_append S _ _ (d207_redChild S c) (d207_redList S cs)
end

theorem d207_red_norm {L : Type} (S : EdgeScale L) (T : PTree L) : IsReduced S (normalize S T) := by
  cases T with
  | leaf => exact trivial
  | node cs =>
    rw [d207_normalize_node]
    have h := d207_redList S cs
    generalize normList S cs = l at h
    rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
    · exact trivial
    · cases d with
      | leaf => exact trivial
      | edge t es =>
        simp only [IsReducedList, IsReducedChild] at h
        obtain ⟨⟨_, hl, hr⟩, _⟩ := h
        show IsReduced S (.node es)
        rcases es with _ | ⟨e1, _ | ⟨e2, es2⟩⟩
        · simp at hl
        · simp at hl
        · exact ⟨hl, hr⟩
    · exact ⟨by simp, h⟩

theorem d207_part1 : ∀ {L : Type} (S : EdgeScale L) (T₁ T₂ : PTree L),
        TreeRel S true T₁ (normalize S T₁) ∧
        IsReduced S (normalize S T₁) ∧
        (TreeRel S true T₁ T₂ ↔ normalize S T₁ = normalize S T₂) ∧
        (TreeRel S true T₁ T₂ → T₁.leaves = T₂.leaves) :=
  fun S T₁ T₂ => ⟨d207_tree_rel_norm S T₁, d207_red_norm S T₁, d207_iff S T₁ T₂, d207_tree_leaves S true⟩

/-! ## Part 2: grafting -/

theorem d207_gl_cons {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L)
    (cs : List (Child L)) (i : Nat) :
    graftList S ds (c :: cs) i =
      if i < c.leaves then c.graft S ds i :: cs else c :: graftList S ds cs (i - c.leaves) := by
  rw [graftList]

theorem d207_gl_nil {L : Type} (S : EdgeScale L) (ds : List (Child L)) (i : Nat) :
    graftList S ds [] i = [] := by rw [graftList]

theorem d207_cg_edge {L : Type} (S : EdgeScale L) (ds : List (Child L)) (t : L) (cs : List (Child L))
    (i : Nat) : (Child.edge t cs).graft S ds i = .edge t (graftList S ds cs i) := by
  rw [Child.graft]

theorem d207_cg_leaf0 {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    (Child.leaf : Child L).graft S ds 0 = .edge S.one ds := by
  rw [Child.graft]

theorem d207_cg_leafS {L : Type} (S : EdgeScale L) (ds : List (Child L)) (k : Nat) :
    (Child.leaf : Child L).graft S ds (k + 1) = .leaf := by
  rw [Child.graft]

theorem d207_gl_single {L : Type} (S : EdgeScale L) (ds : List (Child L)) (c : Child L) (i : Nat) :
    graftList S ds [c] i = if i < c.leaves then [c.graft S ds i] else [c] := by
  rw [d207_gl_cons, d207_gl_nil]

mutual
theorem d207_cg_big {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (c : Child L) (i : Nat), c.leaves ≤ i → c.graft S ds i = c
  | .leaf, i, h => by
    cases i with
    | zero => rw [Child.leaves] at h; omega
    | succ k => exact d207_cg_leafS S ds k
  | .edge t cs, i, h => by
    rw [d207_cg_edge, d207_gl_big S ds cs i (by rw [d207_leaves_edge] at h; exact h)]
theorem d207_gl_big {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (cs : List (Child L)) (i : Nat), leavesList cs ≤ i → graftList S ds cs i = cs
  | [], i, _ => d207_gl_nil S ds i
  | c :: cs, i, h => by
    rw [d207_leaves_cons] at h
    rw [d207_gl_cons, if_neg (by omega), d207_gl_big S ds cs (i - c.leaves) (by omega)]
end

theorem d207_gl_append {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (a b : List (Child L)) (i : Nat), graftList S ds (a ++ b) i =
      if i < leavesList a then graftList S ds a i ++ b
      else a ++ graftList S ds b (i - leavesList a) := by
  intro a b
  induction a with
  | nil => intro i; rw [List.nil_append, leavesList, if_neg (by omega), List.nil_append, Nat.sub_zero]
  | cons c cs ih =>
    intro i
    rw [List.cons_append, d207_gl_cons, d207_gl_cons, d207_leaves_cons]
    by_cases h1 : i < c.leaves
    · rw [if_pos h1, if_pos (by omega), if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1, ih]
      by_cases h2 : i - c.leaves < leavesList cs
      · rw [if_pos h2, if_pos (by omega)]; rfl
      · rw [if_neg h2, if_neg (by omega), Nat.sub_sub]; rfl

theorem d207_rel_graft1 {L : Type} (S : EdgeScale L) (p : Bool) (ds : List (Child L))
    {a b : List (Child L)} (h : ListRel S p a b) :
    ∀ i, ListRel S p (graftList S ds a i) (graftList S ds b i) := by
  induction h with
  | refl => intro i; exact ListRel.refl _
  | symm _ ih => intro i; exact ListRel.symm (ih i)
  | trans _ _ ih1 ih2 => intro i; exact ListRel.trans (ih1 i) (ih2 i)
  | append h1 h2 ih1 ih2 =>
    intro i
    rw [d207_gl_append, d207_gl_append, ← d207_rel_leaves S p h1]
    split
    · exact ListRel.append (ih1 i) h2
    · exact ListRel.append h1 (ih2 _)
  | edge_congr t h ih =>
    intro i
    rw [d207_gl_single, d207_gl_single, d207_leaves_edge, d207_leaves_edge, ← d207_rel_leaves S p h]
    split
    · rw [d207_cg_edge, d207_cg_edge]; exact ListRel.edge_congr t (ih i)
    · exact ListRel.edge_congr t h
  | contract_zero ds₁ =>
    intro i
    rw [d207_gl_single, d207_leaves_edge]
    split
    · rw [d207_cg_edge]; exact ListRel.contract_zero _
    · rename_i hi
      rw [d207_gl_big S ds ds₁ i (by omega)]
      exact ListRel.contract_zero _
  | elim_unary_leaf t =>
    intro i
    rw [d207_gl_single, d207_gl_single, d207_leaves_edge, d207_leaves_single]
    cases i with
    | zero =>
      rw [if_pos (by rw [Child.leaves]; omega), if_pos (by rw [Child.leaves]; omega), d207_cg_edge,
        d207_gl_single, if_pos (by rw [Child.leaves]; omega), d207_cg_leaf0]
      have := ListRel.elim_unary_edge (S := S) (pruneStumps := p) t S.one ds
      rw [S.max_one_right] at this
      exact this
    | succ k =>
      rw [if_neg (by rw [Child.leaves]; omega), if_neg (by rw [Child.leaves]; omega)]
      exact ListRel.elim_unary_leaf t
  | elim_unary_edge t₁ t₂ ds₁ =>
    intro i
    rw [d207_gl_single, d207_gl_single, d207_leaves_edge, d207_leaves_edge, d207_leaves_single,
      d207_leaves_edge]
    split
    · rw [d207_cg_edge, d207_cg_edge, d207_gl_single, d207_leaves_edge, if_pos (by omega), d207_cg_edge]
      exact ListRel.elim_unary_edge t₁ t₂ _
    · exact ListRel.elim_unary_edge t₁ t₂ _
  | prune_stump t hp =>
    intro i
    rw [d207_gl_single, d207_leaves_edge, d207_gl_nil, if_neg (by rw [leavesList]; omega)]
    exact ListRel.prune_stump t hp

theorem d207_graft_leaf {L : Type} (S : EdgeScale L) (T : PTree L) (i : Nat) : T.graft S i .leaf = T := by
  cases T with
  | leaf => cases i <;> rfl
  | node cs => rfl

theorem d207_tree_graft1 {L : Type} (S : EdgeScale L) (p : Bool) (T₂ : PTree L)
    {T₁ T₁' : PTree L} (h : TreeRel S p T₁ T₁') (i : Nat) :
    TreeRel S p (T₁.graft S i T₂) (T₁'.graft S i T₂) := by
  cases T₂ with
  | leaf => rw [d207_graft_leaf, d207_graft_leaf]; exact h
  | node ds =>
    induction h with
    | refl => exact TreeRel.refl _
    | symm _ ih => exact TreeRel.symm ih
    | trans _ _ ih1 ih2 => exact TreeRel.trans ih1 ih2
    | node_congr hl => exact TreeRel.node_congr (d207_rel_graft1 S p ds hl i)
    | elim_root_leaf =>
      cases i with
      | zero =>
        show TreeRel S p (.node (graftList S ds [.leaf] 0)) (.node ds)
        rw [d207_gl_single, if_pos (by rw [Child.leaves]; omega), d207_cg_leaf0]
        exact TreeRel.elim_root_edge _ _
      | succ k =>
        show TreeRel S p (.node (graftList S ds [.leaf] (k + 1))) .leaf
        rw [d207_gl_single, if_neg (by rw [Child.leaves]; omega)]
        exact TreeRel.elim_root_leaf
    | elim_root_edge t ds₁ =>
      show TreeRel S p (.node (graftList S ds [.edge t ds₁] i)) (.node (graftList S ds ds₁ i))
      rw [d207_gl_single, d207_leaves_edge]
      split
      · rw [d207_cg_edge]; exact TreeRel.elim_root_edge _ _
      · rename_i hi
        rw [d207_gl_big S ds ds₁ i (by omega)]
        exact TreeRel.elim_root_edge _ _

mutual
theorem d207_cg_sub {L : Type} (S : EdgeScale L) (p : Bool) (X Y : List (Child L))
    (h : ListRel S p [.edge S.one X] [.edge S.one Y]) :
    ∀ (c : Child L) (i : Nat), ListRel S p [c.graft S X i] [c.graft S Y i]
  | .leaf, 0 => by rw [d207_cg_leaf0, d207_cg_leaf0]; exact h
  | .leaf, k + 1 => by rw [d207_cg_leafS, d207_cg_leafS]; exact ListRel.refl _
  | .edge t cs, i => by
    rw [d207_cg_edge, d207_cg_edge]
    exact ListRel.edge_congr t (d207_gl_sub S p X Y h cs i)
theorem d207_gl_sub {L : Type} (S : EdgeScale L) (p : Bool) (X Y : List (Child L))
    (h : ListRel S p [.edge S.one X] [.edge S.one Y]) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S p (graftList S X cs i) (graftList S Y cs i)
  | [], i => by rw [d207_gl_nil, d207_gl_nil]; exact ListRel.refl _
  | c :: cs, i => by
    rw [d207_gl_cons, d207_gl_cons]
    split
    · exact ListRel.append (pre₁ := [_]) (pre₂ := [_]) (d207_cg_sub S p X Y h c i) (ListRel.refl cs)
    · exact ListRel.append (pre₁ := [c]) (pre₂ := [c]) (ListRel.refl _) (d207_gl_sub S p X Y h cs _)
end

mutual
theorem d207_cg_del {L : Type} (S : EdgeScale L) (p : Bool) (X : List (Child L))
    (h : ListRel S p [.edge S.one X] [.leaf]) :
    ∀ (c : Child L) (i : Nat), ListRel S p [c.graft S X i] [c]
  | .leaf, 0 => by rw [d207_cg_leaf0]; exact h
  | .leaf, k + 1 => by rw [d207_cg_leafS]; exact ListRel.refl _
  | .edge t cs, i => by
    rw [d207_cg_edge]
    exact ListRel.edge_congr t (d207_gl_del S p X h cs i)
theorem d207_gl_del {L : Type} (S : EdgeScale L) (p : Bool) (X : List (Child L))
    (h : ListRel S p [.edge S.one X] [.leaf]) :
    ∀ (cs : List (Child L)) (i : Nat), ListRel S p (graftList S X cs i) cs
  | [], i => by rw [d207_gl_nil]; exact ListRel.refl _
  | c :: cs, i => by
    rw [d207_gl_cons]
    split
    · exact ListRel.append (pre₁ := [_]) (pre₂ := [_]) (d207_cg_del S p X h c i) (ListRel.refl cs)
    · exact ListRel.append (pre₁ := [c]) (pre₂ := [c]) (ListRel.refl _) (d207_gl_del S p X h cs _)
end

theorem d207_tree_graft2 {L : Type} (S : EdgeScale L) (p : Bool) (T₁ : PTree L)
    {T₂ T₂' : PTree L} (h : TreeRel S p T₂ T₂') (i : Nat) :
    TreeRel S p (T₁.graft S i T₂) (T₁.graft S i T₂') := by
  cases T₁ with
  | leaf =>
    cases i with
    | zero => exact h
    | succ k => exact TreeRel.refl _
  | node cs =>
    induction h with
    | refl => exact TreeRel.refl _
    | symm _ ih => exact TreeRel.symm ih
    | trans _ _ ih1 ih2 => exact TreeRel.trans ih1 ih2
    | node_congr hl =>
      exact TreeRel.node_congr (d207_gl_sub S p _ _ (ListRel.edge_congr S.one hl) cs i)
    | elim_root_leaf =>
      exact TreeRel.node_congr (d207_gl_del S p _ (ListRel.elim_unary_leaf S.one) cs i)
    | elim_root_edge t ds =>
      have e := ListRel.elim_unary_edge (S := S) (pruneStumps := p) S.one t ds
      rw [S.max_one_left] at e
      exact TreeRel.node_congr (d207_gl_sub S p _ _ e cs i)

mutual
theorem d207_cg_leaves {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (c : Child L) (i : Nat), i < c.leaves →
      (c.graft S ds i).leaves = c.leaves + leavesList ds - 1
  | .leaf, 0, _ => by rw [d207_cg_leaf0, d207_leaves_edge, Child.leaves]; omega
  | .leaf, k + 1, h => by rw [Child.leaves] at h; omega
  | .edge t cs, i, h => by
    rw [d207_leaves_edge] at h
    rw [d207_cg_edge, d207_leaves_edge, d207_leaves_edge, d207_gl_leaves S ds cs i h]
theorem d207_gl_leaves {L : Type} (S : EdgeScale L) (ds : List (Child L)) :
    ∀ (cs : List (Child L)) (i : Nat), i < leavesList cs →
      leavesList (graftList S ds cs i) = leavesList cs + leavesList ds - 1
  | [], i, h => by rw [leavesList] at h; omega
  | c :: cs, i, h => by
    rw [d207_leaves_cons] at h
    rw [d207_gl_cons]
    split
    · rename_i hi
      rw [d207_leaves_cons, d207_leaves_cons, d207_cg_leaves S ds c i hi]
      omega
    · rename_i hi
      rw [d207_leaves_cons, d207_leaves_cons, d207_gl_leaves S ds cs _ (by omega)]
      omega
end

theorem d207_leaves_pos {L : Type} (c : Child L) (S : EdgeScale L) (ds : List (Child L)) (i : Nat)
    (h : i < c.leaves) : c.leaves ≤ (c.graft S ds i).leaves + 1 := by
  rw [d207_cg_leaves S ds c i h]; omega

mutual
theorem d207_cg_seq {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (c : Child L) (i j : Nat), i < c.leaves → j < leavesList ds →
      (c.graft S ds i).graft S es (i + j) = c.graft S (graftList S es ds j) i
  | .leaf, 0, j, _, _ => by
    rw [d207_cg_leaf0, d207_cg_edge, Nat.zero_add, d207_cg_leaf0]
  | .leaf, k + 1, _, h, _ => by rw [Child.leaves] at h; omega
  | .edge t cs, i, j, hi, hj => by
    rw [d207_leaves_edge] at hi
    rw [d207_cg_edge, d207_cg_edge, d207_cg_edge, d207_gl_seq S ds es cs i j hi hj]
theorem d207_gl_seq {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (cs : List (Child L)) (i j : Nat), i < leavesList cs → j < leavesList ds →
      graftList S es (graftList S ds cs i) (i + j) = graftList S (graftList S es ds j) cs i
  | [], i, _, h, _ => by rw [leavesList] at h; omega
  | c :: cs, i, j, hi, hj => by
    rw [d207_leaves_cons] at hi
    by_cases h1 : i < c.leaves
    · rw [d207_gl_cons S ds, if_pos h1, d207_gl_cons, if_pos (by rw [d207_cg_leaves S ds c i h1]; omega),
        d207_gl_cons, if_pos h1, d207_cg_seq S ds es c i j h1 hj]
    · rw [d207_gl_cons S ds, if_neg h1, d207_gl_cons, if_neg (by omega), d207_gl_cons, if_neg h1]
      have e : i + j - c.leaves = (i - c.leaves) + j := by omega
      rw [e, d207_gl_seq S ds es cs (i - c.leaves) j (by omega) hj]
end

mutual
theorem d207_cg_par {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (c : Child L) (i j : Nat), i < j → j < c.leaves →
      (c.graft S ds i).graft S es (j + leavesList ds - 1) = (c.graft S es j).graft S ds i
  | .leaf, _, j, hij, hj => by rw [Child.leaves] at hj; omega
  | .edge t cs, i, j, hij, hj => by
    rw [d207_leaves_edge] at hj
    rw [d207_cg_edge, d207_cg_edge, d207_cg_edge, d207_cg_edge, d207_gl_par S ds es cs i j hij hj]
theorem d207_gl_par {L : Type} (S : EdgeScale L) (ds es : List (Child L)) :
    ∀ (cs : List (Child L)) (i j : Nat), i < j → j < leavesList cs →
      graftList S es (graftList S ds cs i) (j + leavesList ds - 1) =
        graftList S ds (graftList S es cs j) i
  | [], _, j, _, h => by rw [leavesList] at h; omega
  | c :: cs, i, j, hij, hj => by
    rw [d207_leaves_cons] at hj
    by_cases h2 : j < c.leaves
    · have h1 : i < c.leaves := by omega
      rw [d207_gl_cons S ds, if_pos h1, d207_gl_cons, if_pos (by rw [d207_cg_leaves S ds c i h1]; omega),
        d207_gl_cons S es, if_pos h2, d207_gl_cons, if_pos (by rw [d207_cg_leaves S es c j h2]; omega),
        d207_cg_par S ds es c i j hij h2]
    · by_cases h1 : i < c.leaves
      · rw [d207_gl_cons S ds, if_pos h1, d207_gl_cons, if_neg (by rw [d207_cg_leaves S ds c i h1]; omega),
          d207_gl_cons S es, if_neg h2, d207_gl_cons, if_pos h1, d207_cg_leaves S ds c i h1]
        have e : j + leavesList ds - 1 - (c.leaves + leavesList ds - 1) = j - c.leaves := by omega
        rw [e]
      · rw [d207_gl_cons S ds, if_neg h1, d207_gl_cons, if_neg (by omega),
          d207_gl_cons S es, if_neg h2, d207_gl_cons, if_neg h1]
        have e : j + leavesList ds - 1 - c.leaves = (j - c.leaves) + leavesList ds - 1 := by omega
        rw [e, d207_gl_par S ds es cs (i - c.leaves) (j - c.leaves) (by omega) (by omega)]
end

/-! ### leaves of reduced trees -/

mutual
theorem d207_redC_leaves {L : Type} (S : EdgeScale L) : ∀ c : Child L, IsReducedChild S c →
    1 ≤ c.leaves ∧ (∀ t ds, c = .edge t ds → 2 ≤ c.leaves)
  | .leaf, _ => by
    refine ⟨by rw [Child.leaves]; omega, fun t ds h => by cases h⟩
  | .edge t ds, h => by
    simp only [IsReducedChild] at h
    have := d207_redL_leaves S ds h.2.2
    rw [d207_leaves_edge]
    exact ⟨by omega, fun _ _ _ => by omega⟩
theorem d207_redL_leaves {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L), IsReducedList S cs →
    cs.length ≤ leavesList cs
  | [], _ => by rw [leavesList]; simp
  | c :: cs, h => by
    simp only [IsReducedList] at h
    have h1 := (d207_redC_leaves S c h.1).1
    have h2 := d207_redL_leaves S cs h.2
    rw [d207_leaves_cons, List.length_cons]
    omega
end

theorem d207_red_small {L : Type} (S : EdgeScale L) (T : PTree L) (h : IsReduced S T) :
    (T.leaves = 0 → T = stump) ∧ (T.leaves = 1 → T = .leaf) ∧
      (T.leaves = 2 → T = .node [.leaf, .leaf]) := by
  cases T with
  | leaf =>
    refine ⟨?_, fun _ => rfl, ?_⟩
    · intro e; exact absurd e (by show ¬ (1 = 0); omega)
    · intro e; exact absurd e (by show ¬ (1 = 2); omega)
  | node cs =>
    rcases cs with _ | ⟨c1, _ | ⟨c2, cs⟩⟩
    · refine ⟨fun _ => rfl, ?_, ?_⟩
      · intro e; exact absurd e (by show ¬ (leavesList ([] : List (Child L)) = 1); rw [leavesList]; omega)
      · intro e; exact absurd e (by show ¬ (leavesList ([] : List (Child L)) = 2); rw [leavesList]; omega)
    · exact absurd h.1 (by simp)
    · have hr := h.2
      simp only [IsReducedList] at hr
      obtain ⟨r1, r2, r3⟩ := hr
      have l1 := d207_redC_leaves S c1 r1
      have l2 := d207_redC_leaves S c2 r2
      have l3 := d207_redL_leaves S cs r3
      have hl : (PTree.node (c1 :: c2 :: cs)).leaves = c1.leaves + (c2.leaves + leavesList cs) := by
        show leavesList (c1 :: c2 :: cs) = _
        rw [d207_leaves_cons, d207_leaves_cons]
      rw [hl]
      refine ⟨fun e => by omega, fun e => by omega, fun e => ?_⟩
      have hcs : cs = [] := by
        cases cs with
        | nil => rfl
        | cons x xs => simp at l3; omega
      subst hcs
      have e1 : c1 = .leaf := by
        cases c1 with
        | leaf => rfl
        | edge t ds => have := l1.2 t ds rfl; omega
      have e2 : c2 = .leaf := by
        cases c2 with
        | leaf => rfl
        | edge t ds => have := l2.2 t ds rfl; omega
      rw [e1, e2]

theorem d207_norm_leaves {L : Type} (S : EdgeScale L) (T : PTree L) :
    (normalize S T).leaves = T.leaves :=
  (d207_tree_leaves S true (d207_tree_rel_norm S T)).symm

theorem d207_part2 : ∀ {L : Type} (S : EdgeScale L),
        (∀ (T₁ T₁' T₂ T₂' : PTree L) (i : Nat), i < T₁.leaves →
          TreeRel S true T₁ T₁' → TreeRel S true T₂ T₂' →
          TreeRel S true (T₁.graft S i T₂) (T₁'.graft S i T₂')) ∧
        (∀ T : PTree L, PTree.graft S .leaf 0 T = T) ∧
        (∀ (T : PTree L) (i : Nat), T.graft S i .leaf = T) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < T₁.leaves → j < T₂.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (i + j) T₃)
            (T₁.graft S i (T₂.graft S j T₃))) ∧
        (∀ (T₁ T₂ T₃ : PTree L) (i j : Nat), i < j → j < T₁.leaves →
          TreeRel S true ((T₁.graft S i T₂).graft S (j + T₂.leaves - 1) T₃)
            ((T₁.graft S j T₃).graft S i T₂)) ∧
        (∀ T : PTree L, T.leaves = 0 → TreeRel S true T stump) ∧
        TreeRel S true ((corolla 2).graft S 0 stump) .leaf ∧
        TreeRel S true ((corolla 2).graft S 1 stump) .leaf := by
  intro L S
  refine ⟨?_, fun T => rfl, d207_graft_leaf S, ?_, ?_, ?_, ?_, ?_⟩
  · intro T₁ T₁' T₂ T₂' i _ h1 h2
    exact TreeRel.trans (d207_tree_graft1 S true T₂ h1 i) (d207_tree_graft2 S true T₁' h2 i)
  · intro T₁ T₂ T₃ i j hi hj
    apply Eq.subst (motive := fun X => TreeRel S true _ X) _ (TreeRel.refl _)
    cases T₃ with
    | leaf => rw [d207_graft_leaf, d207_graft_leaf]
    | node es =>
      cases T₂ with
      | leaf =>
        have : j = 0 := by show j = 0; have : j < 1 := hj; omega
        subst this
        rw [d207_graft_leaf, Nat.add_zero]; rfl
      | node ds =>
        cases T₁ with
        | leaf =>
          have : i = 0 := by have : i < 1 := hi; omega
          subst this
          rw [Nat.zero_add]; rfl
        | node cs =>
          show PTree.node (graftList S es (graftList S ds cs i) (i + j)) =
            PTree.node (graftList S (graftList S es ds j) cs i)
          rw [d207_gl_seq S ds es cs i j hi hj]
  · intro T₁ T₂ T₃ i j hij hj
    apply Eq.subst (motive := fun X => TreeRel S true _ X) _ (TreeRel.refl _)
    cases T₃ with
    | leaf => rw [d207_graft_leaf, d207_graft_leaf]
    | node es =>
      cases T₂ with
      | leaf =>
        rw [d207_graft_leaf, d207_graft_leaf]
        show T₁.graft S (j + 1 - 1) _ = _
        rw [Nat.add_sub_cancel]
      | node ds =>
        cases T₁ with
        | leaf =>
          have : j < 1 := hj
          omega
        | node cs =>
          show PTree.node (graftList S es (graftList S ds cs i) (j + leavesList ds - 1)) =
            PTree.node (graftList S ds (graftList S es cs j) i)
          rw [d207_gl_par S ds es cs i j hij hj]
  · intro T hT
    apply (d207_iff S T stump).2
    have h := (d207_red_small S _ (d207_red_norm S T)).1 (by rw [d207_norm_leaves]; exact hT)
    rw [h]
    rfl
  · exact (d207_iff S _ _).2 rfl
  · exact (d207_iff S _ _).2 rfl

/-! ## Part 3: the normal form without stump pruning -/

def d207_ne2 {L : Type} (S : EdgeScale L) (t : L) : List (Child L) → List (Child L)
  | [] =>
    match S.decEq t S.zero with
    | isTrue _ => []
    | isFalse _ => [.edge t []]
  | [d] =>
    match d with
    | .leaf => [.leaf]
    | .edge t₂ es => [.edge (S.max t t₂) es]
  | d₁ :: d₂ :: ds₂ =>
    match S.decEq t S.zero with
    | isTrue _ => d₁ :: d₂ :: ds₂
    | isFalse _ => [.edge t (d₁ :: d₂ :: ds₂)]

mutual
def d207_n2C {L : Type} (S : EdgeScale L) : Child L → List (Child L)
  | .leaf => [.leaf]
  | .edge t ds => d207_ne2 S t (d207_n2L S ds)
def d207_n2L {L : Type} (S : EdgeScale L) : List (Child L) → List (Child L)
  | [] => []
  | c :: cs => d207_n2C S c ++ d207_n2L S cs
end

def d207_N2 {L : Type} (S : EdgeScale L) : PTree L → PTree L
  | .leaf => .leaf
  | .node cs => d207_nn (d207_n2L S cs)

theorem d207_n2L_cons {L : Type} (S : EdgeScale L) (c : Child L) (cs : List (Child L)) :
    d207_n2L S (c :: cs) = d207_n2C S c ++ d207_n2L S cs := by rw [d207_n2L]

theorem d207_n2L_single {L : Type} (S : EdgeScale L) (c : Child L) :
    d207_n2L S [c] = d207_n2C S c := by
  rw [d207_n2L_cons, d207_n2L, List.append_nil]

theorem d207_n2C_edge {L : Type} (S : EdgeScale L) (t : L) (ds : List (Child L)) :
    d207_n2C S (.edge t ds) = d207_ne2 S t (d207_n2L S ds) := by rw [d207_n2C]

theorem d207_n2L_append {L : Type} (S : EdgeScale L) :
    ∀ a b : List (Child L), d207_n2L S (a ++ b) = d207_n2L S a ++ d207_n2L S b := by
  intro a b
  induction a with
  | nil => rw [List.nil_append, d207_n2L, List.nil_append]
  | cons c cs ih => rw [List.cons_append, d207_n2L_cons, d207_n2L_cons, ih, List.append_assoc]

theorem d207_ne2_nil_ne {L : Type} (S : EdgeScale L) (t : L) (h : t ≠ S.zero) :
    d207_ne2 S t [] = [.edge t []] := by
  simp only [d207_ne2]
  split
  · rename_i e _; exact absurd e h
  · rfl

theorem d207_ne2_big_ne {L : Type} (S : EdgeScale L) (t : L) (h : t ≠ S.zero) (d₁ d₂ : Child L)
    (ds₂ : List (Child L)) : d207_ne2 S t (d₁ :: d₂ :: ds₂) = [.edge t (d₁ :: d₂ :: ds₂)] := by
  simp only [d207_ne2]
  split
  · rename_i e _; exact absurd e h
  · rfl

theorem d207_ne2_zero {L : Type} (S : EdgeScale L) (l : List (Child L)) : d207_ne2 S S.zero l = l := by
  rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
  · simp only [d207_ne2]
    split
    · rfl
    · rename_i h _; exact absurd rfl h
  · cases d with
    | leaf => rfl
    | edge t₂ es => show [Child.edge (S.max S.zero t₂) es] = _; rw [S.max_zero_left]
  · simp only [d207_ne2]
    split
    · rfl
    · rename_i h _; exact absurd rfl h

theorem d207_ne2_ne2 {L : Type} (S : EdgeScale L) (t₁ t₂ : L) (l : List (Child L)) :
    d207_ne2 S t₁ (d207_ne2 S t₂ l) = d207_ne2 S (S.max t₁ t₂) l := by
  by_cases e2 : t₂ = S.zero
  · subst e2
    rw [S.max_zero_right, d207_ne2_zero]
  · have e12 : S.max t₁ t₂ ≠ S.zero := fun e => e2 (S.max_eq_zero _ _ e).2
    rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
    · rw [d207_ne2_nil_ne S t₂ e2, d207_ne2_nil_ne S _ e12]; rfl
    · cases d with
      | leaf => rfl
      | edge t₃ es =>
        show [Child.edge (S.max t₁ (S.max t₂ t₃)) es] = [Child.edge (S.max (S.max t₁ t₂) t₃) es]
        rw [S.max_assoc]
    · rw [d207_ne2_big_ne S t₂ e2, d207_ne2_big_ne S _ e12]; rfl

theorem d207_rel_n2 {L : Type} (S : EdgeScale L) {a b : List (Child L)}
    (h : ListRel S false a b) : d207_n2L S a = d207_n2L S b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [d207_n2L_append, d207_n2L_append, ih1, ih2]
  | edge_congr t _ ih => rw [d207_n2L_single, d207_n2L_single, d207_n2C_edge, d207_n2C_edge, ih]
  | contract_zero ds => rw [d207_n2L_single, d207_n2C_edge, d207_ne2_zero]
  | elim_unary_leaf t =>
    rw [d207_n2L_single, d207_n2C_edge, d207_n2L_single]
    rfl
  | elim_unary_edge t₁ t₂ ds =>
    rw [d207_n2L_single, d207_n2C_edge, d207_n2L_single, d207_n2C_edge,
      d207_n2L_single, d207_n2C_edge, d207_ne2_ne2]
  | prune_stump t h => exact absurd h (by decide)

theorem d207_tree_n2 {L : Type} (S : EdgeScale L) {T₁ T₂ : PTree L}
    (h : TreeRel S false T₁ T₂) : d207_N2 S T₁ = d207_N2 S T₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | node_congr hl => show d207_nn _ = d207_nn _; rw [d207_rel_n2 S hl]
  | elim_root_leaf => show d207_nn (d207_n2L S [.leaf]) = .leaf; rw [d207_n2L_single]; rfl
  | elim_root_edge t ds =>
    show d207_nn (d207_n2L S [.edge t ds]) = d207_nn (d207_n2L S ds)
    rw [d207_n2L_single, d207_n2C_edge]
    generalize d207_n2L S ds = l
    by_cases e : t = S.zero
    · subst e; rw [d207_ne2_zero]
    · rcases l with _ | ⟨d, _ | ⟨d₂, ds₂⟩⟩
      · rw [d207_ne2_nil_ne S t e]; rfl
      · cases d <;> rfl
      · rw [d207_ne2_big_ne S t e]; rfl

theorem d207_part3 : ∀ {L : Type} (S : EdgeScale L),
        ¬ TreeRel S false ((corolla 2).graft S 0 stump) .leaf ∧
        ¬ TreeRel S false ((corolla 2).graft S 1 stump) .leaf := by
  intro L S
  have hne : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  constructor
  · intro h
    have e := d207_tree_n2 S h
    have : d207_N2 S ((corolla 2).graft S 0 stump) = .node [.edge S.one [], .leaf] := by
      show d207_nn (d207_n2L S [.edge S.one [], .leaf]) = _
      rw [d207_n2L_cons, d207_n2C_edge, d207_n2L, d207_ne2_nil_ne S _ hne, d207_n2L_single]
      rfl
    rw [this] at e
    cases e
  · intro h
    have e := d207_tree_n2 S h
    have : d207_N2 S ((corolla 2).graft S 1 stump) = .node [.leaf, .edge S.one []] := by
      show d207_nn (d207_n2L S [.leaf, .edge S.one []]) = _
      rw [d207_n2L_cons, d207_n2L_single, d207_n2C_edge, d207_n2L, d207_ne2_nil_ne S _ hne]
      rfl
    rw [this] at e
    cases e

/-! ## Parts 4 and 5: associahedra computations and the augmentation -/

theorem d207_nc_leaf {L : Type} (S : EdgeScale L) : normChild S (.leaf : Child L) = [.leaf] := by
  rw [normChild]

theorem d207_nl_nil {L : Type} (S : EdgeScale L) : normList S ([] : List (Child L)) = [] := by
  rw [normList]

theorem d207_nl_rep {L : Type} (S : EdgeScale L) :
    ∀ n : Nat, normList S (List.replicate n (.leaf : Child L)) = List.replicate n .leaf := by
  intro n
  induction n with
  | zero => exact d207_nl_nil S
  | succ n ih => rw [List.replicate_succ, d207_normList_cons, d207_nc_leaf, ih]; rfl

theorem d207_ne_nil {L : Type} (S : EdgeScale L) (t : L) : d207_ne S t ([] : List (Child L)) = [] := rfl

theorem d207_ne_big {L : Type} (S : EdgeScale L) (t : L) (h : t ≠ S.zero) (d₁ d₂ : Child L)
    (ds₂ : List (Child L)) : d207_ne S t (d₁ :: d₂ :: ds₂) = [.edge t (d₁ :: d₂ :: ds₂)] := by
  simp only [d207_ne]
  split
  · rename_i e _; exact absurd e h
  · rfl

theorem d207_norm_c2 {L : Type} (S : EdgeScale L) :
    normalize S (corolla 2 : PTree L) = .node [.leaf, .leaf] := by
  show normalize S (.node (List.replicate 2 .leaf)) = _
  rw [d207_normalize_node, d207_nl_rep]; rfl

-- Shape code of a tree (forgetting edge lengths).
mutual
def d207_cc {L : Type} : Child L → List Nat
  | .leaf => [0]
  | .edge _ ds => [1] ++ d207_cl ds ++ [2]
def d207_cl {L : Type} : List (Child L) → List Nat
  | [] => []
  | c :: cs => d207_cc c ++ d207_cl cs
end

def d207_code {L : Type} : PTree L → List Nat
  | .leaf => [3]
  | .node cs => [4] ++ d207_cl cs

def d207_K4 {L : Type} (S : EdgeScale L) : Fin 5 → PTree L
  | ⟨0, _⟩ => .node [.edge S.one [.edge S.one [.leaf, .leaf], .leaf], .leaf]
  | ⟨1, _⟩ => .node [.edge S.one [.leaf, .edge S.one [.leaf, .leaf]], .leaf]
  | ⟨2, _⟩ => .node [.edge S.one [.leaf, .leaf], .edge S.one [.leaf, .leaf]]
  | ⟨3, _⟩ => .node [.leaf, .edge S.one [.edge S.one [.leaf, .leaf], .leaf]]
  | ⟨_ + 4, _⟩ => .node [.leaf, .edge S.one [.leaf, .edge S.one [.leaf, .leaf]]]

def d207_K4code : Fin 5 → List Nat
  | ⟨0, _⟩ => [4, 1, 1, 0, 0, 2, 0, 2, 0]
  | ⟨1, _⟩ => [4, 1, 0, 1, 0, 0, 2, 2, 0]
  | ⟨2, _⟩ => [4, 1, 0, 0, 2, 1, 0, 0, 2]
  | ⟨3, _⟩ => [4, 0, 1, 1, 0, 0, 2, 0, 2]
  | ⟨_ + 4, _⟩ => [4, 0, 1, 0, 1, 0, 0, 2, 2]

theorem d207_K4_code {L : Type} (S : EdgeScale L) (k : Fin 5) : d207_code (d207_K4 S k) = d207_K4code k := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  all_goals first
    | rfl
    | (simp [d207_K4, d207_K4code, d207_code, d207_cl, d207_cc])
    | omega

theorem d207_K4code_inj : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → d207_K4code k₁ ≠ d207_K4code k₂ := by decide

theorem d207_K4_leaves {L : Type} (S : EdgeScale L) (k : Fin 5) : (d207_K4 S k).leaves = 4 := by
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  all_goals first
    | (simp [d207_K4, PTree.leaves, leavesList, Child.leaves])
    | omega

theorem d207_K4_norm {L : Type} (S : EdgeScale L) (k : Fin 5) : normalize S (d207_K4 S k) = d207_K4 S k := by
  have h1 : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  all_goals first
    | omega
    | (simp only [d207_K4, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
        d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_big S S.one h1]; rfl)

theorem d207_ne_leaf {L : Type} (S : EdgeScale L) (t : L) : d207_ne S t [(.leaf : Child L)] = [.leaf] := rfl

theorem d207_fin_ne {L : Type} (S : EdgeScale L) (t : L) (rest : List (Child L)) (X : PTree L)
    (hz : d207_nn ([Child.leaf, .leaf] ++ rest) = X)
    (hn : t ≠ S.zero → d207_nn ([Child.edge t [.leaf, .leaf]] ++ rest) = X) :
    d207_nn (d207_ne S t [.leaf, .leaf] ++ rest) = X := by
  by_cases e : t = S.zero
  · subst e; rw [d207_ne_zero]; exact hz
  · rw [d207_ne_big S t e]; exact hn e

theorem d207_part4 : ∀ {L : Type} (S : EdgeScale L),
        (∀ T : PTree L, T.leaves = 1 → TreeRel S true T .leaf) ∧
        (∀ T : PTree L, T.leaves = 2 → TreeRel S true T (corolla 2)) ∧
        TreeRel S true (leftAssoc S.zero) (corolla 3) ∧
        TreeRel S true (rightAssoc S.zero) (corolla 3) ∧
        ¬ TreeRel S true (leftAssoc S.one) (rightAssoc S.one) ∧
        (∀ t : L, ∀ i < 3,
          TreeRel S true ((leftAssoc t).graft S i stump) (corolla 2) ∧
          TreeRel S true ((rightAssoc t).graft S i stump) (corolla 2)) ∧
        (∃ v : Fin 5 → PTree L,
          (∀ k, (v k).leaves = 4) ∧
          (∀ k₁ k₂, k₁ ≠ k₂ → ¬ TreeRel S true (v k₁) (v k₂))) ∧
        (∀ t₁ t₂ : L,
          TreeRel S true
            ((PTree.node [.edge t₁ [.leaf, .edge t₂ [.leaf, .leaf]], .leaf]).graft S 0 stump)
            (leftAssoc (S.max t₁ t₂))) := by
  intro L S
  have h1 : S.one ≠ S.zero := fun e => S.zero_ne_one e.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    apply (d207_iff S _ _).2
    rw [(d207_red_small S _ (d207_red_norm S T)).2.1 (by rw [d207_norm_leaves]; exact hT)]
    rfl
  · intro T hT
    apply (d207_iff S _ _).2
    rw [(d207_red_small S _ (d207_red_norm S T)).2.2 (by rw [d207_norm_leaves]; exact hT), d207_norm_c2]
  · apply (d207_iff S _ _).2
    show normalize S (.node [.edge S.zero [.leaf, .leaf], .leaf]) = normalize S (.node (List.replicate 3 .leaf))
    (simp only [d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge, d207_nc_leaf,
      d207_nl_rep, d207_ne_zero]) <;> rfl
  · apply (d207_iff S _ _).2
    show normalize S (.node [.leaf, .edge S.zero [.leaf, .leaf]]) = normalize S (.node (List.replicate 3 .leaf))
    (simp only [d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge, d207_nc_leaf,
      d207_nl_rep, d207_ne_zero]) <;> rfl
  · intro h
    have e := (d207_iff S _ _).1 h
    have l1 : normalize S (leftAssoc S.one : PTree L) = .node [.edge S.one [.leaf, .leaf], .leaf] := by
      show normalize S (.node [.edge S.one [.leaf, .leaf], .leaf]) = _
      simp only [d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
        d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_big S S.one h1]
      rfl
    have l2 : normalize S (rightAssoc S.one : PTree L) = .node [.leaf, .edge S.one [.leaf, .leaf]] := by
      show normalize S (.node [.leaf, .edge S.one [.leaf, .leaf]]) = _
      simp only [d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
        d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_big S S.one h1]
      rfl
    rw [l1, l2] at e
    cases e
  · intro t i hi
    have hc := d207_norm_c2 S
    rcases i with _ | _ | _ | i
    · refine ⟨(d207_iff S _ _).2 ?_, (d207_iff S _ _).2 ?_⟩
      · show normalize S (.node [.edge t [.edge S.one [], .leaf], .leaf]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_nil, d207_ne_leaf]
        rfl
      · show normalize S (.node [.edge S.one [], .edge t [.leaf, .leaf]]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_nil, d207_ne_leaf]
        rw [← List.append_nil (d207_ne S t [Child.leaf, Child.leaf])]
        exact d207_fin_ne S t [] (.node [.leaf, .leaf]) rfl (fun _ => rfl)
    · refine ⟨(d207_iff S _ _).2 ?_, (d207_iff S _ _).2 ?_⟩
      · show normalize S (.node [.edge t [.leaf, .edge S.one []], .leaf]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_nil, d207_ne_leaf]
        rfl
      · show normalize S (.node [.leaf, .edge t [.edge S.one [], .leaf]]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_nil, d207_ne_leaf]
        rfl
    · refine ⟨(d207_iff S _ _).2 ?_, (d207_iff S _ _).2 ?_⟩
      · show normalize S (.node [.edge t [.leaf, .leaf], .edge S.one []]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.cons_append, List.nil_append, d207_ne_nil]
        exact d207_fin_ne S t [] (.node [.leaf, .leaf]) rfl (fun _ => rfl)
      · show normalize S (.node [.leaf, .edge t [.leaf, .edge S.one []]]) = _
        simp only [hc, d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
          d207_nc_leaf, List.append_nil, List.cons_append, List.nil_append, d207_ne_nil, d207_ne_leaf]
        rfl
    · omega
  · refine ⟨d207_K4 S, d207_K4_leaves S, fun k₁ k₂ hk h => ?_⟩
    have e := (d207_iff S _ _).1 h
    rw [d207_K4_norm, d207_K4_norm] at e
    have := congrArg d207_code e
    rw [d207_K4_code, d207_K4_code] at this
    exact d207_K4code_inj k₁ k₂ hk this
  · intro t₁ t₂
    apply (d207_iff S _ _).2
    show normalize S (.node [.edge t₁ [.edge S.one [], .edge t₂ [.leaf, .leaf]], .leaf]) =
      normalize S (.node [.edge (S.max t₁ t₂) [.leaf, .leaf], .leaf])
    simp only [d207_normalize_node, d207_normList_cons, d207_nl_nil, d207_normChild_edge,
      d207_nc_leaf, List.append_nil, List.nil_append, d207_ne_nil]
    rw [d207_ne_ne]

theorem d207_rep_add {α : Type} (x : α) : ∀ a b : Nat,
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  intro a b
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

mutual
theorem d207_zsC {L : Type} (S : EdgeScale L) : ∀ c : Child L,
    normChild S (c.zeroScale S) = List.replicate c.leaves .leaf
  | .leaf => by rw [Child.zeroScale, d207_nc_leaf, Child.leaves]; rfl
  | .edge t ds => by
    rw [Child.zeroScale, d207_normChild_edge, d207_ne_zero, d207_zsL S ds, d207_leaves_edge]
theorem d207_zsL {L : Type} (S : EdgeScale L) : ∀ cs : List (Child L),
    normList S (zeroScaleList S cs) = List.replicate (leavesList cs) .leaf
  | [] => by rw [zeroScaleList, d207_nl_nil, leavesList]; rfl
  | c :: cs => by
    rw [zeroScaleList, d207_normList_cons, d207_zsC S c, d207_zsL S cs, d207_leaves_cons,
      d207_rep_add]
end

theorem d207_part5 : (∀ {L : Type} (S : EdgeScale L) (T : PTree L),
        TreeRel S true (T.zeroScale S) (stdCorolla T.leaves)) ∧
     (∃ (S : EdgeScale (Fin 3)) (mid : Fin 3),
        mid ≠ S.zero ∧ mid ≠ S.one ∧
        S.max S.zero mid = mid ∧ S.max mid S.one = S.one) := by
  refine ⟨?_, ?_⟩
  · intro L S T
    cases T with
    | leaf => exact TreeRel.refl _
    | node cs =>
      apply (d207_iff S _ _).2
      show normalize S (.node (zeroScaleList S cs)) = normalize S (stdCorolla (leavesList cs))
      rw [d207_normalize_node, d207_zsL]
      generalize leavesList cs = n
      rcases n with _ | _ | n
      · show _ = normalize S (.node [])
        rw [d207_normalize_node, d207_nl_nil]; rfl
      · rfl
      · show _ = normalize S (.node (List.replicate (n + 2) .leaf))
        rw [d207_normalize_node, d207_nl_rep]
  · refine ⟨{
      zero := 0
      one := 2
      max := fun a b => if a.val ≤ b.val then b else a
      decEq := inferInstance
      zero_ne_one := by decide
      max_zero_left := by decide
      max_zero_right := by decide
      max_one_left := by decide
      max_one_right := by decide
      max_assoc := by decide
      max_eq_zero := by decide }, 1, by decide, by decide, by decide, by decide⟩

theorem d207_all : type_of% @main :=
  ⟨d207_part1, d207_part2, d207_part3, d207_part4, d207_part5⟩

end OMA.S_mo_265308

theorem OMA.solution : type_of% @OMA.S_mo_265308.main := OMA.S_mo_265308.d207_all
