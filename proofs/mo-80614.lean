import OMAStatements.S_mo_80614

namespace OMA.S_mo_80614

theorem SimplexMap.ext' {m n : Nat} {f g : SimplexMap m n}
    (h : ∀ t, (f.toFun t).val = (g.toFun t).val) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : f = g := funext fun t => Fin.ext (h t)
      subst this; rfl

theorem updateDim_self {n : Nat} (v : Fin n → Nat) (i : Fin n) (k : Nat) :
    updateDim v i k i = k := by simp only [updateDim, ↓reduceIte]

theorem updateDim_ne {n : Nat} (v : Fin n → Nat) (i j : Fin n) (k : Nat) (h : j ≠ i) :
    updateDim v i k j = v j := by simp only [updateDim, h, ↓reduceIte]

theorem heqSM_val : ∀ {a b a' b' : Nat} (g : SimplexMap a b) (e : SimplexMap a' b'),
    a = a' → b = b' → HEq e g → ∀ (t : Fin (a' + 1)) (ht : t.val < a + 1),
    (e.toFun t).val = (g.toFun ⟨t.val, ht⟩).val := by
  intro a b a' b' g e ha hb he t ht; subst ha; subst hb; cases he; rfl

theorem sdb_val_self {n : Nat} (v : Fin n → Nat) (i : Fin n) {k m : Nat}
    (f : SimplexMap k m) (t : Fin (updateDim v i k i + 1)) (ht : t.val < k + 1) :
    ((singleDirMapBetween v i f i).toFun t).val = (f.toFun ⟨t.val, ht⟩).val := by
  apply heqSM_val f _ (updateDim_self v i k).symm (updateDim_self v i m).symm
  unfold singleDirMapBetween
  rw [dif_pos rfl]
  simp

theorem sdb_val_ne {n : Nat} (v : Fin n → Nat) (i j : Fin n) {k m : Nat}
    (f : SimplexMap k m) (h : j ≠ i) (t : Fin (updateDim v i k j + 1)) :
    ((singleDirMapBetween v i f j).toFun t).val = t.val := by
  have e1 := updateDim_ne v i j k h
  have e2 := updateDim_ne v i j m h
  rw [heqSM_val (SimplexMap.id (updateDim v i m j)) _ (by rw [e1, e2]) rfl
    (by unfold singleDirMapBetween; rw [dif_neg h]; simp) t (by have := t.isLt; omega)]
  rfl

theorem sdf_val_self {n : Nat} (v : Fin n → Nat) (i : Fin n) {k : Nat}
    (f : SimplexMap k (v i)) (t : Fin (updateDim v i k i + 1)) (ht : t.val < k + 1) :
    ((singleDirMapFrom v i f i).toFun t).val = (f.toFun ⟨t.val, ht⟩).val := by
  apply heqSM_val f _ (updateDim_self v i k).symm rfl
  unfold singleDirMapFrom
  rw [dif_pos rfl]
  simp

theorem sdf_val_ne {n : Nat} (v : Fin n → Nat) (i j : Fin n) {k : Nat}
    (f : SimplexMap k (v i)) (h : j ≠ i) (t : Fin (updateDim v i k j + 1)) :
    ((singleDirMapFrom v i f j).toFun t).val = t.val := by
  have e1 := updateDim_ne v i j k h
  rw [heqSM_val (SimplexMap.id (v j)) _ (by rw [e1]) rfl
    (by unfold singleDirMapFrom; rw [dif_neg h]; simp) t (by have := t.isLt; omega)]
  rfl

theorem MultiSSetHom.ext' {n : Nat} {A B : MultiSSet n} {F G : MultiSSetHom n A B}
    (h : ∀ w x, F.toFun w x = G.toFun w x) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      have : f = g := funext fun w => funext fun x => h w x
      subst this; rfl

theorem IsoProbe.ext' {n : Nat} {X : NFoldSSpace n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    {P Q : IsoProbe X v i q} (h : ∀ m α, P.atDeg m α = Q.atDeg m α) : P = Q := by
  cases P with
  | mk f hf =>
    cases Q with
    | mk g hg =>
      have : f = g := funext fun m => funext fun α => h m α
      subst this; rfl

theorem SpineTuple.ext' {n : Nat} {X : NFoldSSpace n} {v : Fin n → Nat} {i : Fin n} {q : Nat}
    {P Q : SpineTuple X v i q} (h : ∀ k, P.edge k = Q.edge k) : P = Q := by
  cases P with
  | mk f hf =>
    cases Q with
    | mk g hg =>
      have : f = g := funext fun k => h k
      subst this; rfl

/-- constant homotopy from pointwise equality -/
def trivHtpy {A B : SSet} (F G : SSetHom A B) (h : ∀ q x, F.toFun q x = G.toFun q x) :
    SimplicialHomotopy F G where
  homotopy := fun q _ x => F.toFun q x
  nat := fun θ _ x => F.nat θ x
  at0 := fun _ _ => rfl
  at1 := fun q x => h q x

theorem iso_equiv {A B : SSet} (f : SSetHom A B) (g : SSetHom B A)
    (h1 : ∀ q x, g.toFun q (f.toFun q x) = x) (h2 : ∀ q y, f.toFun q (g.toFun q y) = y) :
    IsSimplicialHomotopyEquiv f :=
  ⟨g, ⟨trivHtpy _ _ h1⟩, ⟨trivHtpy _ _ h2⟩⟩

def Disc (B : SSet) : Prop := ∀ y : B.obj 1, B.map face0Map y = B.map face1Map y

theorem comp_degen_face0 : SimplexMap.comp (degen0Map 1) face0Map = SimplexMap.id 0 :=
  SimplexMap.ext' fun t => by have := t.isLt; simp [SimplexMap.comp, degen0Map, SimplexMap.id]

theorem comp_degen_face1 : SimplexMap.comp (degen0Map 1) face1Map = SimplexMap.id 0 :=
  SimplexMap.ext' fun t => by have := t.isLt; simp [SimplexMap.comp, degen0Map, SimplexMap.id]

theorem htpy_eq0 {A B : SSet} {f g : SSetHom A B} (H : SimplicialHomotopy f g) (hB : Disc B)
    (x : A.obj 0) : f.toFun 0 x = g.toFun 0 x := by
  have e0 := H.nat face0Map (SimplexMap.id 1) (A.map (degen0Map 1) x)
  have e1 := H.nat face1Map (SimplexMap.id 1) (A.map (degen0Map 1) x)
  rw [← A.map_comp, comp_degen_face0, A.map_id] at e0
  rw [← A.map_comp, comp_degen_face1, A.map_id] at e1
  have c0 : SimplexMap.comp (SimplexMap.id 1) face0Map = constDelta1 true 0 :=
    SimplexMap.ext' fun t => rfl
  have c1 : SimplexMap.comp (SimplexMap.id 1) face1Map = constDelta1 false 0 :=
    SimplexMap.ext' fun t => rfl
  rw [c0, H.at1] at e0
  rw [c1, H.at0] at e1
  rw [e0, e1, hB]

/-! ## Part 4 -/

theorem p4a (n : Nat) (i₀ : Fin n) :
    ¬ ∀ y : (RezkComp (walkingIsoInDir n i₀)).obj (fun _ => 0) 1,
      ∃ x : (constSpace (walkingIsoInDir n i₀)).obj (fun _ => 0) 1,
        (rezkEta (walkingIsoInDir n i₀)).toFun (fun _ => 0) 1 x = y := by
  intro h
  let y : (RezkComp (walkingIsoInDir n i₀)).obj (fun _ => 0) 1 :=
    { toFun := fun w p => fun t => decide (((p i₀).2 t).val = 1)
      nat := fun _ _ => rfl }
  obtain ⟨x, hx⟩ := h y
  let p0 : (rezkPrism (n := n) (fun _ => 0) 1).obj (fun _ => 0) :=
    fun (_ : Fin n) => (SimplexMap.id 0, fun _ => ⟨0, by omega⟩)
  let p1 : (rezkPrism (n := n) (fun _ => 0) 1).obj (fun _ => 0) :=
    fun (_ : Fin n) => (SimplexMap.id 0, fun _ => ⟨1, by omega⟩)
  have e0 := congrArg (fun φ => φ.toFun (fun _ => 0) p0 ⟨0, by omega⟩) hx
  have e1 := congrArg (fun φ => φ.toFun (fun _ => 0) p1 ⟨0, by omega⟩) hx
  simp only [rezkEta, walkingIsoInDir, y, p0, p1] at e0 e1
  rw [e0] at e1
  simp at e1

theorem p4b (n : Nat) (i₀ : Fin n) :
    ¬ IsSimpliciallyContractible (spaceAt (constSpace (walkingIsoInDir n i₀)) (fun _ => 0)) := by
  intro ⟨g, ⟨H⟩, _⟩
  have hB : Disc (spaceAt (constSpace (walkingIsoInDir n i₀)) (fun _ => 0)) := fun _ => rfl
  have e0 := htpy_eq0 H hB (fun _ => false)
  have e1 := htpy_eq0 H hB (fun _ => true)
  simp only [SSetHom.comp, SSetHom.id] at e0 e1
  rw [e0] at e1
  have := congrFun e1 ⟨0, by omega⟩
  simp at this

def p4base (n : Nat) (i₀ : Fin n) (q : Nat) :
    (spaceAt (RezkComp (walkingIsoInDir n i₀)) (fun _ => 0)).obj q :=
  { toFun := fun _ _ => fun _ => false
    nat := fun _ _ => rfl }

def p4H (n : Nat) (i₀ : Fin n) (q : Nat) (ε : SimplexMap q 1)
    (φ : (spaceAt (RezkComp (walkingIsoInDir n i₀)) (fun _ => 0)).obj q) :
    (spaceAt (RezkComp (walkingIsoInDir n i₀)) (fun _ => 0)).obj q :=
  { toFun := fun w p => fun t =>
      if (ε.toFun ((p i₀).2 t)).val = 0 then false else φ.toFun w p t
    nat := fun f p => by
      funext t
      have := congrFun (φ.nat f p) t
      simp only [walkingIsoInDir, rezkPrism] at this ⊢
      rw [this]
      rfl }

theorem p4c (n : Nat) (i₀ : Fin n) :
    IsSimpliciallyContractible (spaceAt (RezkComp (walkingIsoInDir n i₀)) (fun _ => 0)) := by
  refine ⟨{ toFun := fun q _ => p4base n i₀ q, nat := fun _ _ => rfl }, ⟨?_⟩, ⟨?_⟩⟩
  · exact
    { homotopy := fun q ε φ => p4H n i₀ q ε φ
      nat := fun θ ε φ => rfl
      at0 := fun q φ => by
        apply MultiSSetHom.ext'
        intro w p
        funext t
        simp [p4H, SSetHom.comp, p4base, constDelta1]
      at1 := fun q φ => by
        apply MultiSSetHom.ext'
        intro w p
        funext t
        simp [p4H, SSetHom.id, constDelta1] }
  · exact trivHtpy _ _ (fun _ _ => rfl)

/-! ## Part 2 -/

theorem fcongr2 {β : Type} {a : Nat} {b : Fin a → Nat} (F : (x : Fin a) → Fin (b x) → β)
    {x y : Fin a} {s : Fin (b x)} {t : Fin (b y)} (h1 : x.val = y.val) (h2 : s.val = t.val) :
    F x s = F y t := by
  have e := Fin.ext h1
  subst e
  have e2 := Fin.ext h2
  subst e2
  rfl

theorem fcongr1 {β : Type} {a : Nat} (F : Fin a → β) {x y : Fin a} (h : x.val = y.val) :
    F x = F y := by rw [Fin.ext h]

def vtxMap (m : Nat) : SimplexMap 0 m where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ m⟩
  mono := fun _ _ _ => Nat.le_refl 0

def idProbe {n : Nat} (i₀ : Fin n) (v : Fin n → Nat) (q : Nat) :
    IsoProbe (constSpace (walkingIsoInDir n i₀)) v i₀ q where
  atDeg := fun m α => fun t =>
    α ⟨t.val, by have := t.isLt; have := updateDim_self v i₀ m; omega⟩
  nat := fun {m' m} f α => by
    funext t
    show α (f.toFun _) = α _
    apply fcongr1
    rw [sdb_val_self]

theorem p2c (n : Nat) (i₀ : Fin n) :
    ¬ IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) i₀ := by
  intro h
  obtain ⟨g, _, ⟨H⟩⟩ := h (fun _ => 0)
  have e := htpy_eq0 H (fun _ => rfl) (idProbe i₀ (fun _ => 0) 0)
  have a0 := congrArg (fun P => P.atDeg 0 (fun _ => false)) e
  have a1 := congrArg (fun P => P.atDeg 0 (fun _ => true)) e
  have a2 : (idProbe i₀ (fun _ => 0) 0).atDeg 0 (fun _ => false) =
      (idProbe i₀ (fun _ => 0) 0).atDeg 0 (fun _ => true) := a0.symm.trans a1
  have := congrFun a2 ⟨0, by have := updateDim_self (fun (_ : Fin n) => 0) i₀ 0; omega⟩
  simp [idProbe] at this

theorem probe_vtx {n : Nat} (i₀ j : Fin n) (hj : i₀ ≠ j) (v : Fin n → Nat) (q : Nat)
    (P : IsoProbe (constSpace (walkingIsoInDir n i₀)) v j q) (m : Nat)
    (α : Fin (m + 1) → Bool) (t : Fin (updateDim v j m i₀ + 1)) :
    P.atDeg m α t = P.atDeg 0 (fun _ => α ⟨0, Nat.zero_lt_succ m⟩)
      ⟨t.val, by have := t.isLt; have := updateDim_ne v j i₀ m hj;
                 have := updateDim_ne v j i₀ 0 hj; omega⟩ := by
  have := congrFun (P.nat (vtxMap m) α)
    ⟨t.val, by have := t.isLt; have := updateDim_ne v j i₀ m hj;
               have := updateDim_ne v j i₀ 0 hj; omega⟩
  refine Eq.trans ?_ this.symm
  show P.atDeg m α t = P.atDeg m α _
  apply fcongr1
  rw [sdb_val_ne _ _ _ _ hj]

theorem probe_const {n : Nat} (i₀ j : Fin n) (hj : i₀ ≠ j) (v : Fin n → Nat) (q : Nat)
    (P : IsoProbe (constSpace (walkingIsoInDir n i₀)) v j q) (b : Bool) :
    P.atDeg 0 (fun _ => b) = P.atDeg 0 (fun _ => false) := by
  let α : Fin 2 → Bool := fun s => if s.val = 0 then false else b
  funext t
  have e0 := congrFun (P.nat face0Map α) t
  have e1 := congrFun (P.nat face1Map α) t
  have h0 : (fun s => α (face0Map.toFun s)) = fun _ => b := funext fun s => by simp [α, face0Map]
  have h1 : (fun s => α (face1Map.toFun s)) = fun _ => false := funext fun s => by simp [α, face1Map]
  rw [h0] at e0
  rw [h1] at e1
  rw [e0, e1]
  show P.atDeg 1 α _ = P.atDeg 1 α _
  apply fcongr1
  rw [sdb_val_ne _ _ _ _ hj, sdb_val_ne _ _ _ _ hj]

theorem p2b (n : Nat) (i₀ j : Fin n) (hj : j ≠ i₀) :
    IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) j := by
  intro v
  have hj' : i₀ ≠ j := fun h => hj h.symm
  refine iso_equiv _ { toFun := fun q P => P.atDeg 0 (fun _ => false), nat := fun _ _ => rfl } ?_ ?_
  · intro q x
    funext t
    show x _ = x t
    apply fcongr1
    rw [sdb_val_ne _ _ _ _ hj']
  · intro q P
    apply IsoProbe.ext'
    intro m α
    funext t
    show P.atDeg 0 (fun _ => false) _ = P.atDeg m α t
    rw [probe_vtx i₀ j hj' v q P m α t, probe_const i₀ j hj' v q P (α ⟨0, Nat.zero_lt_succ m⟩)]
    apply fcongr1
    rw [sdb_val_ne _ _ _ _ hj']

theorem spine_val0 (m : Nat) (k : Fin m) :
    ((spineMap m k).toFun ⟨0, by omega⟩).val = k.val := by simp [spineMap]

theorem spine_val1 (m : Nat) (k : Fin m) :
    ((spineMap m k).toFun ⟨1, by omega⟩).val = k.val + 1 := by simp [spineMap]

theorem spine_val (m : Nat) (k : Fin m) (s : Fin 2) :
    ((spineMap m k).toFun s).val = k.val + s.val := by
  have := s.isLt
  unfold spineMap
  dsimp only
  split <;> simp <;> omega

theorem p2a_self {n : Nat} (i : Fin n) (v : Fin n → Nat) (q : Nat) (hv : 2 ≤ v i) :
    ∃ inv : SpineTuple (constSpace (walkingIsoInDir n i)) v i q →
        (constSpace (walkingIsoInDir n i)).obj v q,
      (∀ x, inv (segalSpineMap (constSpace (walkingIsoInDir n i)) v i q x) = x) ∧
      (∀ t, segalSpineMap (constSpace (walkingIsoInDir n i)) v i q (inv t) = t) := by
  have u1 := updateDim_self v i 1
  have u0 := updateDim_self v i 0
  refine ⟨fun T => fun t =>
    if h : t.val = 0 then T.edge ⟨0, by omega⟩ ⟨0, by omega⟩
    else T.edge ⟨t.val - 1, by have := t.isLt; omega⟩ ⟨1, by omega⟩, ?_, ?_⟩
  · intro x
    funext t
    by_cases h : t.val = 0
    · simp only [h, ↓reduceDIte]
      show x _ = x t
      apply fcongr1
      rw [sdf_val_self _ _ _ _ (by omega), spine_val]
      simp; omega
    · simp only [h, ↓reduceDIte]
      show x _ = x t
      apply fcongr1
      rw [sdf_val_self _ _ _ _ (by omega), spine_val]
      simp; omega
  · intro T
    apply SpineTuple.ext'
    intro k
    funext s
    show (if h : _ then _ else _) = T.edge k s
    have hs := s.isLt
    have hk := k.isLt
    have hv' : ∀ (s' : Fin (updateDim v i 1 i + 1)),
        ((singleDirMapFrom v i (spineMap (v i) k) i).toFun s').val = k.val + s'.val := by
      intro s'
      rw [sdf_val_self _ _ _ _ (by have := s'.isLt; omega), spine_val]
    split
    · rename_i h
      rw [hv'] at h
      apply fcongr2 T.edge <;> simp <;> omega
    · rename_i h
      rw [hv'] at h
      by_cases hs1 : s.val = 1
      · apply fcongr2 T.edge
        · simp; rw [hv']; omega
        · simp; omega
      · -- s = 0, k > 0 : use compat at k - 1
        have hk0 : k.val ≠ 0 := by omega
        have c := congrFun (T.compat (k.val - 1) (by omega)) ⟨0, by omega⟩
        simp only [constSpace, walkingIsoInDir] at c
        have l1 : T.edge ⟨k.val - 1, by omega⟩
            ((singleDirMapBetween v i face0Map i).toFun ⟨0, by omega⟩) =
            T.edge ⟨k.val - 1, by omega⟩ ⟨1, by omega⟩ := by
          apply fcongr1
          rw [sdb_val_self _ _ _ _ (by omega)]; rfl
        have l2 : T.edge ⟨k.val - 1 + 1, by omega⟩
            ((singleDirMapBetween v i face1Map i).toFun ⟨0, by omega⟩) =
            T.edge k s := by
          apply fcongr2 T.edge
          · simp; omega
          · rw [sdb_val_self _ _ _ _ (by omega)]; simp [face1Map]; omega
        rw [← l2, ← c, l1]
        apply fcongr2 T.edge
        · simp; rw [hv']; omega
        · simp

theorem p2a_ne {n : Nat} (i₀ i : Fin n) (hi : i₀ ≠ i) (v : Fin n → Nat) (q : Nat) (hv : 2 ≤ v i) :
    ∃ inv : SpineTuple (constSpace (walkingIsoInDir n i₀)) v i q →
        (constSpace (walkingIsoInDir n i₀)).obj v q,
      (∀ x, inv (segalSpineMap (constSpace (walkingIsoInDir n i₀)) v i q x) = x) ∧
      (∀ t, segalSpineMap (constSpace (walkingIsoInDir n i₀)) v i q (inv t) = t) := by
  have u1 := updateDim_ne v i i₀ 1 hi
  have u0 := updateDim_ne v i i₀ 0 hi
  have key : ∀ (T : SpineTuple (constSpace (walkingIsoInDir n i₀)) v i q) (K : Nat) (hK : K < v i)
      (s : Fin (updateDim v i 1 i₀ + 1)),
      T.edge ⟨K, hK⟩ s = T.edge ⟨0, by omega⟩ s := by
    intro T K
    induction K with
    | zero => intro _ _; rfl
    | succ K ih =>
      intro hK s
      rw [← ih (by omega) s]
      have c := congrFun (T.compat K hK) ⟨s.val, by have := s.isLt; omega⟩
      simp only [constSpace, walkingIsoInDir] at c
      have l1 : T.edge ⟨K, by omega⟩ ((singleDirMapBetween v i face0Map i₀).toFun
          ⟨s.val, by have := s.isLt; omega⟩) = T.edge ⟨K, by omega⟩ s := by
        apply fcongr1; rw [sdb_val_ne _ _ _ _ hi]
      have l2 : T.edge ⟨K + 1, hK⟩ ((singleDirMapBetween v i face1Map i₀).toFun
          ⟨s.val, by have := s.isLt; omega⟩) = T.edge ⟨K + 1, hK⟩ s := by
        apply fcongr1; rw [sdb_val_ne _ _ _ _ hi]
      rw [← l1, ← l2, c]
  refine ⟨fun T => fun t => T.edge ⟨0, by omega⟩ ⟨t.val, by have := t.isLt; omega⟩, ?_, ?_⟩
  · intro x
    funext t
    show x _ = x t
    apply fcongr1
    rw [sdf_val_ne _ _ _ _ hi]
  · intro T
    apply SpineTuple.ext'
    intro k
    funext s
    show T.edge _ _ = T.edge k s
    rw [key T k.val k.isLt s]
    apply fcongr1
    rw [sdf_val_ne _ _ _ _ hi]

theorem p2a (n : Nat) (i₀ : Fin n) :
    IsStrictNFoldSegalSpace (constSpace (walkingIsoInDir n i₀)) := by
  intro v i q hv
  by_cases h : i₀ = i
  · subst h; exact p2a_self i₀ v q hv
  · exact p2a_ne i₀ i h v q hv

theorem part2 : ∀ (n : Nat) (i₀ : Fin n),
    IsStrictNFoldSegalSpace (constSpace (walkingIsoInDir n i₀)) ∧
    (∀ j : Fin n, j ≠ i₀ → IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) j) ∧
    ¬ IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) i₀ :=
  fun n i₀ => ⟨p2a n i₀, fun j hj => p2b n i₀ j hj, p2c n i₀⟩

theorem part4 : ∀ (n : Nat) (i₀ : Fin n),
        let E := walkingIsoInDir n i₀
        let v0 : Fin n → Nat := fun _ => 0
        (¬ ∀ y : (RezkComp E).obj v0 1,
            ∃ x : (constSpace E).obj v0 1, (rezkEta E).toFun v0 1 x = y) ∧
        ¬ IsSimpliciallyContractible (spaceAt (constSpace E) v0) ∧
        IsSimpliciallyContractible (spaceAt (RezkComp E) v0) :=
  fun n i₀ => ⟨p4a n i₀, p4b n i₀, p4c n i₀⟩

/-! ## Part 1a: RezkComp X is complete in every direction -/

theorem prismPt_ext {n : Nat} {V : Fin n → Nat} {q : Nat} {w : Fin n → Nat}
    {p p' : (rezkPrism V q).obj w}
    (h1 : ∀ j t, ((p j).1.toFun t).val = ((p' j).1.toFun t).val)
    (h2 : ∀ j t, ((p j).2 t).val = ((p' j).2 t).val) : p = p' := by
  funext j
  have a : (p j).1 = (p' j).1 := SimplexMap.ext' (h1 j)
  have b : (p j).2 = (p' j).2 := funext fun t => Fin.ext (h2 j t)
  show ((p j).1, (p j).2) = ((p' j).1, (p' j).2)
  rw [a, b]

def adjP {n : Nat} (v : Fin n → Nat) (i : Fin n) (m : Nat) (w : Fin n → Nat)
    (p1 : ∀ j, SimplexMap (w j) (updateDim v i m j)) :
    ∀ j, SimplexMap (w j) (updateDim v i (w i) j) := fun j =>
  { toFun := fun t => ⟨if j = i then t.val else ((p1 j).toFun t).val, by
      by_cases h : j = i
      · subst h; rw [if_pos rfl, updateDim_self]; exact t.isLt
      · have := ((p1 j).toFun t).isLt
        have e1 := updateDim_ne v i j m h
        have e2 := updateDim_ne v i j (w i) h
        rw [if_neg h]; omega⟩
    mono := fun a b hab => by
      by_cases h : j = i
      · simp only [h, if_true]; exact hab
      · simp only [h, if_false]; exact (p1 j).mono a b hab }

theorem adjP_self {n : Nat} (v : Fin n → Nat) (i : Fin n) (m : Nat) (w : Fin n → Nat)
    (p1 : ∀ j, SimplexMap (w j) (updateDim v i m j)) (t : Fin (w i + 1)) :
    ((adjP v i m w p1 i).toFun t).val = t.val := by simp [adjP]

theorem adjP_ne {n : Nat} (v : Fin n → Nat) (i j : Fin n) (h : j ≠ i) (m : Nat) (w : Fin n → Nat)
    (p1 : ∀ j, SimplexMap (w j) (updateDim v i m j)) (t : Fin (w j + 1)) :
    ((adjP v i m w p1 j).toFun t).val = ((p1 j).toFun t).val := by simp [adjP, h]

def betaH {q m a b : Nat} (ε : SimplexMap q 1) (α : Fin (m + 1) → Bool) (hb : b = m)
    (pa : SimplexMap a b) (s : Fin (a + 1) → Fin (q + 1)) : Fin (a + 1) → Bool :=
  fun t => if (ε.toFun (s t)).val = 0 then false
    else α ⟨(pa.toFun t).val, by have := (pa.toFun t).isLt; omega⟩

def HPat {n : Nat} (X : MultiSSet n) (v : Fin n → Nat) (i : Fin n) (q : Nat)
    (ε : SimplexMap q 1) (P : IsoProbe (RezkComp X) v i q) (m : Nat) (α : Fin (m + 1) → Bool) :
    (RezkComp X).obj (updateDim v i m) q where
  toFun := fun w p =>
    (P.atDeg (w i) (betaH ε α (updateDim_self v i m) (p i).1 (p i).2)).toFun w
      (fun j => (adjP v i m w (fun j => (p j).1) j, (p j).2))
  nat := fun {w w'} f p => by
    have hb : betaH ε α (updateDim_self v i m) (SimplexMap.comp (p i).1 (f i))
        (fun t => (p i).2 ((f i).toFun t)) =
        fun t => betaH ε α (updateDim_self v i m) (p i).1 (p i).2 ((f i).toFun t) := rfl
    show (P.atDeg (w' i) (betaH ε α (updateDim_self v i m) (SimplexMap.comp (p i).1 (f i))
        (fun t => (p i).2 ((f i).toFun t)))).toFun w' _ = _
    rw [hb, P.nat (f i)]
    refine Eq.trans ?_ ((P.atDeg (w i) (betaH ε α (updateDim_self v i m) (p i).1 (p i).2)).nat f
      (fun j => (adjP v i m w (fun j => (p j).1) j, (p j).2)))
    show (P.atDeg (w i) _).toFun w' _ = (P.atDeg (w i) _).toFun w' _
    congr 1
    apply prismPt_ext
    · intro j t
      dsimp only [SimplexMap.comp, rezkPrism]
      by_cases h : j = i
      · subst h
        rw [sdb_val_self _ _ _ _ (by have := t.isLt; rw [adjP_self]; exact this), adjP_self v j m w]
        exact congrArg (fun x => ((f j).toFun x).val) (Fin.ext (by dsimp only; rw [adjP_self]))
      · rw [sdb_val_ne _ _ _ _ h, adjP_ne _ _ _ h, adjP_ne _ _ _ h]
    · intro j t; rfl

def HP {n : Nat} (X : MultiSSet n) (v : Fin n → Nat) (i : Fin n) (q : Nat)
    (ε : SimplexMap q 1) (P : IsoProbe (RezkComp X) v i q) : IsoProbe (RezkComp X) v i q where
  atDeg := fun m α => HPat X v i q ε P m α
  nat := fun {m' m} f α => by
    apply MultiSSetHom.ext'
    intro w p
    show (P.atDeg (w i) _).toFun w _ = (P.atDeg (w i) _).toFun w _
    have hβ : betaH ε (fun t => α (f.toFun t)) (updateDim_self v i m') (p i).1 (p i).2 =
        betaH ε α (updateDim_self v i m)
          (SimplexMap.comp (singleDirMapBetween v i f i) (p i).1)
          (fun t => (SimplexMap.id q).toFun ((p i).2 t)) := by
      funext t
      unfold betaH
      dsimp only [SimplexMap.comp, SimplexMap.id]
      by_cases hc : (ε.toFun ((p i).2 t)).val = 0
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
        apply fcongr1
        dsimp only
        rw [sdb_val_self _ _ _ _ (by have := ((p i).1.toFun t).isLt; have := updateDim_self v i m'; omega)]
    rw [hβ]
    congr 1
    apply prismPt_ext
    · intro j t
      by_cases h : j = i
      · subst h; rw [adjP_self, adjP_self]
      · rw [adjP_ne _ _ _ h, adjP_ne _ _ _ h]
        dsimp only [SimplexMap.comp]
        rw [sdb_val_ne _ _ _ _ h]
    · intro j t; rfl

def constFalse (m : Nat) : Fin (m + 1) → Bool := fun _ => false

theorem part1a {n : Nat} (X : MultiSSet n) (i : Fin n) : IsCompleteAtSpace (RezkComp X) i := by
  intro v
  refine ⟨{ toFun := fun q P => P.atDeg 0 (constFalse 0), nat := fun _ _ => rfl }, ⟨?_⟩, ⟨?_⟩⟩
  · apply trivHtpy
    intro q x
    apply MultiSSetHom.ext'
    intro w p
    show x.toFun w _ = x.toFun w p
    congr 1
    apply prismPt_ext
    · intro j t
      dsimp only [SimplexMap.comp]
      by_cases h : j = i
      · subst h
        rw [sdb_val_self _ _ _ _ (by have := ((p j).1.toFun t).isLt; have := updateDim_self v j 0; omega)]
        have := ((p j).1.toFun t).isLt; have := updateDim_self v j 0
        simp [degen0Map]; omega
      · rw [sdb_val_ne _ _ _ _ h]
    · intro j t; rfl
  · exact
    { homotopy := fun q ε P => HP X v i q ε P
      nat := fun {q' q} θ ε P => by
        apply IsoProbe.ext'
        intro m α
        apply MultiSSetHom.ext'
        intro w p
        rfl
      at0 := fun q P => by
        apply IsoProbe.ext'
        intro m α
        apply MultiSSetHom.ext'
        intro w p
        show (P.atDeg (w i) _).toFun w _ = (P.atDeg 0 (constFalse 0)).toFun w _
        have hβ : betaH (constDelta1 false q) α (updateDim_self v i m) (p i).1 (p i).2 =
            fun t => constFalse 0 ((degen0Map (w i)).toFun t) := by
          funext t; simp [betaH, constDelta1, constFalse]
        rw [hβ, P.nat (degen0Map (w i)) (constFalse 0)]
        show (P.atDeg 0 (constFalse 0)).toFun w _ = (P.atDeg 0 (constFalse 0)).toFun w _
        congr 1
        apply prismPt_ext
        · intro j t
          dsimp only [SimplexMap.comp]
          by_cases h : j = i
          · subst h
            rw [sdb_val_self _ _ _ _ (by rw [adjP_self]; exact t.isLt),
              sdb_val_self _ _ _ _ (by have := ((p j).1.toFun t).isLt; have := updateDim_self v j m; omega)]
            rfl
          · rw [sdb_val_ne _ _ _ _ h, sdb_val_ne _ _ _ _ h, adjP_ne _ _ _ h]
        · intro j t; rfl
      at1 := fun q P => by
        apply IsoProbe.ext'
        intro m α
        apply MultiSSetHom.ext'
        intro w p
        show (P.atDeg (w i) _).toFun w _ = (P.atDeg m α).toFun w p
        let fc : SimplexMap (w i) m :=
          { toFun := fun t => ⟨((p i).1.toFun t).val,
              by have := ((p i).1.toFun t).isLt; have := updateDim_self v i m; omega⟩
            mono := fun a b h => (p i).1.mono a b h }
        have hβ : betaH (constDelta1 true q) α (updateDim_self v i m) (p i).1 (p i).2 =
            fun t => α (fc.toFun t) := by
          funext t; simp [betaH, constDelta1, fc]
        rw [hβ, P.nat fc α]
        show (P.atDeg m α).toFun w _ = (P.atDeg m α).toFun w p
        congr 1
        apply prismPt_ext
        · intro j t
          dsimp only [SimplexMap.comp]
          by_cases h : j = i
          · subst h
            rw [sdb_val_self _ _ _ _ (by rw [adjP_self]; exact t.isLt)]
            show ((p j).1.toFun _).val = _
            exact congrArg (fun x => ((p j).1.toFun x).val) (Fin.ext (by dsimp only; rw [adjP_self]))
          · rw [sdb_val_ne _ _ _ _ h, adjP_ne _ _ _ h]
        · intro j t; rfl }

/-! ## Collapse lemma infrastructure -/

theorem ud_lt_self {n : Nat} {w : Fin n → Nat} {i j : Fin n} {k : Nat} (h : j = i)
    (t : Fin (updateDim w i k j + 1)) : t.val < k + 1 := by
  subst h; have := t.isLt; have := updateDim_self w j k; omega

theorem ud_lt_ne {n : Nat} {w : Fin n → Nat} {i j : Fin n} {k : Nat} (h : ¬ j = i)
    (t : Fin (updateDim w i k j + 1)) : t.val < w j + 1 := by
  have := t.isLt; have := updateDim_ne w i j k h; omega

def repl {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i : Fin n) (k : Nat)
    (p : (rezkPrism V q).obj w) (r1 : SimplexMap k (V i)) (r2 : Fin (k + 1) → Fin (q + 1)) :
    (rezkPrism V q).obj (updateDim w i k) := fun j =>
  ({ toFun := fun t => ⟨if h : j = i then (r1.toFun ⟨t.val, ud_lt_self h t⟩).val
        else ((p j).1.toFun ⟨t.val, ud_lt_ne h t⟩).val, by
          split
          · rename_i h; subst h; exact (r1.toFun _).isLt
          · exact ((p j).1.toFun _).isLt⟩
     mono := fun a b hab => by
       by_cases h : j = i
       · subst h; simp only; exact r1.mono _ _ hab
       · simp only [dif_neg h]; exact (p j).1.mono _ _ hab },
   fun t => if h : j = i then r2 ⟨t.val, ud_lt_self h t⟩ else (p j).2 ⟨t.val, ud_lt_ne h t⟩)

theorem repl_s1 {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i : Fin n) (k : Nat)
    (p : (rezkPrism V q).obj w) (r1 : SimplexMap k (V i)) (r2 : Fin (k + 1) → Fin (q + 1))
    (t : Fin (updateDim w i k i + 1)) :
    ((repl w i k p r1 r2 i).1.toFun t).val = (r1.toFun ⟨t.val, ud_lt_self rfl t⟩).val := by
  simp [repl]

theorem repl_s2 {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i : Fin n) (k : Nat)
    (p : (rezkPrism V q).obj w) (r1 : SimplexMap k (V i)) (r2 : Fin (k + 1) → Fin (q + 1))
    (t : Fin (updateDim w i k i + 1)) :
    (repl w i k p r1 r2 i).2 t = r2 ⟨t.val, ud_lt_self rfl t⟩ := by
  simp [repl]

theorem repl_n1 {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i j : Fin n) (h : ¬ j = i)
    (k : Nat) (p : (rezkPrism V q).obj w) (r1 : SimplexMap k (V i)) (r2 : Fin (k + 1) → Fin (q + 1))
    (t : Fin (updateDim w i k j + 1)) :
    ((repl w i k p r1 r2 j).1.toFun t).val = ((p j).1.toFun ⟨t.val, ud_lt_ne h t⟩).val := by
  simp [repl, h]

theorem repl_n2 {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i j : Fin n) (h : ¬ j = i)
    (k : Nat) (p : (rezkPrism V q).obj w) (r1 : SimplexMap k (V i)) (r2 : Fin (k + 1) → Fin (q + 1))
    (t : Fin (updateDim w i k j + 1)) :
    (repl w i k p r1 r2 j).2 t = (p j).2 ⟨t.val, ud_lt_ne h t⟩ := by
  simp [repl, h]

/-- pulling back a replaced prism point along a single-direction map -/
theorem sdb_repl {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i : Fin n) {m m' : Nat}
    (f : SimplexMap m' m) (p : (rezkPrism V q).obj w) (r1 : SimplexMap m (V i))
    (r2 : Fin (m + 1) → Fin (q + 1)) :
    (rezkPrism V q).map (singleDirMapBetween w i f) (repl w i m p r1 r2) =
      repl w i m' p (SimplexMap.comp r1 f) (fun t => r2 (f.toFun t)) := by
  apply prismPt_ext
  · intro j t
    dsimp only [rezkPrism, SimplexMap.comp]
    by_cases h : j = i
    · subst h
      rw [repl_s1, repl_s1]
      dsimp only [SimplexMap.comp]
      apply congrArg (fun x => (r1.toFun x).val)
      apply Fin.ext
      rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
    · rw [repl_n1 _ _ _ h, repl_n1 _ _ _ h]
      apply congrArg (fun x => ((p j).1.toFun x).val)
      apply Fin.ext
      show ((singleDirMapBetween w i f j).toFun t).val = t.val
      rw [sdb_val_ne _ _ _ _ h]
  · intro j t
    dsimp only [rezkPrism]
    by_cases h : j = i
    · subst h
      rw [repl_s2, repl_s2]
      apply congrArg (fun x => (r2 x).val)
      apply Fin.ext
      rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
    · rw [repl_n2 _ _ _ h, repl_n2 _ _ _ h]
      apply congrArg (fun x => ((p j).2 x).val)
      apply Fin.ext
      show ((singleDirMapBetween w i f j).toFun t).val = t.val
      rw [sdb_val_ne _ _ _ _ h]

/-- pulling back along a single-direction map from a base -/
theorem sdf_repl {n : Nat} {V : Fin n → Nat} {q : Nat} (w : Fin n → Nat) (i : Fin n) {k : Nat}
    (g : SimplexMap k (w i)) (R : (rezkPrism V q).obj w) :
    (rezkPrism V q).map (singleDirMapFrom w i g) R =
      repl w i k R (SimplexMap.comp (R i).1 g) (fun t => (R i).2 (g.toFun t)) := by
  apply prismPt_ext
  · intro j t
    dsimp only [rezkPrism, SimplexMap.comp]
    by_cases h : j = i
    · subst h
      rw [repl_s1]
      dsimp only [SimplexMap.comp]
      apply congrArg (fun x => ((R j).1.toFun x).val)
      apply Fin.ext
      rw [sdf_val_self _ _ _ _ (ud_lt_self rfl t)]
    · rw [repl_n1 _ _ _ h]
      apply congrArg (fun x => ((R j).1.toFun x).val)
      apply Fin.ext
      rw [sdf_val_ne _ _ _ _ h]
  · intro j t
    dsimp only [rezkPrism]
    by_cases h : j = i
    · subst h
      rw [repl_s2]
      apply congrArg (fun x => ((R j).2 x).val)
      apply Fin.ext
      rw [sdf_val_self _ _ _ _ (ud_lt_self rfl t)]
    · rw [repl_n2 _ _ _ h]
      apply congrArg (fun x => ((R j).2 x).val)
      apply Fin.ext
      rw [sdf_val_ne _ _ _ _ h]

def cmap (m : Nat) {N : Nat} (a : Fin (N + 1)) : SimplexMap m N where
  toFun := fun _ => a
  mono := fun _ _ _ => Nat.le_refl _

/-- probes are constant when the space is complete -/
theorem probe_pc {n : Nat} (X : MultiSSet n) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace X) i) (u : Fin n → Nat)
    (P : IsoProbe (constSpace X) u i 0) (m : Nat) (β1 β2 : Fin (m + 1) → Bool) :
    P.atDeg m β1 = P.atDeg m β2 := by
  obtain ⟨g, _, ⟨H⟩⟩ := hc u
  have e := htpy_eq0 H (fun _ => rfl) P
  have a1 := congrArg (fun Q => Q.atDeg m β1) e
  have a2 := congrArg (fun Q => Q.atDeg m β2) e
  exact a1.symm.trans a2

/-- the vertical probe of a prism map -/
def vprobe {n : Nat} {V : Fin n → Nat} {q : Nat} (X : MultiSSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) X) (w : Fin n → Nat) (i : Fin n)
    (p : (rezkPrism V q).obj w) (a : Fin (V i + 1)) (x y : Fin (q + 1)) :
    IsoProbe (constSpace X) w i 0 where
  atDeg := fun m β => ψ.toFun (updateDim w i m)
    (repl w i m p (cmap m a) (fun t => if β t then y else x))
  nat := fun {m' m} f β => by
    show _ = X.map _ _
    rw [← ψ.nat, sdb_repl]
    rfl

theorem vert_pc {n : Nat} {V : Fin n → Nat} {q : Nat} (X : MultiSSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) X) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace X) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (a : Fin (V i + 1)) (x y : Fin (q + 1)) (m : Nat)
    (β1 β2 : Fin (m + 1) → Bool) :
    ψ.toFun (updateDim w i m) (repl w i m p (cmap m a) (fun t => if β1 t then y else x)) =
    ψ.toFun (updateDim w i m) (repl w i m p (cmap m a) (fun t => if β2 t then y else x)) :=
  probe_pc X i hc w (vprobe X ψ w i p a x y) m β1 β2

/-- Segal injectivity -/
theorem segal_inj {n : Nat} (S : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n)
    (hw : 2 ≤ w i) (x x' : S.obj w)
    (h : ∀ k : Fin (w i), S.map (singleDirMapFrom w i (spineMap (w i) k)) x =
      S.map (singleDirMapFrom w i (spineMap (w i) k)) x') : x = x' := by
  rw [← S.segal_left_inv w i hw x, ← S.segal_left_inv w i hw x']
  congr 1
  apply SpineTuple.ext'
  intro k
  exact h k

theorem repl_congr {n : Nat} {V : Fin n → Nat} {q : Nat} {w : Fin n → Nat} {i : Fin n} {k : Nat}
    {R R' : (rezkPrism V q).obj w} {r1 r1' : SimplexMap k (V i)} {r2 r2' : Fin (k + 1) → Fin (q + 1)}
    (hR : ∀ j, ¬ j = i → ∀ t, ((R j).1.toFun t).val = ((R' j).1.toFun t).val ∧ ((R j).2 t).val = ((R' j).2 t).val)
    (h1 : ∀ t, (r1.toFun t).val = (r1'.toFun t).val) (h2 : ∀ t, (r2 t).val = (r2' t).val) :
    repl w i k R r1 r2 = repl w i k R' r1' r2' := by
  apply prismPt_ext
  · intro j t
    by_cases h : j = i
    · subst h; rw [repl_s1, repl_s1]; exact h1 _
    · rw [repl_n1 _ _ _ h, repl_n1 _ _ _ h]; exact (hR j h _).1
  · intro j t
    by_cases h : j = i
    · subst h; rw [repl_s2, repl_s2]; exact h2 _
    · rw [repl_n2 _ _ _ h, repl_n2 _ _ _ h]; exact (hR j h _).2

theorem repl_off {n : Nat} {V : Fin n → Nat} {q : Nat} {w : Fin n → Nat} {i : Fin n} {k : Nat}
    (p : (rezkPrism V q).obj w) (r1 r1' : SimplexMap k (V i)) (r2 r2' : Fin (k + 1) → Fin (q + 1)) :
    ∀ j, ¬ j = i → ∀ t, (((repl w i k p r1 r2) j).1.toFun t).val = (((repl w i k p r1' r2') j).1.toFun t).val ∧
      (((repl w i k p r1 r2) j).2 t).val = (((repl w i k p r1' r2') j).2 t).val := by
  intro j h t
  rw [repl_n1 _ _ _ h, repl_n1 _ _ _ h, repl_n2 _ _ _ h, repl_n2 _ _ _ h]
  exact ⟨rfl, rfl⟩

def smk3 {N : Nat} (a b c : Fin (N + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) : SimplexMap 2 N where
  toFun := fun t => if t.val = 0 then a else if t.val = 1 then b else c
  mono := fun s t hst => by
    have := s.isLt; have := t.isLt
    by_cases h0 : s.val = 0 <;> by_cases h1 : s.val = 1 <;>
      by_cases h2 : t.val = 0 <;> by_cases h3 : t.val = 1 <;> simp [h0, h1, h2, h3] <;> omega

def smk2 {N : Nat} (a b : Fin (N + 1)) (hab : a.val ≤ b.val) : SimplexMap 1 N where
  toFun := fun t => if t.val = 0 then a else b
  mono := fun s t hst => by
    have := s.isLt; have := t.isLt
    by_cases h0 : s.val = 0 <;> by_cases h2 : t.val = 0 <;> simp [h0, h2] <;> omega

def tri3 {q : Nat} (x y z : Fin (q + 1)) : Fin 3 → Fin (q + 1) :=
  fun t => if t.val = 0 then x else if t.val = 1 then y else z

def pr2 {q : Nat} (x y : Fin (q + 1)) : Fin 2 → Fin (q + 1) := fun t => if t.val = 0 then x else y

def d1map : SimplexMap 1 2 where
  toFun := fun t => if t.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  mono := fun s t hst => by
    have := s.isLt; have := t.isLt
    by_cases h0 : s.val = 0 <;> by_cases h2 : t.val = 0 <;> simp [h0, h2] <;> omega

theorem smk3_at {N : Nat} (a b c : Fin (N + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
    (s : Fin 3) (K : Nat) (h : s.val = K) :
    (smk3 a b c hab hbc).toFun s = if K = 0 then a else if K = 1 then b else c := by subst h; rfl

theorem smk2_at {N : Nat} (a b : Fin (N + 1)) (hab : a.val ≤ b.val)
    (s : Fin 2) (K : Nat) (h : s.val = K) :
    (smk2 a b hab).toFun s = if K = 0 then a else b := by subst h; rfl

theorem tri3_at {q : Nat} (x y z : Fin (q + 1)) (s : Fin 3) (K : Nat) (h : s.val = K) :
    tri3 x y z s = if K = 0 then x else if K = 1 then y else z := by subst h; rfl

theorem pr2_at {q : Nat} (x y : Fin (q + 1)) (s : Fin 2) (K : Nat) (h : s.val = K) :
    pr2 x y s = if K = 0 then x else y := by subst h; rfl

theorem d1map_val (t : Fin 2) : (d1map.toFun t).val = if t.val = 0 then 0 else 2 := by
  unfold d1map; dsimp only; split <;> rfl

theorem fin2_cases (t : Fin 2) : t.val = 0 ∨ t.val = 1 := by have := t.isLt; omega

theorem triA {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (a0 a1 : Fin (V i + 1)) (h01 : a0.val ≤ a1.val) (x y z : Fin (q + 1)) :
    ψ.toFun (updateDim w i 1) (repl w i 1 p (smk2 a0 a1 h01) (pr2 x z)) =
    ψ.toFun (updateDim w i 1) (repl w i 1 p (smk2 a0 a1 h01) (pr2 y z)) := by
  let A := smk3 a0 a0 a1 (Nat.le_refl _) h01
  have u2 := updateDim_self w i 2
  have key : ψ.toFun (updateDim w i 2) (repl w i 2 p A (tri3 x y z)) =
      ψ.toFun (updateDim w i 2) (repl w i 2 p A (tri3 y y z)) := by
    apply segal_inj S _ i (by omega)
    intro k
    rw [← ψ.nat, ← ψ.nat, sdf_repl, sdf_repl]
    have hk := k.isLt
    by_cases k0 : k.val = 0
    · have e1 : repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z))
          (SimplexMap.comp (repl w i 2 p A (tri3 x y z) i).1 (spineMap (updateDim w i 2 i) k))
          (fun t => (repl w i 2 p A (tri3 x y z) i).2 ((spineMap (updateDim w i 2 i) k).toFun t)) =
          repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z)) (cmap 1 a0)
            (fun t => if decide (t.val ≠ 0) then y else x) := by
        apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
        · intro t
          dsimp only [SimplexMap.comp, cmap]
          rw [repl_s1]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [smk3_at _ _ _ _ _ _ 0 (by simp only []; omega)]; rfl
          · rw [smk3_at _ _ _ _ _ _ 1 (by simp only []; omega)]; rfl
        · intro t
          rw [repl_s2]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [tri3_at _ _ _ _ 0 (by simp only []; omega), ht]; rfl
          · rw [tri3_at _ _ _ _ 1 (by simp only []; omega), ht]; rfl
      have e2 : repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 y y z))
          (SimplexMap.comp (repl w i 2 p A (tri3 y y z) i).1 (spineMap (updateDim w i 2 i) k))
          (fun t => (repl w i 2 p A (tri3 y y z) i).2 ((spineMap (updateDim w i 2 i) k).toFun t)) =
          repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z)) (cmap 1 a0)
            (fun t => if (fun _ => true) t then y else x) := by
        apply repl_congr (repl_off p A A (tri3 y y z) (tri3 x y z))
        · intro t
          dsimp only [SimplexMap.comp, cmap]
          rw [repl_s1]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [smk3_at _ _ _ _ _ _ 0 (by simp only []; omega)]; rfl
          · rw [smk3_at _ _ _ _ _ _ 1 (by simp only []; omega)]; rfl
        · intro t
          rw [repl_s2]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [tri3_at _ _ _ _ 0 (by simp only []; omega)]; rfl
          · rw [tri3_at _ _ _ _ 1 (by simp only []; omega)]; rfl
      rw [e1, e2]
      exact vert_pc S.toMultiSSet ψ i hc (updateDim w i 2) (repl w i 2 p A (tri3 x y z)) a0 x y 1
        (fun t => decide (t.val ≠ 0)) (fun _ => true)
    · congr 1
      apply repl_congr (repl_off p A A (tri3 x y z) (tri3 y y z))
      · intro t
        dsimp only [SimplexMap.comp]
        rw [repl_s1, repl_s1]
      · intro t
        rw [repl_s2, repl_s2]
        have := spine_val (updateDim w i 2 i) k t
        rcases fin2_cases t with ht | ht
        · rw [tri3_at _ _ _ _ 1 (by simp only []; omega), tri3_at _ _ _ _ 1 (by simp only []; omega)]; rfl
        · rw [tri3_at _ _ _ _ 2 (by simp only []; omega), tri3_at _ _ _ _ 2 (by simp only []; omega)]; rfl
  have f1 := congrArg (S.map (singleDirMapBetween w i d1map)) key
  rw [← ψ.nat, ← ψ.nat, sdb_repl, sdb_repl] at f1
  have g : ∀ u : Fin (q + 1), repl w i 1 p (SimplexMap.comp A d1map) (fun t => tri3 u y z (d1map.toFun t)) =
      repl w i 1 p (smk2 a0 a1 h01) (pr2 u z) := by
    intro u
    apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
    · intro t
      dsimp only [SimplexMap.comp]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 0 ht]; rfl
      · rw [smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 1 ht]; rfl
    · intro t
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 1 ht]; rfl
  rw [g x, g y] at f1
  exact f1

theorem triB {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (a0 a1 : Fin (V i + 1)) (h01 : a0.val ≤ a1.val) (x y z : Fin (q + 1)) :
    ψ.toFun (updateDim w i 1) (repl w i 1 p (smk2 a0 a1 h01) (pr2 x y)) =
    ψ.toFun (updateDim w i 1) (repl w i 1 p (smk2 a0 a1 h01) (pr2 x z)) := by
  let A := smk3 a0 a1 a1 h01 (Nat.le_refl _)
  have u2 := updateDim_self w i 2
  have key : ψ.toFun (updateDim w i 2) (repl w i 2 p A (tri3 x y z)) =
      ψ.toFun (updateDim w i 2) (repl w i 2 p A (tri3 x y y)) := by
    apply segal_inj S _ i (by omega)
    intro k
    rw [← ψ.nat, ← ψ.nat, sdf_repl, sdf_repl]
    have hk := k.isLt
    by_cases k0 : k.val = 0
    · congr 1
      apply repl_congr (repl_off p A A (tri3 x y z) (tri3 x y y))
      · intro t
        dsimp only [SimplexMap.comp]
        rw [repl_s1, repl_s1]
      · intro t
        rw [repl_s2, repl_s2]
        have := spine_val (updateDim w i 2 i) k t
        rcases fin2_cases t with ht | ht
        · rw [tri3_at _ _ _ _ 0 (by simp only []; omega), tri3_at _ _ _ _ 0 (by simp only []; omega)]; rfl
        · rw [tri3_at _ _ _ _ 1 (by simp only []; omega), tri3_at _ _ _ _ 1 (by simp only []; omega)]; rfl
    · have e1 : repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z))
          (SimplexMap.comp (repl w i 2 p A (tri3 x y z) i).1 (spineMap (updateDim w i 2 i) k))
          (fun t => (repl w i 2 p A (tri3 x y z) i).2 ((spineMap (updateDim w i 2 i) k).toFun t)) =
          repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z)) (cmap 1 a1)
            (fun t => if decide (t.val ≠ 0) then z else y) := by
        apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
        · intro t
          dsimp only [SimplexMap.comp, cmap]
          rw [repl_s1]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [smk3_at _ _ _ _ _ _ 1 (by simp only []; omega)]; rfl
          · rw [smk3_at _ _ _ _ _ _ 2 (by simp only []; omega)]; rfl
        · intro t
          rw [repl_s2]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [tri3_at _ _ _ _ 1 (by simp only []; omega), ht]; rfl
          · rw [tri3_at _ _ _ _ 2 (by simp only []; omega), ht]; rfl
      have e2 : repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y y))
          (SimplexMap.comp (repl w i 2 p A (tri3 x y y) i).1 (spineMap (updateDim w i 2 i) k))
          (fun t => (repl w i 2 p A (tri3 x y y) i).2 ((spineMap (updateDim w i 2 i) k).toFun t)) =
          repl (updateDim w i 2) i 1 (repl w i 2 p A (tri3 x y z)) (cmap 1 a1)
            (fun t => if (fun _ => false) t then z else y) := by
        apply repl_congr (repl_off p A A (tri3 x y y) (tri3 x y z))
        · intro t
          dsimp only [SimplexMap.comp, cmap]
          rw [repl_s1]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [smk3_at _ _ _ _ _ _ 1 (by simp only []; omega)]; rfl
          · rw [smk3_at _ _ _ _ _ _ 2 (by simp only []; omega)]; rfl
        · intro t
          rw [repl_s2]
          have := spine_val (updateDim w i 2 i) k t
          rcases fin2_cases t with ht | ht
          · rw [tri3_at _ _ _ _ 1 (by simp only []; omega)]; rfl
          · rw [tri3_at _ _ _ _ 2 (by simp only []; omega)]; rfl
      rw [e1, e2]
      exact vert_pc S.toMultiSSet ψ i hc (updateDim w i 2) (repl w i 2 p A (tri3 x y z)) a1 y z 1
        (fun t => decide (t.val ≠ 0)) (fun _ => false)
  have f1 := congrArg (S.map (singleDirMapBetween w i d1map)) key
  rw [← ψ.nat, ← ψ.nat, sdb_repl, sdb_repl] at f1
  have g : ∀ u : Fin (q + 1), repl w i 1 p (SimplexMap.comp A d1map) (fun t => tri3 x y u (d1map.toFun t)) =
      repl w i 1 p (smk2 a0 a1 h01) (pr2 x u) := by
    intro u
    apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
    · intro t
      dsimp only [SimplexMap.comp]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 0 ht]; rfl
      · rw [smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 1 ht]; rfl
    · intro t
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 1 ht]; rfl
  rw [g z, g y] at f1
  exact f1.symm

theorem edge_collapse {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (r1 : SimplexMap 1 (V i)) (r2 : Fin 2 → Fin (q + 1)) :
    ψ.toFun (updateDim w i 1) (repl w i 1 p r1 r2) =
    ψ.toFun (updateDim w i 1) (repl w i 1 p r1 (fun _ => 0)) := by
  have h01 := r1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have e : ∀ s : Fin 2 → Fin (q + 1), repl w i 1 p r1 s =
      repl w i 1 p (smk2 (r1.toFun ⟨0, by omega⟩) (r1.toFun ⟨1, by omega⟩) h01)
        (pr2 (s ⟨0, by omega⟩) (s ⟨1, by omega⟩)) := by
    intro s
    apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
    · intro t
      rcases fin2_cases t with ht | ht
      · rw [smk2_at _ _ _ _ 0 ht]; exact congrArg (fun x => (r1.toFun x).val) (Fin.ext ht)
      · rw [smk2_at _ _ _ _ 1 ht]; exact congrArg (fun x => (r1.toFun x).val) (Fin.ext ht)
    · intro t
      rcases fin2_cases t with ht | ht
      · rw [pr2_at _ _ _ 0 ht]; exact congrArg (fun x => (s x).val) (Fin.ext ht)
      · rw [pr2_at _ _ _ 1 ht]; exact congrArg (fun x => (s x).val) (Fin.ext ht)
  rw [e r2, e (fun _ => 0)]
  rw [triA S ψ i hc w p _ _ h01 (r2 ⟨0, by omega⟩) 0 (r2 ⟨1, by omega⟩)]
  exact triB S ψ i hc w p _ _ h01 0 (r2 ⟨1, by omega⟩) 0

theorem vertex_collapse {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (r1 : SimplexMap 0 (V i)) (r2 : Fin 1 → Fin (q + 1)) :
    ψ.toFun (updateDim w i 0) (repl w i 0 p r1 r2) =
    ψ.toFun (updateDim w i 0) (repl w i 0 p r1 (fun _ => 0)) := by
  have e : ∀ (b : Bool), repl w i 0 p r1 (if b then r2 else fun _ => 0) =
      repl w i 0 p (cmap 0 (r1.toFun ⟨0, by omega⟩))
        (fun t => if (fun _ => b) t then r2 ⟨0, by omega⟩ else 0) := by
    intro b
    apply repl_congr (fun j h t => ⟨rfl, rfl⟩)
    · intro t
      have : t.val = 0 := by have := t.isLt; omega
      exact congrArg (fun x => (r1.toFun x).val) (Fin.ext this)
    · intro t
      have : t.val = 0 := by have := t.isLt; omega
      cases b
      · rfl
      · exact congrArg (fun x => (r2 x).val) (Fin.ext this)
  have e1 := e true
  have e2 := e false
  simp only [if_true, Bool.false_eq_true, if_false] at e1 e2
  rw [e1, e2]
  exact vert_pc S.toMultiSSet ψ i hc w p _ 0 _ 0 (fun _ => true) (fun _ => false)

def zeroI {n : Nat} {V : Fin n → Nat} {q : Nat} {w : Fin n → Nat} (i : Fin n)
    (p : (rezkPrism V q).obj w) : (rezkPrism V q).obj w :=
  fun j => ((p j).1, fun t => if j = i then 0 else (p j).2 t)

def castM {n : Nat} (w : Fin n → Nat) (i : Fin n) (k : Nat) (hk : w i = k) :
    ∀ j, SimplexMap (w j) (updateDim w i k j) := fun j =>
  { toFun := fun t => ⟨t.val, by
      have := t.isLt
      by_cases h : j = i
      · subst h; have := updateDim_self w j k; omega
      · have := updateDim_ne w i j k h; omega⟩
    mono := fun _ _ h => h }

theorem small_collapse {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) (k : Nat) (hk : w i = k)
    (E : ∀ r1 r2, ψ.toFun (updateDim w i k) (repl w i k p r1 r2) =
      ψ.toFun (updateDim w i k) (repl w i k p r1 (fun _ => 0))) :
    ψ.toFun w p = ψ.toFun w (zeroI i p) := by
  let c1 : SimplexMap k (V i) :=
    { toFun := fun t => (p i).1.toFun ⟨t.val, by have := t.isLt; omega⟩
      mono := fun a b h => (p i).1.mono _ _ h }
  let c2 : Fin (k + 1) → Fin (q + 1) := fun t => (p i).2 ⟨t.val, by have := t.isLt; omega⟩
  have e1 : (rezkPrism V q).map (castM w i k hk) (repl w i k p c1 c2) = p := by
    apply prismPt_ext
    · intro j t
      dsimp only [rezkPrism, SimplexMap.comp]
      by_cases h : j = i
      · subst h; rw [repl_s1]; rfl
      · rw [repl_n1 _ _ _ h]; rfl
    · intro j t
      dsimp only [rezkPrism]
      by_cases h : j = i
      · subst h; rw [repl_s2]; rfl
      · rw [repl_n2 _ _ _ h]; rfl
  have e2 : (rezkPrism V q).map (castM w i k hk) (repl w i k p c1 (fun _ => 0)) = zeroI i p := by
    apply prismPt_ext
    · intro j t
      dsimp only [rezkPrism, SimplexMap.comp]
      by_cases h : j = i
      · subst h; rw [repl_s1]; rfl
      · rw [repl_n1 _ _ _ h]; rfl
    · intro j t
      dsimp only [rezkPrism, zeroI]
      by_cases h : j = i
      · subst h; rw [repl_s2]; simp
      · rw [repl_n2 _ _ _ h]; simp only [h, if_false]; rfl
  conv => lhs; rw [← e1]
  conv => rhs; rw [← e2]
  rw [ψ.nat, ψ.nat, E]

theorem dir_collapse {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet) (i : Fin n)
    (hc : IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) : ψ.toFun w p = ψ.toFun w (zeroI i p) := by
  by_cases h0 : w i = 0
  · exact small_collapse S ψ i w p 0 h0 (vertex_collapse S ψ i hc w p)
  by_cases h1 : w i = 1
  · exact small_collapse S ψ i w p 1 h1 (edge_collapse S ψ i hc w p)
  apply segal_inj S w i (by omega)
  intro k
  rw [← ψ.nat, ← ψ.nat, sdf_repl, sdf_repl, edge_collapse S ψ i hc w p,
    edge_collapse S ψ i hc w (zeroI i p)]
  congr 1
  apply repl_congr
  · intro j h t; simp [zeroI, h]
  · intro t; rfl
  · intro t; rfl

def zeroUpTo {n : Nat} {V : Fin n → Nat} {q : Nat} {w : Fin n → Nat} (k : Nat)
    (p : (rezkPrism V q).obj w) : (rezkPrism V q).obj w :=
  fun j => ((p j).1, fun t => if j.val < k then 0 else (p j).2 t)

theorem full_collapse {n : Nat} {V : Fin n → Nat} {q : Nat} (S : StrictNFoldSegalSet n)
    (ψ : MultiSSetHom n (rezkPrism V q) S.toMultiSSet)
    (hc : ∀ i, IsCompleteAtSpace (constSpace S.toMultiSSet) i) (w : Fin n → Nat)
    (p : (rezkPrism V q).obj w) :
    ψ.toFun w p = ψ.toFun w (fun j => ((p j).1, fun _ => 0)) := by
  have step : ∀ k, ψ.toFun w p = ψ.toFun w (zeroUpTo k p) := by
    intro k
    induction k with
    | zero =>
      congr 1
    | succ k ih =>
      rw [ih]
      by_cases hk : k < n
      · rw [dir_collapse S ψ ⟨k, hk⟩ (hc _) w (zeroUpTo k p)]
        congr 1
        apply prismPt_ext
        · intro j t; rfl
        · intro j t
          simp only [zeroI, zeroUpTo]
          by_cases h1 : j.val < k
          · have h2 : j.val < k + 1 := by omega
            have h3 : j ≠ ⟨k, hk⟩ := fun e => by rw [e] at h1; simp at h1
            simp [h1, h2, h3]
          · by_cases h2 : j.val = k
            · have h3 : j = ⟨k, hk⟩ := Fin.ext h2
              simp [h3]
            · have h4 : ¬ j.val < k + 1 := by omega
              have h3 : j ≠ ⟨k, hk⟩ := fun e => h2 (by rw [e])
              simp [h1, h4, h3]
      · congr 1
        apply prismPt_ext
        · intro j t; rfl
        · intro j t
          have := j.isLt
          have h1 : j.val < k := by omega
          have h2 : j.val < k + 1 := by omega
          simp [zeroUpTo, h1, h2]
  rw [step n]
  congr 1
  apply prismPt_ext
  · intro j t; rfl
  · intro j t; simp [zeroUpTo, j.isLt]

/-! ## Part 3 -/

def basePt {n : Nat} (v : Fin n → Nat) (q : Nat) : (rezkPrism v q).obj v :=
  fun j => (SimplexMap.id (v j), fun _ => 0)

theorem part3a (n : Nat) (X : StrictNFoldSegalSet n)
    (hc : ∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i)
    (v : Fin n → Nat) (q : Nat) :
    ∃ inv : (RezkComp X.toMultiSSet).obj v q → (constSpace X.toMultiSSet).obj v q,
      (∀ x, inv ((rezkEta X.toMultiSSet).toFun v q x) = x) ∧
      (∀ y, (rezkEta X.toMultiSSet).toFun v q (inv y) = y) := by
  refine ⟨fun φ => φ.toFun v (basePt v q), ?_, ?_⟩
  · intro x
    exact X.map_id x
  · intro φ
    apply MultiSSetHom.ext'
    intro w p
    show X.map (fun j => (p j).1) (φ.toFun v (basePt v q)) = φ.toFun w p
    rw [← φ.nat, full_collapse X φ hc w p]
    rfl

theorem NFoldSSpaceHom.ext' {n : Nat} {A B : NFoldSSpace n} {F G : NFoldSSpaceHom n A B}
    (h : ∀ v q x, F.toFun v q x = G.toFun v q x) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      have : f = g := funext fun v => funext fun q => funext fun x => h v q x
      subst this; rfl

def compZ {n : Nat} {V : Fin n → Nat} {q : Nat} {X : MultiSSet n} (Z : MultiSSet n)
    (f : NFoldSSpaceHom n (constSpace X) (constSpace Z))
    (φ : MultiSSetHom n (rezkPrism V q) X) : MultiSSetHom n (rezkPrism V q) Z where
  toFun := fun w p => f.toFun w 0 (φ.toFun w p)
  nat := fun g p => by
    show f.toFun _ 0 (φ.toFun _ _) = _
    rw [φ.nat]
    exact f.nat g (SimplexMap.id 0) (φ.toFun _ p)

def invF {n : Nat} (X : MultiSSet n) (Z : StrictNFoldSegalSet n)
    (hc : ∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i)
    (f : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet)) :
    NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet) where
  toFun := fun v q φ => f.toFun v 0 (φ.toFun v (basePt v q))
  nat := fun {v w q' q} g θ φ => by
    show f.toFun w 0 (φ.toFun w _) = Z.map g (f.toFun v 0 (φ.toFun v (basePt v q)))
    have e := f.nat g (SimplexMap.id 0) (φ.toFun v (basePt v q))
    change f.toFun w 0 (X.map g (φ.toFun v (basePt v q))) = Z.map g _ at e
    rw [← e, ← φ.nat]
    have c1 := full_collapse Z (compZ Z.toMultiSSet f φ) hc w
      (fun j => (SimplexMap.comp (SimplexMap.id (v j)) (g j), fun _ => θ.toFun 0))
    have c2 := full_collapse Z (compZ Z.toMultiSSet f φ) hc w
      ((rezkPrism v q).map g (basePt v q))
    exact c1.trans c2.symm

theorem part3b (n : Nat) (X : MultiSSet n) (Z : StrictNFoldSegalSet n)
    (hc : ∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i) :
    ∃ inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
            NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet),
      (∀ g, inv (NFoldSSpaceHom.comp g (rezkEta X)) = g) ∧
      (∀ f, NFoldSSpaceHom.comp (inv f) (rezkEta X) = f) := by
  refine ⟨invF X Z hc, ?_, ?_⟩
  · intro G
    apply NFoldSSpaceHom.ext'
    intro v q φ
    show G.toFun v 0 ((rezkEta X).toFun v 0 (φ.toFun v (basePt v q))) = G.toFun v q φ
    have e := G.nat (fun j => SimplexMap.id (v j)) (vtxMap q) φ
    have h : (RezkComp X).map (fun j => SimplexMap.id (v j)) (vtxMap q) φ =
        (rezkEta X).toFun v 0 (φ.toFun v (basePt v q)) := by
      apply MultiSSetHom.ext'
      intro w p
      show φ.toFun w _ = X.map (fun j => (p j).1) (φ.toFun v (basePt v q))
      rw [← φ.nat]
      rfl
    rw [h] at e
    rw [e]
    exact Z.map_id _
  · intro f
    apply NFoldSSpaceHom.ext'
    intro v q x
    show f.toFun v 0 (X.map (fun j => SimplexMap.id (v j)) x) = f.toFun v q x
    have e := f.nat (fun j => SimplexMap.id (v j)) (vtxMap q) x
    change f.toFun v 0 (X.map (fun j => SimplexMap.id (v j)) x) =
      Z.map (fun j => SimplexMap.id (v j)) (f.toFun v q x) at e
    rw [e]
    exact Z.map_id _

theorem part3 : ((∀ (n : Nat) (X : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i) →
        ∀ (v : Fin n → Nat) (q : Nat),
          ∃ inv : (RezkComp X.toMultiSSet).obj v q → (constSpace X.toMultiSSet).obj v q,
            (∀ x, inv ((rezkEta X.toMultiSSet).toFun v q x) = x) ∧
            (∀ y, (rezkEta X.toMultiSSet).toFun v q (inv y) = y)) ∧
     (∀ (n : Nat) (X : MultiSSet n) (Z : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i) →
        ∃ inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
                NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet),
          (∀ g, inv (NFoldSSpaceHom.comp g (rezkEta X)) = g) ∧
          (∀ f, NFoldSSpaceHom.comp (inv f) (rezkEta X) = f))) :=
  ⟨fun n X hc v q => part3a n X hc v q, fun n X Z hc => part3b n X Z hc⟩

/-! ## Part 1b, step 1: one-dimensional Segal algebra -/

structure Seg1 (Y : SSet) where
  inv : ∀ m : Nat, 2 ≤ m → (Fin m → Y.obj 1) → Y.obj m
  spine : ∀ (m : Nat) (h : 2 ≤ m) (e : Fin m → Y.obj 1),
    (∀ (k : Nat) (hk : k + 1 < m), Y.map face0Map (e ⟨k, by omega⟩) = Y.map face1Map (e ⟨k + 1, hk⟩)) →
    ∀ k, Y.map (spineMap m k) (inv m h e) = e k
  uniq : ∀ (m : Nat), 2 ≤ m → ∀ x x' : Y.obj m,
    (∀ k, Y.map (spineMap m k) x = Y.map (spineMap m k) x') → x = x'

/-- edge map [1] → [L] picking a ≤ b -/
def emap (L : Nat) (a b : Nat) (hab : a ≤ b) (hb : b ≤ L) : SimplexMap 1 L where
  toFun := fun t => if t.val = 0 then ⟨a, by omega⟩ else ⟨b, by omega⟩
  mono := fun s t hst => by
    have := s.isLt; have := t.isLt
    by_cases h0 : s.val = 0 <;> by_cases h2 : t.val = 0 <;> simp [h0, h2] <;> omega

/-- triangle map [2] → [L] picking a ≤ b ≤ c -/
def tmap (L : Nat) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) : SimplexMap 2 L where
  toFun := fun t => if t.val = 0 then ⟨a, by omega⟩ else if t.val = 1 then ⟨b, by omega⟩ else ⟨c, by omega⟩
  mono := fun s t hst => by
    have := s.isLt; have := t.isLt
    by_cases h0 : s.val = 0 <;> by_cases h1 : s.val = 1 <;>
      by_cases h2 : t.val = 0 <;> by_cases h3 : t.val = 1 <;> simp [h0, h1, h2, h3] <;> omega

theorem emap_val (L a b : Nat) (hab : a ≤ b) (hb : b ≤ L) (t : Fin 2) :
    ((emap L a b hab hb).toFun t).val = if t.val = 0 then a else b := by
  unfold emap; dsimp only; split <;> rfl

theorem tmap_val (L a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) (t : Fin 3) :
    ((tmap L a b c hab hbc hc).toFun t).val = if t.val = 0 then a else if t.val = 1 then b else c := by
  unfold tmap; dsimp only; split
  · rfl
  · split <;> rfl

section
variable {Y : SSet} (S : Seg1 Y)

def Seg1.comp (e1 e2 : Y.obj 1) : Y.obj 1 :=
  Y.map d1map (S.inv 2 (Nat.le_refl 2) (fun k => if k.val = 0 then e1 else e2))

def dd0 {Y : SSet} (e : Y.obj 1) : Y.obj 0 := Y.map face0Map e
def dd1 {Y : SSet} (e : Y.obj 1) : Y.obj 0 := Y.map face1Map e
def ss0 {Y : SSet} (x : Y.obj 0) : Y.obj 1 := Y.map (degen0Map 1) x

theorem map_congr' {Y : SSet} {m k : Nat} {f g : SimplexMap m k} (h : ∀ t, (f.toFun t).val = (g.toFun t).val)
    (x : Y.obj k) : Y.map f x = Y.map g x := by
  rw [SimplexMap.ext' h]

theorem map_map {Y : SSet} {a b c : Nat} (f : SimplexMap b c) (g : SimplexMap a b) (x : Y.obj c) :
    Y.map g (Y.map f x) = Y.map (SimplexMap.comp f g) x := (Y.map_comp f g x).symm

/-- any 2-simplex realizes the composite of its spine -/
theorem Seg1.tri (τ : Y.obj 2) :
    S.comp (Y.map (spineMap 2 ⟨0, by omega⟩) τ) (Y.map (spineMap 2 ⟨1, by omega⟩) τ) = Y.map d1map τ := by
  unfold Seg1.comp
  congr 1
  apply S.uniq 2 (Nat.le_refl 2)
  intro k
  rw [S.spine]
  · have := k.isLt
    by_cases h : k.val = 0
    · simp only [h, if_true]; exact congrArg (fun k => Y.map (spineMap 2 k) τ) (Fin.ext h.symm)
    · have h1 : k.val = 1 := by omega
      simp only [h, if_false]; exact congrArg (fun k => Y.map (spineMap 2 k) τ) (Fin.ext h1.symm)
  · intro k hk
    have : k = 0 := by omega
    subst this
    show Y.map face0Map (Y.map (spineMap 2 ⟨0, by omega⟩) τ) =
      Y.map face1Map (Y.map (spineMap 2 ⟨1, by omega⟩) τ)
    rw [map_map, map_map]
    apply map_congr'
    intro t
    simp [SimplexMap.comp, spineMap, face0Map, face1Map]

end

section
variable {Y : SSet} (S : Seg1 Y)

theorem Seg1.tri_gen {L : Nat} (x : Y.obj L) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) :
    S.comp (Y.map (emap L a b hab (by omega)) x) (Y.map (emap L b c hbc hc) x) =
      Y.map (emap L a c (by omega) hc) x := by
  have h := S.tri (Y.map (tmap L a b c hab hbc hc) x)
  rw [map_map, map_map, map_map] at h
  have e1 : SimplexMap.comp (tmap L a b c hab hbc hc) (spineMap 2 ⟨0, by omega⟩) =
      emap L a b hab (by omega) := SimplexMap.ext' fun t => by
    simp only [SimplexMap.comp]; rw [tmap_val, emap_val, spine_val]
    rcases fin2_cases t with ht | ht <;> simp [ht]
  have e2 : SimplexMap.comp (tmap L a b c hab hbc hc) (spineMap 2 ⟨1, by omega⟩) =
      emap L b c hbc hc := SimplexMap.ext' fun t => by
    simp only [SimplexMap.comp]; rw [tmap_val, emap_val, spine_val]
    rcases fin2_cases t with ht | ht <;> simp [ht]
  have e3 : SimplexMap.comp (tmap L a b c hab hbc hc) d1map = emap L a c (by omega) hc :=
    SimplexMap.ext' fun t => by
      simp only [SimplexMap.comp]; rw [tmap_val, emap_val, d1map_val]
      rcases fin2_cases t with ht | ht <;> simp [ht]
  rw [e1, e2, e3] at h
  exact h

theorem emap_id1 : emap 1 0 1 (by omega) (by omega) = SimplexMap.id 1 :=
  SimplexMap.ext' fun t => by
    rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, SimplexMap.id]

theorem Seg1.unitL (e : Y.obj 1) : S.comp (ss0 (dd1 e)) e = e := by
  have h := S.tri_gen e 0 0 1 (by omega) (by omega) (by omega)
  have e1 : emap 1 0 0 (by omega) (by omega) =
      SimplexMap.comp face1Map (degen0Map 1) := SimplexMap.ext' fun t => by
    rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, SimplexMap.comp, face1Map]
  rw [e1, emap_id1, Y.map_id, Y.map_comp] at h
  exact h

theorem Seg1.unitR (e : Y.obj 1) : S.comp e (ss0 (dd0 e)) = e := by
  have h := S.tri_gen e 0 1 1 (by omega) (by omega) (by omega)
  have e1 : emap 1 1 1 (by omega) (by omega) =
      SimplexMap.comp face0Map (degen0Map 1) := SimplexMap.ext' fun t => by
    rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, SimplexMap.comp, face0Map]
  rw [e1, emap_id1, Y.map_id, Y.map_comp] at h
  exact h

theorem Seg1.unitR' (e : Y.obj 1) (p : Y.obj 0) (h : dd0 e = p) : S.comp e (ss0 p) = e := by
  rw [← h]; exact S.unitR e

theorem Seg1.spine_emap {L : Nat} (h : 2 ≤ L) (e : Fin L → Y.obj 1)
    (hc : ∀ (k : Nat) (hk : k + 1 < L), Y.map face0Map (e ⟨k, by omega⟩) = Y.map face1Map (e ⟨k + 1, hk⟩))
    (k : Nat) (hk : k < L) :
    Y.map (emap L k (k + 1) (by omega) (by omega)) (S.inv L h e) = e ⟨k, hk⟩ := by
  rw [← S.spine L h e hc ⟨k, hk⟩]
  apply map_congr'
  intro t
  rw [emap_val, spine_val]
  rcases fin2_cases t with ht | ht <;> simp [ht]

def trip {α : Type} (a b c : α) : Fin 3 → α := fun k => if k.val = 0 then a else if k.val = 1 then b else c

theorem Seg1.assoc (e1 e2 e3 : Y.obj 1) (h12 : dd0 e1 = dd1 e2) (h23 : dd0 e2 = dd1 e3) :
    S.comp (S.comp e1 e2) e3 = S.comp e1 (S.comp e2 e3) := by
  have hc : ∀ (k : Nat) (hk : k + 1 < 3), Y.map face0Map (trip e1 e2 e3 ⟨k, by omega⟩) =
      Y.map face1Map (trip e1 e2 e3 ⟨k + 1, hk⟩) := by
    intro k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with h | h <;> subst h
    · exact h12
    · exact h23
  let θ := S.inv 3 (by omega) (trip e1 e2 e3)
  have s0 : Y.map (emap 3 0 1 (by omega) (by omega)) θ = e1 := S.spine_emap _ _ hc 0 (by omega)
  have s1 : Y.map (emap 3 1 2 (by omega) (by omega)) θ = e2 := S.spine_emap _ _ hc 1 (by omega)
  have s2 : Y.map (emap 3 2 3 (by omega) (by omega)) θ = e3 := S.spine_emap _ _ hc 2 (by omega)
  rw [← s0, ← s1, ← s2, S.tri_gen θ 0 1 2 (by omega) (by omega) (by omega),
    S.tri_gen θ 0 2 3 (by omega) (by omega) (by omega),
    S.tri_gen θ 1 2 3 (by omega) (by omega) (by omega),
    S.tri_gen θ 0 1 3 (by omega) (by omega) (by omega)]

theorem Seg1.comp_dd1 (e1 e2 : Y.obj 1) (h12 : dd0 e1 = dd1 e2) : dd1 (S.comp e1 e2) = dd1 e1 := by
  have hc : ∀ (k : Nat) (hk : k + 1 < 2), Y.map face0Map ((fun k : Fin 2 => if k.val = 0 then e1 else e2) ⟨k, by omega⟩) =
      Y.map face1Map ((fun k : Fin 2 => if k.val = 0 then e1 else e2) ⟨k + 1, hk⟩) := by
    intro k hk
    have : k = 0 := by omega
    subst this; exact h12
  have s0 : Y.map (emap 2 0 1 (by omega) (by omega)) (S.inv 2 (Nat.le_refl 2) (fun k : Fin 2 => if k.val = 0 then e1 else e2)) = e1 := S.spine_emap (L := 2) (by omega) (fun k : Fin 2 => if k.val = 0 then e1 else e2) hc 0 (by omega)
  unfold Seg1.comp dd1
  conv => rhs; rw [← s0]
  rw [map_map, map_map]
  apply map_congr'
  intro t
  have : t.val = 0 := by have := t.isLt; omega
  simp [SimplexMap.comp, face1Map, d1map, emap]

theorem Seg1.comp_dd0 (e1 e2 : Y.obj 1) (h12 : dd0 e1 = dd1 e2) : dd0 (S.comp e1 e2) = dd0 e2 := by
  have hc : ∀ (k : Nat) (hk : k + 1 < 2), Y.map face0Map ((fun k : Fin 2 => if k.val = 0 then e1 else e2) ⟨k, by omega⟩) =
      Y.map face1Map ((fun k : Fin 2 => if k.val = 0 then e1 else e2) ⟨k + 1, hk⟩) := by
    intro k hk
    have : k = 0 := by omega
    subst this; exact h12
  have s1 : Y.map (emap 2 1 2 (by omega) (by omega)) (S.inv 2 (Nat.le_refl 2) (fun k : Fin 2 => if k.val = 0 then e1 else e2)) = e2 := S.spine_emap (L := 2) (by omega) (fun k : Fin 2 => if k.val = 0 then e1 else e2) hc 1 (by omega)
  unfold Seg1.comp dd0
  conv => rhs; rw [← s1]
  rw [map_map, map_map]
  apply map_congr'
  intro t
  have : t.val = 0 := by have := t.isLt; omega
  simp [SimplexMap.comp, face0Map, d1map, emap]

end

/-! ## Part 1b, step 2: simplices determined by edges; natural families -/

theorem emap00 : emap 0 0 0 (by omega) (by omega) = degen0Map 1 :=
  SimplexMap.ext' fun t => by rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, degen0Map]

theorem comp_face1_degen : SimplexMap.comp (degen0Map 1) face1Map = SimplexMap.id 0 :=
  SimplexMap.ext' fun t => by have := t.isLt; simp [SimplexMap.comp, degen0Map, SimplexMap.id]

theorem Seg1.det {Y : SSet} (S : Seg1 Y) (m : Nat) (x x' : Y.obj m)
    (h : ∀ (u u' : Nat) (h1 : u ≤ u') (h2 : u' ≤ m),
      Y.map (emap m u u' h1 h2) x = Y.map (emap m u u' h1 h2) x') : x = x' := by
  match m, x, x', h with
  | 0, x, x', h =>
    have e := congrArg (Y.map face1Map) (h 0 0 (by omega) (by omega))
    rw [emap00, map_map, map_map, comp_face1_degen, Y.map_id, Y.map_id] at e
    exact e
  | 1, x, x', h =>
    have e := h 0 1 (by omega) (by omega)
    rw [emap_id1, Y.map_id, Y.map_id] at e
    exact e
  | m + 2, x, x', h =>
    apply S.uniq (m + 2) (by omega)
    intro k
    have e := h k.val (k.val + 1) (by omega) (by have := k.isLt; omega)
    have : spineMap (m + 2) k = emap (m + 2) k.val (k.val + 1) (by omega) (by have := k.isLt; omega) :=
      SimplexMap.ext' fun t => by rw [spine_val, emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht]
    rw [this]
    exact e

abbrev Ps (N q m : Nat) : Type := SimplexMap m N × (Fin (m + 1) → Fin (q + 1))

def Ps.pull {N q m m' : Nat} (f : SimplexMap m' m) (σ : Ps N q m) : Ps N q m' :=
  (SimplexMap.comp σ.1 f, fun t => σ.2 (f.toFun t))

theorem Ps.ext' {N q m : Nat} {σ τ : Ps N q m} (h1 : ∀ t, (σ.1.toFun t).val = (τ.1.toFun t).val)
    (h2 : ∀ t, (σ.2 t).val = (τ.2 t).val) : σ = τ := by
  have a : σ.1 = τ.1 := SimplexMap.ext' h1
  have b : σ.2 = τ.2 := funext fun t => Fin.ext (h2 t)
  show (σ.1, σ.2) = (τ.1, τ.2)
  rw [a, b]

structure NatFam (Y : SSet) (N q : Nat) where
  F : ∀ m, Ps N q m → Y.obj m
  nat : ∀ {m m' : Nat} (f : SimplexMap m' m) (σ : Ps N q m), F m' (Ps.pull f σ) = Y.map f (F m σ)

/-- the 1-simplex of P from (a,x) to (b,y) -/
def pedge {N q : Nat} (a b : Fin (N + 1)) (hab : a.val ≤ b.val) (x y : Fin (q + 1)) : Ps N q 1 :=
  (smk2 a b hab, pr2 x y)

/-- natural families agreeing on all 1-simplices agree everywhere -/
theorem NatFam.eq_of_one {Y : SSet} (S : Seg1 Y) {N q : Nat} (F G : NatFam Y N q)
    (h : ∀ σ, F.F 1 σ = G.F 1 σ) : ∀ m σ, F.F m σ = G.F m σ := by
  intro m σ
  apply S.det
  intro u u' h1 h2
  rw [← F.nat, ← G.nat, h]

theorem NatFam.eq_of_short {Y : SSet} (S : Seg1 Y) {N q : Nat} (F G : NatFam Y N q)
    (h : ∀ σ : Ps N q 1, (σ.1.toFun ⟨1, by omega⟩).val ≤ (σ.1.toFun ⟨0, by omega⟩).val + 1 →
      F.F 1 σ = G.F 1 σ) : ∀ σ, F.F 1 σ = G.F 1 σ := by
  have key : ∀ d (σ : Ps N q 1),
      (σ.1.toFun ⟨1, by omega⟩).val ≤ (σ.1.toFun ⟨0, by omega⟩).val + d → F.F 1 σ = G.F 1 σ := by
    intro d
    induction d with
    | zero => intro σ hσ; exact h σ (by omega)
    | succ d ih =>
      intro σ hσ
      by_cases hs : (σ.1.toFun ⟨1, by omega⟩).val ≤ (σ.1.toFun ⟨0, by omega⟩).val + 1
      · exact h σ hs
      have hm := σ.1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      let a := σ.1.toFun ⟨0, by omega⟩
      let b := σ.1.toFun ⟨1, by omega⟩
      let c : Fin (N + 1) := ⟨b.val - 1, by have := b.isLt; omega⟩
      let τ : Ps N q 2 := (smk3 a c b (by show a.val ≤ b.val - 1; omega) (by show b.val - 1 ≤ b.val; omega),
        tri3 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩) (σ.2 ⟨1, by omega⟩))
      have e2 : F.F 2 τ = G.F 2 τ := by
        apply S.uniq 2 (Nat.le_refl 2)
        intro k
        rw [← F.nat, ← G.nat]
        apply ih
        have := k.isLt
        simp only [Ps.pull, SimplexMap.comp, τ]
        rw [smk3_at _ _ _ _ _ _ (k.val + 1) (by rw [spine_val]),
          smk3_at _ _ _ _ _ _ (k.val + 0) (by rw [spine_val])]
        by_cases k0 : k.val = 0
        · rw [k0]
          show b.val - 1 ≤ a.val + d
          omega
        · have k1 : k.val = 1 := by omega
          rw [k1]
          show b.val ≤ (b.val - 1) + d
          omega
      have eσ : Ps.pull d1map τ = σ := by
        apply Ps.ext'
        · intro t
          simp only [Ps.pull, SimplexMap.comp, τ]
          rcases fin2_cases t with ht | ht
          · rw [smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl)]
            exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht.symm)
          · rw [smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl)]
            exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht.symm)
        · intro t
          simp only [Ps.pull, τ]
          rcases fin2_cases t with ht | ht
          · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl)]
            exact congrArg (fun s => (σ.2 s).val) (Fin.ext ht.symm)
          · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl)]
            exact congrArg (fun s => (σ.2 s).val) (Fin.ext ht.symm)
      rw [← eσ, F.nat, G.nat, e2]
  intro σ
  exact key (σ.1.toFun ⟨1, by omega⟩).val σ (by omega)

/-! ## Part 1b, step 3: extension from functorial edge data -/

section Ext
variable {Y : SSet} (S : Seg1 Y) {N q : Nat} (pt : Fin (N + 1) → Fin (q + 1) → Y.obj 0)
  (e : (a b : Fin (N + 1)) → a.val ≤ b.val → Fin (q + 1) → Fin (q + 1) → Y.obj 1)

def extF : ∀ m, Ps N q m → Y.obj m
  | 0, σ => pt (σ.1.toFun ⟨0, by omega⟩) (σ.2 ⟨0, by omega⟩)
  | 1, σ => e (σ.1.toFun ⟨0, by omega⟩) (σ.1.toFun ⟨1, by omega⟩)
      (σ.1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩)
  | m + 1 + 1, σ => S.inv (m + 1 + 1) (by omega) (fun k => e (σ.1.toFun ⟨k.val, by omega⟩)
      (σ.1.toFun ⟨k.val + 1, by omega⟩) (σ.1.mono _ _ (by simp))
      (σ.2 ⟨k.val, by omega⟩) (σ.2 ⟨k.val + 1, by omega⟩))

variable (hd1 : ∀ a b h x y, dd1 (e a b h x y) = pt a x)
  (hd0 : ∀ a b h x y, dd0 (e a b h x y) = pt b y)
  (hdeg : ∀ a x, e a a (Nat.le_refl _) x x = ss0 (pt a x))
  (hcomp : ∀ (a b c : Fin (N + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) x y z,
    e a c (Nat.le_trans hab hbc) x z = S.comp (e a b hab x y) (e b c hbc y z))

include hd1 hd0 hdeg hcomp in
theorem extF_edge (m : Nat) (σ : Ps N q m) (u u' : Nat) (h1 : u ≤ u') (h2 : u' ≤ m) :
    Y.map (emap m u u' h1 h2) (extF S pt e m σ) =
      e (σ.1.toFun ⟨u, by omega⟩) (σ.1.toFun ⟨u', by omega⟩) (σ.1.mono _ _ (by simp; omega))
        (σ.2 ⟨u, by omega⟩) (σ.2 ⟨u', by omega⟩) := by
  cases m with
  | zero =>
    have hu : u = 0 := by omega
    have hu' : u' = 0 := by omega
    subst hu; subst hu'
    rw [emap00]
    exact (hdeg _ _).symm
  | succ m =>
  cases m with
  | zero =>
    have : (u = 0 ∧ u' = 0) ∨ (u = 0 ∧ u' = 1) ∨ (u = 1 ∧ u' = 1) := by omega
    rcases this with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;> subst hu <;> subst hu'
    · have : emap 1 0 0 (by omega) (by omega) = SimplexMap.comp face1Map (degen0Map 1) :=
        SimplexMap.ext' fun t => by
          rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, SimplexMap.comp, face1Map]
      rw [this, Y.map_comp]
      show ss0 (dd1 (e _ _ _ _ _)) = _
      rw [hd1, hdeg]
    · rw [emap_id1, Y.map_id]; rfl
    · have : emap 1 1 1 (by omega) (by omega) = SimplexMap.comp face0Map (degen0Map 1) :=
        SimplexMap.ext' fun t => by
          rw [emap_val]; rcases fin2_cases t with ht | ht <;> simp [ht, SimplexMap.comp, face0Map]
      rw [this, Y.map_comp]
      show ss0 (dd0 (e _ _ _ _ _)) = _
      rw [hd0, hdeg]
  | succ m =>
    let E : Fin (m + 1 + 1) → Y.obj 1 := fun k => e (σ.1.toFun ⟨k.val, by omega⟩)
          (σ.1.toFun ⟨k.val + 1, by omega⟩) (σ.1.mono _ _ (by simp))
          (σ.2 ⟨k.val, by omega⟩) (σ.2 ⟨k.val + 1, by omega⟩)
    have hc : ∀ (k : Nat) (hk : k + 1 < m + 1 + 1),
        Y.map face0Map (E ⟨k, by omega⟩) = Y.map face1Map (E ⟨k + 1, hk⟩) := by
      intro k hk
      show dd0 _ = dd1 _
      rw [hd0, hd1]
    have key : ∀ d (p1 p2 : Nat) (g1 : p1 ≤ p2) (g2 : p2 ≤ m + 1 + 1), p2 = p1 + d →
        Y.map (emap (m + 1 + 1) p1 p2 g1 g2) (extF S pt e (m + 1 + 1) σ) =
        e (σ.1.toFun ⟨p1, by omega⟩) (σ.1.toFun ⟨p2, by omega⟩) (σ.1.mono _ _ (by simp; omega))
          (σ.2 ⟨p1, by omega⟩) (σ.2 ⟨p2, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro p1 p2 g1 g2 hd
        have hd' : p2 = p1 := by omega
        subst hd'
        by_cases hu : p2 < m + 1 + 1
        · have : emap (m + 1 + 1) p2 p2 g1 g2 =
              SimplexMap.comp (emap (m + 1 + 1) p2 (p2 + 1) (by omega) (by omega))
                (SimplexMap.comp face1Map (degen0Map 1)) :=
            SimplexMap.ext' fun t => by
              rw [emap_val]; simp only [SimplexMap.comp]; rw [emap_val]
              rcases fin2_cases t with ht | ht <;> simp [ht, face1Map, degen0Map]
          rw [this, Y.map_comp, Y.map_comp]
          show ss0 (dd1 (Y.map (emap (m + 1 + 1) p2 (p2 + 1) _ _) (S.inv (m + 1 + 1) _ _))) = _
          rw [S.spine_emap (L := m + 1 + 1) (by omega) E hc p2 hu, hd1, hdeg]
        · obtain ⟨r, rfl⟩ : ∃ r, p2 = r + 1 := ⟨p2 - 1, by omega⟩
          have : emap (m + 1 + 1) (r + 1) (r + 1) g1 g2 =
              SimplexMap.comp (emap (m + 1 + 1) r (r + 1) (by omega) (by omega))
                (SimplexMap.comp face0Map (degen0Map 1)) :=
            SimplexMap.ext' fun t => by
              rw [emap_val]; simp only [SimplexMap.comp]; rw [emap_val]
              rcases fin2_cases t with ht | ht <;> simp [ht, face0Map, degen0Map]
          rw [this, Y.map_comp, Y.map_comp]
          show ss0 (dd0 (Y.map (emap (m + 1 + 1) r (r + 1) _ _) (S.inv (m + 1 + 1) _ _))) = _
          rw [S.spine_emap (L := m + 1 + 1) (by omega) E hc r (by omega), hd0, hdeg]
      | succ d ih =>
        intro p1 p2 g1 g2 hd
        obtain ⟨r, rfl⟩ : ∃ r, p2 = r + 1 := ⟨p2 - 1, by omega⟩
        by_cases d0 : d = 0
        · subst d0
          have hd' : r = p1 := by omega
          subst hd'
          exact S.spine_emap (L := m + 1 + 1) (by omega) E hc r (by omega)
        · have rr := S.tri_gen (extF S pt e (m + 1 + 1) σ) p1 r (r + 1) (by omega) (by omega) g2
          have hsp : Y.map (emap (m + 1 + 1) r (r + 1) (by omega) g2) (extF S pt e (m + 1 + 1) σ) =
              E ⟨r, by omega⟩ := S.spine_emap (L := m + 1 + 1) (by omega) E hc r (by omega)
          rw [← rr, ih p1 r (by omega) (by omega) (by omega), hsp]
          exact (hcomp _ _ _ _ _ _ _ _).symm
    exact key (u' - u) u u' h1 h2 (by omega)

include hd1 hd0 hdeg hcomp in
theorem extF_nat {m m' : Nat} (f : SimplexMap m' m) (σ : Ps N q m) :
    extF S pt e m' (Ps.pull f σ) = Y.map f (extF S pt e m σ) := by
  apply S.det
  intro u u' h1 h2
  rw [extF_edge S pt e hd1 hd0 hdeg hcomp, map_map]
  have hm := f.mono ⟨u, by omega⟩ ⟨u', by omega⟩ (by simp; omega)
  have : SimplexMap.comp f (emap m' u u' h1 h2) =
      emap m (f.toFun ⟨u, by omega⟩).val (f.toFun ⟨u', by omega⟩).val hm
        (by have := (f.toFun ⟨u', by omega⟩).isLt; omega) :=
    SimplexMap.ext' fun t => by
      simp only [SimplexMap.comp]
      rw [emap_val]
      rcases fin2_cases t with ht | ht
      · have : (emap m' u u' h1 h2).toFun t = ⟨u, by omega⟩ := Fin.ext (by rw [emap_val]; simp [ht])
        rw [this]; simp [ht]
      · have : (emap m' u u' h1 h2).toFun t = ⟨u', by omega⟩ := Fin.ext (by rw [emap_val]; simp [ht])
        rw [this]; simp [ht]
  rw [this, extF_edge S pt e hd1 hd0 hdeg hcomp]
  rfl

include hd1 hd0 hdeg hcomp in
def extNat : NatFam Y N q where
  F := extF S pt e
  nat := fun f σ => extF_nat S pt e hd1 hd0 hdeg hcomp f σ
end Ext

/-! ## Part 1b, step 4: edge data on [N] x I[q] from spine pieces -/

section Glue
variable {Y : SSet} (S : Seg1 Y) {N q : Nat} (hN : 2 ≤ N) (G : Fin N → NatFam Y 1 q)
  (hG : ∀ (k : Nat) (hk : k + 1 < N) (m : Nat) (s : Fin (m + 1) → Fin (q + 1)),
    (G ⟨k, by omega⟩).F m (cmap m (1 : Fin 2), s) = (G ⟨k + 1, hk⟩).F m (cmap m (0 : Fin 2), s))

def cv (a : Fin (N + 1)) (m : Nat) (s : Fin (m + 1) → Fin (q + 1)) : Y.obj m :=
  if h : a.val < N then (G ⟨a.val, h⟩).F m (cmap m (0 : Fin 2), s)
  else (G ⟨N - 1, by omega⟩).F m (cmap m (1 : Fin 2), s)

theorem cv_left (k : Nat) (hk : k < N) (m : Nat) (s : Fin (m + 1) → Fin (q + 1)) :
    cv hN G ⟨k, by omega⟩ m s = (G ⟨k, hk⟩).F m (cmap m (0 : Fin 2), s) := by
  unfold cv; rw [dif_pos hk]

include hG in
theorem cv_right (k : Nat) (hk : k < N) (m : Nat) (s : Fin (m + 1) → Fin (q + 1)) :
    cv hN G ⟨k + 1, by omega⟩ m s = (G ⟨k, hk⟩).F m (cmap m (1 : Fin 2), s) := by
  unfold cv
  by_cases h : k + 1 < N
  · rw [dif_pos h]; exact (hG k h m s).symm
  · rw [dif_neg h]
    have : N - 1 = k := by omega
    subst this; rfl

theorem cv_nat (a : Fin (N + 1)) {m m' : Nat} (f : SimplexMap m' m) (s : Fin (m + 1) → Fin (q + 1)) :
    cv hN G a m' (fun t => s (f.toFun t)) = Y.map f (cv hN G a m s) := by
  unfold cv
  split
  · rw [← (G _).nat]; rfl
  · rw [← (G _).nat]; rfl

def gvtx (a : Fin (N + 1)) (x : Fin (q + 1)) : Y.obj 0 := cv hN G a 0 (fun _ => x)
def gV (a : Fin (N + 1)) (x y : Fin (q + 1)) : Y.obj 1 := cv hN G a 1 (pr2 x y)

def gZ (y : Fin (q + 1)) : Y.obj N :=
  S.inv N hN (fun k => (G k).F 1 (SimplexMap.id 1, pr2 y y))

def gR (y : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val) : Y.obj 1 :=
  Y.map (emap N a.val b.val h (by have := b.isLt; omega)) (gZ S hN G y)

def gE (a b : Fin (N + 1)) (h : a.val ≤ b.val) (x y : Fin (q + 1)) : Y.obj 1 :=
  S.comp (gV hN G a x y) (gR S hN G y a b h)

theorem pull_cmap {m m' : Nat} (f : SimplexMap m' m) (c : Fin 2) (s : Fin (m + 1) → Fin (q + 1)) :
    Ps.pull f ((cmap m c : SimplexMap m 1), s) = (cmap m' c, fun t => s (f.toFun t)) := rfl

theorem gV_dd1 (a : Fin (N + 1)) (x y : Fin (q + 1)) : dd1 (gV hN G a x y) = gvtx hN G a x := by
  unfold dd1 gV gvtx
  rw [← cv_nat]; rfl

theorem gV_dd0 (a : Fin (N + 1)) (x y : Fin (q + 1)) : dd0 (gV hN G a x y) = gvtx hN G a y := by
  unfold dd0 gV gvtx
  rw [← cv_nat]; rfl

theorem gV_deg (a : Fin (N + 1)) (x : Fin (q + 1)) : gV hN G a x x = ss0 (gvtx hN G a x) := by
  unfold gV gvtx ss0
  rw [← cv_nat]
  congr 1
  funext t
  rcases fin2_cases t with ht | ht <;> simp [pr2, ht]

include hG in
theorem gZ_spine (y : Fin (q + 1)) (k : Nat) (hk : k < N) :
    Y.map (emap N k (k + 1) (by omega) (by omega)) (gZ S hN G y) =
      (G ⟨k, hk⟩).F 1 (SimplexMap.id 1, pr2 y y) := by
  apply S.spine_emap (L := N) hN (fun k => (G k).F 1 (SimplexMap.id 1, pr2 y y))
  intro j hj
  rw [← (G _).nat, ← (G _).nat]
  have := hG j hj 0 (fun _ => y)
  exact this

include hG in
theorem gZ_vtx (y : Fin (q + 1)) (a : Fin (N + 1)) (g : SimplexMap 0 N)
    (hg : (g.toFun ⟨0, by omega⟩).val = a.val) : Y.map g (gZ S hN G y) = gvtx hN G a y := by
  have ha := a.isLt
  by_cases h : a.val < N
  · have e : g = SimplexMap.comp (emap N a.val (a.val + 1) (by omega) (by omega)) face1Map :=
      SimplexMap.ext' fun t => by
        have : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
        subst this
        simp only [SimplexMap.comp]; rw [emap_val, hg]; simp [face1Map]
    rw [e, Y.map_comp, gZ_spine S hN G hG y a.val h]
    unfold gvtx
    rw [cv_left hN G a.val h]
    rw [← (G _).nat]
    congr 1
  · have e : g = SimplexMap.comp (emap N (N - 1) N (by omega) (by omega)) face0Map :=
      SimplexMap.ext' fun t => by
        have : t = ⟨0, by omega⟩ := Fin.ext (by have := t.isLt; omega)
        subst this
        simp only [SimplexMap.comp]; rw [emap_val, hg]; simp [face0Map]; omega
    have hN1 : N - 1 + 1 = N := by omega
    have hs := gZ_spine S hN G hG y (N - 1) (by omega)
    rw [e, Y.map_comp]
    have e2 : emap N (N - 1) N (by omega) (by omega) = emap N (N - 1) (N - 1 + 1) (by omega) (by omega) :=
      SimplexMap.ext' fun t => by rw [emap_val, emap_val, hN1]
    rw [e2, hs]
    have key : ∀ a' : Fin (N + 1), a' = ⟨N - 1 + 1, by omega⟩ →
        Y.map face0Map ((G ⟨N - 1, by omega⟩).F 1 (SimplexMap.id 1, pr2 y y)) = gvtx hN G a' y := by
      intro a' ha'
      subst ha'
      unfold gvtx
      rw [cv_right hN G hG (N - 1) (by omega)]
      rw [← (G _).nat]
      congr 1
    exact key a (Fin.ext (by simp; omega))

include hG in
theorem gR_dd1 (y : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val) :
    dd1 (gR S hN G y a b h) = gvtx hN G a y := by
  unfold dd1 gR
  rw [map_map]
  apply gZ_vtx S hN G hG
  simp only [SimplexMap.comp]; rw [emap_val]; simp [face1Map]

include hG in
theorem gR_dd0 (y : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val) :
    dd0 (gR S hN G y a b h) = gvtx hN G b y := by
  unfold dd0 gR
  rw [map_map]
  apply gZ_vtx S hN G hG
  simp only [SimplexMap.comp]; rw [emap_val]; simp [face0Map]

theorem cv_congr (a : Fin (N + 1)) (m : Nat) (s s' : Fin (m + 1) → Fin (q + 1)) (h : ∀ t, s t = s' t) :
    cv hN G a m s = cv hN G a m s' := by
  rw [funext h]

theorem GF_congr (k : Fin N) {m : Nat} (σ τ : Ps 1 q m) (h1 : ∀ t, (σ.1.toFun t).val = (τ.1.toFun t).val)
    (h2 : ∀ t, (σ.2 t).val = (τ.2 t).val) : (G k).F m σ = (G k).F m τ := by
  rw [Ps.ext' h1 h2]

theorem gVC (a : Fin (N + 1)) (x y z : Fin (q + 1)) :
    S.comp (gV hN G a x y) (gV hN G a y z) = gV hN G a x z := by
  have h := S.tri (cv hN G a 2 (tri3 x y z))
  rw [← cv_nat, ← cv_nat, ← cv_nat] at h
  have c1 : cv hN G a 1 (fun t => tri3 x y z ((spineMap 2 ⟨0, by omega⟩).toFun t)) = cv hN G a 1 (pr2 x y) := by
    apply cv_congr; intro t; rcases fin2_cases t with ht | ht
    · rw [tri3_at _ _ _ _ 0 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
    · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  have c2 : cv hN G a 1 (fun t => tri3 x y z ((spineMap 2 ⟨1, by omega⟩).toFun t)) = cv hN G a 1 (pr2 y z) := by
    apply cv_congr; intro t; rcases fin2_cases t with ht | ht
    · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
    · rw [tri3_at _ _ _ _ 2 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  have c3 : cv hN G a 1 (fun t => tri3 x y z (d1map.toFun t)) = cv hN G a 1 (pr2 x z) := by
    apply cv_congr; intro t; rcases fin2_cases t with ht | ht
    · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 0 ht]; rfl
    · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 1 ht]; rfl
  rw [c1, c2, c3] at h
  exact h

theorem gRC (y : Fin (q + 1)) (a b c : Fin (N + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    S.comp (gR S hN G y a b hab) (gR S hN G y b c hbc) = gR S hN G y a c (Nat.le_trans hab hbc) :=
  S.tri_gen (gZ S hN G y) a.val b.val c.val hab hbc (by have := c.isLt; omega)

include hG in
theorem gUSQ (y z : Fin (q + 1)) (k : Nat) (hk : k < N) :
    S.comp (gR S hN G y ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp)) (gV hN G ⟨k + 1, by omega⟩ y z) =
    S.comp (gV hN G ⟨k, by omega⟩ y z) (gR S hN G z ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by simp)) := by
  unfold gR gV
  rw [gZ_spine S hN G hG y k hk, gZ_spine S hN G hG z k hk, cv_right hN G hG k hk, cv_left hN G k hk]
  let P1 : Ps 1 q 2 := (smk3 (0 : Fin 2) 1 1 (by simp) (by simp), tri3 y y z)
  let P2 : Ps 1 q 2 := (smk3 (0 : Fin 2) 0 1 (by simp) (by simp), tri3 y z z)
  have t1 := S.tri ((G ⟨k, hk⟩).F 2 P1)
  have t2 := S.tri ((G ⟨k, hk⟩).F 2 P2)
  rw [← (G _).nat, ← (G _).nat, ← (G _).nat] at t1 t2
  have d12 : (G ⟨k, hk⟩).F 1 (Ps.pull d1map P1) = (G ⟨k, hk⟩).F 1 (Ps.pull d1map P2) := by
    apply GF_congr
    · intro t; simp only [Ps.pull, SimplexMap.comp, P1, P2]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl)]; try rfl
      · rw [smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl)]; try rfl
    · intro t; simp only [Ps.pull, P1, P2]
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl)]; try rfl
      · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl)]; try rfl
  rw [d12] at t1
  rw [← t2] at t1
  have g1 : (G ⟨k, hk⟩).F 1 (SimplexMap.id 1, pr2 y y) = (G ⟨k, hk⟩).F 1 (Ps.pull (spineMap 2 ⟨0, by omega⟩) P1) := by
    apply GF_congr
    · intro t; simp only [Ps.pull, SimplexMap.comp, P1]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 0 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]; try rfl
      · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]; try rfl
    · intro t; simp only [Ps.pull, P1]
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 0 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  have g2 : (G ⟨k, hk⟩).F 1 (cmap 1 (1 : Fin 2), pr2 y z) = (G ⟨k, hk⟩).F 1 (Ps.pull (spineMap 2 ⟨1, by omega⟩) P1) := by
    apply GF_congr
    · intro t; simp only [Ps.pull, SimplexMap.comp, P1, cmap]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; rfl
      · rw [smk3_at _ _ _ _ _ _ 2 (by rw [spine_val, ht])]; rfl
    · intro t; simp only [Ps.pull, P1]
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 2 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  have g3 : (G ⟨k, hk⟩).F 1 (cmap 1 (0 : Fin 2), pr2 y z) = (G ⟨k, hk⟩).F 1 (Ps.pull (spineMap 2 ⟨0, by omega⟩) P2) := by
    apply GF_congr
    · intro t; simp only [Ps.pull, SimplexMap.comp, P2, cmap]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 0 (by rw [spine_val, ht])]; rfl
      · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; rfl
    · intro t; simp only [Ps.pull, P2]
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 0 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  have g4 : (G ⟨k, hk⟩).F 1 (SimplexMap.id 1, pr2 z z) = (G ⟨k, hk⟩).F 1 (Ps.pull (spineMap 2 ⟨1, by omega⟩) P2) := by
    apply GF_congr
    · intro t; simp only [Ps.pull, SimplexMap.comp, P2]
      rcases fin2_cases t with ht | ht
      · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]; try rfl
      · rw [smk3_at _ _ _ _ _ _ 2 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]; try rfl
    · intro t; simp only [Ps.pull, P2]
      rcases fin2_cases t with ht | ht
      · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
      · rw [tri3_at _ _ _ _ 2 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
  rw [g1, g2, g3, g4]
  exact t1

theorem dd1_ss0' {Y : SSet} (p : Y.obj 0) : dd1 (ss0 p) = p := by
  unfold dd1 ss0; rw [map_map, comp_face1_degen, Y.map_id]

theorem comp_face0_degen : SimplexMap.comp (degen0Map 1) face0Map = SimplexMap.id 0 :=
  SimplexMap.ext' fun t => by have := t.isLt; simp [SimplexMap.comp, degen0Map, SimplexMap.id]

theorem dd0_ss0' {Y : SSet} (p : Y.obj 0) : dd0 (ss0 p) = p := by
  unfold dd0 ss0; rw [map_map, comp_face0_degen, Y.map_id]

include hG in
theorem gR_deg (y : Fin (q + 1)) (a : Fin (N + 1)) :
    gR S hN G y a a (Nat.le_refl _) = ss0 (gvtx hN G a y) := by
  unfold gR ss0
  have : emap N a.val a.val (Nat.le_refl _) (by have := a.isLt; omega) =
      SimplexMap.comp (cmap 0 a) (degen0Map 1) :=
    SimplexMap.ext' fun t => by rw [emap_val]; split <;> rfl
  rw [this, Y.map_comp, gZ_vtx S hN G hG y a (cmap 0 a) rfl]

include hG in
theorem gUSQ' (y z : Fin (q + 1)) (a b : Fin (N + 1)) (hab : b.val = a.val + 1) (h : a.val ≤ b.val) :
    S.comp (gR S hN G y a b h) (gV hN G b y z) = S.comp (gV hN G a y z) (gR S hN G z a b h) := by
  obtain ⟨av, ha⟩ := a
  obtain ⟨bv, hb⟩ := b
  simp only at hab
  subst hab
  exact gUSQ S hN G hG y z av (by omega)

include hG in
theorem gINT (y z : Fin (q + 1)) : ∀ (d : Nat) (a b : Fin (N + 1)) (h : a.val ≤ b.val), b.val = a.val + d →
    S.comp (gR S hN G y a b h) (gV hN G b y z) = S.comp (gV hN G a y z) (gR S hN G z a b h) := by
  intro d
  induction d with
  | zero =>
    intro a b h hd
    have e : b = a := Fin.ext (by omega)
    subst e
    rw [gR_deg S hN G hG, gR_deg S hN G hG, ← gV_dd1 hN G b y z, S.unitL,
      ← gV_dd0 hN G b y z, S.unitR]
  | succ d ih =>
    intro a b h hd
    let b' : Fin (N + 1) := ⟨b.val - 1, by have := b.isLt; omega⟩
    have h1 : a.val ≤ b'.val := by show a.val ≤ b.val - 1; omega
    have h2 : b'.val ≤ b.val := by show b.val - 1 ≤ b.val; omega
    have hb : b.val = b'.val + 1 := by show b.val = b.val - 1 + 1; omega
    have cRV : ∀ (u : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val) (w : Fin (q + 1)),
        dd0 (gR S hN G u a b h) = dd1 (gV hN G b u w) := by
      intro u a b h w; rw [gR_dd0 S hN G hG, gV_dd1]
    have cVR : ∀ (u w : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val),
        dd0 (gV hN G a u w) = dd1 (gR S hN G w a b h) := by
      intro u w a b h; rw [gR_dd1 S hN G hG, gV_dd0]
    have cRR : ∀ (u : Fin (q + 1)) (a b c : Fin (N + 1)) (h : a.val ≤ b.val) (h' : b.val ≤ c.val),
        dd0 (gR S hN G u a b h) = dd1 (gR S hN G u b c h') := by
      intro u a b c h h'; rw [gR_dd1 S hN G hG, gR_dd0 S hN G hG]
    rw [← gRC S hN G y a b' b h1 h2, S.assoc _ _ _ (cRR _ _ _ _ _ _) (cRV _ _ _ _ _),
      gUSQ' S hN G hG y z b' b hb h2, ← S.assoc _ _ _ (cRV _ _ _ _ _) (cVR _ _ _ _ _),
      ih a b' h1 (by show b.val - 1 = a.val + d; omega),
      S.assoc _ _ _ (cVR _ _ _ _ _) (cRR _ _ _ _ _ _), gRC]

include hG in
theorem gE_dd1 (a b : Fin (N + 1)) (h : a.val ≤ b.val) (x y : Fin (q + 1)) :
    dd1 (gE S hN G a b h x y) = gvtx hN G a x := by
  unfold gE
  rw [S.comp_dd1 _ _ (by rw [gV_dd0, gR_dd1 S hN G hG]), gV_dd1]

include hG in
theorem gE_dd0 (a b : Fin (N + 1)) (h : a.val ≤ b.val) (x y : Fin (q + 1)) :
    dd0 (gE S hN G a b h x y) = gvtx hN G b y := by
  unfold gE
  rw [S.comp_dd0 _ _ (by rw [gV_dd0, gR_dd1 S hN G hG]), gR_dd0 S hN G hG]

include hG in
theorem gE_deg (a : Fin (N + 1)) (x : Fin (q + 1)) :
    gE S hN G a a (Nat.le_refl _) x x = ss0 (gvtx hN G a x) := by
  unfold gE
  rw [gV_deg, gR_deg S hN G hG]
  have := S.unitL (ss0 (gvtx hN G a x))
  rw [dd1_ss0'] at this
  exact this

include hG in
theorem gE_comp (a b c : Fin (N + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) (x y z : Fin (q + 1)) :
    gE S hN G a c (Nat.le_trans hab hbc) x z = S.comp (gE S hN G a b hab x y) (gE S hN G b c hbc y z) := by
  unfold gE
  have cVR : ∀ (u w : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val),
      dd0 (gV hN G a u w) = dd1 (gR S hN G w a b h) := by
    intro u w a b h; rw [gR_dd1 S hN G hG, gV_dd0]
  have cRV : ∀ (u : Fin (q + 1)) (a b : Fin (N + 1)) (h : a.val ≤ b.val) (w : Fin (q + 1)),
      dd0 (gR S hN G u a b h) = dd1 (gV hN G b u w) := by
    intro u a b h w; rw [gR_dd0 S hN G hG, gV_dd1]
  have cRR : ∀ (u : Fin (q + 1)) (a b c : Fin (N + 1)) (h : a.val ≤ b.val) (h' : b.val ≤ c.val),
      dd0 (gR S hN G u a b h) = dd1 (gR S hN G u b c h') := by
    intro u a b c h h'; rw [gR_dd1 S hN G hG, gR_dd0 S hN G hG]
  have cVV : ∀ (a : Fin (N + 1)) (u w r : Fin (q + 1)), dd0 (gV hN G a u w) = dd1 (gV hN G a w r) := by
    intro a u w r; rw [gV_dd0, gV_dd1]
  rw [S.assoc _ _ _ (cVR _ _ _ _ _) (by rw [S.comp_dd1 _ _ (cVR _ _ _ _ _)]; exact cRV _ _ _ _ _),
    ← S.assoc _ _ _ (cRV _ _ _ _ _) (cVR _ _ _ _ _),
    gINT S hN G hG y z (b.val - a.val) a b hab (by omega),
    S.assoc _ _ _ (cVR _ _ _ _ _) (cRR _ _ _ _ _ _),
    ← S.assoc _ _ _ (cVV _ _ _ _) (by rw [S.comp_dd1 _ _ (cRR _ _ _ _ _ _)]; exact cVR _ _ _ _ _),
    gVC, gRC]

include hG in
def gNat : NatFam Y N q :=
  extNat S (gvtx hN G) (gE S hN G) (gE_dd1 S hN G hG) (gE_dd0 S hN G hG) (gE_deg S hN G hG)
    (gE_comp S hN G hG)

def pushk (k : Fin N) {m : Nat} (τ : Ps 1 q m) : Ps N q m :=
  (SimplexMap.comp (emap N k.val (k.val + 1) (by omega) (by omega)) τ.1, τ.2)

theorem gE_congr (a b a' b' : Fin (N + 1)) (h : a.val ≤ b.val) (h' : a'.val ≤ b'.val)
    (ha : a.val = a'.val) (hb : b.val = b'.val) (x y : Fin (q + 1)) :
    gE S hN G a b h x y = gE S hN G a' b' h' x y := by
  have e1 := Fin.ext ha
  have e2 := Fin.ext hb
  subst e1; subst e2; rfl

include hG in
theorem gSpine1 (k : Fin N) (σ : Ps 1 q 1) :
    (gNat S hN G hG).F 1 (pushk k σ) = (G k).F 1 σ := by
  show gE S hN G _ _ _ _ _ = _
  have hm := σ.1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have v0 := (σ.1.toFun ⟨0, by omega⟩).isLt
  have v1 := (σ.1.toFun ⟨1, by omega⟩).isLt
  have hk := k.isLt
  have pv : ∀ t, ((pushk k σ).1.toFun t).val = k.val + (σ.1.toFun t).val := by
    intro t
    show ((emap N k.val (k.val + 1) (by omega) (by omega)).toFun (σ.1.toFun t)).val = _
    rw [emap_val]
    have := (σ.1.toFun t).isLt
    split <;> omega
  have case : ((σ.1.toFun ⟨0, by omega⟩).val = 0 ∧ (σ.1.toFun ⟨1, by omega⟩).val = 0) ∨
      ((σ.1.toFun ⟨0, by omega⟩).val = 0 ∧ (σ.1.toFun ⟨1, by omega⟩).val = 1) ∨
      ((σ.1.toFun ⟨0, by omega⟩).val = 1 ∧ (σ.1.toFun ⟨1, by omega⟩).val = 1) := by
    omega
  have eσ : ∀ (c0 c1 : Fin 2) (hc : c0.val ≤ c1.val), (σ.1.toFun ⟨0, by omega⟩).val = c0.val →
      (σ.1.toFun ⟨1, by omega⟩).val = c1.val →
      σ = (smk2 c0 c1 hc, pr2 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩)) := by
    intro c0 c1 hc h0 h1
    apply Ps.ext'
    · intro t; rcases fin2_cases t with ht | ht
      · rw [smk2_at _ _ _ _ 0 ht]; show _ = c0.val; rw [← h0]; exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht)
      · rw [smk2_at _ _ _ _ 1 ht]; show _ = c1.val; rw [← h1]; exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht)
    · intro t; rcases fin2_cases t with ht | ht
      · show _ = (pr2 _ _ t).val; rw [pr2_at _ _ _ 0 ht]; exact congrArg (fun s => (σ.2 s).val) (Fin.ext ht)
      · show _ = (pr2 _ _ t).val; rw [pr2_at _ _ _ 1 ht]; exact congrArg (fun s => (σ.2 s).val) (Fin.ext ht)
  have p0 := pv ⟨0, by omega⟩
  have p1 := pv ⟨1, by omega⟩
  rcases case with ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩
  · -- vertical edge at column k
    rw [gE_congr S hN G _ _ ⟨k.val, by omega⟩ ⟨k.val, by omega⟩ _ (Nat.le_refl _) (by rw [p0, c0]; rfl)
      (by rw [p1, c1]; rfl)]
    unfold gE
    rw [gR_deg S hN G hG, S.unitR' _ _ (gV_dd0 hN G _ _ _)]
    unfold gV
    rw [cv_left hN G k.val k.isLt]
    conv => rhs; rw [eσ 0 0 (Nat.le_refl _) c0 c1]
    apply GF_congr
    · intro t; show _ = ((smk2 (0 : Fin 2) 0 (Nat.le_refl _)).toFun t).val
      rcases fin2_cases t with ht | ht
      · rw [smk2_at _ _ _ _ 0 ht]; rfl
      · rw [smk2_at _ _ _ _ 1 ht]; rfl
    · intro t; rfl
  · -- the spine edge
    rw [gE_congr S hN G _ _ ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ _ (by simp) (by rw [p0, c0]; rfl)
      (by rw [p1, c1])]
    unfold gE gR gV
    rw [gZ_spine S hN G hG _ k.val k.isLt, cv_left hN G k.val k.isLt]
    show S.comp ((G ⟨k.val, k.isLt⟩).F 1 (cmap 1 (0 : Fin 2), pr2 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩)))
      ((G ⟨k.val, k.isLt⟩).F 1 (SimplexMap.id 1, pr2 (σ.2 ⟨1, by omega⟩) (σ.2 ⟨1, by omega⟩))) = (G k).F 1 σ
    let P : Ps 1 q 2 := (smk3 (0 : Fin 2) 0 1 (by simp) (by simp),
      tri3 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩) (σ.2 ⟨1, by omega⟩))
    have t1 := S.tri ((G ⟨k.val, k.isLt⟩).F 2 P)
    rw [← (G _).nat, ← (G _).nat, ← (G _).nat] at t1
    have g1 : (G ⟨k.val, k.isLt⟩).F 1 (cmap 1 (0 : Fin 2), pr2 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩)) =
        (G ⟨k.val, k.isLt⟩).F 1 (Ps.pull (spineMap 2 ⟨0, by omega⟩) P) := by
      apply GF_congr
      · intro t; simp only [Ps.pull, SimplexMap.comp, P, cmap]
        rcases fin2_cases t with ht | ht
        · rw [smk3_at _ _ _ _ _ _ 0 (by rw [spine_val, ht])]; rfl
        · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; rfl
      · intro t; simp only [Ps.pull, P]
        rcases fin2_cases t with ht | ht
        · rw [tri3_at _ _ _ _ 0 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
        · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
    have g2 : (G ⟨k.val, k.isLt⟩).F 1 (SimplexMap.id 1, pr2 (σ.2 ⟨1, by omega⟩) (σ.2 ⟨1, by omega⟩)) =
        (G ⟨k.val, k.isLt⟩).F 1 (Ps.pull (spineMap 2 ⟨1, by omega⟩) P) := by
      apply GF_congr
      · intro t; simp only [Ps.pull, SimplexMap.comp, P]
        rcases fin2_cases t with ht | ht
        · rw [smk3_at _ _ _ _ _ _ 1 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]
        · rw [smk3_at _ _ _ _ _ _ 2 (by rw [spine_val, ht])]; simp [SimplexMap.id, ht]
      · intro t; simp only [Ps.pull, P]
        rcases fin2_cases t with ht | ht
        · rw [tri3_at _ _ _ _ 1 (by rw [spine_val, ht]), pr2_at _ _ _ 0 ht]; rfl
        · rw [tri3_at _ _ _ _ 2 (by rw [spine_val, ht]), pr2_at _ _ _ 1 ht]; rfl
    have g3 : (G ⟨k.val, k.isLt⟩).F 1 (Ps.pull d1map P) =
        (G k).F 1 (smk2 (0 : Fin 2) 1 (by simp), pr2 (σ.2 ⟨0, by omega⟩) (σ.2 ⟨1, by omega⟩)) := by
      apply GF_congr
      · intro t; simp only [Ps.pull, SimplexMap.comp, P]
        rcases fin2_cases t with ht | ht
        · rw [smk3_at _ _ _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 0 ht]; rfl
        · rw [smk3_at _ _ _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), smk2_at _ _ _ _ 1 ht]; rfl
      · intro t; simp only [Ps.pull, P]
        rcases fin2_cases t with ht | ht
        · rw [tri3_at _ _ _ _ 0 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 0 ht]; rfl
        · rw [tri3_at _ _ _ _ 2 (by rw [d1map_val, ht]; rfl), pr2_at _ _ _ 1 ht]; rfl
    rw [g1, g2, t1, g3, ← eσ 0 1 (by simp) c0 c1]
  · -- vertical edge at column k+1
    rw [gE_congr S hN G _ _ ⟨k.val + 1, by omega⟩ ⟨k.val + 1, by omega⟩ _ (Nat.le_refl _) (by rw [p0, c0])
      (by rw [p1, c1])]
    unfold gE
    rw [gR_deg S hN G hG, S.unitR' _ _ (gV_dd0 hN G _ _ _)]
    unfold gV
    rw [cv_right hN G hG k.val k.isLt]
    conv => rhs; rw [eσ 1 1 (Nat.le_refl _) c0 c1]
    apply GF_congr
    · intro t; show _ = ((smk2 (1 : Fin 2) 1 (Nat.le_refl _)).toFun t).val
      rcases fin2_cases t with ht | ht
      · rw [smk2_at _ _ _ _ 0 ht]; rfl
      · rw [smk2_at _ _ _ _ 1 ht]; rfl
    · intro t; rfl

include hG in
theorem gSpine (k : Fin N) (m : Nat) (τ : Ps 1 q m) :
    (gNat S hN G hG).F m (pushk k τ) = (G k).F m τ := by
  let Fk : NatFam Y 1 q :=
    { F := fun m τ => (gNat S hN G hG).F m (pushk k τ)
      nat := fun f τ => (gNat S hN G hG).nat f (pushk k τ) }
  exact NatFam.eq_of_one S Fk (G k) (fun σ => gSpine1 S hN G hG k σ) m τ

include hG in
theorem gUniq (F' : NatFam Y N q) (hF : ∀ (k : Fin N) (m : Nat) (τ : Ps 1 q m), F'.F m (pushk k τ) = (G k).F m τ) :
    ∀ m σ, F'.F m σ = (gNat S hN G hG).F m σ := by
  apply NatFam.eq_of_one S
  apply NatFam.eq_of_short S
  intro σ hσ
  have hm := σ.1.mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have va := (σ.1.toFun ⟨0, by omega⟩).isLt
  have vb := (σ.1.toFun ⟨1, by omega⟩).isLt
  have key : ∀ (k : Fin N) (c0 c1 : Fin 2) (hc : c0.val ≤ c1.val),
      (σ.1.toFun ⟨0, by omega⟩).val = k.val + c0.val → (σ.1.toFun ⟨1, by omega⟩).val = k.val + c1.val →
      F'.F 1 σ = (gNat S hN G hG).F 1 σ := by
    intro k c0 c1 hc h0 h1
    have e : σ = pushk k (smk2 c0 c1 hc, σ.2) := by
      apply Ps.ext'
      · intro t
        show _ = ((emap N k.val (k.val + 1) (by omega) (by omega)).toFun ((smk2 c0 c1 hc).toFun t)).val
        rw [emap_val]
        rcases fin2_cases t with ht | ht
        · rw [smk2_at _ _ _ _ 0 ht]
          have : (σ.1.toFun t).val = k.val + c0.val := by rw [← h0]; exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht)
          have := c0.isLt
          show _ = if (if 0 = 0 then c0 else c1).val = 0 then k.val else k.val + 1
          simp only []
          by_cases hc0 : c0.val = 0 <;> simp only [hc0, if_true, if_false] <;> omega
        · rw [smk2_at _ _ _ _ 1 ht]
          have : (σ.1.toFun t).val = k.val + c1.val := by rw [← h1]; exact congrArg (fun s => (σ.1.toFun s).val) (Fin.ext ht)
          have := c1.isLt
          show _ = if (if 1 = 0 then c0 else c1).val = 0 then k.val else k.val + 1
          simp only [Nat.one_ne_zero, if_false]
          by_cases hc1 : c1.val = 0 <;> simp only [hc1, if_true, if_false] <;> omega
      · intro t; rfl
    rw [e, hF, gSpine S hN G hG]
  by_cases ha : (σ.1.toFun ⟨0, by omega⟩).val < N
  · by_cases hb : (σ.1.toFun ⟨1, by omega⟩).val = (σ.1.toFun ⟨0, by omega⟩).val
    · exact key ⟨_, ha⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ (Nat.le_refl _) (by dsimp only; omega) (by dsimp only; omega)
    · exact key ⟨_, ha⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact key ⟨N - 1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ (Nat.le_refl _) (by dsimp only; omega) (by dsimp only; omega)

end Glue

/-! ## Part 1b, step 5: the context simplicial set and its Segal structure -/

theorem MSmm {n : Nat} (X : MultiSSet n) {a b c : Fin n → Nat} (F : ∀ j, SimplexMap (b j) (a j))
    (G : ∀ j, SimplexMap (c j) (b j)) (H : ∀ j, SimplexMap (c j) (a j))
    (h : ∀ j t, ((F j).toFun ((G j).toFun t)).val = ((H j).toFun t).val) (x : X.obj a) :
    X.map G (X.map F x) = X.map H x := by
  rw [← X.map_comp]
  congr 1
  funext j
  exact SimplexMap.ext' (h j)

theorem MSmm2 {n : Nat} (X : MultiSSet n) {a b b' c : Fin n → Nat} (F : ∀ j, SimplexMap (b j) (a j))
    (G : ∀ j, SimplexMap (c j) (b j)) (F' : ∀ j, SimplexMap (b' j) (a j)) (G' : ∀ j, SimplexMap (c j) (b' j))
    (h : ∀ j t, ((F j).toFun ((G j).toFun t)).val = ((F' j).toFun ((G' j).toFun t)).val) (x : X.obj a) :
    X.map G (X.map F x) = X.map G' (X.map F' x) := by
  rw [← X.map_comp, ← X.map_comp]
  congr 1
  funext j
  exact SimplexMap.ext' (h j)

theorem MSid {n : Nat} (X : MultiSSet n) {a : Fin n → Nat} (F : ∀ j, SimplexMap (a j) (a j))
    (h : ∀ j t, ((F j).toFun t).val = t.val) (x : X.obj a) : X.map F x = x := by
  have : F = fun j => SimplexMap.id (a j) := funext fun j => SimplexMap.ext' (h j)
  rw [this, X.map_id]

theorem MScongr {n : Nat} (X : MultiSSet n) {a b : Fin n → Nat} (F G : ∀ j, SimplexMap (b j) (a j))
    (h : ∀ j t, ((F j).toFun t).val = ((G j).toFun t).val) (x : X.obj a) : X.map F x = X.map G x := by
  have : F = G := funext fun j => SimplexMap.ext' (h j)
  rw [this]

/-- identity-valued multi-map between pointwise equal multi-indices -/
def castMM {n : Nat} (a b : Fin n → Nat) (h : ∀ j, a j = b j) : ∀ j, SimplexMap (a j) (b j) := fun j =>
  { toFun := fun t => ⟨t.val, by have := t.isLt; have := h j; omega⟩
    mono := fun _ _ hh => hh }

theorem sdb_val {n : Nat} (w : Fin n → Nat) (i j : Fin n) {k m : Nat} (f : SimplexMap k m)
    (t : Fin (updateDim w i k j + 1)) :
    ((singleDirMapBetween w i f j).toFun t).val =
      if h : j = i then (f.toFun ⟨t.val, ud_lt_self h t⟩).val else t.val := by
  by_cases h : j = i
  · subst h; rw [dif_pos rfl, sdb_val_self]
  · rw [dif_neg h, sdb_val_ne _ _ _ _ h]

def ctxY {n : Nat} (X : MultiSSet n) (w : Fin n → Nat) (i : Fin n) : SSet where
  obj := fun m => X.obj (updateDim w i m)
  map := fun f x => X.map (singleDirMapBetween w i f) x
  map_id := fun x => by
    apply MSid
    intro j t
    rw [sdb_val]; split
    · rfl
    · rfl
  map_comp := fun f g x => by
    rw [MSmm]
    intro j t
    by_cases h : j = i
    · subst h
      rw [sdb_val_self _ _ _ _ (ud_lt_self rfl _)]
      conv => rhs; rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
      show _ = (f.toFun (g.toFun _)).val
      apply congrArg (fun s => (f.toFun s).val)
      apply Fin.ext
      rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
    · rw [sdb_val_ne _ _ _ _ h, sdb_val_ne _ _ _ _ h, sdb_val_ne _ _ _ _ h]

theorem ud_ud {n : Nat} (w : Fin n → Nat) (i : Fin n) (m k : Nat) :
    ∀ j, updateDim (updateDim w i m) i k j = updateDim w i k j := by
  intro j
  by_cases h : j = i
  · subst h; rw [updateDim_self, updateDim_self]
  · rw [updateDim_ne _ _ _ _ h, updateDim_ne _ _ _ _ h, updateDim_ne _ _ _ _ h]

theorem ud_m {n : Nat} (w : Fin n → Nat) (i : Fin n) (m : Nat) : updateDim w i m i = m := updateDim_self w i m

/-- value lemma for spine maps from a base (direction i) -/
theorem sdf_sp_val {n : Nat} (u : Fin n → Nat) (i j : Fin n) (k : Fin (u i))
    (t : Fin (updateDim u i 1 j + 1)) :
    ((singleDirMapFrom u i (spineMap (u i) k) j).toFun t).val = if j = i then k.val + t.val else t.val := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, sdf_val_self _ _ _ _ (ud_lt_self rfl t), spine_val]
  · rw [if_neg h, sdf_val_ne _ _ _ _ h]

theorem sdb_sp_val {n : Nat} (w : Fin n → Nat) (i j : Fin n) (m : Nat) (k : Fin m)
    (t : Fin (updateDim w i 1 j + 1)) :
    ((singleDirMapBetween w i (spineMap m k) j).toFun t).val = if j = i then k.val + t.val else t.val := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, sdb_val_self _ _ _ _ (ud_lt_self rfl t), spine_val]
  · rw [if_neg h, sdb_val_ne _ _ _ _ h]

theorem sdb_face_val {n : Nat} (w : Fin n → Nat) (i j : Fin n) (f : SimplexMap 0 1)
    (t : Fin (updateDim w i 0 j + 1)) :
    ((singleDirMapBetween w i f j).toFun t).val = if j = i then (f.toFun ⟨0, by omega⟩).val else t.val := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
    have : t.val = 0 := by have := ud_lt_self (k := 0) (rfl : j = j) t; omega
    exact congrArg (fun s => (f.toFun s).val) (Fin.ext this)
  · rw [if_neg h, sdb_val_ne _ _ _ _ h]

noncomputable def ctxSeg {n : Nat} (X : StrictNFoldSegalSet n) (w : Fin n → Nat) (i : Fin n) :
    Seg1 (ctxY X.toMultiSSet w i) where
  inv := fun m h e =>
    @dite _ (∀ (k : Nat) (hk : k + 1 < m),
        (ctxY X.toMultiSSet w i).map face0Map (e ⟨k, by omega⟩) =
        (ctxY X.toMultiSSet w i).map face1Map (e ⟨k + 1, hk⟩)) (Classical.propDecidable _)
      (fun hc => X.segalInv (updateDim w i m) i (by have := updateDim_self w i m; omega)
        { edge := fun k => X.map (castMM _ _ (ud_ud w i m 1))
            (e ⟨k.val, by have := k.isLt; have := updateDim_self w i m; omega⟩)
          compat := fun k hk => by
            have hk' : k + 1 < m := by have := updateDim_self w i m; omega
            have c := congrArg (X.map (castMM (updateDim (updateDim w i m) i 0) (updateDim w i 0)
              (ud_ud w i m 0))) (hc k hk')
            have L : ∀ (z : X.obj (updateDim w i 1)) (f : SimplexMap 0 1),
                X.map (singleDirMapBetween (updateDim w i m) i f)
                  (X.map (castMM _ _ (ud_ud w i m 1)) z) =
                X.map (castMM (updateDim (updateDim w i m) i 0) (updateDim w i 0) (ud_ud w i m 0))
                  (X.map (singleDirMapBetween w i f) z) := by
              intro z f
              apply MSmm2
              intro j t; simp only [castMM]; rw [sdb_face_val, sdb_face_val]
            exact (L _ face0Map).trans (c.trans (L _ face1Map).symm) })
      (fun _ => (ctxY X.toMultiSSet w i).map (cmap m (0 : Fin 2)) (e ⟨0, by omega⟩))
  spine := fun m h e hc k => by
    erw [dif_pos hc]
    have hu : updateDim w i m i = m := updateDim_self w i m
    let k' : Fin (updateDim w i m i) := ⟨k.val, by have := k.isLt; omega⟩
    have hr := congrArg (fun T => T.edge k')
      (X.segal_right_inv (updateDim w i m) i (by omega)
        { edge := fun k => X.map (castMM _ _ (ud_ud w i m 1))
            (e ⟨k.val, by have := k.isLt; have := updateDim_self w i m; omega⟩)
          compat := by
            intro k hk
            have hk' : k + 1 < m := by have := updateDim_self w i m; omega
            have c := congrArg (X.map (castMM (updateDim (updateDim w i m) i 0) (updateDim w i 0)
              (ud_ud w i m 0))) (hc k hk')
            have L : ∀ (z : X.obj (updateDim w i 1)) (f : SimplexMap 0 1),
                X.map (singleDirMapBetween (updateDim w i m) i f)
                  (X.map (castMM _ _ (ud_ud w i m 1)) z) =
                X.map (castMM (updateDim (updateDim w i m) i 0) (updateDim w i 0) (ud_ud w i m 0))
                  (X.map (singleDirMapBetween w i f) z) := by
              intro z f
              apply MSmm2
              intro j t; simp only [castMM]; rw [sdb_face_val, sdb_face_val]
            exact (L _ face0Map).trans (c.trans (L _ face1Map).symm) })
    simp only [segalSpineMap, constSpace] at hr
    let castB := castMM (updateDim w i 1) (updateDim (updateDim w i m) i 1) (fun j => (ud_ud w i m 1 j).symm)
    refine Eq.trans (MSmm X.toMultiSSet (singleDirMapFrom (updateDim w i m) i (spineMap _ k')) castB
      (singleDirMapBetween w i (spineMap m k)) ?_ _).symm ?_
    · intro j t
      simp only [castB, castMM]
      rw [sdf_sp_val, sdb_sp_val]
    · erw [hr]
      exact (MSmm X.toMultiSSet (castMM _ _ (ud_ud w i m 1)) castB (fun j => SimplexMap.id _)
        (fun j t => rfl) (e k)).trans (MSid X.toMultiSSet _ (fun j t => rfl) (e k))
  uniq := fun m h x x' hx => by
    have hu : updateDim w i m i = m := updateDim_self w i m
    apply segal_inj X (updateDim w i m) i (by omega) x x'
    intro k'
    let k : Fin m := ⟨k'.val, by have := k'.isLt; omega⟩
    let castE := castMM (updateDim (updateDim w i m) i 1) (updateDim w i 1) (ud_ud w i m 1)
    have v : ∀ j (t : Fin (updateDim (updateDim w i m) i 1 j + 1)),
        ((singleDirMapBetween w i (spineMap m k) j).toFun ((castE j).toFun t)).val =
        ((singleDirMapFrom (updateDim w i m) i (spineMap (updateDim w i m i) k') j).toFun t).val := by
      intro j t
      rw [sdb_sp_val, sdf_sp_val]
      rfl
    exact (MSmm X.toMultiSSet _ castE _ v x).symm.trans
      ((congrArg (X.map castE) (hx k)).trans (MSmm X.toMultiSSet _ castE _ v x'))

/-! ## Part 1b, step 6: spine pieces as natural families on the context -/

def ptG {n : Nat} {v : Fin n → Nat} {q : Nat} (V' : Fin n → Nat) (i : Fin n)
    (hV : ∀ j, ¬ j = i → V' j = v j) (K : Nat) (hK : V' i = K) (w : Fin n → Nat)
    (p : (rezkPrism v q).obj w) (m : Nat) (r1 : SimplexMap m K) (r2 : Fin (m + 1) → Fin (q + 1)) :
    (rezkPrism V' q).obj (updateDim w i m) := fun j =>
  ({ toFun := fun t => ⟨if h : j = i then (r1.toFun ⟨t.val, ud_lt_self h t⟩).val
        else ((p j).1.toFun ⟨t.val, ud_lt_ne h t⟩).val, by
          split
          · rename_i h; subst h; have := (r1.toFun ⟨t.val, ud_lt_self rfl t⟩).isLt; omega
          · rename_i h; have := ((p j).1.toFun ⟨t.val, ud_lt_ne h t⟩).isLt; have := hV j h; omega⟩
     mono := fun a b hab => by
       by_cases h : j = i
       · subst h; simp only; exact r1.mono _ _ hab
       · simp only [dif_neg h]; exact (p j).1.mono _ _ hab },
   fun t => if h : j = i then r2 ⟨t.val, ud_lt_self h t⟩ else (p j).2 ⟨t.val, ud_lt_ne h t⟩)

section PT
variable {n : Nat} {v : Fin n → Nat} {q : Nat} (V' : Fin n → Nat) (i : Fin n)
    (hV : ∀ j, ¬ j = i → V' j = v j) (K : Nat) (hK : V' i = K) (w : Fin n → Nat)
    (p : (rezkPrism v q).obj w) (m : Nat) (r1 : SimplexMap m K) (r2 : Fin (m + 1) → Fin (q + 1))

theorem ptG_s1 (t : Fin (updateDim w i m i + 1)) :
    (((ptG V' i hV K hK w p m r1 r2) i).1.toFun t).val = (r1.toFun ⟨t.val, ud_lt_self rfl t⟩).val := by
  simp [ptG]

theorem ptG_s2 (t : Fin (updateDim w i m i + 1)) :
    ((ptG V' i hV K hK w p m r1 r2) i).2 t = r2 ⟨t.val, ud_lt_self rfl t⟩ := by
  simp [ptG]

theorem ptG_n1 (j : Fin n) (h : ¬ j = i) (t : Fin (updateDim w i m j + 1)) :
    (((ptG V' i hV K hK w p m r1 r2) j).1.toFun t).val = ((p j).1.toFun ⟨t.val, ud_lt_ne h t⟩).val := by
  simp [ptG, h]

theorem ptG_n2 (j : Fin n) (h : ¬ j = i) (t : Fin (updateDim w i m j + 1)) :
    ((ptG V' i hV K hK w p m r1 r2) j).2 t = (p j).2 ⟨t.val, ud_lt_ne h t⟩ := by
  simp [ptG, h]
end PT

theorem ud_hV {n : Nat} (v : Fin n → Nat) (i : Fin n) (a : Nat) :
    ∀ j, ¬ j = i → updateDim v i a j = v j := fun j h => updateDim_ne v i j a h

/-- the piece of the spine tuple evaluated in context (w, p) -/
def Gk {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (T : SpineTuple (RezkComp X.toMultiSSet) v i q) (w : Fin n → Nat) (p : (rezkPrism v q).obj w)
    (k : Fin (v i)) : NatFam (ctxY X.toMultiSSet w i) 1 q where
  F := fun m τ => (T.edge k).toFun (updateDim w i m)
    (ptG (updateDim v i 1) i (ud_hV v i 1) 1 (updateDim_self v i 1) w p m τ.1 τ.2)
  nat := fun {m m'} f τ => by
    show _ = X.map _ _
    rw [← (T.edge k).nat]
    congr 1
    apply prismPt_ext
    · intro j t
      dsimp only [rezkPrism, SimplexMap.comp, Ps.pull]
      by_cases h : j = i
      · subst h
        rw [ptG_s1, ptG_s1]
        apply congrArg (fun s => (τ.1.toFun s).val)
        apply Fin.ext
        rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
      · rw [ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
        apply congrArg (fun s => ((p j).1.toFun s).val)
        apply Fin.ext
        show t.val = ((singleDirMapBetween w i f j).toFun t).val
        rw [sdb_val_ne _ _ _ _ h]
    · intro j t
      dsimp only [rezkPrism, Ps.pull]
      by_cases h : j = i
      · subst h
        rw [ptG_s2, ptG_s2]
        apply congrArg (fun s => (τ.2 s).val)
        apply Fin.ext
        rw [sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
      · rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]
        apply congrArg (fun s => ((p j).2 s).val)
        apply Fin.ext
        show t.val = ((singleDirMapBetween w i f j).toFun t).val
        rw [sdb_val_ne _ _ _ _ h]

theorem Gk_compat {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (T : SpineTuple (RezkComp X.toMultiSSet) v i q) (w : Fin n → Nat) (p : (rezkPrism v q).obj w) :
    ∀ (k : Nat) (hk : k + 1 < v i) (m : Nat) (s : Fin (m + 1) → Fin (q + 1)),
      (Gk X T w p ⟨k, by omega⟩).F m (cmap m (1 : Fin 2), s) =
      (Gk X T w p ⟨k + 1, hk⟩).F m (cmap m (0 : Fin 2), s) := by
  intro k hk m s
  have c := congrArg (fun φ => MultiSSetHom.toFun φ (updateDim w i m)
    (ptG (updateDim v i 0) i (ud_hV v i 0) 0 (updateDim_self v i 0) w p m (cmap m (0 : Fin 1)) s))
    (T.compat k hk)
  simp only [RezkComp] at c
  show (T.edge _).toFun _ _ = (T.edge _).toFun _ _
  refine Eq.trans ?_ (c.trans ?_)
  · congr 1
    apply prismPt_ext
    · intro j t
      dsimp only [SimplexMap.comp]
      by_cases h : j = i
      · subst h
        rw [ptG_s1, sdb_val_self _ _ _ _ (by
          have := ((ptG (updateDim v j 0) j (ud_hV v j 0) 0 (updateDim_self v j 0) w p m (cmap m (0 : Fin 1)) s j).1.toFun t).isLt
          have := updateDim_self v j 0; omega)]
        rfl
      · rw [ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h, sdb_val_ne _ _ _ _ h, ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
    · intro j t
      by_cases h : j = i
      · subst h; dsimp only [SimplexMap.id]; rw [ptG_s2, ptG_s2]
      · dsimp only [SimplexMap.id]; rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]
  · congr 1
    apply prismPt_ext
    · intro j t
      dsimp only [SimplexMap.comp]
      by_cases h : j = i
      · subst h
        rw [ptG_s1, sdb_val_self _ _ _ _ (by
          have := ((ptG (updateDim v j 0) j (ud_hV v j 0) 0 (updateDim_self v j 0) w p m (cmap m (0 : Fin 1)) s j).1.toFun t).isLt
          have := updateDim_self v j 0; omega)]
        rfl
      · rw [ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h, sdb_val_ne _ _ _ _ h, ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
    · intro j t
      by_cases h : j = i
      · subst h; dsimp only [SimplexMap.id]; rw [ptG_s2, ptG_s2]
      · dsimp only [SimplexMap.id]; rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]

/-! ## Part 1b, step 7: the glued prism map and its naturality -/

theorem wcast_h {n : Nat} (w : Fin n → Nat) (i : Fin n) : ∀ j, w j = updateDim w i (w i) j := by
  intro j
  by_cases h : j = i
  · subst h; rw [updateDim_self]
  · rw [updateDim_ne _ _ _ _ h]

noncomputable def ctxF {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (T : SpineTuple (RezkComp X.toMultiSSet) v i q) (hv : 2 ≤ v i) (w : Fin n → Nat)
    (p : (rezkPrism v q).obj w) : NatFam (ctxY X.toMultiSSet w i) (v i) q :=
  gNat (ctxSeg X w i) hv (Gk X T w p) (Gk_compat X T w p)

def liftF {n : Nat} {w w' : Fin n → Nat} (i : Fin n) (f : ∀ j, SimplexMap (w' j) (w j)) (m : Nat) :
    ∀ j, SimplexMap (updateDim w' i m j) (updateDim w i m j) := fun j =>
  { toFun := fun t => ⟨if h : j = i then t.val else ((f j).toFun ⟨t.val, ud_lt_ne h t⟩).val, by
      split
      · rename_i h; subst h; have := ud_lt_self (k := m) (rfl : j = j) t; have := updateDim_self w j m; omega
      · rename_i h; have := ((f j).toFun ⟨t.val, ud_lt_ne h t⟩).isLt; have := updateDim_ne w i j m h; omega⟩
    mono := fun a b hab => by
      by_cases h : j = i
      · subst h; simp only; exact hab
      · simp only [dif_neg h]; exact (f j).mono _ _ hab }

theorem liftF_val {n : Nat} {w w' : Fin n → Nat} (i : Fin n) (f : ∀ j, SimplexMap (w' j) (w j)) (m : Nat)
    (j : Fin n) (t : Fin (updateDim w' i m j + 1)) :
    ((liftF i f m j).toFun t).val = if h : j = i then t.val else ((f j).toFun ⟨t.val, ud_lt_ne h t⟩).val := rfl

noncomputable def phiB {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (T : SpineTuple (RezkComp X.toMultiSSet) v i q) (hv : 2 ≤ v i) : (RezkComp X.toMultiSSet).obj v q where
  toFun := fun w p => X.map (castMM w (updateDim w i (w i)) (wcast_h w i))
    ((ctxF X T hv w p).F (w i) ((p i).1, (p i).2))
  nat := fun {w w'} f p => by
    let p' := (rezkPrism v q).map f p
    let H : NatFam (ctxY X.toMultiSSet w' i) (v i) q :=
      { F := fun m σ => X.map (liftF i f m) ((ctxF X T hv w p).F m σ)
        nat := fun {m m'} g σ => by
          show X.map _ ((ctxF X T hv w p).F m' (Ps.pull g σ)) = X.map _ (X.map _ _)
          rw [(ctxF X T hv w p).nat]
          apply MSmm2
          intro j t
          by_cases h : j = i
          · subst h
            rw [liftF_val, dif_pos rfl, sdb_val_self _ _ _ _ (ud_lt_self rfl _),
              sdb_val_self _ _ _ _ (ud_lt_self rfl t)]
            apply congrArg (fun s => (g.toFun s).val)
            apply Fin.ext
            show ((liftF j f m' j).toFun t).val = t.val
            rw [liftF_val, dif_pos rfl]
          · rw [liftF_val, dif_neg h, sdb_val_ne _ _ _ _ h, liftF_val, dif_neg h]
            apply congrArg (fun s => ((f j).toFun s).val)
            apply Fin.ext
            show t.val = ((singleDirMapBetween w' i g j).toFun t).val
            rw [sdb_val_ne _ _ _ _ h] }
    have hH : ∀ (k : Fin (v i)) (m : Nat) (τ : Ps 1 q m), H.F m (pushk k τ) = (Gk X T w' p' k).F m τ := by
      intro k m τ
      show X.map _ ((ctxF X T hv w p).F m (pushk k τ)) = _
      rw [show (ctxF X T hv w p).F m (pushk k τ) = (Gk X T w p k).F m τ from
        gSpine (ctxSeg X w i) hv (Gk X T w p) (Gk_compat X T w p) k m τ]
      show X.map _ ((T.edge k).toFun _ _) = (T.edge k).toFun _ _
      rw [← (T.edge k).nat]
      congr 1
      apply prismPt_ext
      · intro j t
        dsimp only [rezkPrism, SimplexMap.comp]
        by_cases h : j = i
        · subst h
          rw [ptG_s1, ptG_s1]
          apply congrArg (fun s => (τ.1.toFun s).val)
          apply Fin.ext
          show ((liftF j f m j).toFun t).val = t.val
          rw [liftF_val, dif_pos rfl]
        · rw [ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
          show ((p j).1.toFun _).val = ((p j).1.toFun ((f j).toFun _)).val
          apply congrArg (fun s => ((p j).1.toFun s).val)
          apply Fin.ext
          show ((liftF i f m j).toFun t).val = _
          rw [liftF_val, dif_neg h]
      · intro j t
        dsimp only [rezkPrism]
        by_cases h : j = i
        · subst h
          rw [ptG_s2, ptG_s2]
          apply congrArg (fun s => (τ.2 s).val)
          apply Fin.ext
          show ((liftF j f m j).toFun t).val = t.val
          rw [liftF_val, dif_pos rfl]
        · rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h, ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]
          show ((p j).2 _).val = ((p j).2 ((f j).toFun _)).val
          apply congrArg (fun s => ((p j).2 s).val)
          apply Fin.ext
          show ((liftF i f m j).toFun t).val = _
          rw [liftF_val, dif_neg h]
    have U := gUniq (ctxSeg X w' i) hv (Gk X T w' p') (Gk_compat X T w' p') H hH (w' i) ((p' i).1, (p' i).2)
    show X.map _ ((ctxF X T hv w' p').F (w' i) ((p' i).1, (p' i).2)) = _
    erw [← U]
    show X.map _ (X.map _ ((ctxF X T hv w p).F (w' i) (Ps.pull (f i) ((p i).1, (p i).2)))) = _
    rw [(ctxF X T hv w p).nat]
    show X.map _ (X.map _ (X.map _ _)) = X.map _ (X.map _ _)
    refine (congrArg (X.map (castMM w' (updateDim w' i (w' i)) (wcast_h w' i)))
      (MSmm X.toMultiSSet (singleDirMapBetween w i (f i)) (liftF i f (w' i))
        (fun j => SimplexMap.comp (singleDirMapBetween w i (f i) j) (liftF i f (w' i) j))
        (fun j t => rfl) _)).trans ?_
    apply MSmm2
    intro j t
    simp only [castMM, SimplexMap.comp]
    by_cases h : j = i
    · subst h
      rw [sdb_val_self _ _ _ _ (ud_lt_self rfl _)]
      apply congrArg (fun s => ((f j).toFun s).val)
      apply Fin.ext
      show ((liftF j f (w' j) j).toFun _).val = t.val
      rw [liftF_val, dif_pos rfl]
    · rw [sdb_val_ne _ _ _ _ h, liftF_val, dif_neg h]

theorem phiB_right {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (T : SpineTuple (RezkComp X.toMultiSSet) v i q) (hv : 2 ≤ v i) :
    segalSpineMap (RezkComp X.toMultiSSet) v i q (phiB X T hv) = T := by
  apply SpineTuple.ext'
  intro k
  apply MultiSSetHom.ext'
  intro w p'
  have u1 := updateDim_self v i 1
  let P : (rezkPrism v q).obj w := fun j =>
    (SimplexMap.comp (singleDirMapFrom v i (spineMap (v i) k) j) (p' j).1,
      fun t => (SimplexMap.id q).toFun ((p' j).2 t))
  let τ1 : SimplexMap (w i) 1 :=
    { toFun := fun t => ⟨((p' i).1.toFun t).val, by have := ((p' i).1.toFun t).isLt; omega⟩
      mono := fun a b h => (p' i).1.mono a b h }
  let τ : Ps 1 q (w i) := (τ1, (p' i).2)
  have hP : ((P i).1, (P i).2) = pushk k τ := by
    apply Ps.ext'
    · intro t
      show ((singleDirMapFrom v i (spineMap (v i) k) i).toFun ((p' i).1.toFun t)).val =
        ((emap (v i) k.val (k.val + 1) (by omega) (by have := k.isLt; omega)).toFun (τ1.toFun t)).val
      rw [sdf_val_self _ _ _ _ (by have := ((p' i).1.toFun t).isLt; omega), spine_val, emap_val]
      have := ((p' i).1.toFun t).isLt
      show _ = if ((p' i).1.toFun t).val = 0 then k.val else k.val + 1
      show k.val + ((p' i).1.toFun t).val = _
      split <;> omega
    · intro t; rfl
  show X.map _ ((ctxF X T hv w P).F (w i) ((P i).1, (P i).2)) = _
  rw [hP]
  rw [show (ctxF X T hv w P).F (w i) (pushk k τ) = (Gk X T w P k).F (w i) τ from
    gSpine (ctxSeg X w i) hv (Gk X T w P) (Gk_compat X T w P) k (w i) τ]
  show X.map _ ((T.edge k).toFun _ _) = (T.edge k).toFun _ _
  rw [← (T.edge k).nat]
  congr 1
  apply prismPt_ext
  · intro j t
    dsimp only [rezkPrism, SimplexMap.comp]
    by_cases h : j = i
    · subst h
      rw [ptG_s1]
      rfl
    · rw [ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
      show ((singleDirMapFrom v i (spineMap (v i) k) j).toFun ((p' j).1.toFun _)).val = _
      rw [sdf_val_ne _ _ _ _ h]
      rfl
  · intro j t
    dsimp only [rezkPrism]
    by_cases h : j = i
    · subst h
      rw [ptG_s2]
      rfl
    · rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]
      rfl

theorem phiB_left {n : Nat} (X : StrictNFoldSegalSet n) {v : Fin n → Nat} {i : Fin n} {q : Nat}
    (φ0 : (RezkComp X.toMultiSSet).obj v q) (hv : 2 ≤ v i) :
    phiB X (segalSpineMap (RezkComp X.toMultiSSet) v i q φ0) hv = φ0 := by
  apply MultiSSetHom.ext'
  intro w p
  let T0 := segalSpineMap (RezkComp X.toMultiSSet) v i q φ0
  let K : NatFam (ctxY X.toMultiSSet w i) (v i) q :=
    { F := fun m σ => φ0.toFun (updateDim w i m) (repl w i m p σ.1 σ.2)
      nat := fun {m m'} g σ => by
        show _ = X.map _ _
        rw [← φ0.nat, sdb_repl]
        rfl }
  have hK : ∀ (k : Fin (v i)) (m : Nat) (τ : Ps 1 q m), K.F m (pushk k τ) = (Gk X T0 w p k).F m τ := by
    intro k m τ
    show φ0.toFun _ _ = φ0.toFun _ _
    congr 1
    apply prismPt_ext
    · intro j t
      by_cases h : j = i
      · subst h
        rw [repl_s1]
        show _ = ((singleDirMapFrom v j (spineMap (v j) k) j).toFun (((ptG (updateDim v j 1) j (ud_hV v j 1) 1
          (updateDim_self v j 1) w p m τ.1 τ.2) j).1.toFun t)).val
        rw [sdf_val_self _ _ _ _ (by
          have := (((ptG (updateDim v j 1) j (ud_hV v j 1) 1 (updateDim_self v j 1) w p m τ.1 τ.2) j).1.toFun t).isLt
          have := updateDim_self v j 1; omega), spine_val, ptG_s1]
        show ((emap (v j) k.val (k.val + 1) (by omega) (by have := k.isLt; omega)).toFun (τ.1.toFun _)).val = _
        rw [emap_val]
        have := (τ.1.toFun ⟨t.val, ud_lt_self rfl t⟩).isLt
        split <;> omega
      · rw [repl_n1 _ _ _ h]
        show _ = ((singleDirMapFrom v i (spineMap (v i) k) j).toFun (((ptG (updateDim v i 1) i (ud_hV v i 1) 1
          (updateDim_self v i 1) w p m τ.1 τ.2) j).1.toFun t)).val
        rw [sdf_val_ne _ _ _ _ h, ptG_n1 _ _ _ _ _ _ _ _ _ _ _ h]
    · intro j t
      by_cases h : j = i
      · subst h
        rw [repl_s2]
        show _ = (((ptG (updateDim v j 1) j (ud_hV v j 1) 1 (updateDim_self v j 1) w p m τ.1 τ.2) j).2 t).val
        rw [ptG_s2]
        rfl
      · rw [repl_n2 _ _ _ h]
        show _ = (((ptG (updateDim v i 1) i (ud_hV v i 1) 1 (updateDim_self v i 1) w p m τ.1 τ.2) j).2 t).val
        rw [ptG_n2 _ _ _ _ _ _ _ _ _ _ _ h]
  have U := gUniq (ctxSeg X w i) hv (Gk X T0 w p) (Gk_compat X T0 w p) K hK (w i) ((p i).1, (p i).2)
  show X.map _ ((ctxF X T0 hv w p).F (w i) ((p i).1, (p i).2)) = _
  erw [← U]
  show X.map _ (φ0.toFun _ _) = _
  rw [← φ0.nat]
  congr 1
  apply prismPt_ext
  · intro j t
    dsimp only [rezkPrism, SimplexMap.comp]
    by_cases h : j = i
    · subst h; rw [repl_s1]; rfl
    · rw [repl_n1 _ _ _ h]; rfl
  · intro j t
    dsimp only [rezkPrism]
    by_cases h : j = i
    · subst h; rw [repl_s2]; rfl
    · rw [repl_n2 _ _ _ h]; rfl

theorem part1b (n : Nat) (X : StrictNFoldSegalSet n) :
    IsCompleteNFoldSegalSpace (RezkComp X.toMultiSSet) :=
  ⟨fun _ _ _ hv => ⟨fun T => phiB X T hv, fun φ0 => phiB_left X φ0 hv, fun T => phiB_right X T hv⟩,
    fun i => part1a X.toMultiSSet i⟩

/-! ## Main theorem -/

theorem mainProof :
    ((∀ (n : Nat) (X : MultiSSet n) (i : Fin n),
        IsCompleteAtSpace (RezkComp X) i) ∧
     (∀ (n : Nat) (X : StrictNFoldSegalSet n),
        IsCompleteNFoldSegalSpace (RezkComp X.toMultiSSet))) ∧
    (∀ (n : Nat) (i₀ : Fin n),
        IsStrictNFoldSegalSpace (constSpace (walkingIsoInDir n i₀)) ∧
        (∀ j : Fin n, j ≠ i₀ → IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) j) ∧
        ¬ IsCompleteAtSpace (constSpace (walkingIsoInDir n i₀)) i₀) ∧
    ((∀ (n : Nat) (X : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace X.toMultiSSet) i) →
        ∀ (v : Fin n → Nat) (q : Nat),
          ∃ inv : (RezkComp X.toMultiSSet).obj v q → (constSpace X.toMultiSSet).obj v q,
            (∀ x, inv ((rezkEta X.toMultiSSet).toFun v q x) = x) ∧
            (∀ y, (rezkEta X.toMultiSSet).toFun v q (inv y) = y)) ∧
     (∀ (n : Nat) (X : MultiSSet n) (Z : StrictNFoldSegalSet n),
        (∀ i : Fin n, IsCompleteAtSpace (constSpace Z.toMultiSSet) i) →
        ∃ inv : NFoldSSpaceHom n (constSpace X) (constSpace Z.toMultiSSet) →
                NFoldSSpaceHom n (RezkComp X) (constSpace Z.toMultiSSet),
          (∀ g, inv (NFoldSSpaceHom.comp g (rezkEta X)) = g) ∧
          (∀ f, NFoldSSpaceHom.comp (inv f) (rezkEta X) = f))) ∧
    (∀ (n : Nat) (i₀ : Fin n),
        let E := walkingIsoInDir n i₀
        let v0 : Fin n → Nat := fun _ => 0
        (¬ ∀ y : (RezkComp E).obj v0 1,
            ∃ x : (constSpace E).obj v0 1, (rezkEta E).toFun v0 1 x = y) ∧
        ¬ IsSimpliciallyContractible (spaceAt (constSpace E) v0) ∧
        IsSimpliciallyContractible (spaceAt (RezkComp E) v0)) :=
  ⟨⟨fun _ X i => part1a X i, fun n X => part1b n X⟩, part2, part3, part4⟩

end OMA.S_mo_80614

theorem OMA.solution : type_of% @OMA.S_mo_80614.main := OMA.S_mo_80614.mainProof
