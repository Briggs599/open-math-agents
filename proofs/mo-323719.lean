import OMAStatements.S_mo_323719

namespace OMA.S_mo_323719.D230
open OMA.S_mo_323719

theorem ohext {m n : ℕ} {f g : Fin (m + 1) →o Fin (n + 1)} (h : ∀ i, f i = g i) : f = g :=
  OrderHom.ext _ _ (funext h)

def bang (n : ℕ) : Fin (n + 1) →o Fin (0 + 1) :=
  ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ _ _ => le_refl _⟩

def pt (n : ℕ) : (deltaSimplex 0).obj n := bang n

theorem d0_eq {n : ℕ} (x y : Fin (n + 1) →o Fin (0 + 1)) : x = y :=
  ohext (fun i => Fin.ext (by have := (x i).isLt; have := (y i).isLt; omega))

def vv {Y : SSet} (f : SSetHom (deltaSimplex 0) Y) : Y.obj 0 := f.app 0 (pt 0)

theorem app_eq {Y : SSet} (f : SSetHom (deltaSimplex 0) Y) (n : ℕ) (x : (deltaSimplex 0).obj n) :
    f.app n x = Y.map (bang n) (vv f) := by
  have hx : x = (deltaSimplex 0).map (bang n) (pt 0) := d0_eq _ _
  rw [hx]
  exact f.naturality (bang n) (pt 0)

theorem refl_h {X Y : SSet} (f : SSetHom X Y) : ElemSimplicialHomotopy f f := by
  unfold ElemSimplicialHomotopy
  exact ⟨⟨fun n (p : X.obj n × (Fin (n + 1) →o Fin (1 + 1))) => f.app n p.1,
    fun {m n} θ (p : X.obj n × (Fin (n + 1) →o Fin (1 + 1))) => f.naturality θ p.1⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem edgeH {Y : SSet} (f g : SSetHom (deltaSimplex 0) Y) (e : Y.obj 1)
    (h0 : Y.map (constZero 0) e = vv f) (h1 : Y.map (constOne 0) e = vv g) :
    ElemSimplicialHomotopy f g := by
  unfold ElemSimplicialHomotopy
  refine ⟨⟨fun n (p : (deltaSimplex 0).obj n × (Fin (n + 1) →o Fin (1 + 1))) => Y.map p.2 e,
    fun {m n} θ (p : (deltaSimplex 0).obj n × (Fin (n + 1) →o Fin (1 + 1))) => Y.map_comp θ p.2 e⟩,
    fun n x => ?_, fun n x => ?_⟩
  · show Y.map (constZero n) e = f.app n x
    rw [app_eq, ← h0, ← Y.map_comp]
    rfl
  · show Y.map (constOne n) e = g.app n x
    rw [app_eq, ← h1, ← Y.map_comp]
    rfl

theorem Hedge {Y : SSet} (f g : SSetHom (deltaSimplex 0) Y) (h : ElemSimplicialHomotopy f g) :
    ∃ e : Y.obj 1, Y.map (constZero 0) e = vv f ∧ Y.map (constOne 0) e = vv g := by
  obtain ⟨H, h0, h1⟩ := h
  let q : (deltaSimplex 0).obj 1 × (Fin (1 + 1) →o Fin (1 + 1)) := (pt 1, OrderHom.id)
  refine ⟨H.app 1 q, ?_, ?_⟩
  · exact (H.naturality (m := 0) (n := 1) (constZero 0) q).symm.trans
      ((h0 0 _).trans (congrArg (f.app 0) (d0_eq _ _)))
  · exact (H.naturality (m := 0) (n := 1) (constOne 0) q).symm.trans
      ((h1 0 _).trans (congrArg (g.app 0) (d0_eq _ _)))

/-! Part 3: Δ⁰ → Δ¹ and Δ⁰ → Λ²₁ -/

def cst2 (b : Fin 2) : SSetHom (deltaSimplex 0) (deltaSimplex 1) :=
  ⟨fun _ _ => ⟨fun _ => b, fun _ _ _ => le_refl b⟩, fun _ _ => rfl⟩

theorem p3b : ∃ f g : SSetHom (deltaSimplex 0) (deltaSimplex 1),
    ElemSimplicialHomotopy f g ∧ ¬ ElemSimplicialHomotopy g f := by
  refine ⟨cst2 ⟨0, by decide⟩, cst2 ⟨1, by decide⟩, edgeH _ _ OrderHom.id rfl rfl, fun h => ?_⟩
  obtain ⟨(e : Fin (1 + 1) →o Fin (1 + 1)), h0, h1⟩ := Hedge _ _ h
  have a0 := congrArg (fun q : Fin (0 + 1) →o Fin (1 + 1) => (q ⟨0, by decide⟩).val) h0
  have a1 := congrArg (fun q : Fin (0 + 1) →o Fin (1 + 1) => (q ⟨0, by decide⟩).val) h1
  change (e ⟨0, by decide⟩).val = 1 at a0
  change (e ⟨1, by decide⟩).val = 0 at a1
  have hm := e.monotone (show (⟨0, by decide⟩ : Fin (1 + 1)) ≤ ⟨1, by decide⟩ from Nat.zero_le 1)
  rw [Fin.le_def] at hm
  omega

def hc3 (k : Fin 3) : SSetHom (deltaSimplex 0) horn21 :=
  ⟨fun _ _ => ⟨⟨fun _ => k, fun _ _ _ => le_refl k⟩,
    fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => absurd (h1.symm.trans h2) (by decide)⟩, fun _ _ => rfl⟩

def e01 : horn21.obj 1 :=
  ⟨⟨fun t => ⟨t.val, by have := t.isLt; omega⟩, fun _ _ h => h⟩,
    fun ⟨_, ⟨j, hj⟩⟩ => by
      have h2 := congrArg Fin.val hj
      have := j.isLt
      change j.val = 2 at h2
      omega⟩

def e12 : horn21.obj 1 :=
  ⟨⟨fun t => ⟨t.val + 1, by have := t.isLt; omega⟩, fun a b h => Nat.add_le_add_right (show a.val ≤ b.val from h) 1⟩,
    fun ⟨⟨i, hi⟩, _⟩ => by
      have h2 := congrArg Fin.val hi
      change i.val + 1 = 0 at h2
      omega⟩

theorem p3c : ∃ f g h : SSetHom (deltaSimplex 0) horn21,
    ElemSimplicialHomotopy f g ∧ ElemSimplicialHomotopy g h ∧ ¬ ElemSimplicialHomotopy f h := by
  refine ⟨hc3 ⟨0, by decide⟩, hc3 ⟨1, by decide⟩, hc3 ⟨2, by decide⟩,
    edgeH _ _ e01 (Subtype.ext rfl) (Subtype.ext rfl),
    edgeH _ _ e12 (Subtype.ext rfl) (Subtype.ext rfl), fun h => ?_⟩
  obtain ⟨(e : {α : Fin (1 + 1) →o Fin 3 // ¬ ((∃ i, α i = ⟨0, by decide⟩) ∧ (∃ j, α j = ⟨2, by decide⟩))}), h0, h1⟩ := Hedge _ _ h
  have a0 := congrArg (fun q : {α : Fin (0 + 1) →o Fin 3 // ¬ ((∃ i, α i = ⟨0, by decide⟩) ∧ (∃ j, α j = ⟨2, by decide⟩))} => q.1 ⟨0, by decide⟩) h0
  have a1 := congrArg (fun q : {α : Fin (0 + 1) →o Fin 3 // ¬ ((∃ i, α i = ⟨0, by decide⟩) ∧ (∃ j, α j = ⟨2, by decide⟩))} => q.1 ⟨0, by decide⟩) h1
  change e.1 ⟨0, by decide⟩ = ⟨0, by decide⟩ at a0
  change e.1 ⟨1, by decide⟩ = ⟨2, by decide⟩ at a1
  exact e.2 ⟨⟨_, a0⟩, ⟨_, a1⟩⟩

/-! Part 5: Kan complexes -/

theorem degv {Y : SSet} (y : Y.obj 0) (c : Fin (0 + 1) →o Fin (1 + 1)) :
    Y.map c (Y.map (bang 1) y) = y := by
  rw [← Y.map_comp, show (bang 1).comp c = OrderHom.id from
    ohext (fun i => Fin.ext (by have := i.isLt; have := ((bang 1).comp c i).isLt; omega)), Y.map_id]

theorem kan_symm {Y : SSet} (hY : SatisfiesKan2 Y) (f g : SSetHom (deltaSimplex 0) Y)
    (h : ElemSimplicialHomotopy f g) : ElemSimplicialHomotopy g f := by
  obtain ⟨k0, _⟩ := hY
  obtain ⟨e, h0, h1⟩ := Hedge f g h
  obtain ⟨σ, s1, s2⟩ := k0 (Y.map (bang 1) (vv f)) e (by rw [degv, h0])
  refine edgeH g f (Y.map face2_0 σ) ?_ ?_
  · rw [← Y.map_comp, show face2_0.comp (constZero 0) = face2_2.comp (constOne 0) from
      ohext (fun _ => rfl), Y.map_comp, s2, h1]
  · rw [← Y.map_comp, show face2_0.comp (constOne 0) = face2_1.comp (constOne 0) from
      ohext (fun _ => rfl), Y.map_comp, s1, degv]

theorem kan_trans {Y : SSet} (hY : SatisfiesKan2 Y) (f g h : SSetHom (deltaSimplex 0) Y)
    (hfg : ElemSimplicialHomotopy f g) (hgh : ElemSimplicialHomotopy g h) :
    ElemSimplicialHomotopy f h := by
  obtain ⟨_, k1⟩ := hY
  obtain ⟨e2, a0, a1⟩ := Hedge f g hfg
  obtain ⟨e0, b0, b1⟩ := Hedge g h hgh
  obtain ⟨σ, s0, s2⟩ := k1 e0 e2 (by rw [b0, a1])
  refine edgeH f h (Y.map face2_1 σ) ?_ ?_
  · rw [← Y.map_comp, show face2_1.comp (constZero 0) = face2_2.comp (constZero 0) from
      ohext (fun _ => rfl), Y.map_comp, s2, a0]
  · rw [← Y.map_comp, show face2_1.comp (constOne 0) = face2_0.comp (constOne 0) from
      ohext (fun _ => rfl), Y.map_comp, s0, b1]

/-! Part 1: symmetric bridge -/

section Sym
variable {V W : Type} [DecidableEq V] [DecidableEq W] {K : SimplicialComplex V} {L : SimplicialComplex W}

theorem contig_to_h (φ ψ : SimplicialMap K L) (hc : AreContiguous φ ψ) :
    ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) := by
  unfold ElemSimplicialHomotopy
  refine ⟨⟨fun n (p : {v : Fin (n + 1) → V // K.simplices (Finset.univ.image v)} × (Fin (n + 1) →o Fin (1 + 1))) =>
    ⟨fun i => if (p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i), ?_⟩,
    fun θ p => Subtype.ext rfl⟩, fun n x => Subtype.ext (funext fun i => by dsimp only <;> first | exact if_pos rfl | rfl),
    fun n x => Subtype.ext (funext fun i => by dsimp only <;> first | exact if_neg Nat.one_ne_zero | rfl)⟩
  refine L.down_closed (hc _ p.1.2) ?_ ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
  show (if (p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i)) ∈ _
  split_ifs
  · exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)

def vt {N : ℕ} (i : Fin (N + 1)) : Fin (0 + 1) →o Fin (N + 1) := ⟨fun _ => i, fun _ _ _ => le_refl i⟩

theorem h_to_contig (φ ψ : SimplicialMap K L)
    (h : ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ)) : AreContiguous φ ψ := by
  obtain ⟨H, h0, h1⟩ := h
  intro σ hσ
  have hcard : 0 < σ.card := Finset.card_pos.mpr (K.nonempty_of_mem hσ)
  obtain ⟨k, hk⟩ : ∃ k, σ.card = k + 1 := ⟨σ.card - 1, by omega⟩
  have hl : σ.toList.length = k + 1 := by rw [Finset.length_toList, hk]
  let w : Fin (k + k + 1 + 1) → V := fun i =>
    σ.toList.get ⟨i.val % (k + 1), by rw [hl]; exact Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hget : ∀ j : Fin σ.toList.length, σ.toList.get j ∈ σ := fun j =>
    Finset.mem_toList.mp (List.mem_iff_get.mpr ⟨j, rfl⟩)
  have himg : Finset.univ.image w = σ := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hget _
    · intro hx
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hx)
      have hjl : j.val < k + 1 := by have := j.isLt; omega
      refine Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      rw [← hj]
      exact congrArg σ.toList.get (Fin.ext (Nat.mod_eq_of_lt hjl))
  let α : Fin (k + k + 1 + 1) →o Fin 2 :=
    ⟨fun i => if i.val < k + 1 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
      intro a b hab
      change a.val ≤ b.val at hab
      dsimp only
      split_ifs <;> simp only [Fin.le_def] <;> omega⟩
  let p : {v : Fin (k + k + 1 + 1) → V // K.simplices (Finset.univ.image v)} ×
      (Fin (k + k + 1 + 1) →o Fin (1 + 1)) :=
    (⟨w, by rw [himg]; exact hσ⟩, α)
  have hv : ∀ i, Subtype.val (H.app (k + k + 1) p) i = Subtype.val (H.app 0 ((ssetProd (symSSet K) (deltaSimplex 1)).map (vt i) p)) 0 := by
    intro i
    exact (congrArg (fun q : {v : Fin (0 + 1) → W // L.simplices (Finset.univ.image v)} => q.1 0)
      (H.naturality (m := 0) (n := k + k + 1) (vt i) p)).symm
  have hφ : ∀ j : Fin σ.toList.length, φ.toFun (σ.toList.get j) ∈ Finset.univ.image (Subtype.val (H.app (k + k + 1) p)) := by
    intro j
    have hjl : j.val < k + 1 := by have := j.isLt; omega
    let i : Fin (k + k + 1 + 1) := ⟨j.val, by omega⟩
    have e : (ssetProd (symSSet K) (deltaSimplex 1)).map (vt i) p =
        ((symSSet K).map (vt i) p.1, constZero 0) :=
      Prod.ext rfl (ohext (fun _ => Fin.ext (show (if j.val < k + 1 then (⟨0, by decide⟩ : Fin 2)
        else ⟨1, by decide⟩).val = 0 by rw [if_pos hjl])))
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [hv, e]
    exact (congrArg (fun q : {v : Fin (0 + 1) → W // L.simplices (Finset.univ.image v)} => q.1 0)
      (h0 0 _)).trans (congrArg (fun t => φ.toFun (σ.toList.get t)) (Fin.ext (Nat.mod_eq_of_lt hjl)))
  have hψ : ∀ j : Fin σ.toList.length, ψ.toFun (σ.toList.get j) ∈ Finset.univ.image (Subtype.val (H.app (k + k + 1) p)) := by
    intro j
    have hjl : j.val < k + 1 := by have := j.isLt; omega
    let i : Fin (k + k + 1 + 1) := ⟨j.val + (k + 1), by omega⟩
    have hni : ¬ (j.val + (k + 1) < k + 1) := by omega
    have e : (ssetProd (symSSet K) (deltaSimplex 1)).map (vt i) p =
        ((symSSet K).map (vt i) p.1, constOne 0) :=
      Prod.ext rfl (ohext (fun _ => Fin.ext (show (if j.val + (k + 1) < k + 1 then (⟨0, by decide⟩ : Fin 2)
        else ⟨1, by decide⟩).val = 1 by rw [if_neg hni])))
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [hv, e]
    refine (congrArg (fun q : {v : Fin (0 + 1) → W // L.simplices (Finset.univ.image v)} => q.1 0)
      (h1 0 _)).trans ?_
    exact congrArg (fun t => ψ.toFun (σ.toList.get t))
      (Fin.ext (show (j.val + (k + 1)) % (k + 1) = j.val by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hjl]))
  refine L.down_closed (Subtype.property (H.app (k + k + 1) p)) ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hy)
      exact hφ j
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hy)
      exact hψ j
  · obtain ⟨y, hy⟩ := K.nonempty_of_mem hσ
    exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem φ.toFun hy)⟩

theorem part1 (φ ψ : SimplicialMap K L) :
    AreContiguous φ ψ ↔ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) :=
  ⟨contig_to_h φ ψ, h_to_contig φ ψ⟩

theorem sym_symm (φ ψ : SimplicialMap K L)
    (h : ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ)) :
    ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap φ) := by
  have hc := h_to_contig φ ψ h
  refine contig_to_h ψ φ (fun σ hσ => ?_)
  rw [Finset.union_comm]
  exact hc σ hσ

end Sym

/-! Part 2: ordered bridge -/

theorem ord_bridge {V W : Type} [LinearOrder V] [LinearOrder W]
    {K : SimplicialComplex V} {L : SimplicialComplex W}
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun)
    (hle : ∀ v : V, φ.toFun v ≤ ψ.toFun v) (hc : AreContiguous φ ψ) :
    ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) := by
  unfold ElemSimplicialHomotopy
  refine ⟨⟨fun n (p : {v : Fin (n + 1) →o V // K.simplices (Finset.univ.image v)} × (Fin (n + 1) →o Fin (1 + 1))) =>
    ⟨⟨fun i => if (p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i), ?_⟩, ?_⟩,
    fun θ p => Subtype.ext rfl⟩,
    fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i => by dsimp only <;> first | exact if_pos rfl | rfl)),
    fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i => by dsimp only <;> first | exact if_neg Nat.one_ne_zero | rfl))⟩
  · intro a b hab
    have hv := p.1.1.monotone hab
    have hα := p.2.monotone hab
    rw [Fin.le_def] at hα
    have := (p.2 a).isLt
    dsimp only
    split_ifs with h1 h2 h2
    · exact hφ hv
    · exact le_trans (hφ hv) (hle _)
    · exfalso; omega
    · exact hψ hv
  · refine L.down_closed (hc _ p.1.2) ?_ ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    show (if (p.2 i).val = 0 then φ.toFun (p.1.1 i) else ψ.toFun (p.1.1 i)) ∈ _
    split_ifs
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p.1.1 i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩)

abbrev Kfull (n : ℕ) : SimplicialComplex (Fin n) :=
  ⟨fun σ => σ.Nonempty, fun h => h, fun _ _ h => h⟩

abbrev Lsq : SimplicialComplex (Fin 4) :=
  ⟨fun σ => σ.Nonempty ∧ (σ ⊆ {0, 1, 3} ∨ σ ⊆ {0, 2, 3}), fun h => h.1,
    fun h hs hn => ⟨hn, h.2.elim (fun h' => Or.inl (Finset.Subset.trans hs h'))
      (fun h' => Or.inr (Finset.Subset.trans hs h'))⟩⟩

def f2 (v : Fin 2) : Fin 4 := ⟨v.val, by have := v.isLt; omega⟩
def g2 (v : Fin 2) : Fin 4 := ⟨v.val + 2, by have := v.isLt; omega⟩

theorem f2_013 : ∀ y : Fin 2, f2 y ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
theorem f2_023 : ∀ y : Fin 2, y.val = 0 → f2 y ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
theorem g2_023 : ∀ y : Fin 2, g2 y ∈ ({0, 2, 3} : Finset (Fin 4)) := by decide
theorem g2_013 : ∀ y : Fin 2, y.val ≠ 0 → g2 y ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide

def phi2 : SimplicialMap (Kfull 2) Lsq :=
  ⟨f2, fun {σ} (h : σ.Nonempty) => ⟨h.image _, Or.inl (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact f2_013 y)⟩⟩

def psi2 : SimplicialMap (Kfull 2) Lsq :=
  ⟨g2, fun {σ} (h : σ.Nonempty) => ⟨h.image _, Or.inr (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact g2_023 y)⟩⟩

theorem phi2_mono : Monotone phi2.toFun := fun _ _ h => h
theorem psi2_mono : Monotone psi2.toFun := fun a b h => Nat.add_le_add_right (show a.val ≤ b.val from h) 2

theorem p2b : ∃ (K : SimplicialComplex (Fin 2)) (L : SimplicialComplex (Fin 4))
    (φ ψ : SimplicialMap K L) (hφ : Monotone φ.toFun) (hψ : Monotone ψ.toFun),
    (∀ v : Fin 2, φ.toFun v ≤ ψ.toFun v) ∧
    ElemSimplicialHomotopy (ordSSetMap φ hφ) (ordSSetMap ψ hψ) ∧
    ¬ AreContiguous φ ψ := by
  refine ⟨Kfull 2, Lsq, phi2, psi2, phi2_mono, psi2_mono,
    fun v => Nat.le_add_right v.val 2, ?_, ?_⟩
  · unfold ElemSimplicialHomotopy
    refine ⟨⟨fun n (p : {v : Fin (n + 1) →o Fin 2 // (Kfull 2).simplices (Finset.univ.image v)} × (Fin (n + 1) →o Fin (1 + 1))) =>
      ⟨⟨fun i => if (p.2 i).val = 0 then f2 (p.1.1 i) else g2 (p.1.1 i), ?_⟩, ?_⟩,
      fun θ p => Subtype.ext rfl⟩,
      fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i => by dsimp only <;> first | exact if_pos rfl | rfl)),
      fun n x => Subtype.ext (OrderHom.ext _ _ (funext fun i => by dsimp only <;> first | exact if_neg Nat.one_ne_zero | rfl))⟩
    · intro a b hab
      have hv := p.1.1.monotone hab
      have hα := p.2.monotone hab
      rw [Fin.le_def] at hα
      have := (p.2 a).isLt
      dsimp only
      split_ifs with h1 h2 h2
      · exact phi2_mono hv
      · exact le_trans (phi2_mono hv) (Nat.le_add_right _ 2)
      · exfalso; omega
      · exact psi2_mono hv
    · refine ⟨⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      by_cases hc : ∃ j, (p.2 j).val ≠ 0 ∧ (p.1.1 j).val = 0
      · right
        obtain ⟨j, hj1, hj2⟩ := hc
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        show (if (p.2 i).val = 0 then f2 (p.1.1 i) else g2 (p.1.1 i)) ∈ _
        split_ifs with hi
        · refine f2_023 _ ?_
          rcases le_total i j with hij | hji
          · have := p.1.1.monotone hij
            rw [Fin.le_def] at this
            omega
          · have := p.2.monotone hji
            rw [Fin.le_def] at this
            omega
        · exact g2_023 _
      · left
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        show (if (p.2 i).val = 0 then f2 (p.1.1 i) else g2 (p.1.1 i)) ∈ _
        split_ifs with hi
        · exact f2_013 _
        · exact g2_013 _ (fun h0 => hc ⟨i, hi, h0⟩)
  · intro hc
    have h := hc Finset.univ Finset.univ_nonempty
    have m1 : g2 ⟨0, by decide⟩ ∈ Finset.univ.image phi2.toFun ∪ Finset.univ.image psi2.toFun :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem g2 (Finset.mem_univ _))
    have m2 : f2 ⟨1, by decide⟩ ∈ Finset.univ.image phi2.toFun ∪ Finset.univ.image psi2.toFun :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem f2 (Finset.mem_univ _))
    rcases h with ⟨-, h' | h'⟩
    · exact absurd (h' m1) (by decide)
    · exact absurd (h' m2) (by decide)

/-! Part 4: symSSet counterexample to transitivity -/

abbrev L3 : SimplicialComplex (Fin 3) :=
  ⟨fun σ => σ.Nonempty ∧ (σ ⊆ {0, 1} ∨ σ ⊆ {1, 2}), fun h => h.1,
    fun h hs hn => ⟨hn, h.2.elim (fun h' => Or.inl (Finset.Subset.trans hs h'))
      (fun h' => Or.inr (Finset.Subset.trans hs h'))⟩⟩

def cmap (c : Fin 3) (hc : c ∈ ({0, 1} : Finset (Fin 3)) ∨ c ∈ ({1, 2} : Finset (Fin 3))) :
    SimplicialMap (Kfull 1) L3 :=
  ⟨fun _ => c, fun {σ} (h : σ.Nonempty) => ⟨h.image _, hc.elim
    (fun hc' => Or.inl (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact hc'))
    (fun hc' => Or.inr (fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
      exact hc'))⟩⟩

theorem cm_contig (a b : Fin 3)
    (ha : a ∈ ({0, 1} : Finset (Fin 3)) ∨ a ∈ ({1, 2} : Finset (Fin 3)))
    (hb : b ∈ ({0, 1} : Finset (Fin 3)) ∨ b ∈ ({1, 2} : Finset (Fin 3)))
    (hs : (a ∈ ({0, 1} : Finset (Fin 3)) ∧ b ∈ ({0, 1} : Finset (Fin 3))) ∨
      (a ∈ ({1, 2} : Finset (Fin 3)) ∧ b ∈ ({1, 2} : Finset (Fin 3)))) :
    AreContiguous (cmap a ha) (cmap b hb) := by
  intro σ hσ
  obtain ⟨y, hy⟩ := hσ
  refine ⟨⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem (cmap a ha).toFun hy)⟩, ?_⟩
  have key : ∀ x, x ∈ σ.image (cmap a ha).toFun ∪ σ.image (cmap b hb).toFun → x = a ∨ x = b := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inl rfl
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inr rfl
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (fun x hx => (key x hx).elim (fun e => e ▸ h1) (fun e => e ▸ h2))
  · exact Or.inr (fun x hx => (key x hx).elim (fun e => e ▸ h1) (fun e => e ▸ h2))

theorem p4b : ∃ (K : SimplicialComplex (Fin 1)) (L : SimplicialComplex (Fin 3))
    (φ ψ χ : SimplicialMap K L),
    ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap ψ) ∧
    ElemSimplicialHomotopy (symSSetMap ψ) (symSSetMap χ) ∧
    ¬ ElemSimplicialHomotopy (symSSetMap φ) (symSSetMap χ) := by
  refine ⟨Kfull 1, L3, cmap 0 (Or.inl (by decide)), cmap 1 (Or.inl (by decide)),
    cmap 2 (Or.inr (by decide)),
    contig_to_h _ _ (cm_contig _ _ _ _ (Or.inl ⟨by decide, by decide⟩)),
    contig_to_h _ _ (cm_contig _ _ _ _ (Or.inr ⟨by decide, by decide⟩)), fun h => ?_⟩
  have hc := h_to_contig _ _ h Finset.univ Finset.univ_nonempty
  have m0 : (0 : Fin 3) ∈ Finset.univ.image (cmap 0 (Or.inl (by decide))).toFun ∪
      Finset.univ.image (cmap 2 (Or.inr (by decide))).toFun :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem (cmap 0 (Or.inl (by decide))).toFun (Finset.mem_univ (0 : Fin 1)))
  have m2 : (2 : Fin 3) ∈ Finset.univ.image (cmap 0 (Or.inl (by decide))).toFun ∪
      Finset.univ.image (cmap 2 (Or.inr (by decide))).toFun :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem (cmap 2 (Or.inr (by decide))).toFun (Finset.mem_univ (0 : Fin 1)))
  rcases hc with ⟨-, h' | h'⟩
  · exact absurd (h' m2) (by decide)
  · exact absurd (h' m0) (by decide)

end OMA.S_mo_323719.D230

theorem OMA.solution : type_of% @OMA.S_mo_323719.main :=
  ⟨@fun _ _ _ _ _ _ φ ψ => OMA.S_mo_323719.D230.part1 φ ψ,
    ⟨@fun _ _ _ _ _ _ φ ψ hφ hψ hle hc => OMA.S_mo_323719.D230.ord_bridge φ ψ hφ hψ hle hc,
      OMA.S_mo_323719.D230.p2b⟩,
    ⟨fun _ _ f => OMA.S_mo_323719.D230.refl_h f, OMA.S_mo_323719.D230.p3b,
      OMA.S_mo_323719.D230.p3c⟩,
    ⟨@fun _ _ _ _ _ _ φ ψ h => OMA.S_mo_323719.D230.sym_symm φ ψ h, OMA.S_mo_323719.D230.p4b⟩,
    fun _ hY => ⟨fun f => OMA.S_mo_323719.D230.refl_h f,
      fun f g h => OMA.S_mo_323719.D230.kan_symm hY f g h,
      fun f g h hfg hgh => OMA.S_mo_323719.D230.kan_trans hY f g h hfg hgh⟩⟩
