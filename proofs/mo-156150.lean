import OMAStatements.S_mo_156150

/-! Own proof of mo-156150 (lane D164): stable moves induce bijections of representation
spaces (stabilization adds a generator forced by the new band); in abelian groups every band
identifies its endpoints; the two one-band presentations x1 = x0 and (x0 x1) x0 (x0 x1)^-1 = x1
agree abelianly but have 6 vs 12 representations into S3 (pigeonhole). -/

namespace OMA.S_mo_156150

section GL
variable (G : Grp)

theorem g_cancel_left {a b c : G.Carrier} (h : G.mul a b = G.mul a c) : b = c := by
  have e := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at e
  exact e

theorem g_inv_eq {a b : G.Carrier} (h : G.mul a b = G.one) : G.inv a = b := by
  apply g_cancel_left G (a := a)
  rw [G.mul_right_inv, h]

theorem g_inv_mul (a b : G.Carrier) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply g_inv_eq
  rw [G.mul_assoc, ← G.mul_assoc b, G.mul_right_inv, G.one_mul, G.mul_right_inv]

theorem g_inv_inv (a : G.Carrier) : G.inv (G.inv a) = a := g_inv_eq G (G.mul_left_inv a)

theorem g_inv_one : G.inv G.one = G.one := g_inv_eq G (G.one_mul G.one)

theorem conj_back (W d : G.Carrier) :
    G.mul (G.mul W (G.mul (G.mul (G.inv W) d) W)) (G.inv W) = d := by
  rw [← G.mul_assoc W, ← G.mul_assoc W, G.mul_right_inv, G.one_mul, G.mul_assoc,
    G.mul_right_inv, G.mul_one]

theorem conj_fwd (W s : G.Carrier) :
    G.mul (G.mul (G.inv W) (G.mul (G.mul W s) (G.inv W))) W = s := by
  rw [← G.mul_assoc (G.inv W), ← G.mul_assoc (G.inv W), G.mul_left_inv, G.one_mul, G.mul_assoc,
    G.mul_left_inv, G.mul_one]

theorem conj_iff (W s d : G.Carrier) :
    G.mul (G.mul (G.inv W) d) W = s ↔ G.mul (G.mul W s) (G.inv W) = d := by
  constructor
  · intro h
    rw [← h]
    exact conj_back G W d
  · intro h
    rw [← h]
    exact conj_fwd G W s

theorem eval_append {m : Nat} (ρ : Fin m → G.Carrier) (u v : Word m) :
    evalWord G ρ (u ++ v) = G.mul (evalWord G ρ u) (evalWord G ρ v) := by
  induction u with
  | nil =>
    show evalWord G ρ v = G.mul G.one (evalWord G ρ v)
    rw [G.one_mul]
  | cons x u ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · show G.mul (G.inv (ρ i)) (evalWord G ρ (u ++ v)) =
        G.mul (G.mul (G.inv (ρ i)) (evalWord G ρ u)) (evalWord G ρ v)
      rw [ih, G.mul_assoc]
    · show G.mul (ρ i) (evalWord G ρ (u ++ v)) =
        G.mul (G.mul (ρ i) (evalWord G ρ u)) (evalWord G ρ v)
      rw [ih, G.mul_assoc]

theorem eval_invert {m : Nat} (ρ : Fin m → G.Carrier) (w : Word m) :
    evalWord G ρ (invertWord w) = G.inv (evalWord G ρ w) := by
  induction w with
  | nil =>
    show G.one = G.inv G.one
    rw [g_inv_one]
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · show evalWord G ρ (invertWord w ++ [(i, true)]) = G.inv (G.mul (G.inv (ρ i)) (evalWord G ρ w))
      rw [eval_append, ih, g_inv_mul, g_inv_inv]
      show G.mul (G.inv (evalWord G ρ w)) (G.mul (ρ i) G.one) = _
      rw [G.mul_one]
    · show evalWord G ρ (invertWord w ++ [(i, false)]) = G.inv (G.mul (ρ i) (evalWord G ρ w))
      rw [eval_append, ih, g_inv_mul]
      show G.mul (G.inv (evalWord G ρ w)) (G.mul (G.inv (ρ i)) G.one) = _
      rw [G.mul_one]

theorem eval_map {m m' : Nat} (f : Fin m → Fin m') (ρ : Fin m' → G.Carrier) (w : Word m) :
    evalWord G ρ (w.map (fun p => (f p.1, p.2))) = evalWord G (fun i => ρ (f i)) w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · show G.mul (G.inv (ρ (f i))) (evalWord G ρ (w.map (fun p => (f p.1, p.2)))) = _
      rw [ih]
      rfl
    · show G.mul (ρ (f i)) (evalWord G ρ (w.map (fun p => (f p.1, p.2)))) = _
      rw [ih]
      rfl

end GL

def Rel (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) : Prop :=
  G.mul (G.mul (evalWord G ρ b.conj) (ρ b.src)) (G.inv (evalWord G ρ b.conj)) = ρ b.dst

theorem all_split {α : Type} (R : α → Prop) (pre post : List α) (c : α) :
    (∀ x, x ∈ pre ++ c :: post → R x) ↔
      (∀ x, x ∈ pre → R x) ∧ R c ∧ (∀ x, x ∈ post → R x) := by
  constructor
  · intro h
    refine ⟨fun x hx => h x (List.mem_append.mpr (Or.inl hx)), h c ?_,
      fun x hx => h x (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hx)))⟩
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  · rintro ⟨h1, h2, h3⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact h2
      · exact h3 x hx

theorem bij_same (P : RibbonPres) (L : List (BandRel (P.numDisks + 1))) (G : Grp)
    (h : ∀ ρ, IsRibbonRep P G ρ ↔ (∀ b, b ∈ L → Rel G ρ b)) :
    RepBijection P ⟨P.numDisks, L⟩ G :=
  ⟨fun r => ⟨r.1, (h r.1).mp r.2⟩, fun r => ⟨r.1, (h r.1).mpr r.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem rel_invert (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) :
    Rel G ρ (invertBand b) ↔ Rel G ρ b := by
  show G.mul (G.mul (evalWord G ρ (invertWord b.conj)) (ρ b.dst))
      (G.inv (evalWord G ρ (invertWord b.conj))) = ρ b.src ↔ _
  rw [eval_invert, g_inv_inv]
  exact conj_iff G _ _ _

theorem rel_slide (G : Grp) {m : Nat} (ρ : Fin m → G.Carrier) (b : BandRel m) :
    Rel G ρ { src := b.src, dst := b.dst, conj := b.conj ++ [(b.src, true)] } ↔ Rel G ρ b := by
  show G.mul (G.mul (evalWord G ρ (b.conj ++ [(b.src, true)])) (ρ b.src))
      (G.inv (evalWord G ρ (b.conj ++ [(b.src, true)]))) = ρ b.dst ↔ _
  rw [eval_append]
  show G.mul (G.mul (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one)) (ρ b.src))
      (G.inv (G.mul (evalWord G ρ b.conj) (G.mul (ρ b.src) G.one))) = ρ b.dst ↔ _
  rw [G.mul_one, g_inv_mul, G.mul_assoc (G.mul (evalWord G ρ b.conj) (ρ b.src)),
    ← G.mul_assoc (ρ b.src), G.mul_right_inv, G.one_mul]
  exact Iff.rfl

def extF (G : Grp) {n : Nat} (ρ : Fin (n + 1) → G.Carrier) (v : G.Carrier) :
    Fin (n + 1 + 1) → G.Carrier :=
  fun j => if h : j.val < n + 1 then ρ ⟨j.val, h⟩ else v

theorem extF_cs (G : Grp) {n : Nat} (ρ : Fin (n + 1) → G.Carrier) (v : G.Carrier)
    (i : Fin (n + 1)) : extF G ρ v (Fin.castSucc i) = ρ i := by
  unfold extF
  exact dif_pos (show (Fin.castSucc i).val < n + 1 from i.isLt)

theorem extF_last (G : Grp) {n : Nat} (ρ : Fin (n + 1) → G.Carrier) (v : G.Carrier) :
    extF G ρ v (Fin.last (n + 1)) = v := by
  unfold extF
  rw [dif_neg (by simp)]

theorem stab_iff (G : Grp) (P : RibbonPres) (a : Fin (P.numDisks + 1))
    (w : Word (P.numDisks + 1)) (ρ' : Fin (P.numDisks + 1 + 1) → G.Carrier) :
    IsRibbonRep (stabilize P a w) G ρ' ↔
      G.mul (G.mul (evalWord G (fun i => ρ' (Fin.castSucc i)) w) (ρ' a.castSucc))
          (G.inv (evalWord G (fun i => ρ' (Fin.castSucc i)) w)) = ρ' (Fin.last _) ∧
      IsRibbonRep P G (fun i => ρ' (Fin.castSucc i)) := by
  have hrel : ∀ b : BandRel (P.numDisks + 1),
      Rel G ρ' (⟨b.src.castSucc, b.dst.castSucc,
        b.conj.map (fun p => (p.1.castSucc, p.2))⟩ : BandRel (P.numDisks + 1 + 1)) ↔
      Rel G (fun i => ρ' (Fin.castSucc i)) b := by
    intro b
    show G.mul (G.mul (evalWord G ρ' (b.conj.map (fun p => (p.1.castSucc, p.2))))
        (ρ' b.src.castSucc)) (G.inv (evalWord G ρ' (b.conj.map (fun p => (p.1.castSucc, p.2))))) =
        ρ' b.dst.castSucc ↔ _
    rw [eval_map]
    exact Iff.rfl
  constructor
  · intro h
    refine ⟨?_, fun b hb => ?_⟩
    · have := h _ (List.mem_cons_self ..)
      have e : Rel G ρ' (⟨a.castSucc, Fin.last (P.numDisks + 1),
          w.map (fun p => (p.1.castSucc, p.2))⟩ : BandRel (P.numDisks + 1 + 1)) := this
      unfold Rel at e
      rw [eval_map] at e
      exact e
    · exact (hrel b).mp (h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩)))
  · rintro ⟨h1, h2⟩ b hb
    rcases List.mem_cons.mp hb with hb | hb
    · rw [hb]
      show G.mul (G.mul (evalWord G ρ' (w.map (fun p => (p.1.castSucc, p.2)))) (ρ' a.castSucc))
        (G.inv (evalWord G ρ' (w.map (fun p => (p.1.castSucc, p.2))))) = ρ' (Fin.last _)
      rw [eval_map]
      exact h1
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      exact (hrel b0).mpr (h2 b0 hb0)

theorem stab_bij (P : RibbonPres) (a : Fin (P.numDisks + 1)) (w : Word (P.numDisks + 1))
    (G : Grp) : RepBijection P (stabilize P a w) G := by
  let V : (Fin (P.numDisks + 1) → G.Carrier) → G.Carrier := fun ρ =>
    G.mul (G.mul (evalWord G ρ w) (ρ a)) (G.inv (evalWord G ρ w))
  have hcs : ∀ ρ : Fin (P.numDisks + 1) → G.Carrier,
      (fun i => extF G ρ (V ρ) (Fin.castSucc i)) = ρ := fun ρ => funext (extF_cs G ρ _)
  refine ⟨fun r => ⟨extF G r.1 (V r.1), ?_⟩, fun r => ⟨fun i => r.1 (Fin.castSucc i), ?_⟩,
    fun r => ?_, fun r => ?_⟩
  · rw [stab_iff, hcs, extF_cs, extF_last]
    exact ⟨rfl, r.2⟩
  · exact ((stab_iff G P a w r.1).mp r.2).2
  · apply Subtype.ext
    exact hcs r.1
  · apply Subtype.ext
    have h1 := ((stab_iff G P a w r.1).mp r.2).1
    funext j
    show extF G (fun i => r.1 (Fin.castSucc i)) (V (fun i => r.1 (Fin.castSucc i))) j = r.1 j
    unfold extF
    by_cases hj : j.val < P.numDisks + 1
    · rw [dif_pos hj]
      congr 1
    · rw [dif_neg hj]
      have hlt : j.val < P.numDisks + 1 + 1 := j.isLt
      have hjl : j = Fin.last (P.numDisks + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      rw [hjl]
      exact h1

theorem part1 : ∀ P Q : RibbonPres, StableEquiv P Q → ∀ G : Grp, RepBijection P Q G := by
  intro P Q h
  induction h with
  | refl P => exact fun G => ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  | symm _ ih =>
    intro G
    obtain ⟨f, g, h1, h2⟩ := ih G
    exact ⟨g, f, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    intro G
    obtain ⟨f1, g1, a1, b1⟩ := ih1 G
    obtain ⟨f2, g2, a2, b2⟩ := ih2 G
    exact ⟨fun x => f2 (f1 x), fun y => g1 (g2 y),
      fun x => by show g1 (g2 (f2 (f1 x))) = x; rw [a2, a1],
      fun y => by show f2 (f1 (g1 (g2 y))) = y; rw [b1, b2]⟩
  | stab P a w => exact fun G => stab_bij P a w G
  | invBand P pre post b hb =>
    intro G
    apply bij_same
    intro ρ
    unfold IsRibbonRep
    rw [hb]
    show (∀ x, x ∈ pre ++ b :: post → Rel G ρ x) ↔ (∀ x, x ∈ pre ++ invertBand b :: post → Rel G ρ x)
    rw [all_split, all_split, rel_invert]
  | swapBands P pre post b₁ b₂ hb =>
    intro G
    apply bij_same
    intro ρ
    unfold IsRibbonRep
    rw [hb]
    show (∀ x, x ∈ pre ++ b₁ :: b₂ :: post → Rel G ρ x) ↔
      (∀ x, x ∈ pre ++ b₂ :: b₁ :: post → Rel G ρ x)
    rw [all_split, all_split, List.forall_mem_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h3, h2, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h3, h2, h4⟩
  | selfSlide P pre post b hb =>
    intro G
    apply bij_same
    intro ρ
    unfold IsRibbonRep
    rw [hb]
    show (∀ x, x ∈ pre ++ b :: post → Rel G ρ x) ↔
      (∀ x, x ∈ pre ++ { src := b.src, dst := b.dst, conj := b.conj ++ [(b.src, true)] } :: post →
        Rel G ρ x)
    rw [all_split, all_split, rel_slide]

theorem part2 : ∀ P : RibbonPres, IsConnectedRibbon P →
    ∀ G : Grp, (∀ x y, G.mul x y = G.mul y x) →
    ∀ ρ, IsRibbonRep P G ρ → ∀ i, ρ i = ρ ⟨0, Nat.zero_lt_succ _⟩ := by
  intro P hP G hc ρ hρ
  have hband : ∀ b, b ∈ P.bands → ρ b.src = ρ b.dst := by
    intro b hb
    have e := hρ b hb
    rw [hc (evalWord G ρ b.conj) (ρ b.src), G.mul_assoc, G.mul_right_inv, G.mul_one] at e
    exact e
  have key : ∀ i k, BandReach P i k → ρ i = ρ k := by
    intro i k h
    induction h with
    | refl i => rfl
    | step_fwd hb _ ih => exact (hband _ hb).trans ih
    | step_bwd hb _ ih => exact (hband _ hb).symm.trans ih
  intro i
  exact (key _ _ (hP.2 i)).symm

theorem pigeon : ∀ n (f : Fin (n + 1) → Fin n), ∃ i j, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro f; exact (f 0).elim0
  | succ n ih =>
    intro f
    by_cases hex : ∃ i : Fin (n + 1), f (Fin.castSucc i) = f (Fin.last (n + 1))
    · obtain ⟨i, hi⟩ := hex
      refine ⟨Fin.castSucc i, Fin.last (n + 1), ?_, hi⟩
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · have hne : ∀ i : Fin (n + 1), (f (Fin.castSucc i)).val ≠ (f (Fin.last (n + 1))).val :=
        fun i h => hex ⟨i, Fin.ext h⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        if h : (f (Fin.castSucc i)).val < (f (Fin.last (n + 1))).val then
          ⟨(f (Fin.castSucc i)).val, by have := (f (Fin.last (n + 1))).isLt; omega⟩
        else
          ⟨(f (Fin.castSucc i)).val - 1, by
            have := (f (Fin.castSucc i)).isLt; have := hne i; omega⟩
      obtain ⟨i, j, hij, hg⟩ := ih g
      refine ⟨Fin.castSucc i, Fin.castSucc j, fun h => hij (Fin.ext (by have e := congrArg Fin.val h; exact e)), ?_⟩
      apply Fin.ext
      have hv := congrArg Fin.val hg
      have hi := hne i
      have hj := hne j
      simp only [g] at hv
      split at hv <;> split at hv <;> simp at hv <;> omega

def mul6 (i j : Fin 6) : Fin 6 :=
  ([0, 1, 2, 3, 4, 5, 1, 0, 4, 5, 2, 3, 2, 3, 0, 1, 5, 4, 3, 2, 5, 4, 0, 1,
    4, 5, 1, 0, 3, 2, 5, 4, 3, 2, 1, 0] : List (Fin 6)).getD (6 * i.val + j.val) 0

def inv6 (i : Fin 6) : Fin 6 := ([0, 1, 2, 4, 3, 5] : List (Fin 6)).getD i.val 0

def S3 : Grp where
  Carrier := Fin 6
  one := 0
  mul := mul6
  inv := inv6
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

def P1 : RibbonPres := ⟨1, [⟨0, 1, []⟩]⟩
def P2 : RibbonPres := ⟨1, [⟨0, 1, [(0, true), (1, true)]⟩]⟩

theorem single_iff {α : Type} (R : α → Prop) (c : α) : (∀ x, x ∈ [c] → R x) ↔ R c := by
  constructor
  · intro h
    exact h c (List.mem_cons_self ..)
  · intro h x hx
    rw [List.mem_singleton.mp hx]
    exact h

theorem rep1_iff (G : Grp) (ρ : Fin 2 → G.Carrier) :
    IsRibbonRep P1 G ρ ↔ ρ 0 = ρ 1 := by
  show (∀ x, x ∈ [(⟨0, 1, []⟩ : BandRel 2)] → Rel G ρ x) ↔ _
  rw [single_iff]
  show G.mul (G.mul G.one (ρ 0)) (G.inv G.one) = ρ 1 ↔ _
  rw [G.one_mul, g_inv_one, G.mul_one]

theorem rep2_iff_ab (G : Grp) (hc : ∀ x y, G.mul x y = G.mul y x) (ρ : Fin 2 → G.Carrier) :
    IsRibbonRep P2 G ρ ↔ ρ 0 = ρ 1 := by
  show (∀ x, x ∈ [(⟨0, 1, [(0, true), (1, true)]⟩ : BandRel 2)] → Rel G ρ x) ↔ _
  rw [single_iff]
  show G.mul (G.mul (G.mul (ρ 0) (G.mul (ρ 1) G.one)) (ρ 0))
    (G.inv (G.mul (ρ 0) (G.mul (ρ 1) G.one))) = ρ 1 ↔ _
  rw [hc (G.mul (ρ 0) (G.mul (ρ 1) G.one)) (ρ 0), G.mul_assoc, G.mul_right_inv, G.mul_one]

theorem rep2_mk (ρ : Fin 2 → Fin 6)
    (h : S3.mul (S3.mul (S3.mul (ρ 0) (S3.mul (ρ 1) S3.one)) (ρ 0))
      (S3.inv (S3.mul (ρ 0) (S3.mul (ρ 1) S3.one))) = ρ 1) : IsRibbonRep P2 S3 ρ := by
  show (∀ x, x ∈ [(⟨0, 1, [(0, true), (1, true)]⟩ : BandRel 2)] → Rel S3 ρ x)
  rw [single_iff]
  exact h

def r7 : Fin 7 → (Fin 2 → Fin 6) := fun k =>
  match k.val with
  | 0 => fun _ => 0
  | 1 => fun _ => 1
  | 2 => fun _ => 2
  | 3 => fun _ => 3
  | 4 => fun _ => 4
  | 5 => fun _ => 5
  | _ => fun i => if i.val = 0 then 1 else 2

theorem r7_rep : ∀ k : Fin 7, mul6 (mul6 (mul6 (r7 k 0) (mul6 (r7 k 1) 0)) (r7 k 0))
    (inv6 (mul6 (r7 k 0) (mul6 (r7 k 1) 0))) = r7 k 1 := by decide

theorem r7_inj : ∀ k k' : Fin 7, r7 k 0 = r7 k' 0 → r7 k 1 = r7 k' 1 → k = k' := by decide

theorem part3 :
    ∃ P₁ P₂ : RibbonPres,
      P₁.numDisks = 1 ∧ P₂.numDisks = 1 ∧
      IsConnectedRibbon P₁ ∧ IsConnectedRibbon P₂ ∧
      (∀ G : Grp, (∀ x y, G.mul x y = G.mul y x) → RepBijection P₁ P₂ G) ∧
      ¬ StableEquiv P₁ P₂ := by
  refine ⟨P1, P2, rfl, rfl, ⟨rfl, fun i => ?_⟩, ⟨rfl, fun i => ?_⟩, fun G hc => ?_, fun h => ?_⟩
  · have hm : (⟨0, 1, []⟩ : BandRel 2) ∈ P1.bands := List.mem_cons_self ..
    have h01 : BandReach P1 ⟨0, Nat.zero_lt_succ _⟩ ⟨1, by decide⟩ :=
      BandReach.step_fwd hm (BandReach.refl _)
    match i with
    | ⟨0, _⟩ => exact BandReach.refl _
    | ⟨1, _⟩ => exact h01
  · have hm : (⟨0, 1, [(0, true), (1, true)]⟩ : BandRel 2) ∈ P2.bands := List.mem_cons_self ..
    have h01 : BandReach P2 ⟨0, Nat.zero_lt_succ _⟩ ⟨1, by decide⟩ :=
      BandReach.step_fwd hm (BandReach.refl _)
    match i with
    | ⟨0, _⟩ => exact BandReach.refl _
    | ⟨1, _⟩ => exact h01
  · exact ⟨fun r => ⟨r.1, (rep2_iff_ab G hc r.1).mpr ((rep1_iff G r.1).mp r.2)⟩,
      fun r => ⟨r.1, (rep1_iff G r.1).mpr ((rep2_iff_ab G hc r.1).mp r.2)⟩,
      fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨fwd, bwd, h1, h2⟩ := part1 P1 P2 h S3
    let rr : Fin 7 → {ρ // IsRibbonRep P2 S3 ρ} := fun k => ⟨r7 k, rep2_mk (r7 k) (r7_rep k)⟩
    let g : Fin 7 → Fin 6 := fun k => (bwd (rr k)).1 0
    obtain ⟨i, j, hij, hg⟩ := pigeon 6 g
    apply hij
    have hb : bwd (rr i) = bwd (rr j) := by
      apply Subtype.ext
      funext t
      have ei := (rep1_iff S3 (bwd (rr i)).1).mp (bwd (rr i)).2
      have ej := (rep1_iff S3 (bwd (rr j)).1).mp (bwd (rr j)).2
      match t with
      | ⟨0, _⟩ => exact hg
      | ⟨1, _⟩ =>
        exact (ei.symm.trans hg).trans ej
    have hr : rr i = rr j := by
      rw [← h2 (rr i), ← h2 (rr j), hb]
    have hv := congrArg Subtype.val hr
    exact r7_inj i j (congrFun hv 0) (congrFun hv 1)

end OMA.S_mo_156150

theorem OMA.solution : type_of% @OMA.S_mo_156150.main := by
  exact ⟨OMA.S_mo_156150.part1, OMA.S_mo_156150.part2, OMA.S_mo_156150.part3⟩
