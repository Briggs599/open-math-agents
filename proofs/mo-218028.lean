import OMAStatements.S_mo_218028

namespace OMA.S_mo_218028
namespace D191

instance (R : Rect) (x y : Nat) : Decidable (R.contains x y) := by
  unfold Rect.contains; infer_instance

theorem ex1 {α : Type} (P : α → Bool) : ∀ l : List α,
    (∃ i : Fin l.length, P (l.get i) = true ∧ ∀ j : Fin l.length, P (l.get j) = true → j = i) ↔
      l.countP P = 1
  | [] => by simp
  | a :: l => by
    have ih := ex1 P l
    rw [List.countP_cons]
    constructor
    · rintro ⟨i, hi, hu⟩
      by_cases ha : P a = true
      · have : i = ⟨0, by simp⟩ := (hu ⟨0, by simp⟩ ha).symm
        subst this
        have h0 : l.countP P = 0 := by
          rw [List.countP_eq_zero]
          intro b hb hpb
          obtain ⟨k, hk', hk⟩ := List.getElem_of_mem hb
          have := hu ⟨k + 1, by simp; omega⟩ (by simp [hk]; exact hpb)
          simp at this
        simp [ha, h0]
      · obtain ⟨i, hil⟩ := i
        cases i with
        | zero => simp at hi; exact absurd hi ha
        | succ k =>
          have hk : k < l.length := by simp at hil; omega
          have := ih.1 ⟨⟨k, hk⟩, by simpa using hi, fun j hj => by
            have := hu ⟨j.1 + 1, by simp⟩ (by simpa using hj)
            apply Fin.ext; simp at this; omega⟩
          simp [ha, this]
    · intro h
      by_cases ha : P a = true
      · simp [ha] at h
        refine ⟨⟨0, by simp⟩, by simpa using ha, fun j hj => ?_⟩
        obtain ⟨j, hjl⟩ := j
        cases j with
        | zero => rfl
        | succ k =>
          exfalso
          have hk : k < l.length := by simp at hjl; omega
          have hmem : l[k] ∈ l := List.getElem_mem hk
          have := h _ hmem
          simp at hj; rw [hj] at this; exact absurd this (by decide)
      · simp [ha] at h
        obtain ⟨⟨i, hi⟩, h1, h2⟩ := ih.2 h
        refine ⟨⟨i + 1, by simp; omega⟩, by simpa using h1, fun j hj => ?_⟩
        obtain ⟨j, hjl⟩ := j
        cases j with
        | zero => simp at hj; exact absurd hj ha
        | succ k =>
          have hk : k < l.length := by simp at hjl; omega
          have := h2 ⟨k, hk⟩ (by simpa using hj)
          simp at this; simp [this]

def cnt (x y : Nat) (Rs : List Rect) : Nat := Rs.countP (fun S => decide (S.contains x y))

theorem disI (R : Rect) (Rs : List Rect) : IsDissection R Rs ↔
    (∀ S ∈ Rs, ∀ x y, S.contains x y → R.contains x y) ∧ ∀ x y, R.contains x y → cnt x y Rs = 1 := by
  unfold IsDissection
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y h => (ex1 _ Rs).1 ?_⟩
    obtain ⟨i, hi, hu⟩ := h2 x y h
    exact ⟨i, by simpa using hi, fun j hj => hu j (by simpa using hj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y h => ?_⟩
    obtain ⟨i, hi, hu⟩ := (ex1 _ Rs).2 (h2 x y h)
    exact ⟨i, by simpa using hi, fun j hj => hu j (by simpa using hj)⟩

theorem p1 (R : Rect) : IsDissection R [R] :=
  (disI R [R]).2 ⟨fun S hS x y h => by simp at hS; subst hS; exact h,
    fun x y h => by simp [cnt, h]⟩

theorem p5 (R : Rect) (Rs Rs' : List Rect) (h : IsDissection R Rs) (hp : List.Perm Rs Rs') :
    IsDissection R Rs' := by
  rw [disI] at h ⊢
  exact ⟨fun S hS => h.1 S (hp.mem_iff.2 hS), fun x y hxy => (hp.countP_eq _).symm.trans (h.2 x y hxy)⟩

theorem p3 (Rs Ts Us : List Rect) (i j : Nat) (hi : i < Rs.length) (hj : j < Ts.length) :
    substAt (substAt Rs i Ts) (i + j) Us = substAt Rs i (substAt Ts j Us) := by
  unfold substAt
  generalize hA : List.take i Rs = A
  generalize hB : List.drop (i + 1) Rs = B
  have hl : A.length = i := by rw [← hA]; simp; omega
  subst hl
  rw [List.append_assoc A Ts B, List.take_length_add_append, show A.length + j + 1 = A.length + (j + 1) by omega,
    List.drop_length_add_append, List.take_append_of_le_length (by omega),
    List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem p4 (Rs Ts Us : List Rect) (i j : Nat) (hij : i < j) (hj : j < Rs.length) :
    substAt (substAt Rs i Ts) (j - 1 + Ts.length) Us = substAt (substAt Rs j Us) i Ts := by
  unfold substAt
  have e1 : List.take (j - 1 + Ts.length) (List.take i Rs ++ Ts ++ List.drop (i + 1) Rs) =
      List.take i Rs ++ Ts ++ List.take (j - 1 - i) (List.drop (i + 1) Rs) := by
    have hl : (List.take i Rs ++ Ts).length = i + Ts.length := by simp; omega
    rw [show j - 1 + Ts.length = (List.take i Rs ++ Ts).length + (j - 1 - i) by omega,
      List.take_length_add_append]
  have e2 : List.drop (j - 1 + Ts.length + 1) (List.take i Rs ++ Ts ++ List.drop (i + 1) Rs) =
      List.drop (j + 1) Rs := by
    have hl : (List.take i Rs ++ Ts).length = i + Ts.length := by simp; omega
    rw [show j - 1 + Ts.length + 1 = (List.take i Rs ++ Ts).length + (j - i) by omega,
      List.drop_length_add_append, List.drop_drop]
    congr 1; omega
  have e3 : List.take i (List.take j Rs ++ Us ++ List.drop (j + 1) Rs) = List.take i Rs := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
    congr 1; omega
  have e4 : List.drop (i + 1) (List.take j Rs ++ Us ++ List.drop (j + 1) Rs) =
      List.drop (i + 1) (List.take j Rs) ++ Us ++ List.drop (j + 1) Rs := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.append_assoc]
  rw [e1, e2, e3, e4, List.drop_take, show j - (i + 1) = j - 1 - i by omega]
  simp only [List.append_assoc]

theorem p2 (R : Rect) (Rs Ts : List Rect) (i : Nat) (hi : i < Rs.length)
    (h1 : IsDissection R Rs) (h2 : IsDissection (Rs.get ⟨i, hi⟩) Ts) :
    IsDissection R (substAt Rs i Ts) := by
  rw [disI] at h1 h2 ⊢
  have hsplit : Rs = List.take i Rs ++ Rs[i] :: List.drop (i + 1) Rs := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hmem : Rs[i] ∈ Rs := List.getElem_mem hi
  refine ⟨fun S hS x y hxy => ?_, fun x y hxy => ?_⟩
  · unfold substAt at hS
    rcases List.mem_append.1 hS with hS | hS
    · rcases List.mem_append.1 hS with hS | hS
      · exact h1.1 S (List.mem_of_mem_take hS) x y hxy
      · exact h1.1 _ hmem x y (h2.1 S hS x y hxy)
    · exact h1.1 S (List.mem_of_mem_drop hS) x y hxy
  · have hc := h1.2 x y hxy
    unfold cnt at hc ⊢
    unfold substAt
    rw [hsplit, List.countP_append, List.countP_cons] at hc
    rw [List.countP_append, List.countP_append]
    by_cases hp : Rs[i].contains x y
    · have := h2.2 x y hp
      unfold cnt at this
      simp only [hp, decide_true, if_true] at hc
      omega
    · have h0 : Ts.countP (fun S => decide (S.contains x y)) = 0 := by
        rw [List.countP_eq_zero]
        intro S hS hc'
        exact hp (h2.1 S hS x y (of_decide_eq_true hc'))
      simp only [hp, decide_false] at hc
      simp at hc
      omega

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem hs_mem (y0 h : Nat) (hh : 0 < h) : ∀ (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w) (x0 : Nat) (S : Rect),
    S ∈ horizStrips x0 y0 h hh ws hw → x0 ≤ S.x0 ∧ S.x1 ≤ x0 + natSum ws ∧ S.y0 = y0 ∧ S.y1 = y0 + h
  | [], _, _, _, hS => nomatch hS
  | w :: ws, hw, x0, S, hS => by
    simp only [horizStrips] at hS
    rcases List.mem_cons.1 hS with rfl | hS
    · show x0 ≤ x0 ∧ x0 + w ≤ x0 + (w + natSum ws) ∧ y0 = y0 ∧ y0 + h = y0 + h; omega
    · have := hs_mem y0 h hh ws (fun u hu => hw u (List.Mem.tail _ hu)) (x0 + w) S hS
      simp only [natSum]; omega

theorem hs_cnt (y0 h : Nat) (hh : 0 < h) : ∀ (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w) (x0 x y : Nat),
    y0 ≤ y → y < y0 + h →
    cnt x y (horizStrips x0 y0 h hh ws hw) = if x0 ≤ x ∧ x < x0 + natSum ws then 1 else 0
  | [], _, x0, x, y, _, _ => by
    show 0 = if x0 ≤ x ∧ x < x0 + 0 then 1 else 0
    rw [if_neg (by omega)]
  | w :: ws, hw, x0, x, y, h1, h2 => by
    have ih := hs_cnt y0 h hh ws (fun u hu => hw u (List.Mem.tail _ hu)) (x0 + w) x y h1 h2
    have hw0 := hw w (List.Mem.head _)
    have hc : (mkStrip x0 y0 w h hw0 hh).contains x y ↔ (x0 ≤ x ∧ x < x0 + w) := by
      show (x0 ≤ x ∧ x < x0 + w ∧ y0 ≤ y ∧ y < y0 + h) ↔ _; omega
    show List.countP _ (mkStrip x0 y0 w h hw0 hh :: horizStrips (x0 + w) y0 h hh ws _) =
      if x0 ≤ x ∧ x < x0 + (w + natSum ws) then 1 else 0
    rw [List.countP_cons]
    unfold cnt at ih
    rw [ih]
    by_cases ha : x0 ≤ x ∧ x < x0 + w
    · rw [if_neg (show ¬(x0 + w ≤ x ∧ x < x0 + w + natSum ws) by omega), if_pos (decide_eq_true (hc.2 ha)),
        if_pos (show x0 ≤ x ∧ x < x0 + (w + natSum ws) by omega)]
    · have hd : decide ((mkStrip x0 y0 w h hw0 hh).contains x y) = false :=
        decide_eq_false (fun h' => ha (hc.1 h'))
      rw [hd]
      by_cases hb : x0 + w ≤ x ∧ x < x0 + w + natSum ws
      · rw [if_pos hb, if_pos (show x0 ≤ x ∧ x < x0 + (w + natSum ws) by omega)]; rfl
      · rw [if_neg hb, if_neg (show ¬(x0 ≤ x ∧ x < x0 + (w + natSum ws)) by omega)]; rfl

theorem p7 : ∀ (x0 y0 h : Nat) (hh : 0 < h) (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w)
      (hne : ws ≠ []),
      IsDissection
        (mkStrip x0 y0 (natSum ws) h
          (by
            cases ws with
            | nil => exact False.elim (hne rfl)
            | cons w ws' =>
              have h1 := hw w (List.Mem.head _)
              simp only [natSum]
              omega)
          hh)
        (horizStrips x0 y0 h hh ws hw) := by
  intro x0 y0 h hh ws hw hne
  rw [disI]
  refine ⟨fun S hS x y hxy => ?_, fun x y hxy => ?_⟩
  · have := hs_mem y0 h hh ws hw x0 S hS
    simp only [Rect.contains, mkStrip] at hxy ⊢; omega
  · simp only [Rect.contains, mkStrip] at hxy
    rw [hs_cnt y0 h hh ws hw x0 x y (by omega) (by omega), if_pos (by omega)]

theorem p9 : dMu 3 ⟨2, 2, 0, by omega, by omega, by omega⟩ = 1 ∧
     dMu 3 ⟨2, 2, 1, by omega, by omega, by omega⟩ = -1 := by decide

theorem p10 : IsDissection square3x3 pinwheel5 := by
  rw [disI]
  refine ⟨fun S hS x y hxy => ?_, fun x y hxy => ?_⟩
  · simp only [pinwheel5, List.mem_cons, List.not_mem_nil, or_false] at hS
    simp only [square3x3, Rect.contains] at hxy ⊢
    rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp only at hxy <;> omega
  · simp only [square3x3, Rect.contains] at hxy
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem p6 (R : Rect) (Rs : List Rect) (_ : IsDissection R Rs) :
    IsDecomposable R Rs ↔ HasProperCoarsening R Rs := by
  constructor
  · rintro ⟨Ps, Ts, i, hi, hP, hT, hd1, hd2, hperm⟩
    have hsplit : Ps = List.take i Ps ++ Ps[i] :: List.drop (i + 1) Ps := by
      rw [List.getElem_cons_drop, List.take_append_drop]
    refine ⟨Ps[i], Ts, List.take i Ps ++ List.drop (i + 1) Ps, hT, ?_, ?_, hd2, ?_⟩
    · have : (List.take i Ps ++ List.drop (i + 1) Ps).length = Ps.length - 1 := by simp; omega
      omega
    · refine List.Perm.trans ?_ hperm
      unfold substAt
      exact List.perm_iff_count.2 (fun a => by simp only [List.count_append]; omega)
    · refine p5 R Ps _ hd1 ?_
      conv => lhs; rw [hsplit]
      exact List.perm_middle
  · rintro ⟨S, Ts, Us, hT, hU, hperm, hd1, hd2⟩
    refine ⟨S :: Us, Ts, 0, by simp, by simp; omega, hT, hd2, hd1, ?_⟩
    simpa [substAt] using hperm

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

def subc (a b c d : Nat) (P : Rect) : Bool := decide (a ≤ P.x0 ∧ P.x1 ≤ b ∧ c ≤ P.y0 ∧ P.y1 ≤ d)
def cov (a b c d : Nat) : Bool :=
  (List.range 3).all fun x => (List.range 3).all fun y =>
    !(decide (a ≤ x ∧ x < b ∧ c ≤ y ∧ y < d)) ||
      pinwheel5.any fun P => subc a b c d P && decide (P.contains x y)
def okc (a b c d : Nat) : Bool :=
  !(cov a b c d) || decide (pinwheel5.countP (subc a b c d) ≤ 1) || decide (a = 0 ∧ b = 3 ∧ c = 0 ∧ d = 3)
theorem pinfinB : (List.range 3).all (fun a => (List.range 4).all fun b => (List.range 3).all fun c =>
    (List.range 4).all fun d => okc a b c d) = true := by decide

end D191
end OMA.S_mo_218028

namespace OMA.S_mo_218028
namespace D191

theorem corner (R : Rect) : R.contains R.x0 R.y0 := ⟨Nat.le_refl _, R.hx, Nat.le_refl _, R.hy⟩
theorem corner2 (R : Rect) : R.contains (R.x1 - 1) (R.y1 - 1) := by
  have := R.hx; have := R.hy; exact ⟨by omega, by omega, by omega, by omega⟩

theorem p11 : ¬ IsDecomposable square3x3 pinwheel5 := by
  intro hdec
  obtain ⟨S, Ts, Us, hT, hU, hperm, hd1, hd2⟩ := (p6 _ _ p10).1 hdec
  rw [disI] at hd1 hd2
  have hS := hd2.1 S (List.mem_cons_self ..)
  have c1 := hS _ _ (corner S); have c2 := hS _ _ (corner2 S)
  simp only [square3x3, Rect.contains] at c1 c2
  have hx := S.hx; have hy := S.hy
  have hsub : ∀ T ∈ Ts, subc S.x0 S.x1 S.y0 S.y1 T = true := fun T hT' => by
    have e1 := hd1.1 T hT' _ _ (corner T); have e2 := hd1.1 T hT' _ _ (corner2 T)
    have := T.hx; have := T.hy
    simp only [Rect.contains] at e1 e2
    simp only [subc, decide_eq_true_eq]; omega
  have hcov : cov S.x0 S.x1 S.y0 S.y1 = true := by
    simp only [cov, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    intro x hx3 y hy3
    by_cases hin : S.x0 ≤ x ∧ x < S.x1 ∧ S.y0 ≤ y ∧ y < S.y1
    · right
      have h1 := hd1.2 x y hin
      unfold cnt at h1
      obtain ⟨T, hT', hTc⟩ := List.countP_pos_iff.1 (show 0 < Ts.countP (fun S => decide (S.contains x y)) by omega)
      exact ⟨T, hperm.mem_iff.1 (List.mem_append_left _ hT'), hsub T hT', of_decide_eq_true hTc⟩
    · left; exact hin
  have hcnt : 2 ≤ pinwheel5.countP (subc S.x0 S.x1 S.y0 S.y1) := by
    rw [← hperm.countP_eq, List.countP_append, List.countP_eq_length.2 hsub]; omega
  have hok : okc S.x0 S.x1 S.y0 S.y1 = true := by
    have := pinfinB
    simp only [List.all_eq_true, List.mem_range] at this
    exact this _ (by omega) _ (by omega) _ (by omega) _ (by omega)
  simp only [okc, hcov, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with h | ⟨ha, hb, hc, hd⟩
  · omega
  · obtain ⟨U, hUm⟩ : ∃ U, U ∈ Us := by
      cases Us with
      | nil => simp at hU
      | cons U _ => exact ⟨U, List.mem_cons_self ..⟩
    have hUin := hd2.1 U (List.mem_cons_of_mem _ hUm) _ _ (corner U)
    have h1 := hd2.2 _ _ hUin
    unfold cnt at h1
    rw [List.countP_cons] at h1
    have hSc : S.contains U.x0 U.y0 := by
      simp only [square3x3, Rect.contains] at hUin; simp only [Rect.contains]; omega
    have hUc : 0 < Us.countP (fun S => decide (S.contains U.x0 U.y0)) :=
      List.countP_pos_iff.2 ⟨U, hUm, decide_eq_true (corner U)⟩
    simp only [hSc, decide_true, if_true] at h1
    omega

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem subst_mid (pre cs Ls : List Rect) (c : Rect) :
    substAt (pre ++ c :: cs) pre.length Ls = pre ++ Ls ++ cs := by
  unfold substAt
  rw [List.take_left' rfl, show pre.length + 1 = (pre ++ [c]).length by simp,
    show pre ++ c :: cs = (pre ++ [c]) ++ cs by simp, List.drop_left' rfl]

theorem get_mid (pre cs : List Rect) (c : Rect) (h : pre.length < (pre ++ c :: cs).length) :
    (pre ++ c :: cs).get ⟨pre.length, h⟩ = c := by simp

section
variable (Gen : Rect → List Rect → Type)

mutual
theorem L1 (hG : ∀ c cs, Gen c cs → IsDissection c cs) : ∀ {c : Rect} (t : OpTree Gen c), IsDissection c (OpTree.leaves t)
  | c, .leaf _ => p1 c
  | _, .node g _ ch => by
    have := L2 hG [] ch (hG _ _ g)
    simpa [OpTree.leaves] using this
theorem L2 (hG : ∀ c cs, Gen c cs → IsDissection c cs) : ∀ (pre : List Rect) {cs : List Rect} (ts : OpTreeList Gen cs) {R : Rect},
    IsDissection R (pre ++ cs) → IsDissection R (pre ++ OpTreeList.leaves ts)
  | _, _, .nil, _, h => h
  | pre, _, @OpTreeList.cons _ c cs t ts, R, h => by
    have hl : pre.length < (pre ++ c :: cs).length := by simp
    have h2 := p2 R (pre ++ c :: cs) (OpTree.leaves t) pre.length hl h (by rw [get_mid]; exact L1 hG t)
    rw [subst_mid] at h2
    have := L2 hG (pre ++ OpTree.leaves t) ts h2
    simpa [OpTreeList.leaves, List.append_assoc] using this
end

end

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

section
variable (Gen : Rect → List Rect → Type)

mutual
theorem L4a : ∀ {c : Rect} (t : OpTree Gen c), 1 ≤ (OpTree.leaves t).length
  | _, .leaf _ => by simp [OpTree.leaves]
  | _, .node _ hge ch => by
    have := L4b ch
    simp only [OpTree.leaves]; omega
theorem L4b : ∀ {cs : List Rect} (ts : OpTreeList Gen cs), cs.length ≤ (OpTreeList.leaves ts).length
  | _, .nil => by simp [OpTreeList.leaves]
  | _, .cons t ts => by
    have := L4a t; have := L4b ts
    simp only [OpTreeList.leaves, List.length_append, List.length_cons]; omega
end

theorem L3 (hG : ∀ c cs, Gen c cs → IsDissection c cs) : ∀ (pre : List Rect) {cs : List Rect}
    (ts : OpTreeList Gen cs) (R : Rect), IsDissection R (pre ++ cs) →
    (pre ++ OpTreeList.leaves ts = pre ++ cs) ∨
      ∃ (Ps Ts : List Rect) (i : Nat) (hi : i < Ps.length), (pre ++ cs).length ≤ Ps.length ∧
        2 ≤ Ts.length ∧ IsDissection R Ps ∧ IsDissection (Ps.get ⟨i, hi⟩) Ts ∧
        substAt Ps i Ts = pre ++ OpTreeList.leaves ts
  | _, _, .nil, _, _ => Or.inl rfl
  | pre, _, @OpTreeList.cons _ c cs t ts, R, h => by
    cases t with
    | leaf _ =>
      have h' : IsDissection R ((pre ++ [c]) ++ cs) := by simpa using h
      rcases L3 hG (pre ++ [c]) ts R h' with e | ⟨Ps, Ts, i, hi, hl, hT, h1, h2, h3⟩
      · left
        have : pre ++ OpTreeList.leaves (OpTreeList.cons (OpTree.leaf c) ts) =
            (pre ++ [c]) ++ OpTreeList.leaves ts := by simp [OpTreeList.leaves, OpTree.leaves]
        rw [this, e]; simp
      · right
        refine ⟨Ps, Ts, i, hi, by simpa using hl, hT, h1, h2, ?_⟩
        rw [h3]; simp [OpTreeList.leaves, OpTree.leaves]
    | node g hge ch =>
      right
      have h' : IsDissection R ((pre ++ [c]) ++ cs) := by simpa using h
      have hP := L2 Gen hG (pre ++ [c]) ts h'
      have hl : pre.length < (pre ++ c :: OpTreeList.leaves ts).length := by simp
      have hlen := L4b Gen ts
      have hlen2 := L4b Gen ch
      refine ⟨pre ++ c :: OpTreeList.leaves ts, OpTree.leaves (OpTree.node g hge ch), pre.length, hl,
        by simp; omega, by simp only [OpTree.leaves]; omega, by simpa using hP,
        by rw [get_mid]; exact L1 Gen hG _, ?_⟩
      rw [subst_mid]; simp [OpTreeList.leaves]
end

theorem p12 : ∀ (Gen : Rect → List Rect → Type),
      (∀ c cs, Gen c cs → IsDissection c cs) →
      (∀ c Rs, IsDissection c Rs → ∃ t : OpTree Gen c, List.Perm t.leaves Rs) →
      ∃ cs : List Rect, cs.length = 5 ∧ List.Perm cs pinwheel5 ∧ Nonempty (Gen square3x3 cs) := by
  intro Gen hG hT
  obtain ⟨t, ht⟩ := hT _ _ p10
  cases t with
  | leaf _ =>
    have := ht.length_eq
    simp [OpTree.leaves, pinwheel5] at this
  | @node _ cs g hge ch =>
    rcases L3 Gen hG [] ch _ (hG _ _ g) with e | ⟨Ps, Ts, i, hi, hl, hTl, h1, h2, h3⟩
    · simp only [List.nil_append] at e
      have hp : List.Perm cs pinwheel5 := by simpa [OpTree.leaves, e] using ht
      exact ⟨cs, by rw [hp.length_eq]; rfl, hp, ⟨g⟩⟩
    · exfalso
      apply p11
      refine ⟨Ps, Ts, i, hi, by simp at hl; omega, hTl, h1, h2, ?_⟩
      rw [h3]; simpa [OpTree.leaves] using ht

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem d2 {c u v : Rect} (h : IsDissection c [u, v]) :
    (∀ x y, u.contains x y → c.contains x y) ∧ (∀ x y, v.contains x y → c.contains x y) ∧
      ∀ x y, c.contains x y → (u.contains x y ↔ ¬ v.contains x y) := by
  rw [disI] at h
  refine ⟨h.1 u (by simp), h.1 v (by simp), fun x y hxy => ?_⟩
  have := h.2 x y hxy
  unfold cnt at this
  simp only [List.countP_cons, List.countP_nil] at this
  by_cases hu : u.contains x y <;> by_cases hv : v.contains x y <;> simp_all

def vert (r : Rect) (k : Nat) : Prop := r.x0 = k ∧ r.x1 = k + 1 ∧ r.y0 = 0 ∧ r.y1 = 2

def rootV : BinTree square2x2 → Prop
  | .leaf _ => False
  | @BinTree.bin _ c1 c2 _ _ _ => (vert c1 0 ∧ vert c2 1) ∨ (vert c1 1 ∧ vert c2 0)

theorem stepV {t t' : BinTree square2x2} (hs : QuadStep t t') (hv : rootV t) : rootV t' := by
  cases hs with
  | swap t1 t2 =>
    simp only [rootV] at hv ⊢
    rcases hv with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  | congrL h t2 => exact hv
  | congrR t1 h => exact hv
  | @assocL _ c1 c2 a b c2' hd hd1 hd' hd2 ta tb tc =>
    exfalso
    simp only [rootV, vert] at hv
    obtain ⟨ha1, -, ha3⟩ := d2 hd1
    obtain ⟨hb1, hc1, hb3⟩ := d2 hd2
    have pa := corner a
    have q1 := ha1 _ _ pa
    have pb := hb1 _ _ (corner b); have pb2 := hb1 _ _ (corner2 b)
    have pc := hc1 _ _ (corner c2); have pc2 := hc1 _ _ (corner2 c2)
    have hbc1 : c1.contains b.x0 b.y0 := (d2 hd1).2.1 _ _ (corner b)
    simp only [Rect.contains] at q1 pb pb2 pc pc2 hbc1
    have hin : c2'.contains a.x0 a.y0 := by simp only [Rect.contains]; omega
    have h3 := (hb3 _ _ hin)
    have h4 := ha3 _ _ q1
    simp only [Rect.contains] at h3 h4 pa
    by_cases hbp : b.x0 ≤ a.x0 ∧ a.x0 < b.x1 ∧ b.y0 ≤ a.y0 ∧ a.y0 < b.y1
    · have := h4.1 pa; exact this hbp
    · have hc2 : c2.x0 ≤ a.x0 ∧ a.x0 < c2.x1 ∧ c2.y0 ≤ a.y0 ∧ a.y0 < c2.y1 :=
        Classical.byContradiction fun hn => hbp (h3.2 hn)
      omega
  | @assocR _ c1 c2 b d c1' hd hd2 hd' hd1 ta tb td =>
    exfalso
    simp only [rootV, vert] at hv
    obtain ⟨hb1, hd1', hb3⟩ := d2 hd2
    obtain ⟨hc1, hbb1, hc3⟩ := d2 hd1
    have pd := corner d
    have q1 := hd1' _ _ pd
    have pb := hbb1 _ _ (corner b); have pb2 := hbb1 _ _ (corner2 b)
    have pc := hc1 _ _ (corner c1); have pc2 := hc1 _ _ (corner2 c1)
    have hbc2 : c2.contains b.x0 b.y0 := hb1 _ _ (corner b)
    simp only [Rect.contains] at q1 pb pb2 pc pc2 hbc2
    have hin : c1'.contains d.x0 d.y0 := by simp only [Rect.contains]; omega
    have h3 := hc3 _ _ hin
    have h4 := hb3 _ _ q1
    simp only [Rect.contains] at h3 h4 pd
    by_cases hbp : b.x0 ≤ d.x0 ∧ d.x0 < b.x1 ∧ b.y0 ≤ d.y0 ∧ d.y0 < b.y1
    · exact h4.1 hbp pd
    · have := h3.2 hbp
      omega

theorem equivV {t t' : BinTree square2x2} (he : QuadEquiv t t') (hv : rootV t) : rootV t' := by
  induction he with
  | refl => exact hv
  | step hs _ ih => exact ih (stepV hs hv)

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem hV : IsDissection (⟨0, 2, 0, 2, by omega, by omega⟩ : Rect) [(⟨0, 1, 0, 2, by omega, by omega⟩ : Rect), (⟨1, 2, 0, 2, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

theorem hL : IsDissection (⟨0, 1, 0, 2, by omega, by omega⟩ : Rect) [(⟨0, 1, 0, 1, by omega, by omega⟩ : Rect), (⟨0, 1, 1, 2, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

theorem hR : IsDissection (⟨1, 2, 0, 2, by omega, by omega⟩ : Rect) [(⟨1, 2, 0, 1, by omega, by omega⟩ : Rect), (⟨1, 2, 1, 2, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

theorem hH : IsDissection (⟨0, 2, 0, 2, by omega, by omega⟩ : Rect) [(⟨0, 2, 0, 1, by omega, by omega⟩ : Rect), (⟨0, 2, 1, 2, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

theorem hB : IsDissection (⟨0, 2, 0, 1, by omega, by omega⟩ : Rect) [(⟨0, 1, 0, 1, by omega, by omega⟩ : Rect), (⟨1, 2, 0, 1, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

theorem hT : IsDissection (⟨0, 2, 1, 2, by omega, by omega⟩ : Rect) [(⟨0, 1, 1, 2, by omega, by omega⟩ : Rect), (⟨1, 2, 1, 2, by omega, by omega⟩ : Rect)] := by
  rw [disI]
  refine ⟨fun S hS x y h => ?_, fun x y h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl <;> simp only [Rect.contains] at h ⊢ <;> omega
  · simp only [Rect.contains] at h
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | decide | omega

def tV : BinTree square2x2 :=
  BinTree.bin hV (BinTree.bin hL (.leaf _) (.leaf _)) (BinTree.bin hR (.leaf _) (.leaf _))
def tH : BinTree square2x2 :=
  BinTree.bin hH (BinTree.bin hB (.leaf _) (.leaf _)) (BinTree.bin hT (.leaf _) (.leaf _))

theorem p13 : ∃ (tHV tVH : BinTree square2x2),
      List.Perm tHV.leaves grid4 ∧
      List.Perm tVH.leaves grid4 ∧
      ¬ QuadEquiv tHV tVH := by
  refine ⟨tV, tH, by decide, by decide, fun he => ?_⟩
  have := equivV he (Or.inl ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩)
  simp only [tH, rootV, vert] at this
  omega

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem isum_app (l1 l2 : List Int) : intSum (l1 ++ l2) = intSum l1 + intSum l2 := by
  induction l1 with
  | nil => simp [intSum]
  | cons x l ih => simp only [List.cons_append, intSum, ih]; omega

def ind (P Q I : Nat) (c : Int) (t : W2Tree) : Int := if t.p = P ∧ t.q = Q ∧ t.i = I then c else 0

theorem e1 (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (P Q I : Nat) (c : Int) : ∀ k (hk : k ≤ p),
    intSum ((enumW2ForPQ p q hp hq k hk).map (ind P Q I c)) = if p = P ∧ q = Q ∧ I < k then c else 0
  | 0, _ => by simp [enumW2ForPQ, intSum]
  | k + 1, hk => by
    have ih := e1 p q hp hq P Q I c k (Nat.le_of_lt hk)
    simp only [enumW2ForPQ, List.map_cons, intSum, ih, ind]
    by_cases h1 : p = P ∧ q = Q ∧ k = I
    · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h1]
      by_cases h2 : p = P ∧ q = Q ∧ I < k
      · rw [if_pos h2, if_pos (by omega)]; omega
      · rw [if_neg h2, if_neg (by omega)]; omega

theorem e2 (n P Q I : Nat) (c : Int) : ∀ k,
    intSum ((enumW2Aux n k).map (ind P Q I c)) =
      if P + Q = n + 1 ∧ 2 ≤ P ∧ P ≤ k + 1 ∧ 2 ≤ Q ∧ I < P then c else 0
  | 0 => by simp [enumW2Aux, intSum]; omega
  | k + 1 => by
    have ih := e2 n P Q I c k
    simp only [enumW2Aux]
    split
    · rename_i h
      rw [List.map_append, isum_app, ih, e1]
      by_cases h1 : k + 2 = P ∧ n + 1 - (k + 2) = Q ∧ I < k + 2
      · rw [if_pos h1, if_neg (by omega), if_pos (by omega)]; omega
      · rw [if_neg h1]
        by_cases h2 : P + Q = n + 1 ∧ 2 ≤ P ∧ P ≤ k + 1 ∧ 2 ≤ Q ∧ I < P
        · rw [if_pos h2, if_pos (by omega)]; omega
        · rw [if_neg h2, if_neg (by omega)]; omega
    · rename_i h
      rw [ih]
      by_cases h2 : P + Q = n + 1 ∧ 2 ≤ P ∧ P ≤ k + 1 ∧ 2 ≤ Q ∧ I < P
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem eAll (n P Q I : Nat) (c : Int) :
    intSum ((allW2Trees n).map (ind P Q I c)) = if P + Q = n + 1 ∧ 2 ≤ P ∧ 2 ≤ Q ∧ I < P then c else 0 := by
  unfold allW2Trees
  rw [e2]
  by_cases h : P + Q = n + 1 ∧ 2 ≤ P ∧ 2 ≤ Q ∧ I < P
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem isum_add (f g : W2Tree → Int) : ∀ l : List W2Tree,
    intSum (l.map (fun t => f t + g t)) = intSum (l.map f) + intSum (l.map g)
  | [] => rfl
  | t :: l => by simp only [List.map_cons, intSum, isum_add f g l]; omega

theorem isum_congr (f g : W2Tree → Int) (h : ∀ t, f t = g t) : ∀ l : List W2Tree,
    intSum (l.map f) = intSum (l.map g)
  | [] => rfl
  | t :: l => by simp only [List.map_cons, intSum, h t, isum_congr f g h l]

def dV (n p q i : Nat) : Int := if p + q = n + 1 then stasheffSign p q i else 0

theorem dMu_eq (n : Nat) (t : W2Tree) : dMu n t = dV n t.p t.q t.i := rfl

theorem pt_ind (n P Q I : Nat) (v : Int) (t : W2Tree) :
    dMu n t * (if t.p = P ∧ t.q = Q ∧ t.i = I then v else 0) = ind P Q I (dV n P Q I * v) t := by
  unfold ind
  by_cases h : t.p = P ∧ t.q = Q ∧ t.i = I
  · rw [if_pos h, if_pos h, dMu_eq, h.1, h.2.1, h.2.2]
  · rw [if_neg h, if_neg h, Int.mul_zero]

theorem p8 : ∀ (n : Nat) (u : W3Tree), 2 ≤ n → dSquaredCoeff n u = 0 := by
  intro n u _
  unfold dSquaredCoeff
  cases u with
  | seq r s t a b hr hs ht ha hb =>
    rw [isum_congr _ (fun t0 => ind (r + s - 1) t (a + b) (dV n (r + s - 1) t (a + b) * stasheffSign r s a) t0 +
      ind r (s + t - 1) a (dV n r (s + t - 1) a * ((if (r - 2) % 2 = 0 then 1 else -1) * stasheffSign s t b)) t0)
      (fun t0 => by rw [← pt_ind, ← pt_ind, ← Int.mul_add]; rfl), isum_add, eAll, eAll]
    by_cases hn : r + s - 1 + t = n + 1
    · rw [if_pos (by omega), if_pos (by omega)]
      unfold dV
      rw [if_pos hn, if_pos (by omega)]
      simp only [stasheffSign]
      rw [Nat.add_mul, show s + t - 1 - 1 = (s - 1) + (t - 1) by omega, Nat.mul_add]
      split <;> split <;> split <;> split <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; rfl
  | par r s t a b hr hs ht ha hb =>
    rw [isum_congr _ (fun t0 => ind (r + s - 1) t (b + s - 1) (dV n (r + s - 1) t (b + s - 1) * stasheffSign r s a) t0 +
      ind (r + t - 1) s a (dV n (r + t - 1) s a * ((if ((s - 2) * (t - 2)) % 2 = 0 then 1 else -1) * stasheffSign r t b)) t0)
      (fun t0 => by rw [← pt_ind, ← pt_ind, ← Int.mul_add]; rfl), isum_add, eAll, eAll]
    by_cases hn : r + s - 1 + t = n + 1
    · rw [if_pos (by omega), if_pos (by omega)]
      unfold dV
      rw [if_pos hn, if_pos (by omega)]
      obtain ⟨s2, rfl⟩ : ∃ s2, s = s2 + 2 := ⟨s - 2, by omega⟩
      obtain ⟨t2, rfl⟩ : ∃ t2, t = t2 + 2 := ⟨t - 2, by omega⟩
      simp only [stasheffSign]
      rw [show b + (s2 + 2) - 1 = b + (s2 + 1) by omega, show s2 + 2 - 1 = s2 + 1 by omega,
        show t2 + 2 - 1 = t2 + 1 by omega, show s2 + 2 - 2 = s2 by omega, show t2 + 2 - 2 = t2 by omega]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      split <;> split <;> split <;> split <;> split <;> omega
    · rw [if_neg (by omega), if_neg (by omega)]; rfl

end D191
end OMA.S_mo_218028
namespace OMA.S_mo_218028
namespace D191

theorem mainP : type_of% @main :=
  ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩

end D191
end OMA.S_mo_218028
theorem OMA.solution : type_of% @OMA.S_mo_218028.main := OMA.S_mo_218028.D191.mainP
