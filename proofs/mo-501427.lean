import OMAStatements.S_mo_501427

/-! Own proof of mo-501427 (lane D102). (1) is a finite check; (2) uses the multiplicities
`cs i = -M i 0 * M 0 0`, `ds j = -M 0 j * M 0 0`; (3) splits off `span(α₀, β₀)` using
`ω(α₀, β₀) = ε = ±1` and projects the remaining curves; linear independence is transferred by
reindexing the coordinate sums; (4) reroutes any path leaving the rest through the capping disk. -/

namespace OMA.S_mo_501427.Proof

/-! ### Part 4 -/

theorem cap_reach {V : Nat} (G : RegionGraph V) (inRest onBdry : Fin V → Bool)
    (hb : ∀ u v : Fin V, inRest u = true → inRest v = false → G.adj u v → onBdry u = true) :
    ∀ x z, Reachable G.adj x z →
      (inRest x = true → inRest z = true → Reachable (cappedAdj G inRest onBdry) (some x) (some z)) ∧
      (inRest x = false → inRest z = true → Reachable (cappedAdj G inRest onBdry) none (some z)) ∧
      (inRest x = true → inRest z = false → Reachable (cappedAdj G inRest onBdry) (some x) none) := by
  intro x z h
  induction h with
  | refl x =>
    refine ⟨fun _ _ => Reachable.refl _, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
  | @step x y z hxy _ ih =>
    obtain ⟨A, B, C⟩ := ih
    refine ⟨fun hx hz => ?_, fun hx hz => ?_, fun hx hz => ?_⟩
    · cases hy : inRest y
      · exact Reachable.step (show cappedAdj G inRest onBdry (some x) none from
          ⟨hx, hb x y hx hy hxy⟩) (B hy hz)
      · exact Reachable.step (show cappedAdj G inRest onBdry (some x) (some y) from
          ⟨hx, hy, hxy⟩) (A hy hz)
    · cases hy : inRest y
      · exact B hy hz
      · exact Reachable.step (show cappedAdj G inRest onBdry none (some y) from
          ⟨hy, hb y x hy hx (G.symm x y hxy)⟩) (A hy hz)
    · cases hy : inRest y
      · exact Reachable.step (show cappedAdj G inRest onBdry (some x) none from
          ⟨hx, hb x y hx hy hxy⟩) (Reachable.refl _)
      · exact Reachable.step (show cappedAdj G inRest onBdry (some x) (some y) from
          ⟨hx, hy, hxy⟩) (C hy hz)

/-! ### Part 2 -/

theorem slides (g : Nat) (hg : g ≥ 1) (M : Fin g → Fin g → Int)
    (h : M ⟨0, hg⟩ ⟨0, hg⟩ = 1 ∨ M ⟨0, hg⟩ ⟨0, hg⟩ = -1) :
    ∃ (cs ds : Fin g → Int),
        let M' := applyColSlides (applyRowSlides M cs) ds
        M' ⟨0, hg⟩ ⟨0, hg⟩ = M ⟨0, hg⟩ ⟨0, hg⟩ ∧
        (∀ j : Fin g, j.val ≠ 0 → M' ⟨0, hg⟩ j = 0) ∧
        (∀ i : Fin g, i.val ≠ 0 → M' i ⟨0, hg⟩ = 0) := by
  refine ⟨fun i => -(M i ⟨0, hg⟩ * M ⟨0, hg⟩ ⟨0, hg⟩), fun j => -(M ⟨0, hg⟩ j * M ⟨0, hg⟩ ⟨0, hg⟩),
    ?_, ?_, ?_⟩
  · simp [applyColSlides, applyRowSlides]
  · intro j hj
    simp only [applyColSlides, applyRowSlides, hj, if_false, if_true]
    generalize M ⟨0, hg⟩ j = a at *
    rcases h with h | h <;> rw [h] <;> omega
  · intro i hi
    simp only [applyColSlides, applyRowSlides, hi, if_false, if_true]
    generalize M i ⟨0, hg⟩ = a at *
    rcases h with h | h <;> rw [h] <;> omega

end OMA.S_mo_501427.Proof

namespace OMA.S_mo_501427.Proof

theorem part1 :
    ((∀ x y : Fin 4, ∃ k : Nat, k < 4 ∧ iterPerm boundaryPerm k x = y) ∧
     (∀ x : Fin 4, iterPerm boundaryPerm 4 x = x) ∧
     (∀ k : Nat, 0 < k → k < 4 → ∀ x : Fin 4, iterPerm boundaryPerm k x ≠ x) ∧
     (∀ g : Nat, g ≥ 1 → closedSurfaceEuler g - (1 - 2) + 1 = closedSurfaceEuler (g - 1))) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro k h0 h4
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> decide
  · intro g hg
    unfold closedSurfaceEuler
    omega

end OMA.S_mo_501427.Proof

namespace OMA.S_mo_501427.Proof

def SS : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, h => SS k h + h k

theorem SS_front : ∀ (k : Nat) (h : Nat → Int), SS (k + 1) h = h 0 + SS k (fun j => h (j + 1)) := by
  intro k
  induction k with
  | zero => intro h; show (0 : Int) + h 0 = h 0 + 0; omega
  | succ k ih =>
    intro h
    show SS (k + 1) h + h (k + 1) = _
    rw [ih]
    show h 0 + SS k (fun j => h (j + 1)) + h (k + 1) = h 0 + (SS k (fun j => h (j + 1)) + h (k + 1))
    omega

theorem SS_congr : ∀ (k : Nat) (g h : Nat → Int), (∀ j, j < k → g j = h j) → SS k g = SS k h := by
  intro k
  induction k with
  | zero => intro g h _; rfl
  | succ k ih =>
    intro g h e
    show SS k g + g k = SS k h + h k
    rw [ih g h (fun j hj => e j (Nat.lt_succ_of_lt hj)), e k (Nat.lt_succ_self k)]

theorem SS_add : ∀ (k : Nat) (g h : Nat → Int), SS k (fun j => g j + h j) = SS k g + SS k h := by
  intro k
  induction k with
  | zero => intro g h; rfl
  | succ k ih => intro g h; show SS k _ + (g k + h k) = (SS k g + g k) + (SS k h + h k); rw [ih]; omega

theorem SS_mul : ∀ (k : Nat) (c : Int) (h : Nat → Int), SS k (fun j => h j * c) = SS k h * c := by
  intro k
  induction k with
  | zero => intro c h; show (0 : Int) = 0 * c; rw [Int.zero_mul]
  | succ k ih => intro c h; show SS k _ + h k * c = (SS k h + h k) * c; rw [ih, Int.add_mul]

theorem zsum_apply {d : Nat} : ∀ (k : Nat) (f : Fin k → (Fin d → Int)) (t : Fin d),
    zVecSum k f t = SS k (fun i => if hi : i < k then f ⟨i, hi⟩ t else 0) := by
  intro k
  induction k with
  | zero => intro f t; rfl
  | succ k ih =>
    intro f t
    show zVecSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) t + f ⟨k, Nat.lt_succ_self k⟩ t = _
    rw [ih]
    show _ = SS k _ + (if hi : k < k + 1 then f ⟨k, hi⟩ t else 0)
    rw [dif_pos (Nat.lt_succ_self k)]
    congr 1
    apply SS_congr
    intro j hj
    rw [dif_pos hj, dif_pos (Nat.lt_succ_of_lt hj)]

section Symp

variable {d : Nat} (L : SympLattice d)

theorem om_add_r (u v w : Fin d → Int) : L.ω u (zVecAdd v w) = L.ω u v + L.ω u w := by
  rw [L.ω_skew, L.ω_add_left, L.ω_skew v u, L.ω_skew w u]
  omega

theorem om_smul_r (c : Int) (u v : Fin d → Int) : L.ω u (zVecSmul c v) = c * L.ω u v := by
  rw [L.ω_skew, L.ω_smul_left, L.ω_skew v u, Int.mul_neg, Int.neg_neg]

/-- Transfer of linear independence to the projected family. -/
theorem indep_transfer (g' : Nat) (α : Fin (g' + 1) → (Fin d → Int)) (κ : Fin g' → Int)
    (h : ZLinIndep (g' + 1) α) :
    ZLinIndep g' (fun i => zVecAdd (α ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (zVecSmul (κ i) (α ⟨0, Nat.zero_lt_succ g'⟩))) := by
  intro c hc i
  let C : Fin (g' + 1) → Int := fun j =>
    if hj : j.val = 0 then SS g' (fun m => if hm : m < g' then c ⟨m, hm⟩ * κ ⟨m, hm⟩ else 0)
    else c ⟨j.val - 1, by have := j.isLt; omega⟩
  have hC0 : C ⟨0, Nat.zero_lt_succ g'⟩ =
      SS g' (fun m => if hm : m < g' then c ⟨m, hm⟩ * κ ⟨m, hm⟩ else 0) := dif_pos rfl
  have key := h C (by
    funext t
    have ht := congrFun hc t
    rw [zsum_apply] at ht ⊢
    rw [SS_front]
    simp only [zVecSmul, zVecAdd, zVecZero] at ht ⊢
    rw [dif_pos (Nat.zero_lt_succ g'), hC0]
    have e1 : SS g' (fun j => if hi : j + 1 < g' + 1 then C ⟨j + 1, hi⟩ * α ⟨j + 1, hi⟩ t else 0) =
        SS g' (fun m => if hm : m < g' then c ⟨m, hm⟩ * α ⟨m + 1, Nat.succ_lt_succ hm⟩ t else 0) := by
      apply SS_congr
      intro j hj
      rw [dif_pos (Nat.succ_lt_succ hj), dif_pos hj]
      rfl
    have e2 : SS g' (fun i => if hi : i < g' then c ⟨i, hi⟩ * (α ⟨i + 1, Nat.succ_lt_succ hi⟩ t +
          κ ⟨i, hi⟩ * α ⟨0, Nat.zero_lt_succ g'⟩ t) else 0) =
        SS g' (fun m => if hm : m < g' then c ⟨m, hm⟩ * α ⟨m + 1, Nat.succ_lt_succ hm⟩ t else 0) +
        SS g' (fun m => (if hm : m < g' then c ⟨m, hm⟩ * κ ⟨m, hm⟩ else 0) *
          α ⟨0, Nat.zero_lt_succ g'⟩ t) := by
      rw [← SS_add]
      apply SS_congr
      intro j hj
      rw [dif_pos hj, dif_pos hj, dif_pos hj, Int.mul_add, Int.mul_assoc]
    rw [e1]
    rw [e2, SS_mul] at ht
    omega) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  simp only [C, Nat.succ_ne_zero, dif_neg, not_false_eq_true, Nat.add_sub_cancel] at key
  exact key

end Symp

end OMA.S_mo_501427.Proof

namespace OMA.S_mo_501427.Proof

theorem part3 (d g : Nat) (hg : g ≥ 1) (L : SympLattice d) (α β : Fin g → (Fin d → Int))
    (hε : L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = 1 ∨ L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = -1)
    (hαα : ∀ i j : Fin g, L.ω (α i) (α j) = 0) (hββ : ∀ i j : Fin g, L.ω (β i) (β j) = 0) :
      (∀ x : Fin d → Int,
        ∃ (a b : Int) (y : Fin d → Int),
          x = zVecAdd (zVecAdd (zVecSmul a (α ⟨0, hg⟩)) (zVecSmul b (β ⟨0, hg⟩))) y ∧
          L.ω y (α ⟨0, hg⟩) = 0 ∧ L.ω y (β ⟨0, hg⟩) = 0 ∧
          (∀ (a' b' : Int) (y' : Fin d → Int),
            x = zVecAdd (zVecAdd (zVecSmul a' (α ⟨0, hg⟩)) (zVecSmul b' (β ⟨0, hg⟩))) y' →
            L.ω y' (α ⟨0, hg⟩) = 0 → L.ω y' (β ⟨0, hg⟩) = 0 →
            a' = a ∧ b' = b ∧ y' = y)) ∧
      (∃ (α' β' : Fin (g - 1) → (Fin d → Int)),
        (∀ i : Fin (g - 1),
          L.ω (α' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (α' i) (β ⟨0, hg⟩) = 0 ∧
          L.ω (β' i) (α ⟨0, hg⟩) = 0 ∧ L.ω (β' i) (β ⟨0, hg⟩) = 0) ∧
        (∀ i j : Fin (g - 1), L.ω (α' i) (α' j) = 0 ∧ L.ω (β' i) (β' j) = 0) ∧
        (ZLinIndep g α → ZLinIndep (g - 1) α') ∧
        (ZLinIndep g β → ZLinIndep (g - 1) β')) := by
  have haa := L.ω_alt (α ⟨0, hg⟩)
  have hbb := L.ω_alt (β ⟨0, hg⟩)
  have hba := L.ω_skew (β ⟨0, hg⟩) (α ⟨0, hg⟩)
  generalize hE : L.ω (α ⟨0, hg⟩) (β ⟨0, hg⟩) = ε at hε hba
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  refine ⟨fun x => ?_, ?_⟩
  · refine ⟨ε * L.ω x (β ⟨0, hg⟩), -(ε * L.ω x (α ⟨0, hg⟩)),
      zVecAdd (zVecAdd x (zVecSmul (-(ε * L.ω x (β ⟨0, hg⟩))) (α ⟨0, hg⟩)))
        (zVecSmul (ε * L.ω x (α ⟨0, hg⟩)) (β ⟨0, hg⟩)), ?_, ?_, ?_, ?_⟩
    · funext t
      simp only [zVecAdd, zVecSmul, Int.neg_mul]
      omega
    · rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, haa, hba]
      generalize L.ω x (α ⟨0, hg⟩) = w
      rcases hε with rfl | rfl <;> omega
    · rw [L.ω_add_left, L.ω_add_left, L.ω_smul_left, L.ω_smul_left, hbb, hE]
      generalize L.ω x (β ⟨0, hg⟩) = w
      rcases hε with rfl | rfl <;> omega
    · intro a' b' y' hx hyα hyβ
      have e1 := congrArg (fun v => L.ω v (α ⟨0, hg⟩)) hx
      have e2 := congrArg (fun v => L.ω v (β ⟨0, hg⟩)) hx
      simp only [L.ω_add_left, L.ω_smul_left, haa, hba, hbb, hE, hyα, hyβ] at e1 e2
      have ha : a' = ε * L.ω x (β ⟨0, hg⟩) := by
        rw [e2]; rcases hε with rfl | rfl <;> omega
      have hb : b' = -(ε * L.ω x (α ⟨0, hg⟩)) := by
        rw [e1]; rcases hε with rfl | rfl <;> omega
      refine ⟨ha, hb, ?_⟩
      funext t
      have := congrFun hx t
      subst ha hb
      simp only [zVecAdd, zVecSmul, Int.neg_mul] at this ⊢
      omega
  · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    refine ⟨fun i => zVecAdd (α ⟨i.val + 1, by have := i.isLt; omega⟩)
        (zVecSmul (-(ε * L.ω (α ⟨i.val + 1, by have := i.isLt; omega⟩) (β ⟨0, hg⟩))) (α ⟨0, hg⟩)),
      fun i => zVecAdd (β ⟨i.val + 1, by have := i.isLt; omega⟩)
        (zVecSmul (ε * L.ω (β ⟨i.val + 1, by have := i.isLt; omega⟩) (α ⟨0, hg⟩)) (β ⟨0, hg⟩)),
      fun i => ?_, fun i j => ?_, fun h => ?_, fun h => ?_⟩
    · simp only [L.ω_add_left, L.ω_smul_left, haa, hba, hbb, hE, hαα, hββ]
      generalize L.ω (α ⟨i.val + 1, _⟩) (β ⟨0, hg⟩) = w1
      generalize L.ω (β ⟨i.val + 1, _⟩) (α ⟨0, hg⟩) = w2
      rcases hε with rfl | rfl <;> omega
    · simp only [L.ω_add_left, L.ω_smul_left, om_add_r, om_smul_r, hαα, hββ, Int.mul_zero,
        Int.add_zero, and_self]
    · exact indep_transfer g' α _ h
    · exact indep_transfer g' β _ h

end OMA.S_mo_501427.Proof

open OMA.S_mo_501427 OMA.S_mo_501427.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_501427.main :=
  ⟨part1, fun g hg M h => slides g hg M h,
    fun d g hg L α β hε hαα hββ => part3 d g hg L α β hε hαα hββ,
    fun _ G inRest onBdry hb hconn u v hu hv => (cap_reach G inRest onBdry hb u v (hconn u v)).1 hu hv⟩
