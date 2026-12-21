import OMAStatements.S_mo_86617

/-!
Both parts are reindexing arguments for finite sums. Expanding an iterated
convolution gives a sum over all composable tuples, weighted by the indicator
that the composite is the target arrow. The axioms `comp_assoc` and
`interchange` say exactly that the two composites agree as options. The unit
laws follow because the only identity arrow composable with `y` on the left
is the identity at its source, and similarly on the right.
-/

namespace OMA.P_mo_86617

variable {α : Type} [Fintype α] [DecidableEq α]

theorem collapse1 (o : Option α) (k : α → Option α) (z : α) (X : ℚ) :
    (∑ u, if o = some u then (if k u = some z then X else 0) else 0) =
      if o.bind k = some z then X else 0 := by
  cases o <;> simp

theorem collapse2 (o1 o2 : Option α) (K : α → α → Option α) (z : α) (X : ℚ) :
    (∑ u, ∑ v, if o1 = some u then (if o2 = some v then
        (if K u v = some z then X else 0) else 0) else 0) =
      if o1.bind (fun u => o2.bind (fun v => K u v)) = some z then X else 0 := by
  cases o1 <;> cases o2 <;> simp

theorem mv1 (W : α → α → α → ℚ) :
    (∑ u, ∑ a, ∑ b, W u a b) = ∑ a, ∑ b, ∑ u, W u a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem mv2 (W : α → α → α → ℚ) :
    (∑ u, ∑ v, ∑ a, W u v a) = ∑ a, ∑ u, ∑ v, W u v a := by
  calc (∑ u, ∑ v, ∑ a, W u v a) = ∑ u, ∑ a, ∑ v, W u v a :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ a, ∑ u, ∑ v, W u v a := Finset.sum_comm

theorem reorderA (T : α → α → α → α → ℚ) :
    (∑ u, ∑ w, ∑ x, ∑ y, T u w x y) = ∑ w, ∑ x, ∑ y, ∑ u, T u w x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => mv1 (fun u x y => T u w x y)

theorem reorder6 (T : α → α → α → α → α → α → ℚ) :
    (∑ u, ∑ v, ∑ a, ∑ b, ∑ c, ∑ d, T u v a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ u, ∑ v, T u v a b c d := by
  calc (∑ u, ∑ v, ∑ a, ∑ b, ∑ c, ∑ d, T u v a b c d)
        = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, ∑ d, T u v a b c d :=
          mv2 (fun u v a => ∑ b, ∑ c, ∑ d, T u v a b c d)
    _ = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, ∑ d, T u v a b c d :=
          Finset.sum_congr rfl fun a _ => mv2 (fun u v b => ∑ c, ∑ d, T u v a b c d)
    _ = ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, ∑ d, T u v a b c d :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            mv2 (fun u v c => ∑ d, T u v a b c d)
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∑ u, ∑ v, T u v a b c d :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => mv2 (fun u v d => T u v a b c d)

theorem expand1 (K P : α → α → Option α) (F1 F2 F3 : α → ℚ) (z : α) :
    (∑ u, ∑ w, if K u w = some z then
        (∑ x, ∑ y, if P x y = some u then F1 x * F2 y else 0) * F3 w else 0) =
      ∑ x, ∑ y, ∑ w,
        if (P x y).bind (fun u => K u w) = some z then F1 x * F2 y * F3 w else 0 := by
  have step : ∀ u w, (if K u w = some z then
        (∑ x, ∑ y, if P x y = some u then F1 x * F2 y else 0) * F3 w else 0) =
      ∑ x, ∑ y, if P x y = some u then
        (if K u w = some z then F1 x * F2 y * F3 w else 0) else 0 := by
    intro u w
    by_cases hk : K u w = some z
    · rw [if_pos hk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [if_pos hk]
      split_ifs <;> ring
    · rw [if_neg hk]
      simp [hk]
  simp only [step]
  rw [reorderA]
  simp only [collapse1]
  exact mv1 _

theorem expand1' (K P : α → α → Option α) (F1 F2 F3 : α → ℚ) (z : α) :
    (∑ x, ∑ v, if K x v = some z then
        F1 x * (∑ y, ∑ w, if P y w = some v then F2 y * F3 w else 0) else 0) =
      ∑ x, ∑ y, ∑ w,
        if (P y w).bind (fun v => K x v) = some z then F1 x * F2 y * F3 w else 0 := by
  have step : ∀ x v, (if K x v = some z then
        F1 x * (∑ y, ∑ w, if P y w = some v then F2 y * F3 w else 0) else 0) =
      ∑ y, ∑ w, if P y w = some v then
        (if K x v = some z then F1 x * F2 y * F3 w else 0) else 0 := by
    intro x v
    by_cases hk : K x v = some z
    · rw [if_pos hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [if_pos hk]
      split_ifs <;> ring
    · rw [if_neg hk]
      simp [hk]
  simp only [step]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mv1]
  simp only [collapse1]

theorem expand2 (K P Q : α → α → Option α) (F1 F2 F3 F4 : α → ℚ) (z : α) :
    (∑ u, ∑ v, if K u v = some z then
        (∑ a, ∑ b, if P a b = some u then F1 a * F2 b else 0) *
          (∑ c, ∑ d, if Q c d = some v then F3 c * F4 d else 0) else 0) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        if (P a b).bind (fun u => (Q c d).bind (fun v => K u v)) = some z then
          F1 a * F2 b * (F3 c * F4 d) else 0 := by
  have step : ∀ u v, (if K u v = some z then
        (∑ a, ∑ b, if P a b = some u then F1 a * F2 b else 0) *
          (∑ c, ∑ d, if Q c d = some v then F3 c * F4 d else 0) else 0) =
      ∑ a, ∑ b, ∑ c, ∑ d, if P a b = some u then (if Q c d = some v then
        (if K u v = some z then F1 a * F2 b * (F3 c * F4 d) else 0) else 0) else 0 := by
    intro u v
    by_cases hk : K u v = some z
    · rw [if_pos hk, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [if_pos hk]
      split_ifs <;> ring
    · rw [if_neg hk]
      simp [hk]
  simp only [step]
  rw [reorder6]
  simp only [collapse2]

end OMA.P_mo_86617

theorem OMA.solution : type_of% @OMA.S_mo_86617.main := by
  refine ⟨?_, ?_⟩
  · intro Obj Arr _ _ _ _ G f g h
    have idl : ∀ y z : Arr,
        (∑ x, if G.comp x y = some z then OMA.S_mo_86617.convOne G x * f y else 0) =
          if y = z then f y else 0 := by
      intro y z
      rw [Finset.sum_eq_single (G.idArr (G.src y))]
      · rw [G.comp_id_left y]
        have h1 : OMA.S_mo_86617.convOne G (G.idArr (G.src y)) = 1 := by
          unfold OMA.S_mo_86617.convOne
          rw [if_pos ⟨G.src y, rfl⟩]
        rw [h1, one_mul]
        by_cases hyz : y = z
        · simp [hyz]
        · simp [hyz]
      · intro x _ hx
        by_cases hc : G.comp x y = some z
        · rw [if_pos hc]
          have hconv : OMA.S_mo_86617.convOne G x = 0 := by
            unfold OMA.S_mo_86617.convOne
            rw [if_neg]
            rintro ⟨o, rfl⟩
            apply hx
            have hs : (G.comp (G.idArr o) y).isSome := by simp [hc]
            have ht := (G.comp_isSome_iff _ _).1 hs
            rw [G.tgt_id] at ht
            rw [ht]
          rw [hconv, zero_mul]
        · rw [if_neg hc]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    have idr : ∀ x z : Arr,
        (∑ y, if G.comp x y = some z then f x * OMA.S_mo_86617.convOne G y else 0) =
          if x = z then f x else 0 := by
      intro x z
      rw [Finset.sum_eq_single (G.idArr (G.tgt x))]
      · rw [G.comp_id_right x]
        have h1 : OMA.S_mo_86617.convOne G (G.idArr (G.tgt x)) = 1 := by
          unfold OMA.S_mo_86617.convOne
          rw [if_pos ⟨G.tgt x, rfl⟩]
        rw [h1, mul_one]
        by_cases hxz : x = z
        · simp [hxz]
        · simp [hxz]
      · intro y _ hy
        by_cases hc : G.comp x y = some z
        · rw [if_pos hc]
          have hconv : OMA.S_mo_86617.convOne G y = 0 := by
            unfold OMA.S_mo_86617.convOne
            rw [if_neg]
            rintro ⟨o, rfl⟩
            apply hy
            have hs : (G.comp x (G.idArr o)).isSome := by simp [hc]
            have ht := (G.comp_isSome_iff _ _).1 hs
            rw [G.src_id] at ht
            rw [ht]
          rw [hconv, mul_zero]
        · rw [if_neg hc]
      · intro hn
        exact absurd (Finset.mem_univ _) hn
    refine ⟨?_, ?_, ?_⟩
    · funext z
      simp only [OMA.S_mo_86617.conv]
      rw [OMA.P_mo_86617.expand1 G.comp G.comp f g h z,
        OMA.P_mo_86617.expand1' G.comp G.comp f g h z]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun w _ => ?_
      rw [G.comp_assoc x y w]
    · funext z
      simp only [OMA.S_mo_86617.conv]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun y _ => idl y z).trans ?_
      simp
    · funext z
      simp only [OMA.S_mo_86617.conv]
      refine (Finset.sum_congr rfl fun x _ => idr x z).trans ?_
      simp
  · intro HObj VObj Sq _ _ _ _ _ _ D f1 f2 f3 f4
    funext z
    simp only [OMA.S_mo_86617.conv]
    rw [OMA.P_mo_86617.expand2 D.vert.comp D.horiz.comp D.horiz.comp f1 f2 f3 f4 z,
      OMA.P_mo_86617.expand2 D.horiz.comp D.vert.comp D.vert.comp f1 f3 f2 f4 z]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [D.interchange a b c d]
    split_ifs <;> ring
