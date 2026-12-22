import OMAStatements.S_mo_114015

namespace OMA.D263M114015
open OMA.S_mo_114015

/-! Own proof (lane D263): the partial composites `d_k ⋯ d_{m-1}` of divided-difference
operators applied to `f (x_m)` equal `(-1)^(m-k)` times the Lagrange-form divided difference of
`f` at the nodes `x_k, …, x_m`, by the partial-fraction recurrence for divided differences. -/

variable (f : ℚ → ℚ)

/-- Lagrange-form divided difference on a finite set of nodes. -/
noncomputable def DD (V : Finset ℚ) : ℚ := ∑ v ∈ V, f v / ∏ w ∈ V.erase v, (v - w)

theorem prod_ne (V : Finset ℚ) (v : ℚ) : ∏ w ∈ V.erase v, (v - w) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (Finset.ne_of_mem_erase hw).symm

theorem prod_ne' (V : Finset ℚ) (a : ℚ) (ha : a ∉ V) : ∏ w ∈ V, (a - w) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (fun h => ha (h ▸ hw))

theorem DD_insert (a : ℚ) (V : Finset ℚ) (ha : a ∉ V) :
    DD f (insert a V) = f a / ∏ w ∈ V, (a - w) +
      ∑ v ∈ V, f v / ((v - a) * ∏ w ∈ V.erase v, (v - w)) := by
  unfold DD
  rw [Finset.sum_insert ha, Finset.erase_insert ha]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hva : v ≠ a := fun h => ha (h ▸ hv)
  rw [Finset.erase_insert_of_ne hva.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]

theorem DD_insert2 (a b : ℚ) (V : Finset ℚ) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b) :
    DD f (insert a (insert b V)) = f a / ((a - b) * ∏ w ∈ V, (a - w)) +
      f b / ((b - a) * ∏ w ∈ V, (b - w)) +
      ∑ v ∈ V, f v / ((v - a) * ((v - b) * ∏ w ∈ V.erase v, (v - w))) := by
  have ha' : a ∉ insert b V := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, ha⟩
  rw [DD_insert f a (insert b V) ha', Finset.prod_insert hb, Finset.sum_insert hb,
    Finset.erase_insert hb]
  rw [add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvb : v ≠ b := fun h => hb (h ▸ hv)
  rw [Finset.erase_insert_of_ne hvb.symm,
    Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]

theorem dd_rec (a b : ℚ) (V : Finset ℚ) (ha : a ∉ V) (hb : b ∉ V) (hab : a ≠ b) :
    (DD f (insert b V) - DD f (insert a V)) / (a - b) = -DD f (insert a (insert b V)) := by
  rw [DD_insert f a V ha, DD_insert f b V hb, DD_insert2 f a b V ha hb hab]
  have hsum : (∑ v ∈ V, f v / ((v - b) * ∏ w ∈ V.erase v, (v - w)) -
      ∑ v ∈ V, f v / ((v - a) * ∏ w ∈ V.erase v, (v - w))) / (a - b) =
      -∑ v ∈ V, f v / ((v - a) * ((v - b) * ∏ w ∈ V.erase v, (v - w))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hva : v - a ≠ 0 := sub_ne_zero.2 fun h => ha (h ▸ hv)
    have hvb : v - b ≠ 0 := sub_ne_zero.2 fun h => hb (h ▸ hv)
    have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    have hP := prod_ne V v
    field_simp
    ring
  have hPa := prod_ne' V a ha
  have hPb := prod_ne' V b hb
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hba' : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have key : (f b / ∏ w ∈ V, (b - w) + ∑ v ∈ V, f v / ((v - b) * ∏ w ∈ V.erase v, (v - w)) -
      (f a / ∏ w ∈ V, (a - w) + ∑ v ∈ V, f v / ((v - a) * ∏ w ∈ V.erase v, (v - w)))) / (a - b) =
      (f b / ∏ w ∈ V, (b - w) - f a / ∏ w ∈ V, (a - w)) / (a - b) +
      (∑ v ∈ V, f v / ((v - b) * ∏ w ∈ V.erase v, (v - w)) -
        ∑ v ∈ V, f v / ((v - a) * ∏ w ∈ V.erase v, (v - w))) / (a - b) := by ring
  rw [key, hsum]
  have e1 : (f b / ∏ w ∈ V, (b - w) - f a / ∏ w ∈ V, (a - w)) / (a - b) =
      -(f a / ((a - b) * ∏ w ∈ V, (a - w)) + f b / ((b - a) * ∏ w ∈ V, (b - w))) := by
    field_simp
    ring
  rw [e1]
  ring

/-- Partial composite `d_{m-j} (d_{m-j+1} (⋯ (d_{m-1} F)))`. -/
noncomputable def Q (m j : ℕ) (F : (ℕ → ℚ) → ℚ) : (ℕ → ℚ) → ℚ :=
  (List.range' (m - j) j).foldr (fun i G => divDiff i G) F

theorem Q_succ (m j : ℕ) (hj : j + 1 ≤ m) (F : (ℕ → ℚ) → ℚ) :
    Q m (j + 1) F = divDiff (m - (j + 1)) (Q m j F) := by
  unfold Q
  rw [List.range'_succ, List.foldr_cons]
  congr 3
  omega

theorem claim (m : ℕ) : ∀ j, j ≤ m → ∀ x : ℕ → ℚ, Set.InjOn x (Finset.Icc (m - j) m : Set ℕ) →
    Q m j (fun y => f (y m)) x = (-1) ^ j * DD f ((Finset.Icc (m - j) m).image x) := by
  intro j
  induction j with
  | zero =>
    intro _ x _
    simp [Q, DD]
  | succ j ih =>
    intro hj x hx
    set k := m - (j + 1) with hk
    have hk1 : m - j = k + 1 := by omega
    have hkm : k + 1 ≤ m := by omega
    rw [Q_succ m j hj]
    unfold divDiff
    have hsub : (Finset.Icc (m - j) m : Set ℕ) ⊆ (Finset.Icc k m : Set ℕ) := by
      intro i hi
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi ⊢
      omega
    have h1 := ih (by omega) x (hx.mono hsub)
    have hsw : Set.InjOn (x ∘ Equiv.swap k (k + 1)) (Finset.Icc (m - j) m : Set ℕ) := by
      intro i hi i' hi' h
      have hi2 : Equiv.swap k (k + 1) i ∈ (Finset.Icc k m : Set ℕ) := by
        simp only [Finset.coe_Icc, Set.mem_Icc] at hi ⊢
        rw [hk1] at hi
        rcases eq_or_ne i (k + 1) with h' | h'
        · rw [h', Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h']; omega
      have hi2' : Equiv.swap k (k + 1) i' ∈ (Finset.Icc k m : Set ℕ) := by
        simp only [Finset.coe_Icc, Set.mem_Icc] at hi' ⊢
        rw [hk1] at hi'
        rcases eq_or_ne i' (k + 1) with h' | h'
        · rw [h', Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) h']; omega
      exact (Equiv.swap k (k + 1)).injective (hx hi2 hi2' h)
    have h2 := ih (by omega) (x ∘ Equiv.swap k (k + 1)) hsw
    rw [h1, h2, hk1]
    -- node sets
    set V := (Finset.Icc (k + 2) m).image x with hV
    have hIcc1 : Finset.Icc (k + 1) m = insert (k + 1) (Finset.Icc (k + 2) m) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIcc0 : Finset.Icc k m = insert k (Finset.Icc (k + 1) m) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hA : (Finset.Icc (k + 1) m).image x = insert (x (k + 1)) V := by
      rw [hIcc1, Finset.image_insert]
    have hB : (Finset.Icc (k + 1) m).image (x ∘ Equiv.swap k (k + 1)) = insert (x k) V := by
      rw [hIcc1, Finset.image_insert, Function.comp_apply, Equiv.swap_apply_right]
      congr 1
      refine Finset.image_congr fun i hi => ?_
      simp only [Finset.coe_Icc, Set.mem_Icc] at hi
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have hC : (Finset.Icc k m).image x = insert (x k) (insert (x (k + 1)) V) := by
      rw [hIcc0, Finset.image_insert, hA]
    have hmem : ∀ i ∈ Finset.Icc k m, ∀ i' ∈ Finset.Icc k m, x i = x i' → i = i' :=
      fun i hi i' hi' h => hx (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hi') h
    have hkV : x k ∉ V := by
      rw [hV, Finset.mem_image]
      rintro ⟨i, hi, h⟩
      have := hmem i (by simp only [Finset.mem_Icc] at hi ⊢; omega) k
        (by simp only [Finset.mem_Icc]; omega) h
      simp only [Finset.mem_Icc] at hi
      omega
    have hk1V : x (k + 1) ∉ V := by
      rw [hV, Finset.mem_image]
      rintro ⟨i, hi, h⟩
      have := hmem i (by simp only [Finset.mem_Icc] at hi ⊢; omega) (k + 1)
        (by simp only [Finset.mem_Icc]; omega) h
      simp only [Finset.mem_Icc] at hi
      omega
    have hne : x k ≠ x (k + 1) := fun h => by
      have := hmem k (by simp only [Finset.mem_Icc]; omega) (k + 1)
        (by simp only [Finset.mem_Icc]; omega) h
      omega
    rw [hA, hB, hC]
    rw [show ((-1 : ℚ) ^ j * DD f (insert (x (k + 1)) V) -
        (-1) ^ j * DD f (insert (x k) V)) / (x k - x (k + 1)) =
        (-1) ^ j * ((DD f (insert (x (k + 1)) V) - DD f (insert (x k) V)) / (x k - x (k + 1)))
        by ring, dd_rec f (x k) (x (k + 1)) V hkV hk1V hne]
    ring

theorem DD_image (S : Finset ℕ) (x : ℕ → ℚ) (hx : Set.InjOn x (S : Set ℕ)) :
    DD f (S.image x) = ∑ k ∈ S, f (x k) / ∏ j ∈ S.erase k, (x k - x j) := by
  unfold DD
  rw [Finset.sum_image (fun i hi i' hi' h => hx hi hi' h)]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  have he : (S.image x).erase (x k) = (S.erase k).image x := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hw, i, hi, rfl⟩
      exact ⟨i, ⟨fun h => hw (h ▸ rfl), hi⟩, rfl⟩
    · rintro ⟨i, ⟨hik, hi⟩, rfl⟩
      exact ⟨fun h => hik (hx hi hk h), i, hi, rfl⟩
  rw [he, Finset.prod_image (fun i hi i' hi' h =>
    hx (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi') h)]

theorem mainProof : ∀ (m : ℕ) (f : ℚ → ℚ) (x : ℕ → ℚ), Set.InjOn x (Finset.range (m + 1) : Set ℕ) →
    coxeterOp m (fun y => f (y m)) x =
      (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
        f (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) := by
  intro m f x hx
  have hr : Finset.Icc (m - m) m = Finset.range (m + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  have hQ : coxeterOp m (fun y => f (y m)) = Q m m (fun y => f (y m)) := by
    unfold coxeterOp Q
    rw [Nat.sub_self, List.range_eq_range']
  rw [hQ, claim f m m le_rfl x (by rw [hr]; exact hx), hr, DD_image f _ x hx]

end OMA.D263M114015

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := OMA.D263M114015.mainProof
