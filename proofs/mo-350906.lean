import OMAStatements.S_mo_350906
import Mathlib

/-! Own proof of mo-350906 (lane D261). -/

namespace D261M350

open OMA.S_mo_350906

theorem sumRat_eq (l : List ℚ) : sumRat l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumRat, ih, List.sum_cons]

theorem sum_add' {β : Type} (l : List β) (f g : β → ℚ) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_mul_left' {β : Type} (l : List β) (c : ℚ) (f : β → ℚ) :
    c * (l.map f).sum = (l.map (fun x => c * f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem sum_mul_sum {β γ : Type} (l : List β) (m : List γ) (a : β → ℚ) (b : γ → ℚ) :
    (l.map a).sum * (m.map b).sum = (l.map (fun x => (m.map (fun y => a x * b y)).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, add_mul, ih, sum_mul_left']

theorem sum_zero' {β : Type} (l : List β) (f : β → ℚ) (h : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx)), add_zero]

theorem sh_nil_left (v : List XY) : shuffle [] v = [v] := by
  first | rfl | simp [shuffle] | (cases v <;> simp [shuffle])
theorem sh_nil_right (u : List XY) : shuffle u [] = [u] := by
  first | (cases u <;> rfl) | (cases u <;> simp [shuffle])
theorem sh_cons (a b : XY) (u v : List XY) : shuffle (a :: u) (b :: v) =
    (shuffle u (b :: v)).map (a :: ·) ++ (shuffle (a :: u) v).map (b :: ·) := by
  first | rfl | simp only [shuffle]

def Fa (a : XY) (F : List XY × List XY → ℚ) : List XY × List XY → ℚ :=
  fun pq => F (a :: pq.1, pq.2)

def G (F : List XY × List XY → ℚ) (w : List XY) : ℚ := ((splits w).map F).sum

def Lsh (u v : List XY) (F : List XY × List XY → ℚ) : ℚ := ((shuffle u v).map (G F)).sum

def Psh (u v : List XY) (F : List XY × List XY → ℚ) : ℚ :=
  ((shuffle u v).map (fun w => F ([], w))).sum

def Tsh (F : List XY × List XY → ℚ) (p q : List XY × List XY) : ℚ :=
  ((shuffle p.1 q.1).map (fun w1 => ((shuffle p.2 q.2).map (fun w2 => F (w1, w2))).sum)).sum

def Rsh (u v : List XY) (F : List XY × List XY → ℚ) : ℚ :=
  ((splits u).map (fun p => ((splits v).map (fun q => Tsh F p q)).sum)).sum

theorem G_cons (F : List XY × List XY → ℚ) (a : XY) (w : List XY) :
    G F (a :: w) = F ([], a :: w) + G (Fa a F) w := by
  simp only [G, splits, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem L_cons (a b : XY) (u v : List XY) (F : List XY × List XY → ℚ) :
    Lsh (a :: u) (b :: v) F = Psh (a :: u) (b :: v) F + Lsh u (b :: v) (Fa a F) +
      Lsh (a :: u) v (Fa b F) := by
  simp only [Lsh, Psh, sh_cons, List.map_append, List.sum_append, List.map_map]
  have e1 : ((shuffle u (b :: v)).map (G F ∘ (a :: ·))).sum =
      ((shuffle u (b :: v)).map ((fun w => F ([], w)) ∘ (a :: ·))).sum +
      ((shuffle u (b :: v)).map (G (Fa a F))).sum := by
    rw [← sum_add']
    congr 1
    apply List.map_congr_left
    intro w _
    exact G_cons F a w
  have e2 : ((shuffle (a :: u) v).map (G F ∘ (b :: ·))).sum =
      ((shuffle (a :: u) v).map ((fun w => F ([], w)) ∘ (b :: ·))).sum +
      ((shuffle (a :: u) v).map (G (Fa b F))).sum := by
    rw [← sum_add']
    congr 1
    apply List.map_congr_left
    intro w _
    exact G_cons F b w
  rw [e1, e2]
  ring

theorem T_nil_nil (F : List XY × List XY → ℚ) (u v : List XY) :
    Tsh F ([], u) ([], v) = Psh u v F := by
  simp only [Tsh, Psh, sh_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem T_nil_cons (F : List XY × List XY → ℚ) (u q1 q2 : List XY) (b : XY) :
    Tsh F ([], u) (b :: q1, q2) = ((shuffle u q2).map (fun w2 => F (b :: q1, w2))).sum := by
  simp only [Tsh, sh_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem T_cons_nil (F : List XY × List XY → ℚ) (p1 p2 v : List XY) (a : XY) :
    Tsh F (a :: p1, p2) ([], v) = ((shuffle p2 v).map (fun w2 => F (a :: p1, w2))).sum := by
  simp only [Tsh, sh_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem T_cons_cons (F : List XY × List XY → ℚ) (p1 p2 q1 q2 : List XY) (a b : XY) :
    Tsh F (a :: p1, p2) (b :: q1, q2) =
      Tsh (Fa a F) (p1, p2) (b :: q1, q2) + Tsh (Fa b F) (a :: p1, p2) (q1, q2) := by
  simp only [Tsh, sh_cons, List.map_append, List.sum_append, List.map_map]
  rfl

theorem T_Fa_nil (F : List XY × List XY → ℚ) (a : XY) (p1 p2 v : List XY) :
    Tsh (Fa a F) (p1, p2) ([], v) = Tsh F (a :: p1, p2) ([], v) := by
  rw [T_cons_nil]
  simp only [Tsh, sh_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Fa]
  ring

theorem T_Fb_nil (F : List XY × List XY → ℚ) (b : XY) (u q1 q2 : List XY) :
    Tsh (Fa b F) ([], u) (q1, q2) = Tsh F ([], u) (b :: q1, q2) := by
  rw [T_nil_cons]
  simp only [Tsh, sh_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [Fa]
  ring

theorem R_cons (a b : XY) (u v : List XY) (F : List XY × List XY → ℚ) :
    Rsh (a :: u) (b :: v) F = Psh (a :: u) (b :: v) F + Rsh u (b :: v) (Fa a F) +
      Rsh (a :: u) v (Fa b F) := by
  -- expand outer splits of a :: u and b :: v
  have hL : Rsh (a :: u) (b :: v) F =
      (Tsh F ([], a :: u) ([], b :: v) +
        ((splits v).map (fun q => Tsh F ([], a :: u) (b :: q.1, q.2))).sum) +
      ((splits u).map (fun p => Tsh F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tsh F (a :: p.1, p.2) (b :: q.1, q.2))).sum)).sum := by
    simp only [Rsh, splits, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hA : Rsh u (b :: v) (Fa a F) =
      ((splits u).map (fun p => Tsh F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tsh (Fa a F) p (b :: q.1, q.2))).sum)).sum := by
    simp only [Rsh, splits, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [← T_Fa_nil]
    rfl
  have hB : Rsh (a :: u) v (Fa b F) =
      ((splits v).map (fun q => Tsh F ([], a :: u) (b :: q.1, q.2))).sum +
      ((splits u).map (fun p =>
        ((splits v).map (fun q => Tsh (Fa b F) (a :: p.1, p.2) q)).sum)).sum := by
    simp only [Rsh, splits, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro q _
    rw [← T_Fb_nil]
  have hC : ((splits u).map (fun p => Tsh F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tsh F (a :: p.1, p.2) (b :: q.1, q.2))).sum)).sum =
      ((splits u).map (fun p => Tsh F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tsh (Fa a F) p (b :: q.1, q.2))).sum)).sum +
      ((splits u).map (fun p =>
        ((splits v).map (fun q => Tsh (Fa b F) (a :: p.1, p.2) q)).sum)).sum := by
    rw [← sum_add']
    congr 1
    apply List.map_congr_left
    intro p _
    have hq : ((splits v).map (fun q => Tsh F (a :: p.1, p.2) (b :: q.1, q.2))).sum =
        ((splits v).map (fun q => Tsh (Fa a F) p (b :: q.1, q.2))).sum +
        ((splits v).map (fun q => Tsh (Fa b F) (a :: p.1, p.2) q)).sum := by
      rw [← sum_add']
      congr 1
      apply List.map_congr_left
      intro q _
      exact T_cons_cons F p.1 p.2 q.1 q.2 a b
    rw [hq]
    ring
  rw [hL, hA, hB, hC, T_nil_nil]
  ring

theorem L_eq_R (u v : List XY) (F : List XY × List XY → ℚ) : Lsh u v F = Rsh u v F := by
  induction u generalizing v F with
  | nil =>
    simp only [Lsh, Rsh, sh_nil_left, splits, Tsh, sh_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, G, add_zero]
  | cons a u ihu =>
    induction v generalizing F with
    | nil =>
      simp only [Lsh, Rsh, sh_nil_left, splits, Tsh, sh_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, G, add_zero, List.map_map]
      try rfl
    | cons b v ihv =>
      rw [L_cons, R_cons, ihu, ihv]

theorem st_nil_left (v : List YIdx) : stuffle [] v = [v] := by
  first | rfl | simp [stuffle] | (cases v <;> simp [stuffle])
theorem st_nil_right (u : List YIdx) : stuffle u [] = [u] := by
  first | (cases u <;> rfl) | (cases u <;> simp [stuffle])
theorem st_cons (a b : YIdx) (u v : List YIdx) : stuffle (a :: u) (b :: v) =
    (stuffle u (b :: v)).map (a :: ·) ++ (stuffle (a :: u) v).map (b :: ·) ++
      (stuffle u v).map (YIdx.add a b :: ·) := by
  first | rfl | simp only [stuffle]

def FaY (a : YIdx) (F : List YIdx × List YIdx → ℚ) : List YIdx × List YIdx → ℚ :=
  fun pq => F (a :: pq.1, pq.2)

def GY (F : List YIdx × List YIdx → ℚ) (w : List YIdx) : ℚ := ((splits w).map F).sum

def Lst (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) : ℚ :=
  ((stuffle u v).map (GY F)).sum

def Pst (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) : ℚ :=
  ((stuffle u v).map (fun w => F ([], w))).sum

def Tst (F : List YIdx × List YIdx → ℚ) (p q : List YIdx × List YIdx) : ℚ :=
  ((stuffle p.1 q.1).map (fun w1 => ((stuffle p.2 q.2).map (fun w2 => F (w1, w2))).sum)).sum

def Rst (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) : ℚ :=
  ((splits u).map (fun p => ((splits v).map (fun q => Tst F p q)).sum)).sum

theorem GY_cons (F : List YIdx × List YIdx → ℚ) (a : YIdx) (w : List YIdx) :
    GY F (a :: w) = F ([], a :: w) + GY (FaY a F) w := by
  simp only [GY, splits, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem Lst_cons (a b : YIdx) (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) :
    Lst (a :: u) (b :: v) F = Pst (a :: u) (b :: v) F + Lst u (b :: v) (FaY a F) +
      Lst (a :: u) v (FaY b F) + Lst u v (FaY (YIdx.add a b) F) := by
  simp only [Lst, Pst, st_cons, List.map_append, List.sum_append, List.map_map]
  have hc : ∀ (c : YIdx) (l : List (List YIdx)), (l.map (GY F ∘ (c :: ·))).sum =
      (l.map ((fun w => F ([], w)) ∘ (c :: ·))).sum + (l.map (GY (FaY c F))).sum := by
    intro c l
    rw [← sum_add']
    congr 1
    apply List.map_congr_left
    intro w _
    exact GY_cons F c w
  rw [hc a, hc b, hc (YIdx.add a b)]
  ring

theorem Tst_nil_nil (F : List YIdx × List YIdx → ℚ) (u v : List YIdx) :
    Tst F ([], u) ([], v) = Pst u v F := by
  simp only [Tst, Pst, st_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem Tst_nil_cons (F : List YIdx × List YIdx → ℚ) (u q1 q2 : List YIdx) (b : YIdx) :
    Tst F ([], u) (b :: q1, q2) = ((stuffle u q2).map (fun w2 => F (b :: q1, w2))).sum := by
  simp only [Tst, st_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem Tst_cons_nil (F : List YIdx × List YIdx → ℚ) (p1 p2 v : List YIdx) (a : YIdx) :
    Tst F (a :: p1, p2) ([], v) = ((stuffle p2 v).map (fun w2 => F (a :: p1, w2))).sum := by
  simp only [Tst, st_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem Tst_cons_cons (F : List YIdx × List YIdx → ℚ) (p1 p2 q1 q2 : List YIdx) (a b : YIdx) :
    Tst F (a :: p1, p2) (b :: q1, q2) =
      Tst (FaY a F) (p1, p2) (b :: q1, q2) + Tst (FaY b F) (a :: p1, p2) (q1, q2) +
      Tst (FaY (YIdx.add a b) F) (p1, p2) (q1, q2) := by
  simp only [Tst, st_cons, List.map_append, List.sum_append, List.map_map]
  rfl

theorem Tst_Fa_nil (F : List YIdx × List YIdx → ℚ) (a : YIdx) (p1 p2 v : List YIdx) :
    Tst (FaY a F) (p1, p2) ([], v) = Tst F (a :: p1, p2) ([], v) := by
  rw [Tst_cons_nil]
  simp only [Tst, st_nil_right, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [FaY]
  ring

theorem Tst_Fb_nil (F : List YIdx × List YIdx → ℚ) (b : YIdx) (u q1 q2 : List YIdx) :
    Tst (FaY b F) ([], u) (q1, q2) = Tst F ([], u) (b :: q1, q2) := by
  rw [Tst_nil_cons]
  simp only [Tst, st_nil_left, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [FaY]
  ring

theorem Rst_cons (a b : YIdx) (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) :
    Rst (a :: u) (b :: v) F = Pst (a :: u) (b :: v) F + Rst u (b :: v) (FaY a F) +
      Rst (a :: u) v (FaY b F) + Rst u v (FaY (YIdx.add a b) F) := by
  have hL : Rst (a :: u) (b :: v) F =
      (Tst F ([], a :: u) ([], b :: v) +
        ((splits v).map (fun q => Tst F ([], a :: u) (b :: q.1, q.2))).sum) +
      ((splits u).map (fun p => Tst F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tst F (a :: p.1, p.2) (b :: q.1, q.2))).sum)).sum := by
    simp only [Rst, splits, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hA : Rst u (b :: v) (FaY a F) =
      ((splits u).map (fun p => Tst F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tst (FaY a F) p (b :: q.1, q.2))).sum)).sum := by
    simp only [Rst, splits, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [← Tst_Fa_nil]
    rfl
  have hB : Rst (a :: u) v (FaY b F) =
      ((splits v).map (fun q => Tst F ([], a :: u) (b :: q.1, q.2))).sum +
      ((splits u).map (fun p =>
        ((splits v).map (fun q => Tst (FaY b F) (a :: p.1, p.2) q)).sum)).sum := by
    simp only [Rst, splits, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro q _
    rw [← Tst_Fb_nil]
  have hC : ((splits u).map (fun p => Tst F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tst F (a :: p.1, p.2) (b :: q.1, q.2))).sum)).sum =
      ((splits u).map (fun p => Tst F (a :: p.1, p.2) ([], b :: v) +
        ((splits v).map (fun q => Tst (FaY a F) p (b :: q.1, q.2))).sum)).sum +
      ((splits u).map (fun p =>
        ((splits v).map (fun q => Tst (FaY b F) (a :: p.1, p.2) q)).sum)).sum +
      Rst u v (FaY (YIdx.add a b) F) := by
    simp only [Rst]
    rw [← sum_add', ← sum_add']
    congr 1
    apply List.map_congr_left
    intro p _
    have hq : ((splits v).map (fun q => Tst F (a :: p.1, p.2) (b :: q.1, q.2))).sum =
        ((splits v).map (fun q => Tst (FaY a F) p (b :: q.1, q.2))).sum +
        ((splits v).map (fun q => Tst (FaY b F) (a :: p.1, p.2) q)).sum +
        ((splits v).map (fun q => Tst (FaY (YIdx.add a b) F) p q)).sum := by
      rw [← sum_add', ← sum_add']
      congr 1
      apply List.map_congr_left
      intro q _
      exact Tst_cons_cons F p.1 p.2 q.1 q.2 a b
    rw [hq]
    ring
  rw [hL, hA, hB, hC, Tst_nil_nil]
  ring

theorem Lst_eq_Rst (u v : List YIdx) (F : List YIdx × List YIdx → ℚ) :
    Lst u v F = Rst u v F := by
  induction u generalizing v F with
  | nil =>
    simp only [Lst, Rst, st_nil_left, splits, Tst, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, GY, add_zero]
  | cons a u ihu =>
    induction v generalizing F with
    | nil =>
      simp only [Lst, Rst, splits, Tst, st_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, GY, add_zero, List.map_map]
      try rfl
    | cons b v ihv =>
      rw [Lst_cons, Rst_cons, ihu, ihv, ihu]


/-! ### Connecting to the statement's coproducts -/

theorem dsh_mul (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  have h : ((shuffle u v).map (fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum)).sum =
      ((splits u).map (fun p => ((splits v).map (fun q => ((shuffle p.1 q.1).map (fun w1 =>
        ((shuffle p.2 q.2).map (fun w2 => f w1 * g w2)).sum)).sum)).sum)).sum :=
    L_eq_R u v (fun p => f p.1 * g p.2)
  simp only [deltaShuffle, mulTensor, sumRat_eq]
  rw [show (shuffle u v).map (mulSeries f g) =
      (shuffle u v).map (fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum) from
    List.map_congr_left (fun w _ => by simp only [mulSeries, sumRat_eq]), h]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  apply List.map_congr_left
  intro q _
  rw [sum_mul_sum]

theorem dst_mul (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  have h : ((stuffle u v).map (fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum)).sum =
      ((splits u).map (fun p => ((splits v).map (fun q => ((stuffle p.1 q.1).map (fun w1 =>
        ((stuffle p.2 q.2).map (fun w2 => f w1 * g w2)).sum)).sum)).sum)).sum :=
    Lst_eq_Rst u v (fun p => f p.1 * g p.2)
  simp only [deltaStuffle, mulTensor, sumRat_eq]
  rw [show (stuffle u v).map (mulSeries f g) =
      (stuffle u v).map (fun w => ((splits w).map (fun p => f p.1 * g p.2)).sum) from
    List.map_congr_left (fun w _ => by simp only [mulSeries, sumRat_eq]), h]
  congr 1
  apply List.map_congr_left
  intro p _
  congr 1
  apply List.map_congr_left
  intro q _
  rw [sum_mul_sum]

theorem one_cons {α : Type} (a : α) (w : List α) : (oneSeries : Series α) (a :: w) = 0 := rfl
theorem one_nil {α : Type} : (oneSeries : Series α) [] = 1 := rfl

theorem sh_mem (a b : XY) (u v : List XY) (w : List XY) (hw : w ∈ shuffle (a :: u) (b :: v)) :
    ∃ c w', w = c :: w' ∧ w' ≠ [] := by
  rw [sh_cons] at hw
  simp only [List.mem_append, List.mem_map] at hw
  rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
  · refine ⟨a, w', rfl, ?_⟩
    rintro rfl
    cases u with
    | nil => rw [sh_nil_left] at hw'; simp at hw'
    | cons c u => rw [sh_cons] at hw'; simp at hw'
  · refine ⟨b, w', rfl, ?_⟩
    rintro rfl
    cases v with
    | nil => rw [sh_nil_right] at hw'; simp at hw'
    | cons c v => rw [sh_cons] at hw'; simp at hw'

theorem st_mem (a b : YIdx) (u v : List YIdx) (w : List YIdx)
    (hw : w ∈ stuffle (a :: u) (b :: v)) : ∃ c w', w = c :: w' := by
  rw [st_cons] at hw
  simp only [List.mem_append, List.mem_map] at hw
  rcases hw with (⟨w', _, rfl⟩ | ⟨w', _, rfl⟩) | ⟨w', _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem dsh_one : deltaShuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaShuffle, pureTensor, sumRat_eq]
  cases u with
  | nil =>
    rw [sh_nil_left]
    simp [one_nil]
  | cons a u =>
    cases v with
    | nil =>
      rw [sh_nil_right]
      simp [one_cons, one_nil]
    | cons b v =>
      rw [sum_zero' _ _ (fun w hw => by
        obtain ⟨c, w', rfl, _⟩ := sh_mem a b u v w hw
        exact one_cons c w')]
      simp [one_cons]

theorem dst_one : deltaStuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, pureTensor, sumRat_eq]
  cases u with
  | nil =>
    rw [st_nil_left]
    simp [one_nil]
  | cons a u =>
    cases v with
    | nil =>
      rw [st_nil_right]
      simp [one_cons, one_nil]
    | cons b v =>
      rw [sum_zero' _ _ (fun w hw => by
        obtain ⟨c, w', rfl⟩ := st_mem a b u v w hw
        exact one_cons c w')]
      simp [one_cons]

theorem gen_ne {α : Type} [DecidableEq α] (a : α) (w : List α) (h : w ≠ [a]) :
    genSeries a w = 0 := by
  simp only [genSeries]
  rw [if_neg h]

theorem dsh_gen (a : XY) : deltaShuffle (genSeries a) =
    addTensor (pureTensor (genSeries a) oneSeries) (pureTensor oneSeries (genSeries a)) := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaShuffle, addTensor, pureTensor, sumRat_eq]
  have g0 : genSeries a [] = 0 := gen_ne a [] (by simp)
  cases u with
  | nil =>
    rw [sh_nil_left]
    simp [one_nil, g0]
  | cons c u =>
    cases v with
    | nil =>
      rw [sh_nil_right]
      simp [one_cons, one_nil, g0]
    | cons b v =>
      rw [sum_zero' _ _ (fun w hw => by
        obtain ⟨c', w', rfl, hne⟩ := sh_mem c b u v w hw
        exact gen_ne a _ (by simp [hne]))]
      simp [one_cons]


/-! ### List lemmas -/

def wt (w : List YIdx) : Nat := (w.map (fun g => g.pred + 1)).sum

theorem wt_nil : wt [] = 0 := rfl
theorem wt_cons (g : YIdx) (w : List YIdx) : wt (g :: w) = g.pred + 1 + wt w := by
  simp [wt]

theorem st_wt (u v w : List YIdx) (hw : w ∈ stuffle u v) : wt w = wt u + wt v := by
  induction u generalizing v w with
  | nil =>
    rw [st_nil_left] at hw
    simp at hw
    subst hw
    simp [wt_nil]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      rw [st_nil_right] at hw
      simp at hw
      subst hw
      simp [wt_nil]
    | cons b v ihv =>
      rw [st_cons] at hw
      simp only [List.mem_append, List.mem_map] at hw
      rcases hw with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
      · rw [wt_cons, ihu _ _ hw']
        simp only [wt_cons]
        omega
      · rw [wt_cons, ihv _ hw']
        simp only [wt_cons]
        omega
      · rw [wt_cons, ihu _ _ hw']
        simp only [wt_cons, YIdx.add]
        omega

theorem wt_pos (g : YIdx) (w : List YIdx) : 1 ≤ wt (g :: w) := by
  rw [wt_cons]
  omega

theorem wt_one (w : List YIdx) (h : wt w = 1) : w = [y1] := by
  match w, h with
  | [], h => simp [wt_nil] at h
  | [g], h =>
    rw [wt_cons, wt_nil] at h
    cases g with
    | mk p =>
      simp at h
      subst h
      rfl
  | g :: g' :: w, h =>
    have := wt_pos g' w
    rw [wt_cons] at h
    omega

theorem wt_two (w : List YIdx) (h : wt w = 2) : w = [y2] ∨ w = [y1, y1] := by
  match w, h with
  | [], h => simp [wt_nil] at h
  | [g], h =>
    rw [wt_cons, wt_nil] at h
    cases g with
    | mk p =>
      simp at h
      subst h
      left
      rfl
  | g :: g' :: w, h =>
    have h2 := wt_pos g' w
    rw [wt_cons] at h
    have hg : g.pred = 0 := by omega
    have hr : wt (g' :: w) = 1 := by omega
    rw [wt_one _ hr]
    right
    cases g with
    | mk p =>
      simp at hg
      subst hg
      rfl

theorem enc_cons (g : YIdx) (w : List YIdx) :
    encodeWord (g :: w) = List.replicate g.pred XY.x ++ XY.y :: encodeWord w := by
  simp [encodeWord, encodeGen]

theorem enc_nil : encodeWord [] = [] := rfl

theorem enc_len (w : List YIdx) : (encodeWord w).length = wt w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [enc_cons, wt_cons]
    simp [ih]
    omega

theorem rep_y_inj (m n : Nat) (s t : List XY)
    (h : List.replicate m XY.x ++ XY.y :: s = List.replicate n XY.x ++ XY.y :: t) :
    m = n ∧ s = t := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp at h; exact ⟨rfl, h⟩
    | succ n => simp [List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [List.replicate_succ] at h
    | succ n =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih n h
      exact ⟨by omega, this.2⟩

theorem enc_inj (v w : List YIdx) (h : encodeWord v = encodeWord w) : v = w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons g w => rw [enc_nil, enc_cons] at h; simp at h
  | cons g v ih =>
    cases w with
    | nil => rw [enc_nil, enc_cons] at h; simp at h
    | cons g' w =>
      rw [enc_cons, enc_cons] at h
      obtain ⟨h1, h2⟩ := rep_y_inj _ _ _ _ h
      rw [ih w h2]
      cases g
      cases g'
      simp at h1
      rw [h1]

theorem enc_last (v : List YIdx) (hv : v ≠ []) : ∃ l, encodeWord v = l ++ [XY.y] := by
  induction v with
  | nil => exact absurd rfl hv
  | cons g v ih =>
    cases v with
    | nil => exact ⟨List.replicate g.pred XY.x, by simp [encodeWord, encodeGen]⟩
    | cons g2 v =>
      obtain ⟨l, hl⟩ := ih (by simp)
      refine ⟨List.replicate g.pred XY.x ++ XY.y :: l, ?_⟩
      rw [enc_cons, hl]
      simp

theorem enc_ne_tail (v : List YIdx) (L : List XY) (k : Nat) (hk : 0 < k) :
    encodeWord v ≠ L ++ List.replicate k XY.x := by
  intro h
  by_cases hv : v = []
  · subst hv
    have := congrArg List.length h
    simp [enc_nil] at this
    omega
  · obtain ⟨l, hl⟩ := enc_last v hv
    rw [hl] at h
    have h2 := congrArg List.reverse h
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [List.replicate_succ'] at h2

theorem sh_rep (a : XY) (m : Nat) :
    shuffle [a] (List.replicate m a) = List.replicate (m + 1) (List.replicate (m + 1) a) := by
  induction m with
  | zero => rw [List.replicate_zero, sh_nil_right]; rfl
  | succ m ih =>
    rw [List.replicate_succ, sh_cons, sh_nil_left, ← List.replicate_succ, ih]
    simp [List.replicate_succ]

theorem enc_rep_y1 (n : Nat) : encodeWord (List.replicate n y1) = List.replicate n XY.y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, enc_cons, ih]
    simp [y1, List.replicate_succ]

theorem splits_app {α : Type} (z : List α) (p : List α × List α) (hp : p ∈ splits z) :
    p.1 ++ p.2 = z := by
  induction z generalizing p with
  | nil => simp [splits] at hp; subst hp; rfl
  | cons a z ih =>
    simp only [splits, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · simp [ih q hq]


theorem range2 (n : Nat) : List.range (n + 2) = 0 :: 1 :: (List.range n).map (fun j => j + 2) := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem range_single (k c : Nat) (f : Nat → ℚ) (hf : ∀ m, m ≠ c → f m = 0) :
    ((List.range k).map f).sum = if c < k then f c else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases h1 : c < k
    · have h2 : c < k + 1 := by omega
      rw [if_pos h1, if_pos h2, hf k (by omega)]
      ring
    · by_cases h3 : c = k
      · subst h3
        rw [if_neg h1, if_pos (by omega)]
        ring
      · rw [if_neg h1, if_neg (by omega), hf k (fun h => h3 h.symm)]
        ring

/-! ### Series algebra -/

theorem one_ne {α : Type} (w : List α) (h : w ≠ []) : (oneSeries : Series α) w = 0 := by
  cases w with
  | nil => exact absurd rfl h
  | cons a w => rfl

theorem sum_sub' {β : Type} (l : List β) (f g : β → ℚ) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem sum_mul_right' {β : Type} (l : List β) (c : ℚ) (f : β → ℚ) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem split_one_right {α : Type} (w : List α) : ∀ f : List α → ℚ,
    ((splits w).map (fun p => f p.1 * (oneSeries : Series α) p.2)).sum = f w := by
  induction w with
  | nil => intro f; simp [splits, one_nil]
  | cons a w ih =>
    intro f
    simp only [splits, List.map_cons, List.sum_cons, List.map_map]
    rw [one_cons, mul_zero, zero_add]
    exact ih (fun l => f (a :: l))

theorem split_one_left {α : Type} (w : List α) (f : List α → ℚ) :
    ((splits w).map (fun p => (oneSeries : Series α) p.1 * f p.2)).sum = f w := by
  cases w with
  | nil => simp [splits, one_nil]
  | cons a w =>
    simp only [splits, List.map_cons, List.sum_cons, List.map_map]
    rw [sum_zero' _ _ (fun p _ => by simp [one_cons]), one_nil, one_mul, add_zero]

theorem mul_one_r {α : Type} (f : Series α) : mulSeries f oneSeries = f := by
  funext w
  simp only [mulSeries, sumRat_eq]
  exact split_one_right w f

theorem mul_one_l {α : Type} (f : Series α) : mulSeries oneSeries f = f := by
  funext w
  simp only [mulSeries, sumRat_eq]
  exact split_one_left w f

theorem mul_zero_l {α : Type} (f : Series α) : mulSeries (fun _ => (0 : ℚ)) f = fun _ => 0 := by
  funext w
  simp only [mulSeries, sumRat_eq, zero_mul]
  exact sum_zero' _ _ (fun _ _ => rfl)

theorem mul_zero_r {α : Type} (f : Series α) : mulSeries f (fun _ => (0 : ℚ)) = fun _ => 0 := by
  funext w
  simp only [mulSeries, sumRat_eq, mul_zero]
  exact sum_zero' _ _ (fun _ _ => rfl)


/-! ### Part 2b: the stuffle coproduct on generators -/

theorem st_ne_right (x : List YIdx) (b : YIdx) (v : List YIdx) :
    ∀ w ∈ stuffle x (b :: v), w ≠ [] := by
  intro w hw
  cases x with
  | nil =>
    rw [st_nil_left] at hw
    simp at hw
    rw [hw]
    simp
  | cons c x =>
    obtain ⟨c', w', rfl⟩ := st_mem c b x v w hw
    simp

theorem st_ne_left (a : YIdx) (u y : List YIdx) : ∀ w ∈ stuffle (a :: u) y, w ≠ [] := by
  intro w hw
  cases y with
  | nil =>
    rw [st_nil_right] at hw
    simp at hw
    rw [hw]
    simp
  | cons c y =>
    obtain ⟨c', w', rfl⟩ := st_mem a c u y w hw
    simp

theorem dst_gen (k : Nat) : deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, stuffleGenRHS, pureTensor, sumRat_eq]
  have g0 : ∀ m, genSeries (yGen m) [] = 0 := fun m => gen_ne _ _ (by simp)
  cases u with
  | nil =>
    rw [st_nil_left]
    simp [g0, one_nil]
  | cons a u =>
    cases v with
    | nil =>
      rw [st_nil_right]
      simp [g0, one_nil, one_cons]
    | cons b v =>
      have hz1 : ∀ w ∈ stuffle u (b :: v), genSeries (yGen k) (a :: w) = 0 :=
        fun w hw => gen_ne _ _ (by simp [st_ne_right u b v w hw])
      have hz2 : ∀ w ∈ stuffle (a :: u) v, genSeries (yGen k) (b :: w) = 0 :=
        fun w hw => gen_ne _ _ (by simp [st_ne_left a u v w hw])
      rw [st_cons]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [sum_zero' _ _ hz1, sum_zero' _ _ hz2, one_cons, one_cons]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      cases u with
      | cons c u =>
        have hz3 : ∀ w ∈ stuffle (c :: u) v, genSeries (yGen k) (YIdx.add a b :: w) = 0 :=
          fun w hw => gen_ne _ _ (by simp [st_ne_left c u v w hw])
        rw [sum_zero' _ _ hz3, sum_zero' _ _ (fun m _ => by
          rw [gen_ne (yGen m) (a :: c :: u) (by simp), zero_mul])]
      | nil =>
        cases v with
        | cons c v =>
          rw [st_nil_left]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [gen_ne _ _ (by simp), sum_zero' _ _ (fun m _ => by
            rw [gen_ne (yGen (k - 1 - m)) (b :: c :: v) (by simp), mul_zero])]
        | nil =>
          rw [st_nil_left]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [range_single k a.pred _ (fun m hm => by
            rw [gen_ne (yGen m) [a] (fun h => hm (by cases a; simp [yGen] at h ⊢; omega)),
              zero_mul])]
          cases a with
          | mk p =>
            cases b with
            | mk q =>
              have hpp : genSeries (yGen p) [({ pred := p } : YIdx)] = 1 := by
                simp [genSeries, yGen]
              show genSeries (yGen k) [YIdx.add ⟨p⟩ ⟨q⟩] = if p < k then
                genSeries (yGen p) [⟨p⟩] * genSeries (yGen (k - 1 - p)) [⟨q⟩] else 0
              rw [hpp, one_mul]
              by_cases h1 : p + q + 1 = k
              · have h2 : p < k := by omega
                have h3 : q = k - 1 - p := by omega
                rw [if_pos h2]
                have c1 : [YIdx.add ⟨p⟩ ⟨q⟩] = [yGen k] := by
                  show [(⟨p + q + 1⟩ : YIdx)] = [⟨k⟩]
                  rw [h1]
                have c2 : [(⟨q⟩ : YIdx)] = [yGen (k - 1 - p)] := by
                  show [(⟨q⟩ : YIdx)] = [⟨k - 1 - p⟩]
                  rw [← h3]
                simp only [genSeries]
                rw [if_pos c1, if_pos c2]
              · have c1 : ¬ [YIdx.add ⟨p⟩ ⟨q⟩] = [yGen k] := fun h =>
                  h1 (congrArg YIdx.pred (List.cons.inj h).1)
                simp only [genSeries]
                rw [if_neg c1]
                by_cases h2 : p < k
                · rw [if_pos h2]
                  have c2 : ¬ [(⟨q⟩ : YIdx)] = [yGen (k - 1 - p)] := fun h => by
                    have := congrArg YIdx.pred (List.cons.inj h).1
                    simp only [yGen] at this
                    omega
                  rw [if_neg c2]
                · rw [if_neg h2]

/-! ### Part 3 -/

theorem part3 (w : WordY) (k : Nat) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
      if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  funext v
  simp only [piYtilde]
  by_cases hk : k = 0
  · rw [if_pos hk]
    subst hk
    show (if encodeWord v = encodeWord w ++ List.replicate 0 XY.x then (1 : ℚ) else 0) =
      if v = w then 1 else 0
    rw [List.replicate_zero, List.append_nil]
    by_cases h : v = w
    · subst h
      simp
    · rw [if_neg (fun h' => h (enc_inj _ _ h')), if_neg h]
  · rw [if_neg hk, if_neg (enc_ne_tail v (encodeWord w) k (Nat.pos_of_ne_zero hk))]
    rfl

/-! ### Part 4 -/

theorem corr_one : corrTerm (oneSeries : Series XY) = fun _ => 0 := by
  funext w
  simp only [corrTerm]
  split_ifs
  · rw [one_ne _ (by simp), zero_mul]
  · rfl

theorem corr_nil (f : Series XY) : corrTerm f [] = 0 := by
  simp [corrTerm, isY1PowerGe2]

theorem pit_one : piYtilde (oneSeries : Series XY) = oneSeries := by
  funext w
  simp only [piYtilde]
  cases w with
  | nil => rfl
  | cons g w =>
    rw [enc_cons, one_ne (List.replicate g.pred XY.x ++ XY.y :: encodeWord w) (by simp), one_cons]

theorem pow_one' (c : Series YIdx) :
    powDualSeries ((fun _ => (0 : ℚ)), c) 1 = ((fun _ => (0 : ℚ)), c) := by
  show mulDualSeries ((fun _ => (0 : ℚ)), c) oneDualSeries = _
  simp only [mulDualSeries, oneDualSeries]
  rw [mul_zero_l, show (zeroSeries : Series YIdx) = fun _ => (0 : ℚ) from rfl, mul_zero_l, mul_one_r]
  congr 1
  funext w
  simp [addSeries]

theorem pow_two_plus (c : Series YIdx) (k : Nat) :
    powDualSeries ((fun _ => (0 : ℚ)), c) (k + 2) = ((fun _ => (0 : ℚ)), (fun _ => (0 : ℚ))) := by
  induction k with
  | zero =>
    show mulDualSeries ((fun _ => (0 : ℚ)), c) (powDualSeries ((fun _ => (0 : ℚ)), c) 1) = _
    rw [pow_one']
    simp only [mulDualSeries]
    simp only [mul_zero_l, mul_zero_r]
    congr 1
    funext w
    simp [addSeries]
  | succ k ih =>
    show mulDualSeries ((fun _ => (0 : ℚ)), c) (powDualSeries ((fun _ => (0 : ℚ)), c) (k + 2)) = _
    rw [ih]
    simp only [mulDualSeries]
    simp only [mul_zero_l, mul_zero_r]
    congr 1
    funext w
    simp [addSeries]

theorem exp_h (c : Series YIdx) (hc : c [] = 0) :
    expDualSeries ((fun _ => (0 : ℚ)), c) = (oneSeries, c) := by
  have pfst : ∀ j : Nat, (powDualSeries ((fun _ => (0 : ℚ)), c) (j + 1)).1 = fun _ => 0 := by
    intro j
    cases j with
    | zero => rw [pow_one']
    | succ j => rw [pow_two_plus]
  refine Prod.ext ?_ ?_
  · funext w
    show sumRat ((List.range (w.length + 1)).map (fun k =>
      (powDualSeries ((fun _ => (0 : ℚ)), c) k).1 w / (factNat k : ℚ))) = oneSeries w
    rw [sumRat_eq, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      sum_zero' _ _ (fun j _ => by
        show (powDualSeries ((fun _ => (0 : ℚ)), c) (j + 1)).1 w / (factNat (j + 1) : ℚ) = 0
        rw [pfst]
        simp)]
    simp [powDualSeries, oneDualSeries, factNat]
  · funext w
    show sumRat ((List.range (w.length + 1)).map (fun k =>
      (powDualSeries ((fun _ => (0 : ℚ)), c) k).2 w / (factNat k : ℚ))) = c w
    rw [sumRat_eq]
    cases w with
    | nil =>
      simp [powDualSeries, oneDualSeries, zeroSeries, factNat, hc]
    | cons g w =>
      rw [show (g :: w).length + 1 = w.length + 2 by simp, range2, List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons, List.map_map, sum_zero' _ _ (fun j _ => by
          show (powDualSeries ((fun _ => (0 : ℚ)), c) (j + 2)).2 (g :: w) /
            (factNat (j + 2) : ℚ) = 0
          rw [pow_two_plus]
          simp), pow_one']
      simp [powDualSeries, oneDualSeries, zeroSeries, factNat]

theorem gamma_eq (f : Series XY) : gammaFactorDual (oneSeries, f) = (oneSeries, corrTerm f) := by
  show expDualSeries (corrTerm oneSeries, corrTerm f) = _
  rw [corr_one]
  exact exp_h (corrTerm f) (corr_nil f)

theorem eds_eq (f : Series XY) : edsMapDual (oneSeries, f) = (oneSeries, piY f) := by
  show mulDualSeries (gammaFactorDual (oneSeries, f)) (piYtilde oneSeries, piYtilde f) = _
  rw [gamma_eq, pit_one]
  simp only [mulDualSeries, mul_one_l, mul_one_r]
  rfl

theorem gl_sh (f : Series XY) : IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f := by
  unfold IsGroupLikeShuffleDual IsPrimShuffle pureDualTensor
  simp only [dsh_one, Prod.mk.injEq, true_and]
  have e : addTensor (pureTensor oneSeries f) (pureTensor f oneSeries) =
      addTensor (pureTensor f oneSeries) (pureTensor oneSeries f) := by
    funext uv
    simp only [addTensor]
    ring
  rw [e]

theorem gl_st (g : Series YIdx) :
    IsGroupLikeStuffleDual (oneSeries, g) ↔ IsPrimStuffle g := by
  unfold IsGroupLikeStuffleDual IsPrimStuffle pureDualTensor
  simp only [dst_one, Prod.mk.injEq, true_and]
  have e : addTensor (pureTensor oneSeries g) (pureTensor g oneSeries) =
      addTensor (pureTensor g oneSeries) (pureTensor oneSeries g) := by
    funext uv
    simp only [addTensor]
    ring
  rw [e]

/-! ### Part 5 -/

theorem prim_rep (f : Series XY) (hf : IsPrimShuffle f) (n : Nat) (hn : 2 ≤ n) :
    piYtilde f (List.replicate n y1) = 0 := by
  simp only [piYtilde]
  rw [enc_rep_y1]
  have h := congrFun hf ([XY.y], List.replicate (n - 1) XY.y)
  simp only [deltaShuffle, addTensor, pureTensor, sumRat_eq] at h
  rw [sh_rep, show n - 1 + 1 = n by omega, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
    show n - 1 = (n - 2) + 1 by omega, List.replicate_succ, one_cons, one_cons] at h
  simp only [mul_zero, zero_mul, add_zero] at h
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp h).resolve_left hn'

theorem st_y1y1 : stuffle [y1] [y1] = [[y1, y1], [y1, y1], [y2]] := by
  simp only [st_cons, st_nil_left, st_nil_right]
  rfl

theorem prim_st_y1 (g : Series YIdx) (hg : IsPrimStuffle g) :
    g [y1, y1] = -(1 / 2 : ℚ) * g [y2] := by
  have h := congrFun hg ([y1], [y1])
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq, st_y1y1, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one_cons] at h
  linarith

theorem not_prim (f : Series XY) (hf : IsPrimShuffle f) (hxy : f [XY.x, XY.y] ≠ 0) :
    ¬ IsPrimStuffle (piYtilde f) := by
  intro h
  have h1 := prim_st_y1 _ h
  have h2 := prim_rep f hf 2 le_rfl
  have e1 : piYtilde f [y1, y1] = piYtilde f (List.replicate 2 y1) := rfl
  have e2 : piYtilde f [y2] = f [XY.x, XY.y] := rfl
  rw [e1, h2, e2] at h1
  apply hxy
  linarith


/-! ### Part 6: primitivity of `f₂`, `f₃` -/

theorem dsh_sub (A B : Series XY) (uv : List XY × List XY) :
    deltaShuffle (subSeries A B) uv = deltaShuffle A uv - deltaShuffle B uv := by
  simp only [deltaShuffle, subSeries, sumRat_eq]
  exact sum_sub' _ _ _

theorem e_one_one (v : List XY) :
    ((splits v).map (fun q => (oneSeries : Series XY) q.1 * (oneSeries : Series XY) q.2)).sum =
      (oneSeries : Series XY) v := split_one_left v oneSeries

theorem dsh_mul_prim (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g)
    (u v : List XY) :
    deltaShuffle (mulSeries f g) (u, v) =
      mulSeries f g u * oneSeries v + f u * g v + g u * f v + oneSeries u * mulSeries f g v := by
  rw [dsh_mul]
  unfold IsPrimShuffle at hf hg
  simp only [mulTensor, sumRat_eq, hf, hg, addTensor, pureTensor]
  have hq : ∀ p : List XY × List XY,
      ((splits v).map (fun q => (f p.1 * oneSeries q.1 + oneSeries p.1 * f q.1) *
        (g p.2 * oneSeries q.2 + oneSeries p.2 * g q.2))).sum =
      f p.1 * g p.2 * oneSeries v + f p.1 * oneSeries p.2 * g v +
        oneSeries p.1 * g p.2 * f v + oneSeries p.1 * oneSeries p.2 * mulSeries f g v := by
    intro p
    have e2 := split_one_left v g
    have e3 := split_one_right v f
    have e4 : ((splits v).map (fun q => f q.1 * g q.2)).sum = mulSeries f g v := by
      simp only [mulSeries, sumRat_eq]
    rw [show (fun q : List XY × List XY => (f p.1 * oneSeries q.1 + oneSeries p.1 * f q.1) *
        (g p.2 * oneSeries q.2 + oneSeries p.2 * g q.2)) =
        (fun q => f p.1 * g p.2 * (oneSeries q.1 * oneSeries q.2) +
          f p.1 * oneSeries p.2 * (oneSeries q.1 * g q.2) +
          oneSeries p.1 * g p.2 * (f q.1 * oneSeries q.2) +
          oneSeries p.1 * oneSeries p.2 * (f q.1 * g q.2)) from funext (fun q => by ring)]
    rw [sum_add', sum_add', sum_add', ← sum_mul_left', ← sum_mul_left', ← sum_mul_left',
      ← sum_mul_left', e_one_one, e2, e3, e4]
  simp only [hq]
  rw [sum_add', sum_add', sum_add', sum_mul_right', sum_mul_right', sum_mul_right',
    sum_mul_right']
  have a1 : ((splits u).map (fun p => f p.1 * g p.2)).sum = mulSeries f g u := by
    simp only [mulSeries, sumRat_eq]
  rw [a1, split_one_right u f, split_one_left u g, e_one_one]

theorem prim_bracket (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (bracketSeries f g) := by
  unfold IsPrimShuffle
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [bracketSeries]
  rw [dsh_sub, dsh_mul_prim f g hf hg, dsh_mul_prim g f hg hf]
  simp only [addTensor, pureTensor, subSeries]
  ring

theorem prim_sub (f g : Series XY) (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) :
    IsPrimShuffle (subSeries f g) := by
  unfold IsPrimShuffle at *
  funext uv
  rw [dsh_sub, hf, hg]
  simp only [addTensor, pureTensor, subSeries]
  ring

theorem prim_lieX : IsPrimShuffle lieX := dsh_gen XY.x
theorem prim_lieY : IsPrimShuffle lieY := dsh_gen XY.y
theorem prim_f2 : IsPrimShuffle f2 := prim_bracket _ _ prim_lieX prim_lieY
theorem prim_f3 : IsPrimShuffle f3 :=
  prim_sub _ _ (prim_bracket _ _ prim_lieX prim_f2) (prim_bracket _ _ prim_lieY prim_f2)

/-- support on words of a fixed length -/
def SL (f : Series XY) (n : Nat) : Prop := ∀ z, f z ≠ 0 → z.length = n

theorem SL_gen (a : XY) : SL (genSeries a) 1 := by
  intro z hz
  by_contra hne
  apply hz
  apply gen_ne
  intro h
  rw [h] at hne
  simp at hne

theorem SL_mul (f g : Series XY) (m n : Nat) (hf : SL f m) (hg : SL g n) :
    SL (mulSeries f g) (m + n) := by
  intro z hz
  by_contra hne
  apply hz
  simp only [mulSeries, sumRat_eq]
  apply sum_zero'
  intro p hp
  by_contra hpz
  have h1 : f p.1 ≠ 0 := fun h => hpz (by rw [h, zero_mul])
  have h2 : g p.2 ≠ 0 := fun h => hpz (by rw [h, mul_zero])
  apply hne
  rw [← splits_app z p hp, List.length_append, hf _ h1, hg _ h2]

theorem SL_sub (f g : Series XY) (n : Nat) (hf : SL f n) (hg : SL g n) :
    SL (subSeries f g) n := by
  intro z hz
  by_cases h : f z = 0
  · apply hg
    intro h'
    apply hz
    simp only [subSeries, h, h', sub_zero]
  · exact hf z h

theorem SL_br (f g : Series XY) (m n : Nat) (hf : SL f m) (hg : SL g n) :
    SL (bracketSeries f g) (m + n) := by
  unfold bracketSeries
  refine SL_sub _ _ _ (SL_mul f g m n hf hg) ?_
  rw [Nat.add_comm]
  exact SL_mul g f n m hg hf

theorem SL_f2 : SL f2 2 := SL_br _ _ 1 1 (SL_gen _) (SL_gen _)
theorem SL_f3 : SL f3 3 :=
  SL_sub _ _ 3 (SL_br _ _ 1 2 (SL_gen _) SL_f2) (SL_br _ _ 1 2 (SL_gen _) SL_f2)

theorem wt_all_y1 (w : List YIdx) (h : ∀ g ∈ w, g = y1) : wt w = w.length := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [wt_cons, ih (fun g' hg' => h g' (List.mem_cons_of_mem g hg')), h g (by simp)]
    simp [y1]
    omega

theorem piY_supp (f : Series XY) (n : Nat) (hf : SL f n) (w : List YIdx) (hw : piY f w ≠ 0) :
    wt w = n := by
  by_cases h1 : piYtilde f w = 0
  · have hc : corrTerm f w ≠ 0 := by
      intro h
      apply hw
      simp only [piY, addSeries, h1, h, add_zero]
    simp only [corrTerm] at hc
    split_ifs at hc with hb
    · simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
      have hf' : f (List.replicate (w.length - 1) XY.x ++ [XY.y]) ≠ 0 := by
        intro h
        apply hc
        rw [h, zero_mul]
      have hl := hf _ hf'
      simp only [List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hl
      rw [wt_all_y1 w hb.2]
      omega
    · exact absurd rfl hc
  · have := hf _ h1
    rw [enc_len] at this
    exact this

theorem prim_of_supp (g : Series YIdx) (n : Nat) (hn : 1 ≤ n)
    (hs : ∀ w, g w ≠ 0 → wt w = n)
    (hc : ∀ u v : List YIdx, u ≠ [] → v ≠ [] → wt u + wt v = n →
      ((stuffle u v).map g).sum = 0) : IsPrimStuffle g := by
  unfold IsPrimStuffle
  funext uv
  obtain ⟨u, v⟩ := uv
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq]
  have g0 : g [] = 0 := by
    by_contra h
    have := hs [] h
    rw [wt_nil] at this
    omega
  cases u with
  | nil =>
    rw [st_nil_left]
    simp [one_nil, g0]
  | cons a u =>
    cases v with
    | nil =>
      rw [st_nil_right]
      simp [one_nil, g0, one_cons]
    | cons b v =>
      rw [one_cons, one_cons, mul_zero, zero_mul, add_zero]
      by_cases hw : wt (a :: u) + wt (b :: v) = n
      · exact hc _ _ (by simp) (by simp) hw
      · apply sum_zero'
        intro w hw'
        by_contra hne
        exact hw ((st_wt _ _ _ hw').symm.trans (hs w hne))

theorem nonempty_wt (u : List YIdx) (hu : u ≠ []) : 1 ≤ wt u := by
  cases u with
  | nil => exact absurd rfl hu
  | cons g u => exact wt_pos g u

theorem prim_piY_f2 : IsPrimStuffle (piY f2) := by
  refine prim_of_supp _ 2 (by norm_num) (piY_supp f2 2 SL_f2) (fun u v hu hv h => ?_)
  have h1 := nonempty_wt u hu
  have h2 := nonempty_wt v hv
  rw [wt_one u (by omega), wt_one v (by omega), st_y1y1]
  first
  | decide
  | (simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2]; norm_num)

theorem yx_ne : XY.y ≠ XY.x := by
  intro h
  cases h
theorem xy_ne : XY.x ≠ XY.y := by
  intro h
  cases h

theorem S12 : stuffle [y1] [y2] = [[y1, y2], [y2, y1], [⟨2⟩]] := by
  simp only [st_cons, st_nil_left, st_nil_right]
  rfl
theorem S21 : stuffle [y2] [y1] = [[y2, y1], [y1, y2], [⟨2⟩]] := by
  simp only [st_cons, st_nil_left, st_nil_right]
  rfl
theorem S1_11 : stuffle [y1] [y1, y1] =
    [[y1, y1, y1], [y1, y1, y1], [y1, y1, y1], [y1, y2], [y2, y1]] := by
  simp only [st_cons, st_nil_left, st_nil_right]
  rfl
theorem S11_1 : stuffle [y1, y1] [y1] =
    [[y1, y1, y1], [y1, y1, y1], [y1, y2], [y1, y1, y1], [y2, y1]] := by
  simp only [st_cons, st_nil_left, st_nil_right]
  rfl

theorem pv1 : piY f3 [y1, y2] = -2 := by
  first
  | decide
  | norm_num [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]
theorem pv2 : piY f3 [y2, y1] = 1 := by
  first
  | decide
  | norm_num [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]
theorem f3_xxy : f3 [XY.x, XY.x, XY.y] = 1 := by
  first
  | decide
  | norm_num [f3, f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries,
      yx_ne, xy_ne]
theorem pv3 : piY f3 [⟨2⟩] = 1 := by
  have e1 : piYtilde f3 [⟨2⟩] = f3 [XY.x, XY.x, XY.y] := rfl
  have hb : isY1PowerGe2 [(⟨2⟩ : YIdx)] = false := by decide
  have e2 : corrTerm f3 [⟨2⟩] = 0 := by
    simp only [corrTerm, hb]
    rfl
  show piYtilde f3 [⟨2⟩] + corrTerm f3 [⟨2⟩] = 1
  rw [e1, e2, f3_xxy, add_zero]
theorem tv4' : piYtilde f3 [y1, y1, y1] = 0 := by
  first
  | decide
  | norm_num [piYtilde, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]
theorem pv4 : piY f3 [y1, y1, y1] = 1 / 3 := by
  show piYtilde f3 [y1, y1, y1] + corrTerm f3 [y1, y1, y1] = 1 / 3
  rw [tv4', zero_add]
  have hb : isY1PowerGe2 [y1, y1, y1] = true := by decide
  simp only [corrTerm, hb, if_true]
  rw [show List.replicate (List.length [y1, y1, y1] - 1) XY.x ++ [XY.y] = [XY.x, XY.x, XY.y]
    from rfl, f3_xxy]
  norm_num
theorem tv1 : piYtilde f3 [y1, y2] = -2 := by
  first
  | decide
  | norm_num [piYtilde, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]
theorem tv2 : piYtilde f3 [y2, y1] = 1 := by
  first
  | decide
  | norm_num [piYtilde, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]
theorem tv4 : piYtilde f3 [y1, y1, y1] = 0 := by
  first
  | decide
  | norm_num [piYtilde, encodeWord, encodeGen, f3, f2,
      bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries, y1, y2, yx_ne, xy_ne]

theorem prim_piY_f3 : IsPrimStuffle (piY f3) := by
  refine prim_of_supp _ 3 (by norm_num) (piY_supp f3 3 SL_f3) (fun u v hu hv h => ?_)
  have h1 := nonempty_wt u hu
  have h2 := nonempty_wt v hv
  have hcases : (wt u = 1 ∧ wt v = 2) ∨ (wt u = 2 ∧ wt v = 1) := by omega
  rcases hcases with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
  · rw [wt_one u hu1]
    rcases wt_two v hv2 with rfl | rfl
    · rw [S12]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pv1, pv2, pv3]
      norm_num
    · rw [S1_11]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pv1, pv2, pv4]
      norm_num
  · rw [wt_one v hv1]
    rcases wt_two u hu2 with rfl | rfl
    · rw [S21]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pv1, pv2, pv3]
      norm_num
    · rw [S11_1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pv1, pv2, pv4]
      norm_num

theorem f2_xy : f2 [XY.x, XY.y] ≠ 0 := by
  first
  | decide
  | (simp [f2, bracketSeries, subSeries, mulSeries, splits, sumRat, lieX, lieY, genSeries])

theorem not_prim_f3 : ¬ IsPrimStuffle (piYtilde f3) := by
  intro h
  have h1 := congrFun h ([y1], [y1, y1])
  simp only [deltaStuffle, addTensor, pureTensor, sumRat_eq, S1_11, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, tv1, tv2, tv4, one_cons] at h1
  norm_num at h1

end D261M350

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  refine ⟨⟨D261M350.dsh_one, D261M350.prim_lieX, D261M350.prim_lieY, D261M350.dsh_mul⟩,
    ⟨D261M350.dst_one, D261M350.dst_gen, D261M350.dst_mul⟩, D261M350.part3,
    fun f => ⟨D261M350.gl_sh f, D261M350.eds_eq f, ?_⟩,
    ⟨D261M350.prim_rep, D261M350.prim_st_y1, D261M350.not_prim⟩,
    ⟨⟨D261M350.prim_f2, D261M350.not_prim _ D261M350.prim_f2 D261M350.f2_xy,
      D261M350.prim_piY_f2⟩,
     ⟨D261M350.prim_f3, D261M350.not_prim_f3, D261M350.prim_piY_f3⟩⟩⟩
  rw [D261M350.eds_eq f]
  exact D261M350.gl_st _
