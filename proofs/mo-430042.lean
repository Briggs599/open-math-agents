import OMAStatements.S_mo_430042

namespace OMA.S_mo_430042

theorem d206_fs_succ {m : Nat} (f : Fin (m + 1) → Int) :
    finSum f = finSum (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ := rfl

theorem d206_fs_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h
  rw [this]

theorem d206_fs_sub : ∀ (n : Nat) (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [d206_fs_succ, d206_fs_succ f, d206_fs_succ g,
      d206_fs_sub m (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem d206_fs_mul : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | m + 1, c, f => by
    rw [d206_fs_succ, d206_fs_succ f, d206_fs_mul m c (fun i => f i.castSucc), Int.mul_add]

theorem d206_fs_nonneg : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => by show (0 : Int) ≤ 0; omega
  | m + 1, f, h => by
    rw [d206_fs_succ]
    have h1 := d206_fs_nonneg m (fun i => f i.castSucc) (fun i => h _)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem d206_fs_nonpos : ∀ (n : Nat) (f : Fin n → Int), (∀ i, f i ≤ 0) → finSum f ≤ 0
  | 0, _, _ => by show (0 : Int) ≤ 0; omega
  | m + 1, f, h => by
    rw [d206_fs_succ]
    have h1 := d206_fs_nonpos m (fun i => f i.castSucc) (fun i => h _)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

theorem d206_fs_zero : ∀ (n : Nat) (f : Fin n → Int), (∀ i, f i = 0) → finSum f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
    rw [d206_fs_succ, d206_fs_zero m (fun i => f i.castSucc) (fun i => h _), h]
    rfl

theorem d206_neg_lemma (r : Nat) (E : ExceptionalIntersection r) (v : Fin r → Int)
    (hv : ∀ i, matVec E.M v i ≤ 0) : ∀ i, 0 ≤ v i := by
  let w : Fin r → Int := fun i => if v i < 0 then -v i else 0
  let vp : Fin r → Int := fun i => if v i < 0 then 0 else v i
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    show 0 ≤ (if v i < 0 then -v i else 0)
    by_cases h : v i < 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have hvp0 : ∀ i, 0 ≤ vp i := by
    intro i
    show 0 ≤ (if v i < 0 then 0 else v i)
    by_cases h : v i < 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  have hsplit : ∀ i, v i = vp i - w i := by
    intro i
    show v i = (if v i < 0 then 0 else v i) - (if v i < 0 then -v i else 0)
    by_cases h : v i < 0
    · rw [if_pos h, if_pos h]; omega
    · rw [if_neg h, if_neg h]; omega
  have hdisj : ∀ i, w i * vp i = 0 := by
    intro i
    show (if v i < 0 then -v i else 0) * (if v i < 0 then 0 else v i) = 0
    by_cases h : v i < 0
    · rw [if_pos h, if_pos h, Int.mul_zero]
    · rw [if_neg h, if_neg h, Int.zero_mul]
  -- bilin(w, v) ≤ 0
  have h1 : bilinForm E.M w v ≤ 0 := by
    apply d206_fs_nonpos
    intro i
    have := hv i
    have := hw0 i
    rcases Int.le_total (w i * matVec E.M v i) 0 with h | h
    · exact h
    · have : w i * matVec E.M v i ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (hw0 i) (hv i)
      exact this
  -- bilin(w, v) = X - bilin(w, w)
  have h2 : bilinForm E.M w v =
      finSum (fun i => finSum (fun j => w i * (E.M i j * vp j))) - bilinForm E.M w w := by
    unfold bilinForm
    rw [← d206_fs_sub]
    apply d206_fs_congr
    intro i
    unfold matVec
    rw [← d206_fs_mul, ← d206_fs_mul, ← d206_fs_sub]
    apply d206_fs_congr
    intro j
    rw [hsplit j, Int.mul_sub, Int.mul_sub]
  have h3 : 0 ≤ finSum (fun i => finSum (fun j => w i * (E.M i j * vp j))) := by
    apply d206_fs_nonneg
    intro i
    apply d206_fs_nonneg
    intro j
    by_cases hij : i = j
    · subst hij
      rw [Int.mul_comm (E.M i i), ← Int.mul_assoc, hdisj, Int.zero_mul]
      exact Int.le_refl 0
    · exact Int.mul_nonneg (hw0 i) (Int.mul_nonneg (E.off_diag_nonneg i j hij) (hvp0 j))
  have h4 := E.neg_semidef w
  have h5 : bilinForm E.M w w = 0 := by omega
  have h6 := E.neg_def w h5
  intro i
  have h7 := h6 i
  apply Classical.byContradiction
  intro hc
  have h8 : w i = -v i := by
    show (if v i < 0 then -v i else 0) = -v i
    rw [if_pos (by omega)]
  omega

theorem d206_part1 (r : Nat) (E : ExceptionalIntersection r) (v : Fin r → Int) :
      ((∀ i, matVec E.M v i ≤ 0) → ∀ i, 0 ≤ v i) ∧
      ((∀ i, matVec E.M v i = 0) → ∀ i, v i = 0) := by
  refine ⟨d206_neg_lemma r E v, ?_⟩
  intro h
  apply E.neg_def v
  apply d206_fs_zero
  intro i
  show v i * matVec E.M v i = 0
  rw [h i, Int.mul_zero]

theorem d206_eq_of_sub (G : AbGroupData) (a b : G.El) (h : abSub G a b = G.zero) : a = b := by
  have e : G.add (abSub G a b) b = a := by
    unfold abSub
    rw [G.add_assoc, G.add_left_neg, G.add_comm, G.zero_add]
  rw [h, G.zero_add] at e
  exact e.symm

theorem d206_dv (B : BirationalSystem) {W W1 Y : B.Model} (p : B.Mor W W1) (q : B.Mor W1 Y)
    (Δ : B.Divs Y) (F : B.Val) (h : B.IsDivisorOn F W1) :
    discrepVia B q Δ F = discrepVia B (B.compMor q p) Δ F := by
  have e1 := B.ramif_zero_on_strict p F h
  rw [B.coeff_pb_on_strict p F (B.K W1) h] at e1
  have e2 := d206_eq_of_sub _ _ _ e1
  unfold discrepVia
  rw [← e2, B.pb_comp, B.coeff_pb_on_strict p F _ h]

theorem d206_part2 (B : BirationalSystem) (Y W1 W2 : B.Model)
      (q1 : B.Mor W1 Y) (q2 : B.Mor W2 Y) (ΔY : B.Divs Y) (F : B.Val)
      (h1 : B.IsDivisorOn F W1) (h2 : B.IsDivisorOn F W2) :
      discrepVia B q1 ΔY F = discrepVia B q2 ΔY F := by
  obtain ⟨W, p1, p2, hc⟩ := B.commonDom q1 q2
  rw [d206_dv B p1 q1 ΔY F h1, d206_dv B p2 q2 ΔY F h2, hc]

theorem d206_part3 (B : BirationalSystem) (X Y Z : B.Model)
      (f : B.Mor Y X) (g : B.Mor Z X) (ΔY : B.Divs Y) (ΔX : B.Divs X) (F : B.Val)
      (hY : B.divAdd (B.K Y) ΔY = B.pb f (B.divAdd (B.K X) ΔX))
      (hZ : B.IsDivisorOn F Z) :
      ∃ (W : B.Model) (p : B.Mor W Z) (q : B.Mor W Y),
        B.compMor g p = B.compMor f q ∧
        B.IsDivisorOn F W ∧
        discrepVia B q ΔY F = discrepVia B (B.compMor g p) ΔX F ∧
        discrepVia B (B.compMor g p) ΔX F = discrepVia B g ΔX F := by
  obtain ⟨W, p, q, hc⟩ := B.commonDom g f
  refine ⟨W, p, q, hc, B.lift_divisor p F hZ, ?_, (d206_dv B p g ΔX F hZ).symm⟩
  unfold discrepVia
  rw [hY, ← B.pb_comp, ← hc]

theorem d206_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem d206_formW (v : Fin 2 → Int) :
    bilinForm matW v v = -(v ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
      (v ⟨0, by decide⟩ - v ⟨1, by decide⟩) * (v ⟨0, by decide⟩ - v ⟨1, by decide⟩)) := by
  have e : bilinForm matW v v =
      (0 + v ⟨0, by decide⟩ * ((0 + (-2) * v ⟨0, by decide⟩) + 1 * v ⟨1, by decide⟩)) +
        v ⟨1, by decide⟩ * ((0 + 1 * v ⟨0, by decide⟩) + (-1) * v ⟨1, by decide⟩) := rfl
  rw [e]
  grind

def d206_E : ExceptionalIntersection 2 where
  M := matW
  symm := by decide
  off_diag_nonneg := by decide
  neg_semidef := by
    intro v
    rw [d206_formW]
    have := d206_sq_nonneg (v ⟨0, by decide⟩)
    have := d206_sq_nonneg (v ⟨0, by decide⟩ - v ⟨1, by decide⟩)
    omega
  neg_def := by
    intro v hv
    rw [d206_formW] at hv
    have h1 := d206_sq_nonneg (v ⟨0, by decide⟩)
    have h2 := d206_sq_nonneg (v ⟨0, by decide⟩ - v ⟨1, by decide⟩)
    have h3 : v ⟨0, by decide⟩ * v ⟨0, by decide⟩ = 0 := by omega
    have h4 : (v ⟨0, by decide⟩ - v ⟨1, by decide⟩) * (v ⟨0, by decide⟩ - v ⟨1, by decide⟩) = 0 := by
      omega
    have h5 : v ⟨0, by decide⟩ = 0 := by
      rcases Int.mul_eq_zero.mp h3 with h | h <;> exact h
    have h6 : v ⟨0, by decide⟩ - v ⟨1, by decide⟩ = 0 := by
      rcases Int.mul_eq_zero.mp h4 with h | h <;> exact h
    intro i
    match i with
    | ⟨0, _⟩ => exact h5
    | ⟨1, _⟩ => omega

theorem d206_part4 :
    (¬ FanRefines fanZ fanY ∧
     ¬ FanRefines fanY fanZ ∧
     FanRefines fanW fanY ∧
     FanRefines fanW fanZ ∧
     (∃ E : ExceptionalIntersection 2, E.M = matW) ∧
     matVec matW pullbackE ⟨1, Nat.lt_succ_self 1⟩ = 0 ∧
     matVec matW pullbackE ⟨0, Nat.zero_lt_succ 1⟩ = -1 ∧
     relDiscrepWY ⟨1, Nat.lt_succ_self 1⟩ = toricDiscrepA2 (1, 2) ∧
     relCanWY ⟨1, Nat.lt_succ_self 1⟩ ≠ toricDiscrepA2 (1, 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨d206_E, rfl⟩, by decide, by decide, by decide, by decide⟩
  · intro h
    have := h (1, 1) (by simp [fanY])
    revert this
    simp [fanZ]
  · intro h
    have := h (1, 2) (by simp [fanZ])
    revert this
    simp [fanY]
  · intro r hr
    simp only [fanY, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]
  · intro r hr
    simp only [fanZ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fanW]

theorem d206_all : type_of% @main :=
  ⟨d206_part1, fun B Y W1 W2 q1 q2 ΔY F h1 h2 => d206_part2 B Y W1 W2 q1 q2 ΔY F h1 h2,
    fun B X Y Z f g ΔY ΔX F hY hZ => d206_part3 B X Y Z f g ΔY ΔX F hY hZ, d206_part4⟩

end OMA.S_mo_430042

theorem OMA.solution : type_of% @OMA.S_mo_430042.main := OMA.S_mo_430042.d206_all
