import OMAStatements.S_mo_425757
namespace OMA.S_mo_425757.Proof
open OMA.S_mo_425757
variable {R : Type} [CommRing R] {A : Type} [Ring A]

theorem ya {u v : W2} (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) (h3 : u.2.2 = v.2.2) : u = v := by
  obtain ⟨a, b, c⟩ := u
  obtain ⟨d, e, f⟩ := v
  simp only at h1 h2 h3
  rw [h1, h2, h3]
def yb : W2 := piW2 0 0
theorem yc (u v w : W2) : mulW2 (mulW2 u v) w = mulW2 u (mulW2 v w) := by
  obtain ⟨s, a, b⟩ := u
  obtain ⟨t, c, d⟩ := v
  obtain ⟨r, e, f⟩ := w
  cases s <;> cases t <;> cases r <;> apply ya <;> simp only [mulW2] <;> omega
theorem yd (w : W2) : mulW2 yb w = w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, yb, piW2] <;> omega
theorem ye (w : W2) : mulW2 w yb = w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, yb, piW2] <;> omega
theorem yf (w : W2) : mulW2 (invW2 w) w = yb := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, invW2, yb, piW2] <;> omega
theorem yg (w : W2) : mulW2 w (invW2 w) = yb := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, invW2, yb, piW2] <;> omega
theorem yh (w : W2) : mulW2 s1W2 (mulW2 s1W2 w) = w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, s1W2] <;> omega
theorem yi (w : W2) : mulW2 s0W2 (mulW2 s0W2 w) = w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [mulW2, s0W2] <;> omega
def yj (s : W2) : Prop := s = s1W2 ∨ s = s0W2
theorem yk (w : W2) :
    lenW2 (mulW2 s1W2 w) = lenW2 w + 1 ∨ lenW2 w = lenW2 (mulW2 s1W2 w) + 1 := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> simp only [mulW2, s1W2, lenW2] <;> omega
theorem yl (w : W2) :
    lenW2 (mulW2 s0W2 w) = lenW2 w + 1 ∨ lenW2 w = lenW2 (mulW2 s0W2 w) + 1 := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> simp only [mulW2, s0W2, lenW2] <;> omega
theorem ym (w : W2) : ¬ (lenW2 (mulW2 s1W2 w) < lenW2 w ∧ lenW2 (mulW2 s0W2 w) < lenW2 w) := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> simp only [mulW2, s1W2, s0W2, lenW2] <;> omega
theorem yn (w : W2) (h : lenW2 w ≠ 0) :
    lenW2 (mulW2 s1W2 w) < lenW2 w ∨ lenW2 (mulW2 s0W2 w) < lenW2 w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> simp only [mulW2, s1W2, s0W2, lenW2] at h ⊢ <;> omega
theorem yo (w : W2) (h : lenW2 w ≠ 0) :
    ∃ s, yj s ∧ lenW2 (mulW2 s w) < lenW2 w := by
  rcases yn w h with hd | hd
  · exact ⟨_, Or.inl rfl, hd⟩
  · exact ⟨_, Or.inr rfl, hd⟩
theorem yp (u v : W2) : lenW2 (mulW2 u v) ≤ lenW2 u + lenW2 v := by
  obtain ⟨s, a, b⟩ := u
  obtain ⟨t, c, d⟩ := v
  cases s <;> cases t <;> simp only [mulW2, lenW2] <;> omega
theorem yq (w : W2) : lenW2 (invW2 w) = lenW2 w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> simp only [invW2, lenW2] <;> omega
theorem yr (w x : W2) (h : lenW2 w = 0) : lenW2 (mulW2 w x) = lenW2 x := by
  obtain ⟨s, a, b⟩ := w
  obtain ⟨t, c, d⟩ := x
  cases s <;> cases t <;> simp only [mulW2, lenW2] at h ⊢ <;> omega
def ys (b : Bool) (s : W2) : W2 :=
  match b with
  | false => s
  | true => if s = s1W2 then s0W2 else s1W2
theorem yt (s : W2) : ys false s = s := rfl
theorem yu : ys true s1W2 = s0W2 := by
  show (if s1W2 = s1W2 then s0W2 else s1W2) = s0W2
  rw [if_pos rfl]
theorem yv : ys true s0W2 = s1W2 := by
  show (if s0W2 = s1W2 then s0W2 else s1W2) = s1W2
  rw [if_neg (by decide)]
theorem yw (w x : W2) (h : lenW2 w = 0) (s : W2) (hs : yj s) :
    mulW2 (ys w.1 s) (mulW2 w x) = mulW2 w (mulW2 s x) := by
  obtain ⟨b, a, c⟩ := w
  obtain ⟨t, d, e⟩ := x
  rcases hs with rfl | rfl <;> cases b
  · rw [yt]
    cases t <;> simp only [lenW2] at h <;> apply ya <;> simp only [mulW2, s1W2] <;> omega
  · rw [yu]
    cases t <;> simp only [lenW2] at h <;> apply ya <;> simp only [mulW2, s1W2, s0W2] <;> omega
  · rw [yt]
    cases t <;> simp only [lenW2] at h <;> apply ya <;> simp only [mulW2, s0W2] <;> omega
  · rw [yv]
    cases t <;> simp only [lenW2] at h <;> apply ya <;> simp only [mulW2, s1W2, s0W2] <;> omega
theorem yx (b : Bool) (s : W2) (hs : yj s) :
    ys b s = s1W2 ∨ ys b s = s0W2 := by
  rcases hs with rfl | rfl <;> cases b
  · exact Or.inl rfl
  · rw [yu]; exact Or.inr rfl
  · exact Or.inr rfl
  · rw [yv]; exact Or.inl rfl
theorem yy (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_assoc, ← add_assoc b, add_comm b c, add_assoc c]
theorem yz (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem yba {a b c : R} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h2
  exact h2
def ybb (q : R) (s : W2) (f : W2 → R) : W2 → R := fun x =>
  if lenW2 (mulW2 s x) < lenW2 x then (q - 1) * f x + f (mulW2 s x) else q * f (mulW2 s x)
def ybc (w : W2) (f : W2 → R) : W2 → R := fun x => f (mulW2 (invW2 w) x)
def ybd (q : R) (w : W2) (f : W2 → R) : W2 → R :=
  if lenW2 w = 0 then ybc w f
  else if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then ybb q s1W2 (ybd q (mulW2 s1W2 w) f)
  else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then ybb q s0W2 (ybd q (mulW2 s0W2 w) f)
  else f
termination_by lenW2 w
theorem ybe (q : R) (w : W2) (f : W2 → R) (h : lenW2 w = 0) : ybd q w f = ybc w f := by
  rw [ybd, if_pos h]
theorem ybf (q : R) (w s : W2) (f : W2 → R) (hs : yj s)
    (hd : lenW2 (mulW2 s w) < lenW2 w) : ybd q w f = ybb q s (ybd q (mulW2 s w) f) := by
  have hw : lenW2 w ≠ 0 := by omega
  rcases hs with rfl | rfl
  · rw [ybd, if_neg hw, dif_pos hd]
  · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h1 => ym w ⟨h1, hd⟩
    rw [ybd, if_neg hw, dif_neg h1, dif_pos hd]
theorem ybg (q : R) (w : W2) (h : List (W2 × R)) (hw : lenW2 w = 0) :
    heckeMulBasis q w h = h.map (fun wc => (mulW2 w wc.1, wc.2)) := by
  rw [heckeMulBasis, if_pos hw]
theorem ybh (q : R) (w : W2) (h : List (W2 × R)) (hd : lenW2 (mulW2 s1W2 w) < lenW2 w) :
    heckeMulBasis q w h = heckeMulS1 q (heckeMulBasis q (mulW2 s1W2 w) h) := by
  have hw : lenW2 w ≠ 0 := by omega
  rw [heckeMulBasis, if_neg hw, dif_pos hd]
theorem ybi (q : R) (w : W2) (h : List (W2 × R)) (hd : lenW2 (mulW2 s0W2 w) < lenW2 w) :
    heckeMulBasis q w h = heckeMulS0 q (heckeMulBasis q (mulW2 s0W2 w) h) := by
  have hw : lenW2 w ≠ 0 := by omega
  have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h1 => ym w ⟨h1, hd⟩
  rw [heckeMulBasis, if_neg hw, dif_neg h1, dif_pos hd]
theorem ybj (u : W2) : heckeEval ([] : List (W2 × R)) u = 0 := rfl
theorem ybk (x : W2 × R) (t : List (W2 × R)) (u : W2) :
    heckeEval (x :: t) u = (if u = x.1 then x.2 else 0) + heckeEval t u := by
  unfold heckeEval
  rw [List.map_cons, List.sum_cons]
theorem ybl (w : W2) (c : R) (u : W2) :
    heckeEval [(w, c)] u = if u = w then c else 0 := by
  rw [ybk, ybj, add_zero]
theorem ybm (w x u : W2) : u = mulW2 w x ↔ mulW2 (invW2 w) u = x := by
  constructor
  · intro h; rw [h, ← yc, yf, yd]
  · intro h; rw [← h, ← yc, yg, yd]
theorem ybn (q : R) (s : W2) (A B : W2 → R) (u : W2) :
    ybb q s (fun v => A v + B v) u = ybb q s A u + ybb q s B u := by
  unfold ybb
  by_cases h : lenW2 (mulW2 s u) < lenW2 u
  · rw [if_pos h, if_pos h, if_pos h, mul_add, yy]
  · rw [if_neg h, if_neg h, if_neg h, mul_add]
theorem ybo (q : R) (s : W2) (c : R) (A : W2 → R) (u : W2) :
    ybb q s (fun v => c * A v) u = c * ybb q s A u := by
  unfold ybb
  by_cases h : lenW2 (mulW2 s u) < lenW2 u
  · rw [if_pos h, if_pos h, mul_add, yz]
  · rw [if_neg h, if_neg h, yz]
theorem ybp (q : R) (s : W2) (u : W2) : ybb q s (fun _ => (0 : R)) u = 0 := by
  unfold ybb
  by_cases h : lenW2 (mulW2 s u) < lenW2 u
  · rw [if_pos h, mul_zero, add_zero]
  · rw [if_neg h, mul_zero]
theorem ybq (s : W2) (hs : yj s) (w : W2) : mulW2 s (mulW2 s w) = w := by
  rcases hs with rfl | rfl
  · exact yh w
  · exact yi w
theorem ybr (s : W2) (hs : yj s) (w : W2) :
    lenW2 (mulW2 s w) = lenW2 w + 1 ∨ lenW2 w = lenW2 (mulW2 s w) + 1 := by
  rcases hs with rfl | rfl
  · exact yk w
  · exact yl w
def ybs (q : R) (s : W2) (h : List (W2 × R)) : List (W2 × R) :=
  h.flatMap (fun wc =>
    if lenW2 (mulW2 s wc.1) < lenW2 wc.1 then
      [(wc.1, wc.2 * (q - 1)), (mulW2 s wc.1, wc.2 * q)]
    else
      [(mulW2 s wc.1, wc.2)])
theorem ybt (q : R) (h : List (W2 × R)) : heckeMulS1 q h = ybs q s1W2 h := rfl
theorem ybu (q : R) (h : List (W2 × R)) : heckeMulS0 q h = ybs q s0W2 h := rfl
theorem ybv (q : R) (w : W2) (h : List (W2 × R)) (s : W2) (hs : yj s)
    (hd : lenW2 (mulW2 s w) < lenW2 w) :
    heckeMulBasis q w h = ybs q s (heckeMulBasis q (mulW2 s w) h) := by
  rcases hs with rfl | rfl
  · exact ybh q w h hd
  · exact ybi q w h hd
def ybw (w : W2) (c : R) : W2 → R := fun v => if v = w then c else 0
theorem ybx (w : W2) (c : R) : ybw w c w = c := if_pos rfl
theorem yby (w : W2) (c : R) (v : W2) (h : v ≠ w) : ybw w c v = 0 := if_neg h
theorem ybz (w : W2) (c : R) (t : List (W2 × R)) (u : W2) :
    heckeEval ((w, c) :: t) u = ybw w c u + heckeEval t u := ybk (w, c) t u
theorem yca (w : W2) (c : R) (u : W2) : heckeEval [(w, c)] u = ybw w c u :=
  ybl w c u
theorem ycb (x : W2 × R) (t : List (W2 × R)) :
    heckeEval (x :: t) = fun v => ybw x.1 x.2 v + heckeEval t v := by
  funext v
  exact ybk x t v
def ycc (q : R) : List (W2 × R) → (W2 → R) → (W2 → R)
  | [], _ => fun _ => 0
  | x :: t, f => fun v => x.2 * ybd q x.1 f v + ycc q t f v
theorem ycd (q : R) (x : W2 × R) (t : List (W2 × R)) (f : W2 → R) (v : W2) :
    ycc q (x :: t) f v = x.2 * ybd q x.1 f v + ycc q t f v := rfl
theorem yce (q : R) (f : W2 → R) (v : W2) : ycc q [] f v = 0 := rfl
theorem ycf (q : R) (l1 l2 : List (W2 × R)) (f : W2 → R) (v : W2) :
    ycc q (l1 ++ l2) f v = ycc q l1 f v + ycc q l2 f v := by
  induction l1 with
  | nil => rw [List.nil_append, yce, zero_add]
  | cons x t ih => rw [List.cons_append, ycd, ycd, ih, add_assoc]
theorem ycg (q c : R) (l : List (W2 × R)) (f : W2 → R) (v : W2) :
    ycc q (l.map (fun ud => (ud.1, c * ud.2))) f v = c * ycc q l f v := by
  induction l with
  | nil => exact (mul_zero c).symm
  | cons x t ih =>
    rw [List.map_cons, ycd, ycd, ih, mul_add, mul_assoc]
theorem ych (q : R) (s : W2) (hs : yj s) (g : W2 → R) (u : W2) :
    ybb q s (ybb q s g) u = (q - 1) * ybb q s g u + q * g u := by
  have hex := ybr s hs u
  unfold ybb
  rw [ybq s hs u]
  by_cases hl : lenW2 (mulW2 s u) < lenW2 u
  · rw [if_pos hl, if_neg (by omega : ¬ lenW2 u < lenW2 (mulW2 s u))]
  · rw [if_neg hl, if_neg hl, if_pos (by omega : lenW2 u < lenW2 (mulW2 s u)), mul_add, yz]
theorem yci (q : R) : ∀ (n : Nat) (w : W2), lenW2 w = n → ∀ (A B : W2 → R) (u : W2), ybd q w (fun v => A v + B v) u = ybd q w A u + ybd q w B u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn A B u
    by_cases h0 : lenW2 w = 0
    · rw [ybe q w _ h0, ybe q w _ h0, ybe q w _ h0]
      rfl
    · obtain ⟨s, hs, hd⟩ := yo w h0
      rw [ybf q w s _ hs hd, ybf q w s _ hs hd, ybf q w s _ hs hd, funext (ih _ (by omega) (mulW2 s w) rfl A B), ybn]
theorem ycj (q c : R) : ∀ (n : Nat) (w : W2), lenW2 w = n → ∀ (A : W2 → R) (u : W2), ybd q w (fun v => c * A v) u = c * ybd q w A u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn A u
    by_cases h0 : lenW2 w = 0
    · rw [ybe q w _ h0, ybe q w _ h0]
      rfl
    · obtain ⟨s, hs, hd⟩ := yo w h0
      rw [ybf q w s _ hs hd, ybf q w s _ hs hd, funext (ih _ (by omega) (mulW2 s w) rfl A), ybo]
theorem yck (w x : W2) : invW2 (mulW2 w x) = mulW2 (invW2 x) (invW2 w) := by
  obtain ⟨s, a, b⟩ := w
  obtain ⟨t, c, d⟩ := x
  cases s <;> cases t <;> apply ya <;> simp only [mulW2, invW2] <;> omega
theorem ycl (q : R) (w : W2) (hw : lenW2 w = 0) (s : W2) (hs : yj s)
    (g : W2 → R) (u : W2) :
    ybb q (ys w.1 s) (ybc w g) u = ybc w (ybb q s g) u := by
  have hwi : lenW2 (invW2 w) = 0 := by rw [yq]; exact hw
  have key : mulW2 (invW2 w) (mulW2 (ys w.1 s) u) = mulW2 s (mulW2 (invW2 w) u) := by
    have := yw w (mulW2 (invW2 w) u) hw s hs
    rw [← yc w (invW2 w), yg, yd] at this
    rw [this, ← yc, yf, yd]
  have l1 : lenW2 (mulW2 (ys w.1 s) u) = lenW2 (mulW2 s (mulW2 (invW2 w) u)) := by
    rw [← key, yr _ _ hwi]
  have l2 : lenW2 u = lenW2 (mulW2 (invW2 w) u) := by rw [yr _ _ hwi]
  unfold ybb ybc
  rw [l1, l2, key]
theorem ycm (q : R) (w : W2) (hw : lenW2 w = 0) :
    ∀ (n : Nat) (x : W2), lenW2 x = n → ∀ (f : W2 → R) (u : W2), ybd q (mulW2 w x) f u = ybc w (ybd q x f) u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro x hn f u
    by_cases h0 : lenW2 x = 0
    · have h0' : lenW2 (mulW2 w x) = 0 := by rw [yr _ _ hw]; exact h0
      rw [ybe q _ _ h0', ybe q _ _ h0]
      show f (mulW2 (invW2 (mulW2 w x)) u) = f (mulW2 (invW2 x) (mulW2 (invW2 w) u))
      rw [yck, yc]
    · obtain ⟨s, hs, hd⟩ := yo x h0
      have hc := yw w x hw s hs
      have hd' : lenW2 (mulW2 (ys w.1 s) (mulW2 w x)) < lenW2 (mulW2 w x) := by
        rw [hc, yr _ _ hw, yr _ _ hw]; exact hd
      have e := funext (ih _ (by omega) (mulW2 s x) rfl f)
      rw [ybf q _ _ _ (yx w.1 s hs) hd', hc, e, ycl q w hw s hs, ybf q x s _ hs hd]
theorem ycn (q : R) (s : W2) (hs : yj s) (l : List (W2 × R)) (f : W2 → R)
    (u : W2) : ycc q (ybs q s l) f u = ybb q s (ycc q l f) u := by
  induction l generalizing u with
  | nil =>
    show (0 : R) = _
    rw [← ybp q s u]
    rfl
  | cons x t ih =>
    unfold ybs
    rw [List.flatMap_cons, ycf]
    rw [show List.flatMap _ t = ybs q s t from rfl, ih]
    have e : ycc q (x :: t) f = fun v => x.2 * ybd q x.1 f v + ycc q t f v := rfl
    rw [e, ybn, ybo]
    congr 1
    obtain ⟨v, c⟩ := x
    have hex := ybr s hs v
    by_cases hl : lenW2 (mulW2 s v) < lenW2 v
    · rw [if_pos hl, ycd, ycd, yce, add_zero]
      show c * (q - 1) * ybd q v f u + c * q * ybd q (mulW2 s v) f u = c * ybb q s (ybd q v f) u
      have e2 : ybd q v f = ybb q s (ybd q (mulW2 s v) f) := ybf q v s f hs hl
      rw [e2, ych q s hs, ← e2, mul_add, mul_assoc, mul_assoc]
    · have hl' : lenW2 (mulW2 s (mulW2 s v)) < lenW2 (mulW2 s v) := by
        rw [ybq s hs]; omega
      rw [if_neg hl, ycd, yce, add_zero]
      show c * ybd q (mulW2 s v) f u = c * ybb q s (ybd q v f) u
      rw [ybf q _ s f hs hl', ybq s hs]
theorem yco (q : R) : ∀ (n : Nat) (w : W2), lenW2 w = n → ∀ (h : List (W2 × R))
    (f : W2 → R) (u : W2), ycc q (heckeMulBasis q w h) f u = ybd q w (ycc q h f) u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn h f u
    by_cases h0 : lenW2 w = 0
    · rw [ybg q w h h0, ybe q w _ h0]
      induction h generalizing u with
      | nil => rfl
      | cons x t iht =>
        rw [List.map_cons, ycd, iht]
        show x.2 * ybd q (mulW2 w x.1) f u + _ = x.2 * ybd q x.1 f (mulW2 (invW2 w) u) + _
        rw [ycm q w h0 _ x.1 rfl f u]
        rfl
    · obtain ⟨s, hs, hd⟩ := yo w h0
      rw [ybv q w h s hs hd, ycn q s hs, funext (ih _ (by omega) (mulW2 s w) rfl h f), ybf q w s _ hs hd]
theorem ycp (q : R) (h1 h2 : List (W2 × R)) (f : W2 → R) (u : W2) :
    ycc q (heckeMul q h1 h2) f u = ycc q h1 (ycc q h2 f) u := by
  induction h1 generalizing u with
  | nil => rfl
  | cons x t ih =>
    unfold heckeMul
    rw [List.flatMap_cons, ycf]
    rw [show List.flatMap _ t = heckeMul q t h2 from rfl, ih, ycg, yco q _ x.1 rfl h2 f u, ycd]
theorem ycq (w v : W2) (c : R) (u : W2) : ybc w (ybw v c) u = ybw (mulW2 w v) c u := by
  show (if mulW2 (invW2 w) u = v then c else 0) = (if u = mulW2 w v then c else 0)
  by_cases h : u = mulW2 w v
  · rw [if_pos ((ybm w v u).mp h), if_pos h]
  · have h' : ¬ mulW2 (invW2 w) u = v := fun h' => h ((ybm w v u).mpr h')
    rw [if_neg h, if_neg h']
theorem ycr (q : R) (s : W2) (hs : yj s) (v : W2) (c : R)
    (hup : lenW2 v < lenW2 (mulW2 s v)) (u : W2) :
    ybb q s (ybw v c) u = ybw (mulW2 s v) c u := by
  have hne : mulW2 s v ≠ v := fun h => by rw [h] at hup; omega
  unfold ybb
  by_cases hu : u = mulW2 s v
  · have hsu : mulW2 s u = v := by rw [hu, ybq s hs]
    have hl : lenW2 (mulW2 s u) < lenW2 u := by rw [hsu, hu]; exact hup
    rw [if_pos hl, hsu, ybx, hu, ybx, yby _ _ _ hne, mul_zero, zero_add]
  · have hsu : mulW2 s u ≠ v := fun h => hu (by rw [← h, ybq s hs])
    rw [yby _ _ _ hsu, yby _ _ _ hu]
    by_cases hl : lenW2 (mulW2 s u) < lenW2 u
    · have huv : u ≠ v := by
        intro h
        rw [h] at hl
        omega
      rw [if_pos hl, yby _ _ _ huv, mul_zero, add_zero]
    · rw [if_neg hl, mul_zero]
theorem ycs (q : R) (s : W2) (hs : yj s) (v : W2) (c : R)
    (hdown : lenW2 (mulW2 s v) < lenW2 v) (u : W2) :
    ybb q s (ybw v c) u = (q - 1) * ybw v c u + q * ybw (mulW2 s v) c u := by
  have hne : mulW2 s v ≠ v := fun h => by rw [h] at hdown; omega
  unfold ybb
  by_cases hu : u = v
  · rw [hu, if_pos hdown, ybx, yby _ _ _ hne, yby _ _ _ (Ne.symm hne)]
    simp only [mul_zero, add_zero, zero_add]
  · by_cases hu2 : u = mulW2 s v
    · have hsu : mulW2 s u = v := by rw [hu2, ybq s hs]
      have hl : ¬ lenW2 (mulW2 s u) < lenW2 u := by rw [hsu, hu2]; omega
      rw [if_neg hl, hsu, ybx, yby _ _ _ hu, hu2, ybx]
      simp only [mul_zero, add_zero, zero_add]
    · have hsu : mulW2 s u ≠ v := fun h => hu2 (by rw [← h, ybq s hs])
      rw [yby _ _ _ hu, yby _ _ _ hu2, yby _ _ _ hsu]
      by_cases hl : lenW2 (mulW2 s u) < lenW2 u
      · rw [if_pos hl]
        simp only [mul_zero, add_zero, zero_add]
      · rw [if_neg hl]
        simp only [mul_zero, add_zero, zero_add]
theorem yct (s w : W2) (hs : yj s) (hd : lenW2 (mulW2 s w) < lenW2 w)
    (w2 : W2) (hadd : lenW2 (mulW2 w w2) = lenW2 w + lenW2 w2) :
    lenW2 (mulW2 (mulW2 s w) w2) = lenW2 (mulW2 s w) + lenW2 w2 ∧
      lenW2 (mulW2 s (mulW2 w w2)) < lenW2 (mulW2 w w2) := by
  have h1 := yp (mulW2 s w) w2
  have h2 := ybr s hs (mulW2 w w2)
  have h3 := ybr s hs w
  rw [yc] at h1 ⊢
  constructor <;> omega
theorem ycu (q : R) : ∀ (n : Nat) (w1 : W2), lenW2 w1 = n → ∀ (w2 : W2) (c : R) (u : W2), lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2 →
    ybd q w1 (ybw w2 c) u = ybw (mulW2 w1 w2) c u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w1 hn w2 c u hadd
    by_cases h0 : lenW2 w1 = 0
    · rw [ybe q w1 _ h0, ycq]
    · obtain ⟨s, hs, hd⟩ := yo w1 h0
      obtain ⟨hl1, hl2⟩ := yct s w1 hs hd w2 hadd
      have e := funext (ih _ (by omega) (mulW2 s w1) rfl w2 c · hl1)
      rw [ybf q w1 s _ hs hd, e, yc]
      have hup : lenW2 (mulW2 s (mulW2 w1 w2)) <
          lenW2 (mulW2 s (mulW2 s (mulW2 w1 w2))) := by rw [ybq s hs]; exact hl2
      rw [ycr q s hs _ c hup, ybq s hs]
theorem ycv (q : R) : ∀ (n : Nat) (w1 : W2), lenW2 w1 = n → ∀ (w2 : W2) (f : W2 → R) (u : W2), lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2 →
    ybd q w1 (ybd q w2 f) u = ybd q (mulW2 w1 w2) f u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w1 hn w2 f u hadd
    by_cases h0 : lenW2 w1 = 0
    · rw [ybe q w1 _ h0, ycm q w1 h0 _ w2 rfl f u]
    · obtain ⟨s, hs, hd⟩ := yo w1 h0
      obtain ⟨hl1, hl2⟩ := yct s w1 hs hd w2 hadd
      have e := funext (ih _ (by omega) (mulW2 s w1) rfl w2 f · hl1)
      rw [ybf q w1 s _ hs hd, e, ybf q (mulW2 w1 w2) s f hs hl2, yc]
theorem ycw : lenW2 yb = 0 := by decide
theorem ycx (q : R) (w : W2) (c : R) (u : W2) : ybd q w (ybw yb c) u = ybw w c u := by
  rw [ycu q _ w rfl yb c u (by rw [ye, ycw, Nat.add_zero]), ye]
theorem ycy (w : W2) (c : R) (u : W2) : c * ybw w 1 u = ybw w c u := by
  by_cases h : u = w
  · rw [h, ybx, ybx, mul_one]
  · rw [yby _ _ _ h, yby _ _ _ h, mul_zero]
theorem ycz (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval h u = ycc q h (ybw yb 1) u := by
  induction h with
  | nil => rfl
  | cons x t ih =>
    rw [ybk, ycd, ih, ycx, ycy]
    rfl
theorem yda (q : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h1 h2) u = ycc q h1 (heckeEval h2) u := by
  rw [ycz q (heckeMul q h1 h2) u, ycp, show heckeEval h2 = ycc q h2 (ybw yb 1) from funext (ycz q h2)]
theorem ydb (w : W2) (c : R) : heckeEval [(w, c)] = ybw w c :=
  funext (yca w c)
theorem ydc (q : R) (w : W2) (c : R) (g : W2 → R) (u : W2) :
    ycc q [(w, c)] g u = c * ybd q w g u := by
  rw [ycd, yce, add_zero]
theorem ydd (g : W2 → R) (u : W2) : ybc yb g u = g u := by
  show g (mulW2 (invW2 yb) u) = g u
  rw [show invW2 yb = yb from rfl, yd]
theorem yde (q : R) (s : W2) (hs : yj s) (g : W2 → R) (u : W2) :
    ybd q s g u = ybb q s g u := by
  have hss : mulW2 s s = yb := by rcases hs with rfl | rfl <;> decide
  have hd : lenW2 (mulW2 s s) < lenW2 s := by rcases hs with rfl | rfl <;> decide
  have e : ybd q (mulW2 s s) g = g := by
    funext v
    rw [hss, ybe q yb g ycw, ydd]
  rw [ybf q s s g hs hd, e]
theorem ydf (q : R) (w1 w2 : W2) (h : lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2) :
    heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)] := by
  funext u
  rw [yda, ydb, ydc, one_mul, ycu q _ w1 rfl w2 1 u h, yca]
theorem ydg (q : R) (s : W2) (hs : yj s) :
    heckeEval (heckeMul q [(s, 1)] [(s, 1)]) = heckeEval [(s, q - 1), (piW2 0 0, q)] := by
  have hss : mulW2 s s = yb := by rcases hs with rfl | rfl <;> decide
  have hd : lenW2 (mulW2 s s) < lenW2 s := by rcases hs with rfl | rfl <;> decide
  funext u
  rw [yda, ydb, ydc, one_mul, yde q s hs, ycs q s hs s 1 hd, ybz, yca, ycy, ycy, hss]
  rfl
theorem ydh (q : R) (s s' : W2) (h1 : lenW2 (mulW2 s omInvW2) = lenW2 s + lenW2 omInvW2)
    (h2 : lenW2 (mulW2 omW2 (mulW2 s omInvW2)) = lenW2 omW2 + lenW2 (mulW2 s omInvW2))
    (h3 : mulW2 omW2 (mulW2 s omInvW2) = s') :
    heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s, 1)]) [(omInvW2, 1)]) =
      heckeEval [(s', 1)] := by
  funext u
  have e : ycc q [(s, 1)] (ybw omInvW2 1) = ybw (mulW2 s omInvW2) 1 := by
    funext v
    rw [ydc, one_mul, ycu q _ s rfl omInvW2 1 v h1]
  rw [yda, ycp, ydb, e, ydc, one_mul, ycu q _ omW2 rfl _ 1 u h2, h3, yca]
theorem ydi (q qInv : R) (w : W2) (h : lenW2 w = 0) :
    invBasis q qInv w = [(invW2 w, 1)] := by
  rw [invBasis, if_pos h]
theorem ydj (q qInv : R) (w s : W2) (hs : yj s)
    (hd : lenW2 (mulW2 s w) < lenW2 w) :
    invBasis q qInv w = heckeMul q (invBasis q qInv (mulW2 s w))
      [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] := by
  have hw : lenW2 w ≠ 0 := by omega
  rcases hs with rfl | rfl
  · rw [invBasis, if_neg hw, dif_pos hd]
  · have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h1 => ym w ⟨h1, hd⟩
    rw [invBasis, if_neg hw, dif_neg h1, dif_pos hd]
theorem ydk (w : W2) : invW2 (invW2 w) = w := by
  obtain ⟨s, a, b⟩ := w
  cases s <;> apply ya <;> simp only [invW2] <;> omega
theorem ydl (q qInv : R) (s : W2) (hs : yj s) (g : W2 → R) :
    ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] g =
      fun v => qInv * ybb q s g v + -(qInv * (q - 1)) * g v := by
  funext v
  rw [ycd, ycd, yce, add_zero, yde q s hs]
  show _ + -(qInv * (q - 1)) * ybd q yb g v = _
  rw [ybe q yb g ycw, ydd]
theorem ydm (q qInv a b : R) (h : q * qInv = 1) :
    qInv * ((q - 1) * a + q * b) + -(qInv * (q - 1)) * a = b := by
  rw [mul_add, ← mul_assoc qInv (q - 1) a, ← mul_assoc qInv q b, mul_comm qInv q, h, one_mul, neg_mul, add_comm (qInv * (q - 1) * a) b, add_assoc, add_neg_cancel, add_zero]
theorem ydn (q qInv : R) (h : q * qInv = 1) (s : W2) (hs : yj s) (g : W2 → R)
    (u : W2) : ybb q s (ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] g) u = g u := by
  rw [ydl q qInv s hs, ybn, ybo, ybo, ych q s hs, ydm q qInv _ _ h]
theorem ydo (q qInv : R) (h : q * qInv = 1) (s : W2) (hs : yj s) (g : W2 → R)
    (u : W2) : ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] (ybb q s g) u = g u := by
  rw [ydl q qInv s hs]
  show qInv * ybb q s (ybb q s g) u + -(qInv * (q - 1)) * ybb q s g u = g u
  rw [ych q s hs, ydm q qInv _ _ h]
theorem ydp (q qInv : R) (hq : q * qInv = 1) : ∀ (n : Nat) (w : W2), lenW2 w = n →
    ∀ (g : W2 → R) (u : W2), ybd q w (ycc q (invBasis q qInv w) g) u = g u ∧
      ycc q (invBasis q qInv w) (ybd q w g) u = g u := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn g u
    by_cases h0 : lenW2 w = 0
    · have h0' : lenW2 (invW2 w) = 0 := by rw [yq]; exact h0
      rw [ydi q qInv w h0]
      constructor
      · rw [ybe q w _ h0]
        show ycc q [(invW2 w, 1)] g (mulW2 (invW2 w) u) = g u
        rw [ydc, one_mul, ybe q _ _ h0']
        show g (mulW2 (invW2 (invW2 w)) (mulW2 (invW2 w) u)) = g u
        rw [ydk, ← yc, yg, yd]
      · rw [ydc, one_mul, ybe q _ _ h0']
        show ybd q w g (mulW2 (invW2 (invW2 w)) u) = g u
        rw [ybe q w _ h0]
        show g (mulW2 (invW2 w) (mulW2 (invW2 (invW2 w)) u)) = g u
        rw [ydk, ← yc, yf, yd]
    · obtain ⟨s, hs, hd⟩ := yo w h0
      have em : ∀ G : W2 → R, ycc q (invBasis q qInv w) G =
          ycc q (invBasis q qInv (mulW2 s w))
            (ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] G) := by
        intro G
        funext v
        rw [ydj q qInv w s hs hd, ycp]
      constructor
      · have e1 : ybd q (mulW2 s w) (ycc q (invBasis q qInv (mulW2 s w))
            (ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] g)) =
            ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] g :=
          funext (fun v => (ih _ (by omega) (mulW2 s w) rfl
            (ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] g) v).1)
        rw [em, ybf q w s _ hs hd, e1, ydn q qInv hq s hs]
      · have e2 : ycc q [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] (ybd q w g) =
            ybd q (mulW2 s w) g := by
          funext v
          rw [ybf q w s g hs hd, ydo q qInv hq s hs]
        rw [em, e2, (ih _ (by omega) (mulW2 s w) rfl g u).2]
theorem ydq (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, 1)] ∧
    heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, 1)] := by
  have he : heckeEval (invBasis q qInv w) = ycc q (invBasis q qInv w) (ybw yb 1) :=
    funext (ycz q _)
  constructor
  · funext u
    rw [yda, ydc, one_mul, he, (ydp q qInv hq _ w rfl _ u).1, yca]
    rfl
  · funext u
    have e : ybw w (1 : R) = ybd q w (ybw yb 1) := funext (fun v => (ycx q w 1 v).symm)
    rw [yda, ydb, e, (ydp q qInv hq _ w rfl _ u).2, yca]
    rfl
def ydr (q : R) (s : W2) (f : W2 → R) : W2 → R := fun u =>
  if lenW2 (mulW2 u s) < lenW2 u then (q - 1) * f u + f (mulW2 u s) else q * f (mulW2 u s)
theorem yds (s : W2) (hs : yj s) (u : W2) : mulW2 (mulW2 u s) s = u := by
  have hss : mulW2 s s = yb := by rcases hs with rfl | rfl <;> decide
  rw [yc, hss, ye]
theorem ydt (s : W2) (hs : yj s) (u : W2) :
    lenW2 (mulW2 u s) = lenW2 u + 1 ∨ lenW2 u = lenW2 (mulW2 u s) + 1 := by
  obtain ⟨b, a, c⟩ := u
  rcases hs with rfl | rfl <;> cases b <;> simp only [mulW2, s1W2, s0W2, lenW2] <;> omega
theorem ydu (s : W2) (hs : yj s) : lenW2 s = 1 := by
  rcases hs with rfl | rfl <;> decide
theorem ydv (q : R) (s : W2) (A B : W2 → R) (u : W2) :
    ydr q s (fun v => A v + B v) u = ydr q s A u + ydr q s B u := by
  unfold ydr
  by_cases h : lenW2 (mulW2 u s) < lenW2 u
  · rw [if_pos h, if_pos h, if_pos h, mul_add, yy]
  · rw [if_neg h, if_neg h, if_neg h, mul_add]
theorem ydw (q : R) (s : W2) (u : W2) : ydr q s (fun _ => (0 : R)) u = 0 := by
  unfold ydr
  by_cases h : lenW2 (mulW2 u s) < lenW2 u
  · rw [if_pos h, mul_zero, add_zero]
  · rw [if_neg h, mul_zero]
theorem ydx (q : R) (s : W2) (hs : yj s) (x : W2) (u : W2) :
    ybd q x (ybw s 1) u = if lenW2 (mulW2 x s) < lenW2 x then
      (q - 1) * ybw x 1 u + q * ybw (mulW2 x s) 1 u else ybw (mulW2 x s) 1 u := by
  have hex := ydt s hs x
  have hl1 := ydu s hs
  by_cases hl : lenW2 (mulW2 x s) < lenW2 x
  · rw [if_pos hl]
    have hx : mulW2 (mulW2 x s) s = x := yds s hs x
    have hadd : lenW2 (mulW2 (mulW2 x s) s) = lenW2 (mulW2 x s) + lenW2 s := by rw [hx]; omega
    have hss : mulW2 s s = yb := by rcases hs with rfl | rfl <;> decide
    have hd : lenW2 (mulW2 s s) < lenW2 s := by rw [hss, ycw]; omega
    have e1 : ybd q s (ybw s (1 : R)) =
        fun v => (q - 1) * ybw s 1 v + q * ybw yb 1 v := by
      funext v
      rw [yde q s hs, ycs q s hs s 1 hd v, hss]
    have e2 : ybd q x (ybw s (1 : R)) u = ybd q (mulW2 x s) (ybd q s (ybw s 1)) u := by
      rw [ycv q _ (mulW2 x s) rfl s _ u hadd, hx]
    rw [e2, e1]
    rw [show (fun v => (q - 1) * ybw s (1 : R) v + q * ybw yb 1 v) =
        fun v => (fun v => (q - 1) * ybw s (1 : R) v) v + (fun v => q * ybw yb (1 : R) v) v
        from rfl]
    rw [yci q _ _ rfl, ycj q _ _ _ rfl, ycj q _ _ _ rfl, ycu q _ _ rfl s 1 u hadd, hx, ycx]
  · rw [if_neg hl]
    exact ycu q _ x rfl s 1 u (by omega)
theorem ydy (q : R) (s : W2) (hs : yj s) (x : W2) (c : R) (u : W2) :
    ydr q s (ybw x c) u = c * ybd q x (ybw s 1) u := by
  rw [ydx q s hs x u]
  have hex := ydt s hs x
  have hne : mulW2 x s ≠ x := fun h => by rw [h] at hex; omega
  unfold ydr
  by_cases hl : lenW2 (mulW2 x s) < lenW2 x
  · rw [if_pos hl]
    by_cases hu : u = x
    · rw [hu, if_pos hl, ybx, ybx, yby _ _ _ hne, yby _ _ _ (Ne.symm hne)]
      simp only [mul_zero, add_zero, mul_one]
      rw [mul_comm]
    · by_cases hu2 : u = mulW2 x s
      · have hus : mulW2 u s = x := by rw [hu2, yds s hs]
        have hl' : ¬ lenW2 (mulW2 u s) < lenW2 u := by rw [hus, hu2]; omega
        rw [if_neg hl', hus, ybx, yby _ _ _ hu, hu2, ybx]
        simp only [mul_zero, zero_add, mul_one]
        rw [mul_comm]
      · have hus : mulW2 u s ≠ x := fun h => hu2 (by rw [← h, yds s hs])
        rw [yby _ _ _ hu, yby _ _ _ hu2, yby _ _ _ hus, yby _ _ _ hu]
        by_cases hl' : lenW2 (mulW2 u s) < lenW2 u
        · rw [if_pos hl']
          simp only [mul_zero, add_zero]
        · rw [if_neg hl']
          simp only [mul_zero, add_zero]
  · rw [if_neg hl]
    by_cases hu : u = mulW2 x s
    · have hus : mulW2 u s = x := by rw [hu, yds s hs]
      have hl' : lenW2 (mulW2 u s) < lenW2 u := by rw [hus, hu]; omega
      rw [if_pos hl', hus, ybx, hu, yby _ _ _ hne, ybx]
      simp only [mul_zero, zero_add, mul_one]
    · by_cases hu2 : u = x
      · have hl' : ¬ lenW2 (mulW2 u s) < lenW2 u := by rw [hu2]; omega
        rw [if_neg hl', hu2, yby _ _ _ hne, yby _ _ _ (Ne.symm hne)]
        simp only [mul_zero]
      · have hus : mulW2 u s ≠ x := fun h => hu (by rw [← h, yds s hs])
        rw [yby _ _ _ hus, yby _ _ _ hu, yby _ _ _ hu2]
        by_cases hl' : lenW2 (mulW2 u s) < lenW2 u
        · rw [if_pos hl']
          simp only [mul_zero, add_zero]
        · rw [if_neg hl']
          simp only [mul_zero]
theorem ydz (q : R) (s : W2) (hs : yj s) (h : List (W2 × R)) (u : W2) :
    ycc q h (ybw s 1) u = ydr q s (heckeEval h) u := by
  induction h generalizing u with
  | nil =>
    show (0 : R) = _
    rw [← ydw q s u]
    rfl
  | cons x t ih =>
    rw [ycd, ih, ycb, ydv, ydy q s hs]
theorem yea (q : R) (h : List (W2 × R)) (A B : W2 → R) (u : W2) :
    ycc q h (fun v => A v + B v) u = ycc q h A u + ycc q h B u := by
  induction h with
  | nil => exact (add_zero (0 : R)).symm
  | cons x t ih =>
    rw [ycd, ycd, ycd, ih, yci q _ _ rfl, mul_add, yy]
theorem yeb (q c : R) (h : List (W2 × R)) (A : W2 → R) (u : W2) :
    ycc q h (fun v => c * A v) u = c * ycc q h A u := by
  induction h with
  | nil => exact (mul_zero c).symm
  | cons x t ih =>
    rw [ycd, ycd, ih, ycj q _ _ _ rfl, mul_add, yz]
theorem yec (q qInv : R) (s : W2) :
    heckeEval [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))] =
      fun v => (fun v => qInv * ybw s 1 v) v +
        (fun v => -(qInv * (q - 1)) * ybw yb (1 : R) v) v := by
  funext v
  rw [ybz, yca]
  show _ = qInv * ybw s 1 v + -(qInv * (q - 1)) * ybw yb 1 v
  rw [ycy, ycy]
  rfl
theorem yed (q qInv : R) (w s : W2) (hs : yj s)
    (hd : lenW2 (mulW2 s w) < lenW2 w) (u : W2) :
    heckeEval (invBasis q qInv w) u =
      qInv * ydr q s (heckeEval (invBasis q qInv (mulW2 s w))) u +
        -(qInv * (q - 1)) * heckeEval (invBasis q qInv (mulW2 s w)) u := by
  rw [ydj q qInv w s hs hd, yda, yec, yea, yeb, yeb, ydz q s hs, ← ycz]
theorem yee (w : W2) : detValW2 (invW2 w) = -detValW2 w := by
  obtain ⟨b, a, c⟩ := w
  cases b <;> simp only [invW2, detValW2] <;> omega
theorem yef (s : W2) (hs : yj s) (w : W2) :
    detValW2 (mulW2 s w) = detValW2 w := by
  obtain ⟨b, a, c⟩ := w
  rcases hs with rfl | rfl <;> cases b <;> simp only [mulW2, s1W2, s0W2, detValW2] <;> omega
theorem yeg (s : W2) (hs : yj s) (w : W2) :
    detValW2 (mulW2 w s) = detValW2 w := by
  obtain ⟨b, a, c⟩ := w
  rcases hs with rfl | rfl <;> cases b <;> simp only [mulW2, s1W2, s0W2, detValW2] <;> omega
theorem yeh (q qInv : R) : ∀ (n : Nat) (w : W2), lenW2 w = n → ∀ (u : W2), heckeEval (invBasis q qInv w) u ≠ 0 → lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn u hu
    by_cases h0 : lenW2 w = 0
    · rw [ydi q qInv w h0, yca] at hu
      have hu' : u = invW2 w := by
        by_cases h : u = invW2 w
        · exact h
        · exact absurd (yby _ _ _ h) hu
      rw [hu', yq, yee]
      exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨s, hs, hd⟩ := yo w h0
      rw [yed q qInv w s hs hd] at hu
      have hex := ydt s hs u
      by_cases h1 : heckeEval (invBasis q qInv (mulW2 s w)) u = 0
      · by_cases h2 : heckeEval (invBasis q qInv (mulW2 s w)) (mulW2 u s) = 0
        · exfalso
          apply hu
          unfold ydr
          rw [h1, h2]
          by_cases hl : lenW2 (mulW2 u s) < lenW2 u
          · rw [if_pos hl]
            simp only [mul_zero, add_zero]
          · rw [if_neg hl]
            simp only [mul_zero, add_zero]
        · obtain ⟨l1, d1⟩ := ih _ (by omega) (mulW2 s w) rfl (mulW2 u s) h2
          rw [yeg s hs, yef s hs] at d1
          exact ⟨by omega, d1⟩
      · obtain ⟨l1, d1⟩ := ih _ (by omega) (mulW2 s w) rfl u h1
        rw [yef s hs] at d1
        exact ⟨by omega, d1⟩
theorem yei (s : W2) (hs : yj s) : invW2 s = s := by
  rcases hs with rfl | rfl <;> decide
theorem yej (q qInv : R) : ∀ (n : Nat) (w : W2), lenW2 w = n →
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro w hn
    by_cases h0 : lenW2 w = 0
    · rw [ydi q qInv w h0, yca, ybx, h0, pow_zero]
    · obtain ⟨s, hs, hd⟩ := yo w h0
      have hex := ybr s hs w
      have hws : mulW2 (invW2 w) s = invW2 (mulW2 s w) := by
        rw [yck, yei s hs]
      have hl : lenW2 (mulW2 (invW2 w) s) < lenW2 (invW2 w) := by
        rw [hws, yq, yq]; exact hd
      have hz : heckeEval (invBasis q qInv (mulW2 s w)) (invW2 w) = 0 := by
        by_cases hz : heckeEval (invBasis q qInv (mulW2 s w)) (invW2 w) = 0
        · exact hz
        · obtain ⟨l1, _⟩ := yeh q qInv _ (mulW2 s w) rfl (invW2 w) hz
          rw [yq] at l1
          omega
      rw [yed q qInv w s hs hd]
      unfold ydr
      rw [if_pos hl, hz, hws, ih _ (by omega) (mulW2 s w) rfl]
      simp only [mul_zero, zero_add, add_zero]
      rw [show lenW2 w = lenW2 (mulW2 s w) + 1 by omega, pow_succ, mul_comm]
theorem yek {X X' Y : (W2 → R) → (W2 → R)} (h1 : ∀ g, X (X' g) = g)
    (h2 : ∀ g, X' (X g) = g) (hc : ∀ g, X (Y g) = Y (X g)) : ∀ g, X' (Y g) = Y (X' g) := by
  intro g
  calc X' (Y g) = X' (Y (X (X' g))) := by rw [h1]
    _ = X' (X (Y (X' g))) := by rw [hc]
    _ = Y (X' g) := h2 _
theorem yel (a1 b1 a2 b2 : Int) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    lenW2 (mulW2 (piW2 a1 b1) (piW2 a2 b2)) = lenW2 (piW2 a1 b1) + lenW2 (piW2 a2 b2) := by
  simp only [mulW2, piW2, lenW2]
  omega
theorem yem (a1 b1 a2 b2 : Int) :
    mulW2 (piW2 a1 b1) (piW2 a2 b2) = piW2 (a1 + a2) (b1 + b2) := rfl
theorem yen (q : R) (a1 b1 a2 b2 : Int) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (g : W2 → R) :
    ybd q (piW2 a1 b1) (ybd q (piW2 a2 b2) g) = ybd q (piW2 (a1 + a2) (b1 + b2)) g := by
  funext u
  rw [ycv q _ _ rfl _ g u (yel a1 b1 a2 b2 h1 h2), yem]
theorem yeo (q : R) (a1 b1 a2 b2 : Int) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (g : W2 → R) :
    ybd q (piW2 a1 b1) (ybd q (piW2 a2 b2) g) = ybd q (piW2 a2 b2) (ybd q (piW2 a1 b1) g) := by
  rw [yen q a1 b1 a2 b2 h1 h2, yen q a2 b2 a1 b1 h2 h1, Int.add_comm a1 a2, Int.add_comm b1 b2]
theorem yep (q qInv : R) (hq : q * qInv = 1) (w : W2) (g : W2 → R) :
    ybd q w (ycc q (invBasis q qInv w) g) = g :=
  funext (fun u => (ydp q qInv hq _ w rfl g u).1)
theorem yeq (q qInv : R) (hq : q * qInv = 1) (w : W2) (g : W2 → R) :
    ycc q (invBasis q qInv w) (ybd q w g) = g :=
  funext (fun u => (ydp q qInv hq _ w rfl g u).2)
theorem yer (q qInv : R) (w μ : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv μ)) =
      ybd q w (ycc q (invBasis q qInv μ) (ybw yb 1)) := by
  funext u
  rw [yda, ydc, one_mul]
  rw [show heckeEval (invBasis q qInv μ) = ycc q (invBasis q qInv μ) (ybw yb 1)
    from funext (ycz q _)]
theorem yes {A C B D B' D' : (W2 → R) → (W2 → R)} (hB1 : ∀ g, B (B' g) = g)
    (hD1 : ∀ g, D (D' g) = g) (hD2 : ∀ g, D' (D g) = g) (hBD : ∀ g, B (D g) = D (B g))
    (hAD : ∀ g, A (D g) = C (B g)) (g : W2 → R) : A (B' g) = C (D' g) := by
  calc A (B' g) = A (D (D' (B' g))) := by rw [hD1]
    _ = C (B (D' (B' g))) := hAD _
    _ = C (D' (B (B' g))) := by rw [← yek hD1 hD2 (fun g => (hBD g).symm)]
    _ = C (D' g) := by rw [hB1]
theorem yet {A1 A2 A12 B D E B' D' E' : (W2 → R) → (W2 → R)} (hB1 : ∀ g, B (B' g) = g)
    (hB2 : ∀ g, B' (B g) = g) (hD1 : ∀ g, D (D' g) = g) (hD2 : ∀ g, D' (D g) = g)
    (hE2 : ∀ g, E' (E g) = g) (hE : ∀ g, B (D g) = E g) (hBD : ∀ g, B (D g) = D (B g))
    (hBA : ∀ g, B (A2 g) = A2 (B g)) (hA : ∀ g, A1 (A2 g) = A12 g) (g : W2 → R) :
    A1 (B' (A2 (D' g))) = A12 (E' g) := by
  have hE' : ∀ g, E' g = D' (B' g) := by
    intro g
    calc E' g = E' (B (D (D' (B' g)))) := by rw [hD1, hB1]
      _ = D' (B' g) := by rw [hE, hE2]
  have hB'D' : ∀ g, B' (D' g) = D' (B' g) :=
    yek hB1 hB2 (fun g => (yek hD1 hD2 (fun g => (hBD g).symm) g).symm)
  rw [hE', ← hA, yek hB1 hB2 hBA, hB'D']
theorem yeu (q qInv : R) (hq : q * qInv = 1) (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2)
    (h5 : a1 - c1 = a2 - c2) (h6 : b1 - d1 = b2 - d2) :
    heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) =
      heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) := by
  rw [yer, yer]
  refine yes (yep q qInv hq _) (yep q qInv hq _) (yeq q qInv hq _)
    (yeo q c1 d1 c2 d2 h2 h4) (fun g => ?_) _
  rw [yen q a1 b1 c2 d2 h1 h4, yen q a2 b2 c1 d1 h3 h2, show a1 + c2 = a2 + c1 by omega, show b1 + d2 = b2 + d1 by omega]
theorem yev (q qInv : R) (hq : q * qInv = 1) (a1 b1 c1 d1 a2 b2 c2 d2 : Int)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2) :
    heckeEval (heckeMul q (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
      (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
    heckeEval (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
      (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
  rw [yer q qInv (piW2 (a1 + a2) (b1 + b2))]
  funext u
  rw [yda, ycp, ydc, one_mul, yer]
  exact congrFun (yet (yep q qInv hq _) (yeq q qInv hq _) (yep q qInv hq _)
    (yeq q qInv hq _) (yeq q qInv hq _) (yen q c1 d1 c2 d2 h2 h4)
    (yeo q c1 d1 c2 d2 h2 h4) (yeo q c1 d1 a2 b2 h2 h3)
    (yen q a1 b1 a2 b2 h1 h3) _) u
theorem yew (q qInv : R) (hq : q * qInv = 1) : qInv * (q - 1) = 1 - qInv := by
  rw [mul_sub, mul_comm qInv q, hq, mul_one]
theorem yex (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (invBasis q qInv (piW2 1 0)) =
      heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
  have hd : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
  have hom : mulW2 s1W2 (piW2 1 0) = omW2 := by decide
  have h0 : lenW2 omW2 = 0 := by decide
  have hi : invW2 omW2 = omInvW2 := by decide
  have h0' : lenW2 omInvW2 = 0 := by decide
  funext u
  rw [ydj q qInv _ s1W2 (Or.inl rfl) hd, hom, ydi q qInv omW2 h0, hi, yda, ydc, one_mul, ybe q omInvW2 _ h0', ybz, yca]
  rw [show heckeEval [(s1W2, qInv), (piW2 0 0, -(qInv * (q - 1)))] =
      fun v => ybw s1W2 qInv v + ybw (piW2 0 0) (-(qInv * (q - 1))) v
      from funext (fun v => by rw [ybz, yca])]
  show ybc omInvW2 (ybw s1W2 qInv) u + ybc omInvW2 (ybw (piW2 0 0) (-(qInv * (q - 1)))) u = _
  rw [ycq, ycq, yew q qInv hq]
  rfl
theorem yey (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
      heckeEval [(piW2 0 0, 1)] := by
  have h := (ydq q qInv hq (piW2 1 0)).1
  funext u
  have hu := congrFun h u
  rw [yda, ydc, one_mul] at hu ⊢
  rw [← yex q qInv hq]
  exact hu
theorem yez (q qInv : R) (hq : q * qInv = 1) (c : R) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 =
      1 - qInv := by
  have hd : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
  have h0 : lenW2 (mulW2 s1W2 (piW2 1 0)) = 0 := by decide
  have hss : lenW2 (mulW2 s1W2 s1W2) < lenW2 s1W2 := by decide
  rw [yda, ydc, one_mul, ybf q _ s1W2 _ (Or.inl rfl) hd]
  unfold ybb
  rw [if_pos hss, ybe q _ _ h0]
  show (q - 1) * heckeEval [(piW2 (-1) 0, qInv), (s1W2, -c)]
      (mulW2 (invW2 (mulW2 s1W2 (piW2 1 0))) s1W2) +
    heckeEval [(piW2 (-1) 0, qInv), (s1W2, -c)]
      (mulW2 (invW2 (mulW2 s1W2 (piW2 1 0))) (mulW2 s1W2 s1W2)) = 1 - qInv
  rw [show mulW2 (invW2 (mulW2 s1W2 (piW2 1 0))) s1W2 = piW2 (-1) 0 by decide, show mulW2 (invW2 (mulW2 s1W2 (piW2 1 0))) (mulW2 s1W2 s1W2) = omInvW2 by decide, ybz, yca, ybz, yca, ybx, yby _ _ _ (by decide : piW2 (-1) 0 ≠ s1W2), yby _ _ _ (by decide : omInvW2 ≠ piW2 (-1) 0), yby _ _ _ (by decide : omInvW2 ≠ s1W2), add_zero, add_zero, mul_comm, yew q qInv hq, add_zero]
theorem yfa (q qInv : R) (hq : q * qInv = 1) (hq1 : q ≠ 1) (c : R) :
    heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) ≠
      heckeEval [(piW2 0 0, 1)] := by
  intro h
  have h1 := congrFun h s1W2
  rw [yez q qInv hq c, yca, yby _ _ _ (by decide : s1W2 ≠ piW2 0 0)] at h1
  have h2 : qInv = 1 := by
    have h' : 1 - qInv + qInv = 0 + qInv := by rw [h1]
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h'
    exact h'.symm
  apply hq1
  rw [h2, mul_one] at hq
  exact hq
theorem yfb : ∀ (n : Nat) (f g : Fin n → Int), (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, List.sum_cons, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega
theorem yfc : ∀ (n : Nat) (lam mu : Fin n → Int), domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu := by
  intro n
  induction n with
  | zero => intro lam mu; rfl
  | succ n ih =>
    intro lam mu
    show domLenSum n (fun i => lam i.succ + mu i.succ) +
        (List.ofFn (fun i : Fin n => (lam 0 + mu 0) - (lam i.succ + mu i.succ))).sum =
      (domLenSum n (fun i => lam i.succ) + (List.ofFn (fun i : Fin n => lam 0 - lam i.succ)).sum) +
      (domLenSum n (fun i => mu i.succ) + (List.ofFn (fun i : Fin n => mu 0 - mu i.succ)).sum)
    rw [ih (fun i => lam i.succ) (fun i => mu i.succ)]
    rw [show (fun i : Fin n => (lam 0 + mu 0) - (lam i.succ + mu i.succ)) =
        fun i => (lam 0 - lam i.succ) + (mu 0 - mu i.succ) from funext (fun i => by omega), yfb]
    omega
theorem yfd (f : Nat → A) : ∀ (l : List Nat) (a : A), l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  intro l
  induction l with
  | nil => intro a; exact (mul_one a).symm
  | cons i t ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, ih, ih (1 * f i), one_mul, mul_assoc]
theorem yfe (a b : A) : a + b - a = b := by
  rw [sub_eq_add_neg, add_comm a b, add_assoc, add_neg_cancel, add_zero]
theorem yff (q qInv : A) (gen : Nat → A) (hq : ∀ x : A, q * x = x * q)
    (hqi : ∀ x : A, qInv * x = x * qInv) (hqq : q * qInv = 1)
    (hg : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q) (i : Nat) :
    gen i * (qInv * (gen i - (q - 1))) = 1 ∧ qInv * (gen i - (q - 1)) * gen i = 1 := by
  have hq1 : ∀ x : A, (q - 1) * x = x * (q - 1) := by
    intro x
    rw [sub_mul, mul_sub, hq x, one_mul, mul_one]
  have hqq' : qInv * q = 1 := by rw [hqi q, hqq]
  constructor
  · rw [← mul_assoc, ← hqi (gen i), mul_assoc, mul_sub, hg i, ← hq1 (gen i), yfe, hqq']
  · rw [mul_assoc, sub_mul, hg i, yfe, hqq']
theorem yfg (q qInv : A) (gen : Nat → A) (hq : ∀ x : A, q * x = x * q)
    (hqi : ∀ x : A, qInv * x = x * qInv) (hqq : q * qInv = 1)
    (hg : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q) : ∀ (l : List Nat), l.foldl (fun acc i => acc * gen i) 1 *
      l.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 = 1 ∧
    l.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 *
      l.foldl (fun acc i => acc * gen i) 1 = 1 := by
  intro l
  induction l with
  | nil => exact ⟨mul_one 1, mul_one 1⟩
  | cons i t ih =>
    obtain ⟨h1, h2⟩ := yff q qInv gen hq hqi hqq hg i
    rw [List.foldl_cons, yfd, one_mul, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · rw [mul_assoc, ← mul_assoc (List.foldl _ 1 t), ih.1, one_mul, h1]
    · rw [mul_assoc, ← mul_assoc _ (gen i), h2, one_mul, ih.2]
theorem yfh (a b : A) (hab : a * b = 1) : ∀ m : Nat, a ^ m * b ^ m = 1 := by
  intro m
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one]
  | succ m ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc a, hab, one_mul, ih]
theorem yfi (q qInv : A) (gen : Nat → A) (om omInv : A) (hq : ∀ x : A, q * x = x * q)
    (hqi : ∀ x : A, qInv * x = x * qInv) (hqq : q * qInv = 1) (ho1 : om * omInv = 1)
    (ho2 : omInv * om = 1) (hg : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q)
    (word : List Nat) (k : Int) :
    heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
    heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1 := by
  obtain ⟨hPQ, hQP⟩ := yfg q qInv gen hq hqi hqq hg word
  cases k with
  | ofNat m =>
    simp only [heckeWordProd, heckeWordInv]
    rw [yfd _ word.reverse (omInv ^ m)]
    constructor
    · rw [mul_assoc, ← mul_assoc (om ^ m), yfh om omInv ho1 m, one_mul, hPQ]
    · rw [mul_assoc, ← mul_assoc _ _ (om ^ m), hQP, one_mul, yfh omInv om ho2 m]
  | negSucc m =>
    simp only [heckeWordProd, heckeWordInv]
    rw [yfd _ word.reverse (om ^ (m + 1))]
    constructor
    · rw [mul_assoc, ← mul_assoc (omInv ^ (m + 1)), yfh omInv om ho2, one_mul, hPQ]
    · rw [mul_assoc, ← mul_assoc _ _ (omInv ^ (m + 1)), hQP, one_mul, yfh om omInv ho1]
end OMA.S_mo_425757.Proof
open OMA.S_mo_425757 OMA.S_mo_425757.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_425757.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ q
    refine ⟨ydg q s1W2 (Or.inl rfl), ydg q s0W2 (Or.inr rfl),
      ydh q s1W2 s0W2 (by decide) (by decide) (by decide),
      ydh q s0W2 s1W2 (by decide) (by decide) (by decide), ?_⟩
    intro w1 w2 h
    exact ydf q w1 w2 h
  · intro R _ q qInv hq
    refine ⟨fun w => ydq q qInv hq w, fun w u hu => yeh q qInv _ w rfl u hu,
      fun w => yej q qInv _ w rfl⟩
  · intro R _ q qInv hq
    refine ⟨?_, fun a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 h5 h6 =>
      yeu q qInv hq a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 h5 h6,
      fun a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 =>
      yev q qInv hq a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4⟩
    intro a1 b1 a2 b2 h1 h2
    rw [ydf q _ _ (yel a1 b1 a2 b2 h1 h2), yem]
  · intro R _ q qInv hq
    exact ⟨yex q qInv hq, yey q qInv hq, yez q qInv hq,
      fun hq1 c => yfa q qInv hq hq1 c⟩
  · refine ⟨yfc, ?_⟩
    intro A _ q qInv gen om omInv hq hqi hqq ho1 ho2 hg word k
    exact yfi q qInv gen om omInv hq hqi hqq ho1 ho2 hg word k
