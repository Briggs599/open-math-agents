import OMAStatements.S_mo_480783
import Mathlib

namespace OMA.S_mo_480783

universe uD vD

theorem d_ofFn_eq {α : Type*} {a b : ℕ} (h : a = b) (f : Fin a → α) (g : Fin b → α)
    (hfg : ∀ k (h1 : k < a) (h2 : k < b), f ⟨k, h1⟩ = g ⟨k, h2⟩) :
    List.ofFn f = List.ofFn g := by
  subst h
  congr 1
  funext k
  exact hfg k.1 k.2 k.2

/-! ### A non-determined game on `Bool` (Bernstein-style diagonalization) -/

/-- The play where Player 1 follows `σ` and Player 2 plays `b`. -/
def d_pl1 (σ : List Bool → Bool) (b : ℕ → Bool) (m : ℕ) : Bool :=
  if m % 2 = 0 then σ (List.ofFn (fun k : Fin (m / 2) => b k)) else b (m / 2)

/-- The play where Player 2 follows `τ` and Player 1 plays `a`. -/
def d_pl2 (τ : List Bool → Bool) (a : ℕ → Bool) (m : ℕ) : Bool :=
  if m % 2 = 0 then a (m / 2) else τ (List.ofFn (fun k : Fin (m / 2 + 1) => a k))

theorem d_pl1_cons (σ : List Bool → Bool) (b : ℕ → Bool) : P1Consistent σ (d_pl1 σ b) := by
  intro n
  rw [d_pl1, if_pos (show 2 * n % 2 = 0 by omega)]
  congr 1
  refine d_ofFn_eq (by omega) _ _ (fun k h1 h2 => ?_)
  show b k = d_pl1 σ b (2 * k + 1)
  rw [d_pl1, if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega), show (2 * k + 1) / 2 = k by omega]

theorem d_pl2_cons (τ : List Bool → Bool) (a : ℕ → Bool) : P2Consistent τ (d_pl2 τ a) := by
  intro n
  rw [d_pl2, if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega)]
  congr 1
  refine d_ofFn_eq (by omega) _ _ (fun k h1 h2 => ?_)
  show a k = d_pl2 τ a (2 * k)
  rw [d_pl2, if_pos (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega]

theorem d_pl1_inj (σ : List Bool → Bool) : Function.Injective (d_pl1 σ) := by
  intro b b' h
  funext n
  have h1 := congrFun h (2 * n + 1)
  have hc : ¬ (2 * n + 1) % 2 = 0 := by omega
  rw [d_pl1, d_pl1, if_neg hc, if_neg hc, show (2 * n + 1) / 2 = n by omega] at h1
  exact h1

theorem d_pl2_inj (τ : List Bool → Bool) : Function.Injective (d_pl2 τ) := by
  intro a a' h
  funext n
  have h1 := congrFun h (2 * n)
  have hc : 2 * n % 2 = 0 := by omega
  rw [d_pl2, d_pl2, if_pos hc, if_pos hc, show 2 * n / 2 = n by omega] at h1
  exact h1

/-- Encoding of a strategy as a binary sequence. -/
def d_enc (σ : List Bool → Bool) (n : ℕ) : Bool :=
  match Encodable.decode (α := List Bool) n with
  | some l => σ l
  | none => false

theorem d_enc_inj : Function.Injective d_enc := by
  intro σ σ' h
  funext l
  have h1 := congrFun h (Encodable.encode l)
  simp only [d_enc, Encodable.encodek] at h1
  exact h1

def d_encS (z : (List Bool → Bool) ⊕ (List Bool → Bool)) (n : ℕ) : Bool :=
  match z with
  | Sum.inl σ => if n = 0 then false else d_enc σ (n - 1)
  | Sum.inr τ => if n = 0 then true else d_enc τ (n - 1)

theorem d_encS_inj : Function.Injective d_encS := by
  have key : ∀ (σ τ : List Bool → Bool) (f g : (List Bool → Bool) → (List Bool → Bool) ⊕ (List Bool → Bool)) (c : Bool),
      (fun n : ℕ => if n = 0 then c else d_enc σ (n - 1)) =
        (fun n : ℕ => if n = 0 then c else d_enc τ (n - 1)) → σ = τ := by
    intro σ τ _ _ c h
    apply d_enc_inj
    funext n
    have h1 := congrFun h (n + 1)
    simpa using h1
  intro z z' h
  cases z with
  | inl σ =>
    cases z' with
    | inl σ' => exact congrArg Sum.inl (key σ σ' Sum.inl Sum.inl false h)
    | inr τ' =>
      have h1 := congrFun h 0
      simp [d_encS] at h1
  | inr τ =>
    cases z' with
    | inl σ' =>
      have h1 := congrFun h 0
      simp [d_encS] at h1
    | inr τ' => exact congrArg Sum.inr (key τ τ' Sum.inr Sum.inr true h)

theorem d_bernstein : ∃ W : (ℕ → Bool) → Prop,
    (∀ s : P1Strategy Bool, ∃ p, P1Consistent s p ∧ ¬ W p) ∧
    (∀ t : P2Strategy Bool, ∃ p, P2Consistent t p ∧ W p) := by
  classical
  let play : (List Bool → Bool) ⊕ (List Bool → Bool) → (ℕ → Bool) → (ℕ → Bool) :=
    fun z => Sum.elim d_pl1 d_pl2 z
  have hinj : ∀ z, Function.Injective (play z) := by
    intro z
    cases z with
    | inl σ => exact d_pl1_inj σ
    | inr τ => exact d_pl2_inj τ
  have hcard : Cardinal.mk ((List Bool → Bool) ⊕ (List Bool → Bool)) ≤ Cardinal.mk (ℕ → Bool) :=
    Cardinal.mk_le_of_injective d_encS_inj
  have fresh : ∀ (z : (List Bool → Bool) ⊕ (List Bool → Bool)) (S : Set (ℕ → Bool)),
      Cardinal.mk S < Cardinal.mk ((List Bool → Bool) ⊕ (List Bool → Bool)) →
        ∃ b, play z b ∉ S := by
    intro z S hS
    by_contra hcon
    push_neg at hcon
    have h1 : Cardinal.mk (ℕ → Bool) ≤ Cardinal.mk S :=
      Cardinal.mk_le_of_injective (f := fun b => (⟨play z b, hcon b⟩ : S))
        (fun b b' h => hinj z (congrArg Subtype.val h))
    exact absurd (lt_of_le_of_lt h1 hS) (not_lt.2 hcard)
  obtain ⟨e⟩ : Nonempty ((Cardinal.mk ((List Bool → Bool) ⊕ (List Bool → Bool))).ord.ToType ≃
      ((List Bool → Bool) ⊕ (List Bool → Bool))) :=
    Cardinal.eq.1 (Cardinal.mk_ord_toType _)
  let F : ∀ i : (Cardinal.mk ((List Bool → Bool) ⊕ (List Bool → Bool))).ord.ToType,
      (∀ j, j < i → (ℕ → Bool)) → (ℕ → Bool) := fun i IH =>
    play (e i) (Classical.choose (fresh (e i) (Set.range (fun j : Set.Iio i => IH j.1 j.2))
      (lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i))))
  let r := WellFounded.fix (C := fun _ => ℕ → Bool) wellFounded_lt F
  have hspec : ∀ i, (∃ b, r i = play (e i) b) ∧ ∀ j < i, r j ≠ r i := by
    intro i
    have hri : r i = play (e i) (Classical.choose (fresh (e i)
        (Set.range (fun j : Set.Iio i => r j.1))
        (lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)))) :=
      WellFounded.fix_eq (C := fun _ => ℕ → Bool) wellFounded_lt F i
    have key := Classical.choose_spec (fresh (e i) (Set.range (fun j : Set.Iio i => r j.1))
      (lt_of_le_of_lt Cardinal.mk_range_le (Cardinal.mk_Iio_toType_ord_lt i)))
    refine ⟨⟨_, hri⟩, fun j hj heq => key ?_⟩
    rw [← hri, ← heq]
    exact ⟨⟨j, hj⟩, rfl⟩
  have rinj : ∀ i j, r i = r j → i = j := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd h ((hspec j).2 i hij)
    · exact hij
    · exact absurd h.symm ((hspec i).2 j hij)
  refine ⟨fun p => ∃ i τ, e i = Sum.inr τ ∧ r i = p, ?_, ?_⟩
  · intro s
    obtain ⟨b, hb⟩ := (hspec (e.symm (Sum.inl s))).1
    have he : e (e.symm (Sum.inl s)) = Sum.inl s := e.apply_symm_apply _
    refine ⟨r (e.symm (Sum.inl s)), ?_, ?_⟩
    · rw [hb, he]
      exact d_pl1_cons s b
    · rintro ⟨j, τ, hj, hrj⟩
      have hji := rinj _ _ hrj
      rw [hji, he] at hj
      exact Sum.inl_ne_inr hj
  · intro t
    obtain ⟨b, hb⟩ := (hspec (e.symm (Sum.inr t))).1
    have he : e (e.symm (Sum.inr t)) = Sum.inr t := e.apply_symm_apply _
    refine ⟨r (e.symm (Sum.inr t)), ?_, ⟨_, t, he, rfl⟩⟩
    rw [hb, he]
    exact d_pl2_cons t b

/-! ### Transfer to any move type with two distinct moves -/

theorem d_nondet {Y : Type uD} (y0 y1 : Y) (hy : y0 ≠ y1) : ∃ W : (ℕ → Y) → Prop,
    (∀ s : P1Strategy Y, ∃ p, P1Consistent s p ∧ ¬ W p) ∧
    (∀ t : P2Strategy Y, ∃ p, P2Consistent t p ∧ W p) := by
  classical
  obtain ⟨W, h1, h2⟩ := d_bernstein
  let L : Bool → Y := fun b => if b then y1 else y0
  let π : Y → Bool := fun y => decide (y = y1)
  have hπL : ∀ b, π (L b) = b := by
    intro b
    cases b
    · show decide (y0 = y1) = false
      simp [hy]
    · show decide (y1 = y1) = true
      simp
  refine ⟨fun p => W (fun n => π (p n)), ?_, ?_⟩
  · intro s
    obtain ⟨q, hq, hqW⟩ := h1 (fun bs => π (s (bs.map L)))
    let p : ℕ → Y := fun m =>
      if m % 2 = 0 then s (List.ofFn (fun k : Fin (m / 2) => L (q (2 * k + 1)))) else L (q m)
    have hp_odd : ∀ n, p (2 * n + 1) = L (q (2 * n + 1)) := by
      intro n
      show (if (2 * n + 1) % 2 = 0 then _ else _) = _
      rw [if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega)]
    have hp_even : ∀ n, p (2 * n) = s (List.ofFn (fun k : Fin n => L (q (2 * k + 1)))) := by
      intro n
      show (if (2 * n) % 2 = 0 then s (List.ofFn (fun k : Fin (2 * n / 2) => L (q (2 * k + 1))))
        else _) = _
      rw [if_pos (show 2 * n % 2 = 0 by omega)]
      congr 1
      exact d_ofFn_eq (by omega) _ _ (fun k h1 h2 => rfl)
    have hcons : P1Consistent s p := by
      intro n
      rw [hp_even]
      congr 1
      congr 1
      funext k
      rw [hp_odd]
    have hπp : (fun n => π (p n)) = q := by
      funext m
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · rw [hp_even, hq n]
        show π (s (List.ofFn fun k : Fin n => L (q (2 * k + 1)))) =
          π (s ((List.ofFn fun k : Fin n => q (2 * k + 1)).map L))
        rw [List.map_ofFn]
        try rfl
      · rw [hp_odd, hπL]
    refine ⟨p, hcons, ?_⟩
    show ¬ W (fun n => π (p n))
    rw [hπp]
    exact hqW
  · intro t
    obtain ⟨q, hq, hqW⟩ := h2 (fun bs => π (t (bs.map L)))
    let p : ℕ → Y := fun m =>
      if m % 2 = 0 then L (q m) else t (List.ofFn (fun k : Fin (m / 2 + 1) => L (q (2 * k))))
    have hp_even : ∀ n, p (2 * n) = L (q (2 * n)) := by
      intro n
      show (if (2 * n) % 2 = 0 then _ else _) = _
      rw [if_pos (show 2 * n % 2 = 0 by omega)]
    have hp_odd : ∀ n, p (2 * n + 1) = t (List.ofFn (fun k : Fin (n + 1) => L (q (2 * k)))) := by
      intro n
      show (if (2 * n + 1) % 2 = 0 then _
        else t (List.ofFn (fun k : Fin ((2 * n + 1) / 2 + 1) => L (q (2 * k))))) = _
      rw [if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega)]
      congr 1
      exact d_ofFn_eq (by omega) _ _ (fun k h1 h2 => rfl)
    have hcons : P2Consistent t p := by
      intro n
      rw [hp_odd]
      congr 1
      congr 1
      funext k
      rw [hp_even]
    have hπp : (fun n => π (p n)) = q := by
      funext m
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · rw [hp_even, hπL]
      · rw [hp_odd, hq n]
        show π (t (List.ofFn fun k : Fin (n + 1) => L (q (2 * k)))) =
          π (t ((List.ofFn fun k : Fin (n + 1) => q (2 * k)).map L))
        rw [List.map_ofFn]
        try rfl
    refine ⟨p, hcons, ?_⟩
    show W (fun n => π (p n))
    rw [hπp]
    exact hqW

/-! ### From weak quasistrategies to strategies -/

noncomputable def d_M1 {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux)
    (h : List (Aux × X × X)) : X :=
  σ.move h (Classical.choose (σ.ask_nonempty h))

noncomputable def d_G1 {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux)
    (h : List (Aux × X × X)) (yv : X) : List (Aux × X × X) :=
  h ++ [(Classical.choose (σ.ask_nonempty h), d_M1 σ h, yv)]

noncomputable def d_H1 {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux)
    (y : ℕ → X) : ℕ → List (Aux × X × X)
  | 0 => []
  | k + 1 => d_G1 σ (d_H1 σ y k) (y k)

theorem d_H1_congr {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux)
    {y y' : ℕ → X} : ∀ n, (∀ k < n, y k = y' k) → d_H1 σ y n = d_H1 σ y' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih (fun k hk => h k (by omega))
    show d_G1 σ (d_H1 σ y n) (y n) = d_G1 σ (d_H1 σ y' n) (y' n)
    rw [ih', h n (by omega)]

noncomputable def d_s1 {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux) (d : X) :
    P1Strategy X := fun ys =>
  d_M1 σ (d_H1 σ (fun k => ys.getD k d) ys.length)

theorem d_p1Hist_succ {X : Type uD} {Aux : Type vD} (r : ℕ → Aux) (p : ℕ → X) (n : ℕ) :
    p1Hist r p (n + 1) = p1Hist r p n ++ [(r n, p (2 * n), p (2 * n + 1))] := by
  unfold p1Hist
  rw [List.ofFn_succ_last]
  all_goals rfl

theorem d_p2Hist_succ {X : Type uD} {Aux : Type vD} (r : ℕ → Aux) (p : ℕ → X) (n : ℕ) :
    p2Hist r p (n + 1) = p2Hist r p n ++ [(p (2 * n), r n, p (2 * n + 1))] := by
  unfold p2Hist
  rw [List.ofFn_succ_last]
  all_goals rfl

theorem d_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (k : ℕ) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hk]
  all_goals rfl

theorem d_s1_spec {X : Type uD} {Aux : Type vD} (σ : P1WeakQuasistrategy X Aux) (d : X)
    (p : ℕ → X) (hp : P1Consistent (d_s1 σ d) p) : P1WQConsistent σ p := by
  have hmove : ∀ n, p (2 * n) = d_M1 σ (d_H1 σ (fun k => p (2 * k + 1)) n) := by
    intro n
    rw [hp n]
    have hlen : (List.ofFn (fun k : Fin n => p (2 * ↑k + 1))).length = n := by simp
    have hag : d_H1 σ (fun k => (List.ofFn (fun k : Fin n => p (2 * ↑k + 1))).getD k d) n =
        d_H1 σ (fun k => p (2 * k + 1)) n := by
      apply d_H1_congr
      intro k hk
      simp [hk]
    show d_M1 σ (d_H1 σ (fun k => (List.ofFn (fun k : Fin n => p (2 * ↑k + 1))).getD k d)
      (List.ofFn (fun k : Fin n => p (2 * ↑k + 1))).length) = _
    rw [hlen, hag]
  have hhist : ∀ n, p1Hist (fun k => Classical.choose (σ.ask_nonempty
      (d_H1 σ (fun k => p (2 * k + 1)) k))) p n = d_H1 σ (fun k => p (2 * k + 1)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [d_p1Hist_succ, ih, hmove n]
      all_goals rfl
  refine ⟨fun k => Classical.choose (σ.ask_nonempty (d_H1 σ (fun k => p (2 * k + 1)) k)),
    fun n => ⟨?_, ?_⟩⟩
  · rw [hhist n]
    exact Classical.choose_spec (σ.ask_nonempty _)
  · rw [hhist n]
    exact hmove n

noncomputable def d_M2 {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux)
    (h : List (X × Aux × X)) (xv : X) : X :=
  τ.move h xv (Classical.choose (τ.ask_nonempty h xv))

noncomputable def d_G2 {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux)
    (h : List (X × Aux × X)) (xv : X) : List (X × Aux × X) :=
  h ++ [(xv, Classical.choose (τ.ask_nonempty h xv), d_M2 τ h xv)]

noncomputable def d_H2 {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux)
    (x : ℕ → X) : ℕ → List (X × Aux × X)
  | 0 => []
  | k + 1 => d_G2 τ (d_H2 τ x k) (x k)

theorem d_H2_congr {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux)
    {x x' : ℕ → X} : ∀ n, (∀ k < n, x k = x' k) → d_H2 τ x n = d_H2 τ x' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih (fun k hk => h k (by omega))
    show d_G2 τ (d_H2 τ x n) (x n) = d_G2 τ (d_H2 τ x' n) (x' n)
    rw [ih', h n (by omega)]

noncomputable def d_t2 {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux) (d : X) :
    P2Strategy X := fun xs =>
  d_M2 τ (d_H2 τ (fun k => xs.getD k d) (xs.length - 1)) (xs.getD (xs.length - 1) d)

theorem d_t2_spec {X : Type uD} {Aux : Type vD} (τ : P2WeakQuasistrategy X Aux) (d : X)
    (p : ℕ → X) (hp : P2Consistent (d_t2 τ d) p) : P2WQConsistent τ p := by
  have hmove : ∀ n, p (2 * n + 1) = d_M2 τ (d_H2 τ (fun k => p (2 * k)) n) (p (2 * n)) := by
    intro n
    rw [hp n]
    have hlen : (List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).length - 1 = n := by simp
    have hag : d_H2 τ (fun k => (List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).getD k d) n =
        d_H2 τ (fun k => p (2 * k)) n := by
      apply d_H2_congr
      intro k hk
      show (List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).getD k d = p (2 * k)
      rw [d_getD_ofFn _ d k (by omega)]
    have hx : (List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).getD n d = p (2 * n) := by
      rw [d_getD_ofFn _ d n (by omega)]
    show d_M2 τ (d_H2 τ (fun k => (List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).getD k d)
      ((List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).length - 1))
      ((List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).getD
        ((List.ofFn (fun k : Fin (n + 1) => p (2 * ↑k))).length - 1) d) = _
    rw [hlen, hag, hx]
  have hhist : ∀ n, p2Hist (fun k => Classical.choose (τ.ask_nonempty
      (d_H2 τ (fun k => p (2 * k)) k) (p (2 * k)))) p n = d_H2 τ (fun k => p (2 * k)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [d_p2Hist_succ, ih, hmove n]
      all_goals rfl
  refine ⟨fun k => Classical.choose (τ.ask_nonempty (d_H2 τ (fun k => p (2 * k)) k) (p (2 * k))),
    fun n => ⟨?_, ?_⟩⟩
  · rw [hhist n]
    exact Classical.choose_spec (τ.ask_nonempty _ _)
  · rw [hhist n]
    exact hmove n

theorem d_noWQD {Y : Type uD} (y0 y1 : Y) (hy : y0 ≠ y1) : ¬ WeakQuasidetOn.{uD, vD} Y := by
  intro hW
  obtain ⟨W, h1, h2⟩ := d_nondet y0 y1 hy
  rcases hW W with ⟨Aux, σ, hσ⟩ | ⟨Aux, τ, hτ⟩
  · obtain ⟨p, hp, hnW⟩ := h1 (d_s1 σ y0)
    exact hnW (hσ p (d_s1_spec σ y0 p hp))
  · obtain ⟨p, hp, hW'⟩ := h2 (d_t2 τ y0)
    exact hτ p (d_t2_spec τ y0 p hp) hW'

/-! ### Joint play of two weak quasistrategies -/

noncomputable def d_J {X : Type uD} {A1 : Type vD} {A2 : Type vD}
    (σ : P1WeakQuasistrategy X A1) (τ : P2WeakQuasistrategy X A2) :
    ℕ → List (A1 × X × X) × List (X × A2 × X)
  | 0 => ([], [])
  | k + 1 =>
    let h1 := (d_J σ τ k).1
    let h2 := (d_J σ τ k).2
    let a := Classical.choose (σ.ask_nonempty h1)
    let x := σ.move h1 a
    let b := Classical.choose (τ.ask_nonempty h2 x)
    let y := τ.move h2 x b
    (h1 ++ [(a, x, y)], h2 ++ [(x, b, y)])

theorem d_not_both {X : Type uD} (W : (ℕ → X) → Prop) {A1 : Type vD} {A2 : Type vD}
    (σ : P1WeakQuasistrategy X A1) (τ : P2WeakQuasistrategy X A2)
    (h1 : P1WQWinning W σ) (h2 : P2WQWinning W τ) : False := by
  let a : ℕ → A1 := fun k => Classical.choose (σ.ask_nonempty (d_J σ τ k).1)
  let xk : ℕ → X := fun k => σ.move (d_J σ τ k).1 (a k)
  let b : ℕ → A2 := fun k => Classical.choose (τ.ask_nonempty (d_J σ τ k).2 (xk k))
  let yk : ℕ → X := fun k => τ.move (d_J σ τ k).2 (xk k) (b k)
  let p : ℕ → X := fun m => if m % 2 = 0 then xk (m / 2) else yk (m / 2)
  have hpe : ∀ n, p (2 * n) = xk n := by
    intro n
    show (if (2 * n) % 2 = 0 then xk (2 * n / 2) else yk (2 * n / 2)) = xk n
    rw [if_pos (show 2 * n % 2 = 0 by omega), show 2 * n / 2 = n by omega]
  have hpo : ∀ n, p (2 * n + 1) = yk n := by
    intro n
    show (if (2 * n + 1) % 2 = 0 then xk ((2 * n + 1) / 2) else yk ((2 * n + 1) / 2)) = yk n
    rw [if_neg (show ¬ (2 * n + 1) % 2 = 0 by omega), show (2 * n + 1) / 2 = n by omega]
  have hJ1 : ∀ n, p1Hist a p n = (d_J σ τ n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [d_p1Hist_succ, ih, hpe, hpo]
      all_goals rfl
  have hJ2 : ∀ n, p2Hist b p n = (d_J σ τ n).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [d_p2Hist_succ, ih, hpe, hpo]
      all_goals rfl
  have c1 : P1WQConsistent σ p := by
    refine ⟨a, fun n => ⟨?_, ?_⟩⟩
    · rw [hJ1 n]
      exact Classical.choose_spec (σ.ask_nonempty _)
    · rw [hJ1 n, hpe]
      all_goals rfl
  have c2 : P2WQConsistent τ p := by
    refine ⟨b, fun n => ⟨?_, ?_⟩⟩
    · rw [hJ2 n, hpe]
      exact Classical.choose_spec (τ.ask_nonempty _ _)
    · rw [hJ2 n, hpe, hpo]
      all_goals rfl
  exact h2 p c2 (h1 p c1)

/-! ### The union-game filter when `X` is empty -/

theorem d_U_empty {X : Type uD} (hX : ¬ Nonempty X) (S : (X → Prop) → Prop) :
    WQUltrafilter.{uD, vD} X S ↔ S (fun _ => False) := by
  have hA : ∀ A : X → Prop, A = fun _ => False := fun A => funext fun x => absurd ⟨x⟩ hX
  have hE : ∀ c : CountableEnum X, c = fun _ => none := by
    intro c
    funext n
    cases h : c n with
    | none => rfl
    | some x => exact absurd ⟨x⟩ hX
  constructor
  · rintro ⟨Aux, σ, hσ⟩
    let p0 : ℕ → CountableEnum X := fun _ => fun _ => none
    have hcons : P1Consistent (d_s1 σ (fun _ => none)) p0 := fun n => (hE _).trans (hE _).symm
    have h1 := hσ p0 (d_s1_spec σ _ p0 hcons)
    have hpu : playUnion p0 = fun _ => False := hA _
    show S (fun _ => False)
    rw [← hpu]
    exact h1
  · intro hS
    let σ0 : P1WeakQuasistrategy (CountableEnum X) PUnit.{vD + 1} :=
      { ask := fun _ _ => True
        ask_nonempty := fun _ => ⟨PUnit.unit, trivial⟩
        move := fun _ _ => fun _ => none }
    refine ⟨PUnit.{vD + 1}, σ0, fun p _ => ?_⟩
    show S (playUnion p)
    rw [hA (playUnion p)]
    exact hS

end OMA.S_mo_480783

open OMA.S_mo_480783 in
theorem OMA.solution : type_of% @OMA.S_mo_480783.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    constructor
    · intro _ I X W
      by_cases h : ∃ i : I, ∀ x : X, ¬ W i x
      · exact Or.inl h
      · push_neg at h
        exact Or.inr ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
    · intro _ I X P h
      exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
  · intro _ X W Aux₁ Aux₂ σ τ h1 h2
    exact d_not_both W σ τ h1 h2
  · intro _ hW
    exact absurd hW (d_noWQD (0 : ℕ) 1 (by decide))
  · intro X _ hW
    by_cases hX : Nonempty X
    · obtain ⟨x⟩ := hX
      exact absurd hW (d_noWQD (fun _ => none : CountableEnum X) (fun _ => some x) (by
        intro h
        exact Option.some_ne_none x (congrFun h 0).symm))
    · intro U
      have hU : ∀ S, U S ↔ S (fun _ => False) := fun S => d_U_empty hX S
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hU]
        exact fun h => h
      · rw [hU]
        trivial
      · intro S T hST hS
        rw [hU] at hS ⊢
        exact hST _ ⟨fun _ => none, fun x => absurd ⟨x⟩ hX⟩ hS
      · intro S
        rw [hU, hU]
        exact ⟨Classical.em _, fun h => h.2 h.1⟩
      · intro x
        exact absurd ⟨x⟩ hX
      · intro S hS
        rw [hU]
        intro k
        exact (hU _).1 (hS k)
      · intro S _
        rw [hU]
        intro x
        exact absurd ⟨x⟩ hX
