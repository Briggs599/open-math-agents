import OMAStatements.S_mo_510179

open OMA.S_mo_510179

namespace D262M510179

theorem d62_dual_dual (A : LLForm) : A.dual.dual = A := by
  induction A <;> simp only [LLForm.dual, *]

theorem d62_permAux {l₁ l₂ : List LLForm} (h : l₁.Perm l₂) :
    ∀ pre, LLProof (pre ++ l₁) → LLProof (pre ++ l₂) := by
  induction h with
  | nil => intro pre p; exact p
  | cons x _ ih =>
    intro pre p
    have q := ih (pre ++ [x]) (by rw [List.append_assoc]; exact p)
    rw [List.append_assoc] at q; exact q
  | swap x y l => intro pre p; exact LLProof.exch p
  | trans _ _ ih1 ih2 => intro pre p; exact ih2 pre (ih1 pre p)

theorem d62_perm {l₁ l₂ : List LLForm} (p : LLProof l₁) (h : l₁.Perm l₂) : LLProof l₂ :=
  d62_permAux h [] p

theorem d62_ex1 {A B : LLForm} {Γ : List LLForm} (p : LLProof (A :: B :: Γ)) :
    LLProof (B :: A :: Γ) := LLProof.exch (Γ₁ := []) p

theorem d62_ex2 {A B C : LLForm} {Γ : List LLForm} (p : LLProof (A :: B :: C :: Γ)) :
    LLProof (A :: C :: B :: Γ) := LLProof.exch (Γ₁ := [A]) p

theorem d62_axd (A : LLForm) : LLProof [A.dual, A] := by
  have h := LLProof.ax A.dual
  rw [d62_dual_dual] at h; exact h

theorem d62_axw (A : LLForm) : LLProof [A.dual, .whynot A] :=
  d62_ex1 (LLProof.derel (LLProof.ax A))

theorem d62_allW_iff : ∀ (L : List LLForm), AllWhynot L ↔ ∀ x ∈ L, ∃ y, x = .whynot y
  | [] => by simp [AllWhynot]
  | x :: L => by
    cases x <;>
      first
      | (show False ↔ _; simp)
      | (show AllWhynot L ↔ _; rw [d62_allW_iff L]; simp)

theorem d62_weakL (W : List LLForm) (hW : ∀ x ∈ W, ∃ y, x = .whynot y) {Δ : List LLForm}
    (p : LLProof Δ) : LLProof (W ++ Δ) := by
  induction W with
  | nil => exact p
  | cons x W ih =>
    obtain ⟨y, rfl⟩ := hW x (List.mem_cons_self ..)
    exact LLProof.wk y (ih (fun z hz => hW z (List.mem_cons_of_mem _ hz)))

theorem d62_contrL (W : List LLForm) (hW : ∀ x ∈ W, ∃ y, x = .whynot y) :
    ∀ {Δ : List LLForm}, LLProof (W ++ W ++ Δ) → LLProof (W ++ Δ) := by
  induction W with
  | nil => intro Δ p; exact p
  | cons x W ih =>
    intro Δ p
    obtain ⟨y, rfl⟩ := hW x (List.mem_cons_self ..)
    have hW' : ∀ z ∈ W, ∃ y, z = .whynot y := fun z hz => hW z (List.mem_cons_of_mem _ hz)
    have p1 : LLProof (.whynot y :: .whynot y :: (W ++ W ++ Δ)) := by
      apply d62_perm p
      simp only [List.cons_append, List.append_assoc]
      exact List.Perm.cons _ List.perm_middle
    have p3 : LLProof (W ++ W ++ (.whynot y :: Δ)) := d62_perm (LLProof.contr p1) List.perm_middle.symm
    exact d62_perm (ih hW' p3) List.perm_middle

/-! semantics -/

theorem d62_q4dd (x : Q4) : q4Dual (q4Dual x) = x := by
  obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl

theorem d62_orFF (x : Q4) : q4Or (false, false) x = x := by
  obtain ⟨a, b⟩ := x; cases a <;> cases b <;> rfl

theorem d62_or_assocp (x y z : Q4) : q4Or (q4Or x y) z = q4Or x (q4Or y z) := by
  obtain ⟨a1, a2⟩ := x; obtain ⟨b1, b2⟩ := y; obtain ⟨c1, c2⟩ := z
  revert a1 a2 b1 b2 c1 c2; decide

theorem d62_or_lc (x y z : Q4) : q4Or x (q4Or y z) = q4Or y (q4Or x z) := by
  obtain ⟨a1, a2⟩ := x; obtain ⟨b1, b2⟩ := y; obtain ⟨c1, c2⟩ := z
  revert a1 a2 b1 b2 c1 c2; decide

theorem d62_evalSeq_append (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm) :
    evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
  induction Γ with
  | nil => exact (d62_orFF _).symm
  | cons A Γ ih => simp only [List.cons_append, evalSeq, ih, d62_or_assocp]

theorem d62_eval_dual (A : LLForm) : ∀ ρ, evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
  have hf1 : ∀ (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)),
      L.foldr (fun x acc => q4Or (q4Dual (f x)) acc) (false, false) =
        q4Dual (L.foldr (fun x acc => q4And (f x) acc) (true, true)) := by
    intro f L
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [List.foldr, ih]
      generalize f x = u
      generalize L.foldr (fun x acc => q4And (f x) acc) (true, true) = v
      obtain ⟨a1, a2⟩ := u; obtain ⟨b1, b2⟩ := v; revert a1 a2 b1 b2; decide
  have hf2 : ∀ (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)),
      L.foldr (fun x acc => q4And (q4Dual (f x)) acc) (true, true) =
        q4Dual (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) := by
    intro f L
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [List.foldr, ih]
      generalize f x = u
      generalize L.foldr (fun x acc => q4Or (f x) acc) (false, false) = v
      obtain ⟨a1, a2⟩ := u; obtain ⟨b1, b2⟩ := v; revert a1 a2 b1 b2; decide
  have hor : ∀ u v : Q4, q4Or (q4Dual u) (q4Dual v) = q4Dual (q4And u v) := by
    intro u v; obtain ⟨a1, a2⟩ := u; obtain ⟨b1, b2⟩ := v; revert a1 a2 b1 b2; decide
  have hand : ∀ u v : Q4, q4And (q4Dual u) (q4Dual v) = q4Dual (q4Or u v) := by
    intro u v; obtain ⟨a1, a2⟩ := u; obtain ⟨b1, b2⟩ := v; revert a1 a2 b1 b2; decide
  have hb : ∀ u : Q4, q4Whynot (q4Dual u) = q4Dual (q4Bang u) := by
    intro u; obtain ⟨a1, a2⟩ := u; revert a1 a2; decide
  have hw : ∀ u : Q4, q4Bang (q4Dual u) = q4Dual (q4Whynot u) := by
    intro u; obtain ⟨a1, a2⟩ := u; revert a1 a2; decide
  induction A with
  | var n b => intro ρ; rfl
  | nvar n b => intro ρ; exact (d62_q4dd _).symm
  | one => intro ρ; rfl
  | bot => intro ρ; rfl
  | top => intro ρ; rfl
  | zero => intro ρ; rfl
  | tens A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hor]
  | par A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hand]
  | withF A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hor]
  | plus A B ihA ihB => intro ρ; simp only [LLForm.dual, evalLL, ihA, ihB, hand]
  | bang A ih => intro ρ; simp only [LLForm.dual, evalLL, ih, hb]
  | whynot A ih => intro ρ; simp only [LLForm.dual, evalLL, ih, hw]
  | all A ih => intro ρ; simp only [LLForm.dual, evalLL, ih]; exact hf1 _ _
  | ex A ih => intro ρ; simp only [LLForm.dual, evalLL, ih]; exact hf2 _ _

theorem d62_eval_lift (B : LLForm) : ∀ (c d : Nat) (ρ ρ' : Nat → Bool → Q4),
    (∀ n b, n < c → ρ' n b = ρ n b) → (∀ n b, c ≤ n → ρ' (n + d) b = ρ n b) →
    evalLL ρ' (llLift c d B) = evalLL ρ B := by
  have key : ∀ (c d : Nat) (ρ ρ' : Nat → Bool → Q4) (x : Bool → Q4),
      (∀ n b, n < c → ρ' n b = ρ n b) → (∀ n b, c ≤ n → ρ' (n + d) b = ρ n b) →
      (∀ n b, n < c + 1 → envCons x ρ' n b = envCons x ρ n b) ∧
      (∀ n b, c + 1 ≤ n → envCons x ρ' (n + d) b = envCons x ρ n b) := by
    intro c d ρ ρ' x h1 h2
    refine ⟨fun n b hn => ?_, fun n b hn => ?_⟩
    · cases n with
      | zero => rfl
      | succ n => exact h1 n b (by omega)
    · cases n with
      | zero => omega
      | succ n =>
        rw [show n + 1 + d = (n + d) + 1 by omega]
        exact h2 n b (by omega)
  induction B with
  | var n b =>
    intro c d ρ ρ' h1 h2
    by_cases hn : n < c
    · simp only [llLift, hn, if_true, evalLL]; exact h1 n b hn
    · simp only [llLift, hn, if_false, evalLL]; exact h2 n b (by omega)
  | nvar n b =>
    intro c d ρ ρ' h1 h2
    by_cases hn : n < c
    · simp only [llLift, hn, if_true, evalLL]; rw [h1 n b hn]
    · simp only [llLift, hn, if_false, evalLL]; rw [h2 n b (by omega)]
  | one => intros; rfl
  | bot => intros; rfl
  | top => intros; rfl
  | zero => intros; rfl
  | tens A B ihA ihB => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ihA c d ρ ρ' h1 h2, ihB c d ρ ρ' h1 h2]
  | par A B ihA ihB => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ihA c d ρ ρ' h1 h2, ihB c d ρ ρ' h1 h2]
  | withF A B ihA ihB => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ihA c d ρ ρ' h1 h2, ihB c d ρ ρ' h1 h2]
  | plus A B ihA ihB => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ihA c d ρ ρ' h1 h2, ihB c d ρ ρ' h1 h2]
  | bang A ih => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ih c d ρ ρ' h1 h2]
  | whynot A ih => intro c d ρ ρ' h1 h2; simp only [llLift, evalLL, ih c d ρ ρ' h1 h2]
  | all A ih =>
    intro c d ρ ρ' h1 h2
    have e : ∀ x, evalLL (envCons x ρ') (llLift (c + 1) d A) = evalLL (envCons x ρ) A :=
      fun x => ih (c + 1) d (envCons x ρ) (envCons x ρ') (key c d ρ ρ' x h1 h2).1 (key c d ρ ρ' x h1 h2).2
    simp only [llLift, evalLL, e]
  | ex A ih =>
    intro c d ρ ρ' h1 h2
    have e : ∀ x, evalLL (envCons x ρ') (llLift (c + 1) d A) = evalLL (envCons x ρ) A :=
      fun x => ih (c + 1) d (envCons x ρ) (envCons x ρ') (key c d ρ ρ' x h1 h2).1 (key c d ρ ρ' x h1 h2).2
    simp only [llLift, evalLL, e]

theorem d62_eval_lift01 (B : LLForm) (x : Bool → Q4) (ρ : Nat → Bool → Q4) :
    evalLL (envCons x ρ) (llLift 0 1 B) = evalLL ρ B :=
  d62_eval_lift B 0 1 ρ (envCons x ρ) (fun n _ hn => absurd hn (Nat.not_lt_zero n)) (fun _ _ _ => rfl)

theorem d62_eval_subst (A : LLForm) : ∀ (k : Nat) (P : Bool → LLForm) (ρ σ : Nat → Bool → Q4),
    (∀ n b, n < k → σ n b = ρ n b) → (∀ b, σ k b = evalLL ρ (P b)) →
    (∀ n b, k < n → σ n b = ρ (n - 1) b) →
    evalLL ρ (llSubst k P A) = evalLL σ A := by
  have key : ∀ (k : Nat) (P : Bool → LLForm) (ρ σ : Nat → Bool → Q4) (x : Bool → Q4),
      (∀ n b, n < k → σ n b = ρ n b) → (∀ b, σ k b = evalLL ρ (P b)) →
      (∀ n b, k < n → σ n b = ρ (n - 1) b) →
      (∀ n b, n < k + 1 → envCons x σ n b = envCons x ρ n b) ∧
      (∀ b, envCons x σ (k + 1) b = evalLL (envCons x ρ) (llLift 0 1 (P b))) ∧
      (∀ n b, k + 1 < n → envCons x σ n b = envCons x ρ (n - 1) b) := by
    intro k P ρ σ x h1 h2 h3
    refine ⟨fun n b hn => ?_, fun b => ?_, fun n b hn => ?_⟩
    · cases n with
      | zero => rfl
      | succ n => exact h1 n b (by omega)
    · rw [d62_eval_lift01]; exact h2 b
    · cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n =>
          show σ (n + 1) b = ρ n b
          rw [h3 (n + 1) b (by omega)]; rfl
  induction A with
  | var n b =>
    intro k P ρ σ h1 h2 h3
    by_cases hn : n < k
    · simp only [llSubst, hn, if_true, evalLL]; rw [h1 n b hn]
    · by_cases he : n = k
      · subst he; simp only [llSubst, Nat.lt_irrefl, if_false, if_true, evalLL]; rw [h2 b]
      · simp only [llSubst, hn, he, if_false, evalLL]; rw [h3 n b (by omega)]
  | nvar n b =>
    intro k P ρ σ h1 h2 h3
    by_cases hn : n < k
    · simp only [llSubst, hn, if_true, evalLL]; rw [h1 n b hn]
    · by_cases he : n = k
      · subst he; simp only [llSubst, Nat.lt_irrefl, if_false, if_true, evalLL]; rw [h2 b, d62_eval_dual]
      · simp only [llSubst, hn, he, if_false, evalLL]; rw [h3 n b (by omega)]
  | one => intros; rfl
  | bot => intros; rfl
  | top => intros; rfl
  | zero => intros; rfl
  | tens A B ihA ihB => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ihA k P ρ σ h1 h2 h3, ihB k P ρ σ h1 h2 h3]
  | par A B ihA ihB => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ihA k P ρ σ h1 h2 h3, ihB k P ρ σ h1 h2 h3]
  | withF A B ihA ihB => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ihA k P ρ σ h1 h2 h3, ihB k P ρ σ h1 h2 h3]
  | plus A B ihA ihB => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ihA k P ρ σ h1 h2 h3, ihB k P ρ σ h1 h2 h3]
  | bang A ih => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ih k P ρ σ h1 h2 h3]
  | whynot A ih => intro k P ρ σ h1 h2 h3; simp only [llSubst, evalLL, ih k P ρ σ h1 h2 h3]
  | all A ih =>
    intro k P ρ σ h1 h2 h3
    have e : ∀ x, evalLL (envCons x ρ) (llSubst (k + 1) (fun b => llLift 0 1 (P b)) A) =
        evalLL (envCons x σ) A := fun x =>
      ih (k + 1) _ (envCons x ρ) (envCons x σ) (key k P ρ σ x h1 h2 h3).1
        (key k P ρ σ x h1 h2 h3).2.1 (key k P ρ σ x h1 h2 h3).2.2
    simp only [llSubst, evalLL, e]
  | ex A ih =>
    intro k P ρ σ h1 h2 h3
    have e : ∀ x, evalLL (envCons x ρ) (llSubst (k + 1) (fun b => llLift 0 1 (P b)) A) =
        evalLL (envCons x σ) A := fun x =>
      ih (k + 1) _ (envCons x ρ) (envCons x σ) (key k P ρ σ x h1 h2 h3).1
        (key k P ρ σ x h1 h2 h3).2.1 (key k P ρ σ x h1 h2 h3).2.2
    simp only [llSubst, evalLL, e]

theorem d62_memQ4 (q : Q4) : q ∈ allQ4 := by
  obtain ⟨a, b⟩ := q; cases a <;> cases b <;> decide

theorem d62_mem_allPred4 (x : Bool → Q4) : x ∈ allPred4 := by
  have hx : x = fun b => if b then x true else x false := by
    funext b; cases b <;> rfl
  rw [hx]
  unfold allPred4
  rw [List.mem_flatMap]
  exact ⟨x false, d62_memQ4 _, List.mem_map.2 ⟨x true, d62_memQ4 _, rfl⟩⟩

theorem d62_evalSeq_whynot (ρ : Nat → Bool → Q4) (Γ : List LLForm)
    (h : ∀ x ∈ Γ, ∃ y, x = .whynot y) : ∃ c, evalSeq ρ Γ = (c, c) := by
  induction Γ with
  | nil => exact ⟨false, rfl⟩
  | cons x Γ ih =>
    obtain ⟨y, rfl⟩ := h x (List.mem_cons_self ..)
    obtain ⟨c, hc⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨(evalLL ρ y).1 || (evalLL ρ y).2 || c, ?_⟩
    simp only [evalSeq, evalLL, hc, q4Or, q4Whynot]

theorem d62_evalSeq_lift (ρ : Nat → Bool → Q4) (x : Bool → Q4) (Γ : List LLForm) :
    evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp only [List.map, evalSeq, ih, d62_eval_lift01]

theorem d62_foldAnd (f : (Bool → Q4) → Q4) (G : Q4) (h : ∀ x, q4Or (f x) G = (true, true)) :
    ∀ L : List (Bool → Q4), q4Or (L.foldr (fun x acc => q4And (f x) acc) (true, true)) G = (true, true) := by
  have hw : ∀ a b G : Q4, q4Or a G = (true, true) → q4Or b G = (true, true) →
      q4Or (q4And a b) G = (true, true) := by
    intro a b G; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨g1, g2⟩ := G
    revert a1 a2 b1 b2 g1 g2; decide
  intro L
  induction L with
  | nil => obtain ⟨g1, g2⟩ := G; rfl
  | cons x L ih => exact hw _ _ _ (h x) ih

theorem d62_foldOr (f : (Bool → Q4) → Q4) (G : Q4) (x : Bool → Q4) (h : q4Or (f x) G = (true, true)) :
    ∀ L : List (Bool → Q4), x ∈ L →
      q4Or (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) G = (true, true) := by
  have h1 : ∀ a r G : Q4, q4Or a G = (true, true) → q4Or (q4Or a r) G = (true, true) := by
    intro a r G; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := r; obtain ⟨g1, g2⟩ := G
    revert a1 a2 b1 b2 g1 g2; decide
  have h2 : ∀ a r G : Q4, q4Or r G = (true, true) → q4Or (q4Or a r) G = (true, true) := by
    intro a r G; obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := r; obtain ⟨g1, g2⟩ := G
    revert a1 a2 b1 b2 g1 g2; decide
  intro L hL
  induction L with
  | nil => exact absurd hL (List.not_mem_nil)
  | cons y L ih =>
    rcases List.mem_cons.1 hL with hy | hy
    · subst hy; exact h1 _ _ _ h
    · exact h2 _ _ _ (ih hy)

theorem d62_sound {Γ : List LLForm} (h : LLProof Γ) : ∀ ρ, evalSeq ρ Γ = (true, true) := by
  induction h with
  | ax A =>
    intro ρ; simp only [evalSeq, d62_eval_dual]
    generalize evalLL ρ A = x; obtain ⟨a1, a2⟩ := x; revert a1 a2; decide
  | @exch Γ₁ Γ₂ A B _ ih =>
    intro ρ; have h := ih ρ
    rw [d62_evalSeq_append] at h ⊢; simp only [evalSeq] at h ⊢
    rw [d62_or_lc (evalLL ρ B) (evalLL ρ A)]; exact h
  | one => intro ρ; rfl
  | @bot Γ _ ih => intro ρ; simp only [evalSeq, evalLL, ih ρ]; rfl
  | @top Γ =>
    intro ρ; simp only [evalSeq, evalLL]
    generalize evalSeq ρ Γ = x; obtain ⟨a1, a2⟩ := x; rfl
  | @tens Γ Δ A B _ _ ih1 ih2 =>
    intro ρ; have h1 := ih1 ρ; have h2 := ih2 ρ
    simp only [evalSeq, evalLL, d62_evalSeq_append] at h1 h2 ⊢
    revert h1 h2
    generalize evalLL ρ A = a; generalize evalLL ρ B = b
    generalize evalSeq ρ Γ = g; generalize evalSeq ρ Δ = d
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨g1, g2⟩ := g; obtain ⟨d1, d2⟩ := d
    revert a1 a2 b1 b2 g1 g2 d1 d2; decide
  | @par Γ A B _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq, evalLL] at h ⊢; rw [d62_or_assocp]; exact h
  | @withR Γ A B _ _ ih1 ih2 =>
    intro ρ; have h1 := ih1 ρ; have h2 := ih2 ρ
    simp only [evalSeq, evalLL] at h1 h2 ⊢
    revert h1 h2
    generalize evalLL ρ A = a; generalize evalLL ρ B = b; generalize evalSeq ρ Γ = g
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨g1, g2⟩ := g
    revert a1 a2 b1 b2 g1 g2; decide
  | @plusL Γ A B _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq, evalLL] at h ⊢
    revert h
    generalize evalLL ρ A = a; generalize evalLL ρ B = b; generalize evalSeq ρ Γ = g
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨g1, g2⟩ := g
    revert a1 a2 b1 b2 g1 g2; decide
  | @plusR Γ A B _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq, evalLL] at h ⊢
    revert h
    generalize evalLL ρ A = a; generalize evalLL ρ B = b; generalize evalSeq ρ Γ = g
    obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨g1, g2⟩ := g
    revert a1 a2 b1 b2 g1 g2; decide
  | @bang Γ A hw _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq, evalLL] at h ⊢
    obtain ⟨c, hc⟩ := d62_evalSeq_whynot ρ Γ ((d62_allW_iff Γ).1 hw)
    rw [hc] at h ⊢
    clear hc
    revert h
    generalize evalLL ρ A = a
    obtain ⟨a1, a2⟩ := a
    revert a1 a2 c; decide
  | @wk Γ A _ ih =>
    intro ρ; simp only [evalSeq, evalLL, ih ρ]
    generalize q4Whynot (evalLL ρ A) = x; obtain ⟨a1, a2⟩ := x; revert a1 a2; decide
  | @contr Γ A _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq] at h ⊢
    revert h
    generalize evalLL ρ (.whynot A) = a; generalize evalSeq ρ Γ = g
    obtain ⟨a1, a2⟩ := a; obtain ⟨g1, g2⟩ := g
    revert a1 a2 g1 g2; decide
  | @derel Γ A _ ih =>
    intro ρ; have h := ih ρ; simp only [evalSeq, evalLL] at h ⊢
    revert h
    generalize evalLL ρ A = a; generalize evalSeq ρ Γ = g
    obtain ⟨a1, a2⟩ := a; obtain ⟨g1, g2⟩ := g
    revert a1 a2 g1 g2; decide
  | @all Γ A _ ih =>
    intro ρ; simp only [evalSeq, evalLL]
    apply d62_foldAnd (fun x => evalLL (envCons x ρ) A) (evalSeq ρ Γ)
    intro x
    have h := ih (envCons x ρ)
    simp only [evalSeq, d62_evalSeq_lift] at h
    exact h
  | @ex Γ A P _ ih =>
    intro ρ
    have h := ih ρ
    simp only [evalSeq] at h ⊢
    rw [d62_eval_subst A 0 P ρ (envCons (fun b => evalLL ρ (P b)) ρ)
      (fun n _ hn => absurd hn (Nat.not_lt_zero n)) (fun _ => rfl)
      (fun n b hn => by
        cases n with
        | zero => omega
        | succ n => rfl)] at h
    simp only [evalLL]
    exact d62_foldOr (fun x => evalLL (envCons x ρ) A) _ _ h allPred4 (d62_mem_allPred4 _)
  | @cut Γ Δ A _ _ ih1 ih2 =>
    intro ρ; have h1 := ih1 ρ; have h2 := ih2 ρ
    simp only [evalSeq, d62_eval_dual] at h1 h2
    rw [d62_evalSeq_append]
    revert h1 h2
    generalize evalLL ρ A = a; generalize evalSeq ρ Γ = g; generalize evalSeq ρ Δ = d
    obtain ⟨a1, a2⟩ := a; obtain ⟨g1, g2⟩ := g; obtain ⟨d1, d2⟩ := d
    revert a1 a2 g1 g2 d1 d2; decide

/-! syntax -/

theorem d62_dual_lift (A : LLForm) : ∀ c d, llLift c d A.dual = (llLift c d A).dual := by
  induction A with
  | var n b => intro c d; by_cases hn : n < c <;> simp only [llLift, LLForm.dual, hn, if_true, if_false]
  | nvar n b => intro c d; by_cases hn : n < c <;> simp only [llLift, LLForm.dual, hn, if_true, if_false]
  | _ => intro c d; simp only [llLift, LLForm.dual, *]

theorem d62_dual_subst (A : LLForm) : ∀ k P, llSubst k P A.dual = (llSubst k P A).dual := by
  induction A with
  | var n b =>
    intro k P
    by_cases hn : n < k
    · simp only [llSubst, LLForm.dual, hn, if_true]
    · by_cases he : n = k <;> simp only [llSubst, LLForm.dual, hn, he, if_true, if_false, Nat.lt_irrefl]
  | nvar n b =>
    intro k P
    by_cases hn : n < k
    · simp only [llSubst, LLForm.dual, hn, if_true]
    · by_cases he : n = k <;> simp only [llSubst, LLForm.dual, hn, he, if_true, if_false, d62_dual_dual, Nat.lt_irrefl]
  | _ => intro k P; simp only [llSubst, LLForm.dual, *]

theorem d62_lift_toLL (A : LKForm) : ∀ c d, llLift c d (lkToLL A) = lkToLL (lkLift c d A) := by
  induction A with
  | var n b => intro c d; by_cases hn : n < c <;> simp only [llLift, lkLift, lkToLL, hn, if_true, if_false]
  | bot => intro c d; rfl
  | imp A B ihA ihB => intro c d; simp only [llLift, lkLift, lkToLL, d62_dual_lift, ihA, ihB]
  | all A ih => intro c d; simp only [llLift, lkLift, lkToLL, ih]

theorem d62_substLift (A : LLForm) : ∀ k, llSubst k (fun b => .var k b) (llLift (k + 1) 1 A) = A := by
  have e : ∀ k, (fun b => llLift 0 1 (LLForm.var k b)) = fun b => LLForm.var (k + 1) b := by
    intro k; funext b; simp only [llLift, Nat.not_lt_zero, if_false]
  induction A with
  | var n b =>
    intro k
    by_cases hn : n < k + 1
    · simp only [llLift, hn, if_true, llSubst]
      by_cases h2 : n < k
      · simp only [h2, if_true]
      · have : n = k := by omega
        subst this; simp
    · simp only [llLift, hn, if_false, llSubst]
      have h2 : ¬ n + 1 < k := by omega
      have h3 : ¬ n + 1 = k := by omega
      simp only [h2, h3, if_false, Nat.add_sub_cancel]
  | nvar n b =>
    intro k
    by_cases hn : n < k + 1
    · simp only [llLift, hn, if_true, llSubst]
      by_cases h2 : n < k
      · simp only [h2, if_true]
      · have : n = k := by omega
        subst this; simp [LLForm.dual]
    · simp only [llLift, hn, if_false, llSubst]
      have h2 : ¬ n + 1 < k := by omega
      have h3 : ¬ n + 1 = k := by omega
      simp only [h2, h3, if_false, Nat.add_sub_cancel]
  | all A ih => intro k; simp only [llLift, llSubst, Nat.not_lt_zero, if_false, ih]
  | ex A ih => intro k; simp only [llLift, llSubst, Nat.not_lt_zero, if_false, ih]
  | _ => intro k; simp only [llLift, llSubst, *]

theorem d62_substLift0 (A : LLForm) : llSubst 0 (fun b => .var 0 b) (llLift 1 1 A) = A := d62_substLift A 0

theorem d62_coalg (A : LKForm) : LLProof [.bang (lkToLL A).dual, lkToLL A] := by
  induction A with
  | var n b =>
    have h1 : LLProof [.var n b, .nvar n b] := LLProof.ax (.var n b)
    have h3 := LLProof.bang (Γ := [.whynot (.var n b)]) trivial (d62_ex1 (LLProof.derel h1))
    exact LLProof.bang (Γ := [.whynot (.var n b)]) trivial h3
  | bot => exact d62_ex1 (LLProof.bot (LLProof.bang (Γ := []) trivial LLProof.one))
  | imp A B _ ihB =>
    have s1 : LLProof [.bang (lkToLL A).dual.dual, .whynot (lkToLL A).dual] :=
      LLProof.bang (Γ := [.whynot (lkToLL A).dual]) trivial
        (d62_ex1 (LLProof.derel (LLProof.ax (lkToLL A).dual)))
    have s3 := LLProof.tens s1 (d62_axw (lkToLL B))
    have s4 := LLProof.bang (Γ := [.whynot (lkToLL A).dual, .whynot (lkToLL B)]) trivial s3
    have s6 := LLProof.cut (Γ := [_, _]) (Δ := [lkToLL B]) (.whynot (lkToLL B)) (d62_ex1 (d62_ex2 s4)) ihB
    exact d62_ex1 (LLProof.par (d62_ex2 (d62_ex1 s6)))
  | all A ih =>
    have s2 : LLProof [.ex (llLift 1 1 (lkToLL A).dual), .whynot (lkToLL A)] := by
      apply LLProof.ex (fun b => .var 0 b)
      rw [d62_substLift0]; exact d62_axw _
    have s3 := LLProof.bang (Γ := [.whynot (lkToLL A)]) trivial s2
    have s4 := LLProof.cut (Γ := [_]) (Δ := [lkToLL A]) (.whynot (lkToLL A)) (d62_ex1 s3) ih
    exact d62_ex1 (LLProof.all (d62_ex1 s4))

theorem d62_dneAux (A : LKForm) : LLProof [.bang (lkToLL (lkNot A)), .whynot (lkToLL A)] := by
  have h1 : LLProof [.whynot (lkToLL A).dual, .whynot (lkToLL A)] := LLProof.derel (d62_axw (lkToLL A))
  have h3 := LLProof.par (d62_ex1 (LLProof.bot h1))
  exact LLProof.bang (Γ := [.whynot (lkToLL A)]) trivial h3

theorem d62_dneL (A : LKForm) : LLProof [lkToLL (lkDNE A)] := by
  have h1 : LLProof [.bang (lkToLL (lkNot A)).dual.dual, .whynot (lkToLL A)] := by
    rw [d62_dual_dual]; exact d62_dneAux A
  have h2 := LLProof.tens (Δ := []) h1 LLProof.one
  have h4 := LLProof.cut (Γ := [_]) (Δ := [lkToLL A]) (.whynot (lkToLL A)) (d62_ex1 (LLProof.derel h2)) (d62_coalg A)
  exact LLProof.par h4

theorem d62_congImp {a a' b b' : LLForm} (ha : LLProof [a'.dual, a]) (hb : LLProof [b.dual, b']) :
    LLProof [(LLForm.par (.whynot a.dual) b).dual, .par (.whynot a'.dual) b'] := by
  have h1 : LLProof [a.dual.dual, .whynot a'.dual] := by
    rw [d62_dual_dual]; exact d62_ex1 (LLProof.derel ha)
  have h2 := LLProof.bang (Γ := [.whynot a'.dual]) trivial h1
  have h3 := LLProof.tens h2 hb
  exact d62_ex1 (LLProof.par (d62_ex2 (d62_ex1 h3)))

theorem d62_congAll {a a' : LLForm} (h : LLProof [a.dual, a']) :
    LLProof [(LLForm.all a).dual, .all a'] := by
  have h1 : LLProof [.ex (llLift 1 1 a.dual), a'] := by
    apply LLProof.ex (fun b => .var 0 b)
    rw [d62_substLift0]; exact h
  exact d62_ex1 (LLProof.all (d62_ex1 h1))

theorem d62_substEqv (A : LKForm) : ∀ (k : Nat) (P : Bool → LKForm),
    LLProof [(llSubst k (fun b => lkToLL (P b)) (lkToLL A)).dual, lkToLL (lkSubst k P A)] ∧
    LLProof [(lkToLL (lkSubst k P A)).dual, llSubst k (fun b => lkToLL (P b)) (lkToLL A)] := by
  induction A with
  | var n b =>
    intro k P
    by_cases h1 : n < k
    · simp only [lkToLL, llSubst, lkSubst, h1, if_true]
      exact ⟨d62_axd _, d62_axd _⟩
    · by_cases h2 : n = k
      · subst h2
        simp only [lkToLL, llSubst, lkSubst, Nat.lt_irrefl, if_true, if_false]
        exact ⟨d62_coalg (P b), d62_axw _⟩
      · simp only [lkToLL, llSubst, lkSubst, h1, h2, if_false]
        exact ⟨d62_axd _, d62_axd _⟩
  | bot => intro k P; exact ⟨d62_axd _, d62_axd _⟩
  | imp A B ihA ihB =>
    intro k P
    obtain ⟨a1, a2⟩ := ihA k P
    obtain ⟨b1, b2⟩ := ihB k P
    simp only [lkToLL, lkSubst, llSubst, d62_dual_subst]
    exact ⟨d62_congImp a2 b1, d62_congImp a1 b2⟩
  | all A ih =>
    intro k P
    have h := ih (k + 1) (fun b => lkLift 0 1 (P b))
    simp only [← d62_lift_toLL] at h
    simp only [lkToLL, lkSubst, llSubst]
    exact ⟨d62_congAll h.1, d62_congAll h.2⟩

theorem d62_ctxW (Γ : List LKForm) :
    ∀ x ∈ Γ.map (fun B => LLForm.whynot (lkToLL B).dual), ∃ y, x = .whynot y := by
  intro x hx
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hx
  exact ⟨_, rfl⟩

theorem d62_transSound {Γ : List LKForm} {A : LKForm} (h : LKProof Γ A) :
    LLProof (lkToLL A :: Γ.map (fun B => .whynot (lkToLL B).dual)) := by
  induction h with
  | @ax Γ A hA =>
    have hm : LLForm.whynot (lkToLL A).dual ∈ Γ.map (fun B => LLForm.whynot (lkToLL B).dual) :=
      List.mem_map.2 ⟨A, hA, rfl⟩
    obtain ⟨L1, L2, hL⟩ := List.append_of_mem hm
    have hw : ∀ x ∈ L1 ++ L2, ∃ y, x = .whynot y := by
      intro x hx
      apply d62_ctxW Γ
      rw [hL]
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_append.2 (Or.inl h)
      · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
    have base : LLProof [lkToLL A, .whynot (lkToLL A).dual] :=
      d62_ex1 (LLProof.derel (d62_ex1 (LLProof.ax (lkToLL A))))
    have p := d62_weakL (L1 ++ L2) hw base
    rw [hL]
    have pc : (L1 ++ L2 ++ [lkToLL A, .whynot (lkToLL A).dual]).Perm
        (lkToLL A :: (L1 ++ .whynot (lkToLL A).dual :: L2)) :=
      (List.perm_append_comm (l₁ := L1 ++ L2) (l₂ := [lkToLL A, .whynot (lkToLL A).dual])).trans
        (List.Perm.cons (lkToLL A)
          (List.perm_middle.symm : (LLForm.whynot (lkToLL A).dual :: (L1 ++ L2)).Perm (L1 ++ .whynot (lkToLL A).dual :: L2)))
    exact d62_perm p pc
  | @impI Γ A B _ ih => exact LLProof.par (d62_ex1 ih)
  | @impE Γ A B _ _ ih1 ih2 =>
    have hC := d62_ctxW Γ
    have s1 := LLProof.bang ((d62_allW_iff _).2 hC) ih2
    have s1' : LLProof (.bang (lkToLL A).dual.dual :: Γ.map (fun B => LLForm.whynot (lkToLL B).dual)) := by
      rw [d62_dual_dual]; exact s1
    have s3 := LLProof.cut _ ih1 (LLProof.tens s1' (d62_axd (lkToLL B)))
    rw [← List.append_assoc] at s3
    exact d62_perm (d62_contrL _ hC s3) List.perm_append_comm
  | @dne Γ A _ ih =>
    have s1 := LLProof.cut (Γ := _ :: Γ.map (fun B => LLForm.whynot (lkToLL B).dual)) (Δ := [])
      LLForm.bot ih LLProof.one
    rw [List.append_nil] at s1
    have k1 := LLProof.cut (Γ := [_]) (Δ := [lkToLL A]) (.whynot (lkToLL A)) (d62_ex1 (d62_dneAux A)) (d62_coalg A)
    have k1' : LLProof [.bang (lkToLL (lkNot A)).dual.dual, lkToLL A] := by
      rw [d62_dual_dual]; exact k1
    exact d62_perm (LLProof.cut _ s1 k1') List.perm_append_comm
  | @allI Γ A _ ih =>
    apply LLProof.all
    have e : (Γ.map (fun B => LLForm.whynot (lkToLL B).dual)).map (llLift 0 1) =
        (Γ.map (lkLift 0 1)).map (fun B => LLForm.whynot (lkToLL B).dual) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro B _
      simp only [Function.comp, llLift, d62_dual_lift, d62_lift_toLL]
    rw [e]; exact ih
  | @allE Γ A P _ ih =>
    have t1 : LLProof [LLForm.ex (lkToLL A).dual, llSubst 0 (fun b => lkToLL (P b)) (lkToLL A)] := by
      apply LLProof.ex (fun b => lkToLL (P b))
      rw [d62_dual_subst]; exact d62_axd _
    have s2 := d62_perm (LLProof.cut _ ih t1) List.perm_append_comm
    exact d62_perm (LLProof.cut _ s2 (d62_substEqv A 0 P).1) List.perm_append_comm

end D262M510179

open D262M510179 in
theorem OMA.solution : type_of% @OMA.S_mo_510179.main := by
  have hb : LKProof [] exExample := by
    apply LKProof.impI
    have h1 : LKProof [LKForm.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
        (.imp (lkOr (witnessP false) (witnessP true)) .bot) :=
      LKProof.allE (A := lkNot (lkOr (.var 0 false) (.var 0 true))) witnessP (LKProof.ax (List.mem_singleton.2 rfl))
    exact LKProof.impE h1 (LKProof.impI (LKProof.ax (by decide)))
  refine ⟨⟨fun Γ h ρ => d62_sound h ρ, ?_, ?_, ?_⟩,
    ⟨d62_coalg, fun k P A => d62_substEqv A k P, d62_dneL⟩, fun Γ A h => d62_transSound h, ?_⟩
  · intro h; exact absurd (d62_sound h (fun _ _ => (true, false))) (by decide)
  · intro h; exact absurd (d62_sound h (fun _ _ => (true, false))) (by decide)
  · intro h; exact absurd (d62_sound h (fun _ _ => (true, false))) (by decide)
  · refine ⟨LKProof.impI (LKProof.ax (by decide)), hb, d62_transSound hb, ?_, ?_⟩
    · have q1 : LLProof [.whynot (.var 0 false), .nvar 0 false] := LLProof.derel (LLProof.ax (.var 0 false))
      have q2 := LLProof.bang (Γ := [.whynot (.var 0 false)]) trivial (d62_ex1 q1)
      exact LLProof.bang (Γ := []) trivial (LLProof.par (d62_ex1 (LLProof.derel q2)))
    · have r1 : LLProof [.whynot (.var 0 false), .whynot (.nvar 0 false)] :=
        d62_ex1 (LLProof.derel (d62_ex1 (LLProof.derel (LLProof.ax (.var 0 false)))))
      have r2 := LLProof.bang (Γ := []) trivial (LLProof.par r1)
      have r3 : LLProof [.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true))))] :=
        LLProof.ex (fun b => if b then .nvar 0 false else .var 0 false) r2
      exact LLProof.derel r3
