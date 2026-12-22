import OMAStatements.S_mo_404857

/-! Own proof of mo-404857 (lane D130). Lex order facts by index comparison (trichotomy by
induction on the length of the agreeing prefix); the S-polynomial identity from
multiplicativity of monomial evaluation and `lcm(α, β) - α = β` for coprime monomials;
growth bounds from `n < 2^n` and `n * n < 2^n` for `n ≥ 5`. -/

namespace OMA.D130_404857
open OMA.S_mo_404857

theorem lex_irrefl {n : Nat} (a : Monom n) : ¬ lexLt a a := by
  intro ⟨i, h, _⟩
  exact Nat.lt_irrefl _ h

theorem lex_trans {n : Nat} (a b c : Monom n) (h1 : lexLt a b) (h2 : lexLt b c) :
    lexLt a c := by
  obtain ⟨i, hi, hi'⟩ := h1
  obtain ⟨j, hj, hj'⟩ := h2
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · refine ⟨i, ?_, ?_⟩
    · have := hj' i h
      omega
    · intro k hk
      rw [hi' k hk, hj' k (Nat.lt_trans hk h)]
  · have hij : i = j := Fin.ext h
    subst hij
    refine ⟨i, Nat.lt_trans hi hj, ?_⟩
    intro k hk
    rw [hi' k hk, hj' k hk]
  · refine ⟨j, ?_, ?_⟩
    · have := hi' j h
      omega
    · intro k hk
      rw [hi' k (Nat.lt_trans hk h), hj' k hk]

theorem lex_tri_aux {n : Nat} (a b : Monom n) :
    ∀ k, k ≤ n → (∀ j : Fin n, j.val < k → a j = b j) ∨ lexLt a b ∨ lexLt b a
  | 0, _ => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | k + 1, hk => by
    rcases lex_tri_aux a b k (Nat.le_of_succ_le hk) with h | h | h
    · let i : Fin n := ⟨k, hk⟩
      rcases Nat.lt_trichotomy (a i) (b i) with h' | h' | h'
      · exact Or.inr (Or.inl ⟨i, h', fun j hj => h j hj⟩)
      · refine Or.inl ?_
        intro j hj
        rcases Nat.lt_or_ge j.val k with hj2 | hj2
        · exact h j hj2
        · have : j = i := Fin.ext (by show j.val = k; omega)
          rw [this]; exact h'
      · exact Or.inr (Or.inr ⟨i, h', fun j hj => (h j hj).symm⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

theorem lex_tri {n : Nat} (a b : Monom n) : lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases lex_tri_aux a b n (Nat.le_refl n) with h | h | h
  · exact Or.inr (Or.inl (funext fun j => h j j.isLt))
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem lex_add {n : Nat} (a b c : Monom n) (h : lexLt a b) :
    lexLt (monomAdd a c) (monomAdd b c) := by
  obtain ⟨i, hi, hi'⟩ := h
  refine ⟨i, ?_, ?_⟩
  · show a i + c i < b i + c i
    omega
  · intro j hj
    show a j + c j = b j + c j
    rw [hi' j hj]

theorem coprime_iff {n : Nat} (a b : Monom n) :
    monomCoprime a b ↔ monomLcm a b = monomAdd a b := by
  constructor
  · intro h
    funext i
    show max (a i) (b i) = a i + b i
    have := h i
    omega
  · intro h i
    have : max (a i) (b i) = a i + b i := congrFun h i
    omega

theorem evalMonom_add : ∀ {n : Nat} (a b : Monom n) (x : Fin n → Int),
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x
  | 0, _, _, _ => rfl
  | n + 1, a, b, x => by
    show x 0 ^ (a 0 + b 0) * evalMonom (monomAdd (fun i : Fin n => a i.succ)
        (fun i : Fin n => b i.succ)) (fun i => x i.succ) =
      (x 0 ^ (a 0) * evalMonom (fun i : Fin n => a i.succ) (fun i => x i.succ)) *
      (x 0 ^ (b 0) * evalMonom (fun i : Fin n => b i.succ) (fun i => x i.succ))
    rw [evalMonom_add, Int.pow_add]
    generalize x 0 ^ a 0 = p
    generalize x 0 ^ b 0 = q
    generalize evalMonom (fun i : Fin n => a i.succ) (fun i => x i.succ) = r
    generalize evalMonom (fun i : Fin n => b i.succ) (fun i => x i.succ) = s
    grind

theorem evalSPoly_append {n : Nat} (p q : SPoly n) (x : Fin n → Int) :
    evalSPoly (p ++ q) x = evalSPoly p x + evalSPoly q x := by
  induction p with
  | nil => show evalSPoly q x = 0 + evalSPoly q x; rw [Int.zero_add]
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show c * evalMonom m x + evalSPoly (p ++ q) x = (c * evalMonom m x + evalSPoly p x) + _
    rw [ih, Int.add_assoc]

theorem evalSPoly_mulMonom {n : Nat} (m : Monom n) (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spMulMonom m p) x = evalMonom m x * evalSPoly p x := by
  induction p with
  | nil => show (0 : Int) = _ * 0; rw [Int.mul_zero]
  | cons t p ih =>
    obtain ⟨m', c⟩ := t
    show c * evalMonom (monomAdd m m') x + evalSPoly (spMulMonom m p) x =
      evalMonom m x * (c * evalMonom m' x + evalSPoly p x)
    rw [ih, evalMonom_add]
    generalize evalMonom m x = u
    generalize evalMonom m' x = v
    generalize evalSPoly p x = w
    grind

theorem evalSPoly_neg {n : Nat} (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spNeg p) x = - evalSPoly p x := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m', c⟩ := t
    show -c * evalMonom m' x + evalSPoly (spNeg p) x = -(c * evalMonom m' x + evalSPoly p x)
    rw [ih]
    generalize evalMonom m' x = v
    generalize evalSPoly p x = w
    grind

theorem lcm_sub_left {n : Nat} (α β : Monom n) (h : monomCoprime α β) :
    monomSub (monomLcm α β) α = β := by
  funext i
  show max (α i) (β i) - α i = β i
  have := h i
  omega

theorem lcm_sub_right {n : Nat} (α β : Monom n) (h : monomCoprime α β) :
    monomSub (monomLcm α β) β = α := by
  funext i
  show max (α i) (β i) - β i = α i
  have := h i
  omega

theorem part2 (n : Nat) (α β : Monom n) (ftail gtail : SPoly n) (x : Fin n → Int)
    (h : monomCoprime α β) :
    evalSPoly (sPoly α β ((α, 1) :: ftail) ((β, 1) :: gtail)) x =
      evalSPoly ftail x * evalSPoly ((β, 1) :: gtail) x -
        evalSPoly gtail x * evalSPoly ((α, 1) :: ftail) x := by
  unfold sPoly
  rw [evalSPoly_append, evalSPoly_neg, evalSPoly_mulMonom, evalSPoly_mulMonom,
    lcm_sub_left α β h, lcm_sub_right α β h]
  show evalMonom β x * (1 * evalMonom α x + evalSPoly ftail x) +
      -(evalMonom α x * (1 * evalMonom β x + evalSPoly gtail x)) =
    evalSPoly ftail x * (1 * evalMonom β x + evalSPoly gtail x) -
      evalSPoly gtail x * (1 * evalMonom α x + evalSPoly ftail x)
  generalize evalMonom α x = A
  generalize evalMonom β x = B
  generalize evalSPoly ftail x = F
  generalize evalSPoly gtail x = G
  grind

theorem sq_lt_two_pow : ∀ n : Nat, 5 ≤ n → n * n < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 5 with h | h
    · have : m = 4 := by omega
      subst this
      decide
    · have h1 := ih h
      have h2 : 5 * m ≤ m * m := Nat.mul_le_mul_right m h
      have h3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
      rw [h3, Nat.pow_succ]
      omega

theorem part4 (d k : Nat) (hd : 2 ≤ d) (_hk : 1 ≤ k) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (bezoutBound d n) ^ k < mayrMeyerBound d n := by
  refine ⟨k + 5, fun n hn => ?_⟩
  unfold bezoutBound mayrMeyerBound
  rw [← Nat.pow_mul]
  apply Nat.pow_lt_pow_right (by omega)
  have h1 : n * k < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h2 := sq_lt_two_pow n (by omega)
  omega

end OMA.D130_404857

open OMA.S_mo_404857 OMA.D130_404857 in
theorem OMA.solution : type_of% @OMA.S_mo_404857.main :=
  ⟨fun n a b c => ⟨lex_irrefl a, lex_trans a b c, lex_tri a b, lex_add a b c, coprime_iff a b⟩,
   fun n α β ftail gtail x h => part2 n α β ftail gtail x h,
   fun d n hd hn => ⟨Nat.lt_pow_self (by omega),
     Nat.pow_lt_pow_right (by omega) Nat.lt_two_pow_self⟩,
   part4⟩
