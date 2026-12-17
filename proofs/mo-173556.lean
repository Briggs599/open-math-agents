import OMAStatements.S_mo_173556

/-! Own proof of mo-173556 (lane D178): all parts are direct computations. `weilMul` is
  associative and `indWeilParam` is multiplicative by the four Bool cases, using that `conj` is a
  multiplicative involution and that `χ` is multiplicative on nonzero elements. Irreducibility:
  a diagonal element with distinct eigenvalues forces a coordinate of an invariant vector to vanish,
  and the antidiagonal `j` then kills the other one; when `χ = χ ∘ conj` and `s² = χ(-1)`,
  `(s, 1)` spans an invariant line. For `ℤ[i]`, cancelling `(z z̄)^q = 25^q` reduces
  `z^p z̄^q = z^q z̄^p` (`p > q`) to `z^n = z̄^n` for `z = 3 + 4i`, which fails modulo `2 + i`:
  `a + b i ↦ a - 2 b (mod 5)` sends `z^n` to `0` and `z̄^n` to `1`. -/

namespace OMA.S_mo_173556.Proof
open OMA.S_mo_173556

section Weil

variable {E F : Type} [Field E] [Field F]

theorem conj_zero (σ : FieldInvolution E) : σ.conj 0 = 0 := by
  have h := σ.map_add 0 0
  rw [add_zero] at h
  grind

theorem conj_neg (σ : FieldInvolution E) (x : E) : σ.conj (-x) = -σ.conj x := by
  have h := σ.map_add x (-x)
  have e : x + -x = 0 := by grind
  rw [e, conj_zero] at h
  grind

theorem chi_congr (χ : MultChar E F) {u v : { z : E // z ≠ 0 }} (h : u.1 = v.1) :
    χ.toFun u = χ.toFun v :=
  congrArg χ.toFun (Subtype.ext h)

theorem chi_eq_mul (χ : MultChar E F) (w u v : { z : E // z ≠ 0 }) (h : w.1 = u.1 * v.1) :
    χ.toFun w = χ.toFun u * χ.toFun v := by
  rw [← χ.map_mul]
  exact chi_congr χ h

theorem weil_ff (σ : FieldInvolution E) (z1 z2 : { z : E // z ≠ 0 }) :
    weilMul σ (false, z1) (false, z2) = (false, ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩) := rfl

theorem weil_ft (σ : FieldInvolution E) (z1 z2 : { z : E // z ≠ 0 }) :
    weilMul σ (false, z1) (true, z2) =
      (true, ⟨σ.conj z1.1 * z2.1, mul_ne_zero (conjUnit σ z1).2 z2.2⟩) := rfl

theorem weil_tf (σ : FieldInvolution E) (z1 z2 : { z : E // z ≠ 0 }) :
    weilMul σ (true, z1) (false, z2) = (true, ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩) := rfl

theorem weil_tt (σ : FieldInvolution E) (z1 z2 : { z : E // z ≠ 0 }) :
    weilMul σ (true, z1) (true, z2) =
      (false, ⟨-(σ.conj z1.1 * z2.1),
        neg_ne_zero.mpr (mul_ne_zero (conjUnit σ z1).2 z2.2)⟩) := rfl

theorem ind_f (σ : FieldInvolution E) (χ : MultChar E F) (z : { z : E // z ≠ 0 }) :
    indWeilParam σ χ (false, z) = ⟨χ.toFun z, 0, 0, χ.toFun (conjUnit σ z)⟩ := rfl

theorem ind_t (σ : FieldInvolution E) (χ : MultChar E F) (z : { z : E // z ≠ 0 }) :
    indWeilParam σ χ (true, z) =
      ⟨0, χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * χ.toFun (conjUnit σ z), χ.toFun z, 0⟩ :=
  rfl

theorem mat2_eq {a b c d a' b' c' d' : F} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : (⟨a, b, c, d⟩ : Mat2 F) = ⟨a', b', c', d'⟩ := by
  rw [h1, h2, h3, h4]

theorem mul_def (M N : Mat2 F) : mat2Mul M N =
    ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d, M.c * N.a + M.d * N.c,
      M.c * N.b + M.d * N.d⟩ := rfl

theorem weil_assoc (σ : FieldInvolution E) (g h k : WeilR E) :
    weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k) := by
  rcases g with ⟨_ | _, z1⟩ <;> rcases h with ⟨_ | _, z2⟩ <;> rcases k with ⟨_ | _, z3⟩
  · rw [weil_ff, weil_ff, weil_ff, weil_ff]
    exact Prod.ext rfl (Subtype.ext (by grind))
  · rw [weil_ff, weil_ft, weil_ft, weil_ft]
    refine Prod.ext rfl (Subtype.ext ?_)
    show σ.conj (z1.1 * z2.1) * z3.1 = σ.conj z1.1 * (σ.conj z2.1 * z3.1)
    rw [σ.map_mul]
    grind
  · rw [weil_ft, weil_tf, weil_tf, weil_ft]
    exact Prod.ext rfl (Subtype.ext (by grind))
  · rw [weil_ft, weil_tt, weil_tt, weil_ff]
    refine Prod.ext rfl (Subtype.ext ?_)
    show -(σ.conj (σ.conj z1.1 * z2.1) * z3.1) = z1.1 * -(σ.conj z2.1 * z3.1)
    rw [σ.map_mul, σ.invol]
    grind
  · rw [weil_tf, weil_tf, weil_ff, weil_tf]
    exact Prod.ext rfl (Subtype.ext (by grind))
  · rw [weil_tf, weil_tt, weil_ft, weil_tt]
    refine Prod.ext rfl (Subtype.ext ?_)
    show -(σ.conj (z1.1 * z2.1) * z3.1) = -(σ.conj z1.1 * (σ.conj z2.1 * z3.1))
    rw [σ.map_mul]
    grind
  · rw [weil_tt, weil_ff, weil_tf, weil_tt]
    refine Prod.ext rfl (Subtype.ext ?_)
    show -(σ.conj z1.1 * z2.1) * z3.1 = -(σ.conj z1.1 * (z2.1 * z3.1))
    grind
  · rw [weil_tt, weil_ft, weil_tt, weil_tf]
    refine Prod.ext rfl (Subtype.ext ?_)
    show σ.conj (-(σ.conj z1.1 * z2.1)) * z3.1 = z1.1 * -(σ.conj z2.1 * z3.1)
    rw [conj_neg, σ.map_mul, σ.invol]
    grind

theorem ind_one (σ : FieldInvolution E) (χ : MultChar E F) :
    indWeilParam σ χ (false, ⟨1, one_ne_zero⟩) = ⟨1, 0, 0, 1⟩ := by
  rw [ind_f]
  have h1 : χ.toFun (conjUnit σ ⟨1, one_ne_zero⟩) = 1 := by
    rw [← χ.map_one]
    exact chi_congr χ σ.map_one
  rw [h1, χ.map_one]

theorem ind_mul (σ : FieldInvolution E) (χ : MultChar E F) (g h : WeilR E) :
    indWeilParam σ χ (weilMul σ g h) = mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h) := by
  rcases g with ⟨_ | _, z1⟩ <;> rcases h with ⟨_ | _, z2⟩
  · rw [weil_ff, ind_f, ind_f, ind_f, mul_def]
    have hA := chi_eq_mul χ ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩ z1 z2 rfl
    have hD := chi_eq_mul χ (conjUnit σ ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩)
      (conjUnit σ z1) (conjUnit σ z2) (σ.map_mul z1.1 z2.1)
    rw [hA, hD]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)
  · rw [weil_ft, ind_t, ind_f, ind_t, mul_def]
    have hC := chi_eq_mul χ ⟨σ.conj z1.1 * z2.1, mul_ne_zero (conjUnit σ z1).2 z2.2⟩
      (conjUnit σ z1) z2 rfl
    have hB := chi_eq_mul χ
      (conjUnit σ ⟨σ.conj z1.1 * z2.1, mul_ne_zero (conjUnit σ z1).2 z2.2⟩)
      z1 (conjUnit σ z2) (by show σ.conj (σ.conj z1.1 * z2.1) = z1.1 * σ.conj z2.1
                             rw [σ.map_mul, σ.invol])
    rw [hB, hC]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)
  · rw [weil_tf, ind_t, ind_t, ind_f, mul_def]
    have hC := chi_eq_mul χ ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩ z1 z2 rfl
    have hB := chi_eq_mul χ (conjUnit σ ⟨z1.1 * z2.1, mul_ne_zero z1.2 z2.2⟩)
      (conjUnit σ z1) (conjUnit σ z2) (σ.map_mul z1.1 z2.1)
    rw [hB, hC]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)
  · rw [weil_tt, ind_f, ind_t, ind_t, mul_def]
    have hm := chi_eq_mul χ
      ⟨-(σ.conj z1.1 * z2.1), neg_ne_zero.mpr (mul_ne_zero (conjUnit σ z1).2 z2.2)⟩
      ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
      ⟨σ.conj z1.1 * z2.1, mul_ne_zero (conjUnit σ z1).2 z2.2⟩
      (by show -(σ.conj z1.1 * z2.1) = -1 * (σ.conj z1.1 * z2.1)
          grind)
    have hm2 := chi_eq_mul χ ⟨σ.conj z1.1 * z2.1, mul_ne_zero (conjUnit σ z1).2 z2.2⟩
      (conjUnit σ z1) z2 rfl
    have hc := chi_eq_mul χ
      (conjUnit σ ⟨-(σ.conj z1.1 * z2.1), neg_ne_zero.mpr (mul_ne_zero (conjUnit σ z1).2 z2.2)⟩)
      ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
      ⟨z1.1 * σ.conj z2.1, mul_ne_zero z1.2 (conjUnit σ z2).2⟩
      (by show σ.conj (-(σ.conj z1.1 * z2.1)) = -1 * (z1.1 * σ.conj z2.1)
          rw [conj_neg, σ.map_mul, σ.invol]
          grind)
    have hc2 := chi_eq_mul χ ⟨z1.1 * σ.conj z2.1, mul_ne_zero z1.2 (conjUnit σ z2).2⟩
      z1 (conjUnit σ z2) rfl
    rw [hm, hm2, hc, hc2]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)

theorem mul_eq_zero' {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · refine Or.inr ?_
    have e : b = a⁻¹ * (a * b) := by grind
    rw [e, h]
    grind

theorem irred (σ : FieldInvolution E) (χ : MultChar E F)
    (hz : ∃ z : { z : E // z ≠ 0 }, χ.toFun z ≠ χ.toFun (conjUnit σ z)) :
    IsIrredWeilParam (indWeilParam σ χ) := by
  intro v hv hall
  obtain ⟨z0, hz0⟩ := hz
  have h1 := hall (false, z0)
  have h2 := hall (true, ⟨1, one_ne_zero⟩)
  rw [ind_f] at h1
  rw [ind_t] at h2
  have e1 : χ.toFun (conjUnit σ ⟨1, one_ne_zero⟩) = 1 := by
    rw [← χ.map_one]
    exact chi_congr χ σ.map_one
  have e2 := χ.map_one
  have hm1 := χ.ne_zero ⟨-1, neg_ne_zero.mpr one_ne_zero⟩
  simp only [mat2Apply] at h1 h2
  rw [e1, e2] at h2
  have hne : χ.toFun (conjUnit σ z0) - χ.toFun z0 ≠ 0 := fun h => hz0 (by grind)
  have key : (v.1 * v.2) * (χ.toFun (conjUnit σ z0) - χ.toFun z0) = 0 := by grind
  have hv12 : v.1 = 0 ∧ v.2 = 0 := by
    rcases mul_eq_zero' key with h | h
    · rcases mul_eq_zero' h with h' | h'
      · have k : χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ * (v.2 * v.2) = 0 := by grind
        rcases mul_eq_zero' k with k' | k'
        · exact absurd k' hm1
        · rcases mul_eq_zero' k' with k'' | k'' <;> exact ⟨h', k''⟩
      · have k : v.1 * v.1 = 0 := by grind
        rcases mul_eq_zero' k with k' | k' <;> exact ⟨k', h'⟩
    · exact absurd h hne
  exact hv (Prod.ext hv12.1 hv12.2)

theorem reducible (σ : FieldInvolution E) (χ : MultChar E F)
    (hc : ∀ z : { z : E // z ≠ 0 }, χ.toFun z = χ.toFun (conjUnit σ z))
    (hs : ∃ s : F, s * s = χ.toFun ⟨-1, neg_ne_zero.mpr one_ne_zero⟩) :
    ¬ IsIrredWeilParam (indWeilParam σ χ) := by
  obtain ⟨s, hs⟩ := hs
  intro hirr
  apply hirr (s, 1) (fun h => one_ne_zero (congrArg Prod.snd h))
  intro g
  rcases g with ⟨_ | _, z⟩
  · rw [ind_f]
    have := hc z
    simp only [mat2Apply]
    grind
  · rw [ind_t]
    have := hc z
    simp only [mat2Apply]
    grind

theorem part3a (σ : FieldInvolution E) (χ : MultChar E F) (z : { z : E // z ≠ 0 }) :
    mat2Apply (indWeilParam σ χ (false, z)) (1, 0) = (χ.toFun z, 0) ∧
    mat2Apply (indWeilParam σ χ (false, z)) (0, 1) = (0, χ.toFun (conjUnit σ z)) := by
  rw [ind_f]
  simp only [mat2Apply]
  constructor
  · exact Prod.ext (by grind) (by grind)
  · exact Prod.ext (by grind) (by grind)

theorem part3b (σ : FieldInvolution E) (χ : MultChar E F) (z : { z : E // z ≠ 0 }) :
    mat2Mul (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩)) (indWeilParam σ χ (false, z)) =
    mat2Mul (indWeilParam σ χ (false, conjUnit σ z)) (indWeilParam σ χ (true, ⟨1, one_ne_zero⟩)) := by
  rw [ind_f, ind_f, ind_t, mul_def, mul_def]
  have e : χ.toFun (conjUnit σ (conjUnit σ z)) = χ.toFun z := chi_congr χ (σ.invol z.1)
  rw [e]
  exact mat2_eq (by grind) (by grind) (by grind) (by grind)

theorem part3c (σ : FieldInvolution E) (χ : MultChar E F) (g : WeilR E) :
    mat2Mul (mat2Mul ⟨1, 0, 0, -1⟩ (indWeilParam σ χ g)) ⟨1, 0, 0, -1⟩ =
    mat2Scale (weilSgn g) (indWeilParam σ χ g) := by
  rcases g with ⟨_ | _, z⟩
  · rw [ind_f, mul_def, mul_def]
    show _ = mat2Scale 1 _
    simp only [mat2Scale]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)
  · rw [ind_t, mul_def, mul_def]
    show _ = mat2Scale (-1) _
    simp only [mat2Scale]
    exact mat2_eq (by grind) (by grind) (by grind) (by grind)

end Weil

/-! ### Gaussian integers -/

theorem gm_def (u v : Int × Int) :
    gaussMul u v = (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1) := rfl

theorem gm_comm (u v : Int × Int) : gaussMul u v = gaussMul v u := by
  rw [gm_def, gm_def]
  exact Prod.ext (by grind) (by grind)

theorem gm_assoc (u v w : Int × Int) :
    gaussMul (gaussMul u v) w = gaussMul u (gaussMul v w) := by
  rw [gm_def, gm_def, gm_def, gm_def]
  exact Prod.ext (by grind) (by grind)

theorem gm_one (u : Int × Int) : gaussMul (1, 0) u = u := by
  rw [gm_def]
  exact Prod.ext (by grind) (by grind)

theorem gp_add (z : Int × Int) (a b : Nat) :
    gaussPow z (a + b) = gaussMul (gaussPow z a) (gaussPow z b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    exact (gm_one _).symm
  | succ a ih =>
    rw [Nat.succ_add]
    show gaussMul z (gaussPow z (a + b)) = gaussMul (gaussMul z (gaussPow z a)) (gaussPow z b)
    rw [ih, gm_assoc]

theorem gp_mul (u v : Int × Int) (n : Nat) :
    gaussMul (gaussPow u n) (gaussPow v n) = gaussPow (gaussMul u v) n := by
  induction n with
  | zero => exact gm_one _
  | succ n ih =>
    show gaussMul (gaussMul u (gaussPow u n)) (gaussMul v (gaussPow v n)) =
      gaussMul (gaussMul u v) (gaussPow (gaussMul u v) n)
    rw [← ih]
    rw [gm_assoc, gm_assoc, ← gm_assoc (gaussPow u n) v, gm_comm (gaussPow u n) v, gm_assoc]

theorem gp_scal (c : Int) (hc : c ≠ 0) (n : Nat) :
    ∃ d : Int, d ≠ 0 ∧ gaussPow (c, 0) n = (d, 0) := by
  induction n with
  | zero => exact ⟨1, by decide, rfl⟩
  | succ n ih =>
    obtain ⟨d, hd, e⟩ := ih
    refine ⟨c * d, Int.mul_ne_zero hc hd, ?_⟩
    show gaussMul (c, 0) (gaussPow (c, 0) n) = (c * d, 0)
    rw [e, gm_def]
    exact Prod.ext (by grind) (by grind)

theorem gm_swap (A B C : Int × Int) :
    gaussMul (gaussMul A B) C = gaussMul (gaussMul A C) B := by
  rw [gm_assoc, gm_comm B C, ← gm_assoc]

theorem cancel_scal {c : Int} (hc : c ≠ 0) {x y : Int × Int}
    (h : gaussMul (c, 0) x = gaussMul (c, 0) y) : x = y := by
  rw [gm_def, gm_def] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [] at h1 h2
  refine Prod.ext ?_ ?_
  · exact Int.eq_of_mul_eq_mul_left hc (by grind)
  · exact Int.eq_of_mul_eq_mul_left hc (by grind)

theorem z_res (n : Nat) :
    ((gaussPow (3, 4) (n + 1)).1 - 2 * (gaussPow (3, 4) (n + 1)).2) % 5 = 0 := by
  show ((gaussMul (3, 4) (gaussPow (3, 4) n)).1 - 2 * (gaussMul (3, 4) (gaussPow (3, 4) n)).2) % 5 = 0
  rw [gm_def]
  show (3 * (gaussPow (3, 4) n).1 - 4 * (gaussPow (3, 4) n).2 -
    2 * (3 * (gaussPow (3, 4) n).2 + 4 * (gaussPow (3, 4) n).1)) % 5 = 0
  omega

theorem zbar_res (n : Nat) :
    ((gaussPow (3, -4) n).1 - 2 * (gaussPow (3, -4) n).2) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    show ((gaussMul (3, -4) (gaussPow (3, -4) n)).1 -
      2 * (gaussMul (3, -4) (gaussPow (3, -4) n)).2) % 5 = 1
    rw [gm_def]
    show (3 * (gaussPow (3, -4) n).1 - -4 * (gaussPow (3, -4) n).2 -
      2 * (3 * (gaussPow (3, -4) n).2 + -4 * (gaussPow (3, -4) n).1)) % 5 = 1
    omega

theorem no_eq (n : Nat) : gaussPow (3, 4) (n + 1) ≠ gaussPow (3, -4) (n + 1) := by
  intro h
  have a := z_res n
  have b := zbar_res (n + 1)
  rw [h] at a
  omega

theorem sep (p q : Nat) (hqp : q < p) :
    gaussMul (gaussPow (3, 4) p) (gaussPow (gaussConj (3, 4)) q) ≠
      gaussMul (gaussPow (3, 4) q) (gaussPow (gaussConj (3, 4)) p) := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, p = q + (n + 1) := ⟨p - q - 1, by omega⟩
  have hc : gaussConj (3, 4) = (3, -4) := rfl
  rw [hc, gp_add (3, 4) q (n + 1), gp_add (3, -4) q (n + 1), gm_swap, ← gm_assoc, gp_mul] at h
  have h25 : gaussMul (3, 4) (3, -4) = (25, 0) := rfl
  rw [h25] at h
  obtain ⟨d, hd, e⟩ := gp_scal 25 (by decide) q
  rw [e] at h
  exact no_eq n (cancel_scal hd h)

theorem part4 (p q : Nat) :
    (∀ z : Int × Int, z ≠ (0, 0) →
      gaussMul (gaussPow z p) (gaussPow (gaussConj z) q) =
      gaussMul (gaussPow z q) (gaussPow (gaussConj z) p)) ↔ p = q := by
  constructor
  · intro H
    have hz : ((3, 4) : Int × Int) ≠ (0, 0) := by decide
    rcases Nat.lt_trichotomy p q with h | h | h
    · exact absurd (H (3, 4) hz).symm (sep q p h)
    · exact h
    · exact absurd (H (3, 4) hz) (sep p q h)
  · rintro rfl z _
    rfl

end OMA.S_mo_173556.Proof

open OMA.S_mo_173556 OMA.S_mo_173556.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  exact ⟨fun E F _ _ σ χ => ⟨weil_assoc σ, ind_one σ χ, ind_mul σ χ⟩,
    fun E F _ _ σ χ => ⟨irred σ χ, reducible σ χ⟩,
    fun E F _ _ σ χ => ⟨part3a σ χ, part3b σ χ, part3c σ χ⟩,
    part4⟩
