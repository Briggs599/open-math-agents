import OMAStatements.S_arxiv_2606_27063_c2
import Mathlib

/-! The answer to Question 4.2 is no. Let `V i` be the representation `(S_i, S_(i+1), S_(i+2))` of the
Beilinson algebra `A` of the projective plane, where `S = k[x, y, z]` (the line bundle `O(i)`), and
`R = A ⊗ Aᵒᵖ`, `M i = End_k (V i)`. Then `Ext¹_A (V i, V j) = 0` for all `i`, `j`, `End (V i) = k` and
`Hom (V i, V j) = 0` for `i > j`. So the modules `M i` are bricks, without maps between different ones,
and all `Ext¹_R (M i, M j)` vanish. Below `R` is the algebra spanned by the operators `U x` on a space
of coefficient functions, and everything is done in coordinates. -/

namespace SBRICK

abbrev Mon := Fin 3 → ℕ

/-- the unit vector -/
def s (a : Fin 3) : Mon := Pi.single a 1

def sz (m : Mon) : ℕ := m 0 + m 1 + m 2

theorem sz_s (m : Mon) (a : Fin 3) : sz (m + s a) = sz m + 1 := by
  fin_cases a <;> simp [sz, s, Pi.single_apply] <;> omega

theorem s_self (m : Mon) (a : Fin 3) : (m + s a) a = m a + 1 := by simp [s]

theorem s_ne (m : Mon) {a b : Fin 3} (h : b ≠ a) : (m + s a) b = m b := by
  simp [s, Pi.single_apply, h]

theorem add_sub_s (m : Mon) (a : Fin 3) : m + s a - s a = m := by
  funext c
  simp

theorem ex_s {m : Mon} {a : Fin 3} (h : m a ≠ 0) : ∃ q : Mon, m = q + s a := by
  refine ⟨m - s a, ?_⟩
  funext c
  by_cases hc : c = a
  · subst hc
    simp [s]
    omega
  · simp [s, Pi.single_apply, hc]

theorem s_comm (m : Mon) (a b : Fin 3) : m + s a + s b = m + s b + s a := add_right_comm _ _ _

theorem s_cancel {p q : Mon} {a : Fin 3} (h : p + s a = q + s a) : p = q := add_right_cancel h

theorem s_two {p p' : Mon} {a b : Fin 3} (hab : a ≠ b) (h : p + s a = p' + s b) :
    ∃ q : Mon, p = q + s b ∧ p' = q + s a := by
  have h1 : p b ≠ 0 := by
    have := congrFun h b
    rw [s_ne p hab.symm, s_self] at this
    omega
  obtain ⟨q, hq⟩ := ex_s h1
  refine ⟨q, hq, ?_⟩
  rw [hq, s_comm] at h
  exact (s_cancel h).symm

section
variable {k : Type} [CommRing k]

/-- Multiplication by the variable `a` on coefficient functions. -/
def L (a : Fin 3) : (Mon → k) →ₗ[k] (Mon → k) where
  toFun f q := if q a = 0 then 0 else f (q - s a)
  map_add' f g := by
    funext q
    by_cases h : q a = 0 <;> simp [h]
  map_smul' c f := by
    funext q
    by_cases h : q a = 0 <;> simp [h]

theorem L_up (a : Fin 3) (f : Mon → k) (q : Mon) : L a f (q + s a) = f q := by
  have h : (q + s a) a ≠ 0 := by rw [s_self]; omega
  show (if (q + s a) a = 0 then 0 else f (q + s a - s a)) = f q
  rw [if_neg h, add_sub_s]

theorem L_zero (a : Fin 3) (f : Mon → k) (q : Mon) (h : q a = 0) : L a f q = 0 := by
  show (if q a = 0 then 0 else f (q - s a)) = 0
  rw [if_pos h]

theorem L_comm (a b : Fin 3) (f : Mon → k) : L a (L b f) = L b (L a f) := by
  by_cases hab : a = b
  · rw [hab]
  funext q
  by_cases ha : q a = 0
  · rw [L_zero a _ q ha]
    by_cases hb : q b = 0
    · rw [L_zero b _ q hb]
    · obtain ⟨r, rfl⟩ := ex_s hb
      rw [L_up]
      rw [s_ne r hab] at ha
      rw [L_zero a _ r ha]
  · obtain ⟨r, rfl⟩ := ex_s ha
    rw [L_up]
    by_cases hb : r b = 0
    · rw [L_zero b _ r hb, L_zero b]
      rw [s_ne r (Ne.symm hab)]
      exact hb
    · obtain ⟨t, rfl⟩ := ex_s hb
      rw [L_up, s_comm, L_up, L_up]

theorem L_inj (a : Fin 3) {f g : Mon → k} (h : L a f = L a g) : f = g := by
  funext q
  have := congrFun h (q + s a)
  rwa [L_up, L_up] at this

/-- If `f` vanishes where the exponent of `a` is `0`, then `f` is a multiple of the variable. -/
theorem L_div (a : Fin 3) (f : Mon → k) (h : ∀ q : Mon, q a = 0 → f q = 0) :
    f = L a (fun q => f (q + s a)) := by
  funext q
  by_cases hq : q a = 0
  · rw [L_zero a _ q hq, h q hq]
  · obtain ⟨r, rfl⟩ := ex_s hq
    rw [L_up]

/-- Exactness of the Koszul complex in the middle. -/
theorem koszul (P Q R : Mon → k) (h : L 2 P + L 0 Q + L 1 R = 0) :
    ∃ u : Fin 3 → Mon → k, L 0 (u 1) - L 1 (u 0) = P ∧ L 1 (u 2) - L 2 (u 1) = Q ∧
      L 2 (u 0) - L 0 (u 2) = R := by
  obtain ⟨v1, hv1⟩ : ∃ v1 : Mon → k, v1 = fun q => P (q + s 0) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1 : Mon → k, P1 = P - L 0 v1 := ⟨_, rfl⟩
  have z1 : ∀ q : Mon, q 1 = 0 → P1 q = 0 := by
    intro q hq
    by_cases h0 : q 0 = 0
    · have e := congrFun h (q + s 2)
      have a0 : (q + s 2) 0 = 0 := by rw [s_ne q (by decide)]; exact h0
      have a1 : (q + s 2) 1 = 0 := by rw [s_ne q (by decide)]; exact hq
      simp only [Pi.add_apply, Pi.zero_apply] at e
      rw [L_up, L_zero 0 _ _ a0, L_zero 1 _ _ a1, add_zero, add_zero] at e
      rw [hP1, Pi.sub_apply, e, L_zero 0 _ _ h0, sub_zero]
    · obtain ⟨r, rfl⟩ := ex_s h0
      rw [hP1, Pi.sub_apply, L_up, hv1, sub_self]
  obtain ⟨w0, hw0⟩ : ∃ w0 : Mon → k, P1 = L 1 w0 := ⟨_, L_div 1 P1 z1⟩
  have hP : P = L 0 v1 + L 1 w0 := by rw [← hw0, hP1]; abel
  have h2 : L 0 (Q + L 2 v1) + L 1 (R + L 2 w0) = 0 := by
    rw [hP] at h
    rw [← h]
    simp only [map_add]
    rw [L_comm 2 0 v1, L_comm 2 1 w0]
    abel
  have z2 : ∀ q : Mon, q 1 = 0 → (Q + L 2 v1) q = 0 := by
    intro q hq
    have e := congrFun h2 (q + s 0)
    have a1 : (q + s 0) 1 = 0 := by rw [s_ne q (by decide)]; exact hq
    rw [Pi.add_apply, L_up, L_zero 1 _ _ a1, add_zero] at e
    exact e
  obtain ⟨v2, hv2⟩ : ∃ v2 : Mon → k, Q + L 2 v1 = L 1 v2 := ⟨_, L_div 1 _ z2⟩
  have h3 : L 1 (L 0 v2 + (R + L 2 w0)) = L 1 0 := by
    rw [map_zero, ← h2, hv2, map_add, L_comm 0 1 v2]
  have h4 : L 0 v2 + (R + L 2 w0) = 0 := L_inj 1 h3
  refine ⟨![-w0, v1, v2], ?_, ?_, ?_⟩
  · show L 0 v1 - L 1 (-w0) = P
    rw [hP, map_neg]; abel
  · show L 1 v2 - L 2 v1 = Q
    rw [← hv2]; abel
  · show L 2 (-w0) - L 0 v2 = R
    have : R = -(L 0 v2) - L 2 w0 := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h4]; abel
    rw [this, map_neg]; abel
end

theorem glue {T : Type} [Zero T] (i : ℕ) (g : Fin 3 → Mon → T)
    (h : ∀ q : Mon, sz q + 1 = i → ∀ a b, g a (q + s b) = g b (q + s a)) :
    ∃ t : Mon → T, ∀ p, sz p = i → ∀ a, t (p + s a) = g a p := by
  classical
  refine ⟨fun m => if hm : ∃ x : Fin 3 × Mon, sz x.2 = i ∧ m = x.2 + s x.1 then
    g hm.choose.1 hm.choose.2 else 0, ?_⟩
  intro p hp a
  have hm : ∃ x : Fin 3 × Mon, sz x.2 = i ∧ p + s a = x.2 + s x.1 := ⟨(a, p), hp, rfl⟩
  show (if hm : ∃ x : Fin 3 × Mon, sz x.2 = i ∧ p + s a = x.2 + s x.1 then
    g hm.choose.1 hm.choose.2 else 0) = g a p
  rw [dif_pos hm]
  obtain ⟨h1, h2⟩ := hm.choose_spec
  generalize hm.choose = x at h1 h2
  obtain ⟨b, p'⟩ := x
  show g b p' = g a p
  change sz p' = i at h1
  change p + s a = p' + s b at h2
  by_cases hab : a = b
  · subst hab
    rw [s_cancel h2]
  · obtain ⟨q, hq, hq'⟩ := s_two hab h2
    subst hq hq'
    exact h q (by rw [← h1, sz_s]) b a

section
variable {k : Type} [CommRing k]

/-- The line bundles on the plane have no first cohomology, in coordinates. -/
theorem rec3 : ∀ (i : ℕ) (P Q R : Mon → Mon → k),
    (∀ p, sz p + 1 = i → L 2 (P p) + L 0 (Q p) + L 1 (R p) = 0) →
    (∀ q, sz q + 2 = i → P (q + s 2) + Q (q + s 0) + R (q + s 1) = 0) →
    ∃ t : Mon → Mon → k, ∀ p, sz p + 1 = i →
      L 0 (t (p + s 1)) - L 1 (t (p + s 0)) = P p ∧
      L 1 (t (p + s 2)) - L 2 (t (p + s 1)) = Q p ∧
      L 2 (t (p + s 0)) - L 0 (t (p + s 2)) = R p := by
  intro i
  induction i with
  | zero =>
    intro P Q R _ _
    exact ⟨0, fun p hp => absurd hp (Nat.succ_ne_zero _)⟩
  | succ i ih =>
    intro P Q R hX hR
    have hu : ∀ p, ∃ u : Fin 3 → Mon → k, sz p = i → (L 0 (u 1) - L 1 (u 0) = P p ∧
        L 1 (u 2) - L 2 (u 1) = Q p ∧ L 2 (u 0) - L 0 (u 2) = R p) := by
      intro p
      by_cases hp : sz p = i
      · obtain ⟨u, hu⟩ := koszul (P p) (Q p) (R p) (hX p (by rw [hp]))
        exact ⟨u, fun _ => hu⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose u hu using hu
    obtain ⟨v, hv⟩ := ih (fun q => u (q + s 1) 0 - u (q + s 0) 1)
      (fun q => u (q + s 2) 1 - u (q + s 1) 2) (fun q => u (q + s 0) 2 - u (q + s 2) 0)
      (by
        intro q hq
        have e0 := (hu (q + s 0) (by rw [sz_s, hq])).2.1
        have e1 := (hu (q + s 1) (by rw [sz_s, hq])).2.2
        have e2 := (hu (q + s 2) (by rw [sz_s, hq])).1
        have e := hR q (by omega)
        rw [← e0, ← e1, ← e2] at e
        rw [← e]
        simp only [map_sub]
        abel)
      (by
        intro q _
        show (u (q + s 2 + s 1) 0 - u (q + s 2 + s 0) 1) +
          (u (q + s 0 + s 2) 1 - u (q + s 0 + s 1) 2) +
          (u (q + s 1 + s 0) 2 - u (q + s 1 + s 2) 0) = 0
        rw [s_comm q 2 1, s_comm q 2 0, s_comm q 1 0]
        abel)
    obtain ⟨t, ht⟩ := glue i (fun a p => u p a - L a (v p)) (by
      intro q hq a b
      obtain ⟨e0, e1, e2⟩ := hv q hq
      have f0 : u (q + s 1) 0 - L 0 (v (q + s 1)) = u (q + s 0) 1 - L 1 (v (q + s 0)) := by
        rw [sub_eq_sub_iff_sub_eq_sub]; exact e0.symm
      have f1 : u (q + s 2) 1 - L 1 (v (q + s 2)) = u (q + s 1) 2 - L 2 (v (q + s 1)) := by
        rw [sub_eq_sub_iff_sub_eq_sub]; exact e1.symm
      have f2 : u (q + s 0) 2 - L 2 (v (q + s 0)) = u (q + s 2) 0 - L 0 (v (q + s 2)) := by
        rw [sub_eq_sub_iff_sub_eq_sub]; exact e2.symm
      fin_cases a <;> fin_cases b
      · rfl
      · exact f0
      · exact f2.symm
      · exact f0.symm
      · rfl
      · exact f1
      · exact f2
      · exact f1.symm
      · rfl)
    refine ⟨t, fun p hp => ?_⟩
    have hp' : sz p = i := by omega
    obtain ⟨e0, e1, e2⟩ := hu p hp'
    rw [ht p hp' 0, ht p hp' 1, ht p hp' 2, ← e0, ← e1, ← e2]
    simp only [map_sub]
    rw [L_comm 1 0, L_comm 2 1, L_comm 2 0]
    refine ⟨by abel, by abel, by abel⟩

/-- Every cocycle is a coboundary (three levels, no grading in the second variable). -/
theorem key (i : ℕ) (α β : Fin 3 → Mon → Mon → k)
    (h : ∀ p, sz p = i → ∀ a b,
      β a (p + s b) + L a (α b p) = β b (p + s a) + L b (α a p)) :
    ∃ t0 t1 t2 : Mon → Mon → k,
      (∀ p, sz p = i → ∀ a, α a p = L a (t0 p) - t1 (p + s a)) ∧
      (∀ p, sz p = i + 1 → ∀ a, β a p = L a (t1 p) - t2 (p + s a)) := by
  obtain ⟨t0, h0⟩ := rec3 i (fun p => α 0 (p + s 1) - α 1 (p + s 0))
    (fun p => α 1 (p + s 2) - α 2 (p + s 1)) (fun p => α 2 (p + s 0) - α 0 (p + s 2))
    (by
      intro p hp
      have a0 := h (p + s 0) (by rw [sz_s, hp]) 1 2
      have a1 := h (p + s 1) (by rw [sz_s, hp]) 2 0
      have a2 := h (p + s 2) (by rw [sz_s, hp]) 0 1
      rw [s_comm p 0 2, s_comm p 0 1] at a0
      rw [s_comm p 1 2] at a1
      simp only [map_sub]
      have b0 := eq_sub_of_add_eq' a0
      have b1 := eq_sub_of_add_eq' a1
      have b2 := eq_sub_of_add_eq' a2
      rw [b0, b1, b2]
      abel)
    (by
      intro q _
      show (α 0 (q + s 2 + s 1) - α 1 (q + s 2 + s 0)) + (α 1 (q + s 0 + s 2) - α 2 (q + s 0 + s 1))
        + (α 2 (q + s 1 + s 0) - α 0 (q + s 1 + s 2)) = 0
      rw [s_comm q 2 1, s_comm q 2 0, s_comm q 1 0]
      abel)
  obtain ⟨t1, h1⟩ := glue i (fun a p => L a (t0 p) - α a p) (by
    intro q hq a b
    obtain ⟨e0, e1, e2⟩ := h0 q hq
    have f0 : L 0 (t0 (q + s 1)) - α 0 (q + s 1) = L 1 (t0 (q + s 0)) - α 1 (q + s 0) := by
      rw [sub_eq_sub_iff_sub_eq_sub]; exact e0
    have f1 : L 1 (t0 (q + s 2)) - α 1 (q + s 2) = L 2 (t0 (q + s 1)) - α 2 (q + s 1) := by
      rw [sub_eq_sub_iff_sub_eq_sub]; exact e1
    have f2 : L 2 (t0 (q + s 0)) - α 2 (q + s 0) = L 0 (t0 (q + s 2)) - α 0 (q + s 2) := by
      rw [sub_eq_sub_iff_sub_eq_sub]; exact e2
    fin_cases a <;> fin_cases b
    · rfl
    · exact f0
    · exact f2.symm
    · exact f0.symm
    · rfl
    · exact f1
    · exact f2
    · exact f1.symm
    · rfl)
  obtain ⟨t2, h2⟩ := glue (i + 1) (fun a p => L a (t1 p) - β a p) (by
    intro q hq a b
    have hq' : sz q = i := by omega
    show L a (t1 (q + s b)) - β a (q + s b) = L b (t1 (q + s a)) - β b (q + s a)
    rw [h1 q hq' b, h1 q hq' a, map_sub, map_sub, L_comm b a (t0 q)]
    have e := h q hq' a b
    rw [sub_sub, sub_sub, add_comm (L a (α b q)), add_comm (L b (α a q)), e])
  refine ⟨t0, t1, t2, fun p hp a => ?_, fun p hp a => ?_⟩
  · rw [h1 p hp a]; abel
  · rw [h2 p hp a]; abel
end

end SBRICK

/-! Definitions: R acts on the big space `F`, the modules are R-submodules of `F`. -/
namespace SBRICK

/-- coordinates: left level, left monomial, right level, right monomial -/
def F (k : Type) := Fin 3 → Mon → Fin 3 → Mon → k

/-- `b a μ` : left arrow path from level `a` to level `b`; `c d ν` : right path, source level `d`, target `c`. -/
structure Ix where
  (b a : Fin 3) (μ : Mon) (c d : Fin 3) (ν : Mon)
  hl : a.val + sz μ = b.val
  hr : c.val + sz ν = d.val

variable (k : Type) [Field k]

instance decLe (μ q : Mon) : Decidable (μ ≤ q) := inferInstanceAs (Decidable (∀ c, μ c ≤ q c))

/- `F` is a `def`, so that the instance search never goes through the function types. -/
instance instF1 : AddCommGroup (F k) := inferInstanceAs (AddCommGroup (Fin 3 → Mon → Fin 3 → Mon → k))

instance instF2 : Module k (F k) := inferInstanceAs (Module k (Fin 3 → Mon → Fin 3 → Mon → k))

@[simp] theorem F_add (f g : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    (f + g) l q l' r = f l q l' r + g l q l' r := rfl

@[simp] theorem F_smul (t : k) (f : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    (t • f) l q l' r = t * f l q l' r := rfl

def U (x : Ix) : Module.End k (F k) where
  toFun f := fun l q l' r => if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) else 0
  map_add' f g := by
    funext l q l' r
    show (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) + g x.a (q - x.μ) x.d (r + x.ν) else 0) =
      (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) else 0) +
        (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then g x.a (q - x.μ) x.d (r + x.ν) else 0)
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' t f := by
    funext l q l' r
    show (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then t * f x.a (q - x.μ) x.d (r + x.ν) else 0) =
      t * (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) else 0)
    split_ifs
    · rfl
    · exact (mul_zero t).symm

theorem sz_add (m n : Mon) : sz (m + n) = sz m + sz n := by
  simp only [sz, Pi.add_apply]
  omega

theorem sz_sub {m q : Mon} (h : m ≤ q) : sz (q - m) + sz m = sz q := by
  have h0 : m 0 ≤ q 0 := h 0
  have h1 : m 1 ≤ q 1 := h 1
  have h2 : m 2 ≤ q 2 := h 2
  simp only [sz, Pi.sub_apply]
  omega

theorem lt_of_sz {m : Mon} (h : sz m ≤ 2) (i : Fin 3) : m i < 3 := by
  unfold sz at h
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;> omega

theorem Ix.mu_le (x : Ix) : sz x.μ ≤ 2 := by
  have h := x.hl
  have hb := x.b.isLt
  omega

theorem Ix.nu_le (x : Ix) : sz x.ν ≤ 2 := by
  have h := x.hr
  have hb := x.d.isLt
  omega

theorem ix_finite : Finite Ix := by
  let φ : Ix → Fin 3 × Fin 3 × (Fin 3 → Fin 3) × Fin 3 × Fin 3 × (Fin 3 → Fin 3) := fun x =>
    (x.b, x.a, fun i => ⟨x.μ i, lt_of_sz x.mu_le i⟩, x.c, x.d, fun i => ⟨x.ν i, lt_of_sz x.nu_le i⟩)
  refine Finite.of_injective φ ?_
  rintro ⟨b, a, μ, c, d, ν, hl, hr⟩ ⟨b', a', μ', c', d', ν', hl', hr'⟩ h
  generalize hx : φ ⟨b, a, μ, c, d, ν, hl, hr⟩ = X at h
  generalize hy : φ ⟨b', a', μ', c', d', ν', hl', hr'⟩ = Y at h
  subst h
  have e1 : b = b' := (show b = X.1 by rw [← hx]).trans (show X.1 = b' by rw [← hy])
  have e2 : a = a' := (show a = X.2.1 by rw [← hx]).trans (show X.2.1 = a' by rw [← hy])
  have e3 : μ = μ' := funext fun i =>
    (show μ i = (X.2.2.1 i).val by rw [← hx]).trans (show (X.2.2.1 i).val = μ' i by rw [← hy])
  have e4 : c = c' := (show c = X.2.2.2.1 by rw [← hx]).trans
    (show X.2.2.2.1 = c' by rw [← hy])
  have e5 : d = d' := (show d = X.2.2.2.2.1 by rw [← hx]).trans
    (show X.2.2.2.2.1 = d' by rw [← hy])
  have e6 : ν = ν' := funext fun i =>
    (show ν i = (X.2.2.2.2.2 i).val by rw [← hx]).trans
      (show (X.2.2.2.2.2 i).val = ν' i by rw [← hy])
  subst e1 e2 e3 e4 e5 e6
  rfl

theorem F_ext {f g : F k} (h : ∀ l q l' r, f l q l' r = g l q l' r) : f = g := by
  funext l q l' r
  exact h l q l' r

theorem F_sum {ι : Type} (S : Finset ι) (g : ι → F k) (l : Fin 3) (q : Mon) (l' : Fin 3)
    (r : Mon) : (∑ p ∈ S, g p) l q l' r = ∑ p ∈ S, g p l q l' r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

theorem U_apply (x : Ix) (f : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    U k x f l q l' r =
      if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) else 0 := rfl

/-- the product of the left and the right idempotent -/
def ee (b c : Fin 3) : Ix := ⟨b, b, 0, c, c, 0, by simp [sz], by simp [sz]⟩

theorem ee_apply (b c : Fin 3) (f : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    U k (ee b c) f l q l' r = if l = b ∧ l' = c then f l q l' r else 0 := by
  rw [U_apply]
  by_cases h : l = b ∧ l' = c
  · have h1 : l = (ee b c).b ∧ l' = (ee b c).c ∧ (ee b c).μ ≤ q :=
      ⟨h.1, h.2, fun i => Nat.zero_le _⟩
    rw [if_pos h, if_pos h1]
    have e1 : q - 0 = q := funext fun _ => rfl
    have e2 : r + 0 = r := funext fun _ => rfl
    show f b (q - 0) c (r + 0) = f l q l' r
    rw [e1, e2, h.1, h.2]
  · have h1 : ¬ (l = (ee b c).b ∧ l' = (ee b c).c ∧ (ee b c).μ ≤ q) := fun h' => h ⟨h'.1, h'.2.1⟩
    rw [if_neg h, if_neg h1]

theorem U_one : (1 : Module.End k (F k)) ∈ Submodule.span k (Set.range (U k)) := by
  have h : (1 : Module.End k (F k)) = ∑ b : Fin 3, ∑ c : Fin 3, U k (ee b c) := by
    refine LinearMap.ext fun f => F_ext k fun l q l' r => ?_
    have E : (∑ b : Fin 3, ∑ c : Fin 3, U k (ee b c)) f l q l' r =
        ∑ b : Fin 3, ∑ c : Fin 3, if l = b ∧ l' = c then f l q l' r else 0 := by
      rw [LinearMap.sum_apply, F_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [LinearMap.sum_apply, F_sum]
      exact Finset.sum_congr rfl fun c _ => ee_apply k b c f l q l' r
    rw [E]
    show f l q l' r = _
    symm
    refine (Finset.sum_eq_single l (fun b _ hb => Finset.sum_eq_zero fun c _ =>
      if_neg (fun h => hb h.1.symm)) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    refine (Finset.sum_eq_single l' (fun c _ hc => if_neg (fun h => hc h.2.symm))
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    exact if_pos ⟨rfl, rfl⟩
  rw [h]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ =>
    Submodule.subset_span ⟨ee b c, rfl⟩

theorem U_mul (x y : Ix) : U k x * U k y ∈ Submodule.span k (Set.range (U k)) := by
  by_cases hxy : x.a = y.b ∧ x.d = y.c
  · obtain ⟨h1, h2⟩ := hxy
    refine Submodule.subset_span ⟨⟨x.b, y.a, x.μ + y.μ, x.c, y.d, x.ν + y.ν, ?_, ?_⟩, ?_⟩
    · have e1 := x.hl
      have e2 := y.hl
      rw [h1] at e1
      rw [sz_add]
      omega
    · have e1 := x.hr
      have e2 := y.hr
      rw [h2] at e1
      rw [sz_add]
      omega
    · refine LinearMap.ext fun f => F_ext k fun l q l' r => ?_
      rw [Module.End.mul_apply, U_apply, U_apply, U_apply]
      show (if l = x.b ∧ l' = x.c ∧ x.μ + y.μ ≤ q then
        f y.a (q - (x.μ + y.μ)) y.d (r + (x.ν + y.ν)) else 0) = _
      by_cases h : l = x.b ∧ l' = x.c ∧ x.μ ≤ q
      · rw [if_pos h]
        by_cases h' : y.μ ≤ q - x.μ
        · have h3 : x.μ + y.μ ≤ q := fun i => by
            have a1 : x.μ i ≤ q i := h.2.2 i
            have a2 : y.μ i ≤ q i - x.μ i := h' i
            show x.μ i + y.μ i ≤ q i
            omega
          have h4 : q - (x.μ + y.μ) = q - x.μ - y.μ := funext fun i => (Nat.sub_sub _ _ _).symm
          have c1 : l = x.b ∧ l' = x.c ∧ x.μ + y.μ ≤ q := ⟨h.1, h.2.1, h3⟩
          have c2 : x.a = y.b ∧ x.d = y.c ∧ y.μ ≤ q - x.μ := ⟨h1, h2, h'⟩
          rw [if_pos c1, if_pos c2, h4, add_assoc]
        · have c1 : ¬ (l = x.b ∧ l' = x.c ∧ x.μ + y.μ ≤ q) := by
            intro h3
            refine h' fun i => ?_
            have a1 : x.μ i + y.μ i ≤ q i := h3.2.2 i
            show y.μ i ≤ q i - x.μ i
            omega
          have c2 : ¬ (x.a = y.b ∧ x.d = y.c ∧ y.μ ≤ q - x.μ) := fun h3 => h' h3.2.2
          rw [if_neg c1, if_neg c2]
      · have c1 : ¬ (l = x.b ∧ l' = x.c ∧ x.μ + y.μ ≤ q) := by
          intro h3
          refine h ⟨h3.1, h3.2.1, fun i => ?_⟩
          have a1 : x.μ i + y.μ i ≤ q i := h3.2.2 i
          show x.μ i ≤ q i
          omega
        rw [if_neg h, if_neg c1]
  · have h0 : U k x * U k y = 0 := by
      refine LinearMap.ext fun f => F_ext k fun l q l' r => ?_
      rw [Module.End.mul_apply, U_apply, U_apply]
      show _ = (0 : k)
      have c2 : ¬ (x.a = y.b ∧ x.d = y.c ∧ y.μ ≤ q - x.μ) := fun h3 => hxy ⟨h3.1, h3.2.1⟩
      rw [if_neg c2, ite_self]
    rw [h0]
    exact Submodule.zero_mem _

def RR : Subalgebra k (Module.End k (F k)) :=
  (Submodule.span k (Set.range (U k))).toSubalgebra (U_one k) (fun x y hx hy => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨y, rfl⟩ := hy; exact U_mul k x y
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h)

instance RR_fin : FiniteDimensional k (RR k) := by
  haveI := ix_finite
  exact Module.Finite.span_of_finite k (Set.finite_range (U k))

theorem U_mem (x : Ix) : U k x ∈ RR k := Submodule.subset_span ⟨x, rfl⟩

/-- the basis element of `RR` -/
def u (x : Ix) : RR k := ⟨U k x, U_mem k x⟩

/-- linear statements on `RR` are checked on the `u x` -/
theorem RR_induction {p : RR k → Prop} (hu : ∀ x, p (u k x)) (h0 : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (c : k) x, p x → p (c • x)) : ∀ r, p r := by
  rintro ⟨r, hr⟩
  have hr' : r ∈ Submodule.span k (Set.range (U k)) := hr
  induction hr' using Submodule.span_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact hu x
  | zero => exact h0
  | add x y hx hy h1 h2 => exact ha ⟨x, hx⟩ ⟨y, hy⟩ (h1 hx) (h2 hy)
  | smul c x hx h => exact hs c ⟨x, hx⟩ (h hx)

/-- `RR` acts on `F` (explicit instances: the search through the function types is too slow) -/
instance modRR : Module (RR k) (F k) := Module.compHom (F k) (RR k).val.toRingHom

/- the same action, found first: `Subalgebra` has its own action through `Module.End` -/
instance smulRR : SMul (RR k) (F k) := (modRR k).toSMul

theorem RR_smul (r : RR k) (f : F k) : r • f = r.1 f := rfl

instance towerRR : IsScalarTower k (RR k) (F k) := ⟨fun _ _ _ => rfl⟩

/-- support condition of `M i` : levels have total degree `i + level` -/
def Supp (i : ℕ) (f : F k) : Prop :=
  ∀ l q l' r, f l q l' r ≠ 0 → sz q = i + l.val ∧ sz r = i + l'.val

theorem U_supp (i : ℕ) (x : Ix) (f : F k) (hf : Supp k i f) : Supp k i (U k x f) := by
  intro l q l' r h
  rw [U_apply] at h
  by_cases hc : l = x.b ∧ l' = x.c ∧ x.μ ≤ q
  · rw [if_pos hc] at h
    obtain ⟨e1, e2⟩ := hf _ _ _ _ h
    obtain ⟨h1, h2, h3⟩ := hc
    have e3 := sz_sub h3
    have e4 := x.hl
    have e5 := x.hr
    rw [sz_add] at e2
    rw [h1, h2]
    constructor <;> omega
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The module `M i = End_k (V_i)`. -/
def MM (i : ℕ) : Submodule (RR k) (F k) where
  carrier := {f | Supp k i f}
  add_mem' {f g} hf hg l q l' r h := by
    by_cases h1 : f l q l' r = 0
    · refine hg l q l' r fun h2 => h ?_
      show f l q l' r + g l q l' r = 0
      rw [h1, h2, add_zero]
    · exact hf l q l' r h1
  zero_mem' l q l' r h := absurd rfl h
  smul_mem' c f hf := by
    have key : ∀ c : RR k, Supp k i (c.1 f) := by
      refine RR_induction k (fun x => U_supp k i x f hf) ?_ ?_ ?_
      · intro l q l' r h; exact absurd rfl h
      · intro x y hx hy l q l' r h
        by_cases h1 : x.1 f l q l' r = 0
        · refine hy l q l' r fun h2 => h ?_
          show x.1 f l q l' r + y.1 f l q l' r = 0
          rw [h1, h2, add_zero]
        · exact hx l q l' r h1
      · intro t x hx l q l' r h
        refine hx l q l' r fun h2 => h ?_
        show t * x.1 f l q l' r = 0
        rw [h2, mul_zero]
    exact key c

instance acMM (i : ℕ) : AddCommGroup (MM k i) := Submodule.addCommGroup (MM k i)

instance modMM (i : ℕ) : Module (RR k) (MM k i) := Submodule.module (MM k i)

instance smulMM (i : ℕ) : SMul (RR k) (MM k i) := (modMM k i).toSMul

instance modk (i : ℕ) : Module k (MM k i) := Submodule.module' (MM k i)

instance towerk (i : ℕ) : IsScalarTower k (RR k) (MM k i) := ⟨fun _ _ _ => Subtype.ext rfl⟩

theorem smul_val (i : ℕ) (r : RR k) (m : MM k i) : (r • m).1 = r.1 m.1 := rfl

theorem ksmul_val (i : ℕ) (c : k) (m : MM k i) : (c • m).1 = c • m.1 := rfl

/-- A member of `MM k i` is determined by finitely many coefficients. -/
def coefs (i : ℕ) : MM k i →ₗ[k]
    (Fin 3 × (Fin 3 → Fin (i + 3)) × Fin 3 × (Fin 3 → Fin (i + 3)) → k) where
  toFun f := fun t => f.1 t.1 (fun c => (t.2.1 c).val) t.2.2.1 (fun c => (t.2.2.2 c).val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sz_bound (i : ℕ) (l : Fin 3) (q : Mon) (h : sz q = i + l.val) (c : Fin 3) :
    q c < i + 3 := by
  have hl := l.isLt
  have h' : q 0 + q 1 + q 2 = i + l.val := h
  fin_cases c
  · show q 0 < i + 3
    omega
  · show q 1 < i + 3
    omega
  · show q 2 < i + 3
    omega

theorem coefs_inj (i : ℕ) : Function.Injective (coefs k i) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  refine Subtype.ext ?_
  show f.1 = 0
  funext l q l' r
  by_contra hne
  have hS : Supp k i f.1 := f.2
  obtain ⟨h1, h2⟩ := hS l q l' r hne
  exact hne (congrFun hf (l, (fun c => ⟨q c, sz_bound i l q h1 c⟩), l',
    (fun c => ⟨r c, sz_bound i l' r h2 c⟩)))

theorem MM_fin (i : ℕ) : Module.Finite (RR k) (MM k i) := by
  haveI : Module.Finite k (MM k i) := Module.Finite.of_injective (coefs k i) (coefs_inj k i)
  exact Module.Finite.of_restrictScalars_finite k (RR k) (MM k i)

theorem MM_nontrivial (i : ℕ) : Nontrivial (MM k i) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : Mon, sz m = i := ⟨fun c => if c = 0 then i else 0, by simp [sz]⟩
  let δ : F k := fun l q l' r => if l = 0 ∧ q = m ∧ l' = 0 ∧ r = m then 1 else 0
  have hδ : Supp k i δ := by
    intro l q l' r h
    have h1 : l = 0 ∧ q = m ∧ l' = 0 ∧ r = m := by
      by_contra h2
      exact h (if_neg h2)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    exact ⟨hm, hm⟩
  refine nontrivial_of_ne (⟨δ, hδ⟩ : MM k i) 0 fun h => ?_
  have h1 : δ = 0 := congrArg Subtype.val h
  have h2 : δ 0 m 0 m = 0 := congrArg (fun f : F k => f 0 m 0 m) h1
  have h3 : δ 0 m 0 m = 1 := if_pos ⟨rfl, rfl, rfl, rfl⟩
  rw [h3] at h2
  exact one_ne_zero h2

namespace P4

/-! ### P4: homomorphisms between the modules -/

section Comb
variable {k : Type} [CommRing k] {i : ℕ} {G : Mon → Mon → k}

theorem sz_sone (a : Fin 3) : sz (s a) = 1 := by
  have h := sz_s 0 a
  rw [zero_add] at h
  exact h

theorem sz_add (p q : Mon) : sz (p + q) = sz p + sz q := by
  show (p 0 + q 0) + (p 1 + q 1) + (p 2 + q 2) = (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2)
  omega

theorem mv (h : ∀ π : Mon, sz π + 1 = i → ∀ a b, L a (G (π + s b)) = L b (G (π + s a)))
    {π : Mon} (hπ : sz π + 1 = i) (q : Mon) (a b : Fin 3) :
    G (π + s b) (q + s b) = G (π + s a) (q + s a) := by
  have e := congrFun (h π hπ a b) (q + s b + s a)
  rw [L_up a (G (π + s b)) (q + s b), s_comm q b a, L_up b (G (π + s a)) (q + s a)] at e
  exact e

theorem mz (h : ∀ π : Mon, sz π + 1 = i → ∀ a b, L a (G (π + s b)) = L b (G (π + s a)))
    {π : Mon} (hπ : sz π + 1 = i) (q : Mon) (b : Fin 3) (hq : q b = 0) : G (π + s b) q = 0 := by
  obtain ⟨a, hab⟩ := exists_ne b
  have e := congrFun (h π hπ a b) (q + s a)
  rw [L_up a (G (π + s b)) q, L_zero b _ _ ((s_ne q hab.symm).trans hq)] at e
  exact e

theorem van (h : ∀ π : Mon, sz π + 1 = i → ∀ a b, L a (G (π + s b)) = L b (G (π + s a)))
    (b : Fin 3) (n : ℕ) : ∀ p q : Mon, sz p = i → p b = n → q b < n → G p q = 0 := by
  induction n with
  | zero => intro p q _ _ h3; exact absurd h3 (Nat.not_lt_zero _)
  | succ n ih =>
    intro p q h1 h2 h3
    obtain ⟨π, rfl⟩ := ex_s (m := p) (a := b) (by omega)
    have hπ : sz π + 1 = i := by rw [← h1, sz_s]
    by_cases hq : q b = 0
    · exact mz h hπ q b hq
    · obtain ⟨q', rfl⟩ := ex_s hq
      obtain ⟨a, hab⟩ := exists_ne b
      rw [s_self] at h2 h3
      rw [mv h hπ q' a b]
      refine ih _ _ (by rw [sz_s, hπ]) ?_ ?_
      · rw [s_ne π hab.symm]; omega
      · rw [s_ne q' hab.symm]; omega

theorem offdiag (h : ∀ π : Mon, sz π + 1 = i → ∀ a b, L a (G (π + s b)) = L b (G (π + s a)))
    {p q : Mon} (hp : sz p = i) (hq : sz q ≤ i) (hpq : p ≠ q) : G p q = 0 := by
  have hb : ∃ b, q b < p b := by
    by_contra hc
    have hc' : ∀ b, p b ≤ q b := fun b => by
      by_contra h'
      exact hc ⟨b, by omega⟩
    apply hpq
    have h0 := hc' 0
    have h1 := hc' 1
    have h2 := hc' 2
    have h3 : p 0 + p 1 + p 2 = i := hp
    have h4 : q 0 + q 1 + q 2 ≤ i := hq
    have e0 : p 0 = q 0 := by omega
    have e1 : p 1 = q 1 := by omega
    have e2 : p 2 = q 2 := by omega
    funext b
    fin_cases b
    · exact e0
    · exact e1
    · exact e2
  obtain ⟨b, hb⟩ := hb
  exact van h b (p b) p q hp rfl hb

/-- the power of the first variable -/
def o (n : ℕ) : Mon := fun x => if x = 0 then n else 0

theorem sz_o (n : ℕ) : sz (o n) = n := by
  show n + 0 + 0 = n
  omega

theorem diag_o (h : ∀ π : Mon, sz π + 1 = i → ∀ a b, L a (G (π + s b)) = L b (G (π + s a)))
    (n : ℕ) : ∀ p : Mon, p 1 + p 2 = n → sz p = i → G p p = G (o i) (o i) := by
  induction n with
  | zero =>
    intro p h1 h2
    have h3 : p 0 + p 1 + p 2 = i := h2
    have e0 : p 0 = i := by omega
    have e1 : p 1 = 0 := by omega
    have e2 : p 2 = 0 := by omega
    have e : p = o i := by
      funext b
      fin_cases b
      · exact e0
      · exact e1
      · exact e2
    rw [e]
  | succ n ih =>
    intro p h1 h2
    by_cases hp : p 1 = 0
    · have hp2 : p 2 ≠ 0 := by omega
      obtain ⟨π, rfl⟩ := ex_s hp2
      have hπ : sz π + 1 = i := by rw [← h2, sz_s]
      rw [mv h hπ π 0 2]
      refine ih _ ?_ (by rw [sz_s, hπ])
      rw [s_ne π (by decide), s_self] at h1
      rw [s_ne π (by decide), s_ne π (by decide)]
      omega
    · obtain ⟨π, rfl⟩ := ex_s hp
      have hπ : sz π + 1 = i := by rw [← h2, sz_s]
      rw [mv h hπ π 0 1]
      refine ih _ ?_ (by rw [sz_s, hπ])
      rw [s_self, s_ne π (by decide)] at h1
      rw [s_ne π (by decide), s_ne π (by decide)]
      omega

theorem split_mon (n : ℕ) : ∀ (i : ℕ) (q : Mon), sz q = i + n →
    ∃ p μ : Mon, q = p + μ ∧ sz μ = n ∧ sz p = i := by
  induction n with
  | zero => intro i q h; exact ⟨q, 0, (add_zero q).symm, rfl, h⟩
  | succ n ih =>
    intro i q h
    obtain ⟨p, μ, h1, h2, h3⟩ := ih (i + 1) q (by omega)
    have hb : ∃ b, p b ≠ 0 := by
      by_contra hc
      have hc' : ∀ b, p b = 0 := fun b => by
        by_contra h'
        exact hc ⟨b, h'⟩
      have h4 : p 0 + p 1 + p 2 = i + 1 := h3
      rw [hc' 0, hc' 1, hc' 2] at h4
      omega
    obtain ⟨b, hb⟩ := hb
    obtain ⟨π, rfl⟩ := ex_s hb
    rw [sz_s] at h3
    refine ⟨π, μ + s b, ?_, by rw [sz_s, h2], by omega⟩
    rw [h1, add_assoc, add_comm (s b) μ]

end Comb

/-- sums of coefficient functions are taken pointwise -/
theorem F_sum {ι : Type} (S : Finset ι) (f : ι → F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    (∑ x ∈ S, f x) l q l' r = ∑ x ∈ S, f x l q l' r := by
  let e : F k →+ k :=
    { toFun := fun f => f l q l' r
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e f S

theorem val_sum {ι : Type} {i : ℕ} (S : Finset ι) (f : ι → MM k i) :
    (∑ x ∈ S, f x).1 = ∑ x ∈ S, (f x).1 := by
  let e : MM k i →+ F k :=
    { toFun := fun m => m.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e f S

theorem act0 {i : ℕ} (r : RR k) : r • (0 : MM k i) = 0 := Subtype.ext (LinearMap.map_zero r.1)

/-- the basis function at one point -/
def dlt (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) : F k :=
  fun m p m' t => if m = l ∧ p = q ∧ m' = l' ∧ t = r then 1 else 0

theorem supp_dlt (i : ℕ) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    Supp k i (dlt k l q l' r) ↔ sz q = i + l.val ∧ sz r = i + l'.val := by
  constructor
  · intro h
    refine h l q l' r ?_
    show (if l = l ∧ q = q ∧ l' = l' ∧ r = r then (1 : k) else 0) ≠ 0
    rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
    exact one_ne_zero
  · intro h m p m' t hne
    have hc : m = l ∧ p = q ∧ m' = l' ∧ t = r := by
      by_contra hc
      exact hne (if_neg hc)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    exact h

open Classical in
/-- the basis function as an element of `M i` (or `0`) -/
noncomputable def dd (i : ℕ) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) : MM k i :=
  if h : Supp k i (dlt k l q l' r) then ⟨dlt k l q l' r, h⟩ else 0

theorem dd_val {i : ℕ} {l : Fin 3} {q : Mon} {l' : Fin 3} {r : Mon}
    (h1 : sz q = i + l.val) (h2 : sz r = i + l'.val) :
    (dd k i l q l' r).1 = dlt k l q l' r := by
  rw [dd, dif_pos ((supp_dlt k i l q l' r).2 ⟨h1, h2⟩)]

theorem dd_zero {i : ℕ} {l : Fin 3} {q : Mon} {l' : Fin 3} {r : Mon}
    (h : ¬ (sz q = i + l.val ∧ sz r = i + l'.val)) : dd k i l q l' r = 0 := by
  rw [dd, dif_neg (fun h' => h ((supp_dlt k i l q l' r).1 h'))]

theorem u_val {i : ℕ} (x : Ix) (m : MM k i) : (u k x • m).1 = U k x m.1 := rfl

theorem U_eval (x : Ix) (f : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    U k x f l q l' r =
      if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then f x.a (q - x.μ) x.d (r + x.ν) else 0 := rfl

theorem sub_iff {μ p q : Mon} (h : μ ≤ p) : p - μ = q ↔ p = q + μ := by
  constructor
  · intro e
    funext c
    have h1 := congrFun e c
    have h2 : μ c ≤ p c := h c
    have h3 : p c - μ c = q c := h1
    show p c = q c + μ c
    omega
  · intro e
    funext c
    have h1 := congrFun e c
    have h3 : p c = q c + μ c := h1
    show p c - μ c = q c
    omega

theorem U_dlt (x : Ix) (q r : Mon) :
    U k x (dlt k x.a q x.d (r + x.ν)) = dlt k x.b (q + x.μ) x.c r := by
  funext m p m' t
  rw [U_eval]
  show (if m = x.b ∧ m' = x.c ∧ x.μ ≤ p then
      (if x.a = x.a ∧ p - x.μ = q ∧ x.d = x.d ∧ t + x.ν = r + x.ν then (1 : k) else 0) else 0) =
    if m = x.b ∧ p = q + x.μ ∧ m' = x.c ∧ t = r then 1 else 0
  by_cases h : m = x.b ∧ p = q + x.μ ∧ m' = x.c ∧ t = r
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hle : x.μ ≤ p := by
      rw [h2]
      intro c
      exact Nat.le_add_left _ _
    rw [if_pos ⟨h1, h3, hle⟩, if_pos ⟨rfl, (sub_iff hle).2 h2, rfl, by rw [h4]⟩,
      if_pos ⟨h1, h2, h3, h4⟩]
  · rw [if_neg h]
    by_cases h' : m = x.b ∧ m' = x.c ∧ x.μ ≤ p
    · rw [if_pos h', if_neg]
      rintro ⟨-, h2, -, h4⟩
      exact h ⟨h'.1, (sub_iff h'.2.2).1 h2, h'.2.1, add_right_cancel h4⟩
    · rw [if_neg h']

theorem act (i : ℕ) (x : Ix) (q r : Mon) :
    u k x • dd k i x.a q x.d (r + x.ν) = dd k i x.b (q + x.μ) x.c r := by
  have hl := x.hl
  have hr := x.hr
  by_cases h : sz q = i + x.a.val ∧ sz (r + x.ν) = i + x.d.val
  · have h2 := h.2
    rw [sz_add] at h2
    apply Subtype.ext
    rw [u_val, dd_val k h.1 h.2, U_dlt, dd_val k (by rw [sz_add]; omega) (by omega)]
  · have hn : ¬ (sz (q + x.μ) = i + x.b.val ∧ sz r = i + x.c.val) := by
      rintro ⟨h1, h2⟩
      rw [sz_add] at h1
      exact h ⟨by omega, by rw [sz_add]; omega⟩
    rw [dd_zero k h, act0, dd_zero k hn]

theorem act_zero (i : ℕ) (x : Ix) (q r : Mon) (h : ∀ t : Mon, t + x.ν ≠ r) :
    u k x • dd k i x.a q x.d r = 0 := by
  by_cases h' : sz q = i + x.a.val ∧ sz r = i + x.d.val
  · apply Subtype.ext
    rw [u_val, dd_val k h'.1 h'.2]
    funext m p m' t
    rw [U_eval]
    have h3 : dlt k x.a q x.d r x.a (p - x.μ) x.d (t + x.ν) = 0 := if_neg fun h4 => h t h4.2.2.2
    rw [h3, ite_self]
    rfl
  · rw [dd_zero k h', act0]

/-- left multiplication by a variable, from level `0` to level `1` -/
def xl (a : Fin 3) : Ix := ⟨1, 0, s a, 2, 2, 0, by rw [sz_sone]; rfl, rfl⟩

/-- right multiplication by a variable, from level `2` to level `1` -/
def xr (b : Fin 3) : Ix := ⟨0, 0, 0, 1, 2, s b, rfl, by rw [sz_sone]; rfl⟩

/-- the idempotent of the levels `0` and `2` -/
def xe : Ix := ⟨0, 0, 0, 2, 2, 0, rfl, rfl⟩

theorem s_le (a : Fin 3) (q : Mon) : s a ≤ q ↔ q a ≠ 0 := by
  constructor
  · intro h
    have h1 : s a a ≤ q a := h a
    have h2 : s a a = 1 := by simp [s]
    omega
  · intro h
    obtain ⟨r, rfl⟩ := ex_s h
    intro c
    exact Nat.le_add_left _ _

variable {k}

theorem xl_eval {j : ℕ} (a : Fin 3) (m : MM k j) (q r : Mon) :
    (u k (xl a) • m).1 1 q 2 r = L a (fun q => m.1 0 q 2 r) q := by
  show (if (1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2 ∧ s a ≤ q then m.1 0 (q - s a) 2 (r + 0) else 0) =
    if q a = 0 then 0 else m.1 0 (q - s a) 2 r
  by_cases h : q a = 0
  · rw [if_pos h, if_neg fun h' => (s_le a q).1 h'.2.2 h]
  · rw [if_neg h, if_pos ⟨rfl, rfl, (s_le a q).2 h⟩, add_zero]

theorem xr_eval {j : ℕ} (b : Fin 3) (m : MM k j) (q r : Mon) :
    (u k (xr b) • m).1 0 q 1 r = m.1 0 q 2 (r + s b) := by
  show (if (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∧ (0 : Mon) ≤ q then
    m.1 0 (q - 0) 2 (r + s b) else 0) = _
  rw [if_pos ⟨rfl, rfl, fun c => Nat.zero_le _⟩]
  rfl

theorem left_rel {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) (r0 r π : Mon) (a b : Fin 3) :
    L a (fun q => (φ (dd k i 0 (π + s b) 2 r0)).1 0 q 2 r) =
      L b (fun q => (φ (dd k i 0 (π + s a) 2 r0)).1 0 q 2 r) := by
  have e : ∀ a b : Fin 3, L a (fun q => (φ (dd k i 0 (π + s b) 2 r0)).1 0 q 2 r) =
      fun q => (φ (dd k i 1 (π + s b + s a) 2 r0)).1 1 q 2 r := by
    intro a b
    funext q
    have h : u k (xl a) • dd k i 0 (π + s b) 2 r0 = dd k i 1 (π + s b + s a) 2 r0 :=
      act k i (xl a) (π + s b) r0
    rw [← h, map_smul, xl_eval]
  rw [e a b, e b a, s_comm π b a]

theorem right_form {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) (p q r : Mon) (b : Fin 3) :
    (fun r0 => (φ (dd k i 0 p 2 r0)).1 0 q 2 (r + s b)) =
      L b (fun t => (φ (dd k i 0 p 1 t)).1 0 q 1 r) := by
  funext r0
  show (φ (dd k i 0 p 2 r0)).1 0 q 2 (r + s b) = _
  rw [← xr_eval b (φ (dd k i 0 p 2 r0)) q r, ← map_smul]
  by_cases h : r0 b = 0
  · have h1 : u k (xr b) • dd k i 0 p 2 r0 = 0 := by
      refine act_zero k i (xr b) p r0 fun t ht => ?_
      have h2 := congrFun ht b
      have h3 : (t + s b) b = r0 b := h2
      rw [s_self, h] at h3
      omega
    rw [h1, map_zero, L_zero b _ _ h]
    rfl
  · obtain ⟨t, rfl⟩ := ex_s h
    have h1 : u k (xr b) • dd k i 0 p 2 (t + s b) = dd k i 0 (p + 0) 1 t := act k i (xr b) p t
    rw [h1, add_zero, L_up]

theorem right_rel {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) (p q r : Mon) (a b : Fin 3) :
    L a (fun r0 => (φ (dd k i 0 p 2 r0)).1 0 q 2 (r + s b)) =
      L b (fun r0 => (φ (dd k i 0 p 2 r0)).1 0 q 2 (r + s a)) := by
  rw [right_form φ p q r b, right_form φ p q r a, L_comm]

theorem off_level {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) (p r0 : Mon) (l : Fin 3) (q : Mon)
    (l' : Fin 3) (r : Mon) (h : ¬ (l = 0 ∧ l' = 2)) : (φ (dd k i 0 p 2 r0)).1 l q l' r = 0 := by
  have h1 : u k xe • dd k i 0 p 2 (r0 + 0) = dd k i 0 (p + 0) 2 r0 := act k i xe p r0
  rw [add_zero, add_zero] at h1
  rw [← h1, map_smul, u_val, U_eval]
  exact if_neg fun h2 => h ⟨h2.1, h2.2.1⟩

/-- a homomorphism is the scalar `c` as soon as it is so on the generators -/
theorem of_gen {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) (c : k)
    (h : ∀ p r0 : Mon, sz p = i → sz r0 = i + 2 →
      (φ (dd k i 0 p 2 r0)).1 = c • dlt k 0 p 2 r0) (m : MM k i) : (φ m).1 = c • m.1 := by
  classical
  have hd : ∀ (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon), sz q = i + l.val → sz r = i + l'.val →
      (φ (dd k i l q l' r)).1 = c • dlt k l q l' r := by
    intro l q l' r h1 h2
    obtain ⟨p, μ, rfl, hμ, hp⟩ := split_mon l.val i q h1
    have hl' := l'.isLt
    let x : Ix := ⟨l, 0, μ, l', 2, o (2 - l'.val), by rw [hμ]; exact Nat.zero_add _, by
      rw [sz_o]
      show l'.val + (2 - l'.val) = 2
      omega⟩
    have h3 : u k x • dd k i 0 p 2 (r + o (2 - l'.val)) = dd k i l (p + μ) l' r := act k i x p r
    have h4 : U k x (dlt k 0 p 2 (r + o (2 - l'.val))) = dlt k l (p + μ) l' r := U_dlt k x p r
    rw [← h3, map_smul, u_val, h p _ hp (by rw [sz_add, sz_o]; omega), map_smul, h4]
  let S : Finset (Fin 3 × Mon × Fin 3 × Mon) :=
    ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.Icc (0 : Mon) (fun _ => i + 2) ×ˢ
      (Finset.univ : Finset (Fin 3)) ×ˢ Finset.Icc (0 : Mon) (fun _ => i + 2)).filter
      fun x => sz x.2.1 = i + x.1.val ∧ sz x.2.2.2 = i + x.2.2.1.val
  have hS : ∀ x : Fin 3 × Mon × Fin 3 × Mon, x ∈ S ↔
      sz x.2.1 = i + x.1.val ∧ sz x.2.2.2 = i + x.2.2.1.val := by
    rintro ⟨l, q, l', r⟩
    constructor
    · intro hx
      exact (Finset.mem_filter.1 hx).2
    · intro hx
      have b1 : ∀ (l : Fin 3) (q : Mon), sz q = i + l.val →
          q ∈ Finset.Icc (0 : Mon) (fun _ => i + 2) := by
        intro l q hq
        have hl := l.isLt
        have hq' : q 0 + q 1 + q 2 = i + l.val := hq
        refine Finset.mem_Icc.2 ⟨fun c => Nat.zero_le _, fun c => ?_⟩
        show q c ≤ i + 2
        fin_cases c
        · show q 0 ≤ i + 2
          omega
        · show q 1 ≤ i + 2
          omega
        · show q 2 ≤ i + 2
          omega
      refine Finset.mem_filter.2 ⟨?_, hx⟩
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨b1 l q hx.1,
        Finset.mem_product.2 ⟨Finset.mem_univ _, b1 l' r hx.2⟩⟩⟩
  have hm : m = ∑ x ∈ S, algebraMap k (RR k) (m.1 x.1 x.2.1 x.2.2.1 x.2.2.2) •
      dd k i x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    apply Subtype.ext
    rw [val_sum]
    have e : ∀ x ∈ S, ((algebraMap k (RR k) (m.1 x.1 x.2.1 x.2.2.1 x.2.2.2) •
        dd k i x.1 x.2.1 x.2.2.1 x.2.2.2 : MM k i) : F k) =
        m.1 x.1 x.2.1 x.2.2.1 x.2.2.2 • dlt k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      intro x hx
      rw [← dd_val k ((hS x).1 hx).1 ((hS x).1 hx).2]
      rfl
    rw [Finset.sum_congr rfl e]
    funext l q l' r
    rw [F_sum]
    symm
    by_cases hx : (l, q, l', r) ∈ S
    · refine (Finset.sum_eq_single (l, q, l', r) ?_ fun h' => absurd hx h').trans ?_
      · rintro ⟨l1, q1, l1', r1⟩ _ hne
        show m.1 l1 q1 l1' r1 * (if l = l1 ∧ q = q1 ∧ l' = l1' ∧ r = r1 then (1 : k) else 0) = 0
        rw [if_neg, mul_zero]
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact hne rfl
      · show m.1 l q l' r * (if l = l ∧ q = q ∧ l' = l' ∧ r = r then (1 : k) else 0) = m.1 l q l' r
        rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, mul_one]
    · have h0 : m.1 l q l' r = 0 := by
        by_contra h'
        exact hx ((hS _).2 (m.2 l q l' r h'))
      refine (Finset.sum_eq_zero ?_).trans h0.symm
      rintro ⟨l1, q1, l1', r1⟩ hx1
      show m.1 l1 q1 l1' r1 * (if l = l1 ∧ q = q1 ∧ l' = l1' ∧ r = r1 then (1 : k) else 0) = 0
      rw [if_neg, mul_zero]
      rintro ⟨rfl, rfl, rfl, rfl⟩
      exact hx hx1
  have h1 : (φ m).1 = ∑ x ∈ S, m.1 x.1 x.2.1 x.2.2.1 x.2.2.2 •
      (c • dlt k x.1 x.2.1 x.2.2.1 x.2.2.2) := by
    have h2 := congrArg φ hm
    rw [map_sum] at h2
    have h3 := congrArg Subtype.val h2
    rw [val_sum] at h3
    refine h3.trans (Finset.sum_congr rfl fun x hx => ?_)
    rw [map_smul, ← hd _ _ _ _ ((hS x).1 hx).1 ((hS x).1 hx).2]
    rfl
  have h4 : m.1 = ∑ x ∈ S, m.1 x.1 x.2.1 x.2.2.1 x.2.2.2 • dlt k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have h3 := congrArg Subtype.val hm
    rw [val_sum] at h3
    refine h3.trans (Finset.sum_congr rfl fun x hx => ?_)
    rw [← dd_val k ((hS x).1 hx).1 ((hS x).1 hx).2]
    rfl
  rw [h1]
  refine Eq.trans ?_ (congrArg (fun f : F k => c • f) h4.symm)
  show _ = c • ∑ x ∈ S, m.1 x.1 x.2.1 x.2.2.1 x.2.2.2 • dlt k x.1 x.2.1 x.2.2.1 x.2.2.2
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _

/-- values of a homomorphism away from the diagonal -/
theorem gen_off {i j : ℕ} (φ : MM k i →ₗ[RR k] MM k j) {p r0 : Mon} (hp : sz p = i)
    (hr0 : sz r0 = i + 2) (q r : Mon) (h : p ≠ q ∨ r0 ≠ r) :
    (φ (dd k i 0 p 2 r0)).1 0 q 2 r = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := (φ (dd k i 0 p 2 r0)).2 0 q 2 r hne
  have h1' : sz q = j := h1
  have h2' : sz r = j + 2 := h2
  have left : j ≤ i → p ≠ q → False := fun hij hpq =>
    hne (offdiag (i := i) (G := fun p q => (φ (dd k i 0 p 2 r0)).1 0 q 2 r)
      (fun π _ a b => left_rel φ r0 r π a b) hp (by omega) hpq)
  have right : i ≤ j → r ≠ r0 → False := fun hij hrr =>
    hne (offdiag (i := j + 2) (G := fun r r0 => (φ (dd k i 0 p 2 r0)).1 0 q 2 r)
      (fun ρ _ a b => right_rel φ p q ρ a b) h2' (by omega) hrr)
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact right hij.le (fun e => by rw [e] at h2'; omega)
  · rcases h with h | h
    · exact left hij.ge h
    · exact right hij.le h.symm
  · exact left hij.le (fun e => by rw [e] at hp; omega)

variable (k)

theorem MM_hom (i j : ℕ) (h : i ≠ j) (φ : MM k i →ₗ[RR k] MM k j) : φ = 0 := by
  refine LinearMap.ext fun m => Subtype.ext ?_
  refine (of_gen φ 0 (fun p r0 hp hr0 => ?_) m).trans (zero_smul k m.1)
  rw [zero_smul]
  funext l q l' r
  show (φ (dd k i 0 p 2 r0)).1 l q l' r = 0
  by_cases hl : l = 0 ∧ l' = 2
  · obtain ⟨rfl, rfl⟩ := hl
    by_contra hne
    obtain ⟨h1, -⟩ := (φ (dd k i 0 p 2 r0)).2 0 q 2 r hne
    have h1' : sz q = j := h1
    exact hne (gen_off φ hp hr0 q r (Or.inl fun e => h (by rw [← hp, e, h1'])))
  · exact off_level φ p r0 l q l' r hl

theorem MM_end (i : ℕ) (φ : MM k i →ₗ[RR k] MM k i) : ∃ c : k, ∀ x, (φ x).1 = c • x.1 := by
  refine ⟨(φ (dd k i 0 (o i) 2 (o (i + 2)))).1 0 (o i) 2 (o (i + 2)), ?_⟩
  refine of_gen φ _ fun p r0 hp hr0 => ?_
  funext l q l' r
  show (φ (dd k i 0 p 2 r0)).1 l q l' r =
    _ * (if l = 0 ∧ q = p ∧ l' = 2 ∧ r = r0 then (1 : k) else 0)
  by_cases hl : l = 0 ∧ l' = 2
  · obtain ⟨rfl, rfl⟩ := hl
    by_cases hq : q = p ∧ r = r0
    · obtain ⟨rfl, rfl⟩ := hq
      rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, mul_one]
      have e1 := diag_o (i := i) (G := fun p q => (φ (dd k i 0 p 2 r)).1 0 q 2 r)
        (fun π _ a b => left_rel φ r r π a b) _ q rfl hp
      have e2 := diag_o (i := i + 2)
        (G := fun r r0 => (φ (dd k i 0 (o i) 2 r0)).1 0 (o i) 2 r)
        (fun ρ _ a b => right_rel φ (o i) (o i) ρ a b) _ r rfl hr0
      exact e1.trans e2
    · rw [if_neg (fun h' => hq ⟨h'.2.1, h'.2.2.2⟩), mul_zero]
      refine gen_off φ hp hr0 q r ?_
      by_cases h1 : p = q
      · exact Or.inr fun h2 => hq ⟨h1.symm, h2.symm⟩
      · exact Or.inl h1
  · rw [if_neg (fun h' => hl ⟨h'.1, h'.2.2.1⟩), mul_zero]
    exact off_level φ p r0 l q l' r hl

end P4

theorem MM_hom (i j : ℕ) (h : i ≠ j) (φ : MM k i →ₗ[RR k] MM k j) : φ = 0 := P4.MM_hom k i j h φ

theorem MM_end (i : ℕ) (φ : MM k i →ₗ[RR k] MM k i) : ∃ c : k, ∀ x, (φ x).1 = c • x.1 :=
  P4.MM_end k i φ

end SBRICK

namespace SBRICK

section
variable {k : Type} [CommRing k]

theorem core_move {i : ℕ} {g : Mon → Mon → k}
    (H : ∀ q, sz q + 1 = i → ∀ a b, L a (g (q + s b)) = L b (g (q + s a)))
    (q n : Mon) (hq : sz q + 1 = i) (a b : Fin 3) :
    g (q + s a) (n + s a) = g (q + s b) (n + s b) := by
  have h := congrFun (H q hq a b) (n + s a + s b)
  rw [L_up, s_comm n a b, L_up] at h
  exact h.symm

theorem core_lt {i : ℕ} {g : Mon → Mon → k}
    (H : ∀ q, sz q + 1 = i → ∀ a b, L a (g (q + s b)) = L b (g (q + s a))) (a : Fin 3) :
    ∀ (n : ℕ) (p m : Mon), sz p = i → m a = n → n < p a → g p m = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 3, b ≠ a := by
    fin_cases a
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  intro n
  induction n with
  | zero =>
    intro p m hp hm hlt
    obtain ⟨q, rfl⟩ := ex_s (show p a ≠ 0 by omega)
    rw [sz_s] at hp
    have h := congrFun (H q hp a b) (m + s b)
    rw [L_up, L_zero a _ (m + s b) (by rw [s_ne m hb.symm]; exact hm)] at h
    exact h.symm
  | succ n ih =>
    intro p m hp hm hlt
    obtain ⟨q, rfl⟩ := ex_s (show p a ≠ 0 by omega)
    obtain ⟨m', rfl⟩ := ex_s (show m a ≠ 0 by omega)
    rw [s_self] at hm hlt
    have hp' := hp
    rw [sz_s] at hp'
    rw [core_move H q m' hp' a b]
    refine ih _ _ ?_ ?_ ?_
    · rw [sz_s]
      exact hp'
    · rw [s_ne m' hb.symm]
      omega
    · rw [s_ne q hb.symm]
      omega

theorem core_zero {i : ℕ} {g : Mon → Mon → k}
    (H : ∀ q, sz q + 1 = i → ∀ a b, L a (g (q + s b)) = L b (g (q + s a)))
    (p m : Mon) (hp : sz p = i) (hm : sz m < i) : g p m = 0 := by
  by_contra h
  have h1 : ∀ a, p a ≤ m a := by
    intro a
    by_contra h2
    exact h (core_lt H a (m a) p m hp rfl (by omega))
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  unfold sz at hp hm
  omega

theorem core_diag {i : ℕ} {g : Mon → Mon → k}
    (H : ∀ q, sz q + 1 = i → ∀ a b, L a (g (q + s b)) = L b (g (q + s a)))
    (p m : Mon) (hp : sz p = i) (hm : sz m = i) (hpm : p ≠ m) : g p m = 0 := by
  by_contra h
  have h1 : ∀ a, p a ≤ m a := by
    intro a
    by_contra h2
    exact h (core_lt H a (m a) p m hp rfl (by omega))
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  unfold sz at hp hm
  refine hpm (funext fun a => ?_)
  fin_cases a
  · show p 0 = m 0
    omega
  · show p 1 = m 1
    omega
  · show p 2 = m 2
    omega

theorem core_const {i : ℕ} {g : Mon → Mon → k}
    (H : ∀ q, sz q + 1 = i → ∀ a b, L a (g (q + s b)) = L b (g (q + s a)))
    (p p' : Mon) (hp : sz p = i) (hp' : sz p' = i) : g p p = g p' p' := by
  have key : ∀ (n : ℕ) (p : Mon), sz p = i → p 1 + p 2 = n → g p p = g ![i, 0, 0] ![i, 0, 0] := by
    intro n
    induction n with
    | zero =>
      intro p hp hn
      have e : p = ![i, 0, 0] := by
        unfold sz at hp
        funext a
        fin_cases a
        · show p 0 = i
          omega
        · show p 1 = 0
          omega
        · show p 2 = 0
          omega
      rw [e]
    | succ n ih =>
      intro p hp hn
      obtain ⟨a, ha, h0⟩ : ∃ a : Fin 3, a ≠ 0 ∧ p a ≠ 0 := by
        by_cases h1 : p 1 = 0
        · exact ⟨2, by decide, by omega⟩
        · exact ⟨1, by decide, h1⟩
      obtain ⟨q, rfl⟩ := ex_s h0
      have hq := hp
      rw [sz_s] at hq
      rw [core_move H q q hq a 0]
      refine ih _ (by rw [sz_s]; exact hq) ?_
      have e1 : (q + s 0) 1 = q 1 := s_ne q (by decide)
      have e2 : (q + s 0) 2 = q 2 := s_ne q (by decide)
      have e3 : sz (q + s a) = sz (q + s 0) := by rw [sz_s, sz_s]
      have e4 : (q + s a) 0 = q 0 := s_ne q ha.symm
      have e5 : (q + s 0) 0 = q 0 + 1 := s_self q 0
      unfold sz at e3
      omega
  rw [key _ p hp rfl, key _ p' hp' rfl]
end

end SBRICK

namespace SBRICK
variable (k : Type) [Field k]

/-- the idempotent of the level pair `(b, c)` -/
def eps (b c : Fin 3) : Ix := ⟨b, b, 0, c, c, 0, by simp [sz], by simp [sz]⟩

/-- left arrow `a` from level `l` to level `l'`, at right level `c` -/
def xl (a l l' c : Fin 3) (h : l.val + 1 = l'.val) : Ix :=
  ⟨l', l, s a, c, c, 0, by have := sz_s 0 a; simp [sz] at this ⊢; omega, by simp [sz]⟩

/-- right arrow `a` with source level `c'` and target level `c`, at left level `b` -/
def yr (a b c c' : Fin 3) (h : c.val + 1 = c'.val) : Ix :=
  ⟨b, b, 0, c, c', s a, by simp [sz], by have := sz_s 0 a; simp [sz] at this ⊢; omega⟩

def IsDer (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) : Prop :=
  ∀ a b m, D (a * b) m = a • D b m + D a (b • m)

end SBRICK

/-! Basis tools and the left use of `key`. -/
namespace SBRICK
section tools
variable {k : Type} [Field k]

theorem lev : ∀ l l' : Fin 3, l.val + 1 = l'.val → (l = 0 ∧ l' = 1) ∨ (l = 1 ∧ l' = 2) := by decide

theorem s_le (q : Mon) (a : Fin 3) : s a ≤ q ↔ q a ≠ 0 := by
  constructor
  · intro h
    have := h a
    simp [s] at this
    omega
  · intro h c
    by_cases hc : c = a
    · subst hc
      simp [s]
      omega
    · simp [s, Pi.single_apply, hc]

theorem eps_val (b c : Fin 3) (f : F k) (l : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    U k (eps b c) f l q c1 r = if l = b ∧ c1 = c then f l q c1 r else 0 := by
  show (if l = b ∧ c1 = c ∧ (0 : Mon) ≤ q then f b (q - 0) c (r + 0) else 0) = _
  by_cases h : l = b ∧ c1 = c
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, fun _ => Nat.zero_le _⟩, if_pos ⟨rfl, rfl⟩, tsub_zero, add_zero]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

theorem xl_val (a l l' c : Fin 3) (h) (f : F k) (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    U k (xl a l l' c h) f l1 q c1 r = if l1 = l' ∧ c1 = c then L a (fun q => f l q c r) q else 0 := by
  show (if l1 = l' ∧ c1 = c ∧ s a ≤ q then f l (q - s a) c (r + 0) else 0) = _
  by_cases h1 : l1 = l' ∧ c1 = c
  · rw [if_pos h1]
    show _ = if q a = 0 then 0 else f l (q - s a) c r
    by_cases h2 : q a = 0
    · rw [if_pos h2, if_neg fun h' => (s_le q a).1 h'.2.2 h2]
    · rw [if_neg h2, if_pos ⟨h1.1, h1.2, (s_le q a).2 h2⟩, add_zero]
  · rw [if_neg h1, if_neg fun h' => h1 ⟨h'.1, h'.2.1⟩]

theorem yr_val (a b c c' : Fin 3) (h) (f : F k) (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    U k (yr a b c c' h) f l1 q c1 r = if l1 = b ∧ c1 = c then f b q c' (r + s a) else 0 := by
  show (if l1 = b ∧ c1 = c ∧ (0 : Mon) ≤ q then f b (q - 0) c' (r + s a) else 0) = _
  by_cases h1 : l1 = b ∧ c1 = c
  · rw [if_pos ⟨h1.1, h1.2, fun _ => Nat.zero_le _⟩, if_pos h1, tsub_zero]
  · rw [if_neg h1, if_neg fun h' => h1 ⟨h'.1, h'.2.1⟩]

/-- the coordinate functions -/
def ev (i : ℕ) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) : MM k i →ₗ[k] k where
  toFun f := f.1 l q c r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ext_ev {i : ℕ} {f g : MM k i} (h : ∀ l q c r, ev i l q c r f = ev i l q c r g) : f = g :=
  Subtype.ext (funext fun l => funext fun q => funext fun c => funext fun r => h l q c r)

theorem ev_supp {i : ℕ} (f : MM k i) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon)
    (h : ¬ (sz q = i + l.val ∧ sz r = i + c.val)) : ev i l q c r f = 0 := by
  by_contra h1
  exact h (f.2 l q c r h1)

theorem ev_eps (i : ℕ) (b c : Fin 3) (f : MM k i) (l : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    ev i l q c1 r (u k (eps b c) • f) = if l = b ∧ c1 = c then ev i l q c1 r f else 0 :=
  eps_val b c f.1 l q c1 r

theorem ev_xl (i : ℕ) (a l l' c : Fin 3) (h) (f : MM k i) (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    ev i l1 q c1 r (u k (xl a l l' c h) • f)
      = if l1 = l' ∧ c1 = c then L a (fun q => ev i l q c r f) q else 0 :=
  xl_val a l l' c h f.1 l1 q c1 r

theorem ev_yr (i : ℕ) (a b c c' : Fin 3) (h) (f : MM k i) (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r : Mon) :
    ev i l1 q c1 r (u k (yr a b c c' h) • f)
      = if l1 = b ∧ c1 = c then ev i b q c' (r + s a) f else 0 :=
  yr_val a b c c' h f.1 l1 q c1 r

def dl (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon) : F k :=
  fun l1 q c1 r1 => if l1 = l ∧ q = p ∧ c1 = c ∧ r1 = r then 1 else 0

theorem dl_supp {i : ℕ} {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon}
    (h : sz p = i + l.val ∧ sz r = i + c.val) : Supp k i (dl l p c r) := by
  intro l1 q c1 r1 h1
  by_cases h2 : l1 = l ∧ q = p ∧ c1 = c ∧ r1 = r
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    exact h
  · exact absurd (if_neg h2) h1

/-- basis elements of `M i` (zero if the degrees are wrong) -/
def dd (i : ℕ) (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon) : MM k i :=
  if h : sz p = i + l.val ∧ sz r = i + c.val then ⟨dl l p c r, dl_supp h⟩ else 0

theorem ev_dd {i : ℕ} {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon}
    (h : sz p = i + l.val ∧ sz r = i + c.val) (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r1 : Mon) :
    ev i l1 q c1 r1 (dd i l p c r : MM k i)
      = if l1 = l ∧ q = p ∧ c1 = c ∧ r1 = r then 1 else 0 := by
  unfold dd
  rw [dif_pos h]
  rfl

theorem dd_bad {i : ℕ} {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon}
    (h : ¬ (sz p = i + l.val ∧ sz r = i + c.val)) : (dd i l p c r : MM k i) = 0 := dif_neg h

/-- monomials of degree `n` -/
def B (n : ℕ) : Finset Mon := (Fintype.piFinset fun _ => Finset.range (n + 1)).filter fun m => sz m = n

theorem mem_B (n : ℕ) (m : Mon) : m ∈ B n ↔ sz m = n := by
  unfold B
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun a => ?_, h⟩⟩
  rw [Finset.mem_range]
  unfold sz at h
  fin_cases a <;> simp <;> omega

theorem dd_expand (i : ℕ) (m : MM k i) :
    m = ∑ l : Fin 3, ∑ p ∈ B (i + l.val), ∑ c : Fin 3, ∑ r ∈ B (i + c.val),
      ev i l p c r m • (dd i l p c r : MM k i) := by
  apply ext_ev
  intro l q c r
  simp only [map_sum, map_smul, smul_eq_mul]
  by_cases hs : sz q = i + l.val ∧ sz r = i + c.val
  · symm
    rw [Finset.sum_eq_single l, Finset.sum_eq_single q, Finset.sum_eq_single c,
      Finset.sum_eq_single r]
    · rw [ev_dd hs, if_pos ⟨rfl, rfl, rfl, rfl⟩, mul_one]
    · intro r2 h2 hne
      rw [ev_dd ⟨hs.1, (mem_B _ _).1 h2⟩, if_neg fun h => hne h.2.2.2.symm, mul_zero]
    · intro h; exact absurd ((mem_B _ _).2 hs.2) h
    · intro c2 _ hne
      refine Finset.sum_eq_zero fun r2 h2 => ?_
      rw [ev_dd ⟨hs.1, (mem_B _ _).1 h2⟩, if_neg fun h => hne h.2.2.1.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro q2 hq2 hne
      refine Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun r2 h2 => ?_
      rw [ev_dd ⟨(mem_B _ _).1 hq2, (mem_B _ _).1 h2⟩, if_neg fun h => hne h.2.1.symm, mul_zero]
    · intro h; exact absurd ((mem_B _ _).2 hs.1) h
    · intro l2 _ hne
      refine Finset.sum_eq_zero fun q2 hq2 => Finset.sum_eq_zero fun c2 _ =>
        Finset.sum_eq_zero fun r2 h2 => ?_
      rw [ev_dd ⟨(mem_B _ _).1 hq2, (mem_B _ _).1 h2⟩, if_neg fun h => hne h.1.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ev_supp m l q c r hs]
    symm
    refine Finset.sum_eq_zero fun l2 _ => Finset.sum_eq_zero fun q2 hq2 =>
      Finset.sum_eq_zero fun c2 _ => Finset.sum_eq_zero fun r2 h2 => ?_
    rw [ev_supp _ l q c r hs, mul_zero]

/-- linear maps are determined on the basis elements -/
theorem ext_dd {i : ℕ} {N : Type} [AddCommGroup N] [Module k N] {f g : MM k i →ₗ[k] N}
    (h : ∀ l p c r, sz p = i + l.val → sz r = i + c.val → f (dd i l p c r) = g (dd i l p c r)) :
    f = g := by
  apply LinearMap.ext
  intro m
  have e : ∀ f : MM k i →ₗ[k] N, f m = ∑ l : Fin 3, ∑ p ∈ B (i + l.val), ∑ c : Fin 3,
      ∑ r ∈ B (i + c.val), ev i l p c r m • f (dd i l p c r) := by
    intro f
    conv_lhs => rw [dd_expand i m]
    simp only [map_sum, map_smul]
  rw [e f, e g]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r hr => ?_
  rw [h l p c r ((mem_B _ _).1 hp) ((mem_B _ _).1 hr)]

/-- the linear map with a given kernel, diagonal in the levels: `K l c r r' p q`, source monomials
`p`, `r`, target monomials `q`, `r'` -/
def ofK (i j : ℕ) (K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k) : MM k i →ₗ[k] MM k j where
  toFun f := ⟨fun l q c r' => if sz q = j + l.val ∧ sz r' = j + c.val then
      ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r f * K l c r r' p q else 0, by
    intro l q c r' h
    by_contra h1
    exact h (if_neg h1)⟩
  map_add' f g := by
    apply ext_ev
    intro l q c r'
    rw [map_add]
    show (if sz q = j + l.val ∧ sz r' = j + c.val then
        ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r (f + g) * K l c r r' p q else 0) =
      (if sz q = j + l.val ∧ sz r' = j + c.val then
        ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r (f) * K l c r r' p q else 0) +
      (if sz q = j + l.val ∧ sz r' = j + c.val then
        ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r (g) * K l c r r' p q else 0)
    by_cases h : sz q = j + l.val ∧ sz r' = j + c.val
    · rw [if_pos h, if_pos h, if_pos h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_add, add_mul]
    · rw [if_neg h, if_neg h, if_neg h, add_zero]
  map_smul' t f := by
    apply ext_ev
    intro l q c r'
    rw [map_smul]
    show (if sz q = j + l.val ∧ sz r' = j + c.val then
        ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r (t • f) * K l c r r' p q else 0) =
      t * (if sz q = j + l.val ∧ sz r' = j + c.val then
        ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r (f) * K l c r r' p q else 0)
    by_cases h : sz q = j + l.val ∧ sz r' = j + c.val
    · rw [if_pos h, if_pos h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_assoc]
    · rw [if_neg h, if_neg h, mul_zero]

theorem ev_ofK (i j : ℕ) (K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k) (f : MM k i)
    (l : Fin 3) (q : Mon) (c : Fin 3) (r' : Mon) :
    ev j l q c r' (ofK i j K f) = if sz q = j + l.val ∧ sz r' = j + c.val then
      ∑ p ∈ B (i + l.val), ∑ r ∈ B (i + c.val), ev i l p c r f * K l c r r' p q else 0 := rfl

theorem ofK_dd (i j : ℕ) (K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k)
    {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon} (h : sz p = i + l.val ∧ sz r = i + c.val)
    (l1 : Fin 3) (q : Mon) (c1 : Fin 3) (r' : Mon) :
    ev j l1 q c1 r' (ofK i j K (dd i l p c r)) =
      if l1 = l ∧ c1 = c ∧ sz q = j + l.val ∧ sz r' = j + c.val then K l c r r' p q else 0 := by
  rw [ev_ofK]
  by_cases h1 : l1 = l ∧ c1 = c
  · obtain ⟨rfl, rfl⟩ := h1
    by_cases h2 : sz q = j + l1.val ∧ sz r' = j + c1.val
    · rw [if_pos h2, if_pos ⟨rfl, rfl, h2⟩, Finset.sum_eq_single p, Finset.sum_eq_single r]
      · rw [ev_dd h, if_pos ⟨rfl, rfl, rfl, rfl⟩, one_mul]
      · intro r2 _ hne
        rw [ev_dd h, if_neg fun h => hne h.2.2.2, zero_mul]
      · intro h3; exact absurd ((mem_B _ _).2 h.2) h3
      · intro p2 _ hne
        refine Finset.sum_eq_zero fun r2 _ => ?_
        rw [ev_dd h, if_neg fun h => hne h.2.1, zero_mul]
      · intro h3; exact absurd ((mem_B _ _).2 h.1) h3
    · rw [if_neg h2, if_neg fun h3 => h2 h3.2.2]
  · have hn : ¬ (l1 = l ∧ c1 = c ∧ sz q = j + l.val ∧ sz r' = j + c.val) :=
      fun h3 => h1 ⟨h3.1, h3.2.1⟩
    rw [if_neg hn]
    have : ∑ p2 ∈ B (i + l1.val), ∑ r2 ∈ B (i + c1.val),
        ev i l1 p2 c1 r2 (dd i l p c r : MM k i) * K l1 c1 r2 r' p2 q = 0 :=
      Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun r2 _ => by
        rw [ev_dd h, if_neg fun h3 => h1 ⟨h3.1, h3.2.2.1⟩, zero_mul]
    rw [this, ite_self]

theorem ofK_eps (i j : ℕ) (K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k) (b c : Fin 3) (m : MM k i) :
    u k (eps b c) • ofK i j K m = ofK i j K (u k (eps b c) • m) := by
  apply ext_ev
  intro l q c1 r'
  rw [ev_eps, ev_ofK, ev_ofK]
  by_cases h : l = b ∧ c1 = c
  · rw [if_pos h]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [ev_eps, if_pos h]
  · rw [if_neg h]
    have : ∑ p2 ∈ B (i + l.val), ∑ r2 ∈ B (i + c1.val),
        ev i l p2 c1 r2 (u k (eps b c) • m) * K l c1 r2 r' p2 q = 0 :=
      Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun r2 _ => by
        rw [ev_eps, if_neg h, zero_mul]
    rw [this, ite_self]

theorem eps_dd (i : ℕ) (b c : Fin 3) {l : Fin 3} {p : Mon} {c1 : Fin 3} {r : Mon} :
    u k (eps b c) • (dd i l p c1 r : MM k i) = if l = b ∧ c1 = c then dd i l p c1 r else 0 := by
  by_cases hs : sz p = i + l.val ∧ sz r = i + c1.val
  · apply ext_ev
    intro l1 q c2 r1
    rw [ev_eps, ev_dd hs]
    by_cases h : l = b ∧ c1 = c
    · rw [if_pos h, ev_dd hs]
      obtain ⟨rfl, rfl⟩ := h
      by_cases h1 : l1 = l ∧ c2 = c1
      · rw [if_pos h1]
      · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.1, h2.2.2.1⟩]
    · rw [if_neg h, map_zero]
      by_cases h1 : l1 = b ∧ c2 = c
      · rw [if_pos h1, if_neg fun h2 => h ⟨h2.1.symm.trans h1.1, h2.2.2.1.symm.trans h1.2⟩]
      · rw [if_neg h1]
  · rw [dd_bad hs, smul_zero, ite_self]

theorem xl_dd (i : ℕ) (a l l' c : Fin 3) (h) {p r : Mon} (hp : sz p = i + l.val) :
    u k (xl a l l' c h) • (dd i l p c r : MM k i) = dd i l' (p + s a) c r := by
  have hp' : sz (p + s a) = i + l'.val := by rw [sz_s, hp]; omega
  by_cases hr : sz r = i + c.val
  · apply ext_ev
    intro l1 q c1 r1
    rw [ev_xl, ev_dd ⟨hp', hr⟩]
    by_cases h1 : l1 = l' ∧ c1 = c
    · rw [if_pos h1]
      by_cases h2 : q a = 0
      · rw [L_zero a _ q h2, if_neg]
        rintro ⟨_, rfl, _⟩
        rw [s_self] at h2
        omega
      · obtain ⟨q', rfl⟩ := ex_s h2
        rw [L_up, ev_dd ⟨hp, hr⟩]
        by_cases h3 : q' = p ∧ r1 = r
        · rw [if_pos ⟨rfl, h3.1, rfl, h3.2⟩, if_pos ⟨h1.1, by rw [h3.1], h1.2, h3.2⟩]
        · rw [if_neg fun h4 => h3 ⟨h4.2.1, h4.2.2.2⟩,
            if_neg fun h4 => h3 ⟨s_cancel h4.2.1, h4.2.2.2⟩]
    · rw [if_neg h1, if_neg fun h2 => h1 ⟨h2.1, h2.2.2.1⟩]
  · rw [dd_bad fun h => hr h.2, dd_bad fun h => hr h.2, smul_zero]

theorem xl_xl (a b c : Fin 3) (h1 h2) :
    u k (xl a 1 2 c h1) * u k (xl b 0 1 c h2) = u k (xl b 1 2 c h1) * u k (xl a 0 1 c h2) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l q c1 r
  show U k (xl a 1 2 c h1) (U k (xl b 0 1 c h2) f) l q c1 r
    = U k (xl b 1 2 c h1) (U k (xl a 0 1 c h2) f) l q c1 r
  have e : ∀ a : Fin 3, (fun q => U k (xl a 0 1 c h2) f 1 q c r) = L a (fun q => f 0 q c r) := by
    intro a
    funext q
    rw [xl_val, if_pos ⟨rfl, rfl⟩]
  rw [xl_val, xl_val, e, e, L_comm]

theorem xl_eps (a l l' c : Fin 3) (h) : u k (xl a l l' c h) * u k (eps l c) = u k (xl a l l' c h) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l1 q c1 r
  show U k (xl a l l' c h) (U k (eps l c) f) l1 q c1 r = U k (xl a l l' c h) f l1 q c1 r
  have e : (fun q => U k (eps l c) f l q c r) = fun q => f l q c r := by
    funext q
    rw [eps_val, if_pos ⟨rfl, rfl⟩]
  rw [xl_val, xl_val, e]

theorem eps_xl (a l l' c : Fin 3) (h) : u k (eps l' c) * u k (xl a l l' c h) = u k (xl a l l' c h) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l1 q c1 r
  show U k (eps l' c) (U k (xl a l l' c h) f) l1 q c1 r = U k (xl a l l' c h) f l1 q c1 r
  rw [eps_val, xl_val]
  by_cases h1 : l1 = l' ∧ c1 = c
  · rw [if_pos h1]
  · rw [if_neg h1, if_neg h1]
end tools

section left
variable {k : Type} [Field k]

theorem der_zero_arg {i j : ℕ} {D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)} (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) (a l l' c : Fin 3) (h) (m : MM k i) :
    D (u k (xl a l l' c h)) m = D (u k (xl a l l' c h)) (u k (eps l c) • m) := by
  have e := hD (u k (xl a l l' c h)) (u k (eps l c)) m
  rw [xl_eps, he, LinearMap.zero_apply, smul_zero, zero_add] at e
  exact e

theorem der_zero_val {i j : ℕ} {D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)} (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) (a l l' c : Fin 3) (h) (m : MM k i) :
    D (u k (xl a l l' c h)) m = u k (eps l' c) • D (u k (xl a l l' c h)) m := by
  have e := hD (u k (eps l' c)) (u k (xl a l l' c h)) m
  rw [eps_xl, he, LinearMap.zero_apply, add_zero] at e
  exact e

theorem left_cocycle {i j : ℕ} {D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)} (hD : IsDer k i j D)
    (c : Fin 3) (r r' p : Mon) (hp : sz p = i) (a b : Fin 3) (h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val)
    (h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val) :
    (fun q => ev j 2 q c r' (D (u k (xl a 1 2 c h1)) (dd i 1 (p + s b) c r))) +
        L a (fun q => ev j 1 q c r' (D (u k (xl b 0 1 c h0)) (dd i 0 p c r))) =
      (fun q => ev j 2 q c r' (D (u k (xl b 1 2 c h1)) (dd i 1 (p + s a) c r))) +
        L b (fun q => ev j 1 q c r' (D (u k (xl a 0 1 c h0)) (dd i 0 p c r))) := by
  have hp0 : sz p = i + (0 : Fin 3).val := hp
  have e1 := hD (u k (xl a 1 2 c h1)) (u k (xl b 0 1 c h0)) (dd i 0 p c r)
  have e2 := hD (u k (xl b 1 2 c h1)) (u k (xl a 0 1 c h0)) (dd i 0 p c r)
  rw [xl_xl, e2, xl_dd i b 0 1 c h0 hp0, xl_dd i a 0 1 c h0 hp0] at e1
  funext q
  have e3 := congrArg (ev j 2 q c r') e1
  rw [map_add, map_add, ev_xl, ev_xl, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩] at e3
  rw [Pi.add_apply, Pi.add_apply]
  rw [add_comm, ← e3, add_comm]

theorem left_kernel {i j : ℕ} {D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)} (hD : IsDer k i j D) :
    ∃ K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k, ∀ (a l l' c : Fin 3) (h) (r r' p : Mon),
      sz p = i + l.val → ∀ q, ev j l' q c r' (D (u k (xl a l l' c h)) (dd i l p c r))
        = L a (K l c r r' p) q - K l' c r r' (p + s a) q := by
  have h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val := rfl
  have h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val := rfl
  have hk : ∀ c r r', ∃ t : Fin 3 → Mon → Mon → k,
      (∀ p, sz p = i → ∀ a, (fun q => ev j 1 q c r' (D (u k (xl a 0 1 c h0)) (dd i 0 p c r)))
        = L a (t 0 p) - t 1 (p + s a)) ∧
      (∀ p, sz p = i + 1 → ∀ a, (fun q => ev j 2 q c r' (D (u k (xl a 1 2 c h1)) (dd i 1 p c r)))
        = L a (t 1 p) - t 2 (p + s a)) := by
    intro c r r'
    obtain ⟨t0, t1, t2, e0, e1⟩ := key i
      (fun a p q => ev j 1 q c r' (D (u k (xl a 0 1 c h0)) (dd i 0 p c r)))
      (fun a p q => ev j 2 q c r' (D (u k (xl a 1 2 c h1)) (dd i 1 p c r)))
      (fun p hp a b => left_cocycle hD c r r' p hp a b h1 h0)
    exact ⟨![t0, t1, t2], e0, e1⟩
  choose t ht using hk
  refine ⟨fun l c r r' p q => t c r r' l p q, ?_⟩
  intro a l l' c h r r' p hp q
  rcases lev l l' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact congrFun ((ht c r r').1 p hp a) q
  · exact congrFun ((ht c r r').2 p hp a) q
/-- the action of an element as a `k`-linear map -/
def sm (i : ℕ) (x : RR k) : MM k i →ₗ[k] MM k i where
  toFun m := x • m
  map_add' := smul_add x
  map_smul' c m := smul_comm x c m

theorem ext_dd_at {i : ℕ} {N : Type} [AddCommGroup N] [Module k N] {f g : MM k i →ₗ[k] N} (m : MM k i)
    (h : ∀ l p c r, sz p = i + l.val → sz r = i + c.val →
      ev i l p c r m • f (dd i l p c r) = ev i l p c r m • g (dd i l p c r)) : f m = g m := by
  have e : ∀ f : MM k i →ₗ[k] N, f m = ∑ l : Fin 3, ∑ p ∈ B (i + l.val), ∑ c : Fin 3,
      ∑ r ∈ B (i + c.val), ev i l p c r m • f (dd i l p c r) := by
    intro f
    conv_lhs => rw [dd_expand i m]
    simp only [map_sum, map_smul]
  rw [e f, e g]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r hr => ?_
  exact h l p c r ((mem_B _ _).1 hp) ((mem_B _ _).1 hr)
end left

/-- P5L : left use of `key` -/
theorem der_left (k : Type) [Field k] (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) :
    ∃ t : MM k i →ₗ[k] MM k j, (∀ b c m, u k (eps b c) • t m = t (u k (eps b c) • m)) ∧
      ∀ a l l' c h m, D (u k (xl a l l' c h)) m
        = u k (xl a l l' c h) • t m - t (u k (xl a l l' c h) • m) := by
  obtain ⟨K, hK⟩ := left_kernel hD
  refine ⟨ofK i j K, ofK_eps i j K, ?_⟩
  intro a l l' c h m
  -- both sides only see the component `eps l c • m`
  have red : ∀ m : MM k i, u k (xl a l l' c h) • ofK i j K m - ofK i j K (u k (xl a l l' c h) • m)
      = u k (xl a l l' c h) • ofK i j K (u k (eps l c) • m)
        - ofK i j K (u k (xl a l l' c h) • (u k (eps l c) • m)) := by
    intro m
    rw [← ofK_eps, smul_smul, smul_smul, xl_eps]
  rw [der_zero_arg hD he, red]
  generalize hm : u k (eps l c) • m = m'
  have basis : ∀ l1 p c1 r, sz p = i + l1.val → sz r = i + c1.val →
      ev i l1 p c1 r m' • D (u k (xl a l l' c h)) (dd i l1 p c1 r) =
        ev i l1 p c1 r m' • (u k (xl a l l' c h) • ofK i j K (dd i l1 p c1 r)
          - ofK i j K (u k (xl a l l' c h) • dd i l1 p c1 r)) := by
    intro l1 p c1 r hp hr
    by_cases hlc : l1 = l ∧ c1 = c
    · obtain ⟨rfl, rfl⟩ := hlc
      congr 1
      have hp' : sz (p + s a) = i + l'.val := by rw [sz_s, hp]; omega
      rw [xl_dd i a l1 l' c1 h hp]
      apply ext_ev
      intro l2 q c2 r'
      rw [der_zero_val hD he, map_sub, ev_eps, ev_xl, ofK_dd i j K ⟨hp', hr⟩]
      by_cases h2 : l2 = l' ∧ c2 = c1
      · obtain ⟨rfl, rfl⟩ := h2
        rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
        have e : (fun q => ev j l1 q c2 r' (ofK i j K (dd i l1 p c2 r))) =
            fun q => if sz q = j + l1.val ∧ sz r' = j + c2.val then K l1 c2 r r' p q else 0 := by
          funext q
          rw [ofK_dd i j K ⟨hp, hr⟩]
          by_cases h3 : sz q = j + l1.val ∧ sz r' = j + c2.val
          · rw [if_pos h3, if_pos ⟨rfl, rfl, h3⟩]
          · rw [if_neg h3, if_neg fun h4 => h3 h4.2.2]
        rw [e]
        by_cases h3 : sz q = j + l2.val ∧ sz r' = j + c2.val
        · rw [hK a l1 l2 c2 h r r' p hp q, if_pos ⟨rfl, rfl, h3⟩]
          congr 1
          by_cases h4 : q a = 0
          · rw [L_zero a _ q h4, L_zero a _ q h4]
          · obtain ⟨q', rfl⟩ := ex_s h4
            have h5 : sz q' = j + l1.val := by
              have := h3.1
              rw [sz_s] at this
              omega
            rw [L_up, L_up, if_pos ⟨h5, h3.2⟩]
        · rw [ev_supp _ l2 q c2 r' h3, if_neg fun h4 => h3 h4.2.2, sub_zero]
          symm
          by_cases h4 : q a = 0
          · rw [L_zero a _ q h4]
          · obtain ⟨q', rfl⟩ := ex_s h4
            rw [L_up, if_neg]
            rintro ⟨h5, h6⟩
            exact h3 ⟨by rw [sz_s, h5]; omega, h6⟩
      · rw [if_neg h2, if_neg h2, if_neg fun h3 => h2 ⟨h3.1, h3.2.1⟩, sub_zero]
    · rw [← hm, ev_eps, if_neg hlc, zero_smul, zero_smul]
  have e := ext_dd_at m' (f := D (u k (xl a l l' c h)))
    (g := (sm j (u k (xl a l l' c h))).comp (ofK i j K) - (ofK i j K).comp (sm i (u k (xl a l l' c h)))) basis
  exact e

end SBRICK

namespace SBRICK.ZT
variable {k : Type} [Field k]

theorem xl_yr (a b l l' c c' : Fin 3) (h : l.val + 1 = l'.val) (h' : c.val + 1 = c'.val) :
    u k (xl a l l' c h) * u k (yr b l c c' h') = u k (yr b l' c c' h') * u k (xl a l l' c' h) := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  funext l0 q c0 r
  show U k (xl a l l' c h) (U k (yr b l c c' h') f) l0 q c0 r =
    U k (yr b l' c c' h') (U k (xl a l l' c' h) f) l0 q c0 r
  have e : (fun q => U k (yr b l c c' h') f l q c r) = fun q => f l q c' (r + s b) := by
    funext q
    rw [yr_val b l c c' h', if_pos (⟨rfl, rfl⟩ : l = l ∧ c = c)]
  have e' : U k (xl a l l' c' h) f l' q c' (r + s b) = L a (fun q => f l q c' (r + s b)) q := by
    rw [xl_val a l l' c' h, if_pos (⟨rfl, rfl⟩ : l' = l' ∧ c' = c')]
  rw [xl_val a l l' c h, yr_val b l' c c' h', e, e']

theorem yr_dt (i : ℕ) (b l c c' : Fin 3) (h : c.val + 1 = c'.val) (p r : Mon) :
    u k (yr b l c c' h) • (dd i l p c' (r + s b) : MM k i) = dd i l p c r := by
  have hsz := sz_s r b
  by_cases hs : sz p = i + l.val ∧ sz r = i + c.val
  · have hs' : sz p = i + l.val ∧ sz (r + s b) = i + c'.val := ⟨hs.1, by omega⟩
    apply ext_ev
    intro l0 q c0 r0
    rw [ev_yr, ev_dd hs, ev_dd hs']
    by_cases h1 : l0 = l ∧ c0 = c
    · rw [if_pos h1]
      by_cases h2 : q = p ∧ r0 = r
      · have p1 : l = l ∧ q = p ∧ c' = c' ∧ r0 + s b = r + s b := ⟨rfl, h2.1, rfl, by rw [h2.2]⟩
        have p2 : l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r := ⟨h1.1, h2.1, h1.2, h2.2⟩
        rw [if_pos p1, if_pos p2]
      · have n1 : ¬ (l = l ∧ q = p ∧ c' = c' ∧ r0 + s b = r + s b) :=
          fun h3 => h2 ⟨h3.2.1, s_cancel h3.2.2.2⟩
        have n2 : ¬ (l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r) := fun h3 => h2 ⟨h3.2.1, h3.2.2.2⟩
        rw [if_neg n1, if_neg n2]
    · have n2 : ¬ (l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r) := fun h3 => h1 ⟨h3.1, h3.2.2.1⟩
      rw [if_neg h1, if_neg n2]
  · have hs' : ¬ (sz p = i + l.val ∧ sz (r + s b) = i + c'.val) :=
      fun h3 => hs ⟨h3.1, by have := h3.2; omega⟩
    rw [dd_bad hs, dd_bad hs', smul_zero]

theorem yr_dt0 (i : ℕ) (b l c c' : Fin 3) (h : c.val + 1 = c'.val) (p r : Mon) (hr : r b = 0) :
    u k (yr b l c c' h) • (dd i l p c' r : MM k i) = 0 := by
  by_cases hs : sz p = i + l.val ∧ sz r = i + c'.val
  · apply ext_ev
    intro l0 q c0 r0
    rw [ev_yr, map_zero]
    by_cases h1 : l0 = l ∧ c0 = c
    · have n1 : ¬ (l = l ∧ q = p ∧ c' = c' ∧ r0 + s b = r) := fun h3 => by
        have h4 := congrFun h3.2.2.2 b
        rw [s_self] at h4
        omega
      rw [if_pos h1, ev_dd hs, if_neg n1]
    · rw [if_neg h1]
  · rw [dd_bad hs, smul_zero]

end SBRICK.ZT

/-! Modules of coefficient functions, described abstractly: `V` is any vector space with coordinates. -/
namespace SBRICK.AB

/-- coefficient functions -/
abbrev Fn (k : Type) := Fin 3 → Mon → Fin 3 → Mon → k

/-- support condition -/
def Sup {k : Type} [Field k] (i : ℕ) (f : Fn k) : Prop :=
  ∀ l q l' r, f l q l' r ≠ 0 → sz q = i + l.val ∧ sz r = i + l'.val

/-- a vector space `V` identified with the coefficient functions of support `i`, with the operators `act x` -/
structure Dat (k : Type) [Field k] (i : ℕ) (V : Type) [AddCommGroup V] [Module k V] where
  val : V → Fn k
  act : Ix → V →ₗ[k] V
  val_add : ∀ (v w : V) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon), val (v + w) l q c r = val v l q c r + val w l q c r
  val_smul : ∀ (t : k) (v : V) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon), val (t • v) l q c r = t * val v l q c r
  val_act : ∀ (x : Ix) (v : V) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon), val (act x v) l q c r =
    if l = x.b ∧ c = x.c ∧ x.μ ≤ q then val v x.a (q - x.μ) x.d (r + x.ν) else 0
  supp : ∀ v, Sup i (val v)
  ext : ∀ v w : V, (∀ (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon), val v l q c r = val w l q c r) → v = w
  bld : ∀ f : Fn k, Sup i f → V
  val_bld : ∀ (f : Fn k) (h : Sup i f) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon), val (bld f h) l q c r = f l q c r

theorem sz_add (p q : Mon) : sz (p + q) = sz p + sz q := by
  show (p 0 + q 0) + (p 1 + q 1) + (p 2 + q 2) = (p 0 + p 1 + p 2) + (q 0 + q 1 + q 2)
  omega

theorem sz_sone (a : Fin 3) : sz (s a) = 1 := by
  have h := sz_s 0 a
  rw [zero_add] at h
  exact h

theorem sub_iff {μ p q : Mon} (h : μ ≤ p) : p - μ = q ↔ p = q + μ := by
  constructor
  · intro e
    funext c
    have h1 := congrFun e c
    have h2 : μ c ≤ p c := h c
    have h3 : p c - μ c = q c := h1
    show p c = q c + μ c
    omega
  · intro e
    funext c
    have h1 := congrFun e c
    have h3 : p c = q c + μ c := h1
    show p c - μ c = q c
    omega

theorem s_le (a : Fin 3) (q : Mon) : s a ≤ q ↔ q a ≠ 0 := by
  constructor
  · intro h
    have h1 : s a a ≤ q a := h a
    have h2 : s a a = 1 := by simp [s]
    omega
  · intro h
    obtain ⟨r, rfl⟩ := ex_s h
    intro c
    show s a c ≤ r c + s a c
    exact Nat.le_add_left _ _

theorem sz_bound (i : ℕ) (l : Fin 3) (q : Mon) (h : sz q = i + l.val) (c : Fin 3) :
    q c < i + 3 := by
  have hl := l.isLt
  have h' : q 0 + q 1 + q 2 = i + l.val := h
  fin_cases c
  · show q 0 < i + 3
    omega
  · show q 1 < i + 3
    omega
  · show q 2 < i + 3
    omega

/-- finitely many points carry the supports -/
abbrev Cod (i : ℕ) := Fin 3 × (Fin 3 → Fin (i + 3)) × Fin 3 × (Fin 3 → Fin (i + 3))

/-- the monomial of a bounded exponent vector -/
def nt {n : ℕ} (f : Fin 3 → Fin n) : Mon := fun c => (f c).val

/-- the code of a point -/
def cod (i : ℕ) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) (hq : sz q = i + l.val)
    (hr : sz r = i + c.val) : Cod i :=
  (l, (fun a => ⟨q a, sz_bound i l q hq a⟩), c, (fun a => ⟨r a, sz_bound i c r hr a⟩))

theorem cod_eq {i : ℕ} {l : Fin 3} {q : Mon} {c : Fin 3} {r : Mon} (hq : sz q = i + l.val)
    (hr : sz r = i + c.val) {t : Cod i} (h1 : l = t.1) (h2 : q = nt t.2.1) (h3 : c = t.2.2.1)
    (h4 : r = nt t.2.2.2) : t = cod i l q c r hq hr := by
  refine Prod.ext h1.symm (Prod.ext ?_ (Prod.ext h3.symm ?_))
  · exact funext fun a => Fin.ext (congrFun h2 a).symm
  · exact funext fun a => Fin.ext (congrFun h4 a).symm

section basics
variable {k : Type} [Field k] {i : ℕ} {V : Type} [AddCommGroup V] [Module k V] (M : Dat k i V)

/-- one coordinate as a linear form -/
def Dat.ev (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) : V →ₗ[k] k where
  toFun v := M.val v l q c r
  map_add' v w := M.val_add v w l q c r
  map_smul' t v := M.val_smul t v l q c r

theorem Dat.ev_apply (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) (v : V) :
    M.ev l q c r v = M.val v l q c r := rfl

theorem Dat.val_zero (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) : M.val 0 l q c r = 0 :=
  (M.ev l q c r).map_zero

theorem Dat.val_sub (v w : V) (l : Fin 3) (q : Mon) (c : Fin 3) (r : Mon) :
    M.val (v - w) l q c r = M.val v l q c r - M.val w l q c r :=
  (M.ev l q c r).map_sub v w

theorem Dat.val_off (v : V) {l : Fin 3} {q : Mon} {c : Fin 3} {r : Mon}
    (h : ¬ (sz q = i + l.val ∧ sz r = i + c.val)) : M.val v l q c r = 0 := by
  by_contra h'
  exact h (M.supp v l q c r h')

/-- the delta function at a point, zero if the sizes do not fit -/
def dfun (k : Type) [Field k] (i : ℕ) (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon) : Fn k :=
  fun l0 q c0 r0 => if (sz p = i + l.val ∧ sz r = i + c.val) ∧ l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r
    then 1 else 0

theorem dfun_sup (i : ℕ) (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon) :
    Sup i (dfun k i l p c r) := by
  intro l0 q c0 r0 h
  have h1 : (sz p = i + l.val ∧ sz r = i + c.val) ∧ l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r := by
    by_contra h2
    exact h (if_neg h2)
  obtain ⟨h2, rfl, rfl, rfl, rfl⟩ := h1
  exact h2

/-- the delta vectors -/
def Dat.dt (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon) : V :=
  M.bld (dfun k i l p c r) (dfun_sup i l p c r)

theorem Dat.dt_pos {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon} {l0 : Fin 3} {q : Mon} {c0 : Fin 3}
    {r0 : Mon}
    (h : (sz p = i + l.val ∧ sz r = i + c.val) ∧ l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r) :
    M.val (M.dt l p c r) l0 q c0 r0 = 1 := (M.val_bld _ _ _ _ _ _).trans (if_pos h)

theorem Dat.dt_neg {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon} {l0 : Fin 3} {q : Mon} {c0 : Fin 3}
    {r0 : Mon}
    (h : ¬ ((sz p = i + l.val ∧ sz r = i + c.val) ∧ l0 = l ∧ q = p ∧ c0 = c ∧ r0 = r)) :
    M.val (M.dt l p c r) l0 q c0 r0 = 0 := (M.val_bld _ _ _ _ _ _).trans (if_neg h)

theorem Dat.dt_off {l : Fin 3} {p : Mon} {c : Fin 3} {r : Mon}
    (h : ¬ (sz p = i + l.val ∧ sz r = i + c.val)) : M.dt l p c r = 0 :=
  M.ext _ _ fun l0 q c0 r0 => by
    rw [M.dt_neg (fun h' => h h'.1), M.val_zero]

/-- every vector is the combination of the delta vectors with its coordinates -/
theorem Dat.expand (v : V) : v = ∑ t : Cod i, M.val v t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) •
    M.dt t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) := by
  refine M.ext _ _ fun l q c r => ?_
  have e : M.val (∑ t : Cod i, M.val v t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) •
      M.dt t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2)) l q c r =
      ∑ t : Cod i, M.val v t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) *
        M.val (M.dt t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2)) l q c r := by
    have h1 := map_sum (M.ev l q c r) (fun t : Cod i => M.val v t.1 (nt t.2.1) t.2.2.1
      (nt t.2.2.2) • M.dt t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2)) Finset.univ
    exact h1.trans (Finset.sum_congr rfl fun t _ => M.val_smul _ _ l q c r)
  rw [e]
  by_cases h : sz q = i + l.val ∧ sz r = i + c.val
  · refine ((Finset.sum_eq_single (cod i l q c r h.1 h.2) ?_ ?_).trans ?_).symm
    · intro t _ ht
      rw [M.dt_neg, mul_zero]
      rintro ⟨_, h1, h2, h3, h4⟩
      exact ht (cod_eq h.1 h.2 h1 h2 h3 h4)
    · intro hx
      exact absurd (Finset.mem_univ _) hx
    · have h1 : M.val (M.dt l q c r) l q c r = 1 := M.dt_pos ⟨h, rfl, rfl, rfl, rfl⟩
      exact (congrArg (fun z => M.val v l q c r * z) h1).trans (mul_one _)
  · rw [M.val_off v h]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    rw [M.dt_neg, mul_zero]
    rintro ⟨h5, h1, h2, h3, h4⟩
    exact h (by rw [h1, h2, h3, h4]; exact h5)

section maps
variable {Z : Type} [AddCommGroup Z] [Module k Z]

theorem Dat.map_expand (χ : V →ₗ[k] Z) (v : V) :
    χ v = ∑ t : Cod i, M.val v t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) •
      χ (M.dt t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2)) :=
  (congrArg χ (M.expand v)).trans ((map_sum χ _ Finset.univ).trans
    (Finset.sum_congr rfl fun _ _ => map_smul χ _ _))

/-- linear maps are compared on the delta vectors with fitting sizes -/
theorem Dat.lin_ext {φ ψ : V →ₗ[k] Z}
    (h : ∀ (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon), sz p = i + l.val → sz r = i + c.val → φ (M.dt l p c r) = ψ (M.dt l p c r))
    (v : V) : φ v = ψ v := by
  rw [M.map_expand φ v, M.map_expand ψ v]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h1 : sz (nt t.2.1) = i + t.1.val ∧ sz (nt t.2.2.2) = i + t.2.2.1.val
  · rw [h _ _ _ _ h1.1 h1.2]
  · rw [M.val_off v h1, zero_smul, zero_smul]

/-- linear maps are given by arbitrary values on the delta vectors with fitting sizes -/
theorem Dat.exists_lin (b : Fin 3 → Mon → Fin 3 → Mon → Z) :
    ∃ t : V →ₗ[k] Z, ∀ (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon), sz p = i + l.val → sz r = i + c.val →
      t (M.dt l p c r) = b l p c r := by
  refine ⟨∑ x : Cod i, (M.ev x.1 (nt x.2.1) x.2.2.1 (nt x.2.2.2)).smulRight
    (b x.1 (nt x.2.1) x.2.2.1 (nt x.2.2.2)), ?_⟩
  intro l p c r hp hr
  rw [LinearMap.sum_apply]
  refine (Finset.sum_eq_single (cod i l p c r hp hr) ?_ ?_).trans ?_
  · intro t _ ht
    have h1 : M.val (M.dt l p c r) t.1 (nt t.2.1) t.2.2.1 (nt t.2.2.2) = 0 := by
      refine M.dt_neg ?_
      rintro ⟨_, h1, h2, h3, h4⟩
      exact ht (cod_eq hp hr h1.symm h2.symm h3.symm h4.symm)
    rw [LinearMap.smulRight_apply, M.ev_apply, h1, zero_smul]
  · intro hx
    exact absurd (Finset.mem_univ _) hx
  · have h1 : M.val (M.dt l p c r) l p c r = 1 := M.dt_pos ⟨⟨hp, hr⟩, rfl, rfl, rfl, rfl⟩
    exact (congrArg (fun z : k => z • b l p c r) h1).trans (one_smul k _)

end maps

/-! Action on the delta vectors. -/

theorem Dat.act_dt (x : Ix) (q r : Mon) :
    M.act x (M.dt x.a q x.d (r + x.ν)) = M.dt x.b (q + x.μ) x.c r := by
  have hl := x.hl
  have hr := x.hr
  refine M.ext _ _ fun l0 q0 c0 r0 => ?_
  rw [M.val_act]
  by_cases h : (sz (q + x.μ) = i + x.b.val ∧ sz r = i + x.c.val) ∧ l0 = x.b ∧ q0 = q + x.μ ∧
      c0 = x.c ∧ r0 = r
  · obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
    have hle : x.μ ≤ q0 := by
      rw [h4]
      intro c
      show x.μ c ≤ q c + x.μ c
      exact Nat.le_add_left _ _
    rw [M.dt_pos ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩, if_pos ⟨h3, h5, hle⟩]
    rw [sz_add] at h1
    exact M.dt_pos ⟨⟨by omega, by rw [sz_add]; omega⟩, rfl, (sub_iff hle).2 h4, rfl, by rw [h6]⟩
  · rw [M.dt_neg h]
    by_cases h' : l0 = x.b ∧ c0 = x.c ∧ x.μ ≤ q0
    · rw [if_pos h']
      refine M.dt_neg ?_
      rintro ⟨⟨h1, h2⟩, -, h4, -, h6⟩
      rw [sz_add] at h2
      exact h ⟨⟨by rw [sz_add]; omega, by omega⟩, h'.1, (sub_iff h'.2.2).1 h4, h'.2.1,
        add_right_cancel h6⟩
    · rw [if_neg h']

theorem Dat.act_dt_zero (x : Ix) (q r : Mon) (h : ∀ t : Mon, t + x.ν ≠ r) :
    M.act x (M.dt x.a q x.d r) = 0 := by
  refine M.ext _ _ fun l0 q0 c0 r0 => ?_
  rw [M.val_act, M.val_zero, M.dt_neg (fun h' => h r0 h'.2.2.2.2), ite_self]

theorem Dat.act_dt_ne (x : Ix) (l : Fin 3) (q : Mon) (d : Fin 3) (r : Mon)
    (h : ¬ (l = x.a ∧ d = x.d)) : M.act x (M.dt l q d r) = 0 := by
  refine M.ext _ _ fun l0 q0 c0 r0 => ?_
  rw [M.val_act, M.val_zero, M.dt_neg (fun h' => h ⟨h'.2.1.symm, h'.2.2.2.1.symm⟩), ite_self]

/-! The arrows. -/

theorem Dat.val_eps (b c : Fin 3) (v : V) (l0 : Fin 3) (q : Mon) (c0 : Fin 3) (r : Mon) :
    M.val (M.act (eps b c) v) l0 q c0 r = if l0 = b ∧ c0 = c then M.val v l0 q c0 r else 0 := by
  have e : M.val (M.act (eps b c) v) l0 q c0 r =
      if l0 = b ∧ c0 = c ∧ (0 : Mon) ≤ q then M.val v b (q - 0) c (r + 0) else 0 :=
    M.val_act (eps b c) v l0 q c0 r
  rw [e, add_zero, show q - 0 = q from funext fun _ => Nat.sub_zero _]
  by_cases h : l0 = b ∧ c0 = c
  · rw [if_pos h, if_pos ⟨h.1, h.2, fun _ => Nat.zero_le _⟩, h.1, h.2]
  · rw [if_neg h, if_neg (fun h3 => h ⟨h3.1, h3.2.1⟩)]

theorem Dat.val_yr (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : V) (l0 : Fin 3) (q : Mon)
    (c0 : Fin 3) (r : Mon) : M.val (M.act (yr a b c c' h) v) l0 q c0 r =
      if l0 = b ∧ c0 = c then M.val v b q c' (r + s a) else 0 := by
  have e : M.val (M.act (yr a b c c' h) v) l0 q c0 r =
      if l0 = b ∧ c0 = c ∧ (0 : Mon) ≤ q then M.val v b (q - 0) c' (r + s a) else 0 :=
    M.val_act (yr a b c c' h) v l0 q c0 r
  rw [e, show q - 0 = q from funext fun _ => Nat.sub_zero _]
  by_cases h1 : l0 = b ∧ c0 = c
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2, fun _ => Nat.zero_le _⟩]
  · rw [if_neg h1, if_neg (fun h3 => h1 ⟨h3.1, h3.2.1⟩)]

theorem Dat.val_xl (a l l' c : Fin 3) (h : l.val + 1 = l'.val) (v : V) (l0 : Fin 3) (q : Mon)
    (c0 : Fin 3) (r : Mon) : M.val (M.act (xl a l l' c h) v) l0 q c0 r =
      if l0 = l' ∧ c0 = c then L a (fun q => M.val v l q c r) q else 0 := by
  have e : M.val (M.act (xl a l l' c h) v) l0 q c0 r =
      if l0 = l' ∧ c0 = c ∧ s a ≤ q then M.val v l (q - s a) c (r + 0) else 0 :=
    M.val_act (xl a l l' c h) v l0 q c0 r
  rw [e, add_zero]
  by_cases h1 : l0 = l' ∧ c0 = c
  · rw [if_pos h1]
    by_cases h2 : q a = 0
    · rw [L_zero a _ q h2, if_neg (fun h3 => (s_le a q).1 h3.2.2 h2)]
    · rw [if_pos ⟨h1.1, h1.2, (s_le a q).2 h2⟩]
      show _ = if q a = 0 then 0 else M.val v l (q - s a) c r
      rw [if_neg h2]
  · rw [if_neg h1, if_neg (fun h3 => h1 ⟨h3.1, h3.2.1⟩)]

theorem Dat.eps_dt (b c : Fin 3) (p r : Mon) : M.act (eps b c) (M.dt b p c r) = M.dt b p c r := by
  have e : M.act (eps b c) (M.dt b p c (r + 0)) = M.dt b (p + 0) c r := M.act_dt (eps b c) p r
  rwa [add_zero, add_zero] at e

theorem Dat.eps_dt_ne {b c l d : Fin 3} (h : ¬ (l = b ∧ d = c)) (p r : Mon) :
    M.act (eps b c) (M.dt l p d r) = 0 := M.act_dt_ne (eps b c) l p d r h

theorem Dat.yr_dt (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (p r : Mon) :
    M.act (yr a b c c' h) (M.dt b p c' (r + s a)) = M.dt b p c r := by
  have e : M.act (yr a b c c' h) (M.dt b p c' (r + s a)) = M.dt b (p + 0) c r :=
    M.act_dt (yr a b c c' h) p r
  rwa [add_zero] at e

theorem Dat.yr_dt_zero (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (p r : Mon) (hr : r a = 0) :
    M.act (yr a b c c' h) (M.dt b p c' r) = 0 := by
  refine M.act_dt_zero (yr a b c c' h) p r fun t ht => ?_
  have h1 : (t + s a) a = r a := congrFun ht a
  rw [s_self, hr] at h1
  omega

theorem Dat.xl_dt (a l l' c : Fin 3) (h : l.val + 1 = l'.val) (p r : Mon) :
    M.act (xl a l l' c h) (M.dt l p c r) = M.dt l' (p + s a) c r := by
  have e : M.act (xl a l l' c h) (M.dt l p c (r + 0)) = M.dt l' (p + s a) c r :=
    M.act_dt (xl a l l' c h) p r
  rwa [add_zero] at e

/-- a right arrow on delta vectors, read by a linear map to the field -/
theorem Dat.yr_dt_L (g : V →ₗ[k] k) (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (p r : Mon) :
    g (M.act (yr a b c c' h) (M.dt b p c' r)) = L a (fun r => g (M.dt b p c r)) r := by
  by_cases hr : r a = 0
  · rw [M.yr_dt_zero a b c c' h p r hr, L_zero a _ r hr, map_zero]
  · obtain ⟨r2, rfl⟩ := ex_s hr
    rw [M.yr_dt, L_up]

theorem Dat.yr_eps (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : V) :
    M.act (yr a b c c' h) (M.act (eps b c') v) = M.act (yr a b c c' h) v := by
  refine M.ext _ _ fun l0 q c0 r => ?_
  rw [M.val_yr, M.val_yr, M.val_eps, if_pos (⟨rfl, rfl⟩ : b = b ∧ c' = c')]

theorem Dat.eps_yr (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : V) :
    M.act (eps b c) (M.act (yr a b c c' h) v) = M.act (yr a b c c' h) v := by
  refine M.ext _ _ fun l0 q c0 r => ?_
  rw [M.val_eps, M.val_yr]
  by_cases h1 : l0 = b ∧ c0 = c
  · rw [if_pos h1]
  · rw [if_neg h1, if_neg h1]

end basics

end SBRICK.AB
/-! Right use of `key`, for abstract modules of coefficient functions. -/
namespace SBRICK.AB
section right
variable {k : Type} [Field k] {i j : ℕ} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (M : Dat k i V) (N : Dat k j W) (T : Ix → V →ₗ[k] W)

theorem lev : ∀ c c' : Fin 3, c.val + 1 = c'.val → (c = 0 ∧ c' = 1) ∨ (c = 1 ∧ c' = 2) := by
  decide

/-- the cocycle condition for two right arrows -/
def RCoc : Prop := ∀ (a a' b : Fin 3) (h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val)
    (h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val) (v : V),
  N.act (yr a b 0 1 h0) (T (yr a' b 1 2 h1) v) + T (yr a b 0 1 h0) (M.act (yr a' b 1 2 h1) v) =
    N.act (yr a' b 0 1 h0) (T (yr a b 1 2 h1) v) + T (yr a' b 0 1 h0) (M.act (yr a b 1 2 h1) v)

variable {M N T}

theorem right_cocycle (hc : RCoc M N T) (l : Fin 3) (p q r' : Mon) (a b : Fin 3)
    (h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val) (h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val)
    (r : Mon) :
    N.val (T (yr a l 1 2 h1) (M.dt l p 2 r)) l q 1 (r' + s b) +
        L a (fun r => N.val (T (yr b l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r =
      N.val (T (yr b l 1 2 h1) (M.dt l p 2 r)) l q 1 (r' + s a) +
        L b (fun r => N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r := by
  have e := congrArg (fun w => N.val w l q 0 r') (hc b a l h0 h1 (M.dt l p 2 r))
  have e4 : N.val (T (yr b l 0 1 h0) (M.act (yr a l 1 2 h1) (M.dt l p 2 r))) l q 0 r' =
      L a (fun r => N.val (T (yr b l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r :=
    M.yr_dt_L ((N.ev l q 0 r').comp (T (yr b l 0 1 h0))) a l 1 2 h1 p r
  have e5 : N.val (T (yr a l 0 1 h0) (M.act (yr b l 1 2 h1) (M.dt l p 2 r))) l q 0 r' =
      L b (fun r => N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r :=
    M.yr_dt_L ((N.ev l q 0 r').comp (T (yr a l 0 1 h0))) b l 1 2 h1 p r
  have e' : N.val (N.act (yr b l 0 1 h0) (T (yr a l 1 2 h1) (M.dt l p 2 r)) +
      T (yr b l 0 1 h0) (M.act (yr a l 1 2 h1) (M.dt l p 2 r))) l q 0 r' =
    N.val (N.act (yr a l 0 1 h0) (T (yr b l 1 2 h1) (M.dt l p 2 r)) +
      T (yr a l 0 1 h0) (M.act (yr b l 1 2 h1) (M.dt l p 2 r))) l q 0 r' := e
  rw [N.val_add, N.val_add, N.val_yr, N.val_yr, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, e4, e5] at e'
  exact e'

theorem L_neg (a : Fin 3) (f : Mon → k) (r : Mon) : L a (fun r => -f r) r = -L a f r := by
  by_cases h : r a = 0
  · rw [L_zero a _ r h, L_zero a _ r h, neg_zero]
  · obtain ⟨r2, rfl⟩ := ex_s h
    rw [L_up, L_up]

theorem right_kernel (hc : RCoc M N T) :
    ∃ K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k, ∀ (a b c c' : Fin 3)
      (h : c.val + 1 = c'.val) (p q r' : Mon), sz r' = j + c.val →
      ∀ r, N.val (T (yr a b c c' h) (M.dt b p c' r)) b q c r'
        = K b c' r (r' + s a) p q - L a (fun r => K b c r r' p q) r := by
  have h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val := rfl
  have h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val := rfl
  have hk : ∀ (l : Fin 3) (p q : Mon), ∃ t : Fin 3 → Mon → Mon → k,
      (∀ r' : Mon, sz r' = j → ∀ (a : Fin 3) (r : Mon),
        -N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r' = L a (t 0 r') r - t 1 (r' + s a) r) ∧
      (∀ r' : Mon, sz r' = j + 1 → ∀ (a : Fin 3) (r : Mon),
        -N.val (T (yr a l 1 2 h1) (M.dt l p 2 r)) l q 1 r' =
          L a (t 1 r') r - t 2 (r' + s a) r) := by
    intro l p q
    obtain ⟨t0, t1, t2, e0, e1⟩ := key j
      (fun (a : Fin 3) (r' r : Mon) => -N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r')
      (fun (a : Fin 3) (r' r : Mon) => -N.val (T (yr a l 1 2 h1) (M.dt l p 2 r)) l q 1 r')
      (by
        intro r' _ a b
        funext r
        have e := right_cocycle hc l p q r' a b h0 h1 r
        show -N.val (T (yr a l 1 2 h1) (M.dt l p 2 r)) l q 1 (r' + s b) +
            L a (fun r => -N.val (T (yr b l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r =
          -N.val (T (yr b l 1 2 h1) (M.dt l p 2 r)) l q 1 (r' + s a) +
            L b (fun r => -N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r
        rw [L_neg a (fun r => N.val (T (yr b l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r,
          L_neg b (fun r => N.val (T (yr a l 0 1 h0) (M.dt l p 1 r)) l q 0 r') r]
        linear_combination -e)
    exact ⟨fun c => if c = 0 then t0 else if c = 1 then t1 else t2,
      fun r' hr a r => congrFun (e0 r' hr a) r, fun r' hr a r => congrFun (e1 r' hr a) r⟩
  choose t ht using hk
  refine ⟨fun l c r r' p q => t l p q c r' r, ?_⟩
  intro a b c c' h p q r' hr' r
  rcases lev c c' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e := (ht b p q).1 r' hr' a r
    show N.val (T (yr a b 0 1 h) (M.dt b p 1 r)) b q 0 r' =
      t b p q 1 (r' + s a) r - L a (fun r => t b p q 0 r' r) r
    have e2 : L a (fun r => t b p q 0 r' r) r = L a (t b p q 0 r') r := rfl
    rw [e2]
    linear_combination -e
  · have e := (ht b p q).2 r' hr' a r
    show N.val (T (yr a b 1 2 h) (M.dt b p 2 r)) b q 1 r' =
      t b p q 2 (r' + s a) r - L a (fun r => t b p q 1 r' r) r
    have e2 : L a (fun r => t b p q 1 r' r) r = L a (t b p q 1 r') r := rfl
    rw [e2]
    linear_combination -e

/-- linear map with a given kernel (diagonal in the two levels) -/
theorem exists_ker (M : Dat k i V) (N : Dat k j W)
    (K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k) :
    ∃ t : V →ₗ[k] W, ∀ (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon), sz p = i + l.val → sz r = i + c.val →
      ∀ (l0 : Fin 3) (q : Mon) (c0 : Fin 3) (r' : Mon),
      N.val (t (M.dt l p c r)) l0 q c0 r' =
        if (sz q = j + l.val ∧ sz r' = j + c.val) ∧ l0 = l ∧ c0 = c then K l c r r' p q else 0 := by
  have hs : ∀ (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon), Sup j (fun l0 q c0 r' =>
      if (sz q = j + l.val ∧ sz r' = j + c.val) ∧ l0 = l ∧ c0 = c then K l c r r' p q else 0) := by
    intro l p c r l0 q c0 r' h
    have h1 : (sz q = j + l.val ∧ sz r' = j + c.val) ∧ l0 = l ∧ c0 = c := by
      by_contra h2
      exact h (if_neg h2)
    obtain ⟨h2, rfl, rfl⟩ := h1
    exact h2
  obtain ⟨t, ht⟩ := M.exists_lin fun l p c r => N.bld _ (hs l p c r)
  refine ⟨t, fun l p c r hp hr l0 q c0 r' => ?_⟩
  rw [ht l p c r hp hr]
  exact N.val_bld _ _ _ _ _ _

/-- a map with diagonal kernel commutes with the idempotents -/
theorem ker_eps {K : Fin 3 → Fin 3 → Mon → Mon → Mon → Mon → k} {t : V →ₗ[k] W}
    (ht : ∀ (l : Fin 3) (p : Mon) (c : Fin 3) (r : Mon), sz p = i + l.val → sz r = i + c.val →
      ∀ (l0 : Fin 3) (q : Mon) (c0 : Fin 3) (r' : Mon),
      N.val (t (M.dt l p c r)) l0 q c0 r' =
        if (sz q = j + l.val ∧ sz r' = j + c.val) ∧ l0 = l ∧ c0 = c then K l c r r' p q else 0)
    (b c : Fin 3) (v : V) : N.act (eps b c) (t v) = t (M.act (eps b c) v) := by
  refine M.lin_ext (φ := (N.act (eps b c)).comp t) (ψ := t.comp (M.act (eps b c))) ?_ v
  intro l p d r hp hr
  show N.act (eps b c) (t (M.dt l p d r)) = t (M.act (eps b c) (M.dt l p d r))
  refine N.ext _ _ fun l0 q c0 r' => ?_
  rw [N.val_eps]
  by_cases h : l = b ∧ d = c
  · obtain ⟨rfl, rfl⟩ := h
    rw [M.eps_dt, ht l p d r hp hr]
    by_cases h1 : l0 = l ∧ c0 = d
    · rw [if_pos h1]
    · rw [if_neg h1, if_neg fun h2 => h1 h2.2]
  · rw [M.eps_dt_ne h, map_zero, N.val_zero, ht l p d r hp hr]
    by_cases h1 : l0 = b ∧ c0 = c
    · rw [if_pos h1, if_neg fun h2 => h ⟨h2.2.1.symm.trans h1.1, h2.2.2.symm.trans h1.2⟩]
    · rw [if_neg h1]

/-- P5R : right use of `key` -/
theorem right_ab (hc : RCoc M N T)
    (harg : ∀ a b c c' h v, T (yr a b c c' h) (M.act (eps b c') v) = T (yr a b c c' h) v)
    (hval : ∀ a b c c' h v, N.act (eps b c) (T (yr a b c c' h) v) = T (yr a b c c' h) v) :
    ∃ t : V →ₗ[k] W, (∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v)) ∧
      ∀ a b c c' h v, T (yr a b c c' h) v
        = N.act (yr a b c c' h) (t v) - t (M.act (yr a b c c' h) v) := by
  obtain ⟨K, hK⟩ := right_kernel hc
  obtain ⟨t, ht⟩ := exists_ker M N K
  have he := ker_eps ht
  refine ⟨t, he, ?_⟩
  intro a b c c' h v
  refine M.lin_ext (φ := T (yr a b c c' h))
    (ψ := (N.act (yr a b c c' h)).comp t - t.comp (M.act (yr a b c c' h))) ?_ v
  intro l p d r hp hr
  show T (yr a b c c' h) (M.dt l p d r) =
    N.act (yr a b c c' h) (t (M.dt l p d r)) - t (M.act (yr a b c c' h) (M.dt l p d r))
  by_cases hld : l = b ∧ d = c'
  · obtain ⟨rfl, rfl⟩ := hld
    refine N.ext _ _ fun l0 q c0 r' => ?_
    rw [N.val_sub, ← hval, N.val_eps, N.val_yr, ← M.eps_yr a l c d h, ← he, N.val_eps]
    by_cases h2 : l0 = l ∧ c0 = c
    · obtain ⟨rfl, rfl⟩ := h2
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      by_cases h3 : sz q = j + l0.val ∧ sz r' = j + c0.val
      · have h3' : sz (r' + s a) = j + d.val := by
          rw [sz_s, h3.2]
          omega
        rw [hK a l0 c0 d h p q r' h3.2 r, ht l0 p d r hp hr, if_pos ⟨⟨h3.1, h3'⟩, rfl, rfl⟩]
        congr 1
        by_cases h4 : r a = 0
        · rw [L_zero a _ r h4, M.yr_dt_zero a l0 c0 d h p r h4, map_zero, N.val_zero]
        · obtain ⟨r2, rfl⟩ := ex_s h4
          have h5 : sz r2 = i + c0.val := by
            rw [sz_s] at hr
            omega
          rw [L_up, M.yr_dt, ht l0 p c0 r2 hp h5, if_pos ⟨h3, rfl, rfl⟩]
      · have h3' : ¬ (sz q = j + l0.val ∧ sz (r' + s a) = j + d.val) := by
          rintro ⟨h4, h5⟩
          rw [sz_s] at h5
          exact h3 ⟨h4, by omega⟩
        rw [N.val_off _ h3, N.val_off _ h3', N.val_off _ h3, sub_zero]
    · rw [if_neg h2, if_neg h2, if_neg h2, sub_zero]
  · rw [← harg, M.eps_dt_ne hld, map_zero, ← N.yr_eps, he, M.eps_dt_ne hld, map_zero, map_zero,
      ← M.yr_eps, M.eps_dt_ne hld, map_zero, map_zero, sub_zero]

end right
end SBRICK.AB
/-! Right use of `key` for the modules `MM k i`. -/
namespace SBRICK
section right
variable {k : Type} [Field k]

/-- the modules `MM k i` are modules of coefficient functions -/
def dat (i : ℕ) : AB.Dat k i (MM k i) where
  val m := m.1
  act x :=
    { toFun := fun m => u k x • m
      map_add' := fun m n => Subtype.ext ((U k x).map_add m.1 n.1)
      map_smul' := fun t m => Subtype.ext ((U k x).map_smul t m.1) }
  val_add _ _ _ _ _ _ := rfl
  val_smul _ _ _ _ _ _ := rfl
  val_act _ _ _ _ _ _ := rfl
  supp v := v.2
  ext _ _ h := Subtype.ext (funext fun l => funext fun q => funext fun c => funext fun r => h l q c r)
  bld f h := ⟨f, h⟩
  val_bld _ _ _ _ _ _ := rfl

theorem yr_yr (a a' b : Fin 3) (h0 : (0 : Fin 3).val + 1 = (1 : Fin 3).val)
    (h1 : (1 : Fin 3).val + 1 = (2 : Fin 3).val) :
    u k (yr a b 0 1 h0) * u k (yr a' b 1 2 h1) = u k (yr a' b 0 1 h0) * u k (yr a b 1 2 h1) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l q c1 r
  show U k (yr a b 0 1 h0) (U k (yr a' b 1 2 h1) f) l q c1 r
    = U k (yr a' b 0 1 h0) (U k (yr a b 1 2 h1) f) l q c1 r
  have e : ∀ (x : Fin 3) (r : Mon), U k (yr x b 1 2 h1) f b q 1 r = f b q 2 (r + s x) := by
    intro x r
    rw [yr_val, if_pos ⟨rfl, rfl⟩]
  rw [yr_val a b 0 1 h0 (U k (yr a' b 1 2 h1) f), yr_val a' b 0 1 h0 (U k (yr a b 1 2 h1) f),
    e, e, s_comm]

theorem yr_eps (a b c c' : Fin 3) (h : c.val + 1 = c'.val) :
    u k (yr a b c c' h) * u k (eps b c') = u k (yr a b c c' h) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l1 q c1 r
  show U k (yr a b c c' h) (U k (eps b c') f) l1 q c1 r = U k (yr a b c c' h) f l1 q c1 r
  have e : U k (eps b c') f b q c' (r + s a) = f b q c' (r + s a) := by
    rw [eps_val, if_pos ⟨rfl, rfl⟩]
  rw [yr_val, yr_val, e]

theorem eps_yr (a b c c' : Fin 3) (h : c.val + 1 = c'.val) :
    u k (eps b c) * u k (yr a b c c' h) = u k (yr a b c c' h) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext l1 q c1 r
  show U k (eps b c) (U k (yr a b c c' h) f) l1 q c1 r = U k (yr a b c c' h) f l1 q c1 r
  rw [eps_val, yr_val]
  by_cases h1 : l1 = b ∧ c1 = c
  · rw [if_pos h1]
  · rw [if_neg h1, if_neg h1]

end right

/-- P5R : right use of `key` -/
theorem der_right (k : Type) [Field k] (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j))
    (hD : IsDer k i j D) (he : ∀ b c, D (u k (eps b c)) = 0) :
    ∃ t : MM k i →ₗ[k] MM k j, (∀ b c m, u k (eps b c) • t m = t (u k (eps b c) • m)) ∧
      ∀ a b c c' h m, D (u k (yr a b c c' h)) m
        = u k (yr a b c c' h) • t m - t (u k (yr a b c c' h) • m) := by
  have h0 : ∀ (b c : Fin 3) (m : MM k i), D (u k (eps b c)) m = 0 := fun b c m => by
    rw [he b c]
    rfl
  have hc : AB.RCoc (dat i) (dat j) (fun x => D (u k x)) := by
    intro a a' b h0 h1 v
    have e1 := hD (u k (yr a b 0 1 h0)) (u k (yr a' b 1 2 h1)) v
    have e2 := hD (u k (yr a' b 0 1 h0)) (u k (yr a b 1 2 h1)) v
    rw [yr_yr a a' b h0 h1] at e1
    exact e1.symm.trans e2
  have harg : ∀ (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : MM k i),
      D (u k (yr a b c c' h)) (u k (eps b c') • v) = D (u k (yr a b c c' h)) v := by
    intro a b c c' h v
    have e := hD (u k (yr a b c c' h)) (u k (eps b c')) v
    have hz : u k (yr a b c c' h) • (0 : MM k j) = 0 := Subtype.ext (U k (yr a b c c' h)).map_zero
    rw [yr_eps, h0, hz, zero_add] at e
    exact e.symm
  have hval : ∀ (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : MM k i),
      u k (eps b c) • D (u k (yr a b c c' h)) v = D (u k (yr a b c c' h)) v := by
    intro a b c c' h v
    have e := hD (u k (eps b c)) (u k (yr a b c c' h)) v
    rw [eps_yr, h0, add_zero] at e
    exact e.symm
  exact AB.right_ab (M := dat i) (N := dat j) (T := fun x => D (u k x)) hc harg hval

end SBRICK

namespace SBRICK
variable (k : Type) [Field k]

theorem g_sz_zero {m : Mon} (h : sz m = 0) : m = 0 := by
  have h' : m 0 + m 1 + m 2 = 0 := h
  have h3 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by omega
  funext c
  fin_cases c
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2

theorem g_sz_pos {m : Mon} (h : sz m ≠ 0) : ∃ (a : Fin 3) (m' : Mon), m = m' + s a := by
  have h' : ¬ (m 0 + m 1 + m 2 = 0) := h
  have h3 : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by omega
  rcases h3 with h | h | h
  · obtain ⟨q, hq⟩ := ex_s h
    exact ⟨_, q, hq⟩
  · obtain ⟨q, hq⟩ := ex_s h
    exact ⟨_, q, hq⟩
  · obtain ⟨q, hq⟩ := ex_s h
    exact ⟨_, q, hq⟩

/-- The product of two composable basis elements. -/
theorem g_comp (x y z : Ix) (h1 : x.a = y.b) (h2 : x.d = y.c) (hb : z.b = x.b) (ha : z.a = y.a)
    (hc : z.c = x.c) (hd : z.d = y.d) (hm : z.μ = x.μ + y.μ) (hn : z.ν = x.ν + y.ν) :
    U k x * U k y = U k z := by
  refine LinearMap.ext fun f => ?_
  funext l q l' r
  show (if l = x.b ∧ l' = x.c ∧ x.μ ≤ q then
      (if x.a = y.b ∧ x.d = y.c ∧ y.μ ≤ q - x.μ then
        f y.a (q - x.μ - y.μ) y.d (r + x.ν + y.ν) else 0) else 0) =
    if l = z.b ∧ l' = z.c ∧ z.μ ≤ q then f z.a (q - z.μ) z.d (r + z.ν) else 0
  by_cases c1 : l = x.b ∧ l' = x.c ∧ x.μ ≤ q
  · rw [if_pos c1]
    by_cases c2 : y.μ ≤ q - x.μ
    · have c3 : z.μ ≤ q := by
        intro c
        have g1 : x.μ c ≤ q c := c1.2.2 c
        have g2 : y.μ c ≤ q c - x.μ c := c2 c
        rw [hm]
        show x.μ c + y.μ c ≤ q c
        omega
      have e1 : q - x.μ - y.μ = q - z.μ := by
        funext c
        rw [hm]
        exact Nat.sub_sub _ _ _
      have e2 : r + x.ν + y.ν = r + z.ν := by rw [hn, add_assoc]
      rw [if_pos ⟨h1, h2, c2⟩, if_pos ⟨c1.1.trans hb.symm, c1.2.1.trans hc.symm, c3⟩, e1, e2,
        ha, hd]
    · rw [if_neg (fun h => c2 h.2.2), if_neg]
      rintro ⟨_, _, e3⟩
      refine c2 fun c => ?_
      have g1 : z.μ c ≤ q c := e3 c
      have g2 : z.μ c = x.μ c + y.μ c := congrFun hm c
      show y.μ c ≤ q c - x.μ c
      omega
  · rw [if_neg c1, if_neg]
    rintro ⟨e1, e2, e3⟩
    refine c1 ⟨e1.trans hb, e2.trans hc, fun c => ?_⟩
    have g1 : z.μ c ≤ q c := e3 c
    have g2 : z.μ c = x.μ c + y.μ c := congrFun hm c
    show x.μ c ≤ q c
    omega

theorem g_eps (x : Ix) (h1 : x.μ = 0) (h2 : x.ν = 0) : x = eps x.b x.c := by
  obtain ⟨b, a, μ, c, d, ν, hl, hr⟩ := x
  change μ = 0 at h1
  change ν = 0 at h2
  subst h1
  subst h2
  have z : sz 0 = 0 := rfl
  have e1 : a = b := Fin.ext (by omega)
  have e2 : c = d := Fin.ext (by omega)
  subst e1
  subst e2
  rfl

/-- P5G : the arrows generate -/
theorem der_gen (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) (hx : ∀ a l l' c h, D (u k (xl a l l' c h)) = 0)
    (hy : ∀ a b c c' h, D (u k (yr a b c c' h)) = 0) : D = 0 := by
  have step : ∀ (r : RR k) (a b : RR k), a * b = r → D a = 0 → D b = 0 → D r = 0 := by
    intro r a b hr ha hb
    refine LinearMap.ext fun m => ?_
    have h := hD a b m
    rw [hr, ha, hb, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, add_zero] at h
    rw [h, LinearMap.zero_apply]
  have main : ∀ (n : ℕ) (x : Ix), sz x.μ + sz x.ν = n → D (u k x) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hn
      rw [g_eps x (g_sz_zero (by omega)) (g_sz_zero (by omega))]
      exact he _ _
    | succ n ih =>
      intro x hn
      have hl := x.hl
      have hr := x.hr
      have hdl := x.d.isLt
      have hbl := x.b.isLt
      by_cases h : sz x.μ = 0
      · obtain ⟨a0, m', hm⟩ := g_sz_pos (m := x.ν) (by omega)
        have z1 : sz x.ν = sz m' + 1 := by rw [hm, sz_s]
        have hc : x.c.val + 1 < 3 := by omega
        have hy1 : x.c.val + 1 + sz m' = x.d.val := by omega
        refine step _ (u k (yr a0 x.b x.c ⟨x.c.val + 1, hc⟩ rfl))
          (u k ⟨x.b, x.a, x.μ, ⟨x.c.val + 1, hc⟩, x.d, m', x.hl, hy1⟩)
          (Subtype.ext (g_comp k _ _ _ rfl rfl rfl rfl rfl rfl (zero_add _).symm
            (hm.trans (add_comm _ _)))) (hy _ _ _ _ _) (ih _ ?_)
        show sz x.μ + sz m' = n
        omega
      · obtain ⟨a0, m', hm⟩ := g_sz_pos (m := x.μ) h
        have z1 : sz x.μ = sz m' + 1 := by rw [hm, sz_s]
        have hc : x.b.val - 1 < 3 := by omega
        have hc1 : x.b.val - 1 + 1 = x.b.val := by omega
        have hy1 : x.a.val + sz m' = x.b.val - 1 := by omega
        refine step _ (u k (xl a0 ⟨x.b.val - 1, hc⟩ x.b x.c hc1))
          (u k ⟨⟨x.b.val - 1, hc⟩, x.a, m', x.c, x.d, x.ν, hy1, x.hr⟩)
          (Subtype.ext (g_comp k _ _ _ rfl rfl rfl rfl rfl rfl (hm.trans (add_comm _ _))
            (zero_add _).symm)) (hx _ _ _ _ _) (ih _ ?_)
        show sz m' + sz x.ν = n
        omega
  refine LinearMap.ext fun r => ?_
  show D r = 0
  exact RR_induction k (p := fun r => D r = 0) (fun x => main _ x rfl) (map_zero D)
    (fun x y h1 h2 => by rw [map_add, h1, h2, add_zero])
    (fun c x h => by rw [map_smul, h, smul_zero]) r
end SBRICK

namespace SBRICK.ZT
variable (k : Type) [Field k]

/-- P5T : i < j, a left cocycle that is right linear is zero -/
theorem _root_.SBRICK.der_zero (i j : ℕ) (hij : i < j) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) (hy : ∀ a b c c' h, D (u k (yr a b c c' h)) = 0) :
    ∀ a l l' c h, D (u k (xl a l l' c h)) = 0 := by
  intro a l l' c h
  have C1 : ∀ (b c c' : Fin 3) (hc : c.val + 1 = c'.val) (m : MM k i),
      D (u k (xl a l l' c h)) (u k (yr b l c c' hc) • m) =
        u k (yr b l' c c' hc) • D (u k (xl a l l' c' h)) m := by
    intro b c c' hc m
    have e1 := hD (u k (xl a l l' c h)) (u k (yr b l c c' hc)) m
    have e2 := hD (u k (yr b l' c c' hc)) (u k (xl a l l' c' h)) m
    rw [hy b l c c' hc, LinearMap.zero_apply, smul_zero, zero_add] at e1
    rw [hy b l' c c' hc, LinearMap.zero_apply, add_zero] at e2
    rw [← e1, ← e2, xl_yr]
  have C2 : ∀ (c : Fin 3) (m : MM k i), D (u k (xl a l l' c h)) (u k (eps l c) • m) =
      D (u k (xl a l l' c h)) m := by
    intro c m
    have e1 := hD (u k (xl a l l' c h)) (u k (eps l c)) m
    rw [he l c, LinearMap.zero_apply, smul_zero, zero_add, xl_eps] at e1
    exact e1.symm
  have C3 : ∀ (c : Fin 3) (m : MM k i), u k (eps l' c) • D (u k (xl a l l' c h)) m =
      D (u k (xl a l l' c h)) m := by
    intro c m
    have e1 := hD (u k (eps l' c)) (u k (xl a l l' c h)) m
    rw [he l' c, LinearMap.zero_apply, add_zero, eps_xl] at e1
    exact e1.symm
  have h12 : (1 : Fin 3).val + 1 = (2 : Fin 3).val := rfl
  have h01 : (0 : Fin 3).val + 1 = (1 : Fin 3).val := rfl
  have T2 : ∀ p r, D (u k (xl a l l' 2 h)) (dd i l p 2 r) = 0 := by
    intro p r
    by_cases hs : sz p = i + l.val ∧ sz r = i + (2 : Fin 3).val
    · have hr : sz r = i + 2 := hs.2
      apply ext_ev
      intro l0 q c0 r'
      rw [map_zero]
      by_cases h1 : l0 = l' ∧ c0 = 2
      · rw [h1.1, h1.2]
        by_cases hr' : sz r' = j + 2
        · have G : ∀ (b : Fin 3) (r1 : Mon),
              (fun r0 : Mon => ev j l' q 2 (r1 + s b) (D (u k (xl a l l' 2 h)) (dd i l p 2 r0))) =
                L b (fun r0 : Mon => ev j l' q 1 r1 (D (u k (xl a l l' 1 h)) (dd i l p 1 r0))) := by
            intro b r1
            funext r0
            have e1 : ev j l' q 2 (r1 + s b) (D (u k (xl a l l' 2 h)) (dd i l p 2 r0)) =
                ev j l' q 1 r1 (u k (yr b l' 1 2 h12) • D (u k (xl a l l' 2 h)) (dd i l p 2 r0)) := by
              rw [ev_yr, if_pos (⟨rfl, rfl⟩ : l' = l' ∧ (1 : Fin 3) = 1)]
            rw [e1, ← C1]
            by_cases hb : r0 b = 0
            · rw [yr_dt0 i b l 1 2 h12 p r0 hb, map_zero, map_zero, L_zero b _ r0 hb]
            · obtain ⟨r2, rfl⟩ := ex_s hb
              rw [yr_dt, L_up]
          refine core_zero (i := j + 2)
            (g := fun r1 r0 => ev j l' q 2 r1 (D (u k (xl a l l' 2 h)) (dd i l p 2 r0)))
            ?_ r' r hr' (by omega)
          intro q1 _ b b'
          show L b (fun r0 : Mon => ev j l' q 2 (q1 + s b') (D (u k (xl a l l' 2 h)) (dd i l p 2 r0))) =
            L b' (fun r0 : Mon => ev j l' q 2 (q1 + s b) (D (u k (xl a l l' 2 h)) (dd i l p 2 r0)))
          rw [G b' q1, G b q1]
          exact L_comm _ _ _
        · have n1 : ¬ (sz q = j + l'.val ∧ sz r' = j + (2 : Fin 3).val) := fun h3 => hr' h3.2
          exact ev_supp _ _ _ _ _ n1
      · rw [← C3 2 (dd i l p 2 r), ev_eps, if_neg h1]
    · rw [dd_bad hs, map_zero]
  have T1 : ∀ p r, D (u k (xl a l l' 1 h)) (dd i l p 1 r) = 0 := by
    intro p r
    rw [← yr_dt i 0 l 1 2 h12, C1, T2, smul_zero]
  have T0 : ∀ p r, D (u k (xl a l l' 0 h)) (dd i l p 0 r) = 0 := by
    intro p r
    rw [← yr_dt i 0 l 0 1 h01, C1, T1, smul_zero]
  have T : ∀ (c : Fin 3) p r, D (u k (xl a l l' c h)) (dd i l p c r) = 0 := by
    intro c
    fin_cases c
    · exact T0
    · exact T1
    · exact T2
  refine ext_dd fun l1 p d r _ _ => ?_
  rw [LinearMap.zero_apply]
  by_cases h1 : l1 = l ∧ d = c
  · rw [h1.1, h1.2]
    exact T c p r
  · rw [← C2, eps_dd, if_neg h1, map_zero]

end SBRICK.ZT

/-! The right solution can be made left linear. Here `T x` are the values of a derivation that vanishes on
the idempotents and on the left arrows. -/
namespace SBRICK.AB
section shape
variable {k : Type} [Field k] {i j : ℕ} {V W : Type} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

theorem sd_sumv (M : Dat k i V) (S : Finset Mon) (g : Mon → V) (l : Fin 3) (q : Mon) (l' : Fin 3)
    (r : Mon) : M.val (∑ p ∈ S, g p) l q l' r = ∑ p ∈ S, M.val (g p) l q l' r :=
  map_sum (M.ev l q l' r) g S

theorem sl_sup (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) (m : V) :
    Sup i (fun l q l' r =>
      if l = b ∧ q = p ∧ sz p = i + b.val then M.val m b' p' l' r else 0) := by
  intro l q l' r h
  have h' : (if l = b ∧ q = p ∧ sz p = i + b.val then M.val m b' p' l' r else 0) ≠ 0 := h
  by_cases hc : l = b ∧ q = p ∧ sz p = i + b.val
  · rw [if_pos hc] at h'
    exact ⟨by rw [hc.1, hc.2.1]; exact hc.2.2, (M.supp m _ _ _ _ h').2⟩
  · rw [if_neg hc] at h'
    exact absurd rfl h'

/-- the slice at left position `(b', p')`, moved to left position `(b, p)` -/
def sl (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) : V →ₗ[k] V where
  toFun m := M.bld _ (sl_sup M b p b' p' m)
  map_add' x y := by
    refine M.ext _ _ fun l q l' r => ?_
    rw [M.val_add, M.val_bld, M.val_bld, M.val_bld]
    by_cases hc : l = b ∧ q = p ∧ sz p = i + b.val
    · rw [if_pos hc, if_pos hc, if_pos hc, M.val_add]
    · rw [if_neg hc, if_neg hc, if_neg hc, add_zero]
  map_smul' t x := by
    refine M.ext _ _ fun l q l' r => ?_
    rw [RingHom.id_apply, M.val_smul, M.val_bld, M.val_bld]
    by_cases hc : l = b ∧ q = p ∧ sz p = i + b.val
    · rw [if_pos hc, if_pos hc, M.val_smul]
    · rw [if_neg hc, if_neg hc, mul_zero]

theorem sl_apply (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) (m : V)
    (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) : M.val (sl M b p b' p' m) l q l' r =
      if l = b ∧ q = p ∧ sz p = i + b.val then M.val m b' p' l' r else 0 :=
  M.val_bld _ (sl_sup M b p b' p' m) l q l' r

theorem sl_zero (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) (m : V)
    (h : sz p ≠ i + b.val) : sl M b p b' p' m = 0 := by
  refine M.ext _ _ fun l q l' r => ?_
  rw [sl_apply, M.val_zero]
  exact if_neg fun h' => h h'.2.2

/-- an element without entries at left position `(b', p')` has slice zero -/
theorem sl_src (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) (m : V)
    (h : ∀ l' r, M.val m b' p' l' r = 0) : sl M b p b' p' m = 0 := by
  refine M.ext _ _ fun l q l' r => ?_
  rw [sl_apply, h, ite_self, M.val_zero]

theorem sl_src_sz (M : Dat k i V) (b : Fin 3) (p : Mon) (b' : Fin 3) (p' : Mon) (m : V)
    (h : sz p' ≠ i + b'.val) : sl M b p b' p' m = 0 := by
  refine sl_src M b p b' p' m fun l' r => ?_
  by_contra h1
  exact h (M.supp m _ _ _ _ h1).1

theorem sl_xl (M : Dat k i V) (a l l1 c : Fin 3) (h : l.val + 1 = l1.val) (p : Mon) (b' : Fin 3)
    (p' : Mon) (m : V) : M.act (xl a l l1 c h) (sl M l p b' p' m) =
      M.act (eps l1 c) (sl M l1 (p + s a) b' p' m) := by
  refine M.ext _ _ fun b q l' r => ?_
  rw [M.val_xl, M.val_eps]
  by_cases h1 : b = l1 ∧ l' = c
  · rw [if_pos h1, if_pos h1, sl_apply, h1.2]
    by_cases hq : q a = 0
    · have h4 : ¬ (b = l1 ∧ q = p + s a ∧ sz (p + s a) = i + l1.val) := by
        rintro ⟨_, e1, _⟩
        rw [e1, s_self] at hq
        exact absurd hq (Nat.succ_ne_zero _)
      rw [L_zero a _ q hq, if_neg h4]
    · obtain ⟨q', rfl⟩ := ex_s hq
      rw [L_up, sl_apply]
      by_cases h2 : q' = p ∧ sz p = i + l.val
      · have h3 : l = l ∧ q' = p ∧ sz p = i + l.val := ⟨rfl, h2⟩
        have h4 : b = l1 ∧ q' + s a = p + s a ∧ sz (p + s a) = i + l1.val :=
          ⟨h1.1, by rw [h2.1], by rw [sz_s, h2.2]; omega⟩
        rw [if_pos h3, if_pos h4]
      · have h3 : ¬ (l = l ∧ q' = p ∧ sz p = i + l.val) := fun h' => h2 h'.2
        have h4 : ¬ (b = l1 ∧ q' + s a = p + s a ∧ sz (p + s a) = i + l1.val) := by
          rintro ⟨_, e1, e2⟩
          rw [sz_s] at e2
          exact h2 ⟨s_cancel e1, by omega⟩
        rw [if_neg h3, if_neg h4]
  · rw [if_neg h1, if_neg h1]

/-- what is used of the values `T x` of the derivation -/
structure SCoc (M : Dat k i V) (N : Dat k j W) (T : Ix → V →ₗ[k] W) : Prop where
  harg : ∀ a b c c' h v, T (yr a b c c' h) (M.act (eps b c') v) = T (yr a b c c' h) v
  hval : ∀ a b c c' h v, N.act (eps b c) (T (yr a b c c' h) v) = T (yr a b c c' h) v
  hxl : ∀ a a' l l1 c c' h h' v, T (yr a' l1 c c' h') (M.act (xl a l l1 c' h) v) =
    N.act (xl a l l1 c h) (T (yr a' l c c' h') v)

/-- the corner monomial -/
def crn (i : ℕ) : Mon := ![i, 0, 0]

theorem sz_crn (i : ℕ) : sz (crn i) = i := by
  show i + 0 + 0 = i
  omega

theorem sd_step {M : Dat k i V} {N : Dat k j W} {T : Ix → V →ₗ[k] W} (hT : SCoc M N T)
    (a a' l l1 c c' : Fin 3) (h : l.val + 1 = l1.val) (h' : c.val + 1 = c'.val)
    (p : Mon) (b' : Fin 3) (p' : Mon) (m : V) (q r : Mon) :
    N.val (T (yr a' l1 c c' h') (sl M l1 (p + s a) b' p' m)) l1 q c r =
      L a (fun q => N.val (T (yr a' l c c' h') (sl M l p b' p' m)) l q c r) q := by
  have h1 : l1 = l1 ∧ c = c := ⟨rfl, rfl⟩
  have e : T (yr a' l1 c c' h') (sl M l1 (p + s a) b' p' m) =
      N.act (xl a l l1 c h) (T (yr a' l c c' h') (sl M l p b' p' m)) := by
    rw [← hT.harg a' l1 c c' h' (sl M l1 (p + s a) b' p' m), ← sl_xl M a l l1 c' h p b' p' m]
    exact hT.hxl a a' l l1 c c' h h' _
  rw [e, N.val_xl, if_pos h1]

theorem sd_val {M : Dat k i V} {N : Dat k j W} {T : Ix → V →ₗ[k] W} (hT : SCoc M N T)
    (hij : j ≤ i) (a' c c' : Fin 3) (h' : c.val + 1 = c'.val) (b' : Fin 3) (p' : Mon)
    (m : V) (r : Mon) : ∀ (n : ℕ) (b : Fin 3), b.val = n → ∀ p q : Mon,
      N.val (T (yr a' b c c' h') (sl M b p b' p' m)) b q c r =
        if j = i ∧ q = p ∧ sz p = i + b.val then
          N.val (T (yr a' 0 c c' h') (sl M 0 (crn i) b' p' m)) 0 (crn i) c r else 0 := by
  intro n
  induction n with
  | zero =>
    intro b hb p q
    obtain rfl : b = 0 := Fin.ext hb
    have h00 : ((0 : Fin 3)).val = 0 := rfl
    obtain ⟨g, hg⟩ : ∃ g : Mon → Mon → k, ∀ p q,
        g p q = N.val (T (yr a' 0 c c' h') (sl M 0 p b' p' m)) 0 q c r :=
      ⟨fun p q => N.val (T (yr a' 0 c c' h') (sl M 0 p b' p' m)) 0 q c r, fun _ _ => rfl⟩
    have hg' : ∀ p, g p = fun q => N.val (T (yr a' 0 c c' h') (sl M 0 p b' p' m)) 0 q c r :=
      fun p => funext (hg p)
    have H : ∀ q0, sz q0 + 1 = i → ∀ a1 a2, L a1 (g (q0 + s a2)) = L a2 (g (q0 + s a1)) := by
      intro q0 _ a1 a2
      rw [hg' (q0 + s a2), hg' (q0 + s a1)]
      funext q
      have e1 := sd_step hT a1 a' 0 1 c c' rfl h' (q0 + s a2) b' p' m q r
      have e2 := sd_step hT a2 a' 0 1 c c' rfl h' (q0 + s a1) b' p' m q r
      rw [s_comm q0 a2 a1] at e1
      exact e1.symm.trans e2
    rw [← hg p q, ← hg (crn i) (crn i)]
    by_cases hp : sz p = i
    · by_cases hc : j = i ∧ q = p ∧ sz p = i + (0 : Fin 3).val
      · rw [if_pos hc, hc.2.1]
        exact core_const H p (crn i) hp (sz_crn i)
      · rw [if_neg hc]
        by_contra hne
        have hs : sz q = j := by
          have hne' := hne
          rw [hg p q] at hne'
          have h3 := (N.supp _ _ _ _ _ hne').1
          rw [h00] at h3
          exact h3
        by_cases hji : j = i
        · refine hne (core_diag H p q hp (by omega) ?_)
          intro e
          exact hc ⟨hji, e.symm, by rw [h00]; exact hp⟩
        · exact hne (core_zero H p q hp (by omega))
    · have hp' : sz p ≠ i + (0 : Fin 3).val := by rw [h00]; exact hp
      have hc : ¬ (j = i ∧ q = p ∧ sz p = i + (0 : Fin 3).val) := fun h => hp' h.2.2
      rw [if_neg hc, hg p q, sl_zero M 0 p b' p' m hp', map_zero, N.val_zero]
  | succ n ih =>
    intro b hb p q
    by_cases hp : sz p = i + b.val
    · obtain ⟨a, ha⟩ : ∃ a, p a ≠ 0 := by
        by_contra hall
        have h0 : p 0 = 0 := by by_contra h; exact hall ⟨0, h⟩
        have h1 : p 1 = 0 := by by_contra h; exact hall ⟨1, h⟩
        have h2 : p 2 = 0 := by by_contra h; exact hall ⟨2, h⟩
        unfold sz at hp
        omega
      obtain ⟨p1, rfl⟩ := ex_s ha
      have hb3 := b.isLt
      obtain ⟨l, hl⟩ : ∃ l : Fin 3, l.val = n := ⟨⟨n, by omega⟩, rfl⟩
      have h : l.val + 1 = b.val := by omega
      rw [sd_step hT a a' l b c c' h h' p1 b' p' m q r]
      by_cases hq : q a = 0
      · have hc : ¬ (j = i ∧ q = p1 + s a ∧ sz (p1 + s a) = i + b.val) := by
          rintro ⟨_, e1, _⟩
          rw [e1] at hq
          exact ha hq
        rw [L_zero a _ q hq, if_neg hc]
      · obtain ⟨q', rfl⟩ := ex_s hq
        rw [L_up, ih l hl p1 q']
        rw [sz_s] at hp
        by_cases hc : j = i ∧ q' = p1
        · have h1 : j = i ∧ q' = p1 ∧ sz p1 = i + l.val := ⟨hc.1, hc.2, by omega⟩
          have h2 : j = i ∧ q' + s a = p1 + s a ∧ sz (p1 + s a) = i + b.val :=
            ⟨hc.1, by rw [hc.2], by rw [sz_s]; exact hp⟩
          rw [if_pos h1, if_pos h2]
        · have h1 : ¬ (j = i ∧ q' = p1 ∧ sz p1 = i + l.val) := fun h => hc ⟨h.1, h.2.1⟩
          have h2 : ¬ (j = i ∧ q' + s a = p1 + s a ∧ sz (p1 + s a) = i + b.val) :=
            fun h => hc ⟨h.1, s_cancel h.2.1⟩
          rw [if_neg h1, if_neg h2]
    · have hc : ¬ (j = i ∧ q = p ∧ sz p = i + b.val) := fun h => hp h.2.2
      rw [if_neg hc, sl_zero M b p b' p' m hp, map_zero, N.val_zero]

theorem mem_box (b : Fin 3) (q : Mon) (h : sz q = i + b.val) :
    q ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range (i + 3)) := by
  rw [Fintype.mem_piFinset]
  intro a
  rw [Finset.mem_range]
  exact sz_bound i b q h a

/-- the decomposition of one left level into slices -/
theorem sd_sum (M : Dat k i V) (b c' : Fin 3) (m : V) :
    M.act (eps b c') m = M.act (eps b c')
      (∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range (i + 3)), sl M b p b p m) := by
  refine M.ext _ _ fun l q l' r => ?_
  rw [M.val_eps, M.val_eps]
  by_cases h : l = b ∧ l' = c'
  · rw [if_pos h, if_pos h, h.1]
    symm
    refine ((sd_sumv M _ _ b q l' r).trans
      (Finset.sum_congr rfl fun p _ => sl_apply M b p b p m b q l' r)).trans ?_
    refine (Finset.sum_eq_single q ?_ ?_).trans ?_
    · intro p _ hp
      exact if_neg fun h' => hp h'.2.1.symm
    · intro hq
      exact if_neg fun h' => hq (mem_box b q h'.2.2)
    · by_cases hs : sz q = i + b.val
      · exact if_pos ⟨rfl, rfl, hs⟩
      · have hn : ¬ (b = b ∧ q = q ∧ sz q = i + b.val) := fun h' => hs h'.2.2
        rw [if_neg hn]
        by_contra h1
        exact hs (M.supp m _ _ _ _ (Ne.symm h1)).1
  · rw [if_neg h, if_neg h]

theorem sd_main {M : Dat k i V} {N : Dat k j W} {T : Ix → V →ₗ[k] W} (hT : SCoc M N T)
    (hij : j ≤ i) (a' b c c' : Fin 3) (h' : c.val + 1 = c'.val) (m : V) (q r : Mon) :
    N.val (T (yr a' b c c' h') m) b q c r =
      if j = i ∧ sz q = i + b.val then
        N.val (T (yr a' 0 c c' h') (sl M 0 (crn i) b q m)) 0 (crn i) c r else 0 := by
  have E : T (yr a' b c c' h') m =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range (i + 3)),
        T (yr a' b c c' h') (sl M b p b p m) := by
    rw [← map_sum, ← hT.harg a' b c c' h' m, sd_sum M b c' m, hT.harg a' b c c' h']
  rw [E]
  refine ((sd_sumv N _ _ b q c r).trans (Finset.sum_congr rfl fun p _ =>
    sd_val hT hij a' c c' h' b p m r b.val b rfl p q)).trans ?_
  refine (Finset.sum_eq_single q ?_ ?_).trans ?_
  · intro p _ hp
    exact if_neg fun h => hp h.2.1.symm
  · intro hq
    exact if_neg fun h => hq (mem_box b q h.2.2)
  · by_cases hc : j = i ∧ sz q = i + b.val
    · have h1 : j = i ∧ q = q ∧ sz q = i + b.val := ⟨hc.1, rfl, hc.2⟩
      rw [if_pos hc, if_pos h1]
    · have h1 : ¬ (j = i ∧ q = q ∧ sz q = i + b.val) := fun h => hc ⟨h.1, h.2.2⟩
      rw [if_neg hc, if_neg h1]

theorem sh_sup (M : Dat k i V) (N : Dat k i W) (t : V →ₗ[k] W) (m : V) :
    Sup i (fun b p l' r => N.val (t (sl M 0 (crn i) b p m)) 0 (crn i) l' r) := by
  intro b p l' r h
  have h' : N.val (t (sl M 0 (crn i) b p m)) 0 (crn i) l' r ≠ 0 := h
  refine ⟨?_, (N.supp _ _ _ _ _ h').2⟩
  by_contra hs
  rw [sl_src_sz M 0 (crn i) b p m hs, map_zero, N.val_zero] at h'
  exact h' rfl

/-- the left linear map with the same right kernel as `t` at the corner -/
def sh (M : Dat k i V) (N : Dat k i W) (t : V →ₗ[k] W) : V →ₗ[k] W where
  toFun m := N.bld _ (sh_sup M N t m)
  map_add' x y := by
    refine N.ext _ _ fun b p l' r => ?_
    rw [N.val_add, N.val_bld, N.val_bld, N.val_bld, map_add, map_add, N.val_add]
  map_smul' c x := by
    refine N.ext _ _ fun b p l' r => ?_
    rw [RingHom.id_apply, N.val_smul, N.val_bld, N.val_bld, map_smul, map_smul, N.val_smul]

theorem sh_apply (M : Dat k i V) (N : Dat k i W) (t : V →ₗ[k] W) (m : V) (b : Fin 3) (p : Mon)
    (l' : Fin 3) (r : Mon) :
    N.val (sh M N t m) b p l' r = N.val (t (sl M 0 (crn i) b p m)) 0 (crn i) l' r :=
  N.val_bld _ (sh_sup M N t m) b p l' r

theorem sh_eps (M : Dat k i V) (N : Dat k i W) (t : V →ₗ[k] W)
    (ht : ∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v)) (b c : Fin 3) (m : V) :
    N.act (eps b c) (sh M N t m) = sh M N t (M.act (eps b c) m) := by
  refine N.ext _ _ fun b' p l' r => ?_
  rw [N.val_eps, sh_apply, sh_apply]
  by_cases hb : b' = b
  · have e : sl M 0 (crn i) b' p (M.act (eps b c) m) =
        M.act (eps 0 c) (sl M 0 (crn i) b' p m) := by
      refine M.ext _ _ fun l q l'' r => ?_
      rw [M.val_eps, sl_apply, sl_apply, M.val_eps]
      by_cases h1 : l = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val <;>
        by_cases h2 : l'' = c
      · have h3 : b' = b ∧ l'' = c := ⟨hb, h2⟩
        have h4 : l = 0 ∧ l'' = c := ⟨h1.1, h2⟩
        rw [if_pos h1, if_pos h1, if_pos h3, if_pos h4]
      · have h3 : ¬ (b' = b ∧ l'' = c) := fun h => h2 h.2
        have h4 : ¬ (l = 0 ∧ l'' = c) := fun h => h2 h.2
        rw [if_pos h1, if_pos h1, if_neg h3, if_neg h4]
      · rw [if_neg h1, if_neg h1, ite_self]
      · rw [if_neg h1, if_neg h1, ite_self]
    rw [e, ← ht, N.val_eps]
    by_cases h2 : l' = c
    · have h3 : b' = b ∧ l' = c := ⟨hb, h2⟩
      have h4 : (0 : Fin 3) = 0 ∧ l' = c := ⟨rfl, h2⟩
      rw [if_pos h3, if_pos h4]
    · have h3 : ¬ (b' = b ∧ l' = c) := fun h => h2 h.2
      have h4 : ¬ ((0 : Fin 3) = 0 ∧ l' = c) := fun h => h2 h.2
      rw [if_neg h3, if_neg h4]
  · have h3 : ¬ (b' = b ∧ l' = c) := fun h => hb h.1
    have e : sl M 0 (crn i) b' p (M.act (eps b c) m) = 0 := by
      refine sl_src M 0 (crn i) b' p _ fun l'' r => ?_
      rw [M.val_eps]
      exact if_neg fun h => hb h.1
    rw [if_neg h3, e, map_zero, N.val_zero]

theorem sh_xl (M : Dat k i V) (N : Dat k i W) (t : V →ₗ[k] W)
    (ht : ∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v)) (a l l1 c : Fin 3)
    (h : l.val + 1 = l1.val) (m : V) :
    N.act (xl a l l1 c h) (sh M N t m) = sh M N t (M.act (xl a l l1 c h) m) := by
  refine N.ext _ _ fun b' p l' r => ?_
  rw [N.val_xl, sh_apply]
  by_cases hb : b' = l1 ∧ p a ≠ 0
  · obtain ⟨hb, hp⟩ := hb
    obtain ⟨p1, rfl⟩ := ex_s hp
    have e : sl M 0 (crn i) b' (p1 + s a) (M.act (xl a l l1 c h) m) =
        M.act (eps 0 c) (sl M 0 (crn i) l p1 m) := by
      refine M.ext _ _ fun l0 q l'' r => ?_
      rw [M.val_eps, sl_apply, sl_apply, M.val_xl, L_up]
      by_cases h1 : l0 = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val <;>
        by_cases h2 : l'' = c
      · have h3 : b' = l1 ∧ l'' = c := ⟨hb, h2⟩
        have h4 : l0 = 0 ∧ l'' = c := ⟨h1.1, h2⟩
        rw [if_pos h1, if_pos h1, if_pos h3, if_pos h4, h2]
      · have h3 : ¬ (b' = l1 ∧ l'' = c) := fun h => h2 h.2
        have h4 : ¬ (l0 = 0 ∧ l'' = c) := fun h => h2 h.2
        rw [if_pos h1, if_pos h1, if_neg h3, if_neg h4]
      · rw [if_neg h1, if_neg h1, ite_self]
      · rw [if_neg h1, if_neg h1, ite_self]
    rw [e, ← ht, L_up, N.val_eps, sh_apply]
    by_cases h2 : l' = c
    · have h3 : b' = l1 ∧ l' = c := ⟨hb, h2⟩
      have h4 : (0 : Fin 3) = 0 ∧ l' = c := ⟨rfl, h2⟩
      rw [if_pos h3, if_pos h4, h2]
    · have h3 : ¬ (b' = l1 ∧ l' = c) := fun h => h2 h.2
      have h4 : ¬ ((0 : Fin 3) = 0 ∧ l' = c) := fun h => h2 h.2
      rw [if_neg h3, if_neg h4]
  · have e0 : ∀ (f : Fn k) (l'' : Fin 3) (r : Mon),
        (if b' = l1 ∧ l'' = c then L a (fun q => f l q c r) p else 0) = 0 := by
      intro f l'' r
      by_cases h1 : b' = l1 ∧ l'' = c
      · have hp : p a = 0 := by
          by_contra h2
          exact hb ⟨h1.1, h2⟩
        rw [if_pos h1, L_zero a _ p hp]
      · exact if_neg h1
    have e : sl M 0 (crn i) b' p (M.act (xl a l l1 c h) m) = 0 := by
      refine sl_src M 0 (crn i) b' p _ fun l'' r => ?_
      rw [M.val_xl]
      exact e0 (M.val m) l'' r
    rw [e, map_zero, N.val_zero]
    exact e0 (N.val (sh M N t m)) l' r

theorem sh_yr {M : Dat k i V} {N : Dat k i W} {T : Ix → V →ₗ[k] W} (hT : SCoc M N T)
    (t : V →ₗ[k] W) (ht : ∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v))
    (hty : ∀ a b c c' h v, T (yr a b c c' h) v
      = N.act (yr a b c c' h) (t v) - t (M.act (yr a b c c' h) v))
    (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (m : V) : T (yr a b c c' h) m =
      N.act (yr a b c c' h) (sh M N t m) - sh M N t (M.act (yr a b c c' h) m) := by
  refine N.ext _ _ fun b' p l' r => ?_
  rw [N.val_sub, N.val_yr, sh_apply, sh_apply]
  have z1 : ¬ (b' = b ∧ l' = c) → N.val (T (yr a b c c' h) m) b' p l' r = 0 := by
    intro h3
    rw [← hT.hval a b c c' h m, N.val_eps, if_neg h3]
  by_cases hb : b' = b
  · have e : sl M 0 (crn i) b' p (M.act (yr a b c c' h) m) =
        M.act (yr a 0 c c' h) (sl M 0 (crn i) b p m) := by
      refine M.ext _ _ fun l q l'' r => ?_
      rw [M.val_yr, sl_apply, sl_apply, M.val_yr]
      by_cases h1 : q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val
      · have h6 : (0 : Fin 3) = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val := ⟨rfl, h1⟩
        rw [if_pos h6]
        by_cases h0 : l = 0
        · have h5 : l = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val := ⟨h0, h1⟩
          rw [if_pos h5]
          by_cases h2 : l'' = c
          · have h3 : b' = b ∧ l'' = c := ⟨hb, h2⟩
            have h4 : l = 0 ∧ l'' = c := ⟨h0, h2⟩
            rw [if_pos h3, if_pos h4]
          · have h3 : ¬ (b' = b ∧ l'' = c) := fun h => h2 h.2
            have h4 : ¬ (l = 0 ∧ l'' = c) := fun h => h2 h.2
            rw [if_neg h3, if_neg h4]
        · have h5 : ¬ (l = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val) := fun h => h0 h.1
          have h4 : ¬ (l = 0 ∧ l'' = c) := fun h => h0 h.1
          rw [if_neg h5, if_neg h4]
      · have h6 : ¬ ((0 : Fin 3) = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val) :=
          fun h => h1 h.2
        have h5 : ¬ (l = 0 ∧ q = crn i ∧ sz (crn i) = i + (0 : Fin 3).val) := fun h => h1 h.2
        rw [if_neg h6, if_neg h5, ite_self]
    rw [e]
    by_cases hl : l' = c
    · have h3 : b' = b ∧ l' = c := ⟨hb, hl⟩
      have h4 : (0 : Fin 3) = 0 ∧ c = c := ⟨rfl, rfl⟩
      rw [if_pos h3, hb, hl, sd_main hT le_rfl a b c c' h m p r]
      by_cases hs : sz p = i + b.val
      · have h5 : i = i ∧ sz p = i + b.val := ⟨rfl, hs⟩
        rw [if_pos h5, hty a 0 c c' h (sl M 0 (crn i) b p m), N.val_sub, N.val_yr, if_pos h4]
      · have h5 : ¬ (i = i ∧ sz p = i + b.val) := fun h => hs h.2
        rw [if_neg h5, sl_src_sz M 0 (crn i) b p m hs]
        simp only [map_zero, N.val_zero, sub_zero]
    · have h3 : ¬ (b' = b ∧ l' = c) := fun h => hl h.2
      have h4 : ¬ ((0 : Fin 3) = 0 ∧ l' = c) := fun h => hl h.2
      have z2 : N.val (t (M.act (yr a 0 c c' h) (sl M 0 (crn i) b p m))) 0 (crn i) l' r = 0 := by
        rw [← M.eps_yr a 0 c c' h (sl M 0 (crn i) b p m), ← ht, N.val_eps, if_neg h4]
      rw [z1 h3, if_neg h3, z2, sub_zero]
  · have h3 : ¬ (b' = b ∧ l' = c) := fun h => hb h.1
    have e : sl M 0 (crn i) b' p (M.act (yr a b c c' h) m) = 0 := by
      refine sl_src M 0 (crn i) b' p _ fun l'' r => ?_
      rw [M.val_yr]
      exact if_neg fun h => hb h.1
    rw [z1 h3, if_neg h3, e, map_zero, N.val_zero, sub_zero]

/-- a right solution `t` gives a solution that is also left linear -/
theorem shape_core {M : Dat k i V} {N : Dat k j W} {T : Ix → V →ₗ[k] W} (hT : SCoc M N T)
    (hij : j ≤ i)
    (hr : ∃ t : V →ₗ[k] W, (∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v)) ∧
      ∀ a b c c' h v, T (yr a b c c' h) v
        = N.act (yr a b c c' h) (t v) - t (M.act (yr a b c c' h) v)) :
    ∃ t : V →ₗ[k] W, (∀ b c v, N.act (eps b c) (t v) = t (M.act (eps b c) v)) ∧
      (∀ a l l' c h v, N.act (xl a l l' c h) (t v) = t (M.act (xl a l l' c h) v)) ∧
      ∀ a b c c' h v, T (yr a b c c' h) v
        = N.act (yr a b c c' h) (t v) - t (M.act (yr a b c c' h) v) := by
  by_cases hji : j = i
  · subst hji
    obtain ⟨t, ht, hty⟩ := hr
    exact ⟨sh M N t, sh_eps M N t ht, sh_xl M N t ht, sh_yr hT t ht hty⟩
  · refine ⟨0, fun b c v => ?_, fun a l l' c h v => ?_, fun a b c c' h v => ?_⟩
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero]
      refine N.ext _ _ fun b' p l' r => ?_
      rw [N.val_zero]
      by_cases h1 : b' = b ∧ l' = c
      · have h2 : ¬ (j = i ∧ sz p = i + b.val) := fun h => hji h.1
        rw [h1.1, h1.2, sd_main hT hij a b c c' h v p r, if_neg h2]
      · rw [← hT.hval a b c c' h v, N.val_eps, if_neg h1]

end shape
end SBRICK.AB

namespace SBRICK

theorem yr_xl (k : Type) [Field k] (a a' l l1 c c' : Fin 3) (h : l.val + 1 = l1.val)
    (h' : c.val + 1 = c'.val) :
    u k (yr a' l1 c c' h') * u k (xl a l l1 c' h) = u k (xl a l l1 c h) * u k (yr a' l c c' h') := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  funext b q c1 r
  show U k (yr a' l1 c c' h') (U k (xl a l l1 c' h) f) b q c1 r
    = U k (xl a l l1 c h) (U k (yr a' l c c' h') f) b q c1 r
  have e1 : U k (xl a l l1 c' h) f l1 q c' (r + s a') = L a (fun q => f l q c' (r + s a')) q :=
    (xl_val a l l1 c' h f l1 q c' (r + s a')).trans (if_pos ⟨rfl, rfl⟩)
  have e2 : (fun q => U k (yr a' l c c' h') f l q c r) = fun q => f l q c' (r + s a') :=
    funext fun q => (yr_val a' l c c' h' f l q c r).trans (if_pos ⟨rfl, rfl⟩)
  rw [yr_val, e1, xl_val, e2]

/-- P5S : the right solution can be made left linear -/
theorem der_shape (k : Type) [Field k] (i j : ℕ) (hij : j ≤ i)
    (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (hD : IsDer k i j D)
    (he : ∀ b c, D (u k (eps b c)) = 0) (hx : ∀ a l l' c h, D (u k (xl a l l' c h)) = 0) :
    ∃ t : MM k i →ₗ[k] MM k j, (∀ b c m, u k (eps b c) • t m = t (u k (eps b c) • m)) ∧
      (∀ a l l' c h m, u k (xl a l l' c h) • t m = t (u k (xl a l l' c h) • m)) ∧
      ∀ a b c c' h m, D (u k (yr a b c c' h)) m
        = u k (yr a b c c' h) • t m - t (u k (yr a b c c' h) • m) := by
  have h0 : ∀ (b c : Fin 3) (m : MM k i), D (u k (eps b c)) m = 0 := fun b c m => by
    rw [he b c]
    rfl
  have h1 : ∀ (a l l' c : Fin 3) (h : l.val + 1 = l'.val) (m : MM k i),
      D (u k (xl a l l' c h)) m = 0 := fun a l l' c h m => by
    rw [hx a l l' c h]
    rfl
  have hz : ∀ x : Ix, u k x • (0 : MM k j) = 0 := fun x => Subtype.ext (U k x).map_zero
  have harg : ∀ (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : MM k i),
      D (u k (yr a b c c' h)) (u k (eps b c') • v) = D (u k (yr a b c c' h)) v := by
    intro a b c c' h v
    have e := hD (u k (yr a b c c' h)) (u k (eps b c')) v
    rw [yr_eps, h0, hz, zero_add] at e
    exact e.symm
  have hval : ∀ (a b c c' : Fin 3) (h : c.val + 1 = c'.val) (v : MM k i),
      u k (eps b c) • D (u k (yr a b c c' h)) v = D (u k (yr a b c c' h)) v := by
    intro a b c c' h v
    have e := hD (u k (eps b c)) (u k (yr a b c c' h)) v
    rw [eps_yr, h0, add_zero] at e
    exact e.symm
  have hxl : ∀ (a a' l l1 c c' : Fin 3) (h : l.val + 1 = l1.val) (h' : c.val + 1 = c'.val)
      (v : MM k i), D (u k (yr a' l1 c c' h')) (u k (xl a l l1 c' h) • v) =
        u k (xl a l l1 c h) • D (u k (yr a' l c c' h')) v := by
    intro a a' l l1 c c' h h' v
    have e1 := hD (u k (yr a' l1 c c' h')) (u k (xl a l l1 c' h)) v
    have e2 := hD (u k (xl a l l1 c h)) (u k (yr a' l c c' h')) v
    rw [h1, hz, zero_add] at e1
    rw [h1, add_zero] at e2
    rw [← e1, ← e2, yr_xl]
  exact AB.shape_core (M := dat i) (N := dat j) (T := fun x => D (u k x)) ⟨harg, hval, hxl⟩ hij
    (der_right k i j D hD he)

end SBRICK

/-- A derivation is inner on a finite family of orthogonal idempotents with sum one. -/
theorem SBRICK.der_idem {k A M N ι : Type} [Fintype ι] [DecidableEq ι] [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module k M] [IsScalarTower k A M] [Module k N] [IsScalarTower k A N]
    (D : A →ₗ[k] (M →ₗ[k] N)) (hD : ∀ a b m, D (a * b) m = a • D b m + D a (b • m))
    (e : ι → A) (he : ∀ i, e i * e i = e i) (ho : ∀ i j, i ≠ j → e i * e j = 0)
    (h1 : ∑ i, e i = 1) :
    ∃ t : M →ₗ[k] N, ∀ i m, D (e i) m = e i • t m - t (e i • m) := by
  have comm : ∀ (a : A) (c : k) (m : M), a • c • m = c • a • m := by
    intro a c m
    rw [← algebraMap_smul A c m, ← algebraMap_smul A c (a • m), smul_smul, smul_smul,
      Algebra.commutes]
  have key : ∀ i m, e i • D (e i) (e i • m) = 0 := by
    intro i m
    have h := hD (e i) (e i) (e i • m)
    rw [he, smul_smul, he] at h
    exact add_eq_right.1 h.symm
  have off : ∀ i j m, i ≠ j → e i • D (e j) (e j • m) = -D (e i) (e j • m) := by
    intro i j m hij
    have h := hD (e i) (e j) (e j • m)
    rw [ho i j hij, map_zero, LinearMap.zero_apply, smul_smul, he] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  refine ⟨{ toFun := fun m => -∑ j, D (e j) (e j • m), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    rw [← neg_add, ← Finset.sum_add_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_add, map_add]
  · intro c x
    rw [RingHom.id_apply, smul_neg, Finset.smul_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
    rw [comm, map_smul]
  · intro i m
    show D (e i) m = e i • (-∑ j, D (e j) (e j • m)) - (-∑ j, D (e j) (e j • e i • m))
    have a1 : ∑ j, D (e j) (e j • e i • m) = D (e i) (e i • m) := by
      rw [Finset.sum_eq_single i]
      · rw [smul_smul, he]
      · intro j _ hj
        rw [smul_smul, ho j i hj, zero_smul, map_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have a2 : ∑ j, e i • D (e j) (e j • m) = D (e i) (e i • m) - D (e i) m := by
      have a3 : ∀ j, e i • D (e j) (e j • m) =
          (if j = i then D (e i) (e i • m) else 0) - D (e i) (e j • m) := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [key, if_pos rfl, sub_self]
        · rw [off i j m (Ne.symm hj), if_neg hj, zero_sub]
      rw [Finset.sum_congr rfl fun j _ => a3 j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ i), ← map_sum, ← Finset.sum_smul, h1, one_smul]
    rw [smul_neg, Finset.smul_sum, a1, a2]
    abel

namespace SBRICK
variable (k : Type) [Field k]

theorem p6_ap (b c : Fin 3) (f : F k) (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) :
    U k (eps b c) f l q l' r = if l = b ∧ l' = c then f l q l' r else 0 :=
  eps_val b c f l q l' r

/-- a coordinate of `F`, as a linear map -/
def p6_co (l : Fin 3) (q : Mon) (l' : Fin 3) (r : Mon) : F k →ₗ[k] k where
  toFun f := f l q l' r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem p6_one : ∑ x : Fin 3 × Fin 3, u k (eps x.1 x.2) = 1 := by
  refine Subtype.ext ((map_sum (RR k).val (fun x : Fin 3 × Fin 3 => u k (eps x.1 x.2))
    Finset.univ).trans ?_)
  refine LinearMap.ext fun f => ?_
  funext l q l' r
  show p6_co k l q l' r ((∑ x : Fin 3 × Fin 3, U k (eps x.1 x.2)) f) = f l q l' r
  have t : ∀ x : Fin 3 × Fin 3, p6_co k l q l' r (U k (eps x.1 x.2) f) =
      if l = x.1 ∧ l' = x.2 then f l q l' r else 0 := fun x => p6_ap k x.1 x.2 f l q l' r
  rw [LinearMap.sum_apply, map_sum, Finset.sum_congr rfl fun x _ => t x]
  refine (Finset.sum_eq_single (l, l')
    (fun x _ hx => if_neg fun h => hx (Prod.ext h.1.symm h.2.symm))
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  exact if_pos ⟨rfl, rfl⟩

theorem p6_idem (x : Fin 3 × Fin 3) :
    u k (eps x.1 x.2) * u k (eps x.1 x.2) = u k (eps x.1 x.2) := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  funext l q l' r
  show U k (eps x.1 x.2) (U k (eps x.1 x.2) f) l q l' r = U k (eps x.1 x.2) f l q l' r
  rw [p6_ap]
  by_cases h : l = x.1 ∧ l' = x.2
  · rw [if_pos h]
  · rw [if_neg h, p6_ap, if_neg h]

theorem p6_orth (x y : Fin 3 × Fin 3) (hxy : x ≠ y) :
    u k (eps x.1 x.2) * u k (eps y.1 y.2) = 0 := by
  refine Subtype.ext (LinearMap.ext fun f => ?_)
  funext l q l' r
  show U k (eps x.1 x.2) (U k (eps y.1 y.2) f) l q l' r = 0
  rw [p6_ap]
  by_cases h : l = x.1 ∧ l' = x.2
  · rw [if_pos h, p6_ap, if_neg]
    intro h'
    exact hxy (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
  · rw [if_neg h]

/-- Subtracting an inner derivation. -/
theorem p6_sub (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (hD : IsDer k i j D)
    (t : MM k i →ₗ[k] MM k j) :
    ∃ D' : RR k →ₗ[k] (MM k i →ₗ[k] MM k j), IsDer k i j D' ∧
      ∀ a m, D' a m = D a m - (a • t m - t (a • m)) := by
  have comm : ∀ (n : ℕ) (a : RR k) (c : k) (m : MM k n), a • c • m = c • a • m :=
    fun n a c m => by
      refine Subtype.ext ?_
      show a.1 (c • m.1) = c • a.1 m.1
      exact map_smul a.1 c m.1
  have assoc : ∀ (n : ℕ) (a : RR k) (c : k) (m : MM k n), (c • a) • m = c • a • m :=
    fun n a c m => by
      refine Subtype.ext ?_
      show (c • a.1) m.1 = c • a.1 m.1
      rfl
  refine ⟨LinearMap.mk₂ k (fun a m => D a m - (a • t m - t (a • m))) ?_ ?_ ?_ ?_, ?_,
    fun a m => rfl⟩
  · intro a b m
    rw [map_add, LinearMap.add_apply, add_smul, add_smul, map_add]
    abel
  · intro c a m
    rw [map_smul, LinearMap.smul_apply, assoc, assoc, map_smul, smul_sub, smul_sub]
  · intro a m n
    rw [map_add, map_add, smul_add, smul_add, map_add]
    abel
  · intro a c m
    rw [map_smul, map_smul, comm, comm, map_smul, smul_sub, smul_sub]
  · intro a b m
    show D (a * b) m - ((a * b) • t m - t ((a * b) • m)) =
      a • (D b m - (b • t m - t (b • m))) + (D a (b • m) - (a • t (b • m) - t (a • b • m)))
    rw [hD a b m, mul_smul, mul_smul, smul_sub, smul_sub]
    abel

/-- Adding the inner derivation back. -/
theorem p6_add (i j : ℕ) (D D' : RR k →ₗ[k] (MM k i →ₗ[k] MM k j)) (t : MM k i →ₗ[k] MM k j)
    (h : ∀ a m, D' a m = D a m - (a • t m - t (a • m)))
    (h' : ∃ t' : MM k i →ₗ[k] MM k j, ∀ a m, D' a m = a • t' m - t' (a • m)) :
    ∃ t' : MM k i →ₗ[k] MM k j, ∀ a m, D a m = a • t' m - t' (a • m) := by
  obtain ⟨t', h'⟩ := h'
  refine ⟨t' + t, fun a m => ?_⟩
  have h1 := h a m
  rw [h' a m] at h1
  rw [sub_eq_iff_eq_add.1 h1.symm, LinearMap.add_apply, LinearMap.add_apply, smul_add]
  abel

/-- H3 : every derivation is inner -/
theorem MM_der (i j : ℕ) (D : RR k →ₗ[k] (MM k i →ₗ[k] MM k j))
    (hD : ∀ a b m, D (a * b) m = a • D b m + D a (b • m)) :
    ∃ t : MM k i →ₗ[k] MM k j, ∀ a m, D a m = a • t m - t (a • m) := by
  obtain ⟨t0, h0⟩ := SBRICK.der_idem D hD (fun x : Fin 3 × Fin 3 => u k (eps x.1 x.2))
    (p6_idem k) (p6_orth k) (p6_one k)
  obtain ⟨D1, d1, e1⟩ := p6_sub k i j D hD t0
  refine p6_add k i j D D1 t0 e1 ?_
  have k1 : ∀ b c, D1 (u k (eps b c)) = 0 := fun b c => LinearMap.ext fun m =>
    (e1 _ m).trans (sub_eq_zero.2 (h0 (b, c) m))
  have fin0 : ∀ D' : RR k →ₗ[k] (MM k i →ₗ[k] MM k j), D' = 0 →
      ∃ t : MM k i →ₗ[k] MM k j, ∀ a m, D' a m = a • t m - t (a • m) := by
    intro D' h
    refine ⟨0, fun a m => ?_⟩
    simp only [h, LinearMap.zero_apply, smul_zero, sub_zero]
  rcases le_or_gt j i with hij | hij
  · obtain ⟨t1, c1, g1⟩ := der_left k i j D1 d1 k1
    obtain ⟨D2, d2, e2⟩ := p6_sub k i j D1 d1 t1
    refine p6_add k i j D1 D2 t1 e2 ?_
    have k2 : ∀ b c, D2 (u k (eps b c)) = 0 := fun b c => LinearMap.ext fun m => by
      rw [e2, k1, c1, sub_self, sub_zero]
    have x2 : ∀ a l l' c h, D2 (u k (xl a l l' c h)) = 0 := fun a l l' c h =>
      LinearMap.ext fun m => (e2 _ m).trans (sub_eq_zero.2 (g1 a l l' c h m))
    obtain ⟨t2, c2, b2, g2⟩ := der_shape k i j hij D2 d2 k2 x2
    obtain ⟨D3, d3, e3⟩ := p6_sub k i j D2 d2 t2
    refine p6_add k i j D2 D3 t2 e3 (fin0 D3 (der_gen k i j D3 d3 ?_ ?_ ?_))
    · exact fun b c => LinearMap.ext fun m => by rw [e3, k2, c2, sub_self, sub_zero]
    · exact fun a l l' c h => LinearMap.ext fun m => by rw [e3, x2, b2, sub_self, sub_zero]
    · exact fun a b c c' h => LinearMap.ext fun m =>
        (e3 _ m).trans (sub_eq_zero.2 (g2 a b c c' h m))
  · obtain ⟨t1, c1, g1⟩ := der_right k i j D1 d1 k1
    obtain ⟨D2, d2, e2⟩ := p6_sub k i j D1 d1 t1
    refine p6_add k i j D1 D2 t1 e2 ?_
    have k2 : ∀ b c, D2 (u k (eps b c)) = 0 := fun b c => LinearMap.ext fun m => by
      rw [e2, k1, c1, sub_self, sub_zero]
    have y2 : ∀ a b c c' h, D2 (u k (yr a b c c' h)) = 0 := fun a b c c' h =>
      LinearMap.ext fun m => (e2 _ m).trans (sub_eq_zero.2 (g1 a b c c' h m))
    exact fin0 D2 (der_gen k i j D2 d2 k2 (der_zero k i j hij D2 d2 k2 y2) y2)
end SBRICK

theorem SBRICK.ext_of_der {k A M N : Type} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module k M] [IsScalarTower k A M] [Module k N] [IsScalarTower k A N]
    (H : ∀ D : A →ₗ[k] (M →ₗ[k] N), (∀ a b m, D (a * b) m = a • D b m + D a (b • m)) →
      ∃ t : M →ₗ[k] N, ∀ a m, D a m = a • t m - t (a • m)) :
    OMA.S_arxiv_2606_27063_c2.ExtZero A M N := by
  intro E _ _ f g hf hg hfg
  letI : Module k E := Module.compHom E (algebraMap k A)
  haveI : IsScalarTower k A E := ⟨fun c a e => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have hgk : LinearMap.range (g.restrictScalars k) = ⊤ := LinearMap.range_eq_top.mpr hg
  have hfk : LinearMap.ker (f.restrictScalars k) = ⊥ := LinearMap.ker_eq_bot.mpr hf
  obtain ⟨s, hs⟩ := (g.restrictScalars k).exists_rightInverse_of_surjective hgk
  obtain ⟨l, hl⟩ := (f.restrictScalars k).exists_leftInverse_of_injective hfk
  have hs' : ∀ m, g (s m) = m := fun m => LinearMap.congr_fun hs m
  have hl' : ∀ n, l (f n) = n := fun n => LinearMap.congr_fun hl n
  have hgf : ∀ n, g (f n) = 0 := fun n => by
    have h : f n ∈ LinearMap.ker g := by rw [← hfg]; exact LinearMap.mem_range_self f n
    exact h
  have hfl : ∀ e, g e = 0 → f (l e) = e := fun e he => by
    have h : e ∈ LinearMap.range f := by rw [hfg]; exact he
    obtain ⟨n, rfl⟩ := h
    rw [hl']
  let D : A →ₗ[k] (M →ₗ[k] N) := LinearMap.mk₂ k (fun a m => l (a • s m - s (a • m)))
    (fun a b m => by
      show l ((a + b) • s m - s ((a + b) • m)) =
        l (a • s m - s (a • m)) + l (b • s m - s (b • m))
      rw [← l.map_add, add_smul, add_smul, s.map_add]
      congr 1
      abel)
    (fun c a m => by
      show l ((c • a) • s m - s ((c • a) • m)) = c • l (a • s m - s (a • m))
      rw [← l.map_smul, smul_assoc, smul_assoc, s.map_smul, smul_sub])
    (fun a m m' => by
      show l (a • s (m + m') - s (a • (m + m'))) =
        l (a • s m - s (a • m)) + l (a • s m' - s (a • m'))
      rw [← l.map_add, s.map_add, smul_add, smul_add, s.map_add]
      congr 1
      abel)
    (fun c a m => by
      show l (a • s (c • m) - s (a • c • m)) = c • l (a • s m - s (a • m))
      rw [← l.map_smul, s.map_smul, smul_comm a c, smul_comm a c, s.map_smul, smul_sub])
  have hfD : ∀ a m, f (D a m) = a • s m - s (a • m) := fun a m => by
    refine hfl _ ?_
    rw [g.map_sub, g.map_smul, hs', hs', sub_self]
  obtain ⟨t, ht⟩ := H D (fun a b m => by
    apply hf
    rw [f.map_add, f.map_smul, hfD, hfD, hfD, mul_smul, mul_smul, smul_sub]
    abel)
  refine ⟨{ toFun := fun m => s m - f (t m), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro m m'
    rw [s.map_add, t.map_add, f.map_add]
    abel
  · intro a m
    have h := hfD a m
    rw [ht, f.map_sub, f.map_smul] at h
    show s (a • m) - f (t (a • m)) = a • (s m - f (t m))
    rw [smul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at h ⊢
    rw [add_comm]
    exact h
  · refine LinearMap.ext fun m => ?_
    show g (s m - f (t m)) = m
    rw [g.map_sub, hs', hgf, sub_zero]

/-- There is an infinite semibrick of pairwise Ext-orthogonal rigid bricks. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_27063_c2.main) := by
  intro H
  haveI : ∀ i : ℕ, Module.Finite (SBRICK.RR ℂ) (SBRICK.MM ℂ i) := SBRICK.MM_fin ℂ
  refine H ℂ (SBRICK.RR ℂ) (fun i => SBRICK.MM ℂ i) ⟨fun i => ⟨SBRICK.MM_nontrivial ℂ i, ?_⟩,
    fun i j hij f => SBRICK.MM_hom ℂ i j hij f, fun i j => SBRICK.ext_of_der (k := ℂ) (SBRICK.MM_der ℂ i j)⟩
  intro φ hφ
  obtain ⟨c, hc⟩ := SBRICK.MM_end ℂ i φ
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hφ (LinearMap.ext fun x => Subtype.ext (by rw [hc x, zero_smul]; rfl))
  constructor
  · intro x y hxy
    have h1 := hc x
    rw [hxy, hc y] at h1
    exact Subtype.ext (smul_right_injective _ hc0 h1).symm
  · intro y
    refine ⟨(algebraMap ℂ (SBRICK.RR ℂ) c⁻¹) • y, Subtype.ext ?_⟩
    rw [hc]
    show c • (c⁻¹ • y.1) = y.1
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
