import OMAStatements.S_mo_379448

/-! Own proof of mo-379448 (lane D142). Sums over `G` are handled through `modSum` over the
duplicate-free enumeration (reindexing by any duplicate-free list with the same members).
Part 1: with `σ = (-1)^(s+1)`, the averaging homotopies at levels `s` and `s+1` carry opposite
signs, all face terms of `d h f` cancel against those of `h d f` (the last interior face
`g_s x` is reindexed), leaving `σ² |G| f = |G| f`; if `|G| v = 1` then `f = d (v • h f)`.
Part 2: Reynolds averaging is `G`-invariant (reindexing), fixes invariants, commutes with `d`;
injectivity/surjectivity by averaging chosen preimages. Part 3: the identity cocycle on
`ℤ/ℓ` with trivial action; every 0-coboundary vanishes, but `f(1) = 1`. -/

namespace OMA.D142_379448
open OMA.S_mo_379448

section Mod
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

theorem add_zero' (x : M.carrier) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

theorem cancel' {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have k : ∀ t, M.add (M.neg a) (M.add a t) = t := by
    intro t; rw [← M.add_assoc, M.add_comm (M.neg a) a, M.add_neg, M.zero_add]
  rw [← k b, h, k c]

theorem eq_zero_of_add_self {a : M.carrier} (h : M.add a a = a) : a = M.zero :=
  cancel' M (a := a) (by rw [h, add_zero'])

theorem neg_unique {a b : M.carrier} (h : M.add a b = M.zero) : b = M.neg a :=
  cancel' M (a := a) (by rw [h, M.add_neg])

theorem neg_neg' (a : M.carrier) : M.neg (M.neg a) = a :=
  (neg_unique M (by rw [M.add_comm, M.add_neg])).symm

theorem add4 (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

theorem neg_add' (a b : M.carrier) : M.neg (M.add a b) = M.add (M.neg a) (M.neg b) :=
  (neg_unique M (by rw [add4, M.add_neg, M.add_neg, M.zero_add])).symm

theorem neg_zero' : M.neg M.zero = M.zero :=
  (neg_unique M (by rw [M.zero_add])).symm

theorem act_zero (g : G.carrier) : M.act g M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [← M.act_add, M.zero_add])

theorem act_neg (g : G.carrier) (x : M.carrier) : M.act g (M.neg x) = M.neg (M.act g x) :=
  neg_unique M (by rw [← M.act_add, M.add_neg, act_zero])

theorem smul_zero' (r : R.carrier) : M.smul r M.zero = M.zero :=
  eq_zero_of_add_self M (by rw [← M.smul_add, M.zero_add])

theorem zero_smul' (x : M.carrier) : M.smul R.zero x = M.zero :=
  eq_zero_of_add_self M (by rw [← M.add_smul, R.zero_add])

theorem smul_neg' (r : R.carrier) (x : M.carrier) : M.smul r (M.neg x) = M.neg (M.smul r x) :=
  neg_unique M (by rw [← M.smul_add, M.add_neg, smul_zero'])

/-! Sums. -/

theorem ms_append (A B : List M.carrier) :
    modSum M (A ++ B) = M.add (modSum M A) (modSum M B) := by
  induction A with
  | nil => exact (M.zero_add _).symm
  | cons a A ih => show M.add a (modSum M (A ++ B)) = M.add (M.add a (modSum M A)) _
                   rw [ih, M.add_assoc]

theorem ms_mid (A B : List M.carrier) (b : M.carrier) :
    modSum M (A ++ b :: B) = M.add b (modSum M (A ++ B)) := by
  rw [ms_append, ms_append]
  show M.add (modSum M A) (M.add b (modSum M B)) = _
  rw [← M.add_assoc, M.add_comm (modSum M A) b, M.add_assoc]

theorem ms_add {α : Type} (l : List α) (f g : α → M.carrier) :
    modSum M (l.map fun x => M.add (f x) (g x)) =
      M.add (modSum M (l.map f)) (modSum M (l.map g)) := by
  induction l with
  | nil => exact (M.zero_add _).symm
  | cons a l ih =>
    show M.add (M.add (f a) (g a)) (modSum M _) = M.add (M.add (f a) (modSum M _)) (M.add (g a) (modSum M _))
    rw [ih, add4]

theorem ms_act {α : Type} (l : List α) (f : α → M.carrier) (g : G.carrier) :
    M.act g (modSum M (l.map f)) = modSum M (l.map fun x => M.act g (f x)) := by
  induction l with
  | nil => exact act_zero M g
  | cons a l ih =>
    show M.act g (M.add (f a) (modSum M _)) = M.add (M.act g (f a)) (modSum M _)
    rw [M.act_add, ih]

theorem ms_smul {α : Type} (l : List α) (f : α → M.carrier) (r : R.carrier) :
    M.smul r (modSum M (l.map f)) = modSum M (l.map fun x => M.smul r (f x)) := by
  induction l with
  | nil => exact smul_zero' M r
  | cons a l ih =>
    show M.smul r (M.add (f a) (modSum M _)) = M.add (M.smul r (f a)) (modSum M _)
    rw [M.smul_add, ih]

theorem ms_neg {α : Type} (l : List α) (f : α → M.carrier) :
    M.neg (modSum M (l.map f)) = modSum M (l.map fun x => M.neg (f x)) := by
  induction l with
  | nil => exact neg_zero' M
  | cons a l ih =>
    show M.neg (M.add (f a) (modSum M _)) = M.add (M.neg (f a)) (modSum M _)
    rw [neg_add', ih]

theorem ms_congr {α : Type} (l : List α) (f g : α → M.carrier) (h : ∀ x, f x = g x) :
    modSum M (l.map f) = modSum M (l.map g) := by
  rw [show f = g from funext h]

theorem ms_zero {α : Type} (l : List α) : modSum M (l.map fun _ => M.zero) = M.zero := by
  induction l with
  | nil => rfl
  | cons a l ih => show M.add M.zero (modSum M _) = M.zero; rw [ih, M.zero_add]

theorem ms_const {α : Type} (l : List α) (y : M.carrier) :
    modSum M (l.map fun _ => y) = M.smul (R.ofNat l.length) y := by
  induction l with
  | nil => exact (zero_smul' M y).symm
  | cons a l ih =>
    show M.add y (modSum M _) = M.smul (R.add (R.ofNat l.length) R.one) y
    rw [ih, M.add_smul, M.one_smul, M.add_comm]

theorem ms_perm {α : Type} (f : α → M.carrier) : ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → modSum M (l1.map f) = modSum M (l2.map f) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ hm
    cases l2 with
    | nil => rfl
    | cons b l2 => exact absurd ((hm b).2 (List.mem_cons_self ..)) (fun h => nomatch h)
  | cons x t ih =>
    intro l2 h1 h2 hm
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ((hm x).1 (List.mem_cons_self ..))
    rw [List.map_append]
    show M.add (f x) (modSum M (t.map f)) = modSum M (List.map f p ++ f x :: List.map f q)
    rw [ms_mid, ← List.map_append]
    have hx := (List.nodup_cons.1 h1)
    have hpq := List.nodup_append.1 h2
    have hxq := List.nodup_cons.1 hpq.2.1
    congr 1
    apply ih
    · exact hx.2
    · refine List.nodup_append.2 ⟨hpq.1, hxq.2, fun a ha b hb => hpq.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    · intro y
      constructor
      · intro hy
        have hyl := (hm y).1 (List.mem_cons_of_mem _ hy)
        rcases List.mem_append.1 hyl with h | h
        · exact List.mem_append.2 (Or.inl h)
        · rcases List.mem_cons.1 h with e | h
          · subst e; exact absurd hy hx.1
          · exact List.mem_append.2 (Or.inr h)
      · intro hy
        have hyl : y ∈ p ++ x :: q := by
          rcases List.mem_append.1 hy with h | h
          · exact List.mem_append.2 (Or.inl h)
          · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h))
        rcases List.mem_cons.1 ((hm y).2 hyl) with e | h
        · subst e
          rcases List.mem_append.1 hy with h | h
          · exact absurd rfl (hpq.2.2 y h y (List.mem_cons_self ..))
          · exact absurd h hxq.1
        · exact h

end Mod

section Sign
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

theorem as_add (i : Nat) (x y : M.carrier) :
    altSign M i (M.add x y) = M.add (altSign M i x) (altSign M i y) := by
  unfold altSign; split
  · rfl
  · exact neg_add' M x y

theorem as_neg (i : Nat) (x : M.carrier) : altSign M i (M.neg x) = M.neg (altSign M i x) := by
  unfold altSign; split <;> rfl

theorem as_act (i : Nat) (g : G.carrier) (x : M.carrier) :
    altSign M i (M.act g x) = M.act g (altSign M i x) := by
  unfold altSign; split
  · rfl
  · exact (act_neg M g x).symm

theorem as_smul (i : Nat) (r : R.carrier) (x : M.carrier) :
    altSign M i (M.smul r x) = M.smul r (altSign M i x) := by
  unfold altSign; split
  · rfl
  · exact (smul_neg' M r x).symm

theorem as_ms {α : Type} (i : Nat) (l : List α) (f : α → M.carrier) :
    altSign M i (modSum M (l.map f)) = modSum M (l.map fun x => altSign M i (f x)) := by
  unfold altSign; split
  · rfl
  · exact ms_neg M l f

theorem as_succ (i : Nat) (x : M.carrier) : altSign M (i + 1) x = M.neg (altSign M i x) := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h2 : ¬ (i + 1) % 2 = 0 := by omega
    simp only [h, h2, beq_iff_eq, if_true, if_false]
  · have h2 : (i + 1) % 2 = 0 := by omega
    simp only [h, h2, beq_iff_eq, if_true, if_false]
    exact (neg_neg' M x).symm

theorem as_twice (i : Nat) (x : M.carrier) : altSign M i (altSign M i x) = x := by
  unfold altSign; split
  · rfl
  · exact neg_neg' M x

end Sign

section Faces
variable {G : FinGroup}

theorem snoc_zero {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    snocG g x ⟨0, by omega⟩ = g ⟨0, by omega⟩ := by
  simp only [snocG, dif_pos (show (0 : Nat) < s + 1 by omega)]

theorem face0_snoc {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    face0 (snocG g x) = snocG (face0 g) x := by
  funext j
  simp only [face0, snocG]
  by_cases h : j.val < s
  · rw [dif_pos (show j.val + 1 < s + 1 by omega), dif_pos h]
  · rw [dif_neg (show ¬ (j.val + 1 < s + 1) by omega), dif_neg h]

theorem faceLast_snoc {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceLast (snocG g x) = g := by
  funext j
  simp only [faceLast, snocG, dif_pos j.isLt]

theorem faceMid_snoc {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) (k : Nat)
    (hk : k + 1 ≤ s) : faceMid (k + 1) (snocG g x) = snocG (faceMid (k + 1) g) x := by
  funext j
  simp only [faceMid, snocG]
  by_cases hj : j.val < s
  · rw [dif_pos hj]
    by_cases h1 : j.val + 1 < k + 1
    · rw [dif_pos h1, dif_pos h1, dif_pos (show j.val < s + 1 by omega)]
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : j.val + 1 = k + 1
      · rw [dif_pos h2, dif_pos h2, dif_pos (show j.val < s + 1 by omega),
          dif_pos (show j.val + 1 < s + 1 by omega)]
      · rw [dif_neg h2, dif_neg h2, dif_pos (show j.val + 1 < s + 1 by omega)]
  · rw [dif_neg hj, dif_neg (show ¬ (j.val + 1 < k + 1) by omega),
      dif_neg (show ¬ (j.val + 1 = k + 1) by omega), dif_neg (show ¬ (j.val + 1 < s + 1) by omega)]

theorem faceMid_last_snoc {s : Nat} (g : Fin (s + 1) → G.carrier) (x : G.carrier) :
    faceMid (s + 1) (snocG g x) = snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x) := by
  funext j
  simp only [faceMid, snocG, faceLast]
  by_cases hj : j.val < s
  · rw [dif_pos (show j.val + 1 < s + 1 by omega), dif_pos (show j.val < s + 1 by omega),
      dif_pos hj]
  · have e : j.val = s := by omega
    rw [dif_neg (show ¬ (j.val + 1 < s + 1) by omega), dif_pos (show j.val + 1 = s + 1 by omega),
      dif_neg hj, dif_pos (show j.val < s + 1 by omega),
      dif_neg (show ¬ (j.val + 1 < s + 1) by omega)]
    congr 2
    exact Fin.ext e

end Faces

section Part1
variable {R : CommRingR} {G : FinGroup} (M : RGMod R G)

theorem as_comm (i j : Nat) (x : M.carrier) :
    altSign M i (altSign M j x) = altSign M j (altSign M i x) := by
  unfold altSign
  split <;> split <;> rfl

theorem as_zero (i : Nat) : altSign M i M.zero = M.zero := by
  unfold altSign; split
  · rfl
  · exact neg_zero' M

theorem g_cancel (a x : G.carrier) : G.mul (G.inv a) (G.mul a x) = x := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem nodup_map_inj {α β : Type} (φ : α → β) (hφ : ∀ a b, φ a = φ b → a = b) :
    ∀ l : List α, l.Nodup → (l.map φ).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    have h' := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun hm => ?_, ih h'.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact h'.1 (hφ b a e ▸ hb)

theorem sum_reindex (f : G.carrier → M.carrier) (a : G.carrier) :
    sumOverG M (fun x => f (G.mul a x)) = sumOverG M f := by
  show modSum M (G.elems.map (fun x => f (G.mul a x))) = modSum M (G.elems.map f)
  have e : G.elems.map (fun x => f (G.mul a x)) = (G.elems.map (G.mul a)).map f := by
    rw [List.map_map]; rfl
  rw [e]
  apply ms_perm M f _ _ _ G.nodup_elems
  · intro y
    exact ⟨fun _ => G.mem_elems y, fun _ => List.mem_map.2 ⟨G.mul (G.inv a) y, G.mem_elems _, by
      rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩⟩
  · exact nodup_map_inj _ (fun x y e => by rw [← g_cancel a x, e, g_cancel]) _ G.nodup_elems

theorem fin_cancel (a b c : M.carrier) (d : M.carrier) :
    M.add (M.add (M.add a b) c) (M.add (M.neg (M.add a (M.add b c))) d) = d := by
  rw [← M.add_assoc, M.add_assoc a b c, M.add_neg, M.zero_add]

theorem mid_rel (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) : ∀ k, k ≤ s →
    coboundaryMid M s (avgHomotopy M s f) g k =
      altSign M (s + 1) (sumOverG M (fun x => coboundaryMid M (s + 1) f (snocG g x) k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    show M.zero = altSign M (s + 1) (modSum M (G.elems.map fun _ => M.zero))
    rw [ms_zero, as_zero]
  | succ k ih =>
    intro hk
    show M.add (coboundaryMid M s (avgHomotopy M s f) g k)
        (altSign M (k + 1) (altSign M (s + 1)
          (modSum M (G.elems.map fun x => f (snocG (faceMid (k + 1) g) x))))) =
      altSign M (s + 1) (modSum M (G.elems.map fun x =>
        M.add (coboundaryMid M (s + 1) f (snocG g x) k)
          (altSign M (k + 1) (f (faceMid (k + 1) (snocG g x))))))
    rw [ih (by omega), ms_add, as_add, as_comm M (k + 1) (s + 1), as_ms M (k + 1)]
    congr 2
    apply ms_congr
    intro x
    rw [faceMid_snoc g x k hk]

theorem part1a (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier)
    (g : Fin (s + 1) → G.carrier) :
    M.add (coboundary M s (avgHomotopy M s f) g)
      (avgHomotopy M (s + 1) (coboundary M (s + 1) f) g) =
    M.smul (R.ofNat G.order) (f g) := by
  have hm := mid_rel M s f g s (Nat.le_refl s)
  have hC : sumOverG M (fun x => f (snocG (faceLast g) (G.mul (g ⟨s, by omega⟩) x))) =
      sumOverG M (fun y => f (snocG (faceLast g) y)) :=
    sum_reindex M (fun y => f (snocG (faceLast g) y)) _
  have hD : sumOverG M (fun _ => altSign M (s + 2) (f g)) =
      M.smul (R.ofNat G.order) (altSign M (s + 2) (f g)) := ms_const M _ _
  have h2 : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g =
      altSign M (s + 2) (M.add (M.add (M.act (g ⟨0, by omega⟩)
          (sumOverG M fun x => f (snocG (face0 g) x)))
        (M.add (sumOverG M fun x => coboundaryMid M (s + 1) f (snocG g x) s)
          (altSign M (s + 1) (sumOverG M fun y => f (snocG (faceLast g) y)))))
        (M.smul (R.ofNat G.order) (altSign M (s + 2) (f g)))) := by
    rw [← hD, ← hC]
    show altSign M (s + 2) (modSum M (G.elems.map fun x => coboundary M (s + 1) f (snocG g x))) = _
    congr 1
    show _ = M.add (M.add (M.act _ (modSum M _)) (M.add (modSum M _)
      (altSign M (s + 1) (modSum M _)))) (modSum M _)
    rw [ms_act, as_ms, ← ms_add, ← ms_add, ← ms_add]
    apply ms_congr
    intro x
    show M.add (M.add (M.act (snocG g x ⟨0, by omega⟩) (f (face0 (snocG g x))))
        (M.add (coboundaryMid M (s + 1) f (snocG g x) s)
          (altSign M (s + 1) (f (faceMid (s + 1) (snocG g x))))))
        (altSign M (s + 1 + 1) (f (faceLast (snocG g x)))) = _
    rw [snoc_zero, face0_snoc, faceLast_snoc, faceMid_last_snoc]
  rw [h2]
  show M.add (M.add (M.add (M.act (g ⟨0, by omega⟩) (altSign M (s + 1)
      (sumOverG M fun x => f (snocG (face0 g) x))))
      (coboundaryMid M s (avgHomotopy M s f) g s))
      (altSign M (s + 1) (altSign M (s + 1) (sumOverG M fun y => f (snocG (faceLast g) y))))) _ = _
  rw [hm, as_succ M (s + 1), as_add, as_add, as_add, as_smul, as_succ M (s + 1) (f g), as_neg]
  simp only [as_twice]
  rw [smul_neg', neg_add', neg_neg', ← as_act]
  exact fin_cancel M _ _ _ _


theorem mid_smul (s : Nat) (c : (Fin s → G.carrier) → M.carrier) (r : R.carrier)
    (g : Fin (s + 1) → G.carrier) : ∀ k,
    coboundaryMid M s (fun t => M.smul r (c t)) g k = M.smul r (coboundaryMid M s c g k) := by
  intro k
  induction k with
  | zero => exact (smul_zero' M r).symm
  | succ k ih =>
    show M.add _ (altSign M (k + 1) (M.smul r _)) = M.smul r (M.add _ _)
    rw [ih, as_smul, M.smul_add]

theorem cob_smul (s : Nat) (c : (Fin s → G.carrier) → M.carrier) (r : R.carrier)
    (g : Fin (s + 1) → G.carrier) :
    coboundary M s (fun t => M.smul r (c t)) g = M.smul r (coboundary M s c g) := by
  show M.add (M.add (M.act _ (M.smul r _)) _) (altSign M (s + 1) (M.smul r _)) = M.smul r (M.add _ _)
  rw [mid_smul, M.act_smul, as_smul, M.smul_add, M.smul_add]

theorem part1b (hu : IsUnitR R (R.ofNat G.order)) (s : Nat)
    (f : (Fin (s + 1) → G.carrier) → M.carrier) (hf : IsCocycle M (s + 1) f) :
    IsCoboundary M s f := by
  obtain ⟨v, hv⟩ := hu
  refine ⟨fun t => M.smul v (avgHomotopy M s f t), fun g => ?_⟩
  rw [cob_smul]
  have k := part1a M s f g
  have hz : avgHomotopy M (s + 1) (coboundary M (s + 1) f) g = M.zero := by
    show altSign M (s + 2) (modSum M (G.elems.map fun x => coboundary M (s + 1) f (snocG g x))) = _
    rw [ms_congr M _ _ (fun _ => M.zero) (fun x => hf _), ms_zero, as_zero]
  rw [hz, add_zero'] at k
  rw [k, ← M.mul_smul, R.mul_comm, hv, M.one_smul]

end Part1

section Part2
variable {R : CommRingR} {G : FinGroup}

theorem d_zero (C : RGComplex R G) (r : Nat) : C.d r (C.obj r).zero = (C.obj (r + 1)).zero :=
  eq_zero_of_add_self _ (by rw [← C.d_add, (C.obj r).zero_add])

theorem d_ms {α : Type} (C : RGComplex R G) (r : Nat) (l : List α) (f : α → (C.obj r).carrier) :
    C.d r (modSum (C.obj r) (l.map f)) = modSum (C.obj (r + 1)) (l.map fun x => C.d r (f x)) := by
  induction l with
  | nil => exact d_zero C r
  | cons a l ih =>
    show C.d r ((C.obj r).add (f a) _) = (C.obj (r + 1)).add _ _
    rw [C.d_add, ih]

theorem rey_inv (M : RGMod R G) (inv : R.carrier) (x : M.carrier) :
    IsGInv M (reynolds M inv x) := by
  intro g
  show M.act g (M.smul inv (sumOverG M fun h => M.act h x)) = M.smul inv (sumOverG M fun h => M.act h x)
  rw [M.act_smul]
  congr 1
  show M.act g (modSum M _) = _
  rw [ms_act]
  have := sum_reindex M (fun h => M.act h x) g
  rw [← this]
  apply ms_congr
  intro h
  rw [M.act_mul]

theorem rey_fix (M : RGMod R G) (inv : R.carrier) (hinv : R.mul (R.ofNat G.order) inv = R.one)
    (x : M.carrier) (hx : IsGInv M x) : reynolds M inv x = x := by
  have hinv' : R.mul (R.ofNat G.elems.length) inv = R.one := hinv
  show M.smul inv (modSum M (G.elems.map fun h => M.act h x)) = x
  rw [ms_congr M _ _ (fun _ => x) hx, ms_const, ← M.mul_smul, R.mul_comm, hinv', M.one_smul]

theorem rey_d (C : RGComplex R G) (inv : R.carrier) (r : Nat) (x : (C.obj r).carrier) :
    C.d r (reynolds (C.obj r) inv x) = reynolds (C.obj (r + 1)) inv (C.d r x) := by
  show C.d r ((C.obj r).smul inv (modSum _ _)) = (C.obj (r + 1)).smul inv (modSum _ _)
  rw [C.d_smul, d_ms]
  congr 1
  apply ms_congr
  intro h
  exact C.d_act r h x

theorem part2 (C : RGComplex R G) (invOrd : R.carrier)
    (hinv : R.mul (R.ofNat G.order) invOrd = R.one) (r : Nat) :
    (∀ x, IsGInv (C.obj r) (reynolds (C.obj r) invOrd x)) ∧
    (∀ x, IsGInv (C.obj r) x → reynolds (C.obj r) invOrd x = x) ∧
    (∀ x, C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x)) ∧
    (∀ z, IsGInv (C.obj r) z → IsComplexCoboundary C r z → IsInvCoboundary C r z) ∧
    (∀ z, C.d r z = (C.obj (r + 1)).zero →
      (∀ g, IsComplexCoboundary C r ((C.obj r).sub ((C.obj r).act g z) z)) →
      ∃ z', IsGInv (C.obj r) z' ∧ C.d r z' = (C.obj (r + 1)).zero ∧
        IsComplexCoboundary C r ((C.obj r).sub z' z)) := by
  refine ⟨rey_inv _ invOrd, rey_fix _ invOrd hinv, rey_d C invOrd r, ?_, ?_⟩
  · intro z hz hc
    cases r with
    | zero => exact hc
    | succ r =>
      obtain ⟨b, hb⟩ := hc
      refine ⟨reynolds (C.obj r) invOrd b, rey_inv _ invOrd b, ?_⟩
      rw [rey_d, hb, rey_fix _ invOrd hinv z hz]
  · intro z hdz hg
    refine ⟨reynolds (C.obj r) invOrd z, rey_inv _ invOrd z, ?_, ?_⟩
    · rw [rey_d, hdz]
      show (C.obj (r + 1)).smul invOrd (modSum _ (G.elems.map fun h => (C.obj (r + 1)).act h _)) = _
      rw [ms_congr _ _ _ (fun _ => (C.obj (r + 1)).zero) (fun h => act_zero _ h), ms_zero,
        smul_zero']
    · cases r with
      | zero =>
        have hzi : IsGInv (C.obj 0) z := by
          intro g
          have k : (C.obj 0).add ((C.obj 0).act g z) ((C.obj 0).neg z) = (C.obj 0).zero := hg g
          have k2 := congrArg (C.obj 0).neg (neg_unique _ k)
          rw [neg_neg', neg_neg'] at k2
          exact k2.symm
        show (C.obj 0).add _ _ = _
        rw [rey_fix _ invOrd hinv z hzi]
        exact (C.obj 0).add_neg z
      | succ r =>
        have hch : ∀ g, ∃ b, C.d r b = (C.obj (r + 1)).sub ((C.obj (r + 1)).act g z) z := hg
        let B : G.carrier → (C.obj r).carrier := fun g => Classical.choose (hch g)
        have hB : ∀ g, C.d r (B g) = (C.obj (r + 1)).sub ((C.obj (r + 1)).act g z) z :=
          fun g => Classical.choose_spec (hch g)
        refine ⟨(C.obj r).smul invOrd (sumOverG (C.obj r) B), ?_⟩
        show C.d r ((C.obj r).smul invOrd (modSum _ (G.elems.map B))) = _
        rw [C.d_smul, d_ms, ms_congr _ _ _ _ hB]
        show (C.obj (r + 1)).smul invOrd (modSum _ (G.elems.map fun g =>
          (C.obj (r + 1)).add ((C.obj (r + 1)).act g z) ((C.obj (r + 1)).neg z))) = _
        have hinv' : R.mul (R.ofNat G.elems.length) invOrd = R.one := hinv
        rw [ms_add, ms_const, (C.obj (r + 1)).smul_add, ← (C.obj (r + 1)).mul_smul, R.mul_comm,
          hinv', (C.obj (r + 1)).one_smul]
        rfl

end Part2

section Part3

theorem cocyc_gen {R : CommRingR} {G : FinGroup} (M : RGMod R G) (a b : M.carrier) :
    M.add (M.add b (M.add M.zero (altSign M 1 (M.add a b)))) (altSign M 2 a) = M.zero := by
  have h1 : altSign M 1 (M.add a b) = M.neg (M.add a b) := rfl
  have h2 : altSign M 2 a = a := rfl
  rw [h1, h2, M.zero_add, neg_add', M.add_comm (M.neg a) (M.neg b), ← M.add_assoc, M.add_neg,
    M.zero_add, M.add_comm, M.add_neg]

theorem cob0_triv {R : CommRingR} {G : FinGroup} (M : RGMod R G) (hact : ∀ g x, M.act g x = x)
    (c : (Fin 0 → G.carrier) → M.carrier) (g : Fin 1 → G.carrier) :
    coboundary M 0 c g = M.zero := by
  show M.add (M.add (M.act _ (c (face0 g))) M.zero) (altSign M 1 (c (faceLast g))) = M.zero
  have e : faceLast g = face0 g := funext fun i => i.elim0
  rw [e, hact, add_zero']
  exact M.add_neg _

theorem part3 (ell : Nat) (hell : 2 ≤ ell) :
    ∃ f : (Fin 1 → (ZModGroup ell hell).carrier) → (ZModTrivMod ell hell).carrier,
      IsCocycle (ZModTrivMod ell hell) 1 f ∧ ¬ IsCoboundary (ZModTrivMod ell hell) 0 f := by
  refine ⟨fun t => t ⟨0, by omega⟩, fun g => ?_, fun ⟨c, hc⟩ => ?_⟩
  · exact cocyc_gen (ZModTrivMod ell hell) (g ⟨0, by omega⟩) (g ⟨1, by omega⟩)
  · have k := hc (fun _ => ⟨1, by omega⟩)
    have k0 := cob0_triv (ZModTrivMod ell hell) (fun _ _ => rfl) c (fun _ => ⟨1, by omega⟩)
    have k' := k.symm.trans k0
    have k3 := congrArg Fin.val k'
    exact absurd k3 (by show ¬ (1 = 0); omega)

end Part3

end OMA.D142_379448

theorem OMA.solution : type_of% @OMA.S_mo_379448.main :=
  ⟨fun _ _ M s f g => OMA.D142_379448.part1a M s f g,
    fun _ _ M hu s f hf => OMA.D142_379448.part1b M hu s f hf,
    fun _ _ C invOrd hinv r => OMA.D142_379448.part2 C invOrd hinv r,
    OMA.D142_379448.part3⟩
