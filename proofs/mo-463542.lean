import OMAStatements.S_mo_463542
namespace OMA.S_mo_463542.P
open OMA.S_mo_463542
theorem cl {m : ℕ} (i : Fin m) : Fin.castSucc i ≠ Fin.last m := fun e => by
  have h := congrArg Fin.val e; have := i.isLt
  simp only [Fin.coe_castSucc, Fin.val_last] at h; omega
theorem sz {k : Type} [Field k] {x : k} (h : x = x + x) : x = 0 :=
  add_left_cancel (h.symm.trans (add_zero x).symm)
theorem pz {k : Type} [Field k] {a : k × k} (h : a = a + a) : a = 0 :=
  Prod.ext (sz (congrArg Prod.fst h)) (sz (congrArg Prod.snd h))
theorem hs0 {M : Type} [Add M] [Zero M] (az : ∀ a : M, a + 0 = a) :
    ∀ (m : ℕ) (f : Fin m → M), (∀ i, f i = 0) → hodgeSum m f = 0
  | 0, _, _ => rfl
  | m + 1, f, h => by
    show hodgeSum m (fun i => f i.castSucc) + f (Fin.last m) = 0
    rw [hs0 az m _ (fun i => h _), h, az]
theorem hs1 {M : Type} [Add M] [Zero M] (az : ∀ a : M, a + 0 = a) (za : ∀ a : M, 0 + a = a) :
    ∀ (m : ℕ) (f : Fin m → M) (j : Fin m), (∀ i, i ≠ j → f i = 0) → hodgeSum m f = f j
  | 0, _, j, _ => j.elim0
  | m + 1, f, j, h => by
    show hodgeSum m (fun i => f i.castSucc) + f (Fin.last m) = f j
    revert h
    refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j
    · rw [hs0 az m _ (fun i => h _ (cl i)), za]
    · rw [hs1 az za m (fun i => f i.castSucc) j (fun i hi => h _ (fun e => hi (Fin.castSucc_inj.mp e))),
        h _ (fun e => cl j e.symm), az]
section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
  {π : Fin (n + 1) → (V × V) → (V × V)} {B : V × V → V × V → k × k}
theorem bL (hl : ∀ z₁ z₂ w, B (z₁ + z₂) w = B z₁ w + B z₂ w) (w : V × V) :
    ∀ (m : ℕ) (f : Fin m → V × V), B (hodgeSum m f) w = hodgeSum m (fun i => B (f i) w)
  | 0, _ => by
    show B 0 w = 0
    have h := hl 0 0 w
    have e : (0 : V × V) + 0 = 0 := Prod.ext (add_zero (0 : V)) (add_zero (0 : V))
    rw [e] at h
    exact pz h
  | m + 1, f => by
    show B (hodgeSum m (fun i => f i.castSucc) + f (Fin.last m)) w =
      hodgeSum m (fun i => B (f i.castSucc) w) + B (f (Fin.last m)) w
    rw [hl, bL hl w m]
theorem bR (hr : ∀ z w₁ w₂, B z (w₁ + w₂) = B z w₁ + B z w₂) (z : V × V) :
    ∀ (m : ℕ) (f : Fin m → V × V), B z (hodgeSum m f) = hodgeSum m (fun i => B z (f i))
  | 0, _ => by
    show B z 0 = 0
    have h := hr z 0 0
    have e : (0 : V × V) + 0 = 0 := Prod.ext (add_zero (0 : V)) (add_zero (0 : V))
    rw [e] at h
    exact pz h
  | m + 1, f => by
    show B z (hodgeSum m (fun i => f i.castSucc) + f (Fin.last m)) =
      hodgeSum m (fun i => B z (f i.castSucc)) + B z (f (Fin.last m))
    rw [hr, bR hr z m]
theorem KL (hl : ∀ z₁ z₂ w, B (z₁ + z₂) w = B z₁ w + B z₂ w)
    (hr : ∀ z w₁ w₂, B z (w₁ + w₂) = B z w₁ + B z w₂)
    (hsum : ∀ z, hodgeSum (n + 1) (fun p => π p z) = z)
    (ho : ∀ (p q : Fin (n + 1)) z w, p.val + q.val ≠ n → B (π p z) (π q w) = 0)
    (p : Fin (n + 1)) (z w : V × V) : B (π p z) w = B z (π (Fin.rev p) w) := by
  have e1 : B (π p z) w = B (π p z) (π (Fin.rev p) w) := by
    conv_lhs => rw [← hsum w]
    rw [bR hr]
    refine hs1 (M := k × k) (fun a => Prod.ext (add_zero a.1) (add_zero a.2))
      (fun a => Prod.ext (zero_add a.1) (zero_add a.2)) (n + 1) _ (Fin.rev p) fun (i : Fin (n + 1)) hi => ?_
    refine ho _ _ _ _ fun e => hi (Fin.ext ?_)
    have := p.isLt; have := i.isLt; rw [Fin.val_rev]; omega
  have e2 : B z (π (Fin.rev p) w) = B (π p z) (π (Fin.rev p) w) := by
    conv_lhs => rw [← hsum z]
    rw [bL hl]
    refine hs1 (M := k × k) (fun a => Prod.ext (add_zero a.1) (add_zero a.2))
      (fun a => Prod.ext (zero_add a.1) (zero_add a.2)) (n + 1) _ p fun (i : Fin (n + 1)) hi => ?_
    refine ho _ _ _ _ fun e => hi (Fin.ext ?_)
    have := p.isLt; have := i.isLt; rw [Fin.val_rev] at e; omega
  rw [e1, e2]
theorem P1 (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (hn : 1 ≤ n) (v : V)
    (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0) (h1 : ∀ w, B (v, 0) (π ⟨n - 1, by omega⟩ w) = 0) :
    HasConiveau π 2 v := by
  obtain ⟨-, -, hsum, hconj⟩ := hD
  obtain ⟨hl, hr, -, -, ho, hnd⟩ := hP
  have A : ∀ p : Fin (n + 1), p.val < 2 → π p (v, 0) = 0 := fun p hp => hnd _ fun w => by
    rw [KL hl hr hsum ho]
    rcases Nat.lt_or_ge p.val 1 with h | h
    · have : Fin.rev p = Fin.last n := Fin.ext (show n + 1 - (p.val + 1) = n by omega)
      rw [this]; exact h0 w
    · have : Fin.rev p = ⟨n - 1, by omega⟩ := Fin.ext (show n + 1 - (p.val + 1) = n - 1 by omega)
      rw [this]; exact h1 w
  intro p hp
  rcases hp with hp | hp
  · exact A p hp
  · have h2 := A (Fin.rev p) (show n + 1 - (p.val + 1) < 2 by have := p.isLt; omega)
    have h3 := hconj (Fin.rev p) (v, 0)
    rw [Fin.rev_rev, h2] at h3
    have h4 : cConj ((v, 0) : V × V) = (v, 0) := Prod.ext rfl (neg_zero : -(0 : V) = 0)
    have h5 : cConj (0 : V × V) = 0 := Prod.ext rfl (neg_zero : -(0 : V) = 0)
    rw [h4, h5] at h3; exact h3.symm
theorem P2 (hn : n ≤ 3) (hD : IsHodgeDecomp k n π) (v : V) (hv : HasConiveau π 2 v) : v = 0 := by
  obtain ⟨-, -, hsum, -⟩ := hD
  have h0 : hodgeSum (n + 1) (fun p => π p (v, 0)) = 0 :=
    hs0 (M := V × V) (fun a => Prod.ext (add_zero a.1) (add_zero a.2)) (n + 1) _
      (fun p => hv p (by have := p.isLt; omega))
  exact (congrArg Prod.fst (h0.symm.trans (hsum (v, 0)))).symm
theorem P3 (hn : 1 ≤ n) (hD : IsHodgeDecomp k n π) (hP : IsHodgePairing k n π B) (v : V)
    (ω₀ : V × V) (ω₁ : V × V → V × V)
    (h0 : ∀ w, B (v, 0) (π (Fin.last n) w) = 0) (hs : ∀ w, ∃ ξ, ω₁ ξ = π ⟨n - 1, by omega⟩ w)
    (hf : ∀ ξ (t : k), B (v, 0) (ω₀ + t • ω₁ ξ) = 0) :
    B (v, 0) ω₀ = 0 ∧ (∀ ξ, B (v, 0) (ω₁ ξ) = 0) ∧ HasConiveau π 2 v := by
  obtain ⟨-, hr, -⟩ := id hP
  have e0 : B (v, 0) ω₀ = 0 := by
    have := hf 0 0
    have e : ω₀ + (0 : k) • ω₁ 0 = ω₀ :=
      Prod.ext ((congrArg (fun x => ω₀.1 + x) (zero_smul k (ω₁ 0).1)).trans (add_zero ω₀.1))
        ((congrArg (fun x => ω₀.2 + x) (zero_smul k (ω₁ 0).2)).trans (add_zero ω₀.2))
    rwa [e] at this
  have e1 : ∀ ξ, B (v, 0) (ω₁ ξ) = 0 := fun ξ => by
    have := hf ξ 1
    have e : ω₀ + (1 : k) • ω₁ ξ = ω₀ + ω₁ ξ :=
      Prod.ext (congrArg (fun x => ω₀.1 + x) (one_smul k (ω₁ ξ).1))
        (congrArg (fun x => ω₀.2 + x) (one_smul k (ω₁ ξ).2))
    rw [e, hr, e0] at this
    exact Prod.ext ((zero_add _).symm.trans (congrArg Prod.fst this))
      ((zero_add _).symm.trans (congrArg Prod.snd this))
  exact ⟨e0, e1, P1 hD hP hn v h0 fun w => by obtain ⟨ξ, hξ⟩ := hs w; rw [← hξ]; exact e1 ξ⟩
end
theorem f3 {P : Fin (2 + 1) → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (by omega)
theorem g3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (by omega)
section
variable {k : Type} [Field k] (z : (Fin 3 → k) × (Fin 3 → k))
theorem a00 : (k3Proj (0 : Fin (2 + 1)) z).1 0 = (2 : k)⁻¹ * (z.1 0 - z.2 1) := rfl
theorem a01 : (k3Proj (0 : Fin (2 + 1)) z).1 1 = (2 : k)⁻¹ * (z.1 1 + z.2 0) := rfl
theorem a02 : (k3Proj (0 : Fin (2 + 1)) z).1 2 = 0 := rfl
theorem b00 : (k3Proj (0 : Fin (2 + 1)) z).2 0 = (2 : k)⁻¹ * (z.2 0 + z.1 1) := rfl
theorem b01 : (k3Proj (0 : Fin (2 + 1)) z).2 1 = (2 : k)⁻¹ * (z.2 1 - z.1 0) := rfl
theorem b02 : (k3Proj (0 : Fin (2 + 1)) z).2 2 = 0 := rfl
theorem a10 : (k3Proj (1 : Fin (2 + 1)) z).1 0 = 0 := rfl
theorem a11 : (k3Proj (1 : Fin (2 + 1)) z).1 1 = 0 := rfl
theorem a12 : (k3Proj (1 : Fin (2 + 1)) z).1 2 = z.1 2 := rfl
theorem b10 : (k3Proj (1 : Fin (2 + 1)) z).2 0 = 0 := rfl
theorem b11 : (k3Proj (1 : Fin (2 + 1)) z).2 1 = 0 := rfl
theorem b12 : (k3Proj (1 : Fin (2 + 1)) z).2 2 = z.2 2 := rfl
theorem a20 : (k3Proj (2 : Fin (2 + 1)) z).1 0 = (2 : k)⁻¹ * (z.1 0 + z.2 1) := rfl
theorem a21 : (k3Proj (2 : Fin (2 + 1)) z).1 1 = (2 : k)⁻¹ * (z.1 1 - z.2 0) := rfl
theorem a22 : (k3Proj (2 : Fin (2 + 1)) z).1 2 = 0 := rfl
theorem b20 : (k3Proj (2 : Fin (2 + 1)) z).2 0 = (2 : k)⁻¹ * (z.2 0 - z.1 1) := rfl
theorem b21 : (k3Proj (2 : Fin (2 + 1)) z).2 1 = (2 : k)⁻¹ * (z.2 1 + z.1 0) := rfl
theorem b22 : (k3Proj (2 : Fin (2 + 1)) z).2 2 = 0 := rfl
theorem r0 : Fin.rev (0 : Fin (2 + 1)) = 2 := rfl
theorem r1 : Fin.rev (1 : Fin (2 + 1)) = 1 := rfl
theorem r2 : Fin.rev (2 : Fin (2 + 1)) = 0 := rfl
theorem n01 : ¬ ((0 : Fin (2 + 1)) = 1) := by decide
theorem n02 : ¬ ((0 : Fin (2 + 1)) = 2) := by decide
theorem n10 : ¬ ((1 : Fin (2 + 1)) = 0) := by decide
theorem n12 : ¬ ((1 : Fin (2 + 1)) = 2) := by decide
theorem n20 : ¬ ((2 : Fin (2 + 1)) = 0) := by decide
theorem n21 : ¬ ((2 : Fin (2 + 1)) = 1) := by decide
theorem m01 : ¬ ((0 : Fin 3) = 1) := by decide
theorem m02 : ¬ ((0 : Fin 3) = 2) := by decide
theorem m10 : ¬ ((1 : Fin 3) = 0) := by decide
theorem m12 : ¬ ((1 : Fin 3) = 2) := by decide
theorem m20 : ¬ ((2 : Fin 3) = 0) := by decide
theorem m21 : ¬ ((2 : Fin 3) = 1) := by decide
theorem hS3 {M : Type} [Add M] [Zero M] (za : ∀ a : M, 0 + a = a) (f : Fin (2 + 1) → M) :
    hodgeSum (2 + 1) f = f 0 + f 1 + f 2 := by
  show 0 + f 0 + f 1 + f 2 = _; rw [za]
end
theorem P4 (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsHodgeDecomp k 2 (@k3Proj k _) ∧ IsHodgePairing k 2 (@k3Proj k _) (@k3Pair k _) ∧
      ∃ h : Fin 3 → k, h ≠ 0 ∧ HasConiveau (@k3Proj k _) 1 h ∧ ¬ HasConiveau (@k3Proj k _) 2 h := by
  have hA : ∀ x : k, (2 : k)⁻¹ * x + (2 : k)⁻¹ * x = x := fun x => by
    rw [← add_mul, ← mul_two, inv_mul_cancel₀ h2, one_mul]
  have hB : ∀ x : k, x * (2 : k)⁻¹ + x * (2 : k)⁻¹ = x := fun x => by
    rw [mul_comm x, hA]
  have hC : ∀ x y : k, x * ((2 : k)⁻¹ * y) + x * ((2 : k)⁻¹ * y) = x * y := fun x y => by
    rw [← mul_add, hA]
  have hD : ∀ x y : k, x * (y * (2 : k)⁻¹) + x * (y * (2 : k)⁻¹) = x * y := fun x y => by
    rw [← mul_add, hB]
  refine ⟨⟨f3 ?_ ?_ ?_, ?_, fun z => ?_, ?_⟩, ⟨fun z₁ z₂ w => ?_, fun z w₁ w₂ => ?_,
    fun c z w => ⟨?_, ?_⟩, fun z w => ⟨?_, ?_⟩, ?_, fun z hz => ?_⟩,
    fun j => if j = 2 then 1 else 0, ?_, ?_, ?_⟩
  · refine ⟨fun z w => ?_, fun c z => ?_, fun z => ?_⟩ <;> refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine ⟨fun z w => ?_, fun c z => ?_, fun z => ?_⟩ <;> refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine ⟨fun z w => ?_, fun c z => ?_, fun z => ?_⟩ <;> refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine f3 ?_ ?_ ?_ <;> refine f3 ?_ ?_ ?_ <;> intro z <;> refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · rw [hS3 (M := (Fin 3 → k) × (Fin 3 → k))
      (fun a => Prod.ext (funext fun j => zero_add (a.1 j)) (funext fun j => zero_add (a.2 j)))]
    refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine f3 ?_ ?_ ?_ <;> intro z <;> refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind
  · refine f3 ?_ ?_ ?_ <;> refine f3 ?_ ?_ ?_ <;> intro z w hpq <;>
      first
      | exact absurd rfl hpq
      | (refine Prod.ext ?_ ?_ <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind)
  · have k0 := hz ((fun j => if j = 0 then 1 else 0), 0)
    have k1 := hz ((fun j => if j = 1 then 1 else 0), 0)
    have k2 := hz ((fun j => if j = 2 then 1 else 0), 0)
    simp only [Prod.ext_iff, k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] at k0 k1 k2
    exact Prod.ext (funext (g3 k0.1 k1.1 k2.1)) (funext (g3 k0.2 k1.2 k2.2))
  · intro H
    have := congrFun H 2
    simp only [↓reduceIte, Pi.zero_apply] at this
    exact one_ne_zero this
  · refine f3 ?_ ?_ ?_ <;> intro hp <;>
      first
      | exact absurd hp (by decide)
      | (refine Prod.ext (funext (g3 ?_ ?_ ?_)) (funext (g3 ?_ ?_ ?_)) <;>
      simp only [k3Pair, cConj, mulI, a00, a01, a02, b00, b01, b02, a10, a11, a12, b10, b11, b12, a20, a21, a22,
          b20, b21, b22, r0, r1, r2, n01, n02, n10, n12, n20, n21, m01, m02, m10, m12, m20, m21, ↓reduceIte,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Pi.neg_apply, mul_add, add_mul,
          mul_sub, sub_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_zero, zero_mul, mul_comm,
          mul_assoc, mul_left_comm, sub_zero, zero_sub, add_zero, zero_add, neg_zero] <;>
      grind)
  · intro H
    have := congrArg (fun z => z.1 2) (H 1 (by decide))
    simp only [a12, ↓reduceIte, Prod.fst_zero, Pi.zero_apply] at this
    exact one_ne_zero this
theorem main' : type_of% @OMA.S_mo_463542.main :=
  ⟨fun k V _ _ _ n hn π B hD hP v h0 h1 => by
    have := P1 hD hP hn v h0 h1
    exact ⟨this, fun h p hp => h p (by omega), fun _ => this⟩,
   fun k V _ _ _ n hn π hD v hv => P2 hn hD v hv,
   fun k V _ _ _ n hn π B hD hP v ω₀ ω₁ h0 hs hf => P3 hn hD hP v ω₀ ω₁ h0 hs hf,
   fun k _ h2 => P4 k h2⟩
end OMA.S_mo_463542.P
theorem OMA.solution : type_of% @OMA.S_mo_463542.main := OMA.S_mo_463542.P.main'
