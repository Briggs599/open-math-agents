import OMAStatements.S_mo_234616
namespace OMA.S_mo_234616.P
open OMA.S_mo_234616
section
variable {G : Type u} [Group G] {X : Type v} {Y : Type w} {U : Type w} [CommGroup U]
  {A : GroupAction G X}
theorem c1 (c : LineBundleCocycle A U) (x : X) : c.val 1 x = 1 := by
  have h := c.val_mul 1 1 x
  rw [one_mul, A.act_one] at h
  exact (mul_left_cancel (a := c.val 1 x) (by rw [← h, mul_one])).symm
theorem dt (q : OrbitQuotient A Y) (g : G) (x : X) : q.proj (A.act g x) = q.proj x :=
  ((q.proj_eq_iff _ _).2 ⟨g⁻¹, by rw [← A.act_mul, inv_mul_cancel, A.act_one]⟩)
theorem d1 (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) : DescendsAlong q c ↔ StabilizersActTrivially c := by
  constructor
  · intro ⟨u, _, hu⟩ x g hx; rw [← hu, hx, mul_inv_cancel]
  · intro hs
    let s : Y → X := fun y => Classical.choose (q.proj_surj y)
    have hs1 : ∀ y, q.proj (s y) = y := fun y => Classical.choose_spec (q.proj_surj y)
    have ex : ∀ x, ∃ k : G, A.act k (s (q.proj x)) = x := fun x => (q.proj_eq_iff _ _).1 (hs1 _)
    let k : X → G := fun x => Classical.choose (ex x)
    have hk : ∀ x, A.act (k x) (s (q.proj x)) = x := fun x => Classical.choose_spec (ex x)
    refine ⟨fun x => c.val (k x) (s (q.proj x)), dt q, fun g x => ?_⟩
    show c.val (k (A.act g x)) (s (q.proj (A.act g x))) * (c.val (k x) (s (q.proj x)))⁻¹ = c.val g x
    have e1 := hk (A.act g x); have e2 := hk x
    rw [dt q g x] at e1 ⊢
    generalize s (q.proj x) = x0 at *
    generalize k (A.act g x) = h at *; generalize k x = kk at *
    rw [← e2] at e1 ⊢
    have st : A.act ((g * kk)⁻¹ * h) x0 = x0 := by
      rw [A.act_mul, e1, ← A.act_mul g, ← A.act_mul, inv_mul_cancel, A.act_one]
    have e3 : c.val h x0 = c.val g (A.act kk x0) * c.val kk x0 := by
      have := c.val_mul (g * kk) ((g * kk)⁻¹ * h) x0
      rw [st, hs x0 _ st, mul_one, ← mul_assoc, mul_inv_cancel, one_mul, c.val_mul] at this
      exact this
    rw [e3, mul_inv_cancel_right]
theorem gp (c : LineBundleCocycle A U) (x : X) (g : G) (hg : A.act g x = x) :
    ∀ n, c.val (grpPow g n) x = grpPow (c.val g x) n
  | 0 => c1 c x
  | n+1 => by show c.val (grpPow g n * g) x = grpPow (c.val g x) n * c.val g x; rw [c.val_mul, hg, gp c x g hg n]
theorem d2 (q : OrbitQuotient A Y) (c : LineBundleCocycle A U) (e : Nat) (he : ∀ g : G, grpPow g e = 1) :
    StabilizersActTrivially (cocyclePow c e) ∧ DescendsAlong q (cocyclePow c e) := by
  have h : StabilizersActTrivially (cocyclePow c e) := fun x g hg => by
    show grpPow (c.val g x) e = 1; rw [← gp c x g hg, he, c1]
  exact ⟨h, (d1 q _).2 h⟩
end
instance iMA {R : Type v} [CommRing R] : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
instance iMC {R : Type v} [CommRing R] : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩
instance iAA {R : Type v} [CommRing R] : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance iAC {R : Type v} [CommRing R] : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
section
variable {G : Type u} [Group G] {R : Type v} [CommRing R] (α : RingGroupAction G R) (χ : RingCocycle α)
theorem q0 : χ.val 1 = 1 := by
  have h := χ.val_mul 1 1; rw [mul_one, α.act_one] at h
  exact (calc 1 = χ.val 1 * χ.inv 1 := (χ.val_inv 1).symm
    _ = χ.val 1 * χ.val 1 * χ.inv 1 := by rw [← h]
    _ = χ.val 1 * (χ.val 1 * χ.inv 1) := mul_assoc _ _ _
    _ = χ.val 1 := by rw [χ.val_inv, mul_one]).symm
theorem a0 (g : G) : α.act g 0 = 0 :=
  (add_left_cancel (a := α.act g 0) (by rw [add_zero, ← α.act_add, add_zero])).symm
theorem p3 : (∃ actM : GroupAction G R, ∀ g b, actM.act g b = α.act g b * χ.val g) ∧
      (IsInvariantSection χ 0 ∧
        (∀ b₁ b₂, IsInvariantSection χ b₁ → IsInvariantSection χ b₂ → IsInvariantSection χ (b₁ + b₂)) ∧
        (∀ r b, (∀ g, α.act g r = r) → IsInvariantSection χ b → IsInvariantSection χ (r * b))) ∧
      (∀ I : RingIdeal R, GeneratedByInvariants χ →
        ∀ g : G, InInertiaGroup α I g → I.mem (χ.val g - 1)) := by
  refine ⟨⟨⟨fun g b => α.act g b * χ.val g, fun b => by rw [α.act_one, q0, mul_one],
    fun g h b => by rw [α.act_mul, χ.val_mul, α.act_ring_mul]; ac_rfl⟩, fun _ _ => rfl⟩,
    ⟨fun g => by rw [a0, zero_mul], fun b1 b2 h1 h2 g => by rw [α.act_add, add_mul, h1 g, h2 g],
     fun r b hr hb g => by rw [α.act_ring_mul, hr g, mul_assoc, hb g]⟩, fun I ⟨ts, hi, hs⟩ g hg => ?_⟩
  have L1 : ∀ b, IsInvariantSection χ b → I.mem (χ.val g * b + -b) := fun b hb => by
    have m := I.mul_mem_left (χ.val g) (I.mul_mem_left (-1) (hg b))
    rw [neg_one_mul, sub_eq_add_neg, neg_add_rev, neg_neg, mul_add, mul_neg, mul_comm (χ.val g) (α.act g b), hb g] at m
    exact m
  have L2 : ∀ ts : List (R × R), (∀ p ∈ ts, IsInvariantSection χ p.2) →
      I.mem (χ.val g * ts.foldr (fun p acc => p.1 * p.2 + acc) 0 + -(ts.foldr (fun p acc => p.1 * p.2 + acc) 0)) := by
    intro ts; induction ts with
    | nil => intro _; show I.mem (χ.val g * 0 + -0); rw [mul_zero, neg_zero, add_zero]; exact I.zero_mem
    | cons p ts ih =>
      intro h
      have m := I.add_mem (I.mul_mem_left p.1 (L1 p.2 (h p (List.mem_cons_self ..))))
        (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
      show I.mem (χ.val g * (p.1 * p.2 + _) + -(p.1 * p.2 + _))
      have e : ∀ S : R, χ.val g * (p.1 * p.2 + S) + -(p.1 * p.2 + S) =
          p.1 * (χ.val g * p.2 + -p.2) + (χ.val g * S + -S) := fun S => by
        rw [mul_add, neg_add_rev, mul_add, mul_neg, ← mul_assoc (χ.val g) p.1 p.2, mul_comm (χ.val g) p.1,
          mul_assoc p.1 (χ.val g) p.2, add_assoc, add_assoc, ← add_assoc (χ.val g * S),
          add_comm _ (-(p.1 * p.2))]
      rw [e]; exact m
  have := L2 ts hi; rw [hs, mul_one] at this; rw [sub_eq_add_neg]; exact this
end
theorem p4 : InInertiaGroup conjAction ramifiedIdeal C2.flip ∧
      ¬ GeneratedByInvariants signCocycle ∧ GeneratedByInvariants (ringCocycleSq signCocycle) := by
  refine ⟨fun r => ⟨0, by change r.re - r.re = 3 * 0; omega⟩, fun ⟨ts, hi, hs⟩ => ?_, ⟨[(1, 1)], fun p hp => ?_, rfl⟩⟩
  · have L : ∀ ts : List (ZSqrt3 × ZSqrt3), (∀ p ∈ ts, IsInvariantSection signCocycle p.2) →
        ∃ k : Int, (ts.foldr (fun (p : ZSqrt3 × ZSqrt3) acc => p.1 * p.2 + acc) 0).re = 3 * k := by
      intro ts; induction ts with
      | nil => intro _; exact ⟨0, rfl⟩
      | cons p ts ih =>
        intro h
        obtain ⟨k, hk⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
        have hb := congrArg ZSqrt3.re (h p (List.mem_cons_self ..) C2.flip)
        change p.2.re * -1 + 3 * (-p.2.im * -0) = p.2.re at hb
        refine ⟨p.1.im * p.2.im + k, ?_⟩
        change p.1.re * p.2.re + 3 * (p.1.im * p.2.im) + (ts.foldr (fun (p : ZSqrt3 × ZSqrt3) acc => p.1 * p.2 + acc) 0).re = _
        rw [show p.2.re = 0 by omega, hk]; omega
    obtain ⟨k, hk⟩ := L ts hi; rw [hs] at hk; change (1 : Int) = 3 * k at hk; omega
  · rw [List.mem_singleton] at hp; subst hp; intro g; cases g <;> rfl
theorem main' : type_of% @OMA.S_mo_234616.main :=
  ⟨fun _ q c => d1 q c, fun _ q c e he => d2 q c e he, fun α χ => p3 α χ, p4⟩
end OMA.S_mo_234616.P
theorem OMA.solution : type_of% @OMA.S_mo_234616.main := OMA.S_mo_234616.P.main'
