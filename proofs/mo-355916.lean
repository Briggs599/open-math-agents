import OMAStatements.S_mo_355916

open OMA.S_mo_355916

namespace OMA.D259M355916

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddAction A D]

theorem shift (π : D → B) (hπ : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f)
    (a : A) (e f : D) : π (a +ᵥ e) = π (a +ᵥ f) + (π e - π f) := by
  rw [← hπ a e f]
  abel

theorem polar_add (π : D → B) (l : D) (hl : π l = 0)
    (hπ : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a b : A) :
    polar π l (a + b) = polar π l a + polar π l b := by
  unfold polar
  rw [add_vadd, shift π hπ a (b +ᵥ l) l, hl, sub_zero]

theorem polar_zero (π : D → B) (l : D) (hl : π l = 0) : polar (A := A) π l 0 = 0 := by
  unfold polar
  rw [zero_vadd, hl]

/-- `π (-a +ᵥ d) = π d - polar a` -/
theorem pi_back (π : D → B) (l : D) (hl : π l = 0)
    (hπ : ∀ (a : A) (e f : D), π (a +ᵥ e) - π (a +ᵥ f) = π e - π f) (a : A) (d : D) :
    π ((-a) +ᵥ d) = π d - polar π l a := by
  have h := shift π hπ (-a) d (a +ᵥ l)
  rw [neg_vadd_vadd, hl] at h
  rw [h]
  unfold polar
  abel

end OMA.D259M355916

open OMA.D259M355916 in
theorem OMA.solution : type_of% @OMA.S_mo_355916.main := by
  intro A B D _ _ _ π l hl hπ
  have hpol := polar_add π l hl hπ
  have hpb := pi_back π l hl hπ
  -- translating an element of the linear system
  have hfwd : ∀ (e : D) (a : A), π e = 0 → π (a +ᵥ e) = polar π l a := by
    intro e a he
    rw [shift π hπ a e l, he, hl, sub_zero, add_zero]
    rfl
  -- part (4) construction
  have hcon : ∀ (p : LinearSystem π × A) (k : A), polar π l k = 0 →
      ∃ q : LinearSystem π × A, q.1.val = back p.1.val k ∧ q.2 = p.2 + k ∧
        translate π q = translate π p ∧ (q = p ↔ k = 0) := by
    intro p k hk
    have hq : π ((-k) +ᵥ p.1.val) = 0 := by rw [hpb, p.1.property, hk, sub_zero]
    refine ⟨(⟨(-k) +ᵥ p.1.val, hq⟩, p.2 + k), rfl, rfl, ?_, ?_⟩
    · show (p.2 + k) +ᵥ ((-k) +ᵥ p.1.val) = p.2 +ᵥ p.1.val
      rw [add_vadd, vadd_neg_vadd]
    · constructor
      · intro h
        have h2 := congrArg Prod.snd h
        have h3 : p.2 + k = p.2 + 0 := by rw [add_zero]; exact h2
        exact add_left_cancel h3
      · intro h
        subst h
        refine Prod.ext (Subtype.ext ?_) ?_
        · show (-(0 : A)) +ᵥ p.1.val = p.1.val
          rw [neg_zero, zero_vadd]
        · show p.2 + 0 = p.2
          rw [add_zero]
  -- part (3)
  have heq : ∀ p q : LinearSystem π × A, translate π p = translate π q ↔
      ∃! k : A, polar π l k = 0 ∧ q.1.val = back p.1.val k ∧ q.2 = p.2 + k := by
    intro p q
    constructor
    · intro h
      have h' : p.2 +ᵥ p.1.val = q.2 +ᵥ q.1.val := h
      refine ⟨q.2 - p.2, ⟨?_, ?_, ?_⟩, ?_⟩
      · have e1 : (q.2 - p.2) +ᵥ q.1.val = p.1.val := by
          rw [sub_eq_add_neg, add_comm, add_vadd, ← h', neg_vadd_vadd]
        have := hfwd q.1.val (q.2 - p.2) q.1.property
        rw [e1, p.1.property] at this
        exact this.symm
      · show q.1.val = (-(q.2 - p.2)) +ᵥ p.1.val
        rw [neg_sub, sub_eq_add_neg, add_comm, add_vadd, h', neg_vadd_vadd]
      · abel
      · rintro k ⟨_, _, hk⟩
        rw [hk]
        abel
    · rintro ⟨k, ⟨_, h1, h2⟩, _⟩
      show p.2 +ᵥ p.1.val = q.2 +ᵥ q.1.val
      rw [h1, h2]
      show p.2 +ᵥ p.1.val = (p.2 + k) +ᵥ ((-k) +ᵥ p.1.val)
      rw [add_vadd, vadd_neg_vadd]
  refine ⟨hpol, ?_, heq, hcon, ?_, ?_⟩
  · refine ⟨{ toFun := fun p => ⟨(translate π p, p.2), hfwd p.1.val p.2 p.1.property⟩
              invFun := fun q => (⟨(-q.val.2) +ᵥ q.val.1, by
                rw [hpb, q.property, sub_self]⟩, q.val.2)
              left_inv := fun p => ?_
              right_inv := fun q => ?_ }, fun p => rfl, fun q => rfl⟩
    · refine Prod.ext (Subtype.ext ?_) rfl
      show (-p.2) +ᵥ (p.2 +ᵥ p.1.val) = p.1.val
      rw [neg_vadd_vadd]
    · refine Subtype.ext (Prod.ext ?_ rfl)
      show q.val.2 +ᵥ ((-q.val.2) +ᵥ q.val.1) = q.val.1
      rw [vadd_neg_vadd]
  · have hl0 : π l = 0 := hl
    constructor
    · rintro ⟨hinj, hsurj⟩
      refine ⟨?_, ?_⟩
      · have hker : ∀ k : A, polar π l k = 0 → k = 0 := by
          intro k hk
          obtain ⟨q, -, -, hq, hqp⟩ := hcon (⟨l, hl0⟩, (0 : A)) k hk
          exact hqp.1 (hinj hq)
        intro a b hab
        change polar π l a = polar π l b at hab
        have h1 : polar π l (a - b) = 0 := by
          have := hpol (a - b) b
          rw [sub_add_cancel, hab] at this
          have h2 : polar π l b + polar π l (a - b) = polar π l b + 0 := by
            rw [add_zero, add_comm]; exact this.symm
          exact add_left_cancel h2
        exact sub_eq_zero.1 (hker _ h1)
      · rintro _ ⟨d, rfl⟩
        obtain ⟨p, hp⟩ := hsurj d
        refine ⟨p.2, ?_⟩
        rw [← hp]
        exact (hfwd p.1.val p.2 p.1.property).symm
    · rintro ⟨hinj, hsub⟩
      refine ⟨fun p q hpq => ?_, fun d => ?_⟩
      · obtain ⟨k, ⟨hk, h1, h2⟩, -⟩ := (heq p q).1 hpq
        have hk0 : k = 0 := hinj (hk.trans (polar_zero π l hl).symm)
        subst hk0
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [h1]
          show p.1.val = (-(0 : A)) +ᵥ p.1.val
          rw [neg_zero, zero_vadd]
        · rw [h2, add_zero]
      · obtain ⟨a, ha⟩ := hsub (Set.mem_range_self d)
        have he : π ((-a) +ᵥ d) = 0 := by rw [hpb, ha, sub_self]
        refine ⟨(⟨(-a) +ᵥ d, he⟩, a), ?_⟩
        show a +ᵥ ((-a) +ᵥ d) = d
        rw [vadd_neg_vadd]
  · intro A' B' D' _ _ _ π' u v r hr hπr
    refine ⟨fun a => ?_, fun p => ?_, fun e a => ?_⟩
    · show π' (u a +ᵥ r l) = v (π (a +ᵥ l))
      rw [← hr, hπr]
    · have hp' : π' (r p.1.val) = 0 := by rw [hπr, p.1.property, map_zero]
      refine ⟨(⟨r p.1.val, hp'⟩, u p.2), rfl, rfl, ?_⟩
      show u p.2 +ᵥ r p.1.val = r (p.2 +ᵥ p.1.val)
      rw [hr]
    · show r ((-a) +ᵥ e) = (-(u a)) +ᵥ r e
      rw [hr, map_neg]
