import OMAStatements.S_mo_265504
import Mathlib

namespace OMA.mo_265504_proof

open TensorProduct

universe u v w

/-! ### Injectivity after base change to a field, from leading terms -/

section Leading

variable {A : Type u} {κ : Type v} [CommRing A] [Field κ] [Algebra A κ]
variable {N : Type w} [AddCommGroup N] [Module A N]

/-- The `κ`-linear extension of an `A`-linear functional. -/
noncomputable def ext (κ : Type v) [Field κ] [Algebra A κ] (c : N →ₗ[A] A) :
    κ ⊗[A] N →ₗ[κ] κ :=
  (AlgebraTensorModule.rid A κ κ).toLinearMap ∘ₗ c.baseChange κ

theorem ext_tmul (c : N →ₗ[A] A) (t : κ) (n : N) :
    ext κ c (t ⊗ₜ[A] n) = algebraMap A κ (c n) * t := by
  change AlgebraTensorModule.rid A κ κ (t ⊗ₜ[A] (c n)) = _
  rw [AlgebraTensorModule.rid_tmul, Algebra.smul_def]

variable {I : Type} [LinearOrder I] [WellFoundedLT I]

theorem coord_injective (co : I → N →ₗ[A] A) (g : I → N) (E : Set I)
    (hg1 : ∀ p ∈ E, algebraMap A κ (co p (g p)) ≠ 0)
    (hg2 : ∀ p ∈ E, ∀ q, p < q → co q (g p) = 0)
    (hlead : ∀ n : N, n ≠ 0 → ∃ p ∈ E, co p n ≠ 0 ∧ ∀ q, p < q → co q n = 0)
    (x : κ ⊗[A] N) (hx : ∀ p, ext κ (co p) x = 0) : x = 0 := by
  classical
  let v : E → κ ⊗[A] N := fun p => (1 : κ) ⊗ₜ[A] g p
  -- the elements `1 ⊗ g p` span
  have hspan1 : ∀ p : I, ∀ n : N, (∀ q, p < q → co q n = 0) →
      (1 : κ) ⊗ₜ[A] n ∈ Submodule.span κ (Set.range v) := by
    intro p
    induction p using WellFoundedLT.induction with
    | ind p ih =>
    intro n hn
    by_cases hn0 : n = 0
    · rw [hn0, tmul_zero]
      exact Submodule.zero_mem _
    obtain ⟨p', hp', hc, hab⟩ := hlead n hn0
    have hle : p' ≤ p := by
      by_contra h
      exact hc (hn p' (not_le.1 h))
    set c : A := co p' n with hcdef
    set t : A := co p' (g p') with htdef
    have ht : algebraMap A κ t ≠ 0 := hg1 p' hp'
    have hv : (1 : κ) ⊗ₜ[A] g p' ∈ Submodule.span κ (Set.range v) :=
      Submodule.subset_span ⟨⟨p', hp'⟩, rfl⟩
    have hn' : (1 : κ) ⊗ₜ[A] (t • n - c • g p') ∈ Submodule.span κ (Set.range v) := by
      by_cases h0 : t • n - c • g p' = 0
      · rw [h0, tmul_zero]
        exact Submodule.zero_mem _
      obtain ⟨p'', _, hc'', hab''⟩ := hlead _ h0
      have hz : ∀ q, p' ≤ q → co q (t • n - c • g p') = 0 := by
        intro q hq
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rcases hq.eq_or_lt with h | h
        · rw [← h, ← hcdef, ← htdef, mul_comm, sub_self]
        · rw [hab q h, hg2 p' hp' q h, mul_zero, mul_zero, sub_zero]
      have hlt : p'' < p' := by
        by_contra h
        exact hc'' (hz p'' (not_lt.1 h))
      exact ih p'' (lt_of_lt_of_le hlt hle) _ hab''
    have hkey : algebraMap A κ t • ((1 : κ) ⊗ₜ[A] n)
        = (1 : κ) ⊗ₜ[A] (t • n - c • g p') + algebraMap A κ c • ((1 : κ) ⊗ₜ[A] g p') := by
      rw [tmul_sub, tmul_smul, tmul_smul, algebraMap_smul, algebraMap_smul, sub_add_cancel]
    have hmem : algebraMap A κ t • ((1 : κ) ⊗ₜ[A] n) ∈ Submodule.span κ (Set.range v) := by
      rw [hkey]
      exact Submodule.add_mem _ hn' (Submodule.smul_mem _ _ hv)
    have h1 := Submodule.smul_mem _ (algebraMap A κ t)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at h1
  have hspan : ∀ y : κ ⊗[A] N, y ∈ Submodule.span κ (Set.range v) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | tmul t n =>
      have h1 : t ⊗ₜ[A] n = t • ((1 : κ) ⊗ₜ[A] n) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h1]
      refine Submodule.smul_mem _ _ ?_
      by_cases hn0 : n = 0
      · rw [hn0, tmul_zero]
        exact Submodule.zero_mem _
      obtain ⟨p, _, _, hab⟩ := hlead n hn0
      exact hspan1 p n hab
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hspan x)
  by_cases hc0 : c = 0
  · rw [← hc, hc0, Finsupp.sum_zero_index]
  exfalso
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image c.support (fun q : E => (q : I))
    (Finsupp.support_nonempty_iff.2 hc0)
  have h1 := hx (p : I)
  rw [← hc, Finsupp.sum, map_sum, Finset.sum_eq_single p] at h1
  · rw [map_smul, ext_tmul, mul_one, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact (Finsupp.mem_support_iff.1 hp) h
    · exact hg1 p p.2 h
  · intro q hq hqp
    have hlt : (q : I) < p := lt_of_le_of_ne (hmax q hq) fun h => hqp (Subtype.ext h)
    rw [map_smul, ext_tmul, hg2 q q.2 p hlt, map_zero, zero_mul, smul_zero]
  · intro h
    exact absurd hp h

end Leading

/-! ### Submodules of free modules over a polynomial ring -/

section Poly

variable {A : Type u} [CommRing A] [IsDomain A] {n r : ℕ}

/-- Positions of coefficients in a vector of polynomials, ordered by index and monomial. -/
abbrev Pos (n r : ℕ) : Type := Fin r ×ₗ (MonomialOrder.lex (σ := Fin n)).syn

/-- The position of the monomial `β` in the entry `i`. -/
noncomputable def pos (i : Fin r) (β : Fin n →₀ ℕ) : Pos n r :=
  toLex (i, (MonomialOrder.lex (σ := Fin n)).toSyn β)

/-- The coefficient at a position. -/
noncomputable def co (A : Type u) [CommRing A] (p : Pos n r) :
    (Fin r → MvPolynomial (Fin n) A) →ₗ[A] A :=
  (MvPolynomial.lcoeff A ((MonomialOrder.lex (σ := Fin n)).toSyn.symm (ofLex p).2)) ∘ₗ
    LinearMap.proj (ofLex p).1

theorem co_pos (i : Fin r) (β : Fin n →₀ ℕ) (f : Fin r → MvPolynomial (Fin n) A) :
    co A (pos i β) f = MvPolynomial.coeff β (f i) := by
  change MvPolynomial.coeff ((MonomialOrder.lex (σ := Fin n)).toSyn.symm
    ((MonomialOrder.lex (σ := Fin n)).toSyn β)) (f i) = _
  rw [AddEquiv.symm_apply_apply]

theorem pos_surj (p : Pos n r) : ∃ i β, p = pos i β :=
  ⟨(ofLex p).1, (MonomialOrder.lex (σ := Fin n)).toSyn.symm (ofLex p).2, by
    unfold pos
    rw [AddEquiv.apply_symm_apply]
    rfl⟩

theorem pos_lt {i j : Fin r} {β γ : Fin n →₀ ℕ} : pos i β < pos j γ ↔
    i < j ∨ i = j ∧ (MonomialOrder.lex (σ := Fin n)).toSyn β
      < (MonomialOrder.lex (σ := Fin n)).toSyn γ :=
  Prod.Lex.toLex_lt_toLex

theorem pos_lt_add {i j : Fin r} {β γ δ : Fin n →₀ ℕ} (h : pos i (δ + β) < pos j (δ + γ)) :
    pos i β < pos j γ := by
  rw [pos_lt] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_⟩
    rw [map_add, map_add] at h2
    exact lt_of_add_lt_add_left h2

/-- `p` is the leading position of `f`. -/
def IsLead (p : Pos n r) (f : Fin r → MvPolynomial (Fin n) A) : Prop :=
  co A p f ≠ 0 ∧ ∀ q, p < q → co A q f = 0

theorem exists_lead (f : Fin r → MvPolynomial (Fin n) A) (hf : f ≠ 0) : ∃ p, IsLead p f := by
  classical
  let s : Finset (Pos n r) := Finset.univ.biUnion fun i => (f i).support.image (pos i)
  have hs : ∀ q, co A q f ≠ 0 → q ∈ s := by
    intro q hq
    obtain ⟨i, β, rfl⟩ := pos_surj q
    rw [co_pos] at hq
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2
      ⟨β, MvPolynomial.mem_support_iff.2 hq, rfl⟩⟩
  have hne : (s.filter fun q => co A q f ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hi
    have h1 : co A (pos i β) f ≠ 0 := by rwa [co_pos]
    exact ⟨pos i β, Finset.mem_filter.2 ⟨hs _ h1, h1⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image _ (fun q => q) hne
  refine ⟨p, (Finset.mem_filter.1 hp).2, fun q hq => ?_⟩
  by_contra h
  exact absurd (hmax q (Finset.mem_filter.2 ⟨hs q h, h⟩)) (not_le.2 hq)

/-- Multiplication by a monomial shifts the leading position. -/
theorem lead_shift {i : Fin r} {β δ : Fin n →₀ ℕ} {f : Fin r → MvPolynomial (Fin n) A}
    (h : ∀ q, pos i β < q → co A q f = 0) (q : Pos n r) (hq : pos i (δ + β) < q) :
    co A q (MvPolynomial.monomial δ (1 : A) • f) = 0 := by
  obtain ⟨j, γ, rfl⟩ := pos_surj q
  rw [co_pos, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_monomial_mul']
  split_ifs with hle
  · have h1 : γ = δ + (γ - δ) := (add_tsub_cancel_of_le hle).symm
    rw [h1] at hq
    rw [one_mul, ← co_pos]
    exact h _ (pos_lt_add hq)
  · rfl

theorem lead_coeff {i : Fin r} {β δ : Fin n →₀ ℕ} (f : Fin r → MvPolynomial (Fin n) A) :
    co A (pos i (δ + β)) (MvPolynomial.monomial δ (1 : A) • f) = co A (pos i β) f := by
  rw [co_pos, co_pos, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_monomial_mul, one_mul]

/-- For a submodule `N` of a free module over `A[x₁, …, xₙ]`, the inclusion stays injective after
base change to every field in which a suitable nonzero `a : A` does not vanish. -/
theorem poly_injective (N : Submodule (MvPolynomial (Fin n) A) (Fin r → MvPolynomial (Fin n) A)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (κ : Type v) [Field κ] [Algebra A κ], algebraMap A κ a ≠ 0 →
      Function.Injective (((N.restrictScalars A).subtype).lTensor κ) := by
  classical
  -- leading monomials of the elements of `N`, by index
  let E : Fin r → Set (Fin n →₀ ℕ) := fun i => {β | ∃ f ∈ N, IsLead (pos i β) f}
  have hpwo : ∀ i, (E i).IsPWO := fun i => Set.isPWO_of_wellQuasiOrderedLE _
  let F : Fin r → Set (Fin n →₀ ℕ) := fun i => {β | Minimal (· ∈ E i) β}
  have hFfin : ∀ i, (F i).Finite := fun i =>
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      ((hpwo i).mono (setOfPred_minimal_subset _))
  have hFE : ∀ i, ∀ β ∈ F i, β ∈ E i := fun i β hβ => hβ.1
  have hch : ∀ (i : Fin r) (β : Fin n →₀ ℕ), ∃ f : Fin r → MvPolynomial (Fin n) A, f ∈ N ∧
      (β ∈ E i → IsLead (pos i β) f) := by
    intro i β
    by_cases h : β ∈ E i
    · obtain ⟨f, hf, hl⟩ := h
      exact ⟨f, hf, fun _ => hl⟩
    · exact ⟨0, N.zero_mem, fun h' => absurd h' h⟩
  choose h hhN hhl using hch
  let a : A := ∏ i, ∏ β ∈ (hFfin i).toFinset, co A (pos i β) (h i β)
  have hdvd : ∀ i, ∀ β ∈ F i, co A (pos i β) (h i β) ∣ a := by
    intro i β hβ
    have h1 : co A (pos i β) (h i β) ∣ ∏ β ∈ (hFfin i).toFinset, co A (pos i β) (h i β) :=
      Finset.dvd_prod_of_mem (fun β => co A (pos i β) (h i β)) ((hFfin i).mem_toFinset.2 hβ)
    exact h1.trans (Finset.dvd_prod_of_mem
      (fun i => ∏ β ∈ (hFfin i).toFinset, co A (pos i β) (h i β)) (Finset.mem_univ i))
  refine ⟨a, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun β hβ => ?_
    exact (hhl i β (hFE i β ((hFfin i).mem_toFinset.1 hβ))).1
  intro κ _ _ ha
  -- an element of `N` with a given leading position
  have hgen : ∀ p : Pos n r, ∃ g : N.restrictScalars A, (∃ f ∈ N, IsLead p f) →
      algebraMap A κ (co A p (g : Fin r → MvPolynomial (Fin n) A)) ≠ 0 ∧
        ∀ q, p < q → co A q (g : Fin r → MvPolynomial (Fin n) A) = 0 := by
    intro p
    obtain ⟨i, β, rfl⟩ := pos_surj p
    by_cases hp : β ∈ E i
    · obtain ⟨β₀, hle, hmin⟩ := (hpwo i).exists_le_minimal hp
      have hF : β₀ ∈ F i := hmin
      have hβ : β = (β - β₀) + β₀ := (tsub_add_cancel_of_le hle).symm
      have hl := hhl i β₀ (hFE i β₀ hF)
      refine ⟨⟨MvPolynomial.monomial (β - β₀) (1 : A) • h i β₀, N.smul_mem _ (hhN i β₀)⟩,
        fun _ => ⟨?_, ?_⟩⟩
      · change algebraMap A κ (co A (pos i β)
          (MvPolynomial.monomial (β - β₀) (1 : A) • h i β₀)) ≠ 0
        have h1 : co A (pos i β) (MvPolynomial.monomial (β - β₀) (1 : A) • h i β₀)
            = co A (pos i β₀) (h i β₀) := by
          conv_lhs => rw [show pos i β = pos i ((β - β₀) + β₀) by rw [← hβ]]
          exact lead_coeff _
        rw [h1]
        obtain ⟨d, hd⟩ := hdvd i β₀ hF
        intro h0
        apply ha
        rw [hd, map_mul, h0, zero_mul]
      · intro q hq
        change co A q (MvPolynomial.monomial (β - β₀) (1 : A) • h i β₀) = 0
        exact lead_shift hl.2 q (by rwa [← hβ])
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose g hg using hgen
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine coord_injective (κ := κ) (fun p => co A p ∘ₗ (N.restrictScalars A).subtype) g
    {p | ∃ f ∈ N, IsLead p f} (fun p hp => (hg p hp).1) (fun p hp => (hg p hp).2) ?_ x ?_
  · intro m hm
    have hm' : (m : Fin r → MvPolynomial (Fin n) A) ≠ 0 := fun h0 => hm (Subtype.ext h0)
    obtain ⟨p, hp⟩ := exists_lead _ hm'
    exact ⟨p, ⟨m, m.2, hp⟩, hp⟩
  · intro p
    have h1 : ∀ y : κ ⊗[A] (N.restrictScalars A),
        ext κ (co A p ∘ₗ (N.restrictScalars A).subtype) y
          = ext κ (co A p) (((N.restrictScalars A).subtype).lTensor κ y) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]
      | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
      | tmul t m =>
        rw [LinearMap.lTensor_tmul, ext_tmul, ext_tmul]
        rfl
    rw [h1, hx, map_zero]

end Poly

/-! ### Finite modules over algebras of finite type -/

section FiniteType

variable {A : Type u} [CommRing A] [IsDomain A] {B : Type u} [CommRing B] [Algebra A B]

theorem finite_injective [Algebra.FiniteType A B] {N P : Type u} [AddCommGroup N] [AddCommGroup P]
    [Module B N] [Module B P] [Module A N] [Module A P] [IsScalarTower A B N]
    [IsScalarTower A B P] [Module.Finite B P] (f : N →ₗ[B] P) (hf : Function.Injective f) :
    ∃ a : A, a ≠ 0 ∧ ∀ (κ : Type v) [Field κ] [Algebra A κ], algebraMap A κ a ≠ 0 →
      Function.Injective ((f.restrictScalars A).lTensor κ) := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType A B)
  obtain ⟨r, ψ, hψ⟩ := Module.Finite.exists_fin' B P
  -- the surjection from a free module over the polynomial ring
  let π : (Fin r → MvPolynomial (Fin n) A) →ₗ[A] P :=
    (ψ.restrictScalars A) ∘ₗ (φ.toLinearMap.compLeft (Fin r))
  have hπ : ∀ v, π v = ψ fun i => φ (v i) := fun v => rfl
  have hπs : ∀ (s : MvPolynomial (Fin n) A) (v), π (s • v) = φ s • π v := by
    intro s v
    rw [hπ, hπ, ← map_smul]
    congr 1
    funext i
    simp
  have hπsurj : Function.Surjective π := by
    intro y
    obtain ⟨w, rfl⟩ := hψ y
    choose v hv using fun i => hφ (w i)
    exact ⟨v, by rw [hπ]; congr 1; funext i; exact hv i⟩
  let N' : Submodule (MvPolynomial (Fin n) A) (Fin r → MvPolynomial (Fin n) A) :=
    { carrier := {v | π v ∈ LinearMap.range f}
      add_mem' := fun {v w} hv hw => by
        change π (v + w) ∈ LinearMap.range f
        rw [map_add]
        exact Submodule.add_mem _ hv hw
      zero_mem' := by
        change π 0 ∈ LinearMap.range f
        rw [map_zero]
        exact Submodule.zero_mem _
      smul_mem' := fun s v hv => by
        change π (s • v) ∈ LinearMap.range f
        rw [hπs]
        exact Submodule.smul_mem _ _ hv }
  obtain ⟨a, ha0, ha⟩ := poly_injective.{u, v} N'
  refine ⟨a, ha0, fun κ _ _ hκ => ?_⟩
  have hinj := ha κ hκ
  -- the lift `N' → N`
  let e : N ≃ₗ[B] LinearMap.range f := LinearEquiv.ofInjective f hf
  let θ : N'.restrictScalars A →ₗ[A] N :=
    (e.symm.toLinearMap.restrictScalars A) ∘ₗ
      ((π ∘ₗ (N'.restrictScalars A).subtype).codRestrict ((LinearMap.range f).restrictScalars A)
        fun v => v.2)
  have hθ : ∀ v : N'.restrictScalars A, f (θ v) = π v := by
    intro v
    have h1 : e (θ v) = ⟨π v, v.2⟩ := e.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hθsurj : Function.Surjective θ := by
    intro m
    obtain ⟨v, hv⟩ := hπsurj (f m)
    refine ⟨⟨v, ⟨m, hv.symm⟩⟩, hf ?_⟩
    rw [hθ]
    exact hv
  let k : LinearMap.ker π →ₗ[A] N'.restrictScalars A :=
    (LinearMap.ker π).subtype.codRestrict _ fun v => ⟨0, by
      rw [map_zero]
      exact (LinearMap.mem_ker.1 v.2).symm⟩
  have hθk : θ ∘ₗ k = 0 := by
    ext v
    apply hf
    rw [LinearMap.comp_apply, hθ, LinearMap.zero_apply, map_zero]
    exact LinearMap.mem_ker.1 v.2
  have hcomp : (f.restrictScalars A) ∘ₗ θ = π ∘ₗ (N'.restrictScalars A).subtype :=
    LinearMap.ext hθ
  have hksub : (N'.restrictScalars A).subtype ∘ₗ k = (LinearMap.ker π).subtype :=
    LinearMap.ext fun v => rfl
  have hex : Function.Exact ((LinearMap.ker π).subtype.lTensor κ) (π.lTensor κ) :=
    lTensor_exact κ (LinearMap.exact_subtype_ker_map π) hπsurj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective κ hθsurj y
  rw [← LinearMap.lTensor_comp_apply, hcomp, LinearMap.lTensor_comp_apply] at hy
  obtain ⟨t, ht⟩ := (hex _).1 hy
  rw [← hksub, LinearMap.lTensor_comp_apply] at ht
  have hz : k.lTensor κ t = z := hinj ht
  rw [← hz, ← LinearMap.lTensor_comp_apply, hθk, LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- A finite torsion-free module over a domain embeds in a finite free module. -/
theorem exists_embedding [IsDomain B] {M : Type u} [AddCommGroup M] [Module B M]
    [Module.Finite B M] (htf : ∀ (b : B) (m : M), b ≠ 0 → b • m = 0 → m = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (e : M →ₗ[B] (ι → B)), Function.Injective e := by
  classical
  obtain ⟨k, ψ, hψ⟩ := Module.Finite.exists_fin' B M
  let v : Fin k → M := fun i => ψ (Pi.single i 1)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn B v
  have hch : ∀ i : Fin k, ∃ a : B, a ≠ 0 ∧ a • v i ∈ Submodule.span B (v '' s) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by
        rw [one_smul]
        exact Submodule.subset_span ⟨i, hi, rfl⟩⟩
    · exact hmax i hi
  choose a ha0 ha using hch
  let d : B := ∏ i, a i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha0 i
  let T : Submodule B M := Submodule.span B (Set.range fun i : s => v i)
  have hT : Submodule.span B (v '' s) = T := by
    rw [Set.image_eq_range]
  have hdv : ∀ i, d • v i ∈ T := by
    intro i
    obtain ⟨c, hc⟩ : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [hc, mul_comm, mul_smul, ← hT]
    exact Submodule.smul_mem _ _ (ha i)
  have hdm : ∀ m : M, d • m ∈ T := by
    intro m
    obtain ⟨w, rfl⟩ := hψ m
    have h1 : w = ∑ i, w i • (Pi.single i (1 : B) : Fin k → B) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [h1, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_comm]
    exact Submodule.smul_mem _ _ (hdv i)
  have hli : LinearIndependent B (fun i : s => v i) := hs
  let b : Module.Basis s B T := Module.Basis.span hli
  let m1 : M →ₗ[B] T := (LinearMap.lsmul B M d).codRestrict T hdm
  refine ⟨s, inferInstance, b.equivFun.toLinearMap ∘ₗ m1, ?_⟩
  rw [LinearMap.coe_comp]
  refine b.equivFun.injective.comp ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  refine htf d m hd0 ?_
  exact congrArg Subtype.val hm

end FiniteType

/-! ### Base change of an embedding along `B → B ⊗ κ` -/

section BaseChange

variable {A : Type u} [CommRing A] {B : Type u} [CommRing B] [Algebra A B]
variable {κ : Type u} [CommRing κ] [Algebra A κ]

/-- `(B ⊗[A] κ) ⊗[B] M ≃ M ⊗[A] κ`, on elements. -/
noncomputable def swapB (κ : Type u) [CommRing κ] [Algebra A κ] (M : Type u) [AddCommGroup M]
    [Module B M] [Module A M] [IsScalarTower A B M] :
    (B ⊗[A] κ) ⊗[B] M ≃+ κ ⊗[A] M :=
  ((TensorProduct.comm B (B ⊗[A] κ) M).toAddEquiv.trans
    (AlgebraTensorModule.cancelBaseChange A B B M κ).toAddEquiv).trans
      (TensorProduct.comm A M κ).toAddEquiv

theorem swapB_tmul {M : Type u} [AddCommGroup M] [Module B M] [Module A M] [IsScalarTower A B M]
    (b : B) (t : κ) (m : M) : swapB κ M ((b ⊗ₜ[A] t) ⊗ₜ[B] m) = t ⊗ₜ[A] (b • m) := rfl

theorem swapB_natural {N P : Type u} [AddCommGroup N] [AddCommGroup P] [Module B N] [Module B P]
    [Module A N] [Module A P] [IsScalarTower A B N] [IsScalarTower A B P] (f : N →ₗ[B] P)
    (x : (B ⊗[A] κ) ⊗[B] N) :
    swapB κ P (f.baseChange (B ⊗[A] κ) x) = (f.restrictScalars A).lTensor κ (swapB κ N x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c m =>
    induction c using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul b t =>
      rw [LinearMap.baseChange_tmul, swapB_tmul, swapB_tmul, LinearMap.lTensor_tmul]
      exact congrArg (fun z => t ⊗ₜ[A] z) (map_smul f b m).symm

theorem baseChange_injective {N P : Type u} [AddCommGroup N] [AddCommGroup P] [Module B N]
    [Module B P] [Module A N] [Module A P] [IsScalarTower A B N] [IsScalarTower A B P]
    (f : N →ₗ[B] P) (h : Function.Injective ((f.restrictScalars A).lTensor κ)) :
    Function.Injective (f.baseChange (B ⊗[A] κ)) := by
  intro x y hxy
  apply (swapB κ N).injective
  apply h
  rw [← swapB_natural, ← swapB_natural, hxy]

end BaseChange

/-- Generic behaviour of a finite torsion-free module and of a nonzero element. -/
theorem generic_fibre {A : Type u} [CommRing A] [IsDomain A] {B : Type u} [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.FiniteType A B] {M : Type u} [AddCommGroup M] [Module B M]
    [Module.Finite B M] (htf : ∀ (b : B) (m : M), b ≠ 0 → b • m = 0 → m = 0) (b : B)
    (hb : b ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (κ : Type u) [Field κ] [Algebra A κ], algebraMap A κ a ≠ 0 →
      (∃ (ι : Type) (_ : Fintype ι) (e : (B ⊗[A] κ) ⊗[B] M →ₗ[B ⊗[A] κ] (ι → B ⊗[A] κ)),
        Function.Injective e) ∧
      algebraMap B (B ⊗[A] κ) b ∈ nonZeroDivisors (B ⊗[A] κ) := by
  classical
  letI : Module A M := Module.compHom M (algebraMap A B)
  haveI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun r x => rfl
  obtain ⟨ι, hι, e, he⟩ := exists_embedding htf
  obtain ⟨a₁, h₁, H₁⟩ := finite_injective.{u, u} (A := A) e he
  have hmul : Function.Injective (LinearMap.lsmul B B b) := by
    intro x y hxy
    exact mul_left_cancel₀ hb hxy
  obtain ⟨a₂, h₂, H₂⟩ := finite_injective.{u, u} (A := A) (LinearMap.lsmul B B b) hmul
  refine ⟨a₁ * a₂, mul_ne_zero h₁ h₂, fun κ _ _ hκ => ?_⟩
  rw [map_mul] at hκ
  have i₁ := baseChange_injective e (H₁ κ (left_ne_zero_of_mul hκ))
  have i₂ := baseChange_injective (LinearMap.lsmul B B b) (H₂ κ (right_ne_zero_of_mul hκ))
  constructor
  · refine ⟨ι, hι, (TensorProduct.piScalarRight B (B ⊗[A] κ) (B ⊗[A] κ) ι).toLinearMap ∘ₗ
      e.baseChange (B ⊗[A] κ), ?_⟩
    rw [LinearMap.coe_comp]
    exact (TensorProduct.piScalarRight B (B ⊗[A] κ) (B ⊗[A] κ) ι).injective.comp i₁
  · rw [mem_nonZeroDivisors_iff_right]
    intro c hc
    have h3 : (LinearMap.lsmul B B b).baseChange (B ⊗[A] κ) (c ⊗ₜ[B] (1 : B)) = 0 := by
      rw [LinearMap.baseChange_tmul]
      change c ⊗ₜ[B] (b • (1 : B)) = 0
      rw [tmul_smul, ← algebraMap_smul (B ⊗[A] κ) b, smul_tmul', smul_eq_mul, mul_comm, hc,
        zero_tmul]
    have h4 := i₂ (h3.trans (map_zero _).symm)
    have h5 := congrArg (TensorProduct.rid B (B ⊗[A] κ)) h4
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h5
    exact h5

/-! ### Rank after base change -/

section Rank

/-- A finite torsion-free module over a domain sits between two free modules of its rank, up to a
nonzero scalar. -/
theorem exists_pair {B : Type u} [CommRing B] [IsDomain B] {M : Type u} [AddCommGroup M]
    [Module B M] [Module.Finite B M] (htf : ∀ (b : B) (m : M), b ≠ 0 → b • m = 0 → m = 0) :
    ∃ (d : B) (φ : (Fin (Module.finrank B M) → B) →ₗ[B] M)
      (ψ : M →ₗ[B] (Fin (Module.finrank B M) → B)),
      d ≠ 0 ∧ (∀ v, ψ (φ v) = d • v) ∧ ∀ m, φ (ψ m) = d • m := by
  classical
  obtain ⟨k, ψ₀, hψ₀⟩ := Module.Finite.exists_fin' B M
  let v : Fin k → M := fun i => ψ₀ (Pi.single i 1)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn B v
  have hch : ∀ i : Fin k, ∃ a : B, a ≠ 0 ∧ a • v i ∈ Submodule.span B (v '' s) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by
        rw [one_smul]
        exact Submodule.subset_span ⟨i, hi, rfl⟩⟩
    · exact hmax i hi
  choose a ha0 ha using hch
  let d : B := ∏ i, a i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha0 i
  let T : Submodule B M := Submodule.span B (Set.range fun i : s => v i)
  have hT : Submodule.span B (v '' s) = T := by
    rw [Set.image_eq_range]
  have hdv : ∀ i, d • v i ∈ T := by
    intro i
    obtain ⟨c, hc⟩ : a i ∣ d := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [hc, mul_comm, mul_smul, ← hT]
    exact Submodule.smul_mem _ _ (ha i)
  have hdm : ∀ m : M, d • m ∈ T := by
    intro m
    obtain ⟨w, rfl⟩ := hψ₀ m
    have h1 : w = ∑ i, w i • (Pi.single i (1 : B) : Fin k → B) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [h1, map_sum, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_comm]
    exact Submodule.smul_mem _ _ (hdv i)
  have hli : LinearIndependent B (fun i : s => v i) := hs
  let b : Module.Basis s B T := Module.Basis.span hli
  let m1 : M →ₗ[B] T := (LinearMap.lsmul B M d).codRestrict T hdm
  have hinj : Function.Injective m1 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    exact htf d m hd0 (congrArg Subtype.val hm)
  haveI : Module.Finite B T := Module.Finite.of_basis b
  have hc1 : Module.finrank B T = Fintype.card s := Module.finrank_eq_card_basis b
  have hc2 : Fintype.card s ≤ Module.finrank B M := hli.fintype_card_le_finrank
  have hc3 : Module.finrank B M ≤ Module.finrank B T :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : Fintype.card s = Module.finrank B M := by omega
  let b' : Module.Basis (Fin (Module.finrank B M)) B T := b.reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨d, T.subtype ∘ₗ b'.equivFun.symm.toLinearMap, b'.equivFun.toLinearMap ∘ₗ m1, hd0,
    fun w => ?_, fun m => ?_⟩
  · have h1 : m1 ((b'.equivFun.symm w : T) : M) = d • b'.equivFun.symm w := Subtype.ext rfl
    change b'.equivFun (m1 ((b'.equivFun.symm w : T) : M)) = d • w
    rw [h1, map_smul, LinearEquiv.apply_symm_apply]
  · change ((b'.equivFun.symm (b'.equivFun (m1 m)) : T) : M) = d • m
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Base change of such a pair. -/
theorem pair_bc {R T N : Type u} [CommRing R] [CommRing T] [Algebra R T] [AddCommGroup N]
    [Module R N] {n : ℕ} (φ : (Fin n → R) →ₗ[R] N) (ψ : N →ₗ[R] (Fin n → R)) (c : R)
    (h1 : ∀ v, ψ (φ v) = c • v) (h2 : ∀ m, φ (ψ m) = c • m) :
    ∃ (φ' : (Fin n → T) →ₗ[T] T ⊗[R] N) (ψ' : T ⊗[R] N →ₗ[T] (Fin n → T)),
      (∀ v, ψ' (φ' v) = algebraMap R T c • v) ∧ ∀ m, φ' (ψ' m) = algebraMap R T c • m := by
  classical
  let P := TensorProduct.piScalarRight R T T (Fin n)
  have k1 : ∀ x : T ⊗[R] (Fin n → R),
      ψ.baseChange T (φ.baseChange T x) = algebraMap R T c • x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | tmul t w =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h1, tmul_smul]
      exact (algebraMap_smul T c (t ⊗ₜ[R] w)).symm
  have k2 : ∀ x : T ⊗[R] N, φ.baseChange T (ψ.baseChange T x) = algebraMap R T c • x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, smul_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | tmul t m =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h2, tmul_smul]
      exact (algebraMap_smul T c (t ⊗ₜ[R] m)).symm
  refine ⟨φ.baseChange T ∘ₗ P.symm.toLinearMap, P.toLinearMap ∘ₗ ψ.baseChange T,
    fun w => ?_, fun m => ?_⟩
  · change P (ψ.baseChange T (φ.baseChange T (P.symm w))) = _
    rw [k1, map_smul, LinearEquiv.apply_symm_apply]
  · change φ.baseChange T (P.symm (P (ψ.baseChange T m))) = _
    rw [LinearEquiv.symm_apply_apply, k2]

/-- A pair whose composites are multiplication by a unit gives an isomorphism. -/
theorem equiv_of_unit {T N : Type u} [CommRing T] [AddCommGroup N] [Module T N] {n : ℕ}
    (φ : (Fin n → T) →ₗ[T] N) (ψ : N →ₗ[T] (Fin n → T)) (c : T) (hc : IsUnit c)
    (h1 : ∀ v, ψ (φ v) = c • v) (h2 : ∀ m, φ (ψ m) = c • m) :
    Nonempty (N ≃ₗ[T] (Fin n → T)) := by
  refine ⟨LinearEquiv.ofLinear (((hc.unit⁻¹ : Tˣ) : T) • ψ) φ ?_ ?_⟩
  · refine LinearMap.ext fun w => ?_
    change ((hc.unit⁻¹ : Tˣ) : T) • ψ (φ w) = w
    rw [h1, smul_smul, hc.val_inv_mul, one_smul]
  · refine LinearMap.ext fun m => ?_
    change φ (((hc.unit⁻¹ : Tˣ) : T) • ψ m) = m
    rw [map_smul, h2, smul_smul, hc.val_inv_mul, one_smul]

open OMA.S_mo_265504 in
/-- The algebraic statement on one chart. -/
theorem chart_alg {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.FiniteType A B] {M : Type} [AddCommGroup M] [Module B M] [Module.Finite B M]
    [Module.IsTorsionFree B M] (r : ℕ) (hr : Module.finrank B M = r) :
    ∃ a : A, a ≠ 0 ∧ ∀ (κ : Type) [Field κ] [Algebra A κ], algebraMap A κ a ≠ 0 →
      Module.IsTorsionFree (B ⊗[A] κ) ((B ⊗[A] κ) ⊗[B] M) ∧
        HasRank (B ⊗[A] κ) ((B ⊗[A] κ) ⊗[B] M) r := by
  subst hr
  have htf : ∀ (b : B) (m : M), b ≠ 0 → b • m = 0 → m = 0 := fun b m hb hm =>
    (IsSMulRegular.of_ne_zero (M := M) hb) (hm.trans (smul_zero b).symm)
  obtain ⟨d, φ, ψ, hd0, h1, h2⟩ := exists_pair htf
  obtain ⟨a, ha0, ha⟩ := generic_fibre (A := A) htf d hd0
  refine ⟨a, ha0, fun κ _ _ hκ => ?_⟩
  obtain ⟨⟨ι, hι, e, he⟩, hdreg⟩ := ha κ hκ
  constructor
  · constructor
    intro c hc m₁ m₂ h
    apply he
    have h' : e (c • m₁) = e (c • m₂) := congrArg e h
    rw [map_smul, map_smul] at h'
    funext i
    exact hc.1 (congrFun h' i)
  · obtain ⟨φ', ψ', k1, k2⟩ := pair_bc (T := B ⊗[A] κ) φ ψ d h1 h2
    obtain ⟨φ'', ψ'', k1', k2'⟩ := pair_bc (T := FractionRing (B ⊗[A] κ)) φ' ψ' _ k1 k2
    exact equiv_of_unit φ'' ψ'' _
      (IsLocalization.map_units (FractionRing (B ⊗[A] κ))
        (⟨_, hdreg⟩ : nonZeroDivisors (B ⊗[A] κ))) k1' k2'

end Rank

/-! ### Schemes -/

section Schemes

open AlgebraicGeometry CategoryTheory TopologicalSpace OMA.S_mo_265504

/-- One affine chart of `X` over one affine chart of `Y`. -/
theorem chart {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [LocallyOfFiniteType f] (F : X.Modules) (r : ℕ)
    (hF : ∀ V : X.Opens, IsAffineOpen V → Nonempty V →
      Module.Finite Γ(X, V) Γ(F, V) ∧ Module.IsTorsionFree Γ(X, V) Γ(F, V) ∧
        Module.finrank Γ(X, V) Γ(F, V) = r)
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] {V : X.Opens} (hV : IsAffineOpen V)
    [Nonempty V] (e : V ≤ f ⁻¹ᵁ U) :
    ∃ a : Γ(Y, U), a ≠ 0 ∧ ∀ (y : Y) (hy : y ∈ U), y ∈ Y.basicOpen a → GoodChart f F r e y hy := by
  obtain ⟨h1, h2, h3⟩ := hF V hV inferInstance
  haveI := h1
  haveI := h2
  letI : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V e).hom.toAlgebra
  haveI : Algebra.FiniteType Γ(Y, U) Γ(X, V) := f.finiteType_appLE hU hV e
  obtain ⟨a, ha0, ha⟩ := chart_alg (A := Γ(Y, U)) (B := Γ(X, V)) (M := Γ(F, V)) r h3
  refine ⟨a, ha0, fun y hy hya => ?_⟩
  letI : Algebra Γ(Y, U) (Y.residueField y) := (Y.evaluation U y hy).hom.toAlgebra
  exact ha (Y.residueField y) ((Y.evaluation_ne_zero_iff_mem_basicOpen y hy a).2 hya)

theorem solve : ∀ (X Y : Scheme.{0}) [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
      [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules) [F.IsQuasicoherent]
      (r : ℕ), (∀ V : X.Opens, IsAffineOpen V → Nonempty V →
        Module.Finite Γ(X, V) Γ(F, V) ∧ Module.IsTorsionFree Γ(X, V) Γ(F, V) ∧
        Module.finrank Γ(X, V) Γ(F, V) = r) →
      ∃ W : Y.Opens, W ≠ ⊥ ∧ ∀ y ∈ W, GoodFiber f F r y := by
  intro X Y _ _ f _ _ F _ r hF
  classical
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V, hV, hy₀, -⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y₀ ∈ (⊤ : Y.Opens) from trivial)
  haveI : Nonempty V := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨I, hI, hcov⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.1
    (f.isCompact_preimage hV.isCompact)
  have hle : ∀ i ∈ I, (i : X.Opens) ≤ f ⁻¹ᵁ V := by
    intro i hi
    rw [hcov]
    exact le_iSup₂_of_le i hi le_rfl
  have hch : ∀ i : X.affineOpens, ∃ a : Γ(Y, V), a ≠ 0 ∧ ∀ hi : i ∈ I, ∀ (y : Y) (hy : y ∈ V),
      y ∈ Y.basicOpen a → Nonempty (i : X.Opens) → GoodChart f F r (hle i hi) y hy := by
    intro i
    by_cases hi : i ∈ I
    · by_cases hne : Nonempty (i : X.Opens)
      · haveI := hne
        obtain ⟨a, ha0, ha⟩ := chart f F r hF hV i.2 (hle i hi)
        exact ⟨a, ha0, fun _ y hy hya _ => ha y hy hya⟩
      · exact ⟨1, one_ne_zero, fun _ _ _ _ h => absurd h hne⟩
    · exact ⟨1, one_ne_zero, fun h => absurd h hi⟩
  choose a ha0 ha using hch
  let d : Γ(Y, V) := ∏ i ∈ hI.toFinset, a i
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha0 i
  have hbasic : ∀ i ∈ I, Y.basicOpen d ≤ Y.basicOpen (a i) := by
    intro i hi
    obtain ⟨t, ht⟩ : a i ∣ d := Finset.dvd_prod_of_mem a (hI.mem_toFinset.2 hi)
    rw [ht, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨Y.basicOpen d, ?_, ?_⟩
  · intro h0
    apply hd0
    rw [← basicOpen_eq_bot_iff]
    exact h0
  intro y hy
  have hyV : y ∈ V := Y.basicOpen_le d hy
  refine ⟨V, hV, hyV, fun x hx => ?_⟩
  have h3 : x ∈ f ⁻¹ᵁ V := by
    change f x ∈ V
    rw [hx]
    exact hyV
  rw [hcov, Opens.mem_iSup] at h3
  obtain ⟨i, hi⟩ := h3
  rw [Opens.mem_iSup] at hi
  obtain ⟨hiI, hi⟩ := hi
  exact ⟨(i : X.Opens), i.2, hi, hle i hiI, ha i hiI y hyV (hbasic i hiI hy) ⟨⟨x, hi⟩⟩⟩

end Schemes

end OMA.mo_265504_proof

theorem OMA.solution : type_of% @OMA.S_mo_265504.main := OMA.mo_265504_proof.solve
