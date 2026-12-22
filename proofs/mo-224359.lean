import OMAStatements.S_mo_224359

namespace OMA.D263M224359
open OMA.S_mo_224359 MvPolynomial Equiv

/-! Own proof (lane D263). Part 1 via an explicit block decomposition of the wreath product;
part 2 by reindexing; the `S₄` statements by reducing every class function to its value on
the key `(#fix σ, #fix σ²)` (checked by kernel computation over the 24 permutations), then
expanding the symmetric polynomials and comparing with `ring`. -/

section Wreath
variable {m n : ℕ}

def blockPerm (p : (Fin n → Perm (Fin m)) × Perm (Fin n)) : Perm (Fin n × Fin m) where
  toFun x := (p.2 x.1, p.1 x.1 x.2)
  invFun y := (p.2.symm y.1, (p.1 (p.2.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

def blockW (p : (Fin n → Perm (Fin m)) × Perm (Fin n)) : wreathSubgroup m n :=
  ⟨blockPerm p, fun _ _ _ => rfl⟩

theorem blockW_bij (hm : 1 ≤ m) : Function.Bijective (blockW (m := m) (n := n)) := by
  constructor
  · intro p q h
    have h' : ∀ x, blockPerm p x = blockPerm q x := fun x => by
      rw [show blockPerm p = blockPerm q from congrArg Subtype.val h]
    have h2 : p.2 = q.2 := Equiv.ext fun i => congrArg Prod.fst (h' (i, ⟨0, hm⟩))
    have h1 : p.1 = q.1 := funext fun i => Equiv.ext fun j => congrArg Prod.snd (h' (i, j))
    exact Prod.ext h1 h2
  · rintro ⟨σ, hσ⟩
    have hσ' : ∀ i j₁ j₂, (σ (i, j₁)).1 = (σ (i, j₂)).1 := hσ
    have hinv : ∀ i j₁ j₂, (σ⁻¹ (i, j₁)).1 = (σ⁻¹ (i, j₂)).1 := (wreathSubgroup m n).inv_mem hσ
    have tinj : Function.Injective (fun i => (σ (i, (⟨0, hm⟩ : Fin m))).1) := by
      intro i i' h
      dsimp only at h
      have e := hinv (σ (i, ⟨0, hm⟩)).1 (σ (i, ⟨0, hm⟩)).2 (σ (i', ⟨0, hm⟩)).2
      rw [Prod.mk.eta, show ((σ (i, ⟨0, hm⟩)).1, (σ (i', ⟨0, hm⟩)).2) = σ (i', ⟨0, hm⟩) from
        Prod.ext h rfl] at e
      simpa using e
    have rinj : ∀ i, Function.Injective (fun j => (σ (i, j)).2) := by
      intro i j j' h
      dsimp only at h
      have : σ (i, j) = σ (i, j') := Prod.ext (hσ' i j j') h
      exact congrArg Prod.snd (σ.injective this)
    refine ⟨(fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (rinj i)),
      Equiv.ofBijective _ (Finite.injective_iff_bijective.mp tinj)), ?_⟩
    apply Subtype.ext
    refine Equiv.ext fun x => Prod.ext ?_ ?_
    · show (σ (x.1, ⟨0, hm⟩)).1 = (σ x).1
      exact hσ' x.1 ⟨0, hm⟩ x.2
    · show (σ (x.1, x.2)).2 = (σ x).2
      rfl

end Wreath

open Classical in
theorem part1 : ∀ (m n : ℕ), 1 ≤ m →
    Fintype.card (wreathSubgroup m n) = (Nat.factorial m) ^ n * Nat.factorial n := by
  intro m n hm
  rw [← Fintype.card_of_bijective (blockW_bij (m := m) (n := n) hm)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]

open Classical in
theorem part2 : ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : G → ℚ),
    (∀ x g : G, indChar H ψ (x * g * x⁻¹) = indChar H ψ g) ∧
    (∀ χ : G → ℚ, (∀ x g : G, χ (x * g * x⁻¹) = χ g) →
      charInner G (indChar H ψ) χ =
        ((Fintype.card H : ℚ)⁻¹) * ∑ h : H, ψ h * χ (h : G)⁻¹) := by
  intro G _ _ H ψ
  constructor
  · intro x g
    unfold indChar
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ (fun y => ?_)
    have e1 : (x⁻¹ * y)⁻¹ * g * (x⁻¹ * y) = y⁻¹ * (x * g * x⁻¹) * y := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    simp only [Equiv.coe_mulLeft, e1]
  · intro χ hχ
    have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have key : ∀ x : G, ∑ g : G, (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹ =
        ∑ h : H, ψ h * χ (h : G)⁻¹ := by
      intro x
      rw [← Finset.sum_subtype (p := (· ∈ H)) (Finset.univ.filter (· ∈ H)) (fun y => by simp)
        (fun h => ψ h * χ h⁻¹), Finset.sum_filter]
      let e : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun h => x * h * x⁻¹,
        fun g => by simp [mul_assoc], fun h => by simp [mul_assoc]⟩
      refine Fintype.sum_equiv e _ _ (fun g => ?_)
      have hc : χ (x⁻¹ * g * x)⁻¹ = χ g⁻¹ := by
        have h0 := hχ x⁻¹ g⁻¹
        rw [inv_inv] at h0
        rw [← h0]
        congr 1
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      show _ = if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) * χ (x⁻¹ * g * x)⁻¹ else 0
      split_ifs with hm
      · rw [hc]
      · rw [zero_mul]
    have step : ∑ g : G, ((Fintype.card H : ℚ)⁻¹ *
        ∑ x : G, (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0)) * χ g⁻¹ =
        (Fintype.card G : ℚ) * ((Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : G)⁻¹) := by
      calc ∑ g : G, ((Fintype.card H : ℚ)⁻¹ *
            ∑ x : G, (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0)) * χ g⁻¹
          = ∑ g : G, ∑ x : G, (Fintype.card H : ℚ)⁻¹ *
              ((if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_assoc]
        _ = ∑ x : G, ∑ g : G, (Fintype.card H : ℚ)⁻¹ *
              ((if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0) * χ g⁻¹) := Finset.sum_comm
        _ = ∑ _x : G, (Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : G)⁻¹ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, key x]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc charInner G (indChar H ψ) χ
        = (Fintype.card G : ℚ)⁻¹ * ∑ g : G, indChar H ψ g * χ g⁻¹ := rfl
      _ = (Fintype.card G : ℚ)⁻¹ * ∑ g : G, ((Fintype.card H : ℚ)⁻¹ *
            ∑ x : G, (if x⁻¹ * g * x ∈ H then ψ (x⁻¹ * g * x) else 0)) * χ g⁻¹ := rfl
      _ = (Fintype.card G : ℚ)⁻¹ * ((Fintype.card G : ℚ) *
            ((Fintype.card H : ℚ)⁻¹ * ∑ h : H, ψ h * χ (h : G)⁻¹)) := by rw [step]
      _ = _ := inv_mul_cancel_left₀ hG _

open Classical in
theorem part3 : ∀ (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
    (χ₁ χ₂ : Equiv.Perm α → ℚ) (c : ℚ),
    frobeniusChar k (fun σ => χ₁ σ + χ₂ σ) = frobeniusChar k χ₁ + frobeniusChar k χ₂ ∧
    frobeniusChar k (fun σ => c * χ₁ σ) = c • frobeniusChar k χ₁ := by
  intro α _ _ k χ₁ χ₂ c
  constructor
  · unfold frobeniusChar
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_add, add_mul]
  · unfold frobeniusChar
    rw [smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, mul_assoc, MvPolynomial.C_mul']

theorem frob_sum {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) {ι : Type} (s : Finset ι)
    (a : ι → ℚ) (g : ι → Perm α → ℚ) :
    frobeniusChar k (fun σ => ∑ i ∈ s, a i * g i σ) = ∑ i ∈ s, a i • frobeniusChar k (g i) := by
  unfold frobeniusChar
  have hL : ∀ σ : Perm α, C (∑ i ∈ s, a i * g i σ) * psumPart (Fin k) ℚ σ.partition =
      ∑ i ∈ s, a i • (C (g i σ) * psumPart (Fin k) ℚ σ.partition) := by
    intro σ
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc, MvPolynomial.C_mul']
  have hR : ∀ i ∈ s, a i • ((Nat.factorial (Fintype.card α) : ℚ)⁻¹ •
      ∑ σ : Perm α, C (g i σ) * psumPart (Fin k) ℚ σ.partition) =
      (Nat.factorial (Fintype.card α) : ℚ)⁻¹ •
        ∑ σ : Perm α, a i • (C (g i σ) * psumPart (Fin k) ℚ σ.partition) := by
    intro i _
    rw [smul_comm (a i) ((Nat.factorial (Fintype.card α) : ℚ)⁻¹)
      (∑ σ : Perm α, C (g i σ) * psumPart (Fin k) ℚ σ.partition)]
    congr 1
    exact Finset.smul_sum
  rw [Finset.sum_congr rfl hR, ← Finset.smul_sum, Finset.sum_congr rfl (fun σ _ => hL σ)]
  congr 1
  exact Finset.sum_comm

/-! ### `S₄` -/

abbrev P4 := Perm (Fin 2 × Fin 2)

def fpN (σ : P4) : ℕ := (Finset.univ.filter fun x => σ x = x).card

def key (σ : P4) : ℕ × ℕ := (fpN σ, fpN (σ * σ))

def partsOf (b : ℕ × ℕ) : Multiset ℕ :=
  if b.1 = 4 then {1, 1, 1, 1} else if b.1 = 2 then {2, 1, 1} else if b.1 = 1 then {3, 1}
  else if b.2 = 4 then {2, 2} else {4}

/-- class-wise table: identity, transposition, 3-cycle, double transposition, 4-cycle -/
def tab (a b c d e : ℚ) (k : ℕ × ℕ) : ℚ :=
  if k.1 = 4 then a else if k.1 = 2 then b else if k.1 = 1 then c else if k.2 = 4 then d else e

def chv : Partition4 → ℕ × ℕ → ℚ
  | .p4 => tab 1 1 1 1 1
  | .p31 => tab 3 1 0 (-1) (-1)
  | .p22 => tab 2 0 (-1) 2 0
  | .p211 => tab 3 (-1) 0 (-1) 1
  | .p1111 => tab 1 (-1) 1 1 (-1)

def indv : ℕ × ℕ → ℚ := tab 3 1 0 3 1

def zc : ℕ × ℕ → ℚ := tab 24 4 3 8 4

theorem parts_spec : ∀ σ : P4, σ.partition.parts = partsOf (key σ) := by decide +kernel

theorem chv_spec : ∀ (ν : Partition4) (σ : P4), irredChar4 ν σ = chv ν (key σ) := by
  decide +kernel

theorem mult_spec : (Finset.univ : Finset P4).val.map key =
    {((4 : ℕ), (4 : ℕ))} + Multiset.replicate 6 (2, 4) + Multiset.replicate 8 (1, 1) +
      Multiset.replicate 3 (0, 4) + Multiset.replicate 6 (0, 0) := by decide +kernel

theorem conj_spec0 : ∀ σ τ : P4, key σ = key τ → ∃ x : P4, ∀ p, σ p = (x * τ * x⁻¹) p := by
  decide +kernel

theorem conj_spec (σ τ : P4) (h : key σ = key τ) : ∃ x : P4, σ = x * τ * x⁻¹ := by
  obtain ⟨x, hx⟩ := conj_spec0 σ τ h
  exact ⟨x, Equiv.ext hx⟩

theorem table_spec : ∀ σ τ : P4,
    ∑ ν : Partition4, chv ν (key τ⁻¹) * chv ν (key σ) =
      if key τ = key σ then zc (key σ) else 0 := by decide +kernel

theorem count_spec : ∀ σ : P4,
    ((Finset.univ.filter fun τ : P4 => key τ = key σ).card : ℚ) * zc (key σ) = 24 := by
  decide +kernel

theorem cardP4 : (Fintype.card P4 : ℚ) = 24 := by decide +kernel

noncomputable def phiT (c : ℕ × ℕ → ℚ) (b : ℕ × ℕ) : MvPolynomial (Fin 4) ℚ :=
  C (c b) * ((partsOf b).map (psum (Fin 4) ℚ)).prod

theorem frob_key (χ : P4 → ℚ) (c : ℕ × ℕ → ℚ) (h : ∀ σ, χ σ = c (key σ)) :
    frobeniusChar 4 χ = (24 : ℚ)⁻¹ • (phiT c (4, 4) + 6 • phiT c (2, 4) + 8 • phiT c (1, 1) +
      3 • phiT c (0, 4) + 6 • phiT c (0, 0)) := by
  have hfac : ((Nat.factorial (Fintype.card (Fin 2 × Fin 2)) : ℕ) : ℚ) = 24 := by
    rw [show Fintype.card (Fin 2 × Fin 2) = 4 by decide]
    norm_num [Nat.factorial]
  unfold frobeniusChar
  rw [hfac]
  congr 1
  have h2 : ∀ σ : P4, C (χ σ) * psumPart (Fin 4) ℚ σ.partition = phiT c (key σ) := by
    intro σ
    rw [h σ, psumPart, parts_spec σ]
    rfl
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_eq_multiset_sum,
    show (fun σ => phiT c (key σ)) = phiT c ∘ key from rfl, ← Multiset.map_map, mult_spec]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_replicate, Multiset.sum_replicate]

theorem hsymm_exp2 : hsymm (Fin 4) ℚ 2 =
    (({{0, 0}, {0, 1}, {0, 2}, {0, 3}, {1, 1}, {1, 2}, {1, 3}, {2, 2}, {2, 3}, {3, 3}} : Multiset (Multiset (Fin 4))).map fun m => (m.map X).prod).sum := by
  have hU : (Finset.univ : Finset (Sym (Fin 4) 2)).val.map Subtype.val =
      ({{0, 0}, {0, 1}, {0, 2}, {0, 3}, {1, 1}, {1, 2}, {1, 3}, {2, 2}, {2, 3}, {3, 3}} : Multiset (Multiset (Fin 4))) := by decide +kernel
  rw [hsymm, Finset.sum_eq_multiset_sum, ← hU]
  exact congrArg Multiset.sum (Multiset.map_map
    (fun m : Multiset (Fin 4) => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
    Subtype.val _).symm

theorem hsymm_exp3 : hsymm (Fin 4) ℚ 3 =
    (({{0, 0, 0}, {0, 0, 1}, {0, 0, 2}, {0, 0, 3}, {0, 1, 1}, {0, 1, 2}, {0, 1, 3}, {0, 2, 2}, {0, 2, 3}, {0, 3, 3}, {1, 1, 1}, {1, 1, 2}, {1, 1, 3}, {1, 2, 2}, {1, 2, 3}, {1, 3, 3}, {2, 2, 2}, {2, 2, 3}, {2, 3, 3}, {3, 3, 3}} : Multiset (Multiset (Fin 4))).map fun m => (m.map X).prod).sum := by
  have hU : (Finset.univ : Finset (Sym (Fin 4) 3)).val.map Subtype.val =
      ({{0, 0, 0}, {0, 0, 1}, {0, 0, 2}, {0, 0, 3}, {0, 1, 1}, {0, 1, 2}, {0, 1, 3}, {0, 2, 2}, {0, 2, 3}, {0, 3, 3}, {1, 1, 1}, {1, 1, 2}, {1, 1, 3}, {1, 2, 2}, {1, 2, 3}, {1, 3, 3}, {2, 2, 2}, {2, 2, 3}, {2, 3, 3}, {3, 3, 3}} : Multiset (Multiset (Fin 4))) := by decide +kernel
  rw [hsymm, Finset.sum_eq_multiset_sum, ← hU]
  exact congrArg Multiset.sum (Multiset.map_map
    (fun m : Multiset (Fin 4) => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
    Subtype.val _).symm

theorem hsymm_exp4 : hsymm (Fin 4) ℚ 4 =
    (({{0, 0, 0, 0}, {0, 0, 0, 1}, {0, 0, 0, 2}, {0, 0, 0, 3}, {0, 0, 1, 1}, {0, 0, 1, 2}, {0, 0, 1, 3}, {0, 0, 2, 2}, {0, 0, 2, 3}, {0, 0, 3, 3}, {0, 1, 1, 1}, {0, 1, 1, 2}, {0, 1, 1, 3}, {0, 1, 2, 2}, {0, 1, 2, 3}, {0, 1, 3, 3}, {0, 2, 2, 2}, {0, 2, 2, 3}, {0, 2, 3, 3}, {0, 3, 3, 3}, {1, 1, 1, 1}, {1, 1, 1, 2}, {1, 1, 1, 3}, {1, 1, 2, 2}, {1, 1, 2, 3}, {1, 1, 3, 3}, {1, 2, 2, 2}, {1, 2, 2, 3}, {1, 2, 3, 3}, {1, 3, 3, 3}, {2, 2, 2, 2}, {2, 2, 2, 3}, {2, 2, 3, 3}, {2, 3, 3, 3}, {3, 3, 3, 3}} : Multiset (Multiset (Fin 4))).map fun m => (m.map X).prod).sum := by
  have hU : (Finset.univ : Finset (Sym (Fin 4) 4)).val.map Subtype.val =
      ({{0, 0, 0, 0}, {0, 0, 0, 1}, {0, 0, 0, 2}, {0, 0, 0, 3}, {0, 0, 1, 1}, {0, 0, 1, 2}, {0, 0, 1, 3}, {0, 0, 2, 2}, {0, 0, 2, 3}, {0, 0, 3, 3}, {0, 1, 1, 1}, {0, 1, 1, 2}, {0, 1, 1, 3}, {0, 1, 2, 2}, {0, 1, 2, 3}, {0, 1, 3, 3}, {0, 2, 2, 2}, {0, 2, 2, 3}, {0, 2, 3, 3}, {0, 3, 3, 3}, {1, 1, 1, 1}, {1, 1, 1, 2}, {1, 1, 1, 3}, {1, 1, 2, 2}, {1, 1, 2, 3}, {1, 1, 3, 3}, {1, 2, 2, 2}, {1, 2, 2, 3}, {1, 2, 3, 3}, {1, 3, 3, 3}, {2, 2, 2, 2}, {2, 2, 2, 3}, {2, 2, 3, 3}, {2, 3, 3, 3}, {3, 3, 3, 3}} : Multiset (Multiset (Fin 4))) := by decide +kernel
  rw [hsymm, Finset.sum_eq_multiset_sum, ← hU]
  exact congrArg Multiset.sum (Multiset.map_map
    (fun m : Multiset (Fin 4) => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
    Subtype.val _).symm

theorem esymm_exp4 : esymm (Fin 4) ℚ 4 = X 0 * X 1 * X 2 * X 3 := by
  have hp : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by
    decide +kernel
  rw [esymm, hp, Finset.sum_singleton, Fin.prod_univ_four]

theorem mapmap {α β γ : Type*} (F : β → γ) (h : α → β) (A : α → γ) (hA : ∀ a, A a = F (h a))
    (s : Multiset α) : s.map A = (s.map h).map F := by
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => hA a

theorem pleth_exp : plethysmH2H2 =
    (({{{0, 0}, {0, 0}}, {{0, 0}, {0, 1}}, {{0, 0}, {0, 2}}, {{0, 0}, {0, 3}}, {{0, 0}, {1, 1}}, {{0, 0}, {1, 2}}, {{0, 0}, {1, 3}}, {{0, 0}, {2, 2}}, {{0, 0}, {2, 3}}, {{0, 0}, {3, 3}}, {{0, 1}, {0, 1}}, {{0, 1}, {0, 2}}, {{0, 1}, {0, 3}}, {{0, 1}, {1, 1}}, {{0, 1}, {1, 2}}, {{0, 1}, {1, 3}}, {{0, 1}, {2, 2}}, {{0, 1}, {2, 3}}, {{0, 1}, {3, 3}}, {{0, 2}, {0, 2}}, {{0, 2}, {0, 3}}, {{0, 2}, {1, 1}}, {{0, 2}, {1, 2}}, {{0, 2}, {1, 3}}, {{0, 2}, {2, 2}}, {{0, 2}, {2, 3}}, {{0, 2}, {3, 3}}, {{0, 3}, {0, 3}}, {{0, 3}, {1, 1}}, {{0, 3}, {1, 2}}, {{0, 3}, {1, 3}}, {{0, 3}, {2, 2}}, {{0, 3}, {2, 3}}, {{0, 3}, {3, 3}}, {{1, 1}, {1, 1}}, {{1, 1}, {1, 2}}, {{1, 1}, {1, 3}}, {{1, 1}, {2, 2}}, {{1, 1}, {2, 3}}, {{1, 1}, {3, 3}}, {{1, 2}, {1, 2}}, {{1, 2}, {1, 3}}, {{1, 2}, {2, 2}}, {{1, 2}, {2, 3}}, {{1, 2}, {3, 3}}, {{1, 3}, {1, 3}}, {{1, 3}, {2, 2}}, {{1, 3}, {2, 3}}, {{1, 3}, {3, 3}}, {{2, 2}, {2, 2}}, {{2, 2}, {2, 3}}, {{2, 2}, {3, 3}}, {{2, 3}, {2, 3}}, {{2, 3}, {3, 3}}, {{3, 3}, {3, 3}}} : Multiset (Multiset (Multiset (Fin 4)))).map
      fun M => (M.map fun m => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod).prod).sum := by
  have hU : (Finset.univ : Finset (Sym (Sym (Fin 4) 2) 2)).val.map
      (fun t => t.1.map Subtype.val) =
      ({{{0, 0}, {0, 0}}, {{0, 0}, {0, 1}}, {{0, 0}, {0, 2}}, {{0, 0}, {0, 3}}, {{0, 0}, {1, 1}}, {{0, 0}, {1, 2}}, {{0, 0}, {1, 3}}, {{0, 0}, {2, 2}}, {{0, 0}, {2, 3}}, {{0, 0}, {3, 3}}, {{0, 1}, {0, 1}}, {{0, 1}, {0, 2}}, {{0, 1}, {0, 3}}, {{0, 1}, {1, 1}}, {{0, 1}, {1, 2}}, {{0, 1}, {1, 3}}, {{0, 1}, {2, 2}}, {{0, 1}, {2, 3}}, {{0, 1}, {3, 3}}, {{0, 2}, {0, 2}}, {{0, 2}, {0, 3}}, {{0, 2}, {1, 1}}, {{0, 2}, {1, 2}}, {{0, 2}, {1, 3}}, {{0, 2}, {2, 2}}, {{0, 2}, {2, 3}}, {{0, 2}, {3, 3}}, {{0, 3}, {0, 3}}, {{0, 3}, {1, 1}}, {{0, 3}, {1, 2}}, {{0, 3}, {1, 3}}, {{0, 3}, {2, 2}}, {{0, 3}, {2, 3}}, {{0, 3}, {3, 3}}, {{1, 1}, {1, 1}}, {{1, 1}, {1, 2}}, {{1, 1}, {1, 3}}, {{1, 1}, {2, 2}}, {{1, 1}, {2, 3}}, {{1, 1}, {3, 3}}, {{1, 2}, {1, 2}}, {{1, 2}, {1, 3}}, {{1, 2}, {2, 2}}, {{1, 2}, {2, 3}}, {{1, 2}, {3, 3}}, {{1, 3}, {1, 3}}, {{1, 3}, {2, 2}}, {{1, 3}, {2, 3}}, {{1, 3}, {3, 3}}, {{2, 2}, {2, 2}}, {{2, 2}, {2, 3}}, {{2, 2}, {3, 3}}, {{2, 3}, {2, 3}}, {{2, 3}, {3, 3}}, {{3, 3}, {3, 3}}} : Multiset (Multiset (Multiset (Fin 4)))) := by decide +kernel
  have ht : ∀ t : Sym (Sym (Fin 4) 2) 2,
      aeval (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
        ((t.1.map (X : Sym (Fin 4) 2 → MvPolynomial (Sym (Fin 4) 2) ℚ)).prod) =
      ((t.1.map Subtype.val).map
        fun m => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod).prod := by
    intro t
    have e1 : (t.1.map (X : Sym (Fin 4) 2 → MvPolynomial (Sym (Fin 4) 2) ℚ)).map
        (aeval (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)) =
        t.1.map (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod) :=
      (mapmap _ _ _ (fun s => (aeval_X _ s).symm) t.1).symm
    have e2 : (t.1.map Subtype.val).map
        (fun m : Multiset (Fin 4) => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod) =
        t.1.map (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod) :=
      (mapmap (fun m : Multiset (Fin 4) => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
        (fun s : Sym (Fin 4) 2 => s.1)
        (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
        (fun s => rfl) t.1).symm
    rw [map_multiset_prod, e1, e2]
  unfold plethysmH2H2
  rw [hsymm, map_sum, Finset.sum_eq_multiset_sum, ← hU]
  exact congrArg Multiset.sum (mapmap
    (fun M : Multiset (Multiset (Fin 4)) =>
      (M.map fun m => (m.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod).prod)
    (fun t : Sym (Sym (Fin 4) 2) 2 => t.1.map Subtype.val)
    (fun t : Sym (Sym (Fin 4) 2) 2 =>
      aeval (fun s : Sym (Fin 4) 2 => (s.1.map (X : Fin 4 → MvPolynomial (Fin 4) ℚ)).prod)
        ((t.1.map (X : Sym (Fin 4) 2 → MvPolynomial (Sym (Fin 4) 2) ℚ)).prod))
    ht (Finset.univ : Finset (Sym (Sym (Fin 4) 2) 2)).val)

theorem tab44 (a b c d e : ℚ) : tab a b c d e (4, 4) = a := rfl
theorem tab24 (a b c d e : ℚ) : tab a b c d e (2, 4) = b := rfl
theorem tab11 (a b c d e : ℚ) : tab a b c d e (1, 1) = c := rfl
theorem tab04 (a b c d e : ℚ) : tab a b c d e (0, 4) = d := rfl
theorem tab00 (a b c d e : ℚ) : tab a b c d e (0, 0) = e := rfl

theorem parts44 : partsOf (4, 4) = {1, 1, 1, 1} := rfl
theorem parts24 : partsOf (2, 4) = {2, 1, 1} := rfl
theorem parts11 : partsOf (1, 1) = {3, 1} := rfl
theorem parts04 : partsOf (0, 4) = {2, 2} := rfl
theorem parts00 : partsOf (0, 0) = {4} := rfl

theorem psum_e (k : ℕ) : psum (Fin 4) ℚ k = X 0 ^ k + X 1 ^ k + X 2 ^ k + X 3 ^ k := by
  rw [psum, Fin.sum_univ_four]

theorem C0 : (C (0 : ℚ) : MvPolynomial (Fin 4) ℚ) = 0 := map_zero C
theorem C1 : (C (1 : ℚ) : MvPolynomial (Fin 4) ℚ) = 1 := map_one C
theorem C2 : (C (2 : ℚ) : MvPolynomial (Fin 4) ℚ) = 2 := map_ofNat C 2
theorem C3 : (C (3 : ℚ) : MvPolynomial (Fin 4) ℚ) = 3 := map_ofNat C 3
theorem C24 : (C (24 : ℚ) : MvPolynomial (Fin 4) ℚ) = 24 := map_ofNat C 24
theorem Cm1 : (C (-1 : ℚ) : MvPolynomial (Fin 4) ℚ) = -1 := by rw [map_neg, map_one]

theorem frob_poly (c : ℕ × ℕ → ℚ) (χ : P4 → ℚ) (h : ∀ σ, χ σ = c (key σ))
    (T : MvPolynomial (Fin 4) ℚ)
    (hT : phiT c (4, 4) + 6 • phiT c (2, 4) + 8 • phiT c (1, 1) + 3 • phiT c (0, 4) +
      6 • phiT c (0, 0) = C 24 * T) : frobeniusChar 4 χ = T := by
  rw [frob_key χ c h, inv_smul_eq_iff₀ (by norm_num : (24 : ℚ) ≠ 0),
    MvPolynomial.smul_eq_C_mul]
  exact hT

theorem part4 : ∀ ν₁ ν₂ : Partition4,
    charInner (Equiv.Perm (Fin 2 × Fin 2)) (irredChar4 ν₁) (irredChar4 ν₂) =
      if ν₁ = ν₂ then 1 else 0 := by decide +kernel

theorem part5 : ∀ ν : Partition4, frobeniusChar 4 (irredChar4 ν) = schur4 ν := by
  intro ν
  refine frob_poly (chv ν) _ (chv_spec ν) _ ?_
  cases ν <;>
  simp only [phiT, chv, tab44, tab24, tab11, tab04, tab00, parts44, parts24, parts11, parts04,
    parts00, schur4, hsymm_exp2, hsymm_exp3, hsymm_exp4, hsymm_one, esymm_exp4, psum_e,
    Fin.sum_univ_four, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.prod_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.sum_singleton, C0, C1, C2, C3, C24, Cm1] <;>
  ring

theorem part6a (f : P4 → ℚ) (hf : ∀ x g, f (x * g * x⁻¹) = f g) (σ : P4) :
    f σ = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ := by
  have h1 : ∀ τ : P4, f τ * (if key τ = key σ then zc (key σ) else 0) =
      if key τ = key σ then f σ * zc (key σ) else 0 := by
    intro τ
    split_ifs with h
    · obtain ⟨x, hx⟩ := conj_spec τ σ h
      rw [show f τ = f σ by rw [hx, hf]]
    · rw [mul_zero]
  have h2 : f σ = (24 : ℚ)⁻¹ * ∑ τ : P4, f τ *
      (if key τ = key σ then zc (key σ) else 0) := by
    rw [Finset.sum_congr rfl (fun τ _ => h1 τ), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [show ((Finset.univ.filter fun τ : P4 => key τ = key σ).card : ℚ) * (f σ * zc (key σ)) =
      f σ * (((Finset.univ.filter fun τ : P4 => key τ = key σ).card : ℚ) * zc (key σ)) by ring,
      count_spec σ]
    ring
  have h3 : ∀ τ : P4, (if key τ = key σ then zc (key σ) else 0) =
      ∑ ν : Partition4, irredChar4 ν τ⁻¹ * irredChar4 ν σ := by
    intro τ
    rw [← table_spec σ τ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [chv_spec, chv_spec]
  have h4 : ∀ ν : Partition4, charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) =
      (24 : ℚ)⁻¹ * ∑ τ : P4, f τ * irredChar4 ν τ⁻¹ := by
    intro ν
    unfold charInner
    rw [cardP4]
  rw [h2]
  simp only [h3, h4]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem part6b (f : P4 → ℚ) (a : Partition4 → ℚ)
    (hA : ∀ σ, f σ = ∑ ν : Partition4, a ν * irredChar4 ν σ) :
    frobeniusChar 4 f = ∑ ν : Partition4, a ν • schur4 ν := by
  have hf : f = fun σ => ∑ ν : Partition4, a ν * irredChar4 ν σ := funext hA
  subst hf
  rw [frob_sum 4 Finset.univ a irredChar4]
  exact Finset.sum_congr rfl fun ν _ => by rw [part5 ν]

theorem part6 : ∀ f : Equiv.Perm (Fin 2 × Fin 2) → ℚ, (∀ x g, f (x * g * x⁻¹) = f g) →
    (∀ σ, f σ = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) * irredChar4 ν σ) ∧
    frobeniusChar 4 f = ∑ ν : Partition4,
      charInner (Equiv.Perm (Fin 2 × Fin 2)) f (irredChar4 ν) • schur4 ν :=
  fun f hf => ⟨part6a f hf, part6b f _ (part6a f hf)⟩

def wdecB (σ : P4) : Bool := decide (∀ i j₁ j₂ : Fin 2, (σ (i, j₁)).1 = (σ (i, j₂)).1)

theorem memW (σ : P4) : σ ∈ wreathSubgroup 2 2 ↔ wdecB σ = true := by
  simp only [wdecB, decide_eq_true_eq]
  exact Iff.rfl

open Classical in
theorem ind_eq (g : P4) : indChar (wreathSubgroup 2 2) (fun _ => (1 : ℚ)) g =
    (8 : ℚ)⁻¹ * ((Finset.univ.filter fun x : P4 => wdecB (x⁻¹ * g * x) = true).card : ℚ) := by
  unfold indChar
  rw [part1 2 2 (by norm_num)]
  simp only [Finset.sum_boole]
  rw [Finset.filter_congr (fun x _ => memW (x⁻¹ * g * x))]
  norm_num [Nat.factorial]

theorem ind_spec : ∀ σ : P4,
    (8 : ℚ)⁻¹ * ((Finset.univ.filter fun x : P4 => wdecB (x⁻¹ * σ * x) = true).card : ℚ) =
      indv (key σ) := by decide +kernel

theorem ind_fun : indChar (wreathSubgroup 2 2) (fun _ => (1 : ℚ)) = fun σ => indv (key σ) :=
  funext fun σ => (ind_eq σ).trans (ind_spec σ)

theorem part7 :
    frobeniusChar 4 (indChar (wreathSubgroup 2 2) (fun _ => 1)) = plethysmH2H2 ∧
      (∀ ν : Partition4,
        charInner (Equiv.Perm (Fin 2 × Fin 2))
          (indChar (wreathSubgroup 2 2) (fun _ => 1)) (irredChar4 ν) =
          if ν = .p4 ∨ ν = .p22 then 1 else 0) ∧
      plethysmH2H2 = schur4 .p4 + schur4 .p22 ∧
      indChar (wreathSubgroup 2 2) (fun _ => 1) 1 = 3 := by
  have hP : plethysmH2H2 = schur4 .p4 + schur4 .p22 := by
    rw [pleth_exp]
    simp only [schur4, hsymm_exp2, hsymm_exp3, hsymm_exp4, hsymm_one, Fin.sum_univ_four,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_singleton]
    ring
  refine ⟨?_, ?_, hP, ?_⟩
  · rw [hP]
    refine frob_poly indv _ (fun σ => (ind_eq σ).trans (ind_spec σ)) _ ?_
    simp only [phiT, indv, tab44, tab24, tab11, tab04, tab00, parts44, parts24, parts11, parts04,
      parts00, schur4, hsymm_exp2, hsymm_exp3, hsymm_exp4, hsymm_one, psum_e,
      Fin.sum_univ_four, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.prod_singleton,
      Multiset.sum_singleton, C0, C1, C2, C3, C24, Cm1]
    ring
  · rw [ind_fun]
    decide +kernel
  · rw [ind_eq]
    decide +kernel

end OMA.D263M224359

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_224359.main :=
  ⟨OMA.D263M224359.part1, OMA.D263M224359.part2, OMA.D263M224359.part3,
    OMA.D263M224359.part4, OMA.D263M224359.part5, OMA.D263M224359.part6,
    OMA.D263M224359.part7⟩
