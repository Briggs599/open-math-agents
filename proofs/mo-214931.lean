import OMAStatements.S_mo_214931
import Mathlib

open OMA.S_mo_214931

namespace D214M214

section D214Aux

variable {G H : Type*} [Group G] [Group H] (α β : H →* G)

theorem d214_inl_apply (g : G) :
    hnnInl α β g = ((Monoid.Coprod.inl g : Monoid.Coprod G (Multiplicative ℤ)) : HNNExt α β) :=
  rfl

theorem d214_stable_def :
    hnnStable α β = ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) :
      Monoid.Coprod G (Multiplicative ℤ)) : HNNExt α β) :=
  rfl

theorem d214_rel (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  have hm : (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) * Monoid.Coprod.inl (α h) *
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ * (Monoid.Coprod.inl (β h))⁻¹ :
      Monoid.Coprod G (Multiplicative ℤ)) ∈ hnnRel α β :=
    Subgroup.subset_normalClosure (Set.mem_range_self h)
  have h1 := (QuotientGroup.eq_one_iff (N := hnnRel α β) _).mpr hm
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_inv] at h1
  rw [← mul_inv_eq_one, d214_inl_apply, d214_inl_apply, d214_stable_def]
  exact h1

variable {K : Type*} [Group K]

def d214_lift (f : G →* K) (t : K) (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    HNNExt α β →* K :=
  QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowersHom K t)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨h, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      zpowersHom_apply, toAdd_ofAdd, zpow_one]
    rw [ht h, mul_inv_cancel])

theorem d214_lift_inl (f : G →* K) (t : K) (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) (g : G) :
    d214_lift α β f t ht (hnnInl α β g) = f g := by
  rw [d214_inl_apply, d214_lift, QuotientGroup.lift_mk, Monoid.Coprod.lift_apply_inl]

theorem d214_lift_t (f : G →* K) (t : K) (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    d214_lift α β f t ht (hnnStable α β) = t := by
  rw [d214_stable_def, d214_lift, QuotientGroup.lift_mk, Monoid.Coprod.lift_apply_inr,
    zpowersHom_apply, toAdd_ofAdd, zpow_one]

theorem d214_ext {M : Type*} [Monoid M] {f g : HNNExt α β →* M}
    (h1 : ∀ x, f (hnnInl α β x) = g (hnnInl α β x)) (h2 : f (hnnStable α β) = g (hnnStable α β)) :
    f = g := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · ext x
    exact h1 x
  · apply MonoidHom.ext_mint
    exact h2

theorem d214_lift_eval (f : G →* K) (t : K) (ht : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    ∀ w : List (Bool × G), d214_lift α β f t ht (evalHNNTail α β w)
      = (w.map (fun p => (if p.1 then t else t⁻¹) * f p.2)).prod
  | [] => by rw [evalHNNTail, map_one, List.map_nil, List.prod_nil]
  | (true, g) :: rest => by
    rw [evalHNNTail, map_mul, map_mul, d214_lift_t, d214_lift_inl, d214_lift_eval f t ht rest,
      List.map_cons, List.prod_cons, if_pos rfl]
  | (false, g) :: rest => by
    rw [evalHNNTail, map_mul, map_mul, map_inv, d214_lift_t, d214_lift_inl,
      d214_lift_eval f t ht rest, List.map_cons, List.prod_cons, if_neg Bool.false_ne_true]

def d214_toU (p : Bool × G) : ℤˣ × G := (if p.1 then 1 else -1, p.2)

theorem d214_listprod {A B : Subgroup G} {φ : A ≃* B} (w : List (Bool × G)) :
    ((w.map d214_toU).map fun x =>
        (HNNExtension.t : HNNExtension G A B φ) ^ (x.1 : ℤ) * HNNExtension.of x.2).prod
      = (w.map fun p => (if p.1 then (HNNExtension.t : HNNExtension G A B φ)
          else HNNExtension.t⁻¹) * HNNExtension.of p.2).prod := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, g⟩ := p
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    cases b
    · show (HNNExtension.t : HNNExtension G A B φ) ^ (((-1 : ℤˣ)) : ℤ) * HNNExtension.of g * _
        = HNNExtension.t⁻¹ * HNNExtension.of g * _
      rw [Units.val_neg, Units.val_one, zpow_neg_one]
    · show (HNNExtension.t : HNNExtension G A B φ) ^ (((1 : ℤˣ)) : ℤ) * HNNExtension.of g * _
        = HNNExtension.t * HNNExtension.of g * _
      rw [Units.val_one, zpow_one]

theorem d214_chain : ∀ w : List (Bool × G), IsPinchFree α β w →
    (w.map d214_toU).IsChain
      (fun a b => a.2 ∈ HNNExtension.toSubgroup α.range β.range a.1 → a.1 = b.1)
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | (true, g) :: (false, g') :: rest, h => by
    have h' : g ∉ α.range ∧ IsPinchFree α β ((false, g') :: rest) := h
    exact List.IsChain.cons_cons (fun hm => absurd hm h'.1) (d214_chain _ h'.2)
  | (false, g) :: (true, g') :: rest, h => by
    have h' : g ∉ β.range ∧ IsPinchFree α β ((true, g') :: rest) := h
    exact List.IsChain.cons_cons (fun hm => absurd hm h'.1) (d214_chain _ h'.2)
  | (true, _) :: (true, g') :: rest, h => by
    have h' : IsPinchFree α β ((true, g') :: rest) := h
    exact List.IsChain.cons_cons (fun _ => rfl) (d214_chain _ h')
  | (false, _) :: (false, g') :: rest, h => by
    have h' : IsPinchFree α β ((false, g') :: rest) := h
    exact List.IsChain.cons_cons (fun _ => rfl) (d214_chain _ h')

end D214Aux

theorem d214_part1 (G H : Type) [Group G] [Group H] (α β : H →* G) :
      (∀ h : H, hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h)) ∧
      (∀ (K : Type) [Group K] (f : G →* K) (t : K),
        (∀ h : H, t * f (α h) * t⁻¹ = f (β h)) →
        ∃! Φ : HNNExt α β →* K,
          Φ.comp (hnnInl α β) = f ∧ Φ (hnnStable α β) = t) := by
  refine ⟨d214_rel α β, fun K _ f t ht =>
    ⟨d214_lift α β f t ht, ⟨?_, d214_lift_t α β f t ht⟩, ?_⟩⟩
  · ext g
    exact d214_lift_inl α β f t ht g
  · rintro Φ ⟨h1, h2⟩
    apply d214_ext
    · intro x
      rw [d214_lift_inl]
      exact DFunLike.congr_fun h1 x
    · rw [d214_lift_t]
      exact h2

theorem d214_part2 (G H : Type) [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
      (∀ (g₀ : G) (w : List (Bool × G)),
        w ≠ [] → IsPinchFree α β w →
        hnnInl α β g₀ * evalHNNTail α β w ∉ (hnnInl α β).range) := by
  let φ : α.range ≃* β.range := (MonoidHom.ofInjective hα).symm.trans (MonoidHom.ofInjective hβ)
  have hφ : ∀ h : H, ((φ ⟨α h, MonoidHom.mem_range.mpr ⟨h, rfl⟩⟩ : β.range) : G) = β h := by
    intro h
    have e1 : (MonoidHom.ofInjective hα).symm ⟨α h, MonoidHom.mem_range.mpr ⟨h, rfl⟩⟩ = h :=
      (MulEquiv.symm_apply_eq _).mpr (Subtype.ext (MonoidHom.ofInjective_apply hα).symm)
    show ((MonoidHom.ofInjective hβ)
      ((MonoidHom.ofInjective hα).symm ⟨α h, MonoidHom.mem_range.mpr ⟨h, rfl⟩⟩) : G) = β h
    rw [e1, MonoidHom.ofInjective_apply]
  have hF : ∀ h : H, (HNNExtension.t : HNNExtension G α.range β.range φ) *
      HNNExtension.of (α h) * HNNExtension.t⁻¹ = HNNExtension.of (β h) := by
    intro h
    have := HNNExtension.t_mul_of (φ := φ) ⟨α h, MonoidHom.mem_range.mpr ⟨h, rfl⟩⟩
    rw [hφ] at this
    rw [show (HNNExtension.t : HNNExtension G α.range β.range φ) * HNNExtension.of (α h)
      = HNNExtension.of (β h) * HNNExtension.t from this, mul_inv_cancel_right]
  refine ⟨fun x y hxy => HNNExtension.of_injective (φ := φ) ?_, ?_⟩
  · rw [← d214_lift_inl α β _ _ hF x, ← d214_lift_inl α β _ _ hF y, hxy]
  · intro g₀ w hw hp hmem
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp hmem
    have hprod : (⟨g₀, w.map d214_toU, d214_chain α β w hp⟩ :
        HNNExtension.NormalWord.ReducedWord G α.range β.range).prod φ = HNNExtension.of g := by
      show HNNExtension.of g₀ * ((w.map d214_toU).map fun x =>
        (HNNExtension.t : HNNExtension G α.range β.range φ) ^ (x.1 : ℤ) *
          HNNExtension.of x.2).prod = HNNExtension.of g
      rw [d214_listprod, ← d214_lift_eval α β _ _ hF w, ← d214_lift_inl α β _ _ hF g₀, ← map_mul,
        ← hg, d214_lift_inl]
    have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (φ := φ) _
      (MonoidHom.mem_range.mpr ⟨g, hprod.symm⟩)
    exact hw (List.map_eq_nil_iff.mp hnil)

theorem d214_part3 (G H : Type) [Group G] [Group H] (α β : H →* G) :
      (∃ π : HNNExt α β →* Multiplicative ℤ,
        Function.Surjective π ∧
        (∀ g : G, π (hnnInl α β g) = 1) ∧
        π (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ)) ∧
      (Function.Injective α → Function.Injective β →
        ∀ n : ℤ, (hnnStable α β) ^ n ∈ (hnnInl α β).range ↔ n = 0) := by
  have hπ : ∀ h : H, Multiplicative.ofAdd (1 : ℤ) * (1 : G →* Multiplicative ℤ) (α h) *
      (Multiplicative.ofAdd (1 : ℤ))⁻¹ = (1 : G →* Multiplicative ℤ) (β h) := by
    intro h
    rw [MonoidHom.one_apply, MonoidHom.one_apply, mul_one, mul_inv_cancel]
  have hpow : ∀ k : ℤ, d214_lift α β 1 (Multiplicative.ofAdd (1 : ℤ)) hπ (hnnStable α β ^ k)
      = Multiplicative.ofAdd k := by
    intro k
    rw [map_zpow, d214_lift_t, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine ⟨⟨d214_lift α β 1 (Multiplicative.ofAdd (1 : ℤ)) hπ,
    fun n => ⟨hnnStable α β ^ (Multiplicative.toAdd n), ?_⟩, fun g => ?_,
    d214_lift_t α β _ _ hπ⟩, fun _ _ n => ⟨fun hm => ?_, fun hn => ?_⟩⟩
  · rw [hpow, ofAdd_toAdd]
  · rw [d214_lift_inl, MonoidHom.one_apply]
  · obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp hm
    have e := congrArg (d214_lift α β 1 (Multiplicative.ofAdd (1 : ℤ)) hπ) hg
    rw [d214_lift_inl, MonoidHom.one_apply, hpow] at e
    have e2 := congrArg Multiplicative.toAdd e
    rw [toAdd_one, toAdd_ofAdd] at e2
    exact e2.symm
  · rw [hn, zpow_zero]
    exact Subgroup.one_mem _

theorem d214_part4 (G : Type) [Group G] :
    Nonempty (HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ) := by
  have hto : ∀ h : G, ((1 : G), Multiplicative.ofAdd (1 : ℤ)) *
      (MonoidHom.inl G (Multiplicative ℤ)) (MonoidHom.id G h) *
      ((1 : G), Multiplicative.ofAdd (1 : ℤ))⁻¹
      = (MonoidHom.inl G (Multiplicative ℤ)) (MonoidHom.id G h) := by
    intro h
    ext <;> simp
  have hc : ∀ (g : G) (n : Multiplicative ℤ),
      Commute (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)
        (zpowersHom _ (hnnStable (MonoidHom.id G) (MonoidHom.id G)) n) := by
    intro g n
    have h1 : Commute (hnnStable (MonoidHom.id G) (MonoidHom.id G))
        (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) :=
      mul_inv_eq_iff_eq_mul.mp (d214_rel (MonoidHom.id G) (MonoidHom.id G) g)
    exact h1.symm.zpow_right _
  refine ⟨MonoidHom.toMulEquiv
    (d214_lift (MonoidHom.id G) (MonoidHom.id G) (MonoidHom.inl G (Multiplicative ℤ)) _ hto)
    (MonoidHom.noncommCoprod _ _ hc) ?_ ?_⟩
  · apply d214_ext
    · intro x
      rw [MonoidHom.comp_apply, d214_lift_inl]
      simp
    · rw [MonoidHom.comp_apply, d214_lift_t]
      simp
  · refine MonoidHom.ext (fun p => ?_)
    obtain ⟨g, n⟩ := p
    rw [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_mul, d214_lift_inl,
      zpowersHom_apply, map_zpow, d214_lift_t]
    ext
    · simp
    · first
        | (simp only [Prod.snd_mul, Prod.snd_zpow, MonoidHom.inl_apply, MonoidHom.id_apply,
            one_mul]
           rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])
        | simp [← ofAdd_zsmul]

end D214M214

open D214M214 in
theorem OMA.solution : type_of% @OMA.S_mo_214931.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H _ _ α β
    exact d214_part1 G H α β
  · intro G H _ _ α β hα hβ
    exact d214_part2 G H α β hα hβ
  · intro G H _ _ α β
    exact d214_part3 G H α β
  · intro G _
    exact d214_part4 G
