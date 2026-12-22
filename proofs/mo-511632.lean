import OMAStatements.S_mo_511632

namespace P511632
open OMA.S_mo_511632

structure LA (k G M : Type) [Field k] [Group G] [AddCommGroup M] [Module k M] where
  act : G → M → M
  one : ∀ v, act 1 v = v
  mul : ∀ g h v, act (g * h) v = act g (act h v)
  add : ∀ g v w, act g (v + w) = act g v + act g w
  smul : ∀ g (c : k) v, act g (c • v) = c • act g v

section Gen
variable {k G : Type} [Field k] [Group G] {M : Type} [AddCommGroup M] [Module k M]
variable (A : LA k G M)

lemma mT {α : Type} {s : Set α} (h : s.Finite) {a : α} : a ∈ h.toFinset ↔ a ∈ s :=
  Set.Finite.mem_toFinset h

lemma mI {p q : Submodule k M} {x : M} : x ∈ p ⊓ q ↔ x ∈ p ∧ x ∈ q := Submodule.mem_inf

def LA.lin (g : G) : M →ₗ[k] M where
  toFun := A.act g
  map_add' := A.add g
  map_smul' := A.smul g

lemma LA.lin_apply (g : G) (v : M) : A.lin g v = A.act g v := rfl
lemma LA.zero (g : G) : A.act g 0 = 0 := (A.lin g).map_zero
lemma LA.sub (g : G) (v w : M) : A.act g (v - w) = A.act g v - A.act g w := (A.lin g).map_sub v w
lemma LA.neg (g : G) (v : M) : A.act g (-v) = -A.act g v := (A.lin g).map_neg v
lemma LA.sum (g : G) {ι : Type} (s : Finset ι) (f : ι → M) :
    A.act g (∑ i ∈ s, f i) = ∑ i ∈ s, A.act g (f i) := map_sum (A.lin g) f s
lemma LA.inv_act (g : G) (v : M) : A.act g⁻¹ (A.act g v) = v := by
  rw [← A.mul, inv_mul_cancel, A.one]
lemma LA.act_inv (g : G) (v : M) : A.act g (A.act g⁻¹ v) = v := by
  rw [← A.mul, mul_inv_cancel, A.one]

def Inv (N : Submodule k M) : Prop := ∀ g v, v ∈ N → A.act g v ∈ N

def Fx (H : Subgroup G) : Submodule k M where
  carrier := {v | ∀ h ∈ H, A.act h v = v}
  zero_mem' h _ := A.zero h
  add_mem' {x y} hx hy h hh := by rw [A.add, hx h hh, hy h hh]
  smul_mem' c {x} hx h hh := by rw [A.smul, hx h hh]

lemma mem_Fx {H : Subgroup G} {v : M} : v ∈ Fx A H ↔ ∀ h ∈ H, A.act h v = v := Iff.rfl

def kG (K : Subgroup G) : Submodule k M :=
  Submodule.span k {w | ∃ g : G, ∃ v ∈ Fx A K, A.act g v = w}

lemma fx_kG {K : Subgroup G} {u : M} (hu : u ∈ Fx A K) : u ∈ kG A K :=
  Submodule.subset_span ⟨1, u, hu, A.one u⟩

lemma iS {N P : Submodule k M} (hN : Inv A N) (hP : Inv A P) : Inv A (N ⊔ P) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [A.add]; exact Submodule.add_mem_sup (hN g a ha) (hP g b hb)

lemma iI {N P : Submodule k M} (hN : Inv A N) (hP : Inv A P) : Inv A (N ⊓ P) :=
  fun g v hv => mI.2 ⟨hN g v (mI.1 hv).1, hP g v (mI.1 hv).2⟩

lemma iB : Inv A (⊥ : Submodule k M) := by
  intro g v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, A.zero]

lemma ikG (K : Subgroup G) : Inv A (kG A K) := by
  intro g v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g', u, hu, rfl⟩
    exact Submodule.subset_span ⟨g * g', u, hu, A.mul g g' u⟩
  · rw [A.zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [A.add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [A.smul]; exact Submodule.smul_mem _ c hx

lemma botlt {N : Submodule k M} {x : M} (hx : x ∈ N) (h0 : x ≠ 0) : ⊥ < N :=
  lt_of_le_of_ne bot_le (fun h => h0 (by rw [← h] at hx; exact (Submodule.mem_bot k).1 hx))

lemma fb0 {H : Subgroup G} {a : M} (h : ∀ g ∈ H, A.act g a - a ∈ (⊥ : Submodule k M)) :
    a ∈ Fx A H :=
  (mem_Fx A).2 fun g hg => sub_eq_zero.1 ((Submodule.mem_bot k).1 (h g hg))

def orb (H : Subgroup G) (v : M) : Set M := {w | ∃ h ∈ H, A.act h v = w}

lemma mem_orb {H : Subgroup G} {v w : M} : w ∈ orb A H v ↔ ∃ h ∈ H, A.act h v = w := Iff.rfl

lemma mos (H : Subgroup G) (v : M) : v ∈ orb A H v := ⟨1, H.one_mem, A.one v⟩

lemma oM {H H' : Subgroup G} (hH : H ≤ H') (v : M) : orb A H v ⊆ orb A H' v := by
  rintro _ ⟨h, hh, rfl⟩; exact ⟨h, hH hh, rfl⟩

lemma orb_act {H : Subgroup G} {h : G} (hh : h ∈ H) (v : M) : orb A H (A.act h v) = orb A H v := by
  ext w; constructor
  · rintro ⟨h', hh', rfl⟩; exact ⟨h' * h, H.mul_mem hh' hh, A.mul _ _ _⟩
  · rintro ⟨h', hh', rfl⟩
    refine ⟨h' * h⁻¹, H.mul_mem hh' (H.inv_mem hh), ?_⟩
    rw [A.mul, A.inv_act]

noncomputable def avg (H : Subgroup G) (v : M) (hf : (orb A H v).Finite) : M :=
  ((hf.toFinset.card : k)⁻¹) • ∑ w ∈ hf.toFinset, w

lemma aso {H : Subgroup G} {h : G} (hh : h ∈ H) (v : M) (hf : (orb A H v).Finite) :
    ∑ w ∈ hf.toFinset, A.act h w = ∑ w ∈ hf.toFinset, w := by
  refine Finset.sum_nbij' (A.act h) (A.act h⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mT, mem_orb] at hw ⊢
    obtain ⟨h', hh', rfl⟩ := hw
    exact ⟨h * h', H.mul_mem hh hh', A.mul _ _ _⟩
  · intro w hw
    rw [mT, mem_orb] at hw ⊢
    obtain ⟨h', hh', rfl⟩ := hw
    exact ⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', A.mul _ _ _⟩
  · intro w _; exact A.inv_act h w
  · intro w _; exact A.act_inv h w
  · intro w _; rfl

lemma avX {H : Subgroup G} (v : M) (hf : (orb A H v).Finite) : avg A H v hf ∈ Fx A H := by
  refine (mem_Fx A).2 fun h hh => ?_
  simp only [avg]
  rw [A.smul, A.sum, aso A hh v hf]

lemma avF {H : Subgroup G} {v : M} (hv : v ∈ Fx A H) (hf : (orb A H v).Finite) :
    avg A H v hf = v := by
  have e : hf.toFinset = {v} := by
    ext w; rw [mT, mem_orb, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hh, rfl⟩; exact (mem_Fx A).1 hv h hh
    · rintro rfl; exact ⟨1, H.one_mem, A.one w⟩
  simp only [avg, e, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_smul]

lemma card_ne [CharZero k] {H : Subgroup G} (v : M) (hf : (orb A H v).Finite) :
    (hf.toFinset.card : k) ≠ 0 := by
  have : v ∈ hf.toFinset := (mT hf).2 (mos A H v)
  exact_mod_cast (Finset.card_pos.2 ⟨v, this⟩).ne'

lemma avM {H : Subgroup G} {N : Submodule k M} (hN : ∀ h ∈ H, ∀ x ∈ N, A.act h x ∈ N)
    (v : M) (hf : (orb A H v).Finite) (hv : v ∈ N) : avg A H v hf ∈ N := by
  refine N.smul_mem _ (N.sum_mem fun w hw => ?_)
  rw [mT, mem_orb] at hw
  obtain ⟨h, hh, rfl⟩ := hw; exact hN h hh v hv

lemma avS [CharZero k] {H : Subgroup G} {N : Submodule k M} (v : M)
    (hf : (orb A H v).Finite) (hv : ∀ h ∈ H, A.act h v - v ∈ N) : avg A H v hf - v ∈ N := by
  have hc := card_ne A v hf
  have e : avg A H v hf - v = ((hf.toFinset.card : k)⁻¹) • ∑ w ∈ hf.toFinset, (w - v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, avg, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  refine N.smul_mem _ (N.sum_mem fun w hw => ?_)
  rw [mT, mem_orb] at hw
  obtain ⟨h, hh, rfl⟩ := hw; exact hv h hh

lemma mAv [CharZero k] {P : Type} [AddCommGroup P] [Module k P] (F : M →ₗ[k] P)
    {H : Subgroup G} (v : M) (hf : (orb A H v).Finite) (hF : ∀ h ∈ H, F (A.act h v) = F v) :
    F (avg A H v hf) = F v := by
  have hc := card_ne A v hf
  have e : ∑ w ∈ hf.toFinset, F w = ∑ w ∈ hf.toFinset, F v := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [mT, mem_orb] at hw
    obtain ⟨h, hh, rfl⟩ := hw; exact hF h hh
  rw [avg, F.map_smul, map_sum, e, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

lemma avg_act {H : Subgroup G} {h : G} (hh : h ∈ H) (v : M) (hf1 : (orb A H (A.act h v)).Finite)
    (hf2 : (orb A H v).Finite) : avg A H (A.act h v) hf1 = avg A H v hf2 := by
  have e : hf1.toFinset = hf2.toFinset := by
    ext w; rw [mT, mT, orb_act A hh]
  simp only [avg, e]

def orb2 (H : Subgroup G) (v w : M) : Set (M × M) := {p | ∃ h ∈ H, (A.act h v, A.act h w) = p}

lemma o2f {H : Subgroup G} (v w : M) (h1 : (orb A H v).Finite) (h2 : (orb A H w).Finite) :
    (orb2 A H v w).Finite :=
  (h1.prod h2).subset (by rintro _ ⟨h, hh, rfl⟩; exact ⟨⟨h, hh, rfl⟩, ⟨h, hh, rfl⟩⟩)

lemma ae2 [CharZero k] {H : Subgroup G} (v w : M) (hf2 : (orb2 A H v w).Finite)
    (F : M × M → M) (hF : ∀ h ∈ H, ∀ a b, F (A.act h a, A.act h b) = A.act h (F (a, b)))
    (hf : (orb A H (F (v, w))).Finite) :
    avg A H (F (v, w)) hf = ((hf2.toFinset.card : k)⁻¹) • ∑ p ∈ hf2.toFinset, F p := by
  classical
  have hmaps : ∀ p ∈ hf2.toFinset, F p ∈ hf.toFinset := by
    intro p hp
    rw [mT] at hp ⊢
    obtain ⟨h, hh, rfl⟩ := hp
    exact ⟨h, hh, (hF h hh v w).symm⟩
  have hfib : ∀ y ∈ hf.toFinset, (hf2.toFinset.filter (fun p => F p = y)).card =
      (hf2.toFinset.filter (fun p => F p = F (v, w))).card := by
    intro y hy
    rw [mT] at hy
    obtain ⟨h, hh, rfl⟩ := hy
    refine Finset.card_nbij' (fun p => (A.act h⁻¹ p.1, A.act h⁻¹ p.2))
      (fun p => (A.act h p.1, A.act h p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mT] at hp ⊢
      obtain ⟨⟨h', hh', rfl⟩, hp2⟩ := hp
      refine ⟨⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', by rw [A.mul, A.mul]⟩, ?_⟩
      dsimp only
      rw [hF _ (H.inv_mem hh), hp2, A.inv_act]
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, mT] at hp ⊢
      obtain ⟨⟨h', hh', rfl⟩, hp2⟩ := hp
      refine ⟨⟨h * h', H.mul_mem hh hh', by rw [A.mul, A.mul]⟩, ?_⟩
      dsimp only
      rw [hF _ hh, hp2]
    · intro p _; simp only [A.act_inv]
    · intro p _; simp only [A.inv_act]
  set c := (hf2.toFinset.filter (fun p => F p = F (v, w))).card
  have hcard : hf2.toFinset.card = hf.toFinset.card * c := by
    calc hf2.toFinset.card = ∑ y ∈ hf.toFinset, (hf2.toFinset.filter (fun p => F p = y)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ y ∈ hf.toFinset, c := Finset.sum_congr rfl hfib
      _ = hf.toFinset.card * c := by rw [Finset.sum_const, smul_eq_mul]
  have hsum : ∑ p ∈ hf2.toFinset, F p = c • ∑ y ∈ hf.toFinset, y := by
    calc ∑ p ∈ hf2.toFinset, F p
        = ∑ y ∈ hf.toFinset, ∑ p ∈ hf2.toFinset.filter (fun p => F p = y), y :=
          (Finset.sum_fiberwise_of_maps_to' hmaps (fun y => y)).symm
      _ = ∑ y ∈ hf.toFinset, c • y := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.sum_const]; congr 1; exact hfib y hy
      _ = c • ∑ y ∈ hf.toFinset, y := Finset.smul_sum.symm
  have hc0 : (c : k) ≠ 0 := by
    have : (v, w) ∈ hf2.toFinset.filter (fun p => F p = F (v, w)) := by
      rw [Finset.mem_filter, mT]
      exact ⟨⟨1, H.one_mem, by rw [A.one, A.one]⟩, rfl⟩
    exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
  rw [avg, hsum, hcard, ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_mul, mul_inv,
    mul_assoc, inv_mul_cancel₀ hc0, mul_one]

noncomputable def eav [CharZero k] (H : Subgroup G) (hfin : ∀ v : M, (orb A H v).Finite) :
    M →ₗ[k] M where
  toFun v := avg A H v (hfin v)
  map_add' v w := by
    have h2 := o2f A v w (hfin v) (hfin w)
    have e1 : avg A H v (hfin v) = ((h2.toFinset.card : k)⁻¹) • ∑ p ∈ h2.toFinset, p.1 :=
      ae2 A v w h2 (fun p => p.1) (fun _ _ _ _ => rfl) (hfin v)
    have e2 : avg A H w (hfin w) = ((h2.toFinset.card : k)⁻¹) • ∑ p ∈ h2.toFinset, p.2 :=
      ae2 A v w h2 (fun p => p.2) (fun _ _ _ _ => rfl) (hfin w)
    have e3 : avg A H (v + w) (hfin (v + w)) =
        ((h2.toFinset.card : k)⁻¹) • ∑ p ∈ h2.toFinset, (p.1 + p.2) :=
      ae2 A v w h2 (fun p => p.1 + p.2) (fun h _ a b => (A.add h a b).symm) (hfin (v + w))
    show avg A H (v + w) (hfin (v + w)) = avg A H v (hfin v) + avg A H w (hfin w)
    rw [e1, e2, e3, Finset.sum_add_distrib, smul_add]
  map_smul' c v := by
    have h2 := o2f A v v (hfin v) (hfin v)
    have e1 : avg A H v (hfin v) = ((h2.toFinset.card : k)⁻¹) • ∑ p ∈ h2.toFinset, p.1 :=
      ae2 A v v h2 (fun p => p.1) (fun _ _ _ _ => rfl) (hfin v)
    have e3 : avg A H (c • v) (hfin (c • v)) =
        ((h2.toFinset.card : k)⁻¹) • ∑ p ∈ h2.toFinset, c • p.1 :=
      ae2 A v v h2 (fun p => c • p.1) (fun h _ a _ => (A.smul h c a).symm) (hfin (c • v))
    show avg A H (c • v) (hfin (c • v)) = c • avg A H v (hfin v)
    rw [e1, e3, ← Finset.smul_sum, smul_comm]

lemma eav_apply [CharZero k] (H : Subgroup G) (hfin : ∀ v : M, (orb A H v).Finite) (v : M) :
    eav A H hfin v = avg A H v (hfin v) := rfl

def dL : LA k G (Module.Dual k M) where
  act g φ := φ ∘ₗ A.lin g⁻¹
  one φ := by ext v; simp only [LinearMap.comp_apply, LA.lin_apply, inv_one, A.one]
  mul g h φ := by
    ext v; simp only [LinearMap.comp_apply, LA.lin_apply, mul_inv_rev, A.mul]
  add g φ ψ := LinearMap.add_comp _ _ _
  smul g c φ := LinearMap.smul_comp _ _ _

lemma dact (g : G) (φ : Module.Dual k M) (v : M) : (dL A).act g φ v = φ (A.act g⁻¹ v) := rfl

lemma dfix_apply {H : Subgroup G} {χ : Module.Dual k M} (hχ : χ ∈ Fx (dL A) H) {h : G}
    (hh : h ∈ H) (y : M) : χ (A.act h y) = χ y := by
  have := congrArg (fun φ : Module.Dual k M => φ y) ((mem_Fx _).1 hχ h⁻¹ (H.inv_mem hh))
  simp only [dact, inv_inv] at this
  exact this

variable {K : Subgroup G}

def psi (u : M) (hu : u ∈ Fx A K) : G ⧸ K → M :=
  fun q => Quotient.liftOn' q (fun x => A.act x u) (fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab
    calc A.act a u = A.act a (A.act (a⁻¹ * b) u) := by rw [(mem_Fx A).1 hu _ hab]
      _ = A.act b u := by rw [← A.mul, mul_inv_cancel_left])

noncomputable def phi (u : M) (hu : u ∈ Fx A K) : (G ⧸ K →₀ k) →ₗ[k] M :=
  Finsupp.linearCombination k (psi A u hu)

lemma pL (u : M) (hu : u ∈ Fx A K) (g : G) (q : G ⧸ K) :
    psi A u hu (leftMulCoset g q) = A.act g (psi A u hu q) := by
  induction q using Quotient.inductionOn' with
  | h x => exact A.mul g x u

lemma phi_eq (u : M) (hu : u ∈ Fx A K) (g : G) (f : G ⧸ K →₀ k) :
    phi A u hu (f.mapDomain (leftMulCoset g)) = A.act g (phi A u hu f) := by
  show Finsupp.linearCombination k _ (f.mapDomain (leftMulCoset g)) = _
  rw [Finsupp.linearCombination_mapDomain, ← LA.lin_apply, phi, Finsupp.apply_linearCombination,
    show psi A u hu ∘ leftMulCoset g = ⇑(A.lin g) ∘ psi A u hu from
      funext fun q => pL A u hu g q]

lemma pS (u : M) (hu : u ∈ Fx A K) (g : G) :
    phi A u hu (Finsupp.single (QuotientGroup.mk g) 1) = A.act g u := by
  show Finsupp.linearCombination k _ _ = _
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

lemma iR (u : M) (hu : u ∈ Fx A K) : Inv A (LinearMap.range (phi A u hu)) := by
  intro g v hv
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hv
  exact LinearMap.mem_range.2 ⟨_, phi_eq A u hu g f⟩

noncomputable def Sl (B : Submodule k M) : List (Fx A K) → Submodule k M
  | [] => B
  | u :: l => Sl B l ⊔ LinearMap.range (phi A u.1 u.2)

lemma BS (B : Submodule k M) : ∀ l : List (Fx A K), B ≤ Sl A B l
  | [] => le_rfl
  | _ :: l => le_trans (BS B l) le_sup_left

lemma SI {B : Submodule k M} (hB : Inv A B) : ∀ l : List (Fx A K), Inv A (Sl A B l)
  | [] => hB
  | u :: l => iS A (SI hB l) (iR A u.1 u.2)

lemma SA1 (B : Submodule k M) : ∀ l1 l2 : List (Fx A K), Sl A B l1 ≤ Sl A B (l1 ++ l2)
  | [], l2 => BS A B l2
  | _ :: l1, l2 => sup_le_sup_right (SA1 B l1 l2) _

lemma SA2 (B : Submodule k M) : ∀ l1 l2 : List (Fx A K), Sl A B l2 ≤ Sl A B (l1 ++ l2)
  | [], _ => le_rfl
  | _ :: l1, l2 => le_trans (SA2 B l1 l2) le_sup_left

lemma exL (B : Submodule k M) (x : M) (hx : x ∈ kG A K) : ∃ l : List (Fx A K), x ∈ Sl A B l := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, u, hu, rfl⟩
    refine ⟨[⟨u, hu⟩], ?_⟩
    show A.act g u ∈ B ⊔ LinearMap.range (phi A u hu)
    exact Submodule.mem_sup_right (LinearMap.mem_range.2 ⟨_, pS A u hu g⟩)
  · exact ⟨[], B.zero_mem⟩
  · rintro x y _ _ ⟨l1, h1⟩ ⟨l2, h2⟩
    exact ⟨l1 ++ l2, Submodule.add_mem _ (SA1 A B l1 l2 h1) (SA2 A B l1 l2 h2)⟩
  · rintro c x _ ⟨l, h⟩
    exact ⟨l, Submodule.smul_mem _ c h⟩

end Gen

section Bund
variable {k G : Type} [Field k] [Group G] {K : Subgroup G}

def tL (V : SmoothRep k G K) : LA k G V.Carrier :=
  ⟨V.act, V.act_one, V.act_mul, V.act_add, V.act_smul⟩

lemma fixE (V : SmoothRep k G K) {v : V.Carrier} :
    v ∈ V.fixedSubspace ↔ ∀ h ∈ K, V.act h v = v := Iff.rfl

lemma fbE (V : SmoothRep k G K) (U : Subgroup G) {v : V.Carrier} :
    v ∈ V.fixedBy U ↔ ∀ h ∈ U, V.act h v = v := Iff.rfl

lemma actS (V : SmoothRep k G K) (g : G) (x y : V.Carrier) :
    V.act g (x - y) = V.act g x - V.act g y := (tL V).sub g x y

lemma actZ (V : SmoothRep k G K) (g : G) : V.act g 0 = 0 := (tL V).zero g

def SQ {M : Type} [AddCommGroup M] [Module k M] (A : LA k G M) (K : Subgroup G)
    (T : Submodule k M) : Prop :=
  ∀ A' B : Submodule k M, Inv A A' → Inv A B → B < A' → A' ≤ T →
    ∃ a ∈ A', a ∉ B ∧ ∀ h ∈ K, A.act h a - a ∈ B

lemma sre {V : SmoothRep k G K} {W W' : Subrep V} (h : W.toSubmodule = W'.toSubmodule) :
    W = W' := by
  cases W; cases W'; cases h; rfl

lemma KG {V : SmoothRep k G K} (W : Subrep V) (hW : W.kGeneratedSubrep = W)
    {Y : Submodule k V.Carrier} (hY : Inv (tL V) Y) (hn : ¬ W.toSubmodule ≤ Y) :
    ∃ y ∈ W.toSubmodule, y ∈ V.fixedSubspace ∧ y ∉ Y := by
  by_contra hc
  push_neg at hc
  apply hn
  have e := congrArg Subrep.toSubmodule hW
  rw [← e]
  show Submodule.span k _ ≤ Y
  rw [Submodule.span_le]
  rintro _ ⟨g, v, hv, rfl⟩
  exact hY g v (hc v (mI.1 hv).1 (mI.1 hv).2)

lemma GEN [CharZero k] {V : SmoothRep k G K} {T : Submodule k V.Carrier}
    (h : SQ (tL V) K T) (W : Subrep V) (hWT : W.toSubmodule ≤ T) : W.kGeneratedSubrep = W := by
  have hle : W.kGeneratedSubrep.toSubmodule ≤ W.toSubmodule := by
    show Submodule.span k _ ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨g, v, hv, rfl⟩
    exact W.invariant g v (mI.1 hv).1
  apply sre
  refine le_antisymm hle ?_
  by_contra hn
  obtain ⟨v, hvW, hvB, hfix⟩ := h W.toSubmodule W.kGeneratedSubrep.toSubmodule W.invariant
    W.kGeneratedSubrep.invariant (lt_of_le_not_ge hle hn) hWT
  have hf : (orb (tL V) K v).Finite := V.smooth v
  have h1 := avS (tL V) v hf hfix
  have h2 : avg (tL V) K v hf ∈ W.kGeneratedSubrep.toSubmodule := by
    apply Submodule.subset_span
    exact ⟨1, _, mI.2 ⟨avM (tL V) (fun h _ x hx => W.invariant h x hx) v hf hvW,
      avX (tL V) v hf⟩, (tL V).one _⟩
  exact hvB (by have := Submodule.sub_mem _ h2 h1; rwa [sub_sub_cancel] at this)

lemma GENinv {V : SmoothRep k G K} {T : Submodule k V.Carrier}
    (h : ∀ W : Subrep V, W.toSubmodule ≤ T → W.kGeneratedSubrep = W) : SQ (tL V) K T := by
  intro A' B hA hB hlt hT
  obtain ⟨y, hy, hyf, hyB⟩ := KG (V := V) ⟨A', hA⟩ (h ⟨A', hA⟩ hT) hB (not_le_of_gt hlt)
  refine ⟨y, hy, hyB, fun h' hh => ?_⟩
  rw [show (tL V).act h' y = y from (fixE V).1 hyf h' hh, sub_self]; exact B.zero_mem

lemma KN_SQ {V : SmoothRep k G K} : AllSubquotientsKNonzero V ↔ SQ (tL V) K ⊤ := by
  constructor
  · intro h A' B hA hB hlt _
    exact h ⟨A', hA⟩ ⟨B, hB⟩ hlt
  · intro h W₁ W₂ hlt
    exact h W₁.toSubmodule W₂.toSubmodule W₁.invariant W₂.invariant hlt le_top

theorem part1a [CharZero k] (V : SmoothRep k G K) :
    AllSubquotientsKNonzero V ↔ AllSubrepsKGenerated V := by
  rw [KN_SQ]
  exact ⟨fun h W => GEN h W le_top, fun h => GENinv fun W _ => h W⟩

def topR (V : SmoothRep k G K) : Subrep V := ⟨⊤, fun _ _ _ => Submodule.mem_top⟩
def botR (V : SmoothRep k G K) : Subrep V := ⟨⊥, iB (tL V)⟩

theorem part1b [CharZero k] (V : SmoothRep k G K) :
    AllSubquotientsKZero V ↔ V.fixedSubspace = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra h0
    refine h (topR V) (botR V) bot_le ⟨v, Submodule.mem_top, ?_, fun g hg => ?_⟩
    · exact fun hb => h0 ((Submodule.mem_bot k).1 hb)
    · show V.act g v - v ∈ (⊥ : Submodule k V.Carrier)
      rw [show V.act g v = v from (fixE V).1 hv g hg, sub_self]; exact Submodule.zero_mem _
  · intro h W₁ W₂ _ ⟨v, _, hv2, hfix⟩
    have hf : (orb (tL V) K v).Finite := V.smooth v
    have h1 := avS (tL V) (N := W₂.toSubmodule) v hf hfix
    have h0 : avg (tL V) K v hf = 0 := by
      have : avg (tL V) K v hf ∈ V.fixedSubspace := avX (tL V) v hf
      rw [h] at this; exact (Submodule.mem_bot k).1 this
    rw [h0, zero_sub] at h1
    exact hv2 (neg_mem_iff.1 h1)

lemma T1a {V : SmoothRep k G K} (W : Subrep V) (h : AllSubquotientsKNonzero W.asRep) :
    SQ (tL V) K W.toSubmodule := by
  intro A' B hA hB hlt hT
  obtain ⟨v, hvA, hvB⟩ := SetLike.exists_of_lt hlt
  let A2 : Subrep W.asRep := ⟨A'.comap W.toSubmodule.subtype, fun g x hx => hA g x.1 hx⟩
  let B2 : Subrep W.asRep := ⟨B.comap W.toSubmodule.subtype, fun g x hx => hB g x.1 hx⟩
  have hlt2 : B2.toSubmodule < A2.toSubmodule := by
    refine lt_of_le_not_ge (Submodule.comap_mono hlt.le) fun hle => hvB ?_
    exact hle (show (⟨v, hT hvA⟩ : W.toSubmodule) ∈ A2.toSubmodule from hvA)
  obtain ⟨y, hyA, hyB, hfix⟩ := h A2 B2 hlt2
  exact ⟨y.1, hyA, hyB, fun g hg => hfix g hg⟩

lemma T1b {V : SmoothRep k G K} (W : Subrep V) (h : SQ (tL V) K W.toSubmodule) :
    AllSubquotientsKNonzero W.asRep := by
  intro W₁ W₂ hlt
  let A' := W₁.toSubmodule.map W.toSubmodule.subtype
  let B := W₂.toSubmodule.map W.toSubmodule.subtype
  have hA : Inv (tL V) A' := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, W₁.invariant g x hx, rfl⟩
  have hB : Inv (tL V) B := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, W₂.invariant g x hx, rfl⟩
  obtain ⟨y, hy1, hy2⟩ := SetLike.exists_of_lt hlt
  have hlt' : B < A' := by
    refine lt_of_le_not_ge (Submodule.map_mono hlt.le) fun hle => hy2 ?_
    obtain ⟨z, hz, hzy⟩ := hle (Submodule.mem_map_of_mem hy1)
    rw [Subtype.ext hzy] at hz; exact hz
  obtain ⟨v, ⟨x, hx, rfl⟩, hvB, hfix⟩ := h A' B hA hB hlt' (Submodule.map_subtype_le _ _)
  refine ⟨x, hx, fun hx2 => hvB (Submodule.mem_map_of_mem hx2), fun g hg => ?_⟩
  obtain ⟨z, hz, hzy⟩ := hfix g hg
  let x' : W.asRep.Carrier := x
  have key : W.asRep.act g x' - x' = z :=
    Subtype.ext (by rw [Submodule.subtype_apply] at hzy; exact hzy.symm)
  exact (congrArg (· ∈ W₂.toSubmodule) key).mpr hz

lemma T2 [CharZero k] {V : SmoothRep k G K} (W : Subrep V)
    (h : ∀ v ∈ W.toSubmodule, v ∈ V.fixedSubspace → v = 0) : AllSubquotientsKZero W.asRep := by
  rw [part1b, Submodule.eq_bot_iff]
  intro y hy
  exact Subtype.ext (h y.1 y.2 ((fixE V).2 fun g hg => congrArg Subtype.val ((fixE _).1 hy g hg)))

lemma T3 [CharZero k] {V : SmoothRep k G K} (W : Subrep V) (h : AllSubquotientsKZero W.asRep) :
    ∀ v ∈ W.toSubmodule, v ∈ V.fixedSubspace → v = 0 := by
  rw [part1b, Submodule.eq_bot_iff] at h
  intro v hv hfix
  have := h ⟨v, hv⟩ ((fixE _).2 fun g hg => Subtype.ext ((fixE V).1 hfix g hg))
  exact congrArg Subtype.val this

lemma p2c [CharZero k] (V : SmoothRep k G K) (V₁ V₂ : Subrep V)
    (hs : IsSplitting V V₁ V₂) :
    V₁ = V.kGeneratedSubrep ∧
    (∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule) ∧
    (∀ v ∈ V₂.toSubmodule, v ∈ V.fixedSubspace → v = 0) := by
  obtain ⟨hc, h1, h2⟩ := hs
  have Z2 := T3 V₂ h2
  have S1 := T1a V₁ h1
  have hd := Submodule.disjoint_def.1 hc.disjoint
  have hsup : V₁.toSubmodule ⊔ V₂.toSubmodule = ⊤ := hc.sup_eq_top
  have dec : ∀ v, ∃ a ∈ V₁.toSubmodule, ∃ b ∈ V₂.toSubmodule, a + b = v := fun v =>
    Submodule.mem_sup.1 (by rw [hsup]; exact Submodule.mem_top)
  have Fix1 : ∀ v ∈ V.fixedSubspace, v ∈ V₁.toSubmodule := by
    intro v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := dec v
    have hbfix : b ∈ V.fixedSubspace := by
      refine (fixE V).2 fun h hh => ?_
      have e1 : V.act h a + V.act h b = a + b := by rw [← V.act_add]; exact (fixE V).1 hv h hh
      have hm1 : V.act h b - b ∈ V₁.toSubmodule := by
        have : V.act h b - b = a - V.act h a := by
          rw [sub_eq_sub_iff_add_eq_add, add_comm (V.act h b), e1]
        rw [this]; exact V₁.toSubmodule.sub_mem ha (V₁.invariant h a ha)
      exact sub_eq_zero.1 (hd _ hm1 (V₂.toSubmodule.sub_mem (V₂.invariant h b hb) hb))
    rw [Z2 b hb hbfix, add_zero]; exact ha
  have hkg : V.kGeneratedSubrep.toSubmodule ≤ V₁.toSubmodule := by
    show Submodule.span k _ ≤ _
    rw [Submodule.span_le]; rintro _ ⟨g, u, hu, rfl⟩; exact V₁.invariant g u (Fix1 u hu)
  have e1 : V₁ = V.kGeneratedSubrep := by
    apply sre; refine le_antisymm ?_ hkg
    by_contra hn
    obtain ⟨v, hv1, hvB, hfix⟩ := S1 V₁.toSubmodule
      (V.kGeneratedSubrep.toSubmodule ⊓ V₁.toSubmodule) V₁.invariant
      (iI (tL V) V.kGeneratedSubrep.invariant V₁.invariant)
      (lt_of_le_not_ge inf_le_right (fun hle => hn (le_trans hle inf_le_left))) le_rfl
    have hf : (orb (tL V) K v).Finite := V.smooth v
    have h1 := avS (tL V) v hf hfix
    have hu := avX (tL V) v hf
    have h2 : avg (tL V) K v hf ∈ V.kGeneratedSubrep.toSubmodule ⊓ V₁.toSubmodule :=
      mI.2 ⟨fx_kG (tL V) hu, Fix1 _ hu⟩
    exact hvB (by have := Submodule.sub_mem _ h2 h1; rwa [sub_sub_cancel] at this)
  refine ⟨e1, fun W hW => ?_, Z2⟩
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := dec w
  suffices a = 0 by rw [this, zero_add]; exact hb
  by_contra ha0
  have haA : a ∈ (W.toSubmodule ⊔ V₂.toSubmodule) ⊓ V₁.toSubmodule := by
    refine mI.2 ⟨?_, ha⟩
    rw [show a = (a + b) - b from (add_sub_cancel_right a b).symm]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hw) (Submodule.mem_sup_right hb)
  obtain ⟨a', ha'A, ha'0, ha'f⟩ := S1 _ ⊥
    (iI _ (iS _ W.invariant V₂.invariant) V₁.invariant) (iB _)
    (botlt haA ha0) inf_le_right
  have ha'fix := fb0 (tL V) ha'f
  obtain ⟨w', hw', b', hb', hsum⟩ := Submodule.mem_sup.1 (mI.1 ha'A).1
  have hw'C : w' ∉ W.toSubmodule ⊓ V₂.toSubmodule := by
    intro hm
    apply ha'0
    rw [Submodule.mem_bot, ← hsum]
    exact hd _ (by rw [hsum]; exact (mI.1 ha'A).2)
      (V₂.toSubmodule.add_mem (mI.1 hm).2 hb')
  have hfixw : ∀ h ∈ K, V.act h w' - w' ∈ W.toSubmodule ⊓ V₂.toSubmodule := by
    intro h hh
    refine mI.2 ⟨W.toSubmodule.sub_mem (W.invariant h w' hw') hw', ?_⟩
    have h3 : V.act h w' + V.act h b' = w' + b' := by
      rw [← V.act_add, hsum]; exact (mem_Fx _).1 ha'fix h hh
    have e : V.act h w' - w' = b' - V.act h b' := by
      rw [sub_eq_sub_iff_add_eq_add, h3, add_comm]
    rw [e]; exact V₂.toSubmodule.sub_mem hb' (V₂.invariant h b' hb')
  have hf : (orb (tL V) K w').Finite := V.smooth w'
  have h1 := avS (tL V) w' hf hfixw
  have hu0 : avg (tL V) K w' hf = 0 := by
    have : avg (tL V) K w' hf ∈ W.fixedSubspace :=
      mI.2 ⟨avM (tL V) (fun h _ x hx => W.invariant h x hx) w' hf hw',
        avX (tL V) w' hf⟩
    rw [hW] at this; exact (Submodule.mem_bot k).1 this
  rw [hu0, zero_sub] at h1
  exact hw'C (neg_mem_iff.1 h1)

theorem part2 [CharZero k] (V : SmoothRep k G K) (V₁ V₂ : Subrep V) (hs : IsSplitting V V₁ V₂) :
    V₁ = V.kGeneratedSubrep ∧
    (∀ W : Subrep V, W.fixedSubspace = ⊥ → W.toSubmodule ≤ V₂.toSubmodule) ∧
    (∀ V₁' V₂' : Subrep V, IsSplitting V V₁' V₂' → V₁' = V₁ ∧ V₂' = V₂) := by
  obtain ⟨e1, hmax, Z2⟩ := p2c V V₁ V₂ hs
  refine ⟨e1, hmax, fun V₁' V₂' hs' => ?_⟩
  obtain ⟨e1', hmax', Z2'⟩ := p2c V V₁' V₂' hs'
  refine ⟨e1'.trans e1.symm, sre (le_antisymm (hmax V₂' ?_) (hmax' V₂ ?_))⟩
  · rw [Submodule.eq_bot_iff]; intro v hv
    exact Z2' v (mI.1 hv).1 (mI.1 hv).2
  · rw [Submodule.eq_bot_iff]; intro v hv
    exact Z2 v (mI.1 hv).1 (mI.1 hv).2

lemma Ls {M : Type} [AddCommGroup M] [Module k M] (A : LA k G M) (hHK : IsHeckePair K)
    (hc : AllSubrepsKGenerated (compactInd k G K hHK)) {A' B : Submodule k M}
    (hA : Inv A A') (hB : Inv A B) :
    ∀ l : List (Fx A K), ∀ w ∈ A', w ∈ Sl A B l → w ∉ B →
      ∃ a ∈ A', a ∉ B ∧ ∀ h ∈ K, A.act h a - a ∈ B
  | [], _, _, hw, hwB => absurd hw hwB
  | u :: l, w, hwA, hw, hwB => by
    by_cases hcase : ∃ w' ∈ A', w' ∈ Sl A B l ∧ w' ∉ B
    · obtain ⟨w', h1, h2, h3⟩ := hcase
      exact Ls A hHK hc hA hB l w' h1 h2 h3
    push_neg at hcase
    have hS : Inv A (Sl A B l) := SI A hB l
    obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hr
    have hYi : ∀ (Z : Submodule k M), Inv A Z →
        Inv (tL (compactInd k G K hHK)) (Z.comap (phi A u.1 u.2)) := by
      intro Z hZ g x hx
      exact (congrArg (· ∈ Z) (phi_eq A u.1 u.2 g x)).mpr (hZ g _ hx)
    have hfY : f ∈ (A' ⊔ Sl A B l).comap (phi A u.1 u.2) := by
      show phi A u.1 u.2 f ∈ A' ⊔ Sl A B l
      rw [show phi A u.1 u.2 f = (s + phi A u.1 u.2 f) - s from (add_sub_cancel_left s _).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hwA) (Submodule.mem_sup_right hs)
    have hfY' : f ∉ (Sl A B l).comap (phi A u.1 u.2) := by
      intro hf'
      exact hwB (hcase _ hwA (Submodule.add_mem _ hs hf'))
    obtain ⟨y, hyY, hyfix, hyY'⟩ := KG (V := compactInd k G K hHK)
      ⟨(A' ⊔ Sl A B l).comap (phi A u.1 u.2), hYi _ (iS A hA hS)⟩ (hc _) (hYi _ hS)
      (fun hle => hfY' (hle hfY))
    obtain ⟨a, ha, s', hs', hsum⟩ :=
      Submodule.mem_sup.1 (show phi A u.1 u.2 y ∈ A' ⊔ Sl A B l from hyY)
    refine ⟨a, ha, fun haB => hyY' ?_, fun h hh => hcase _ (A'.sub_mem (hA h a ha) ha) ?_⟩
    · show phi A u.1 u.2 y ∈ Sl A B l
      rw [← hsum]; exact Submodule.add_mem _ (BS A B l haB) hs'
    · have hy : A.act h (phi A u.1 u.2 y) = phi A u.1 u.2 y :=
        (phi_eq A u.1 u.2 h y).symm.trans (congrArg (phi A u.1 u.2) ((fixE _).1 hyfix h hh))
      have e : a = phi A u.1 u.2 y - s' := eq_sub_of_add_eq hsum
      rw [e, A.sub, hy, sub_sub_sub_cancel_left]
      exact Submodule.sub_mem _ hs' (hS h s' hs')

lemma Lm {M : Type} [AddCommGroup M] [Module k M] (A : LA k G M) (hHK : IsHeckePair K)
    (hc : AllSubrepsKGenerated (compactInd k G K hHK)) : SQ A K (kG A K) := by
  intro A' B hA hB hlt hT
  obtain ⟨w, hwA, hwB⟩ := SetLike.exists_of_lt hlt
  obtain ⟨l, hl⟩ := exL A B w (hT hwA)
  exact Ls A hHK hc hA hB l w hwA hl hwB

lemma cg (hHK : IsHeckePair K) :
    (compactInd k G K hHK).kGeneratedSubrep.toSubmodule = ⊤ := by
  have hfix : Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) (1 : k) ∈
      (compactInd k G K hHK).fixedSubspace := by
    refine (fixE _).2 fun h hh => ?_
    show Finsupp.mapDomain (leftMulCoset h) (Finsupp.single _ 1) = _
    rw [Finsupp.mapDomain_single]
    congr 1
    show (QuotientGroup.mk (h * 1) : G ⧸ K) = QuotientGroup.mk 1
    rw [QuotientGroup.eq]; simpa using K.inv_mem hh
  rw [Submodule.eq_top_iff']
  intro f
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single q c =>
    induction q using Quotient.inductionOn' with
    | h x =>
      have e0 : (compactInd k G K hHK).act x (Finsupp.single (QuotientGroup.mk 1) 1) =
          Finsupp.single (Quotient.mk'' x : G ⧸ K) (1 : k) := by
        show Finsupp.mapDomain _ _ = _
        rw [Finsupp.mapDomain_single]
        exact congrArg (fun q => Finsupp.single q (1 : k)) (congrArg QuotientGroup.mk (mul_one x))
      have h1 : Finsupp.single (Quotient.mk'' x : G ⧸ K) (1 : k) ∈
          (compactInd k G K hHK).kGeneratedSubrep.toSubmodule := by
        rw [← e0]; exact Submodule.subset_span ⟨x, _, hfix, rfl⟩
      exact (Iff.of_eq (congrArg (· ∈ (compactInd k G K hHK).kGeneratedSubrep.toSubmodule)
        (Finsupp.smul_single_one _ c).symm)).mpr (Submodule.smul_mem _ c h1)

theorem part3a [CharZero k] (hHK : IsHeckePair K) :
    AllSubrepsKGenerated (compactInd k G K hHK) ↔
      ∀ V : SmoothRep k G K, V.kGeneratedSubrep.toSubmodule = ⊤ → AllSubrepsKGenerated V := by
  constructor
  · intro hc V hV W
    have h := Lm (tL V) hHK hc
    have e : kG (tL V) K = ⊤ := hV
    rw [e] at h
    exact GEN h W le_top
  · intro h; exact h _ (cg hHK)

theorem part3c [CharZero k] (hHK : IsHeckePair K)
    (h : ∀ V : SmoothRep k G K, ∃ V₁ V₂, IsSplitting V V₁ V₂) :
    AllSubrepsKGenerated (compactInd k G K hHK) := by
  obtain ⟨V₁, V₂, hs⟩ := h (compactInd k G K hHK)
  have e1 := (p2c _ V₁ V₂ hs).1
  have S1 := T1a V₁ hs.2.1
  rw [e1, cg hHK] at S1
  exact fun W => GEN S1 W le_top

theorem part3b [CharZero k] (hHK : IsHeckePair K)
    (hc : AllSubrepsKGenerated (compactInd k G K hHK))
    (V : SmoothRep k G K) (hV : IsAdmissible V) : ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  classical
  have hfK : ∀ v, (orb (tL V) K v).Finite := fun v => V.smooth v
  have memV₂ : ∀ v, v ∈ (⨅ g : G, LinearMap.ker (eav (tL V) K hfK ∘ₗ (tL V).lin g)) ↔
      ∀ g, eav (tL V) K hfK (V.act g v) = 0 := fun v =>
    (Submodule.mem_iInf _).trans (forall_congr' fun g => LinearMap.mem_ker)
  have invV₂ : Inv (tL V) (⨅ g : G, LinearMap.ker (eav (tL V) K hfK ∘ₗ (tL V).lin g)) := by
    intro g v hv
    refine (memV₂ _).2 fun g' => ?_
    show eav (tL V) K hfK (V.act g' (V.act g v)) = 0
    rw [← V.act_mul]; exact (memV₂ v).1 hv _
  let V₂ : Subrep V := ⟨_, invV₂⟩
  let V₁ := V.kGeneratedSubrep
  have S1 : SQ (tL V) K V₁.toSubmodule := Lm (tL V) hHK hc
  have Z2 : ∀ v ∈ V₂.toSubmodule, v ∈ V.fixedSubspace → v = 0 := by
    intro v hv hf
    have := (memV₂ v).1 hv 1
    rwa [V.act_one, eav_apply, avF (tL V) hf] at this
  have hdisj : ∀ x ∈ V₁.toSubmodule, x ∈ V₂.toSubmodule → x = 0 := by
    intro x hx1 hx2
    by_contra hx0
    obtain ⟨a, haA, ha0, haf⟩ := S1 (V₁.toSubmodule ⊓ V₂.toSubmodule) ⊥
      (iI (tL V) V₁.invariant invV₂) (iB _)
      (botlt (mI.2 ⟨hx1, hx2⟩) hx0) inf_le_left
    exact ha0 ((Submodule.mem_bot k).2 (Z2 a (mI.1 haA).2 (fb0 _ haf)))
  have hsup : V₁.toSubmodule ⊔ V₂.toSubmodule = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    by_contra hv
    let U : Subgroup G :=
      { carrier := {h | h ∈ K ∧ V.act h v = v}
        mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, by rw [V.act_mul, hb.2, ha.2]⟩
        one_mem' := ⟨K.one_mem, V.act_one v⟩
        inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, by
          have := (tL V).inv_act a v
          rwa [show (tL V).act a v = v from ha.2] at this⟩ }
    have hUK : U ≤ K := fun h hh => hh.1
    have hUfi : HasFiniteIndex K U := by
      refine ⟨hUK, (hfK v).toFinset.image (fun w => if hw : ∃ g ∈ K, V.act g v = w then
        Classical.choose hw else 1), ?_, ?_⟩
      · intro s hs
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
        have hw' : ∃ g ∈ K, V.act g v = w := (mT (hfK v)).1 hw
        rw [dif_pos hw']; exact (Classical.choose_spec hw').1
      · intro h hh
        have hw : ∃ g ∈ K, V.act g v = V.act h v := ⟨h, hh, rfl⟩
        refine ⟨_, Finset.mem_image.2 ⟨V.act h v, (mT _).2 hw, rfl⟩, ?_⟩
        rw [dif_pos hw]
        obtain ⟨hs1, hs2⟩ := Classical.choose_spec hw
        refine ⟨K.mul_mem (K.inv_mem hs1) hh, ?_⟩
        exact (V.act_mul _ _ _).trans ((congrArg (V.act _) hs2.symm).trans ((tL V).inv_act _ v))
    have hvU : v ∈ V.fixedBy U := (fbE V U).2 fun h hh => hh.2
    haveI : FiniteDimensional k (V.fixedBy U) := hV U hUfi
    have hfU : ∀ w, (orb (tL V) U w).Finite := fun w => (hfK w).subset (oM _ hUK w)
    have eU_mem : ∀ w, eav (tL V) U hfU w ∈ V.fixedBy U := fun w => avX (tL V) w (hfU w)
    have eU_id : ∀ w ∈ V.fixedBy U, eav (tL V) U hfU w = w := fun w hw =>
      avF (tL V) hw (hfU w)
    let eUc : V.Carrier →ₗ[k] V.fixedBy U := LinearMap.codRestrict _ (eav (tL V) U hfU) eU_mem
    let P : Submodule k (V.fixedBy U) := (V₁.toSubmodule ⊔ V₂.toSubmodule).comap (V.fixedBy U).subtype
    have hvP : (⟨v, hvU⟩ : V.fixedBy U) ∉ P := hv
    obtain ⟨ψ, hψv, hψP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvP inferInstance
    have hψ0 : ∀ y ∈ P, ψ y = 0 := fun y hy => by
      have : ψ y ∈ P.map ψ := Submodule.mem_map_of_mem hy
      rw [hψP] at this; exact (Submodule.mem_bot k).1 this
    have hxv : (ψ ∘ₗ eUc) v ≠ 0 := by
      have : eUc v = ⟨v, hvU⟩ := Subtype.ext (eU_id v hvU)
      rw [LinearMap.comp_apply, this]; exact hψv
    have hinvS : Inv (tL V) (V₁.toSubmodule ⊔ V₂.toSubmodule) := iS _ V₁.invariant invV₂
    have hxS : ∀ w ∈ V₁.toSubmodule ⊔ V₂.toSubmodule, (ψ ∘ₗ eUc) w = 0 := fun w hw =>
      hψ0 (eUc w) (show eav (tL V) U hfU w ∈ V₁.toSubmodule ⊔ V₂.toSubmodule from
        avM (tL V) (fun h _ y hy => hinvS h y hy) w (hfU w) hw)
    have Xfin : ∀ φ ∈ kG (dL (tL V)) K, (orb (dL (tL V)) K φ).Finite := by
      intro φ hφ
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
      · rintro _ ⟨g, φ0, hφ0, rfl⟩
        refine ((hHK g).image (psi (dL (tL V)) φ0 hφ0)).subset ?_
        rintro _ ⟨h, hh, rfl⟩
        exact ⟨QuotientGroup.mk (h * g), ⟨h, hh, rfl⟩, (dL (tL V)).mul h g φ0⟩
      · refine (Set.finite_singleton (0 : Module.Dual k V.Carrier)).subset ?_
        rintro _ ⟨h, _, rfl⟩; exact (dL (tL V)).zero h
      · intro a b _ _ ha hb
        refine (ha.image2 (· + ·) hb).subset ?_
        rintro _ ⟨h, hh, rfl⟩
        exact ⟨_, ⟨h, hh, rfl⟩, _, ⟨h, hh, rfl⟩, ((dL (tL V)).add h a b).symm⟩
      · intro c a _ ha
        refine (ha.image (c • ·)).subset ?_
        rintro _ ⟨h, hh, rfl⟩
        exact ⟨_, ⟨h, hh, rfl⟩, ((dL (tL V)).smul h c a).symm⟩
    have hψR : ψ ∈ (kG (dL (tL V)) K).map (V.fixedBy U).subtype.dualMap := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
        (W := (kG (dL (tL V)) K).map (V.fixedBy U).subtype.dualMap),
        Submodule.mem_dualAnnihilator]
      intro w hw
      rw [Submodule.mem_dualCoannihilator] at hw
      refine hψ0 w (Submodule.mem_sup_right ((memV₂ _).2 fun g => ?_))
      rw [← Module.forall_dual_apply_eq_zero_iff k]
      intro θ
      have hφ0 : θ ∘ₗ eav (tL V) K hfK ∈ Fx (dL (tL V)) K := by
        refine (mem_Fx _).2 fun h hh => ?_
        ext y
        show θ (eav (tL V) K hfK (V.act h⁻¹ y)) = θ (eav (tL V) K hfK y)
        congr 1
        exact avg_act (tL V) (K.inv_mem hh) y _ _
      have hmem : (V.fixedBy U).subtype.dualMap
          ((dL (tL V)).act g⁻¹ (θ ∘ₗ eav (tL V) K hfK)) ∈
          (kG (dL (tL V)) K).map (V.fixedBy U).subtype.dualMap :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨g⁻¹, _, hφ0, rfl⟩)
      have := hw _ hmem
      rw [LinearMap.dualMap_apply, dact, inv_inv] at this
      exact this
    obtain ⟨φ, hφX, hφψ⟩ := Submodule.mem_map.1 hψR
    have hφf : (orb (dL (tL V)) U φ).Finite := (Xfin φ hφX).subset (oM _ hUK φ)
    have hχX : avg (dL (tL V)) U φ hφf ∈ kG (dL (tL V)) K :=
      avM _ (fun h _ y hy => ikG _ K h y hy) φ hφf hφX
    have hχU := avX (dL (tL V)) φ hφf
    have hχx : avg (dL (tL V)) U φ hφf = ψ ∘ₗ eUc := by
      ext w
      have e1 := mAv (tL V) (avg (dL (tL V)) U φ hφf) w (hfU w)
        fun h hh => dfix_apply (tL V) hχU hh w
      have e2 : ∀ y ∈ V.fixedBy U, avg (dL (tL V)) U φ hφf y = φ y := fun y hy =>
        mAv (dL (tL V)) (Module.Dual.eval k V.Carrier y) φ hφf fun h hh => by
          show φ (V.act h⁻¹ y) = φ y
          rw [(fbE V U).1 hy h⁻¹ (U.inv_mem hh)]
      rw [← e1]
      show _ = ψ (eUc w)
      rw [← eav_apply, e2 _ (eU_mem w), ← hφψ]
      rfl
    have hxX : ψ ∘ₗ eUc ∈ kG (dL (tL V)) K := hχx ▸ hχX
    have hxAnn : ψ ∘ₗ eUc ∈ V₁.toSubmodule.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).2 fun w hw => hxS w (Submodule.mem_sup_left hw)
    have hAnnInv : Inv (dL (tL V)) V₁.toSubmodule.dualAnnihilator := by
      intro g y hy
      refine (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_
      show y (V.act g⁻¹ w) = 0
      exact (Submodule.mem_dualAnnihilator _).1 hy _ (V₁.invariant _ _ hw)
    obtain ⟨a, haA, ha0, haf⟩ := Lm (dL (tL V)) hHK hc
      (kG (dL (tL V)) K ⊓ V₁.toSubmodule.dualAnnihilator) ⊥
      (iI _ (ikG _ K) hAnnInv) (iB _)
      (botlt (mI.2 ⟨hxX, hxAnn⟩) (fun h0 => hxv (by simp [h0]))) inf_le_left
    apply ha0
    rw [Submodule.mem_bot]
    ext w
    have hafix := fb0 _ haf
    have e := mAv (tL V) a w (hfK w) fun h hh => dfix_apply (tL V) hafix hh w
    rw [← e]
    exact (Submodule.mem_dualAnnihilator _).1 (mI.1 haA).2 _
      (fx_kG (tL V) (avX (tL V) w (hfK w)))
  exact ⟨V₁, V₂, ⟨Submodule.disjoint_def.2 hdisj, codisjoint_iff.2 hsup⟩, T1b V₁ S1, T2 V₂ Z2⟩

end Bund

lemma fin2 {G X : Type} [Group G] {K : Subgroup G} (a b : G) (hK : ∀ h ∈ K, h = a ∨ h = b)
    (f : G → X) : Set.Finite {x | ∃ h ∈ K, f h = x} :=
  ((Set.finite_singleton (f b)).insert (f a)).subset (by
    rintro _ ⟨h, hh, rfl⟩
    rcases hK h hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl)

abbrev GL2 := (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ)

def B : Subgroup GL2 where
  carrier := {g | ∀ v : ℚ × ℚ, (g v).1 = v.1}
  mul_mem' := fun {g h} hg hh v => (hg (h v)).trans (hh v)
  one_mem' := fun _ => rfl
  inv_mem' := fun {g} hg v => by
    have := hg (g.symm v)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

def sE : GL2 where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  map_add' v w := Prod.ext rfl (neg_add v.2 w.2)
  map_smul' c v := Prod.ext rfl (mul_neg c v.2).symm
  left_inv v := Prod.ext rfl (neg_neg v.2)
  right_inv v := Prod.ext rfl (neg_neg v.2)

def tE : GL2 where
  toFun v := (v.1, v.2 + v.1)
  invFun v := (v.1, v.2 - v.1)
  map_add' v w := Prod.ext rfl (add_add_add_comm v.2 w.2 v.1 w.1)
  map_smul' c v := Prod.ext rfl (mul_add c v.2 v.1).symm
  left_inv v := Prod.ext rfl (add_sub_cancel_right v.2 v.1)
  right_inv v := Prod.ext rfl (sub_add_cancel v.2 v.1)

def sB : B := ⟨sE, fun _ => rfl⟩
def tB : B := ⟨tE, fun _ => rfl⟩

lemma ss : sB * sB = 1 := Subtype.ext (LinearEquiv.ext fun v => Prod.ext rfl (neg_neg v.2))

def K4 : Subgroup B where
  carrier := {g | g = 1 ∨ g = sB}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul sB)
    · exact Or.inr (mul_one sB)
    · exact Or.inl ss
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right ss)

abbrev V4 : SmoothRep ℚ B K4 where
  Carrier := ℚ × ℚ
  addCommGroup := inferInstance
  module := inferInstance
  act g v := g.1 v
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add g v w := map_add g.1 v w
  act_smul g c v := map_smul g.1 c v
  smooth v := fin2 1 sB (fun _ hh => hh) (fun h => h.1 v)

theorem ex4a : ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K)
    (V : SmoothRep ℚ G K), IsAdmissible V ∧ ¬ ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨B, inferInstance, K4, fun g => fin2 1 sB (fun _ hh => hh)
    (fun h => (QuotientGroup.mk (h * g) : B ⧸ K4)), V4, ?_, ?_⟩
  · intro U _
    infer_instance
  · rintro ⟨V₁, V₂, hs⟩
    have e1 := (p2c V4 V₁ V₂ hs).1
    have S1 := T1a V₁ hs.2.1
    have hL : Inv (tL V4) (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) := fun g v hv => by
      show (g.1 v).1 = 0
      rw [g.2 v]; exact hv
    have hfix : ((1 : ℚ), (0 : ℚ)) ∈ V4.fixedSubspace := by
      refine (fixE V4).2 fun h hh => ?_
      rcases hh with rfl | rfl
      · rfl
      · exact Prod.ext rfl neg_zero
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ V₁.toSubmodule := by
      rw [e1]
      have h1 : V4.act tB ((1 : ℚ), (0 : ℚ)) ∈ V4.kGeneratedSubrep.toSubmodule :=
        Submodule.subset_span ⟨tB, _, hfix, rfl⟩
      have h2 := Submodule.sub_mem _ h1 (fx_kG (tL V4) hfix)
      have e : ((0 : ℚ), (1 : ℚ)) = V4.act tB ((1 : ℚ), (0 : ℚ)) - ((1 : ℚ), (0 : ℚ)) :=
        Prod.ext (sub_self (1 : ℚ)).symm (by show (1 : ℚ) = 0 + 1 - 0; simp)
      rw [e]; exact h2
    have hLle : LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) ≤ V₁.toSubmodule := by
      intro v hv
      have : v = v.2 • ((0 : ℚ), (1 : ℚ)) := Prod.ext (by simpa using hv) (by simp)
      rw [this]; exact Submodule.smul_mem _ _ h01
    obtain ⟨a, haL, ha0, haf⟩ := S1 (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) ⊥ hL (iB _)
      (botlt (show ((0 : ℚ), (1 : ℚ)) ∈ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) from rfl)
        (by simp)) hLle
    have hs2 := congrArg Prod.snd ((mem_Fx _).1 (fb0 _ haf) sB (Or.inr rfl))
    have h2 : a.2 + a.2 = 0 := by
      have e : -a.2 = a.2 := hs2
      nth_rewrite 1 [← e]; exact neg_add_cancel a.2
    apply ha0
    rw [Submodule.mem_bot]
    exact Prod.ext haL (add_self_eq_zero.1 h2)

def cU : ℚˣ := -1

lemma cc : cU * cU = 1 := by ext; simp [cU]

def K5 : Subgroup ℚˣ where
  carrier := {g | g = 1 ∨ g = cU}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul cU)
    · exact Or.inr (mul_one cU)
    · exact Or.inl cc
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right cc)

theorem ex4b : ∃ (G : Type) (_ : Group G) (K : Subgroup G) (_ : IsHeckePair K),
    K ≠ ⊥ ∧ K ≠ ⊤ ∧ ∀ V : SmoothRep ℚ G K, ∃ V₁ V₂, IsSplitting V V₁ V₂ := by
  refine ⟨ℚˣ, inferInstance, K5, fun g => fin2 1 cU (fun _ hh => hh) _, ?_, ?_, fun V => ?_⟩
  · intro h
    have h1 : cU ∈ K5 := Or.inr rfl
    rw [h, Subgroup.mem_bot] at h1
    have := congrArg Units.val h1
    norm_num [cU] at this
  · intro h
    have h1 : Units.mk0 (2 : ℚ) two_ne_zero ∈ K5 := by rw [h]; exact Subgroup.mem_top _
    rcases h1 with h1 | h1 <;> (have := congrArg Units.val h1; norm_num [cU] at this)
  · have hK : ∀ h ∈ K5, h = 1 ∨ h = cU := fun _ hh => hh
    have act_c2 : ∀ v, V.act cU (V.act cU v) = v := fun v => by rw [← V.act_mul, cc, V.act_one]
    have hfixc : ∀ v, v ∈ V.fixedSubspace ↔ V.act cU v = v := fun v =>
      ⟨fun h => (fixE V).1 h cU (Or.inr rfl), fun h => (fixE V).2 fun g hg => by
        rcases hK g hg with rfl | rfl <;> first | exact V.act_one v | exact h⟩
    let V₁ : Subrep V := ⟨V.fixedSubspace, fun g v hv => (hfixc _).2 (by
      rw [← V.act_mul, mul_comm, V.act_mul, (hfixc v).1 hv])⟩
    have memV₂ : ∀ v, v ∈ LinearMap.ker ((tL V).lin cU + LinearMap.id) ↔
        V.act cU v + v = 0 := fun v => Iff.rfl
    let V₂ : Subrep V := ⟨LinearMap.ker ((tL V).lin cU + LinearMap.id), fun g v hv =>
      (memV₂ _).2 (by rw [← V.act_mul, mul_comm, V.act_mul, ← V.act_add, (memV₂ v).1 hv]; exact actZ V g)⟩
    have Z : ∀ v, V.act cU v = v → V.act cU v + v = 0 → v = 0 := fun v h1 h2 => by
      have : (2 : ℚ) • v = 0 := by rw [two_smul]; rwa [h1] at h2
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    refine ⟨V₁, V₂, ⟨Submodule.disjoint_def.2 fun v h1 h2 => Z v ((hfixc v).1 h1) ((memV₂ v).1 h2),
      codisjoint_iff.2 ?_⟩, T1b V₁ ?_, T2 V₂ fun v h2 h1 => Z v ((hfixc v).1 h1) ((memV₂ v).1 h2)⟩
    · rw [Submodule.eq_top_iff']
      intro v
      have hw1 : (2 : ℚ)⁻¹ • (v + V.act cU v) ∈ V₁.toSubmodule := (hfixc _).2 (by
        rw [V.act_smul, V.act_add, act_c2, add_comm])
      have hw2 : (2 : ℚ)⁻¹ • (v - V.act cU v) ∈ V₂.toSubmodule := (memV₂ _).2 (by
        rw [V.act_smul, actS, act_c2, ← smul_add, ← neg_sub v (V.act cU v), neg_add_cancel,
          smul_zero])
      have e : v = (2 : ℚ)⁻¹ • (v + V.act cU v) + (2 : ℚ)⁻¹ • (v - V.act cU v) := by
        rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero,
          ← two_smul ℚ v, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [e]; exact Submodule.add_mem_sup hw1 hw2
    · intro A' B' _ _ hlt hT
      obtain ⟨v, hvA, hvB⟩ := SetLike.exists_of_lt hlt
      refine ⟨v, hvA, hvB, fun h hh => ?_⟩
      show V.act h v - v ∈ B'
      rw [(fixE V).1 (hT hvA) h hh, sub_self]; exact B'.zero_mem

end P511632

theorem OMA.solution : type_of% @OMA.S_mo_511632.main := by
  refine ⟨fun V => ⟨P511632.part1a V, P511632.part1b V⟩, fun V V₁ V₂ hs => P511632.part2 V V₁ V₂ hs,
    fun hHK => ⟨P511632.part3a hHK, fun hc V hV => P511632.part3b hHK hc V hV,
      P511632.part3c hHK⟩, P511632.ex4a, P511632.ex4b⟩
