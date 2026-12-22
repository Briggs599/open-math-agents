import OMAStatements.S_mo_499544
import Mathlib

namespace OMA.mo_499544_proof

open OMA.S_mo_499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

theorem hom_ext {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y} {h h' : Hom F E}
    (H : ∀ x, h.val x = h'.val x) : h = h' :=
  Subtype.ext (LinearMap.ext H)

theorem eval_nsmul {F : FilteredFrobenius σ r X} {E : FilteredFrobenius σ r Y}
    (m : ℕ) (h : Hom F E) (x : X) : (m • h).val x = m • h.val x :=
  map_nsmul (homEval (F := F) (E := E) x) m h

theorem j_pow {p : ℕ} {A : FilteredFrobenius σ r Y} {D : FilteredFrobenius σ r Z}
    (P : PeriodMaps p A D) (n : ℕ) (a : Y) :
    p ^ n • (P.j n).val a = (P.j 0).val a := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_nsmul', P.transition n a, ih]

theorem lift {p : ℕ} {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
    {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D) (fs : ℕ → Hom F D)
    (hk : ∀ n, p ^ (n + 1) • fs n = 0) (ht : ∀ n, p • fs (n + 1) = fs n) :
    ∃ f : Hom F A, ∀ n, postcompose (P.j n) f = fs n := by
  have hex : ∀ x : X, ∃ a : Y, ∀ n, (P.j n).val a = (fs n).val x := by
    intro x
    refine P.complete (fun n => (fs n).val x) (fun n => ?_) (fun n => ?_)
    · show p ^ (n + 1) • (fs n).val x = 0
      calc p ^ (n + 1) • (fs n).val x = (p ^ (n + 1) • fs n).val x := (eval_nsmul _ _ _).symm
        _ = (0 : Hom F D).val x := by rw [hk n]
        _ = 0 := rfl
    · show p • (fs (n + 1)).val x = (fs n).val x
      calc p • (fs (n + 1)).val x = (p • fs (n + 1)).val x := (eval_nsmul _ _ _).symm
        _ = (fs n).val x := by rw [ht n]
  choose g hg using hex
  have hsep : ∀ a b : Y, (∀ n, (P.j n).val a = (P.j n).val b) → a = b :=
    fun a b h => P.separated (funext h)
  let gl : X →ₗ[R] Y :=
    { toFun := g
      map_add' := fun x y => hsep _ _ (fun n => by
        show (P.j n).val (g (x + y)) = (P.j n).val (g x + g y)
        rw [map_add, hg, hg, hg, map_add])
      map_smul' := fun c x => hsep _ _ (fun n => by
        show (P.j n).val (g (c • x)) = (P.j n).val (c • g x)
        rw [map_smul, hg, hg, map_smul]) }
  have hpres : Preserves F A gl := by
    intro i x
    have hmem : gl x ∈ A.fil i := P.fil_reflect i (gl x) (fun n => by
      obtain ⟨h1, -⟩ := (fs n).property i x
      rw [show (P.j n).val (gl x) = (fs n).val x from hg x n]
      exact h1)
    refine ⟨hmem, hsep _ _ (fun n => ?_)⟩
    obtain ⟨h2, h2e⟩ := (P.j n).property i ⟨gl x, hmem⟩
    obtain ⟨h3, h3e⟩ := (fs n).property i x
    have e1 : D.phi i ⟨(P.j n).val (gl x), h2⟩ = D.phi i ⟨(fs n).val x, h3⟩ :=
      congrArg (D.phi i) (Subtype.ext (hg x n))
    exact h2e.symm.trans (e1.trans (h3e.trans (hg (F.phi i x) n).symm))
  exact ⟨⟨gl, hpres⟩, fun n => hom_ext (fun x => hg x n)⟩

end OMA.mo_499544_proof

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  have hsurj : Function.Surjective (OMA.S_mo_499544.compare (F := F) P) := by
    intro t
    have ht0 : p • t.val = 0 := t.property
    classical
    let next : OMA.S_mo_499544.Hom F D → OMA.S_mo_499544.Hom F D := fun f =>
      if h : ∃ f', p • f' = f then Classical.choose h else 0
    have hnext : ∀ (n : ℕ) (f : OMA.S_mo_499544.Hom F D), p ^ (n + 1) • f = 0 →
        p • next f = f := by
      intro n f hf
      have hex := hExact n f hf
      have hnf : next f = Classical.choose hex := dif_pos hex
      rw [hnf]
      exact Classical.choose_spec hex
    let fs : ℕ → OMA.S_mo_499544.Hom F D := fun n => next^[n] t.val
    have hfs : ∀ n, fs (n + 1) = next (fs n) :=
      fun n => Function.iterate_succ_apply' next n t.val
    have hk : ∀ n, p ^ (n + 1) • fs n = 0 := by
      intro n
      induction n with
      | zero =>
        show p ^ (0 + 1) • t.val = 0
        rw [zero_add, pow_one]
        exact ht0
      | succ n ih => rw [hfs, pow_succ, mul_nsmul', hnext n (fs n) ih, ih]
    have ht : ∀ n, p • fs (n + 1) = fs n := fun n => by
      rw [hfs]
      exact hnext n (fs n) (hk n)
    obtain ⟨f, hf⟩ := OMA.mo_499544_proof.lift P fs hk ht
    refine ⟨f, Subtype.ext ?_⟩
    exact hf 0
  have hker : (OMA.S_mo_499544.timesNat p (OMA.S_mo_499544.Hom F A)).range =
      (OMA.S_mo_499544.compare (F := F) P).ker := by
    ext f
    constructor
    · intro hfr
      obtain ⟨g, rfl⟩ := AddMonoidHom.mem_range.mp hfr
      rw [AddMonoidHom.mem_ker]
      have hg : OMA.S_mo_499544.timesNat p (OMA.S_mo_499544.Hom F A) g = p • g := rfl
      rw [hg, map_nsmul]
      apply Subtype.ext
      show p • (OMA.S_mo_499544.compare (F := F) P g).val = 0
      exact (OMA.S_mo_499544.compare (F := F) P g).property
    · intro hf
      rw [AddMonoidHom.mem_ker] at hf
      have h0 : OMA.S_mo_499544.postcompose (F := F) (P.j 0) f = 0 := congrArg Subtype.val hf
      have hk : ∀ n, p ^ (n + 1) • OMA.S_mo_499544.postcompose (F := F) (P.j (n + 1)) f = 0 := by
        intro n
        apply OMA.mo_499544_proof.hom_ext
        intro x
        rw [OMA.mo_499544_proof.eval_nsmul]
        have h1 := OMA.mo_499544_proof.j_pow P (n + 1) (f.val x)
        have h2 : (OMA.S_mo_499544.postcompose (F := F) (P.j 0) f).val x = 0 := by
          rw [h0]
          try rfl
        exact h1.trans h2
      have ht : ∀ n, p • OMA.S_mo_499544.postcompose (F := F) (P.j (n + 1 + 1)) f =
          OMA.S_mo_499544.postcompose (F := F) (P.j (n + 1)) f := by
        intro n
        apply OMA.mo_499544_proof.hom_ext
        intro x
        rw [OMA.mo_499544_proof.eval_nsmul]
        exact P.transition (n + 1) (f.val x)
      obtain ⟨g, hg⟩ := OMA.mo_499544_proof.lift P
        (fun n => OMA.S_mo_499544.postcompose (F := F) (P.j (n + 1)) f) hk ht
      refine AddMonoidHom.mem_range.mpr ⟨g, ?_⟩
      show p • g = f
      apply OMA.mo_499544_proof.hom_ext
      intro x
      rw [OMA.mo_499544_proof.eval_nsmul]
      refine P.separated (funext fun n => ?_)
      show (P.j n).val (p • g.val x) = (P.j n).val (f.val x)
      have e : (P.j n).val (g.val x) = (P.j (n + 1)).val (f.val x) :=
        congrArg (fun h : OMA.S_mo_499544.Hom F D => h.val x) (hg n)
      rw [map_nsmul, e]
      exact P.transition n (f.val x)
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj), ?_, ?_⟩
  · intro f
    rfl
  · intro g f
    show OMA.S_mo_499544.compare (F := F) P
        (OMA.S_mo_499544.postcompose ⟨(gA g).toLinearMap, hA g⟩ f) =
      OMA.S_mo_499544.torsionPostcompose ⟨(gD g).toLinearMap, hD g⟩
        (OMA.S_mo_499544.compare (F := F) P f)
    apply Subtype.ext
    apply OMA.mo_499544_proof.hom_ext
    intro x
    exact hG 0 g (f.val x)
