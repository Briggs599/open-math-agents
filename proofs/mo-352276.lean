import OMAStatements.S_mo_352276
import Mathlib

/-! Own proof of mo-352276 (lane D188).
With `I = ker ε`: (1) `nilradical A = sInf {primes}`; (2) `⟦n, ψ⟧ ↦ ψ ∘ mk` is well defined and
injective by definition of the setoid, lands in set-theoretic points because `φ(x)^(n+1) = 0`
for `x ∈ I`, and is surjective because `I^m ≤ ker φ` for some `m` (finitely generated `I`, or
nilpotent nilradical), so `φ` factors through `B ⧸ I^(m+1)`; (4) `x - ε(x) ∈ I`. -/

namespace OMA.S_mo_352276.Proof

open OMA.S_mo_352276

universe u v w

section

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B] (ε : B →ₐ[R] R)

theorem part1 {A : Type w} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
      RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := by
  constructor
  · intro h x hx
    rw [Ideal.mem_comap, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    exact Ideal.mem_comap.1 (h p hp hx)
  · intro h p hp x hx
    have h1 := Ideal.mem_comap.1 (h hx)
    rw [nilradical_eq_sInf, Ideal.mem_sInf] at h1
    exact Ideal.mem_comap.2 (h1 hp)

theorem mem_set {A : Type w} [CommRing A] [Algebra R A] (n : ℕ)
    (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A) :
    ∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤
      p.comap (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))).toRingHom := by
  intro p hp x hx
  show (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) x ∈ p
  have hpow : x ^ (n + 1) ∈ RingHom.ker ε.toRingHom ^ (n + 1) := Ideal.pow_mem_pow hx (n + 1)
  have h0 : (ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) (x ^ (n + 1)) = 0 := by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 hpow,
      map_zero]
  rw [map_pow] at h0
  exact hp.mem_of_pow_mem (n + 1) (by rw [h0]; exact p.zero_mem)

/-- The comparison map from formal points to set-theoretic points. -/
def toSet (A : Type w) [CommRing A] [Algebra R A] :
    FormalCompPt R B ε A → SetTheoreticPt R B ε A :=
  Quotient.lift
    (fun y => ⟨y.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (y.1 + 1))),
      mem_set ε y.1 y.2⟩)
    (fun _ _ h => Subtype.ext h)

theorem toSet_inj (A : Type w) [CommRing A] [Algebra R A] :
    Function.Injective (toSet ε A) := by
  intro a b h
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound (congrArg Subtype.val h)

theorem toSet_surj (A : Type w) [CommRing A] [Algebra R A]
    (hc : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    Function.Surjective (toSet ε A) := by
  rintro ⟨φ, hφ⟩
  have hI : RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := (part1 ε φ).1 hφ
  have hk : ∃ m : ℕ, RingHom.ker ε.toRingHom ^ m ≤ RingHom.ker φ.toRingHom := by
    rcases hc with hfg | hnil
    · refine Ideal.exists_pow_le_of_le_radical_of_fg (fun x hx => ?_) hfg
      have h1 : φ x ∈ nilradical A := Ideal.mem_comap.1 (hI hx)
      obtain ⟨k, hk⟩ := (mem_nilradical.1 h1)
      exact ⟨k, by rw [RingHom.mem_ker, map_pow]; exact hk⟩
    · obtain ⟨N, hN⟩ := hnil
      refine ⟨N, fun x hx => ?_⟩
      have h1 : Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom) ≤ nilradical A :=
        Ideal.map_le_iff_le_comap.2 hI
      have h2 : Ideal.map φ.toRingHom (RingHom.ker ε.toRingHom ^ N) ≤ nilradical A ^ N := by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono h1 N
      have h3 : φ.toRingHom x ∈ nilradical A ^ N := h2 (Ideal.mem_map_of_mem _ hx)
      rw [hN] at h3
      exact RingHom.mem_ker.2 (Ideal.mem_bot.1 h3)
  obtain ⟨m, hm⟩ := hk
  have hm' : RingHom.ker ε.toRingHom ^ (m + 1) ≤ RingHom.ker φ.toRingHom :=
    (Ideal.pow_le_pow_right (Nat.le_succ m)).trans hm
  refine ⟨Quotient.mk _ ⟨m, Ideal.Quotient.liftₐ _ φ (fun a ha => RingHom.mem_ker.1 (hm' ha))⟩, ?_⟩
  exact Subtype.ext (Ideal.Quotient.liftₐ_comp _ φ _)

theorem equivPts (A : Type w) [CommRing A] [Algebra R A]
    (hc : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    ∃ e : FormalCompPt R B ε A ≃ SetTheoreticPt R B ε A,
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) :=
  ⟨Equiv.ofBijective (toSet ε A) ⟨toSet_inj ε A, toSet_surj ε A hc⟩, fun _ _ => rfl⟩

end

theorem main_proof :
    ∀ {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
      (ε : B →ₐ[R] R),
    (∀ {A : Type w} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A),
      (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
        RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A],
      (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A) →
      ∃ e : FormalCompPt R B ε A ≃ SetTheoreticPt R B ε A,
        (∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
          (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
            ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))))) ∧
    (∀ {A A' : Type w} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
      (f : A →ₐ[R] A') (φ : SetTheoreticPt R B ε A),
      ∀ p : Ideal A', p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap (f.comp φ.1).toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A] (J : Ideal A) (φ : B →ₐ[R] A),
      (Ideal.Quotient.mkₐ R J).comp φ =
        (Ideal.Quotient.mkₐ R J).comp ((Algebra.ofId R A).comp ε) ↔
        RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A] (J : Ideal A),
      IsNilpotent J → nilradical A ≤ J →
      ∃ eJ : FormalCompPt R B ε A ≃ { φ : B →ₐ[R] A // RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom },
        ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
          (eJ (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
            ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) := by
  intro R B _ _ _ ε
  refine ⟨fun φ => part1 ε φ, fun hc => equivPts ε _ hc, ?_, ?_, ?_⟩
  · intro A A' _ _ _ _ f φ p hp x hx
    haveI := hp
    exact φ.2 (p.comap f.toRingHom) inferInstance hx
  · intro A _ _ J φ
    constructor
    · intro h x hx
      have h1 := AlgHom.congr_fun h x
      have hε : ε x = 0 := RingHom.mem_ker.1 hx
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply, hε,
        map_zero] at h1
      exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    · intro h
      refine AlgHom.ext fun x => ?_
      have hy : x - algebraMap R B (ε x) ∈ RingHom.ker ε.toRingHom := by
        rw [RingHom.mem_ker]
        show ε (x - algebraMap R B (ε x)) = 0
        rw [map_sub, AlgHom.commutes]
        exact sub_self _
      have hJ : φ (x - algebraMap R B (ε x)) ∈ J := Ideal.mem_comap.1 (h hy)
      rw [map_sub, AlgHom.commutes] at hJ
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply]
      exact Ideal.Quotient.eq.2 hJ
  · intro A _ _ J hJ hnJ
    have hJle : J ≤ nilradical A := by
      intro x hx
      obtain ⟨N, hN⟩ := hJ
      refine mem_nilradical.2 ⟨N, ?_⟩
      have := Ideal.pow_mem_pow hx N
      rw [hN] at this
      exact (Submodule.mem_bot A).1 this
    have hEq : J = nilradical A := le_antisymm hJle hnJ
    have hc : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A) := Or.inr (hEq ▸ hJ)
    obtain ⟨e, he⟩ := equivPts ε A hc
    refine ⟨e.trans (Equiv.subtypeEquivRight fun φ => ?_), fun n ψ => he n ψ⟩
    rw [part1 ε φ, hEq]

end OMA.S_mo_352276.Proof

theorem OMA.solution : type_of% @OMA.S_mo_352276.main :=
  OMA.S_mo_352276.Proof.main_proof
