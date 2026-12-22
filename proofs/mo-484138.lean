import OMAStatements.S_mo_484138
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Ring.Subring.Basic

open OMA.S_mo_484138

namespace D219M4841

section T
variable {A : Type} [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)

theorem tr_neg {n : ℤ} (h : n < 0) (x : A) : x ∈ truncLe0 A gr d n ↔ x ∈ gr n := by
  unfold truncLe0; rw [if_pos h]

theorem tr_zero (x : A) : x ∈ truncLe0 A gr d 0 ↔ x ∈ gr 0 ∧ d x = 0 := by
  unfold truncLe0; rw [if_neg (lt_irrefl 0), if_pos rfl]; exact Iff.rfl

theorem tr_pos {n : ℤ} (h : 0 < n) (x : A) : x ∈ truncLe0 A gr d n ↔ x = 0 := by
  unfold truncLe0; rw [if_neg (by omega), if_neg (by omega)]; exact AddSubgroup.mem_bot

theorem tr_le {n : ℤ} (x : A) (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  rcases lt_trichotomy n 0 with h | h | h
  · exact (tr_neg gr d h x).mp hx
  · subst h; exact ((tr_zero gr d x).mp hx).1
  · rw [(tr_pos gr d h x).mp hx]; exact zero_mem _

theorem gidx {m n : ℤ} (e : m = n) {x : A} (h : x ∈ gr m) : x ∈ gr n := e ▸ h

variable {gr d}

theorem d_one (hdg : IsDGAlgebra A gr d) : d 1 = 0 := by
  have h := hdg.2.2.2.2 0 1 1 hdg.1
  rw [mul_one, if_pos (by decide), one_mul, mul_one] at h
  have h2 : d 1 + d 1 = d 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem leib0 (hdg : IsDGAlgebra A gr d) (a b : A) (ha : a ∈ gr 0) : d (a * b) = d a * b + a * d b := by
  rw [hdg.2.2.2.2 0 a b ha, if_pos (by decide)]

theorem leibm1 (hdg : IsDGAlgebra A gr d) (a b : A) (ha : a ∈ gr (-1)) : d (a * b) = d a * b - a * d b := by
  rw [hdg.2.2.2.2 (-1) a b ha, if_neg (by decide), sub_eq_add_neg]

theorem trunc_dg (hdg : IsDGAlgebra A gr d) : IsDGAlgebra A (truncLe0 A gr d) d := by
  obtain ⟨h1, hmul, hdd, hdeg, hleib⟩ := hdg
  have hdg' : IsDGAlgebra A gr d := ⟨h1, hmul, hdd, hdeg, hleib⟩
  refine ⟨(tr_zero gr d 1).mpr ⟨h1, d_one hdg'⟩, ?_, hdd, ?_, ?_⟩
  · intro m n a b ha hb
    rcases lt_trichotomy m 0 with hm | hm | hm
    · rcases lt_trichotomy n 0 with hn | hn | hn
      · exact (tr_neg gr d (by omega) _).mpr (hmul m n a b ((tr_neg gr d hm a).mp ha) ((tr_neg gr d hn b).mp hb))
      · subst hn
        have hb' := ((tr_zero gr d b).mp hb).1
        rw [add_zero]
        exact (tr_neg gr d hm _).mpr (gidx gr (add_zero m) (hmul m 0 a b ((tr_neg gr d hm a).mp ha) hb'))
      · rw [(tr_pos gr d hn b).mp hb, mul_zero]; exact zero_mem _
    · subst hm
      rcases lt_trichotomy n 0 with hn | hn | hn
      · have ha' := ((tr_zero gr d a).mp ha).1
        rw [zero_add]
        exact (tr_neg gr d hn _).mpr (gidx gr (zero_add n) (hmul 0 n a b ha' ((tr_neg gr d hn b).mp hb)))
      · subst hn
        have ha' := (tr_zero gr d a).mp ha
        have hb' := (tr_zero gr d b).mp hb
        rw [add_zero]
        refine (tr_zero gr d _).mpr ⟨gidx gr (add_zero 0) (hmul 0 0 a b ha'.1 hb'.1), ?_⟩
        rw [leib0 hdg' a b ha'.1, ha'.2, hb'.2, zero_mul, mul_zero, add_zero]
      · rw [(tr_pos gr d hn b).mp hb, mul_zero]; exact zero_mem _
    · rw [(tr_pos gr d hm a).mp ha, zero_mul]; exact zero_mem _
  · intro n x hx
    rcases lt_trichotomy n (-1) with hn | hn | hn
    · exact (tr_neg gr d (by omega) _).mpr (hdeg n x ((tr_neg gr d (by omega) x).mp hx))
    · subst hn
      have e : (-1 : ℤ) + 1 = 0 := by decide
      rw [e]
      exact (tr_zero gr d _).mpr ⟨gidx gr e (hdeg (-1) x ((tr_neg gr d (by decide) x).mp hx)), hdd x⟩
    · rcases lt_trichotomy n 0 with h0 | h0 | h0
      · omega
      · subst h0
        rw [((tr_zero gr d x).mp hx).2]
        exact zero_mem _
      · rw [(tr_pos gr d h0 x).mp hx, map_zero]
        exact zero_mem _
  · intro m a b ha
    rcases lt_trichotomy m 0 with hm | hm | hm
    · exact hleib m a b ((tr_neg gr d hm a).mp ha)
    · subst hm; exact hleib 0 a b ((tr_zero gr d a).mp ha).1
    · rw [(tr_pos gr d hm a).mp ha]; simp

/-! the quotient H0 = Z0 / d(gr(-1)) -/
def Bp (gr : ℤ → AddSubgroup A) (d : A →+ A) (x : A) : Prop := ∃ y, y ∈ gr (-1) ∧ d y = x

theorem B_zero : Bp gr d 0 := ⟨0, zero_mem _, map_zero d⟩
theorem B_add {x y : A} (hx : Bp gr d x) (hy : Bp gr d y) : Bp gr d (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, add_mem ha hb, map_add d a b⟩
theorem B_neg {x : A} (hx : Bp gr d x) : Bp gr d (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, neg_mem ha, map_neg d a⟩
theorem B_sub {x y : A} (hx : Bp gr d x) (hy : Bp gr d y) : Bp gr d (x - y) := by
  rw [sub_eq_add_neg]; exact B_add hx (B_neg hy)
theorem B_nsmul (n : ℕ) {x : A} (hx : Bp gr d x) : Bp gr d (n • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨n • a, nsmul_mem ha n, map_nsmul d n a⟩
theorem B_zsmul (n : ℤ) {x : A} (hx : Bp gr d x) : Bp gr d (n • x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨n • a, zsmul_mem ha n, map_zsmul d n a⟩

def Z0 (hdg : IsDGAlgebra A gr d) : Subring A where
  carrier := {x | x ∈ gr 0 ∧ d x = 0}
  mul_mem' {a b} ha hb := ⟨gidx gr (add_zero 0) (hdg.2.1 0 0 a b ha.1 hb.1), by
    rw [leib0 hdg a b ha.1, ha.2, hb.2, zero_mul, mul_zero, add_zero]⟩
  one_mem' := ⟨hdg.1, d_one hdg⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, map_zero d⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩

theorem B_mul_left (hdg : IsDGAlgebra A gr d) (z : A) (hz : z ∈ gr 0 ∧ d z = 0) {x : A} (hx : Bp gr d x) :
    Bp gr d (z * x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨z * y, gidx gr (zero_add (-1)) (hdg.2.1 0 (-1) z y hz.1 hy), ?_⟩
  rw [leib0 hdg z y hz.1, hz.2, zero_mul, zero_add]

theorem B_mul_right (hdg : IsDGAlgebra A gr d) (z : A) (hz : z ∈ gr 0 ∧ d z = 0) {x : A} (hx : Bp gr d x) :
    Bp gr d (x * z) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y * z, gidx gr (add_zero (-1)) (hdg.2.1 (-1) 0 y z hy hz.1), ?_⟩
  rw [leibm1 hdg y z hy, hz.2, mul_zero, sub_zero]

def setoidZ (hdg : IsDGAlgebra A gr d) : Setoid (Z0 hdg) where
  r a b := Bp gr d ((a : A) - (b : A))
  iseqv := ⟨fun a => by rw [sub_self]; exact B_zero,
    fun {a b} h => by rw [← neg_sub]; exact B_neg h,
    fun {a b c} h1 h2 => by rw [← sub_add_sub_cancel]; exact B_add h1 h2⟩

variable (hdg : IsDGAlgebra A gr d)

theorem r_mul {a1 a2 b1 b2 : Z0 hdg} (ha : (setoidZ hdg).r a1 a2) (hb : (setoidZ hdg).r b1 b2) :
    (setoidZ hdg).r (a1 * b1) (a2 * b2) := by
  show Bp gr d ((a1 : A) * b1 - (a2 : A) * b2)
  have e : (a1 : A) * b1 - (a2 : A) * b2 = ((a1 : A) - a2) * b1 + (a2 : A) * ((b1 : A) - b2) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [e]
  exact B_add (B_mul_right hdg _ b1.2 ha) (B_mul_left hdg _ a2.2 hb)

def HQ := Quotient (setoidZ hdg)

instance : Zero (HQ hdg) := ⟨Quotient.mk _ 0⟩
instance : One (HQ hdg) := ⟨Quotient.mk _ 1⟩
instance : Add (HQ hdg) := ⟨Quotient.map₂ (· + ·) (fun a1 a2 ha b1 b2 hb => by
  show Bp gr d (((a1 : A) + b1) - ((a2 : A) + b2))
  have e : ((a1 : A) + b1) - ((a2 : A) + b2) = ((a1 : A) - a2) + ((b1 : A) - b2) := by grind
  rw [e]; exact B_add ha hb)⟩
instance : Mul (HQ hdg) := ⟨Quotient.map₂ (· * ·) (fun _ _ ha _ _ hb => r_mul hdg ha hb)⟩
instance : Neg (HQ hdg) := ⟨Quotient.map (fun a => -a) (fun a1 a2 ha => by
  show Bp gr d (-(a1 : A) - -(a2 : A))
  have e : -(a1 : A) - -(a2 : A) = -((a1 : A) - a2) := by grind
  rw [e]; exact B_neg ha)⟩
instance : Sub (HQ hdg) := ⟨Quotient.map₂ (· - ·) (fun a1 a2 ha b1 b2 hb => by
  show Bp gr d (((a1 : A) - b1) - ((a2 : A) - b2))
  have e : ((a1 : A) - b1) - ((a2 : A) - b2) = ((a1 : A) - a2) - ((b1 : A) - b2) := by grind
  rw [e]; exact B_sub ha hb)⟩
instance : SMul ℕ (HQ hdg) := ⟨fun n => Quotient.map (fun a => n • a) (fun a1 a2 ha => by
  show Bp gr d (n • (a1 : A) - n • (a2 : A))
  rw [← smul_sub]; exact B_nsmul n ha)⟩
instance : SMul ℤ (HQ hdg) := ⟨fun n => Quotient.map (fun a => n • a) (fun a1 a2 ha => by
  show Bp gr d (n • (a1 : A) - n • (a2 : A))
  rw [← smul_sub]; exact B_zsmul n ha)⟩
theorem r_pow (n : ℕ) {a b : Z0 hdg} (h : (setoidZ hdg).r a b) : (setoidZ hdg).r (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (setoidZ hdg).iseqv.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact r_mul hdg ih h
instance : Pow (HQ hdg) ℕ := ⟨fun q n => Quotient.map (fun a => a ^ n) (fun _ _ h => r_pow hdg n h) q⟩
instance : NatCast (HQ hdg) := ⟨fun n => Quotient.mk _ n⟩
instance : IntCast (HQ hdg) := ⟨fun n => Quotient.mk _ n⟩

instance ringHQ : Ring (HQ hdg) :=
  Function.Surjective.ring (Quotient.mk (setoidZ hdg)) Quotient.mk_surjective rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl)

def piQ : Z0 hdg →+* HQ hdg where
  toFun := Quotient.mk _
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end T

theorem part1 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hdg : IsDGAlgebra A gr d) (hac : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    IsDGAlgebra A (truncLe0 A gr d) d ∧
    IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
    (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
    ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
      (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
      (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
        ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
      (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
      (∀ h : H0, ∃ x : Z0, π x = h) ∧
      (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
        IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  refine ⟨trunc_dg hdg, ⟨fun n x hx => tr_le gr d x hx, fun x => rfl⟩, fun n => ⟨?_, ?_⟩,
    Z0 hdg, HQ hdg, ringHQ hdg, piQ hdg, fun x => (tr_zero gr d x).symm, ?_, ?_, ?_, ?_⟩
  · intro x hx _ ⟨y', hy', he⟩
    rcases lt_trichotomy n 0 with hn | hn | hn
    · exact ⟨y', (tr_neg gr d (by omega) _).mpr hy', he⟩
    · subst hn; exact ⟨y', (tr_neg gr d (by decide) _).mpr hy', he⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, (tr_pos gr d hn x).mp hx]
  · intro x' hx' hdx'
    rcases lt_trichotomy n 0 with hn | hn | hn
    · exact ⟨x', (tr_neg gr d hn _).mpr hx', hdx', 0, zero_mem _, by rw [RingHom.id_apply, sub_self, map_zero]⟩
    · subst hn
      exact ⟨x', (tr_zero gr d _).mpr ⟨hx', hdx'⟩, hdx', 0, zero_mem _, by rw [RingHom.id_apply, sub_self, map_zero]⟩
    · obtain ⟨y, hy, hdy⟩ := hac n (by omega) x' hx' hdx'
      exact ⟨0, zero_mem _, map_zero d, y, hy, by rw [map_zero, sub_zero, hdy]⟩
  · intro x y hy
    have hdy : d y ∈ gr 0 := gidx gr (by decide) (hdg.2.2.2.1 (-1) y hy)
    refine ⟨⟨d y, hdy, hdg.2.2.1 y⟩, rfl, Quotient.sound ?_⟩
    show Bp gr d (((x : A) + d y) - (x : A))
    rw [add_sub_cancel_left]
    exact ⟨y, hy, rfl⟩
  · intro x hx
    have h := Quotient.exact hx
    have h' : Bp gr d ((x : A) - ((0 : Z0 hdg) : A)) := h
    rw [ZeroMemClass.coe_zero, sub_zero] at h'
    exact h'
  · intro h
    exact Quotient.inductionOn h (fun x => ⟨x, rfl⟩)
  · intro n hn
    refine ⟨fun x hx hdx => ?_, fun x hx _ => ?_⟩
    · rcases lt_trichotomy n 0 with h | h | h
      · obtain ⟨y, hy, hdy⟩ := hac n hn x ((tr_neg gr d h x).mp hx) hdx
        exact ⟨y, (tr_neg gr d (by omega) y).mpr hy, hdy⟩
      · exact absurd h hn
      · refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, (tr_pos gr d h x).mp hx]
    · have hx0 : x = 0 := by
        unfold concDeg0 at hx
        rw [if_neg hn] at hx
        exact AddSubgroup.mem_bot.mp hx
      exact ⟨0, zero_mem _, by rw [hx0]; rfl⟩

theorem part2 : ∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
       IsDGAlgebra A gr d ∧
       ¬ IsSubAcyclicAt A gr d 1 ∧
       ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
         IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
         ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1 := by
  refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ⟨AddSubgroup.mem_top _, fun _ _ _ _ _ _ => AddSubgroup.mem_top _,
    fun _ => rfl, fun _ _ _ => AddSubgroup.mem_top _, fun m a b _ => by simp⟩, ?_, ?_⟩
  · intro h
    obtain ⟨y, _, hy⟩ := h 1 (AddSubgroup.mem_top _) rfl
    simp at hy
  · intro H0 _ φ hφ hiso
    have hφ1 : φ 1 = 0 := by
      have := hφ.1 1 1 (AddSubgroup.mem_top _)
      unfold concDeg0 at this
      rw [if_neg (by decide)] at this
      exact AddSubgroup.mem_bot.mp this
    obtain ⟨y, _, hy⟩ := hiso.1 1 (AddSubgroup.mem_top _) rfl ⟨0, zero_mem _, by rw [hφ1]; rfl⟩
    simp at hy

theorem part3 (R : Type) [CommRing R] (B C : ℤ → Type)
       [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
       [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
       (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
       (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
       (p : ∀ n : ℤ, B n →ₗ[R] C n)
       (σ : ∀ n : ℤ, C n →ₗ[R] B n)
       (hB : ∀ n (x : B n), dB (n + 1) (dB n x) = 0)
       (hC : ∀ n (x : C n), dC (n + 1) (dC n x) = 0)
       (hp : ∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x))
       (hps : ∀ n (c : C n), p n (σ n c) = c)
       (hcon : IsContractible R C dC) :
       (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
       ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
         (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
         (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c)) := by
  obtain ⟨s, hs⟩ := hcon
  refine ⟨fun n c hc => ⟨s n c, by have := hs n c; rw [hc, map_zero, add_zero] at this; exact this⟩,
    fun n => (dB n).comp ((σ n).comp (s n)) + (σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))), ?_, ?_⟩
  · intro n c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hp, hps]
    exact hs n c
  · intro n c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hB, hC, map_zero, zero_add, add_zero]

end D219M4841

theorem OMA.solution : type_of% @OMA.S_mo_484138.main :=
  ⟨fun A _ gr d hdg hac => D219M4841.part1 A gr d hdg hac, D219M4841.part2,
    fun R _ B C _ _ _ _ dB dC p σ hB hC hp hps hcon => D219M4841.part3 R B C dB dC p σ hB hC hp hps hcon⟩
