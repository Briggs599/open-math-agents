import OMAStatements.S_mo_277157

namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Own proof of mo-277157 (lane D160). Part 1: `F_2`-vector counting. -/

theorem vecAdd_comm {d : Nat} (u v : Vec d) : vecAdd u v = vecAdd v u := by
  funext i; simp only [vecAdd]; cases u i <;> cases v i <;> rfl

theorem vecAdd_assoc {d : Nat} (u v w : Vec d) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; simp only [vecAdd]; cases u i <;> cases v i <;> cases w i <;> rfl

theorem vecAdd_self {d : Nat} (u : Vec d) : vecAdd u u = vecZero d := by
  funext i; simp only [vecAdd, vecZero]; cases u i <;> rfl

theorem vecAdd_zero {d : Nat} (u : Vec d) : vecAdd u (vecZero d) = u := by
  funext i; simp only [vecAdd, vecZero]; cases u i <;> rfl

theorem zero_vecAdd {d : Nat} (u : Vec d) : vecAdd (vecZero d) u = u := by
  funext i; simp only [vecAdd, vecZero]; cases u i <;> rfl

theorem vecAdd_cancel {d : Nat} (u v : Vec d) : vecAdd (vecAdd u v) v = u := by
  rw [vecAdd_assoc, vecAdd_self, vecAdd_zero]

theorem lin_zero {d e : Nat} {f : Vec d → Vec e} (hf : IsF2Linear f) : f (vecZero d) = vecZero e := by
  have h := hf (vecZero d) (vecZero d)
  rw [vecAdd_self, vecAdd_self] at h
  exact h

/-- Tail of a vector. -/
def vtail {d : Nat} (v : Vec (d + 1)) : Vec d := fun i => v i.succ

theorem vecCons_eta {d : Nat} (v : Vec (d + 1)) : vecCons (v ⟨0, Nat.zero_lt_succ d⟩) (vtail v) = v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => rfl

theorem vecCons_add {d : Nat} (a b : Bool) (u v : Vec d) :
    vecAdd (vecCons a u) (vecCons b v) = vecCons (xor a b) (vecAdd u v) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => rfl

theorem vecCons_zero {d : Nat} : vecCons false (vecZero d) = vecZero (d + 1) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, hk⟩ => rfl

theorem vecEq_iff : ∀ {d : Nat} (u v : Vec d), vecEq u v = true ↔ u = v
  | 0, u, v => by
    simp only [vecEq, true_iff]
    funext i; exact Fin.elim0 i
  | d + 1, u, v => by
    simp only [vecEq, Bool.and_eq_true, beq_iff_eq]
    rw [vecEq_iff]
    constructor
    · rintro ⟨h0, h1⟩
      rw [← vecCons_eta u, ← vecCons_eta v]
      show vecCons _ (vtail u) = vecCons _ (vtail v)
      rw [h0]
      exact congrArg _ h1
    · rintro rfl; exact ⟨rfl, rfl⟩

theorem vecEq_cons {d : Nat} (u : Vec (d + 1)) (b : Bool) (w : Vec d) :
    vecEq u (vecCons b w) = ((u ⟨0, Nat.zero_lt_succ d⟩ == b) && vecEq (vtail u) w) := rfl

theorem vecEq_self {d : Nat} (u : Vec d) : vecEq u u = true := (vecEq_iff u u).2 rfl

theorem existsVec_iff : ∀ {d : Nat} (P : Vec d → Bool), existsVec d P = true ↔ ∃ v, P v = true
  | 0, P => by
    simp only [existsVec]
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨v, hv⟩
      have : v = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
      rw [this] at hv; exact hv
  | d + 1, P => by
    simp only [existsVec, Bool.or_eq_true]
    rw [existsVec_iff, existsVec_iff]
    constructor
    · rintro (⟨v, hv⟩ | ⟨v, hv⟩)
      · exact ⟨_, hv⟩
      · exact ⟨_, hv⟩
    · rintro ⟨v, hv⟩
      rw [← vecCons_eta v] at hv
      cases h : v ⟨0, Nat.zero_lt_succ d⟩
      · rw [h] at hv; exact Or.inl ⟨_, hv⟩
      · rw [h] at hv; exact Or.inr ⟨_, hv⟩

theorem countVec_congr {d : Nat} {P Q : Vec d → Bool} (h : ∀ v, P v = Q v) :
    countVec d P = countVec d Q := by
  have : P = Q := funext h
  rw [this]

theorem countVec_le : ∀ {d : Nat} {P Q : Vec d → Bool}, (∀ v, P v = true → Q v = true) →
    countVec d P ≤ countVec d Q
  | 0, P, Q, h => by
    simp only [countVec]
    cases hP : P (fun i => Fin.elim0 i)
    · simp
    · rw [h _ hP]; simp
  | d + 1, P, Q, h => by
    simp only [countVec]
    exact Nat.add_le_add (countVec_le (fun v hv => h _ hv)) (countVec_le (fun v hv => h _ hv))

theorem countVec_false : ∀ (d : Nat), countVec d (fun _ => false) = 0
  | 0 => rfl
  | d + 1 => by simp only [countVec, countVec_false d]

theorem countVec_true : ∀ (d : Nat), countVec d (fun _ => true) = 2 ^ d
  | 0 => rfl
  | d + 1 => by simp only [countVec, countVec_true d]; rw [Nat.pow_succ]; omega

theorem countVec_zero_of {d : Nat} {P : Vec d → Bool} (h : ∀ v, P v = false) :
    countVec d P = 0 := by
  rw [countVec_congr h, countVec_false]

theorem countVec_translate : ∀ {d : Nat} (P : Vec d → Bool) (u : Vec d),
    countVec d (fun v => P (vecAdd v u)) = countVec d P
  | 0, P, u => by
    have : vecAdd (fun i => Fin.elim0 i) u = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    simp only [countVec, this]
  | d + 1, P, u => by
    simp only [countVec]
    rw [← vecCons_eta u]
    simp only [vecCons_add]
    have h1 := countVec_translate (fun w => P (vecCons (xor false (u ⟨0, Nat.zero_lt_succ d⟩)) w)) (vtail u)
    have h2 := countVec_translate (fun w => P (vecCons (xor true (u ⟨0, Nat.zero_lt_succ d⟩)) w)) (vtail u)
    rw [h1, h2]
    cases u ⟨0, Nat.zero_lt_succ d⟩
    · rfl
    · simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
      omega

theorem countVec_split : ∀ {d : Nat} (P Q : Vec d → Bool),
    countVec d P = countVec d (fun v => P v && Q v) + countVec d (fun v => P v && !Q v)
  | 0, P, Q => by
    simp only [countVec]
    rcases Bool.eq_false_or_eq_true (P (fun i => Fin.elim0 i)) with h | h <;>
      rcases Bool.eq_false_or_eq_true (Q (fun i => Fin.elim0 i)) with h' | h' <;> simp [h, h']
  | d + 1, P, Q => by
    simp only [countVec]
    rw [countVec_split (fun v => P (vecCons false v)) (fun v => Q (vecCons false v)),
      countVec_split (fun v => P (vecCons true v)) (fun v => Q (vecCons true v))]
    omega

theorem countVec_or_le : ∀ {d : Nat} (P Q : Vec d → Bool),
    countVec d (fun v => P v || Q v) ≤ countVec d P + countVec d Q
  | 0, P, Q => by
    simp only [countVec]
    rcases Bool.eq_false_or_eq_true (P (fun i => Fin.elim0 i)) with h | h <;>
      rcases Bool.eq_false_or_eq_true (Q (fun i => Fin.elim0 i)) with h' | h' <;> simp [h, h']
  | d + 1, P, Q => by
    simp only [countVec]
    have h1 := countVec_or_le (fun v => P (vecCons false v)) (fun v => Q (vecCons false v))
    have h2 := countVec_or_le (fun v => P (vecCons true v)) (fun v => Q (vecCons true v))
    omega

/-- Sum of a `Nat`-valued function over `F_2^d`. -/
def sumVec : ∀ (d : Nat), (Vec d → Nat) → Nat
  | 0, g => g (fun i => Fin.elim0 i)
  | d + 1, g => sumVec d (fun v => g (vecCons false v)) + sumVec d (fun v => g (vecCons true v))

theorem sumVec_congr : ∀ {d : Nat} {g h : Vec d → Nat}, (∀ v, g v = h v) → sumVec d g = sumVec d h
  | 0, g, h, H => by simp only [sumVec]; exact H _
  | d + 1, g, h, H => by
    simp only [sumVec]
    rw [sumVec_congr (fun v => H (vecCons false v)), sumVec_congr (fun v => H (vecCons true v))]

theorem sumVec_ite : ∀ {d : Nat} (P : Vec d → Bool) (m : Nat),
    sumVec d (fun v => if P v = true then m else 0) = m * countVec d P
  | 0, P, m => by
    simp only [sumVec, countVec]
    cases P (fun i => Fin.elim0 i) <;> simp
  | d + 1, P, m => by
    simp only [sumVec, countVec]
    rw [sumVec_ite (fun v => P (vecCons false v)) m, sumVec_ite (fun v => P (vecCons true v)) m,
      Nat.mul_add]

/-- Fibre decomposition of a count along any map. -/
theorem count_fibres : ∀ {e : Nat} {d : Nat} (P : Vec d → Bool) (f : Vec d → Vec e),
    countVec d P = sumVec e (fun w => countVec d (fun v => P v && vecEq (f v) w))
  | 0, d, P, f => by
    simp only [sumVec, vecEq, Bool.and_true]
  | e + 1, d, P, f => by
    simp only [sumVec]
    rw [countVec_split P (fun v => f v ⟨0, Nat.zero_lt_succ e⟩ == false)]
    rw [count_fibres (fun v => P v && (f v ⟨0, Nat.zero_lt_succ e⟩ == false)) (fun v => vtail (f v)),
      count_fibres (fun v => P v && !(f v ⟨0, Nat.zero_lt_succ e⟩ == false)) (fun v => vtail (f v))]
    congr 1
    · apply sumVec_congr; intro w
      apply countVec_congr; intro v
      rw [vecEq_cons]
      cases P v <;> cases f v ⟨0, Nat.zero_lt_succ e⟩ <;> simp
    · apply sumVec_congr; intro w
      apply countVec_congr; intro v
      rw [vecEq_cons]
      cases P v <;> cases f v ⟨0, Nat.zero_lt_succ e⟩ <;> simp

/-- A subspace of `F_2^d` given by a Boolean predicate. -/
def IsSub (d : Nat) (S : Vec d → Bool) : Prop :=
  S (vecZero d) = true ∧ ∀ u v, S u = true → S v = true → S (vecAdd u v) = true

theorem sub_add_iff {d : Nat} {S : Vec d → Bool} (hS : IsSub d S) {u : Vec d} (hu : S u = true)
    (v : Vec d) : S (vecAdd v u) = S v := by
  cases h : S v
  · cases h' : S (vecAdd v u)
    · rfl
    · have := hS.2 _ _ h' hu
      rw [vecAdd_cancel] at this
      rw [this] at h; exact absurd h (by simp)
  · exact hS.2 _ _ h hu

/-- Subspace counts are powers of two. -/
theorem sub_pow2 : ∀ {d : Nat} {S : Vec d → Bool}, IsSub d S → ∃ k, countVec d S = 2 ^ k
  | 0, S, hS => by
    refine ⟨0, ?_⟩
    simp only [countVec]
    have : (fun i => Fin.elim0 i : Vec 0) = vecZero 0 := funext fun i => Fin.elim0 i
    rw [this, hS.1]; rfl
  | d + 1, S, hS => by
    have hS0 : IsSub d (fun v => S (vecCons false v)) := by
      refine ⟨?_, fun u v hu hv => ?_⟩
      · show S (vecCons false (vecZero d)) = true
        rw [vecCons_zero]; exact hS.1
      · have := hS.2 _ _ hu hv
        rw [vecCons_add] at this; exact this
    obtain ⟨k, hk⟩ := sub_pow2 hS0
    simp only [countVec]
    rw [hk]
    by_cases hex : ∃ u, S (vecCons true u) = true
    · obtain ⟨u, hu⟩ := hex
      refine ⟨k + 1, ?_⟩
      have : countVec d (fun v => S (vecCons true v)) = countVec d (fun v => S (vecCons false v)) := by
        rw [← countVec_translate (fun v => S (vecCons true v)) u]
        apply countVec_congr; intro v
        have h1 := sub_add_iff hS hu (vecCons false v)
        rw [vecCons_add] at h1
        simp only [Bool.xor_false, Bool.false_xor] at h1
        exact h1
      rw [this, hk, Nat.pow_succ]; omega
    · refine ⟨k, ?_⟩
      have : countVec d (fun v => S (vecCons true v)) = 0 := by
        apply countVec_zero_of; intro v
        cases h : S (vecCons true v)
        · rfl
        · exact absurd ⟨v, h⟩ hex
      rw [this]; omega

/-- Kernel–image count for a linear map on a subspace. -/
theorem count_ker_im {d e : Nat} (S : Vec d → Bool) (hS : IsSub d S) (f : Vec d → Vec e)
    (hf : IsF2Linear f) :
    countVec d S = countVec d (fun v => S v && vecEq (f v) (vecZero e)) *
      countVec e (fun w => existsVec d (fun v => S v && vecEq (f v) w)) := by
  rw [count_fibres S f, ← sumVec_ite]
  apply sumVec_congr; intro w
  cases hw : existsVec d (fun v => S v && vecEq (f v) w)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply countVec_zero_of; intro v
    cases h : (S v && vecEq (f v) w)
    · rfl
    · have : existsVec d (fun v => S v && vecEq (f v) w) = true := (existsVec_iff _).2 ⟨v, h⟩
      rw [hw] at this; exact absurd this (by simp)
  · simp only [↓reduceIte]
    obtain ⟨v0, hv0⟩ := (existsVec_iff _).1 hw
    simp only [Bool.and_eq_true] at hv0
    have hfv0 : f v0 = w := (vecEq_iff _ _).1 hv0.2
    rw [← countVec_translate (fun v => S v && vecEq (f v) w) v0]
    apply countVec_congr; intro v
    rw [sub_add_iff hS hv0.1, hf, hfv0]
    congr 1
    cases h1 : vecEq (vecAdd (f v) w) w
    · cases h2 : vecEq (f v) (vecZero e)
      · rfl
      · have := (vecEq_iff _ _).1 h2
        rw [this, zero_vecAdd, vecEq_self] at h1; exact absurd h1 (by simp)
    · have := (vecEq_iff _ _).1 h1
      have h3 : f v = vecZero e := by
        have := congrArg (fun x => vecAdd x w) this
        simp only [vecAdd_cancel, vecAdd_self] at this
        exact this
      rw [h3, vecEq_self]

/-- Union bound for sums of two sets. -/
theorem count_exists_le : ∀ {d' : Nat} {d : Nat} (Q : Vec d' → Vec d → Bool),
    countVec d (fun v => existsVec d' (fun x => Q x v)) ≤ sumVec d' (fun x => countVec d (Q x))
  | 0, d, Q => by simp only [existsVec, sumVec]; exact Nat.le_refl _
  | d' + 1, d, Q => by
    simp only [existsVec, sumVec]
    have h1 := count_exists_le (fun x => Q (vecCons false x))
    have h2 := count_exists_le (fun x => Q (vecCons true x))
    have h3 := countVec_or_le (fun v => existsVec d' (fun x => Q (vecCons false x) v))
      (fun v => existsVec d' (fun x => Q (vecCons true x) v))
    omega

theorem count_sum_le {d : Nat} (X Y : Vec d → Bool) :
    countVec d (fun v => existsVec d (fun x => X x && Y (vecAdd v x))) ≤
      countVec d X * countVec d Y := by
  refine Nat.le_trans (count_exists_le (fun x v => X x && Y (vecAdd v x))) ?_
  rw [Nat.mul_comm, ← sumVec_ite]
  refine Nat.le_of_eq (sumVec_congr (fun x => ?_))
  cases X x
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact countVec_false d
  · simp only [Bool.true_and, ↓reduceIte]; exact countVec_translate Y x

theorem log2_pow : ∀ k : Nat, log2Nat (2 ^ k) = k
  | 0 => log2Nat.eq_2
  | k + 1 => by
    have h : 2 ^ (k + 1) = (2 ^ k - 1) * 2 + 2 := by
      have := Nat.two_pow_pos k
      rw [Nat.pow_succ]; omega
    rw [h, log2Nat.eq_3]
    have h2 : ((2 ^ k - 1) * 2 + 2) / 2 = 2 ^ k := by
      have := Nat.two_pow_pos k
      omega
    rw [h2, log2_pow k]; omega

end OMA.S_mo_277157.Proof
namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Part 2: the involution, fixed vectors, and the trace map. -/

/-- The index swap underlying `invMap`. -/
def sw (f p : Nat) (i : Fin (f + p + p)) : Fin (f + p + p) :=
  if h1 : i.1 < f then i else if h2 : i.1 < f + p then ⟨i.1 + p, by omega⟩ else ⟨i.1 - p, by omega⟩

theorem inv_eq (f p : Nat) (v : Vec (f + p + p)) : invMap f p v = fun i => v (sw f p i) := by
  funext i
  unfold invMap sw
  by_cases h1 : i.1 < f
  · rw [dif_pos h1, dif_pos h1]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : i.1 < f + p
    · rw [dif_pos h2, dif_pos h2]
    · rw [dif_neg h2, dif_neg h2]

theorem sw_sw (f p : Nat) (i : Fin (f + p + p)) : sw f p (sw f p i) = i := by
  by_cases h1 : i.1 < f
  · have e : sw f p i = i := by unfold sw; rw [dif_pos h1]
    rw [e, e]
  · by_cases h2 : i.1 < f + p
    · have e : sw f p i = ⟨i.1 + p, by omega⟩ := by unfold sw; rw [dif_neg h1, dif_pos h2]
      rw [e]
      unfold sw
      rw [dif_neg (show ¬ (i.1 + p < f) by omega), dif_neg (show ¬ (i.1 + p < f + p) by omega)]
      apply Fin.ext; show i.1 + p - p = i.1; omega
    · have e : sw f p i = ⟨i.1 - p, by omega⟩ := by unfold sw; rw [dif_neg h1, dif_neg h2]
      rw [e]
      unfold sw
      rw [dif_neg (show ¬ (i.1 - p < f) by omega), dif_pos (show i.1 - p < f + p by omega)]
      apply Fin.ext; show i.1 - p + p = i.1; omega

theorem sw_lt (f p : Nat) (i : Fin (f + p + p)) (h : i.1 < f) : sw f p i = i := by
  unfold sw; rw [dif_pos h]

theorem sw_ge (f p : Nat) (i : Fin (f + p + p)) (h : f ≤ i.1) : f ≤ (sw f p i).1 := by
  unfold sw
  rw [dif_neg (by omega)]
  by_cases h2 : i.1 < f + p
  · rw [dif_pos h2]; show f ≤ i.1 + p; omega
  · rw [dif_neg h2]; show f ≤ i.1 - p; omega

theorem inv_lin (f p : Nat) : IsF2Linear (invMap f p) := by
  intro u v
  rw [inv_eq, inv_eq, inv_eq]
  rfl

theorem inv_inv (f p : Nat) (v : Vec (f + p + p)) : invMap f p (invMap f p v) = v := by
  rw [inv_eq, inv_eq]
  funext i
  show v (sw f p (sw f p i)) = v i
  rw [sw_sw]

/-- Characterisation of fixed vectors. -/
theorem go_iff (f p : Nat) (v : Vec (f + p + p)) : ∀ (k : Nat) (hk : k ≤ f + p + p),
    isFixedVec.go f p v k hk = true ↔ ∀ i : Fin (f + p + p), i.1 < k → f ≤ i.1 → v i = false
  | 0, hk => by
    simp only [isFixedVec.go, true_iff]
    intro i hi; omega
  | k + 1, hk => by
    simp only [isFixedVec.go, Bool.and_eq_true]
    rw [go_iff f p v k (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ i hi hf
      by_cases hik : i.1 < k
      · exact h2 i hik hf
      · have e : i = ⟨k, by omega⟩ := Fin.ext (by show i.1 = k; omega)
        have hik' : i.1 = k := by omega
        by_cases hkf : k < f
        · omega
        · rw [if_neg hkf] at h1
          rw [e]
          simpa using h1
    · intro h
      refine ⟨?_, fun i hi hf => h i (by omega) hf⟩
      by_cases hkf : k < f
      · rw [if_pos hkf]
      · rw [if_neg hkf]
        have := h ⟨k, by omega⟩ (by show k < k + 1; omega) (by show f ≤ k; omega)
        simp [this]

theorem fix_iff (f p : Nat) (v : Vec (f + p + p)) :
    isFixedVec f p v = true ↔ ∀ i : Fin (f + p + p), f ≤ i.1 → v i = false := by
  show isFixedVec.go f p v (f + p + p) (Nat.le_refl _) = true ↔ _
  rw [go_iff]
  exact ⟨fun h i hf => h i i.2 hf, fun h i _ hf => h i hf⟩

theorem fix_inv (f p : Nat) (v : Vec (f + p + p)) (hv : isFixedVec f p v = true) :
    invMap f p v = v := by
  rw [inv_eq]
  funext i
  show v (sw f p i) = v i
  have h := (fix_iff f p v).1 hv
  by_cases h1 : i.1 < f
  · rw [sw_lt f p i h1]
  · rw [h i (by omega), h (sw f p i) (sw_ge f p i (by omega))]

theorem fix_sub (f p : Nat) : IsSub (f + p + p) (isFixedVec f p) := by
  refine ⟨(fix_iff f p _).2 (fun i _ => rfl), fun u v hu hv => (fix_iff f p _).2 (fun i hi => ?_)⟩
  show xor (u i) (v i) = false
  rw [(fix_iff f p u).1 hu i hi, (fix_iff f p v).1 hv i hi]; rfl

/-- The trace map `ρ = 1 + σ`. -/
def rho (f p : Nat) (v : Vec (f + p + p)) : Vec (f + p + p) := vecAdd v (invMap f p v)

theorem rho_lin (f p : Nat) : IsF2Linear (rho f p) := by
  intro u v
  unfold rho
  rw [inv_lin]
  funext i; simp only [vecAdd]
  cases u i <;> cases v i <;> cases invMap f p u i <;> cases invMap f p v i <;> rfl

theorem rho_rho (f p : Nat) (v : Vec (f + p + p)) : rho f p (rho f p v) = vecZero _ := by
  unfold rho
  rw [inv_lin, inv_inv]
  funext i; simp only [vecAdd, vecZero]
  cases v i <;> cases invMap f p v i <;> rfl

/-- Zero out the first `f` coordinates. -/
def piz (f p : Nat) (v : Vec (f + p + p)) : Vec (f + p + p) := fun i => if i.1 < f then false else v i

/-- Keep only the first free block. -/
def tau (f p : Nat) (v : Vec (f + p + p)) : Vec (f + p + p) :=
  fun i => if f ≤ i.1 ∧ i.1 < f + p then v i else false

theorem piz_lin (f p : Nat) : IsF2Linear (piz f p) := by
  intro u v; funext i; unfold piz; simp only [vecAdd]
  by_cases h : i.1 < f
  · rw [if_pos h, if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h, if_neg h]

theorem rho_val (f p : Nat) (v : Vec (f + p + p)) (i : Fin (f + p + p)) :
    rho f p v i = xor (v i) (v (sw f p i)) := by
  unfold rho; rw [inv_eq]; rfl

theorem rho_tau (f p : Nat) (k : Vec (f + p + p)) (hk : rho f p k = vecZero _) :
    rho f p (tau f p k) = piz f p k := by
  have hk' : ∀ i, k (sw f p i) = k i := by
    intro i
    have := congrFun hk i
    rw [rho_val] at this
    simp only [vecZero] at this
    cases h1 : k i <;> cases h2 : k (sw f p i) <;> simp_all
  funext i
  rw [rho_val]
  unfold tau piz
  by_cases h1 : i.1 < f
  · rw [sw_lt f p i h1, if_neg (by omega), if_pos h1]; rfl
  · rw [if_neg h1]
    by_cases h2 : i.1 < f + p
    · have e : sw f p i = ⟨i.1 + p, by omega⟩ := by unfold sw; rw [dif_neg h1, dif_pos h2]
      rw [if_pos ⟨by omega, h2⟩, e, if_neg (show ¬ (f ≤ i.1 + p ∧ i.1 + p < f + p) by omega)]
      cases k i <;> rfl
    · have e : sw f p i = ⟨i.1 - p, by omega⟩ := by unfold sw; rw [dif_neg h1, dif_neg h2]
      rw [if_neg (show ¬ (f ≤ i.1 ∧ i.1 < f + p) by omega), e,
        if_pos (show f ≤ i.1 - p ∧ i.1 - p < f + p by omega)]
      have := hk' i
      rw [e] at this
      rw [this]; cases k i <;> rfl

theorem piz_rho (f p : Nat) (v : Vec (f + p + p)) : piz f p (rho f p v) = rho f p v := by
  funext i
  unfold piz
  by_cases h1 : i.1 < f
  · rw [if_pos h1, rho_val, sw_lt f p i h1]; cases v i <;> rfl
  · rw [if_neg h1]

theorem fix_of_ker (f p : Nat) (k : Vec (f + p + p)) (hk : rho f p k = vecZero _) :
    isFixedVec f p (vecAdd k (piz f p k)) = true := by
  refine (fix_iff f p _).2 (fun i hi => ?_)
  show xor (k i) (piz f p k i) = false
  unfold piz; rw [if_neg (by omega)]; cases k i <;> rfl

theorem ker_add_piz (f p : Nat) (k : Vec (f + p + p)) :
    k = vecAdd (vecAdd k (piz f p k)) (piz f p k) := by
  rw [vecAdd_cancel]

theorem piz_zero_iff (f p : Nat) (v : Vec (f + p + p)) :
    vecEq (piz f p v) (vecZero _) = isFixedVec f p v := by
  cases h : isFixedVec f p v
  · cases h' : vecEq (piz f p v) (vecZero _)
    · rfl
    · have e := (vecEq_iff _ _).1 h'
      have : isFixedVec f p v = true := (fix_iff f p v).2 (fun i hi => by
        have := congrFun e i
        unfold piz at this; rw [if_neg (by omega)] at this; exact this)
      rw [h] at this; exact absurd this (by simp)
  · apply (vecEq_iff _ _).2
    funext i; unfold piz
    by_cases h1 : i.1 < f
    · rw [if_pos h1]; rfl
    · rw [if_neg h1]; exact (fix_iff f p v).1 h i (by omega)

theorem rho_fix (f p : Nat) (v : Vec (f + p + p)) (hv : isFixedVec f p v = true) :
    rho f p v = vecZero _ := by
  unfold rho; rw [fix_inv f p v hv, vecAdd_self]

end OMA.S_mo_277157.Proof
namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Part 3: generic subspace facts and single-space counts. -/

theorem sub_all (d : Nat) : IsSub d (fun _ => true) := ⟨rfl, fun _ _ _ _ => rfl⟩

theorem sub_and {d : Nat} {S T : Vec d → Bool} (hS : IsSub d S) (hT : IsSub d T) :
    IsSub d (fun v => S v && T v) := by
  refine ⟨by simp [hS.1, hT.1], fun u v hu hv => ?_⟩
  simp only [Bool.and_eq_true] at hu hv ⊢
  exact ⟨hS.2 _ _ hu.1 hv.1, hT.2 _ _ hu.2 hv.2⟩

theorem sub_ker {d e : Nat} {S : Vec d → Bool} (hS : IsSub d S) {f : Vec d → Vec e}
    (hf : IsF2Linear f) : IsSub d (fun v => S v && vecEq (f v) (vecZero e)) := by
  refine ⟨by simp [hS.1, lin_zero hf, vecEq_self], fun u v hu hv => ?_⟩
  simp only [Bool.and_eq_true] at hu hv ⊢
  refine ⟨hS.2 _ _ hu.1 hv.1, ?_⟩
  rw [hf, (vecEq_iff _ _).1 hu.2, (vecEq_iff _ _).1 hv.2, vecAdd_self]
  exact vecEq_self _

theorem sub_im {d e : Nat} {S : Vec d → Bool} (hS : IsSub d S) {f : Vec d → Vec e}
    (hf : IsF2Linear f) : IsSub e (fun w => existsVec d (fun v => S v && vecEq (f v) w)) := by
  refine ⟨(existsVec_iff _).2 ⟨vecZero d, by simp [hS.1, lin_zero hf, vecEq_self]⟩, fun u w hu hw => ?_⟩
  obtain ⟨a, ha⟩ := (existsVec_iff _).1 hu
  obtain ⟨b, hb⟩ := (existsVec_iff _).1 hw
  simp only [Bool.and_eq_true] at ha hb
  refine (existsVec_iff _).2 ⟨vecAdd a b, ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨hS.2 _ _ ha.1 hb.1, ?_⟩
  rw [hf, (vecEq_iff _ _).1 ha.2, (vecEq_iff _ _).1 hb.2]
  exact vecEq_self _

/-- Log of a count. -/
def lg {d : Nat} (S : Vec d → Bool) : Nat := log2Nat (countVec d S)

theorem count_eq_pow {d : Nat} {S : Vec d → Bool} (hS : IsSub d S) : countVec d S = 2 ^ lg S := by
  obtain ⟨k, hk⟩ := sub_pow2 hS
  unfold lg; rw [hk, log2_pow]

theorem pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) h1; omega
  · exact h1
  · have := Nat.pow_lt_pow_right (by decide : 1 < 2) h1; omega

theorem pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b :=
  Nat.le_of_not_lt (fun h1 => by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) h1; omega)

theorem lg_mul {d e d' : Nat} {X : Vec d → Bool} {Y : Vec e → Bool} {Z : Vec d' → Bool}
    (hX : IsSub d X) (hY : IsSub e Y) (hZ : IsSub d' Z)
    (h : countVec d X = countVec e Y * countVec d' Z) : lg X = lg Y + lg Z := by
  rw [count_eq_pow hX, count_eq_pow hY, count_eq_pow hZ, ← Nat.pow_add] at h
  exact pow_inj h

theorem lg_le {d : Nat} {X Y : Vec d → Bool} (hX : IsSub d X) (hY : IsSub d Y)
    (h : ∀ v, X v = true → Y v = true) : lg X ≤ lg Y := by
  have := countVec_le h
  rw [count_eq_pow hX, count_eq_pow hY] at this
  exact pow_le this

theorem lg_true (d : Nat) : lg (fun _ : Vec d => true) = d := by
  unfold lg; rw [countVec_true, log2_pow]

/-- Vectors vanishing from coordinate `t` on. -/
def zfrom : ∀ (n : Nat), Nat → Vec n → Bool
  | 0, _, _ => true
  | n + 1, t, v => (if t = 0 then !(v ⟨0, Nat.zero_lt_succ n⟩) else true) && zfrom n (t - 1) (vtail v)

theorem zfrom_iff : ∀ (n t : Nat) (v : Vec n),
    zfrom n t v = true ↔ ∀ i : Fin n, t ≤ i.1 → v i = false
  | 0, t, v => by
    simp only [zfrom, true_iff]; intro i; exact Fin.elim0 i
  | n + 1, t, v => by
    simp only [zfrom, Bool.and_eq_true]
    rw [zfrom_iff n (t - 1) (vtail v)]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      match i with
      | ⟨0, _⟩ =>
        have ht : t = 0 := by have : t ≤ 0 := hi; omega
        rw [if_pos ht] at h0
        simpa using h0
      | ⟨k + 1, hk⟩ =>
        have : t ≤ k + 1 := hi
        exact h1 ⟨k, by omega⟩ (by show t - 1 ≤ k; omega)
    · intro h
      refine ⟨?_, fun i hi => h i.succ (by show t ≤ i.1 + 1; omega)⟩
      by_cases ht : t = 0
      · rw [if_pos ht]
        have h0 := h ⟨0, Nat.zero_lt_succ n⟩ (by show t ≤ 0; omega)
        rw [h0]; rfl
      · rw [if_neg ht]

theorem count_zfrom : ∀ (n t : Nat), t ≤ n → countVec n (zfrom n t) = 2 ^ t
  | 0, t, h => by
    have : t = 0 := by omega
    subst this; rfl
  | n + 1, t, h => by
    simp only [countVec]
    by_cases ht : t = 0
    · subst ht
      have e1 : countVec n (fun v => zfrom (n + 1) 0 (vecCons false v)) = 1 := by
        have := count_zfrom n 0 (Nat.zero_le _)
        exact this
      have e2 : countVec n (fun v => zfrom (n + 1) 0 (vecCons true v)) = 0 := by
        apply countVec_zero_of; intro v; rfl
      rw [e1, e2]
    · have e1 : countVec n (fun v => zfrom (n + 1) t (vecCons false v)) = 2 ^ (t - 1) := by
        rw [← count_zfrom n (t - 1) (by omega)]
        apply countVec_congr; intro v
        show ((if t = 0 then true else true) && zfrom n (t - 1) v) = zfrom n (t - 1) v
        rw [if_neg ht]; rfl
      have e2 : countVec n (fun v => zfrom (n + 1) t (vecCons true v)) = 2 ^ (t - 1) := by
        rw [← count_zfrom n (t - 1) (by omega)]
        apply countVec_congr; intro v
        show ((if t = 0 then false else true) && zfrom n (t - 1) v) = zfrom n (t - 1) v
        rw [if_neg ht]; rfl
      rw [e1, e2]
      have : t = (t - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; omega

theorem count_fix (f p : Nat) : countVec (f + p + p) (isFixedVec f p) = 2 ^ f := by
  rw [← count_zfrom (f + p + p) f (by omega)]
  apply countVec_congr; intro v
  cases h : isFixedVec f p v
  · cases h' : zfrom (f + p + p) f v
    · rfl
    · have := (fix_iff f p v).2 ((zfrom_iff _ _ _).1 h'); rw [h] at this; exact absurd this (by simp)
  · exact ((zfrom_iff _ _ _).2 ((fix_iff f p v).1 h)).symm

/-- The kernel of `ρ`. -/
def KER (f p : Nat) (v : Vec (f + p + p)) : Bool := (fun _ => true) v && vecEq (rho f p v) (vecZero _)

/-- The image of `ρ`. -/
def RR (f p : Nat) (w : Vec (f + p + p)) : Bool :=
  existsVec (f + p + p) (fun v => (fun _ => true) v && vecEq (rho f p v) w)

theorem sub_KER (f p : Nat) : IsSub (f + p + p) (KER f p) := sub_ker (sub_all _) (rho_lin f p)
theorem sub_RR (f p : Nat) : IsSub (f + p + p) (RR f p) := sub_im (sub_all _) (rho_lin f p)

theorem KER_iff (f p : Nat) (v : Vec (f + p + p)) : KER f p v = true ↔ rho f p v = vecZero _ := by
  unfold KER; simp only [Bool.true_and]; exact vecEq_iff _ _

theorem RR_iff (f p : Nat) (w : Vec (f + p + p)) : RR f p w = true ↔ ∃ u, rho f p u = w := by
  unfold RR; rw [existsVec_iff]; simp only [Bool.true_and]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, (vecEq_iff _ _).1 hu⟩, fun ⟨u, hu⟩ => ⟨u, (vecEq_iff _ _).2 hu⟩⟩

theorem fix_KER (f p : Nat) (v : Vec (f + p + p)) (hv : isFixedVec f p v = true) : KER f p v = true :=
  (KER_iff f p v).2 (rho_fix f p v hv)

theorem lg_dims (f p : Nat) : lg (KER f p) = f + p ∧ lg (RR f p) = p := by
  have h1 : countVec (f + p + p) (fun _ => true) =
      countVec (f + p + p) (KER f p) * countVec (f + p + p) (RR f p) :=
    count_ker_im (fun _ => true) (sub_all _) (rho f p) (rho_lin f p)
  have h2 := count_ker_im (KER f p) (sub_KER f p) (piz f p) (piz_lin f p)
  have e1 : countVec (f + p + p) (fun v => KER f p v && vecEq (piz f p v) (vecZero _)) =
      countVec (f + p + p) (isFixedVec f p) := by
    apply countVec_congr; intro v
    rw [piz_zero_iff]
    cases h : isFixedVec f p v
    · simp
    · rw [fix_KER f p v h]; rfl
  have e2 : countVec (f + p + p) (fun w => existsVec (f + p + p) (fun v => KER f p v && vecEq (piz f p v) w)) =
      countVec (f + p + p) (RR f p) := by
    apply countVec_congr; intro w
    cases h : RR f p w
    · cases h' : existsVec (f + p + p) (fun v => KER f p v && vecEq (piz f p v) w)
      · rfl
      · obtain ⟨v, hv⟩ := (existsVec_iff _).1 h'
        simp only [Bool.and_eq_true] at hv
        have : RR f p w = true := (RR_iff f p w).2 ⟨tau f p v, by
          rw [rho_tau f p v ((KER_iff f p v).1 hv.1)]; exact (vecEq_iff _ _).1 hv.2⟩
        rw [h] at this; exact absurd this (by simp)
    · obtain ⟨u, hu⟩ := (RR_iff f p w).1 h
      refine (existsVec_iff _).2 ⟨w, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨(KER_iff f p w).2 (by rw [← hu]; exact rho_rho f p u), ?_⟩
      rw [← hu, piz_rho]; exact vecEq_self _
  rw [e1, e2] at h2
  rw [countVec_true] at h1
  rw [count_eq_pow (sub_KER f p), count_eq_pow (sub_RR f p)] at h1
  rw [count_eq_pow (sub_KER f p), count_fix, count_eq_pow (sub_RR f p)] at h2
  rw [← Nat.pow_add] at h1 h2
  have a1 := pow_inj h1
  have a2 := pow_inj h2
  constructor <;> omega

end OMA.S_mo_277157.Proof
namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Part 4: rank relations for a `Z/2`-equivariant chain complex. -/

section Cx

variable {N : Nat} (C : Z2ChainComplex N)

theorem bd_rho (j : Nat) (v : Vec (totalDim C (j + 1))) :
    C.bdry j (rho _ _ v) = rho _ _ (C.bdry j v) := by
  unfold rho
  rw [C.bdry_lin, C.bdry_equiv]

theorem cyc_bd (j : Nat) (w : Vec (totalDim C (j + 1))) : isCycle C j (C.bdry j w) = true := by
  cases j with
  | zero => rfl
  | succ i =>
    show vecEq (C.bdry i (C.bdry (i + 1) w)) (vecZero _) = true
    rw [C.bdry_sq]; exact vecEq_self _

theorem sub_cyc (j : Nat) : IsSub (totalDim C j) (isCycle C j) := by
  cases j with
  | zero => exact sub_all _
  | succ i => exact sub_ker (sub_all _) (C.bdry_lin i)

theorem sub_bd (j : Nat) : IsSub (totalDim C j) (isBoundary C j) :=
  sub_im (sub_all _) (C.bdry_lin j)

theorem sub_fbd (j : Nat) : IsSub (totalDim C j) (isFixedBoundary C j) :=
  sub_im (fix_sub _ _) (C.bdry_lin j)

theorem sub_zf (j : Nat) :
    IsSub (totalDim C j) (fun v => isFixedVec (C.fDim j) (C.pDim j) v && isCycle C j v) :=
  sub_and (fix_sub _ _) (sub_cyc C j)

/-- `Z(K)`. -/
def ZK (j : Nat) (v : Vec (totalDim C j)) : Bool := KER (C.fDim j) (C.pDim j) v && isCycle C j v
/-- `∂ K`. -/
def BK (j : Nat) (v : Vec (totalDim C j)) : Bool :=
  existsVec (totalDim C (j + 1)) (fun w => KER _ _ w && vecEq (C.bdry j w) v)
/-- `∂ R`. -/
def BR (j : Nat) (v : Vec (totalDim C j)) : Bool :=
  existsVec (totalDim C (j + 1)) (fun w => RR _ _ w && vecEq (C.bdry j w) v)
/-- `ρ Z`. -/
def RZ (j : Nat) (w : Vec (totalDim C j)) : Bool :=
  existsVec (totalDim C j) (fun v => isCycle C j v && vecEq (rho _ _ v) w)

theorem sub_ZK (j : Nat) : IsSub (totalDim C j) (ZK C j) := sub_and (sub_KER _ _) (sub_cyc C j)
theorem sub_BK (j : Nat) : IsSub (totalDim C j) (BK C j) := sub_im (sub_KER _ _) (C.bdry_lin j)
theorem sub_BR (j : Nat) : IsSub (totalDim C j) (BR C j) := sub_im (sub_RR _ _) (C.bdry_lin j)
theorem sub_RZ (j : Nat) : IsSub (totalDim C j) (RZ C j) := sub_im (sub_cyc C j) (rho_lin _ _)

theorem rel1 (j : Nat) : C.fDim (j + 1) + C.pDim (j + 1) + C.pDim (j + 1) =
    lg (isCycle C (j + 1)) + lg (isBoundary C j) := by
  have h : countVec (totalDim C (j + 1)) (fun _ => true) =
      countVec (totalDim C (j + 1)) (isCycle C (j + 1)) * countVec (totalDim C j) (isBoundary C j) :=
    count_ker_im (fun _ => true) (sub_all _) (C.bdry j) (C.bdry_lin j)
  rw [← lg_mul (sub_all _) (sub_cyc C (j + 1)) (sub_bd C j) h, lg_true]

theorem rel2 (j : Nat) : C.fDim (j + 1) =
    lg (fun v => isFixedVec (C.fDim (j + 1)) (C.pDim (j + 1)) v && isCycle C (j + 1) v) +
      lg (isFixedBoundary C j) := by
  have h : countVec (totalDim C (j + 1)) (isFixedVec (C.fDim (j + 1)) (C.pDim (j + 1))) =
      countVec (totalDim C (j + 1))
        (fun v => isFixedVec (C.fDim (j + 1)) (C.pDim (j + 1)) v && isCycle C (j + 1) v) *
      countVec (totalDim C j) (isFixedBoundary C j) :=
    count_ker_im _ (fix_sub _ _) (C.bdry j) (C.bdry_lin j)
  rw [← lg_mul (fix_sub _ _) (sub_zf C (j + 1)) (sub_fbd C j) h]
  unfold lg; rw [count_fix, log2_pow]

theorem rel3 (j : Nat) : C.fDim (j + 1) + C.pDim (j + 1) = lg (ZK C (j + 1)) + lg (BK C j) := by
  have h : countVec (totalDim C (j + 1)) (KER (C.fDim (j + 1)) (C.pDim (j + 1))) =
      countVec (totalDim C (j + 1)) (ZK C (j + 1)) * countVec (totalDim C j) (BK C j) :=
    count_ker_im _ (sub_KER _ _) (C.bdry j) (C.bdry_lin j)
  rw [← lg_mul (sub_KER _ _) (sub_ZK C (j + 1)) (sub_BK C j) h, (lg_dims _ _).1]

theorem rel4 (j : Nat) : lg (isCycle C j) = lg (ZK C j) + lg (RZ C j) := by
  have h := count_ker_im (isCycle C j) (sub_cyc C j) (rho _ _) (rho_lin (C.fDim j) (C.pDim j))
  have e : countVec (totalDim C j) (fun v => isCycle C j v && vecEq (rho _ _ v) (vecZero _)) =
      countVec (totalDim C j) (ZK C j) := by
    apply countVec_congr; intro v
    unfold ZK KER
    cases isCycle C j v <;> cases vecEq (rho (C.fDim j) (C.pDim j) v) (vecZero _) <;> rfl
  rw [e] at h
  exact lg_mul (sub_cyc C j) (sub_ZK C j) (sub_RZ C j) h

theorem rel4' (j : Nat) : lg (BR C j) ≤ lg (RZ C j) := by
  refine lg_le (sub_BR C j) (sub_RZ C j) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  simp only [Bool.and_eq_true] at hw
  obtain ⟨u, hu⟩ := (RR_iff _ _ w).1 hw.1
  have hv' : v = C.bdry j w := ((vecEq_iff _ _).1 hw.2).symm
  refine (existsVec_iff _).2 ⟨C.bdry j u, ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨cyc_bd C j u, ?_⟩
  rw [← bd_rho, hu, hv']; exact vecEq_self _

theorem rel5 (j : Nat) : lg (BK C j) ≤ lg (isFixedBoundary C j) + lg (BR C j) := by
  have h1 : countVec (totalDim C j) (BK C j) ≤
      countVec (totalDim C j) (fun v => existsVec (totalDim C j)
        (fun x => isFixedBoundary C j x && BR C j (vecAdd v x))) := by
    apply countVec_le; intro v hv
    obtain ⟨k, hk⟩ := (existsVec_iff _).1 hv
    simp only [Bool.and_eq_true] at hk
    have hk0 := (KER_iff _ _ k).1 hk.1
    have hv' : C.bdry j k = v := (vecEq_iff _ _).1 hk.2
    refine (existsVec_iff _).2 ⟨C.bdry j (vecAdd k (piz _ _ k)), ?_⟩
    simp only [Bool.and_eq_true]
    constructor
    · refine (existsVec_iff _).2 ⟨vecAdd k (piz _ _ k), ?_⟩
      simp only [Bool.and_eq_true]
      exact ⟨fix_of_ker _ _ k hk0, vecEq_self _⟩
    · refine (existsVec_iff _).2 ⟨piz _ _ k, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨(RR_iff _ _ _).2 ⟨tau _ _ k, rho_tau _ _ k hk0⟩, ?_⟩
      rw [C.bdry_lin, ← hv', ← vecAdd_assoc, vecAdd_self, zero_vecAdd]
      exact vecEq_self _
  have h2 := count_sum_le (isFixedBoundary C j) (BR C j)
  have h3 := Nat.le_trans h1 h2
  rw [count_eq_pow (sub_BK C j), count_eq_pow (sub_fbd C j), count_eq_pow (sub_BR C j),
    ← Nat.pow_add] at h3
  exact pow_le h3

theorem vec_zero_of (m : Nat) (hm : m = 0) (w : Vec m) : w = vecZero m := by
  funext i; exact absurd i.2 (by omega)

theorem count_single : ∀ (n : Nat), countVec n (fun v => vecEq (vecZero n) v) = 1
  | 0 => rfl
  | n + 1 => by
    simp only [countVec]
    have e1 : countVec n (fun v => vecEq (vecZero (n + 1)) (vecCons false v)) = 1 := by
      exact count_single n
    have e2 : countVec n (fun v => vecEq (vecZero (n + 1)) (vecCons true v)) = 0 := by
      apply countVec_zero_of; intro v; rfl
    rw [e1, e2]

theorem lg_top_zero {X : Vec (totalDim C N) → Bool} (hX : IsSub _ X)
    (h : ∀ v, X v = true → ∃ w : Vec (totalDim C (N + 1)), C.bdry N w = v) : lg X = 0 := by
  have hd := C.dim_zero_gt (N + 1) (by omega)
  have h1 : countVec _ X ≤ countVec _ (fun v => vecEq (vecZero (totalDim C N)) v) := by
    apply countVec_le; intro v hv
    obtain ⟨w, hw⟩ := h v hv
    rw [vec_zero_of _ (by unfold totalDim; omega) w, lin_zero (C.bdry_lin N)] at hw
    rw [hw]; exact vecEq_self _
  rw [count_single, count_eq_pow hX] at h1
  have := pow_le (show 2 ^ lg X ≤ 2 ^ 0 from h1)
  omega

theorem rel6 : lg (isBoundary C N) = 0 := by
  refine lg_top_zero C (sub_bd C N) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  exact ⟨w, (vecEq_iff _ _).1 hw⟩

theorem rel6' : lg (isFixedBoundary C N) = 0 := by
  refine lg_top_zero C (sub_fbd C N) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  simp only [Bool.and_eq_true] at hw
  exact ⟨w, (vecEq_iff _ _).1 hw.2⟩

theorem rel7 : lg (BR C 0) ≤ C.pDim 0 := by
  rw [← (lg_dims (C.fDim 0) (C.pDim 0)).2]
  refine lg_le (sub_BR C 0) (sub_RR _ _) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  simp only [Bool.and_eq_true] at hw
  obtain ⟨u, hu⟩ := (RR_iff _ _ w).1 hw.1
  refine (RR_iff _ _ v).2 ⟨C.bdry 0 u, ?_⟩
  rw [← bd_rho, hu]; exact (vecEq_iff _ _).1 hw.2

theorem rel8 (j : Nat) : lg (isBoundary C j) ≤ lg (isCycle C j) := by
  refine lg_le (sub_bd C j) (sub_cyc C j) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  rw [← (vecEq_iff _ _).1 hw]; exact cyc_bd C j w

theorem rel8' (j : Nat) : lg (isFixedBoundary C j) ≤
    lg (fun v => isFixedVec (C.fDim j) (C.pDim j) v && isCycle C j v) := by
  refine lg_le (sub_fbd C j) (sub_zf C j) (fun v hv => ?_)
  obtain ⟨w, hw⟩ := (existsVec_iff _).1 hv
  simp only [Bool.and_eq_true] at hw ⊢
  rw [← (vecEq_iff _ _).1 hw.2]
  exact ⟨C.bdry_fixed j w hw.1, cyc_bd C j w⟩

theorem rel0 : lg (isCycle C 0) = C.fDim 0 + C.pDim 0 + C.pDim 0 := lg_true _

theorem rel0' : lg (fun v => isFixedVec (C.fDim 0) (C.pDim 0) v && isCycle C 0 v) = C.fDim 0 := by
  have e : countVec (totalDim C 0) (fun v => isFixedVec (C.fDim 0) (C.pDim 0) v && isCycle C 0 v) =
      countVec (totalDim C 0) (isFixedVec (C.fDim 0) (C.pDim 0)) :=
    countVec_congr (fun v => Bool.and_true _)
  unfold lg
  rw [e, count_fix, log2_pow]

end Cx

end OMA.S_mo_277157.Proof
namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Part 5: arithmetic of the rank relations. -/

theorem sumNat_succ (M : Nat) (g : Nat → Nat) : sumNat (M + 1) g = sumNat M g + g (M + 1) := rfl

theorem altSumInt_succ (M : Nat) (g : Nat → Int) :
    altSumInt (M + 1) g = altSumInt M g + (if (M + 1) % 2 = 0 then g (M + 1) else -g (M + 1)) := rfl

theorem arith (z b zF bF zK bK bR rz f p : Nat → Nat)
    (H1 : ∀ j, f (j + 1) + p (j + 1) + p (j + 1) = z (j + 1) + b j)
    (H1' : z 0 = f 0 + p 0 + p 0)
    (H2 : ∀ j, f (j + 1) = zF (j + 1) + bF j) (H2' : zF 0 = f 0)
    (H3 : ∀ j, f (j + 1) + p (j + 1) = zK (j + 1) + bK j)
    (H4 : ∀ j, z j = zK j + rz j) (H4' : ∀ j, bR j ≤ rz j)
    (H5 : ∀ j, bK j ≤ bF j + bR j)
    (H8 : ∀ j, b j ≤ z j) (H8' : ∀ j, bF j ≤ zF j) :
    ∀ M : Nat,
      ((sumNat M (fun k => z k - b k) : Int) - sumNat M (fun k => zF k - bF k) +
          ((b M : Int) - bF M) - 2 * bR M ≥ 2 * ((p 0 : Int) - bR 0)) ∧
      (∃ q : Int, (sumNat M (fun k => z k - b k) : Int) - sumNat M (fun k => zF k - bF k) +
          ((b M : Int) - bF M) = 2 * q) ∧
      (∃ q : Int, altSumInt M (fun k => ((z k - b k : Nat) : Int)) -
          altSumInt M (fun k => ((zF k - bF k : Nat) : Int)) +
          (if M % 2 = 0 then ((b M : Int) - bF M) else -((b M : Int) - bF M)) = 2 * q)
  | 0 => by
    have a1 := H8 0
    have a2 := H8' 0
    refine ⟨?_, ⟨p 0, ?_⟩, ⟨p 0, ?_⟩⟩
    · show (((z 0 - b 0 : Nat) : Int) - ((zF 0 - bF 0 : Nat) : Int) + ((b 0 : Int) - bF 0)
        - 2 * bR 0) ≥ 2 * ((p 0 : Int) - bR 0)
      omega
    · show (((z 0 - b 0 : Nat) : Int) - ((zF 0 - bF 0 : Nat) : Int) + ((b 0 : Int) - bF 0)) = 2 * p 0
      omega
    · show altSumInt 0 (fun k => ((z k - b k : Nat) : Int)) -
          altSumInt 0 (fun k => ((zF k - bF k : Nat) : Int)) +
          (if 0 % 2 = 0 then ((b 0 : Int) - bF 0) else -((b 0 : Int) - bF 0)) = 2 * p 0
      simp only [altSumInt, Nat.zero_mod, if_true]
      omega
  | M + 1 => by
    obtain ⟨i1, ⟨q, hq⟩, ⟨q', hq'⟩⟩ := arith z b zF bF zK bK bR rz f p H1 H1' H2 H2' H3 H4 H4' H5 H8 H8' M
    have a1 := H1 M
    have a2 := H2 M
    have a3 := H3 M
    have a4 := H4 (M + 1)
    have a5 := H4' (M + 1)
    have a6 := H5 M
    have a7 := H8 (M + 1)
    have a8 := H8' (M + 1)
    have a9 := H8 M
    have a10 := H8' M
    rw [sumNat_succ, sumNat_succ, altSumInt_succ, altSumInt_succ]
    refine ⟨?_, ⟨q + p (M + 1) - ((b M : Int) - bF M), ?_⟩, ?_⟩
    · push_cast
      omega
    · push_cast
      omega
    · rcases Nat.mod_two_eq_zero_or_one M with hm | hm
      · have hm' : (M + 1) % 2 = 1 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        rw [if_pos hm] at hq'
        refine ⟨q' - p (M + 1), ?_⟩
        omega
      · have hm' : (M + 1) % 2 = 0 := by omega
        rw [if_pos hm', if_pos hm']
        rw [if_neg (by omega)] at hq'
        refine ⟨q' + p (M + 1), ?_⟩
        omega

/-- Real Lefschetz bound and parity. -/
theorem lefschetz (bPlus bMinus : Nat → Nat) : ∀ N : Nat,
    (-((sumNat N (fun k => bPlus k + bMinus k) : Nat) : Int) ≤
        altSumInt N (fun k => (bPlus k : Int) - (bMinus k : Int)) ∧
      altSumInt N (fun k => (bPlus k : Int) - (bMinus k : Int)) ≤
        ((sumNat N (fun k => bPlus k + bMinus k) : Nat) : Int)) ∧
    ∃ q : Int, altSumInt N (fun k => (bPlus k : Int) - (bMinus k : Int)) -
      altSumInt N (fun k => (bPlus k : Int) + (bMinus k : Int)) = 2 * q
  | 0 => by
    refine ⟨⟨?_, ?_⟩, ⟨-(bMinus 0 : Int), ?_⟩⟩ <;> simp only [altSumInt, sumNat] <;> omega
  | N + 1 => by
    obtain ⟨⟨h1, h2⟩, ⟨q, hq⟩⟩ := lefschetz bPlus bMinus N
    rw [altSumInt_succ, altSumInt_succ, sumNat_succ]
    by_cases hm : (N + 1) % 2 = 0
    · rw [if_pos hm, if_pos hm]
      refine ⟨⟨?_, ?_⟩, ⟨q - bMinus (N + 1), ?_⟩⟩ <;> push_cast <;> omega
    · rw [if_neg hm, if_neg hm]
      refine ⟨⟨?_, ?_⟩, ⟨q + bMinus (N + 1), ?_⟩⟩ <;> push_cast <;> omega

end OMA.S_mo_277157.Proof
namespace OMA.S_mo_277157.Proof

open OMA.S_mo_277157

/-! Part 6: Smith–Thom for `Z/2`-equivariant complexes. -/

theorem smith {N : Nat} (C : Z2ChainComplex N) :
    sumNat N (bettiFixed C) ≤ sumNat N (bettiTotal C) ∧
      2 ∣ (sumNat N (bettiTotal C) - sumNat N (bettiFixed C)) ∧
      (2 : Int) ∣ (altSumInt N (fun k => (bettiTotal C k : Int)) -
        altSumInt N (fun k => (bettiFixed C k : Int))) := by
  have key := arith (fun j => lg (isCycle C j)) (fun j => lg (isBoundary C j))
    (fun j => lg (fun v => isFixedVec (C.fDim j) (C.pDim j) v && isCycle C j v))
    (fun j => lg (isFixedBoundary C j)) (fun j => lg (ZK C j)) (fun j => lg (BK C j))
    (fun j => lg (BR C j)) (fun j => lg (RZ C j)) C.fDim C.pDim
    (rel1 C) (rel0 C) (rel2 C) (rel0' C) (rel3 C) (rel4 C) (rel4' C) (rel5 C) (rel8 C) (rel8' C) N
  obtain ⟨i1, ⟨q, hq⟩, ⟨q', hq'⟩⟩ := key
  have e6 := rel6 C
  have e6' := rel6' C
  have e7 := rel7 C
  have eT : sumNat N (bettiTotal C) =
      sumNat N (fun k => lg (isCycle C k) - lg (isBoundary C k)) := rfl
  have eF : sumNat N (bettiFixed C) = sumNat N (fun k =>
      lg (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v) -
        lg (isFixedBoundary C k)) := rfl
  have aT : altSumInt N (fun k => (bettiTotal C k : Int)) =
      altSumInt N (fun k => ((lg (isCycle C k) - lg (isBoundary C k) : Nat) : Int)) := rfl
  have aF : altSumInt N (fun k => (bettiFixed C k : Int)) = altSumInt N (fun k =>
      ((lg (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v) -
        lg (isFixedBoundary C k) : Nat) : Int)) := rfl
  rw [eT, eF, aT, aF]
  rw [e6, e6'] at i1 hq hq'
  have hbr : (0 : Int) ≤ lg (BR C N) := Int.natCast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · by_cases hN : N % 2 = 0
    · rw [if_pos hN] at hq'
      exact ⟨q', by omega⟩
    · rw [if_neg hN] at hq'
      exact ⟨q', by omega⟩

theorem sumNat_congr {N : Nat} {g h : Nat → Nat} (H : ∀ k, g k = h k) : sumNat N g = sumNat N h := by
  have : g = h := funext H
  rw [this]

theorem trivial_action {N : Nat} (C : Z2ChainComplex N) (hp : ∀ k, C.pDim k = 0) (k : Nat) :
    bettiFixed C k = bettiTotal C k := by
  have hfix : ∀ j (v : Vec (totalDim C j)), isFixedVec (C.fDim j) (C.pDim j) v = true := by
    intro j v
    refine (fix_iff _ _ v).2 (fun i hi => ?_)
    have h1 := hp j
    have h2 := i.2
    exact absurd h2 (by omega)
  have e1 : countVec (totalDim C k) (fun v => isFixedVec (C.fDim k) (C.pDim k) v && isCycle C k v) =
      countVec (totalDim C k) (isCycle C k) := by
    apply countVec_congr; intro v; rw [hfix k v]; rfl
  have e2 : countVec (totalDim C k) (isFixedBoundary C k) = countVec (totalDim C k) (isBoundary C k) := by
    apply countVec_congr; intro v
    show existsVec _ (fun w => isFixedVec (C.fDim (k + 1)) (C.pDim (k + 1)) w && vecEq (C.bdry k w) v) =
      existsVec _ (fun w => vecEq (C.bdry k w) v)
    have : (fun w => isFixedVec (C.fDim (k + 1)) (C.pDim (k + 1)) w && vecEq (C.bdry k w) v) =
        (fun w => vecEq (C.bdry k w) v) := by
      funext w; rw [hfix (k + 1) w]; rfl
    rw [this]
  unfold bettiFixed bettiTotal
  rw [e1, e2]

end OMA.S_mo_277157.Proof

theorem OMA.solution : type_of% @OMA.S_mo_277157.main := by
  refine ⟨fun N bPlus bMinus => ?_, fun N C => OMA.S_mo_277157.Proof.smith C,
    fun g c C h1 h2 => ?_, fun N C hp => ?_⟩
  · obtain ⟨⟨h1, h2⟩, ⟨q, hq⟩⟩ := OMA.S_mo_277157.Proof.lefschetz bPlus bMinus N
    exact ⟨⟨h1, h2⟩, ⟨q, hq⟩⟩
  · have := (OMA.S_mo_277157.Proof.smith C).1
    omega
  · exact OMA.S_mo_277157.Proof.sumNat_congr (fun k => OMA.S_mo_277157.Proof.trivial_action C hp k)
