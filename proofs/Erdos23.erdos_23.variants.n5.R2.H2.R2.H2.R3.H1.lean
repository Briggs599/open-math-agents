import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R3
import Mathlib

namespace E23Arith

def Emn (x y : Nat) : Nat := if x ≤ y then x else y

theorem Emn_eq (x y : Nat) : Emn x y = min x y := by
  unfold Emn
  split
  · exact (Nat.min_eq_left (by assumption)).symm
  · exact (Nat.min_eq_right (by omega)).symm

theorem Emn_mono {x y x' y' : Nat} (hx : x' ≤ x) (hy : y' ≤ y) : Emn x' y' ≤ Emn x y := by
  unfold Emn
  split <;> split <;> omega

def EcA (p q u v x y : Nat) : Bool := decide (p * q + Emn (u + v + x) y ≤ 19 + u * v)

theorem EcA_mono {p q u v x y x' y' : Nat} (h : EcA p q u v x y = true) (hx : x' ≤ x) (hy : y' ≤ y) :
    EcA p q u v x' y' = true := by
  unfold EcA at *
  have h1 := of_decide_eq_true h
  have h2 : Emn (u + v + x') y' ≤ Emn (u + v + x) y := Emn_mono (by omega) hy
  exact decide_eq_true (by omega)

def Ecnd (p q c d : Nat) : Bool :=
  decide (p * q + Emn (p + c) d ≤ 19 ∧ p * q + Emn (q + c) d ≤ 19 ∧ p * q + Emn (c + 1) d ≤ 19)

theorem Ecnd_sound {p q c d u v x y : Nat} (h : Ecnd p q c d = true) (hu : u ≤ p) (hv : v ≤ q)
    (hx : x ≤ c) (hy : y ≤ d) : EcA p q u v x y = true := by
  have h0 := of_decide_eq_true h
  unfold EcA
  apply decide_eq_true
  rcases Nat.eq_zero_or_pos u with hu0 | hu0
  · subst hu0
    have : Emn (0 + v + x) y ≤ Emn (q + c) d := Emn_mono (by omega) hy
    rw [Nat.zero_mul]
    omega
  rcases Nat.eq_zero_or_pos v with hv0 | hv0
  · subst hv0
    have : Emn (u + 0 + x) y ≤ Emn (p + c) d := Emn_mono (by omega) hy
    rw [Nat.mul_zero]
    omega
  obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have e : (u' + 1) * (v' + 1) = u' * v' + u' + v' + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_one]
    omega
  rw [e]
  generalize u' * v' = W
  generalize p * q = PQ at h0 ⊢
  have m1 : Emn (u' + 1 + (v' + 1) + x) y ≤ u' + 1 + (v' + 1) + x := by unfold Emn; split <;> omega
  have m2 : Emn (u' + 1 + (v' + 1) + x) y ≤ y := by unfold Emn; split <;> omega
  have m3 : Emn (c + 1) d = c + 1 ∨ Emn (c + 1) d = d := by unfold Emn; split <;> omega
  have m4 : Emn (c + 1) d ≤ c + 1 := by unfold Emn; split <;> omega
  have m5 : Emn (c + 1) d ≤ d := by unfold Emn; split <;> omega
  omega

def EA0 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool := EcA a0 a1 t0 t1 t3 (t2 + t4)
def EA1 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool := EcA a1 a2 t1 t2 t4 (t3 + t0)
def EA2 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool := EcA a2 a3 t2 t3 t0 (t4 + t1)
def EA3 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool := EcA a3 a4 t3 t4 t1 (t0 + t2)
def EA4 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool := EcA a4 a0 t4 t0 t2 (t1 + t3)

def Efull (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Bool :=
  EA0 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 || EA1 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 ||
  EA2 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 || EA3 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 ||
  EA4 a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 ||
  decide (t0 * t1 = 0 ∧ t1 * t2 = 0 ∧ t2 * t3 = 0 ∧ t3 * t4 = 0 ∧ t4 * t0 = 0) ||
  decide (t0 = 0 ∧ t2 = 0 ∧ t3 = 1 ∧ t4 = a4) ||
  decide (t0 = 0 ∧ t3 = 0 ∧ t2 = 1 ∧ t1 = a1)

def Equick (a0 a1 a2 a3 a4 : Nat) : Bool :=
  Ecnd a0 a1 a3 (a2 + a4) || Ecnd a1 a2 a4 (a3 + a0) || Ecnd a2 a3 a0 (a4 + a1) ||
  Ecnd a3 a4 a1 (a0 + a2) || Ecnd a4 a0 a2 (a1 + a3)

def EallUpTo (n : Nat) (f : Nat → Bool) : Bool := (List.range (n + 1)).all f

theorem EallUpTo_spec {n : Nat} {f : Nat → Bool} (h : EallUpTo n f = true) (k : Nat) (hk : k ≤ n) :
    f k = true := by
  unfold EallUpTo at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.mpr (by omega))

theorem Eor_split {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  revert h; cases a <;> cases b <;> decide

def Eslow (a0 a1 a2 a3 a4 : Nat) : Bool :=
  EallUpTo a0 fun t0 => EallUpTo a1 fun t1 =>
    EA0 a0 a1 a2 a3 a4 t0 t1 a2 a3 a4 || EallUpTo a2 fun t2 =>
    EA1 a0 a1 a2 a3 a4 t0 t1 t2 a3 a4 || EallUpTo a3 fun t3 =>
    EA2 a0 a1 a2 a3 a4 t0 t1 t2 t3 a4 || EallUpTo a4 fun t4 =>
    Efull a0 a1 a2 a3 a4 t0 t1 t2 t3 t4

def Echk (a0 a1 a2 a3 a4 : Nat) : Bool := Equick a0 a1 a2 a3 a4 || Eslow a0 a1 a2 a3 a4

def Etop (k : Nat) : Bool :=
  EallUpTo 22 fun a1 => EallUpTo 22 fun a2 => EallUpTo 22 fun a3 =>
    !(decide (k ≤ a1 ∧ k ≤ a2 ∧ k ≤ a3 ∧ k + a1 + a2 + a3 + k ≤ 22)) ||
    Echk k a1 a2 a3 (22 - k - a1 - a2 - a3)

theorem Etop0 : Etop 0 = true := by decide +kernel
theorem Etop1 : Etop 1 = true := by decide +kernel
theorem Etop2 : Etop 2 = true := by decide +kernel
theorem Etop3 : Etop 3 = true := by decide +kernel
theorem Etop4 : Etop 4 = true := by decide +kernel

/-- The arithmetic disjunction, for ten naturals (the index `i` of the statement runs over `Fin 5`). -/
def EConcl (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) : Prop :=
  EcA a0 a1 t0 t1 t3 (t2 + t4) = true ∨ EcA a1 a2 t1 t2 t4 (t3 + t0) = true ∨
  EcA a2 a3 t2 t3 t0 (t4 + t1) = true ∨ EcA a3 a4 t3 t4 t1 (t0 + t2) = true ∨
  EcA a4 a0 t4 t0 t2 (t1 + t3) = true ∨
  (t0 * t1 = 0 ∧ t1 * t2 = 0 ∧ t2 * t3 = 0 ∧ t3 * t4 = 0 ∧ t4 * t0 = 0) ∨
  (t0 = 0 ∧ t2 = 0 ∧ t3 = 1 ∧ t4 = a4) ∨
  (t0 = 0 ∧ t3 = 0 ∧ t2 = 1 ∧ t1 = a1)

theorem Efull_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat}
    (h : Efull a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 = true) : EConcl a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 := by
  unfold Efull at h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  rcases Eor_split h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (of_decide_eq_true h)))))))

theorem Echk_sound {a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat} (h : Echk a0 a1 a2 a3 a4 = true)
    (h0 : t0 ≤ a0) (h1 : t1 ≤ a1) (h2 : t2 ≤ a2) (h3 : t3 ≤ a3) (h4 : t4 ≤ a4) :
    EConcl a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 := by
  unfold Echk at h
  rcases Eor_split h with hq | hs
  · unfold Equick at hq
    rcases Eor_split hq with hq | hq
    rcases Eor_split hq with hq | hq
    rcases Eor_split hq with hq | hq
    rcases Eor_split hq with hq | hq
    · exact Or.inl (Ecnd_sound hq h0 h1 h3 (by omega))
    · exact Or.inr (Or.inl (Ecnd_sound hq h1 h2 h4 (by omega)))
    · exact Or.inr (Or.inr (Or.inl (Ecnd_sound hq h2 h3 h0 (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Ecnd_sound hq h3 h4 h1 (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Ecnd_sound hq h4 h0 h2 (by omega))))))
  · unfold Eslow at hs
    have s1 := EallUpTo_spec (EallUpTo_spec hs t0 h0) t1 h1
    rcases Eor_split s1 with s1 | s1
    · exact Or.inl (EcA_mono s1 h3 (by omega))
    have s2 := EallUpTo_spec s1 t2 h2
    rcases Eor_split s2 with s2 | s2
    · exact Or.inr (Or.inl (EcA_mono s2 h4 (by omega)))
    have s3 := EallUpTo_spec s2 t3 h3
    rcases Eor_split s3 with s3 | s3
    · exact Or.inr (Or.inr (Or.inl (EcA_mono s3 (Nat.le_refl _) (by omega))))
    exact Efull_sound (EallUpTo_spec s3 t4 h4)

theorem Etop_sound {k a1 a2 a3 : Nat} (h : Etop k = true) (g1 : k ≤ a1) (g2 : k ≤ a2) (g3 : k ≤ a3)
    (g4 : k + a1 + a2 + a3 + k ≤ 22) : Echk k a1 a2 a3 (22 - k - a1 - a2 - a3) = true := by
  have h' := EallUpTo_spec (EallUpTo_spec (EallUpTo_spec h a1 (by omega)) a2 (by omega)) a3 (by omega)
  rcases Eor_split h' with h' | h'
  · have hd : decide (k ≤ a1 ∧ k ≤ a2 ∧ k ≤ a3 ∧ k + a1 + a2 + a3 + k ≤ 22) = true :=
      decide_eq_true ⟨g1, g2, g3, g4⟩
    rw [hd] at h'
    exact absurd h' (by decide)
  · exact h'

theorem Emain10 (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 : Nat) (hs : a0 + a1 + a2 + a3 + a4 = 22)
    (h0 : t0 ≤ a0) (h1 : t1 ≤ a1) (h2 : t2 ≤ a2) (h3 : t3 ≤ a3) (h4 : t4 ≤ a4)
    (m1 : a0 ≤ a1) (m2 : a0 ≤ a2) (m3 : a0 ≤ a3) (m4 : a0 ≤ a4) :
    EConcl a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 := by
  have e4 : a4 = 22 - a0 - a1 - a2 - a3 := by omega
  have hk : a0 ≤ 4 := by omega
  have ht : Etop a0 = true := by
    rcases (by omega : a0 = 0 ∨ a0 = 1 ∨ a0 = 2 ∨ a0 = 3 ∨ a0 = 4) with e | e | e | e | e <;>
      subst e
    · exact Etop0
    · exact Etop1
    · exact Etop2
    · exact Etop3
    · exact Etop4
  have hc := Etop_sound ht m1 m2 m3 (by omega)
  rw [← e4] at hc
  exact Echk_sound hc h0 h1 h2 h3 h4


theorem EcA_prop {p q u v x y : Nat} (h : EcA p q u v x y = true) :
    p * q + min (u + v + x) y ≤ 19 + u * v := by
  have h' := of_decide_eq_true h
  rw [Emn_eq] at h'
  exact h'

theorem Ebridge (a t : Fin 5 → Nat)
    (h : EConcl (a 0) (a 1) (a 2) (a 3) (a 4) (t 0) (t 1) (t 2) (t 3) (t 4)) :
    (∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 19+t i*t (i+1)) ∨
    (∀ i,t i*t (i+1)=0) ∨
    (t 0=0 ∧ t 2=0 ∧ t 3=1 ∧ t 4=a 4) ∨ (t 0=0 ∧ t 3=0 ∧ t 2=1 ∧ t 1=a 1) := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl ⟨0, EcA_prop h⟩
  · exact Or.inl ⟨1, EcA_prop h⟩
  · exact Or.inl ⟨2, EcA_prop h⟩
  · exact Or.inl ⟨3, EcA_prop h⟩
  · exact Or.inl ⟨4, EcA_prop h⟩
  · refine Or.inr (Or.inl ?_)
    obtain ⟨b0, b1, b2, b3, b4⟩ := h
    intro i
    rcases i with ⟨_ | _ | _ | _ | _ | n, hi⟩
    · exact b0
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact absurd hi (by omega)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))


theorem Efinal (a t : Fin 5 → ℕ) (hs : ∑ i, a i = 22) (ht : t ≤ a) (hm : ∀ i, a 0 ≤ a i) :
    (∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 19+t i*t (i+1)) ∨
    (∀ i,t i*t (i+1)=0) ∨
    (t 0=0 ∧ t 2=0 ∧ t 3=1 ∧ t 4=a 4) ∨ (t 0=0 ∧ t 3=0 ∧ t 2=1 ∧ t 1=a 1) := by
  rw [Fin.sum_univ_five] at hs
  have ht' : ∀ i, t i ≤ a i := ht
  exact Ebridge a t (Emain10 _ _ _ _ _ _ _ _ _ _ hs (ht' 0) (ht' 1) (ht' 2) (ht' 3) (ht' 4)
    (hm 1) (hm 2) (hm 3) (hm 4))

end E23Arith

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R3.H1 := by
  intro a t hs ht hm
  exact E23Arith.Efinal a t hs ht hm
