import OMAStatements.S_mo_121879

namespace OMA.S_mo_121879.D230
open OMA.S_mo_121879

theorem p1 : ∀ p : ℚ × ℚ, M (M (M p)) = p := by
  intro p
  refine Prod.ext ?_ ?_ <;> simp only [M] <;> ring

theorem p2 : ∀ a b c d : ℚ,
    b = -c → -a-b = -d → d = a-c → -c-d = b-d →
    a*a+b*c = a → a*b+b*d = b → c*a+d*c = c → c*b+d*d = d →
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  intro a b c d h1 _ h3 _ e1 _ e3 _
  subst h1
  subst h3
  by_cases hc : c = 0
  · subst hc
    have ha : a * (a - 1) = 0 := by first | linarith | nlinarith [e1]
    rcases mul_eq_zero.mp ha with h | h
    · left; exact ⟨h, by simp, rfl, by simp [h]⟩
    · right
      have h' : a = 1 := by linarith
      exact ⟨h', by simp, rfl, by simp [h']⟩
  · exfalso
    have h5 : c * (2 * a - c - 1) = 0 := by first | linarith | nlinarith [e3]
    rcases mul_eq_zero.mp h5 with h | h
    · exact hc h
    · have hc' : c = 2 * a - 1 := by linarith
      subst hc'
      nlinarith [sq_nonneg (2 * a - 1)]

section P3
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

theorem Mline (z : F) (hz : z ^ 2 + z + 1 = 0) (p : V × V) (hp : line z p) : line z (M p) := by
  unfold line at *
  show p.1 - p.2 = -(z • -p.2)
  rw [hp]
  calc p.1 - -(z • p.1) = (1 + z) • p.1 := by rw [sub_neg_eq_add, add_smul, one_smul]
    _ = (-(z * z)) • p.1 := by
      congr 1
      have h0 : (1 + z) + z * z = 0 := by rw [← hz]; ring
      first
        | exact eq_neg_of_add_eq_zero_left h0
        | (rw [← sub_eq_zero, sub_neg_eq_add]; exact h0)
    _ = -(z • -(-(z • p.1))) := by rw [neg_neg, smul_smul, neg_smul]

theorem iterLine (z : F) (hz : z ^ 2 + z + 1 = 0) :
    ∀ (n : ℕ) (p : V × V), line z p → line z ((M^[n]) p) := by
  intro n
  induction n with
  | zero => intro p hp; exact hp
  | succ k ih =>
    intro p hp
    show line z ((M^[k]) (M p))
    exact ih _ (Mline z hz p hp)

end P3

theorem p3 : ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
      (z : F), z^2 + z + 1 = 0 →
      (∃ p : V × V, line z p ∧ p ≠ 0) ∧
      (∃ p : V × V, ¬ line z p) ∧
      (∀ p q : V × V, line z p → line z q → line z (p+q)) ∧
      (∀ (r : F) (p : V × V), line z p → line z (r • p)) ∧
      (∀ (T : V →ₗ[F] V) (n : ℕ) (p : V × V), line z p →
        line z ((M^[n]) (T p.1,T p.2))) := by
  intro F V _ _ _ _ z hz
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨⟨(v, -(z • v)), rfl, fun h => hv (congrArg Prod.fst h)⟩, ⟨(0, v), fun h => hv ?_⟩,
    fun p q hp hq => ?_, fun r p hp => ?_, fun T n p hp => ?_⟩
  · have h' : v = -(z • (0 : V)) := h
    rw [smul_zero, neg_zero] at h'
    exact h'
  · unfold line at *
    show p.2 + q.2 = -(z • (p.1 + q.1))
    rw [hp, hq, smul_add, neg_add]
  · unfold line at *
    show r • p.2 = -(z • (r • p.1))
    rw [hp, smul_neg, smul_comm r z]
  · refine iterLine z hz n _ ?_
    unfold line at *
    show T p.2 = -(z • T p.1)
    rw [hp, map_neg, map_smul]

end OMA.S_mo_121879.D230

theorem OMA.solution : type_of% @OMA.S_mo_121879.main :=
  ⟨OMA.S_mo_121879.D230.p1, OMA.S_mo_121879.D230.p2, OMA.S_mo_121879.D230.p3⟩
