import OMAStatements.S_mo_59017

open OMA.S_mo_59017

theorem m59_neg {G : Type*} [AddCommGroup G] {a b : G} (h : b = 0) (hab : a = -b) : a = 0 := by
  rw [hab, h, neg_zero]

section M59
variable {Γ V W U : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
  [AddCommGroup W] [DistribMulAction Γ W] [AddCommGroup U] [DistribMulAction Γ U]

theorem m59_sub_left (B : EquivPairing Γ V W U) (a b : V) (w : W) :
    B.toFun (a - b) w = B.toFun a w - B.toFun b w := by
  have h := B.map_add_left (a - b) b w
  rw [sub_add_cancel] at h
  rw [h]
  grind

theorem m59_sub_right (B : EquivPairing Γ V W U) (v : V) (a b : W) :
    B.toFun v (a - b) = B.toFun v a - B.toFun v b := by
  have h := B.map_add_right v (a - b) b
  rw [sub_add_cancel] at h
  rw [h]
  grind

theorem m59_z1 (u : Γ → V) (h1 : ∀ g h : Γ, d1 u g h = 0) (g h : Γ) :
    u (g * h) = g • u h + u g := by
  rw [← sub_eq_zero]
  exact m59_neg (h1 g h) (by simp only [d1]; grind)

end M59

theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ J P V _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v g h
      simp only [d1, d0, smul_sub, mul_smul]
      grind
    · intro u g h k
      simp only [d2, d1, smul_sub, smul_add, mul_smul, mul_assoc]
      grind
    · intro v
      constructor
      · intro g h
        simp only [d1c, d1, d0c, d0, smul_sub, mul_smul]
        grind
      · intro j p
        simp only [d1c, d0c, d0]
        grind
    · intro x
      constructor
      · intro g h k
        simp only [d2c, d1c, d2, d1, smul_sub, smul_add, mul_smul, mul_assoc]
        grind
      · intro j p q
        simp only [d2c, d1c, d1, smul_sub, smul_add, mul_smul, Subgroup.coe_mul]
        grind
  · intro Γ _ J P V _ _ c hc
    refine ⟨⟨fun g h => ?_, fun j p => ?_⟩, ⟨?_, ?_⟩⟩
    · simp [d1c, d1]
    · simp only [d1c, hc j p, sub_self]
    · rintro ⟨v, h1, h2⟩
      refine ⟨v, fun g => ?_, fun j => h2 j⟩
      have e : (0 : V) = g • v - v := h1 g
      exact (sub_eq_zero.mp e.symm)
    · rintro ⟨v, hv, hcv⟩
      refine ⟨v, fun g => ?_, fun j => hcv j⟩
      show (0 : V) = g • v - v
      rw [hv g, sub_self]
  · intro Γ _ J P V _ _ x hx
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun j => x.2 j - v, fun j p => ?_, v, fun g => hv g, fun j => ?_⟩
      · have h2 : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        have h3 : x.1 p.1 = p.1 • v - v := hv p.1
        rw [h3] at h2
        rw [smul_sub]
        calc p.1 • x.2 j - p.1 • v = (p.1 • x.2 j - x.2 j) - (p.1 • v - v) + (x.2 j - v) := by grind
          _ = x.2 j - v := by rw [← h2]; grind
      · show x.2 j - (x.2 j - v) = v
        grind
    · rintro ⟨c, -, v, hv, -⟩
      exact ⟨v, hv⟩
  · intro Γ _ J P V _ _ u hu
    constructor
    · rintro ⟨v, -, h2⟩
      exact ⟨hu, fun j => ⟨v j, fun p => sub_eq_zero.mp (h2 j p)⟩⟩
    · rintro ⟨-, hp⟩
      choose v hv using hp
      refine ⟨v, ⟨fun g h => hu g h, fun j p => ?_⟩⟩
      show u p.1 - (p.1 • v j - v j) = 0
      rw [hv j p, sub_self]
  · intro Γ _ J P V _ _
    refine ⟨fun α hα => ⟨⟨fun g h k => ?_, fun j p q => ?_⟩, ⟨?_, ?_⟩⟩, fun y hy => ⟨?_, ?_⟩⟩
    · simp [d2c, d2]
    · show (0 : V) - (p.1 • α j q - α j (p * q) + α j p) = 0
      rw [hα j p q, sub_zero]
    · rintro ⟨x, h1, h2⟩
      refine ⟨x.1, fun g h => (h1 g h).symm, fun j => ⟨x.2 j, fun p => ?_⟩⟩
      have e : α j p = x.1 p.1 - (p.1 • x.2 j - x.2 j) := h2 j p
      rw [e]
      grind
    · rintro ⟨u, hu, hv⟩
      choose v hv using hv
      refine ⟨(u, v), fun g h => ?_, fun j p => ?_⟩
      · show (0 : V) = d1 u g h
        exact (hu g h).symm
      · show α j p = u p.1 - (p.1 • v j - v j)
        rw [← hv j p]
        grind
    · rintro ⟨u, hu⟩
      refine ⟨fun j p => y.2 j p - u p.1, fun j p q => ?_, (u, fun _ => 0), fun g h => hu g h,
        fun j p => ?_⟩
      · have h1 : y.1 p.1 q.1 - (p.1 • y.2 j q - y.2 j (p * q) + y.2 j p) = 0 := hy.2 j p q
        have h2 : y.1 p.1 q.1 = p.1 • u q.1 - u (p.1 * q.1) + u p.1 := hu p.1 q.1
        rw [h2] at h1
        simp only [smul_sub, Subgroup.coe_mul]
        exact m59_neg h1 (by grind)
      · show y.2 j p - (y.2 j p - u p.1) = u p.1 - (p.1 • (0 : V) - 0)
        rw [smul_zero]
        grind
    · rintro ⟨α, -, x, h1, -⟩
      exact ⟨x.1, h1⟩
  · intro Γ _ J _ j₁ j₂ hj P V _ _ v₀ hv₀ htriv
    refine ⟨((fun _ => 0), fun j => if j = j₁ then v₀ else 0), ⟨fun g h => ?_, fun j p => ?_⟩, ?_,
      ⟨0, fun g => ?_⟩⟩
    · simp [d1c, d1]
    · simp only [d1c, htriv, sub_self]
    · rintro ⟨v, -, h2⟩
      have e1 : (if j₁ = j₁ then v₀ else 0) = v := h2 j₁
      have e2 : (if j₂ = j₁ then v₀ else 0) = v := h2 j₂
      rw [if_pos rfl] at e1
      rw [if_neg (Ne.symm hj)] at e2
      exact hv₀ (e1.trans e2.symm)
    · show (0 : V) = g • (0 : V) - 0
      rw [smul_zero, sub_zero]
  · intro Γ _ J P V _ _ W _ _ U _ _ B x u₂
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ⟨fun g h k => ?_, fun j p q => ?_⟩, fun h1 h2 => ?_,
      fun h1 h2 => ?_⟩
    · intro g h k
      have e1 := m59_z1 x.1 h1 g h
      have e2 := m59_z1 u₂ h2 h k
      simp only [d2, cup1, e1, e2, smul_add, mul_smul, B.map_add_left, B.map_add_right,
        ← B.map_smul]
      grind
    · have e1 := m59_z1 x.1 h1.1 g h
      have e2 := m59_z1 u₂ h2 h k
      simp only [d2c, cup1c, d2, cup1, e1, e2, smul_add, mul_smul, B.map_add_left,
        B.map_add_right, ← B.map_smul]
      grind
    · have e3 : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (h1.2 j p)
      have e4 := m59_z1 u₂ h2 p.1 q.1
      simp only [d2c, cup1c, cup1, Subgroup.coe_mul, e3, e4, smul_add, B.map_add_right,
        m59_sub_left, ← B.map_smul]
      grind
    · obtain ⟨v, hv1, hv2⟩ := h1
      refine ⟨(fun g => B.toFun v (u₂ g), fun _ => 0), fun g h => ?_, fun j p => ?_⟩
      · have e1 : x.1 g = g • v - v := hv1 g
        have e2 := m59_z1 u₂ h2 g h
        show B.toFun (x.1 g) (g • u₂ h) =
          g • B.toFun v (u₂ h) - B.toFun v (u₂ (g * h)) + B.toFun v (u₂ g)
        rw [e1, e2, m59_sub_left, B.map_add_right, ← B.map_smul]
        grind
      · have e : x.2 j = v := hv2 j
        show B.toFun (x.2 j) (u₂ p.1) = B.toFun v (u₂ p.1) - (p.1 • (0 : U) - 0)
        rw [e, smul_zero, sub_zero, sub_zero]
    · obtain ⟨w, hw⟩ := h2
      refine ⟨(fun g => -B.toFun (x.1 g) (g • w), fun j => -B.toFun (x.2 j) w), fun g h => ?_,
        fun j p => ?_⟩
      · have e1 := m59_z1 x.1 h1.1 g h
        have e2 : u₂ h = h • w - w := hw h
        show B.toFun (x.1 g) (g • u₂ h) = g • -B.toFun (x.1 h) (h • w) -
          -B.toFun (x.1 (g * h)) ((g * h) • w) + -B.toFun (x.1 g) (g • w)
        simp only [e1, e2, smul_sub, smul_neg, mul_smul, B.map_add_left, m59_sub_right,
          ← B.map_smul]
        grind
      · have e3 : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (h1.2 j p)
        have e2 : u₂ p.1 = p.1 • w - w := hw p.1
        show B.toFun (x.2 j) (u₂ p.1) = -B.toFun (x.1 p.1) (p.1 • w) -
          (p.1 • -B.toFun (x.2 j) w - -B.toFun (x.2 j) w)
        simp only [e2, e3, smul_neg, m59_sub_left, m59_sub_right, ← B.map_smul]
        grind
