import OMAStatements.S_mo_124197

open OMA.S_mo_124197

theorem OMA.solution : type_of% @OMA.S_mo_124197.main := by
  intro C Q₁ Q₂ P A B
  let yac : Shape := (true,true,false,true)
  let α := C.mul (C.up a ya rfl A) Q₁
  let β := C.mul (C.up b yb rfl B) Q₂
  -- left-hand side
  have T1 : C.up y yc rfl (C.mul (C.down y ya rfl α) (C.down y yb rfl β)) =
      C.mul (C.up y yc rfl (C.down y ya rfl α)) (C.up y yc rfl (C.down y yb rfl β)) :=
    C.tensor (ij := rfl) _ _
  have B1 : C.up y yc rfl (C.down y ya rfl α) = C.down yc yac rfl (C.up ya yac rfl α) :=
    C.base (i := y) (j := ya) (k := yc) (l := yac) (ij := rfl) (ik := rfl) rfl rfl rfl rfl α
  have P1 : ∀ (X : C.D yac) (W : C.D yc),
      C.mul (C.down yc yac rfl X) W = C.down yc yac rfl (C.mul X (C.up yc yac rfl W)) :=
    fun X W => C.proj (ij := rfl) X W
  have S1 : ∀ Z : C.D yac, C.down c yc rfl (C.down yc yac rfl Z) = C.down c yac rfl Z :=
    fun Z => C.push (ij := rfl) (jk := rfl) rfl Z
  have T2 : ∀ (U W : C.D yc), C.up yc yac rfl (C.mul U W) =
      C.mul (C.up yc yac rfl U) (C.up yc yac rfl W) := fun U W => C.tensor (ij := rfl) U W
  have L1 : C.up yc yac rfl (C.up y yc rfl (C.down y yb rfl β)) =
      C.up y yac rfl (C.down y yb rfl β) := C.pull (ij := rfl) (jk := rfl) rfl _
  have B2 : C.up y yac rfl (C.down y yb rfl β) = C.down yac full rfl (C.up yb full rfl β) :=
    C.base (i := y) (j := yb) (k := yac) (l := full) (ij := rfl) (ik := rfl) rfl rfl rfl rfl β
  have P2 : ∀ (X : C.D full) (W : C.D yac),
      C.mul (C.down yac full rfl X) W = C.down yac full rfl (C.mul X (C.up yac full rfl W)) :=
    fun X W => C.proj (ij := rfl) X W
  have S2 : ∀ Z : C.D full, C.down c yac rfl (C.down yac full rfl Z) = C.down c full rfl Z :=
    fun Z => C.push (ij := rfl) (jk := rfl) rfl Z
  have T3 : ∀ (U W : C.D yac), C.up yac full rfl (C.mul U W) =
      C.mul (C.up yac full rfl U) (C.up yac full rfl W) := fun U W => C.tensor (ij := rfl) U W
  have L2 : C.up yac full rfl (C.up ya yac rfl α) = C.up ya full rfl α :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  have L3 : C.up yac full rfl (C.up yc yac rfl P) = C.up yc full rfl P :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  have Ta : C.up ya full rfl α = C.mul (C.up ya full rfl (C.up a ya rfl A)) (C.up ya full rfl Q₁) :=
    C.tensor (ij := rfl) _ _
  have Tb : C.up yb full rfl β = C.mul (C.up yb full rfl (C.up b yb rfl B)) (C.up yb full rfl Q₂) :=
    C.tensor (ij := rfl) _ _
  have La : C.up ya full rfl (C.up a ya rfl A) = C.up a full rfl A :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  have Lb : C.up yb full rfl (C.up b yb rfl B) = C.up b full rfl B :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  -- right-hand side
  have P3 : ∀ (X : C.D full) (W : C.D abc),
      C.mul (C.down abc full rfl X) W = C.down abc full rfl (C.mul X (C.up abc full rfl W)) :=
    fun X W => C.proj (ij := rfl) X W
  have S3 : ∀ Z : C.D full, C.down c abc rfl (C.down abc full rfl Z) = C.down c full rfl Z :=
    fun Z => C.push (ij := rfl) (jk := rfl) rfl Z
  have T4 : C.up abc full rfl (C.mul (C.up a abc rfl A) (C.up b abc rfl B)) =
      C.mul (C.up abc full rfl (C.up a abc rfl A)) (C.up abc full rfl (C.up b abc rfl B)) :=
    C.tensor (ij := rfl) _ _
  have L4 : C.up abc full rfl (C.up a abc rfl A) = C.up a full rfl A :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  have L5 : C.up abc full rfl (C.up b abc rfl B) = C.up b full rfl B :=
    C.pull (ij := rfl) (jk := rfl) rfl _
  have hA := @C.assoc full
  have hC := @C.comm full
  -- abbreviations at full
  let uA := C.up a full rfl A
  let uB := C.up b full rfl B
  let u1 := C.up ya full rfl Q₁
  let u2 := C.up yb full rfl Q₂
  let uP := C.up yc full rfl P
  have lhs : C.down c yc rfl (C.mul (C.up y yc rfl (C.mul (C.down y ya rfl α)
      (C.down y yb rfl β))) P) =
      C.down c full rfl (C.mul (C.mul uB u2) (C.mul (C.mul uA u1) uP)) := by
    rw [T1, B1, C.assoc, P1, S1, T2, L1, B2]
    have e1 : C.mul (C.up ya yac rfl α) (C.mul (C.down yac full rfl (C.up yb full rfl β))
        (C.up yc yac rfl P)) = C.mul (C.down yac full rfl (C.up yb full rfl β))
        (C.mul (C.up ya yac rfl α) (C.up yc yac rfl P)) := by
      rw [← C.assoc, C.comm (C.up ya yac rfl α), C.assoc]
    rw [e1, P2, S2, T3, L2, L3, Ta, Tb, La, Lb]
  have rhs : C.down c abc rfl (C.mul (kernel C Q₁ Q₂ P)
      (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) =
      C.down c full rfl (C.mul (C.mul (C.mul u1 u2) uP) (C.mul uA uB)) := by
    show C.down c abc rfl (C.mul (C.down abc full rfl (C.mul (C.mul u1 u2) uP))
      (C.mul (C.up a abc rfl A) (C.up b abc rfl B))) = _
    rw [P3, S3, T4, L4, L5]
  rw [lhs, rhs]
  have ac : C.mul (C.mul uB u2) (C.mul (C.mul uA u1) uP) =
      C.mul (C.mul (C.mul u1 u2) uP) (C.mul uA uB) := by
    haveI : Std.Associative (@Calc.mul C full) := ⟨hA⟩
    haveI : Std.Commutative (@Calc.mul C full) := ⟨hC⟩
    ac_rfl
  rw [ac]
