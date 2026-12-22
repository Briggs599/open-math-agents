import OMAStatements.S_mo_196016

namespace OMA.S_mo_196016.Proof
open OMA.S_mo_196016

section
variable {V : Type} (F : F2VecData V)
theorem az (x : V) : F.add x F.zero = x := by rw [F.add_comm, F.zero_add]
theorem canc (x y z : V) : F.add (F.add x y) (F.add y z) = F.add x z := by
  rw [F.add_assoc, ← F.add_assoc y y z, F.add_self, F.zero_add]
theorem dbl {x : V} (h : x = F.add x x) : x = F.zero := by rw [h, F.add_self]
end

section
variable {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M)

theorem actz (a : A) : mod.act a mod.zero = mod.zero := by
  apply dbl mod.toF2VecData
  rw [← mod.act_add_right, mod.zero_add]

theorem zact (m : M) : mod.act H.zero m = mod.zero := by
  apply dbl mod.toF2VecData
  rw [← mod.act_add_left, H.zero_add]

theorem c0l (b : A) : H.cup1 H.zero b = H.zero := by
  apply dbl H.toF2VecData
  rw [← H.cup1_add_left, H.zero_add]

theorem c0r (a : A) : H.cup1 a H.zero = H.zero := by
  apply dbl H.toF2VecData
  rw [← H.cup1_add_right, H.zero_add]

theorem dcup (a b : A) (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    H.d (H.cup1 a b) = H.add (H.mul a b) (H.mul b a) := by
  have := H.cup1_comm_htpy a b
  rw [ha, hb, c0l, c0r, H.zero_add, az] at this; exact this

theorem key (m : M) (a b : A) (ha : H.d a = H.zero) (hb : H.d b = H.zero) (hm : mod.dM m = mod.zero) :
    mod.dM (mod.act (H.cup1 a b) m) = mod.add (mod.act (H.mul a b) m) (mod.act b (mod.act a m)) := by
  rw [mod.dM_act, hm, actz, az, dcup H a b ha hb, mod.act_add_left, mod.act_mul b a]
end

theorem part1 : ∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ m, rightAct mod m H.one = m) ∧
      (∀ m a b,
        mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
          (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
            (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
              (rightAssocHtpy (H := H) mod m a (H.d b)))) =
        mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b)) := by
  intro A M H mod
  refine ⟨fun m => mod.act_one m, fun m a b => ?_⟩
  unfold rightAssocHtpy rightAct
  rw [mod.dM_act, canc, ← mod.act_add_left, ← mod.act_add_left, H.cup1_comm_htpy,
    mod.act_add_left, mod.act_mul b a]

theorem part2 : ∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ a b, H.d a = H.zero → H.d b = H.zero →
        HomEq H.toF2VecData H.d (H.mul a b) (H.mul b a)) ∧
      (∀ m a b, mod.dM m = mod.zero → H.d a = H.zero → H.d b = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (rightAct mod m a) b) (rightAct mod m (H.mul a b))) ∧
      (∀ m₁ m₂ a₁ a₂, mod.dM m₁ = mod.zero → H.d a₂ = H.zero →
        HomEq mod.toF2VecData mod.dM m₁ m₂ → HomEq H.toF2VecData H.d a₁ a₂ →
        HomEq mod.toF2VecData mod.dM (rightAct mod m₁ a₁) (rightAct mod m₂ a₂)) := by
  intro A M H mod
  refine ⟨fun a b ha hb => ⟨H.cup1 a b, (dcup H a b ha hb).symm⟩,
    fun m a b hm ha hb => ⟨mod.act (H.cup1 a b) m, ?_⟩, fun m₁ m₂ a₁ a₂ hm ha ⟨z, hz⟩ ⟨w, hw⟩ => ?_⟩
  · rw [key H mod m a b ha hb hm]
    exact mod.add_comm _ _
  · refine ⟨mod.add (mod.act w m₁) (mod.act a₂ z), ?_⟩
    unfold rightAct
    rw [mod.dM_add, mod.dM_act, mod.dM_act, ← hw, ← hz, hm, ha, actz, zact, az, mod.zero_add,
      mod.act_add_left, mod.act_add_right, canc]

theorem part3 : ∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ m a b c,
        rightAssocHtpy (H := H) mod m (H.mul a b) c =
          mod.add (mod.act a (rightAssocHtpy (H := H) mod m b c))
            (rightAssocHtpy (H := H) mod (mod.act b m) a c)) ∧
      (∀ m a c, mod.dM m = mod.zero → H.d a = H.zero → H.d c = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c))) := by
  intro A M H mod
  refine ⟨fun m a b c => ?_, fun m a c hm ha hc => ⟨mod.act (H.cup1 a c) m, ?_⟩⟩
  · unfold rightAssocHtpy
    rw [H.hirsch, mod.act_add_left, mod.act_mul, mod.act_mul]
  · unfold rightAct
    rw [key H mod m a c ha hc hm, ← mod.act_mul, ← mod.act_mul]
    exact mod.add_comm _ _

theorem part4 : (let reg := regularLeftMod witnessHGA.toDGAlgF2
     witnessHGA.mul witnessX witnessY ≠ witnessHGA.mul witnessY witnessX ∧
     rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY ≠
       rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY) ∧
     rightAssocHtpy (H := witnessHGA) reg witnessHGA.one witnessX witnessY = witnessW ∧
     HomEq reg.toF2VecData reg.dM
       (rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY)
       (rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY))) := by
  intro reg
  refine ⟨fun h => ?_, fun h => ?_, rfl, ⟨witnessW, rfl⟩⟩
  · have := congrArg Vec5.z h
    exact absurd this (by decide)
  · have := congrArg Vec5.z h
    exact absurd this (by decide)

theorem main_proof : type_of% @OMA.S_mo_196016.main := ⟨part1, part2, part3, part4⟩

end OMA.S_mo_196016.Proof

theorem OMA.solution : type_of% @OMA.S_mo_196016.main := OMA.S_mo_196016.Proof.main_proof
