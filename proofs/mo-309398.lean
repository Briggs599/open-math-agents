import OMAStatements.S_mo_309398

namespace OMA.S_mo_309398.D185
open OMA.S_mo_309398
section K
variable (G : Grp)
theorem mi (a : G.carrier) : G.mul a (G.inv a) = G.one :=
 calc G.mul a (G.inv a) = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
  _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [G.inv_mul]
  _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by simp only [G.mul_assoc]
  _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.inv_mul, G.one_mul]
  _ = G.one := G.inv_mul _
theorem mo (a : G.carrier) : G.mul a G.one = a := by rw [← G.inv_mul a, ← G.mul_assoc, mi, G.one_mul]
theorem iu (x y : G.carrier) (h : G.mul x y = G.one) : x = G.inv y := by
 rw [← mo G x, ← mi G y, ← G.mul_assoc, h, G.one_mul]
theorem ii (a : G.carrier) : G.inv (G.inv a) = a := (iu G a (G.inv a) (mi G a)).symm
theorem lc (a b c : G.carrier) (h : G.mul a b = G.mul a c) : b = c := by
 rw [← G.one_mul b, ← G.inv_mul a, G.mul_assoc, h, ← G.mul_assoc, G.inv_mul, G.one_mul]
theorem pi (x y : G.carrier) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) :=
 (iu G _ _ (by rw [G.mul_assoc, ← G.mul_assoc (G.inv x), G.inv_mul, G.one_mul, G.inv_mul])).symm
theorem cl (a x : G.carrier) : G.mul a (G.mul (G.inv a) x) = x := by rw [← G.mul_assoc, mi, G.one_mul]
theorem cl' (a x : G.carrier) : G.mul (G.inv a) (G.mul a x) = x := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
end K
section A
variable (V : AbGrp)
theorem az (a : V.carrier) : V.add a V.zero = a := by rw [V.add_comm, V.zero_add]
theorem na (a : V.carrier) : V.add (V.neg a) a = V.zero := by rw [V.add_comm, V.add_neg]
theorem z2 (x : V.carrier) (h : x = V.add x x) : x = V.zero := by
 have := congrArg (V.add (V.neg x)) h; rw [← V.add_assoc, na, V.zero_add] at this; exact this.symm
theorem sb (x y : V.carrier) (h : V.add x (V.neg y) = V.zero) : x = y := by
 rw [← az V x, ← na V y, ← V.add_assoc, h, V.zero_add]
end A
section X
variable (X : CrossedMod)
theorem b1 : X.bd X.H.one = X.G.one := by
 have := X.bd_mul X.H.one X.H.one; rw [X.H.one_mul] at this
 exact (lc X.G _ _ _ (this.symm.trans (mo X.G _).symm))
theorem bi (h : X.H.carrier) : X.bd (X.H.inv h) = X.G.inv (X.bd h) := iu X.G _ _ (by rw [← X.bd_mul, X.H.inv_mul, b1])
def rr (a b : X.G.carrier) : Prop := ∃ h, b = X.G.mul a (X.bd h)
abbrev QG : Grp where
 carrier := Quot (rr X)
 one := Quot.mk _ X.G.one
 mul := Quot.lift (fun a => Quot.lift (fun b => Quot.mk (rr X) (X.G.mul a b)) fun b b' ⟨h, e⟩ => Quot.sound ⟨h, by rw [e, X.G.mul_assoc]⟩)
  fun a a' ⟨h, e⟩ => funext (Quot.ind fun b => Quot.sound ⟨X.act (X.G.inv b) h, by
   rw [e, X.equivar, ii]; simp only [X.G.mul_assoc, cl]⟩)
 inv := Quot.lift (fun a => Quot.mk (rr X) (X.G.inv a)) fun a a' ⟨h, e⟩ => Quot.sound ⟨X.act a (X.H.inv h), by
   rw [e, pi, X.equivar, bi]; simp only [X.G.mul_assoc, cl']⟩
 mul_assoc a b c := by
  induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
  exact congrArg (Quot.mk _) (X.G.mul_assoc _ _ _)
 one_mul a := by induction a using Quot.ind; exact congrArg (Quot.mk _) (X.G.one_mul _)
 inv_mul a := by induction a using Quot.ind; exact congrArg (Quot.mk _) (X.G.inv_mul _)
theorem ker (g : X.G.carrier) : (Quot.mk (rr X) g : (QG X).carrier) = (QG X).one ↔ ∃ h, X.bd h = g := by
 constructor
 · intro e
   have := congrArg (Quot.lift (fun x => ∃ h, X.bd h = x) fun a b ⟨h, e⟩ => propext ⟨fun ⟨h', e'⟩ => ⟨X.H.mul h' h, by rw [X.bd_mul, e', e]⟩,
     fun ⟨h', e'⟩ => ⟨X.H.mul h' (X.H.inv h), by rw [X.bd_mul, e', e, bi, X.G.mul_assoc, mi, mo]⟩⟩) e
   exact (cast this.symm ⟨X.H.one, b1 X⟩ : ∃ h, X.bd h = g)
 · rintro ⟨h, rfl⟩; exact (Quot.sound ⟨h, (X.G.one_mul _).symm⟩).symm
end X
abbrev G2 : Grp := ⟨Bool, false, xor, id, by decide, by decide, by decide⟩
abbrev H3 : Grp := ⟨Fin 3, 0, (· + ·), (- ·), by decide, by decide, by decide⟩
abbrev XW : CrossedMod := ⟨G2, H3, fun _ => false, by decide, fun g h => if g then -h else h, by decide, by decide, by decide, by decide, by decide⟩
abbrev V3 : AbGrp := ⟨Fin 3, 0, (· + ·), (- ·), by decide, by decide, by decide, by decide⟩
abbrev R0 : GrpRep XW.G V3 := ⟨fun _ v => v, by decide, by decide, by decide⟩
abbrev R1 : GrpRep XW.G V3 := ⟨fun g v => if g then -v else v, by decide, by decide, by decide⟩
abbrev TW : TwoRep XW := ⟨V3, V3, R0, R1, ⟨⟨fun _ => 0, by decide⟩, by decide⟩, fun h v => h * v, by decide, by decide, by decide, by decide, by decide⟩
end OMA.S_mo_309398.D185
open OMA.S_mo_309398 OMA.S_mo_309398.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_309398.main := by
 refine ⟨fun X => ⟨fun h1 h2 e => ?_, fun g h => ⟨X.act g h, X.equivar g h⟩, fun g h e => by rw [X.equivar, e, mo, mi]⟩,
  fun X => ⟨QG X, Quot.mk _, fun _ _ => rfl, fun y => by induction y using Quot.ind; exact ⟨_, rfl⟩, ker X, fun V R => ?_, fun V RQ => ?_, ?_⟩,
  fun X T => ⟨fun h v0 => ⟨T.s h v0, T.d_s h v0⟩, fun h v1 e => ?_, fun a v0 e => by rw [T.d_s, e, T.R0.rho_one, T.V0.add_neg],
   fun a v1 e => by rw [T.s_d, e, T.R1.rho_one, T.V1.add_neg], fun a1 a2 v0 _ e => by rw [T.s_mul, e, T.R0.rho_one], fun g a v0 _ => T.s_equiv g a v0⟩,
  fun X V R => ?_, ⟨XW, TW, ⟨true, by decide, by decide⟩, ⟨(1 : Fin 3), by decide, rfl⟩, ⟨true, (1 : Fin 3), rfl, by decide⟩, ⟨(1 : Fin 3), (1 : Fin 3), rfl, by decide⟩, ⟨true, (1 : Fin 3), rfl, by decide⟩⟩⟩
 · have := X.peiffer h1 h2; rw [e, X.act_one] at this
   have := congrArg (fun z => X.H.mul z h1) this; simp only [X.H.mul_assoc, X.H.inv_mul, mo] at this; exact this.symm
 · refine ⟨⟨Quot.lift (fun g => R.rep.rho g) fun a a' ⟨h, e⟩ => funext fun v => by rw [e, R.rep.rho_mul, R.triv_bd], fun y u v => ?_, R.rep.rho_one, fun y z v => ?_⟩, fun _ _ => rfl, fun RQ' h y v => ?_⟩
   · induction y using Quot.ind; exact R.rep.rho_add _ u v
   · induction y using Quot.ind; induction z using Quot.ind; exact R.rep.rho_mul _ _ v
   · induction y using Quot.ind; exact h _ v
 · exact ⟨⟨⟨fun g v => RQ.rho (Quot.mk _ g) v, fun g => RQ.rho_add _, RQ.rho_one, fun g1 g2 v => RQ.rho_mul (Quot.mk _ g1) (Quot.mk _ g2) v⟩,
    fun h v => by show RQ.rho (Quot.mk (rr X) (X.bd h)) v = v; rw [show (Quot.mk (rr X) (X.bd h) : (QG X).carrier) = (QG X).one from (ker X _).mpr ⟨h, rfl⟩]; exact RQ.rho_one v⟩, fun _ _ => rfl⟩
 · intro V1 V2 R1 R2 RQ1 RQ2 h1 h2 f
   constructor
   · intro hf y v; induction y using Quot.ind; rw [h1, hf, ← h2]
   · intro hf g v; rw [← h1, hf, h2]
 · have e0 : T.s h T.V0.zero = T.V1.zero := z2 _ _ (by rw [← T.s_add, T.V0.zero_add])
   have := T.s_d h v1; rw [e, e0] at this; exact (sb _ _ _ this.symm)
 · refine ⟨⟨V, ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, R.rep,
    ⟨fun _ _ => (), fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨⟨fun _ => V.zero, fun _ _ => (V.zero_add _).symm⟩, fun g _ => (z2 V (R.rep.rho g V.zero) (by rw [← R.rep.rho_add, V.zero_add])).symm⟩,
    fun _ _ => (), fun _ _ _ => rfl, fun h v0 => by show V.zero = _; rw [R.triv_bd, V.add_neg], fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun v => v, fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
