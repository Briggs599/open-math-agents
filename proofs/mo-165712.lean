import OMAStatements.S_mo_165712

namespace OMA.S_mo_165712

theorem mulZero (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm]; exact R.zero_mul a

theorem mulOne (R : F2Ring) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm]; exact R.one_mul a

theorem addZero (R : F2Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem sumShift (R : F2Ring) (f : Nat → R.Carrier) : ∀ m,
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1)))
  | 0 => by simp only [sumRange]; rw [R.zero_add, addZero]
  | m + 1 => by
    show R.add (sumRange R (m + 1) f) (f (m + 1)) = R.add (f 0) (R.add (sumRange R m (fun i => f (i + 1))) (f (m + 1)))
    rw [sumShift R f m, R.add_assoc]

theorem sumZeroFn (R : F2Ring) (f : Nat → R.Carrier) : ∀ m, (∀ i, i < m → f i = R.zero) →
    sumRange R m f = R.zero
  | 0, _ => rfl
  | m + 1, h => by
    show R.add (sumRange R m f) (f m) = R.zero
    rw [sumZeroFn R f m (fun i hi => h i (by omega)), h m (by omega), R.zero_add]

theorem palEven (R : F2Ring) : ∀ (r : Nat) (f : Nat → R.Carrier),
    (∀ i, i < 2 * r → f i = f (2 * r - 1 - i)) → sumRange R (2 * r) f = R.zero
  | 0, _, _ => rfl
  | r + 1, f, h => by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega]
    show R.add (sumRange R (2 * r + 1) f) (f (2 * r + 1)) = R.zero
    rw [sumShift R f (2 * r), palEven R r (fun i => f (i + 1)) (fun i hi => by
      rw [h (i + 1) (by omega)]; exact congrArg f (by omega))]
    rw [addZero, h 0 (by omega), show 2 * (r + 1) - 1 - 0 = 2 * r + 1 by omega]
    exact R.add_self _

theorem palOdd (R : F2Ring) : ∀ (r : Nat) (f : Nat → R.Carrier),
    (∀ i, i < 2 * r + 1 → f i = f (2 * r - i)) → sumRange R (2 * r + 1) f = f r
  | 0, f, _ => by show R.add R.zero (f 0) = f 0; exact R.zero_add _
  | r + 1, f, h => by
    rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega]
    show R.add (sumRange R (2 * r + 2) f) (f (2 * r + 2)) = f (r + 1)
    rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, sumShift R f (2 * r + 1),
      palOdd R r (fun i => f (i + 1)) (fun i hi => by
        rw [h (i + 1) (by omega)]; exact congrArg f (by omega))]
    rw [h 0 (by omega), show 2 * (r + 1) - 0 = 2 * r + 1 + 1 by omega, R.add_comm (f _) (f (r + 1)),
      R.add_assoc, R.add_self, addZero]

theorem whitTriv (R : F2Ring) (u : Nat → R.Carrier) (k : Nat) :
    whitneySum R u (trivialLineSW R) k = u k := by
  unfold whitneySum
  show R.add (sumRange R k (fun i => R.mul (u i) (trivialLineSW R (k - i)))) (R.mul (u k) (trivialLineSW R (k - k))) = u k
  rw [sumZeroFn R _ k (fun i hi => by
    rw [show k - i = (k - i - 1) + 1 by omega]; exact mulZero R _)]
  rw [Nat.sub_self]
  show R.add R.zero (R.mul (u k) R.one) = u k
  rw [R.zero_add, mulOne]

theorem t1 (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat) : M.total k = M.vert k := by
  rw [M.bundle_split]; exact whitTriv R M.vert k

theorem t3 (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero ∧ whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  constructor
  · unfold whitneySum
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
    exact palEven R (r + 1) _ (fun i hi => by
      show R.mul (w i) (w (2 * r + 1 - i)) = R.mul (w (2 * (r + 1) - 1 - i)) (w (2 * r + 1 - (2 * (r + 1) - 1 - i)))
      rw [R.mul_comm, show 2 * (r + 1) - 1 - i = 2 * r + 1 - i by omega,
        show 2 * r + 1 - (2 * r + 1 - i) = i by omega])
  · unfold whitneySum
    rw [palOdd R r _ (fun i hi => by
      show R.mul (w i) (w (2 * r - i)) = R.mul (w (2 * r - i)) (w (2 * r - (2 * r - i)))
      rw [R.mul_comm, show 2 * r - (2 * r - i) = i by omega])]
    show R.mul (w r) (w (2 * r - r)) = R.mul (w r) (w r)
    rw [show 2 * r - r = r by omega]

end OMA.S_mo_165712

theorem OMA.solution : type_of% @OMA.S_mo_165712.main :=
  ⟨OMA.S_mo_165712.t1,
   fun R n M k hk => by rw [OMA.S_mo_165712.t1]; exact M.vert_rank k hk,
   OMA.S_mo_165712.t3,
   fun R n M k => by
     have e : OMA.S_mo_165712.pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
       unfold OMA.S_mo_165712.pontryaginMod2
       rw [show 4 * k = 2 * (2 * k) by omega]
       exact (OMA.S_mo_165712.t3 R M.total (2 * k)).2
     refine ⟨e, fun h => ?_⟩
     rw [e, OMA.S_mo_165712.t1 R n M (2 * k), M.vert_rank _ h]
     exact R.zero_mul _⟩
