import OMAStatements.S_mo_481078

namespace OMA.S_mo_481078.P
open OMA.S_mo_481078

/-! ### Commutative group calculus -/

section Grp
variable (G : MultGrp)

theorem mul_one' (a : G.carrier) : G.mul a G.one = a := by
  rw [G.mul_comm]; exact G.one_mul a

theorem inv_mul' (a : G.carrier) : G.mul (G.inv a) a = G.one := by
  rw [G.mul_comm]; exact G.mul_inv a

theorem mul_left_comm' (a b c : G.carrier) : G.mul a (G.mul b c) = G.mul b (G.mul a c) := by
  rw [← G.mul_assoc, G.mul_comm a b, G.mul_assoc]

theorem mul_mul_mul_comm' (a b c d : G.carrier) :
    G.mul (G.mul a b) (G.mul c d) = G.mul (G.mul a c) (G.mul b d) := by
  rw [G.mul_assoc, G.mul_assoc, mul_left_comm' G b c d]

theorem mul_cancel_left' (a b c : G.carrier) (h : G.mul a b = G.mul a c) : b = c := by
  have h' := congrArg (G.mul (G.inv a)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, inv_mul', G.one_mul, G.one_mul] at h'

theorem inv_eq_of_mul' (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  apply mul_cancel_left' G a
  rw [G.mul_inv, h]

theorem inv_one' : G.inv G.one = G.one := inv_eq_of_mul' G _ _ (G.one_mul _)

theorem inv_mul_distrib' (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv a) (G.inv b) := by
  apply inv_eq_of_mul'
  rw [mul_mul_mul_comm', G.mul_inv, G.mul_inv, G.one_mul]

theorem eq_of_mul_inv_eq_one (a b : G.carrier) (h : G.mul a (G.inv b) = G.one) : a = b := by
  have h' : G.mul (G.mul a (G.inv b)) b = G.mul G.one b := by rw [h]
  rwa [G.mul_assoc, inv_mul', mul_one', G.one_mul] at h'

theorem eq_one_of_inv_eq_one (a : G.carrier) (h : G.inv a = G.one) : a = G.one := by
  have h' := G.mul_inv a
  rwa [h, mul_one'] at h'

theorem ratio_cancel (A B X Y Z : G.carrier) :
    G.mul (G.mul (G.mul A X) (G.mul Y Z)) (G.inv (G.mul (G.mul B Y) (G.mul X Z))) =
      G.mul A (G.inv B) := by
  have e1 : G.mul (G.mul A X) (G.mul Y Z) = G.mul A (G.mul X (G.mul Y Z)) := G.mul_assoc _ _ _
  have e2 : G.mul (G.mul B Y) (G.mul X Z) = G.mul B (G.mul X (G.mul Y Z)) := by
    rw [G.mul_assoc, mul_left_comm' G Y X Z]
  rw [e1, e2, inv_mul_distrib', mul_mul_mul_comm', G.mul_inv, mul_one']

theorem mpow_add' (x : G.carrier) (m : Nat) :
    ∀ n, G.mpow x (m + n) = G.mul (G.mpow x m) (G.mpow x n)
  | 0 => (mul_one' G _).symm
  | n + 1 => by
    show G.mul (G.mpow x (m + n)) x = G.mul (G.mpow x m) (G.mul (G.mpow x n) x)
    rw [mpow_add' x m n, G.mul_assoc]

theorem mpow_mul' (x : G.carrier) (m : Nat) :
    ∀ n, G.mpow x (m * n) = G.mpow (G.mpow x m) n
  | 0 => rfl
  | n + 1 => by
    show G.mpow x (m * n + m) = G.mul (G.mpow (G.mpow x m) n) (G.mpow x m)
    rw [mpow_add', mpow_mul' x m n]

theorem mpow_pow_succ (x : G.carrier) (ell k : Nat) :
    G.mpow x (ell ^ (k + 1)) = G.mpow (G.mpow x ell) (ell ^ k) := by
  rw [Nat.pow_succ, Nat.mul_comm, mpow_mul']

theorem mpow_mul_distrib' (a b : G.carrier) :
    ∀ n, G.mpow (G.mul a b) n = G.mul (G.mpow a n) (G.mpow b n)
  | 0 => (G.one_mul _).symm
  | n + 1 => by
    show G.mul (G.mpow (G.mul a b) n) (G.mul a b) =
      G.mul (G.mul (G.mpow a n) a) (G.mul (G.mpow b n) b)
    rw [mpow_mul_distrib' a b n, mul_mul_mul_comm']

theorem mpow_one' : ∀ n, G.mpow G.one n = G.one
  | 0 => rfl
  | n + 1 => by
    show G.mul (G.mpow G.one n) G.one = G.one
    rw [mpow_one' n, G.one_mul]

theorem mpow_inv' (a : G.carrier) (n : Nat) : G.mpow (G.inv a) n = G.inv (G.mpow a n) := by
  symm
  apply inv_eq_of_mul'
  rw [← mpow_mul_distrib', G.mul_inv, mpow_one']

end Grp

/-! ### Homomorphisms and the period pairing -/

theorem hom_nsmul {A : AbGrp} {G : MultGrp} (f : AbHom A G) (a : A.carrier) :
    ∀ n, f.toFun (A.nsmul n a) = G.mpow (f.toFun a) n
  | 0 => f.map_zero
  | n + 1 => by
    show f.toFun (A.add (A.nsmul n a) a) = G.mul (G.mpow (f.toFun a) n) (f.toFun a)
    rw [f.map_add, hom_nsmul f a n]

theorem q_nsmul_right (D : UniformizationDatum) (m : D.M.carrier) (l : D.L.carrier) :
    ∀ n, D.q m (D.L.nsmul n l) = D.G.mpow (D.q m l) n
  | 0 => D.q_zero_right m
  | n + 1 => by
    show D.q m (D.L.add (D.L.nsmul n l) l) = D.G.mul (D.G.mpow (D.q m l) n) (D.q m l)
    rw [D.q_add_right, q_nsmul_right D m l n]

theorem q_nsmul_left (D : UniformizationDatum) (m : D.M.carrier) (l : D.L.carrier) :
    ∀ n, D.q (D.M.nsmul n m) l = D.G.mpow (D.q m l) n
  | 0 => D.q_zero_left l
  | n + 1 => by
    show D.q (D.M.add (D.M.nsmul n m) m) l = D.G.mul (D.G.mpow (D.q m l) n) (D.q m l)
    rw [D.q_add_left, q_nsmul_left D m l n]

/-- A coset shift of a torsion representative shifts its period by `n` times the shift. -/
theorem lam_shift (D : UniformizationDatum) (n : Nat) (r1 r2 : TorsionRep D n)
    (l0 : D.L.carrier) (h : ∀ m, r2.t.toFun m = D.G.mul (r1.t.toFun m) (D.q m l0)) :
    r2.lam = D.L.add r1.lam (D.L.nsmul n l0) := by
  apply D.iota_inj
  intro m
  rw [D.q_add_right, q_nsmul_right, ← r1.pow_eq, ← r2.pow_eq, h, mpow_mul_distrib']

theorem ch_shift (D : UniformizationDatum) (n : Nat) (u1 u2 : DualTorsionRep D n)
    (m0 : D.M.carrier) (h : ∀ l, u2.s.toFun l = D.G.mul (u1.s.toFun l) (D.q m0 l)) :
    u2.ch = D.M.add u1.ch (D.M.nsmul n m0) := by
  apply D.iotaDual_inj
  intro l
  rw [D.q_add_left, q_nsmul_left, ← u1.pow_eq, ← u2.pow_eq, h, mpow_mul_distrib']

theorem lam_shift_tate (D : UniformizationDatum) (ell k : Nat) (r1 : TorsionRep D (ell ^ k))
    (r2 : TorsionRep D (ell ^ (k + 1))) (l0 : D.L.carrier)
    (h : ∀ m, D.G.mpow (r2.t.toFun m) ell = D.G.mul (r1.t.toFun m) (D.q m l0)) :
    r2.lam = D.L.add r1.lam (D.L.nsmul (ell ^ k) l0) := by
  apply D.iota_inj
  intro m
  rw [D.q_add_right, q_nsmul_right, ← r1.pow_eq, ← r2.pow_eq, mpow_pow_succ, h,
    mpow_mul_distrib']

theorem ch_shift_tate (D : UniformizationDatum) (ell k : Nat) (u1 : DualTorsionRep D (ell ^ k))
    (u2 : DualTorsionRep D (ell ^ (k + 1))) (m0 : D.M.carrier)
    (h : ∀ l, D.G.mpow (u2.s.toFun l) ell = D.G.mul (u1.s.toFun l) (D.q m0 l)) :
    u2.ch = D.M.add u1.ch (D.M.nsmul (ell ^ k) m0) := by
  apply D.iotaDual_inj
  intro l
  rw [D.q_add_left, q_nsmul_left, ← u1.pow_eq, ← u2.pow_eq, mpow_pow_succ, h,
    mpow_mul_distrib']

theorem weil_inclTDual (D : UniformizationDatum) (n : Nat) (s : TDualTors D n)
    (r : TorsionRep D n) : weilRep D n (inclTDual D n s) r = evalPairing D n s r.lam := by
  show D.G.mul (s.s.toFun r.lam) (D.G.inv (r.t.toFun D.M.zero)) = s.s.toFun r.lam
  rw [r.t.map_zero, inv_one', mul_one']

theorem weil_incl_incl (D : UniformizationDatum) (n : Nat) (s : TDualTors D n)
    (t : TTors D n) : weilRep D n (inclTDual D n s) (inclT D n t) = D.G.one := by
  show D.G.mul (s.s.toFun D.L.zero) (D.G.inv (t.t.toFun D.M.zero)) = D.G.one
  rw [s.s.map_zero, t.t.map_zero, inv_one', D.G.one_mul]

/-- The shifted representative `t · q(-, c)⁻¹`. -/
def shiftTors (D : UniformizationDatum) (n : Nat) (r : TorsionRep D n) (c : D.L.carrier)
    (hc : r.lam = D.L.add D.L.zero (D.L.nsmul n c)) : TTors D n where
  t :=
    { toFun := fun m => D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))
      map_zero := by rw [r.t.map_zero, D.q_zero_left, inv_one', D.G.one_mul]
      map_add := fun x y => by
        rw [r.t.map_add, D.q_add_left, inv_mul_distrib', mul_mul_mul_comm'] }
  is_tors := fun m => by
    rw [mpow_mul_distrib', mpow_inv', r.pow_eq, hc, D.q_add_right, D.q_zero_right, D.G.one_mul,
      q_nsmul_right, D.G.mul_inv]

theorem full : type_of% @OMA.S_mo_481078.main := by
  refine ⟨fun D n => ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    fun D ell => ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro r1 r2 ⟨l0, h⟩
    exact ⟨l0, lam_shift D n r1 r2 l0 h⟩
  · intro r
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨shiftTors D n r c hc, c, fun m => ?_⟩
      show r.t.toFun m = D.G.mul (D.G.mul (r.t.toFun m) (D.G.inv (D.q m c))) (D.q m c)
      rw [D.G.mul_assoc, inv_mul', mul_one']
    · rintro ⟨t, l0, h⟩
      exact ⟨l0, lam_shift D n (inclT D n t) r l0 h⟩
  · intro u r
    show D.G.mpow (D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch))) n = D.G.one
    rw [mpow_mul_distrib', mpow_inv', u.pow_eq, r.pow_eq, D.G.mul_inv]
  · rintro u1 u2 r1 r2 ⟨m0, hu⟩ ⟨l0, hr⟩
    have hch := ch_shift D n u1 u2 m0 hu
    have hlam := lam_shift D n r1 r2 l0 hr
    show D.G.mul (u1.s.toFun r1.lam) (D.G.inv (r1.t.toFun u1.ch)) =
      D.G.mul (u2.s.toFun r2.lam) (D.G.inv (r2.t.toFun u2.ch))
    rw [hu, hr, hch, hlam, u1.s.map_add, hom_nsmul, u1.pow_eq, D.q_add_right, q_nsmul_right,
      r1.t.map_add, hom_nsmul, r1.pow_eq, D.q_add_left, q_nsmul_left, ratio_cancel]
  · rintro u1 u2 u3 r ⟨hs, hch⟩
    show D.G.mul (u3.s.toFun r.lam) (D.G.inv (r.t.toFun u3.ch)) =
      D.G.mul (D.G.mul (u1.s.toFun r.lam) (D.G.inv (r.t.toFun u1.ch)))
        (D.G.mul (u2.s.toFun r.lam) (D.G.inv (r.t.toFun u2.ch)))
    rw [hs, hch, r.t.map_add, inv_mul_distrib', mul_mul_mul_comm']
  · rintro u r1 r2 r3 ⟨ht, hlam⟩
    show D.G.mul (u.s.toFun r3.lam) (D.G.inv (r3.t.toFun u.ch)) =
      D.G.mul (D.G.mul (u.s.toFun r1.lam) (D.G.inv (r1.t.toFun u.ch)))
        (D.G.mul (u.s.toFun r2.lam) (D.G.inv (r2.t.toFun u.ch)))
    rw [ht, hlam, u.s.map_add, inv_mul_distrib', mul_mul_mul_comm']
  · intro s r
    exact weil_inclTDual D n s r
  · rintro s l1 l2 ⟨c, hc⟩
    show s.s.toFun l1 = s.s.toFun l2
    rw [hc, s.s.map_add, hom_nsmul, s.is_tors, mul_one']
  · intro s t
    exact weil_incl_incl D n s t
  · intro u t
    show D.G.mul (u.s.toFun D.L.zero) (D.G.inv (t.t.toFun u.ch)) = D.G.inv (t.t.toFun u.ch)
    rw [u.s.map_zero, D.G.one_mul]
  · rintro ⟨hR1, hR2⟩ ⟨hS1, hS2⟩
    constructor
    · intro u hu
      have h1 : ∀ t : TTors D n, t.t.toFun u.ch = D.G.one := fun t => by
        have h := hu (inclT D n t)
        change D.G.mul (u.s.toFun D.L.zero) (D.G.inv (t.t.toFun u.ch)) = D.G.one at h
        rw [u.s.map_zero, D.G.one_mul] at h
        exact eq_one_of_inv_eq_one D.G _ h
      obtain ⟨c, hc⟩ := hS1 u.ch h1
      refine ⟨c, fun l => ?_⟩
      obtain ⟨r, hr⟩ := hR1 l
      have h := hu r
      change D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch)) = D.G.one at h
      rw [hc, r.t.map_add, r.t.map_zero, D.G.one_mul, hom_nsmul, r.pow_eq, hr] at h
      exact eq_of_mul_inv_eq_one D.G _ _ h
    · intro r hr0
      have h1 : ∀ s : TDualTors D n, s.s.toFun r.lam = D.G.one := fun s => by
        have h := hr0 (inclTDual D n s)
        rw [weil_inclTDual] at h
        exact h
      obtain ⟨c, hc⟩ := hS2 r.lam h1
      refine ⟨c, fun m => ?_⟩
      obtain ⟨u, hu⟩ := hR2 m
      have h := hr0 u
      change D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch)) = D.G.one at h
      rw [hc, u.s.map_add, u.s.map_zero, D.G.one_mul, hom_nsmul, u.pow_eq, hu] at h
      exact (eq_of_mul_inv_eq_one D.G _ _ h).symm
  · intro u a k
    obtain ⟨m0, hm⟩ := u.compat k
    obtain ⟨l0, hl⟩ := a.compat k
    have hch := ch_shift_tate D ell k (u.level k) (u.level (k + 1)) m0 hm
    have hlam := lam_shift_tate D ell k (a.level k) (a.level (k + 1)) l0 hl
    show D.G.mpow (D.G.mul ((u.level (k + 1)).s.toFun (a.level (k + 1)).lam)
        (D.G.inv ((a.level (k + 1)).t.toFun (u.level (k + 1)).ch))) ell =
      D.G.mul ((u.level k).s.toFun (a.level k).lam) (D.G.inv ((a.level k).t.toFun (u.level k).ch))
    rw [mpow_mul_distrib', mpow_inv', hm, hl, hch, hlam, (u.level k).s.map_add, hom_nsmul,
      (u.level k).pow_eq, D.q_add_right, q_nsmul_right, (a.level k).t.map_add, hom_nsmul,
      (a.level k).pow_eq, D.q_add_left, q_nsmul_left, ratio_cancel]
  · intro s a k
    refine ⟨weil_inclTDual D (ell ^ k) (s.level k) (a.level k), ?_⟩
    obtain ⟨l0, hl⟩ := a.compat k
    exact ⟨l0, lam_shift_tate D ell k (a.level k) (a.level (k + 1)) l0 hl⟩
  · intro s t k
    exact weil_incl_incl D (ell ^ k) (s.level k) (t.level k)
  · intro D hML n _ r u hu hlam
    show D.G.mul (u.s.toFun r.lam) (D.G.inv (r.t.toFun u.ch)) = D.G.one
    rw [← hlam, hu, D.G.mul_inv]

end OMA.S_mo_481078.P

theorem OMA.solution : type_of% @OMA.S_mo_481078.main := OMA.S_mo_481078.P.full
