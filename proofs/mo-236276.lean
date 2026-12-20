import OMAStatements.S_mo_236276

namespace OMA.S_mo_236276

section ringR
variable (R : CommRingS)

theorem r_mul_zero (a : R.E) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h1
  simp only [R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2
theorem r_zero_mul (a : R.E) : R.mul R.zero a = R.zero := by rw [R.mul_comm, r_mul_zero]
theorem r_neg_add_cancel (a : R.E) : R.add (R.neg a) a = R.zero := by rw [R.add_comm, R.add_neg]
theorem r_neg_unique {a b : R.E} (h : R.add a b = R.zero) : R.neg a = b := by
  have := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, r_neg_add_cancel, R.zero_add, R.add_zero] at this
  exact this.symm
theorem r_neg_neg (a : R.E) : R.neg (R.neg a) = a := by
  apply r_neg_unique; exact r_neg_add_cancel R a
theorem r_neg_mul (a b : R.E) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply Eq.symm; apply r_neg_unique
  rw [← R.right_distrib, R.add_neg, r_zero_mul]
theorem r_neg_zero : R.neg R.zero = R.zero := by
  apply r_neg_unique; exact R.zero_add R.zero

def rnat : Nat → R.E
  | 0 => R.zero
  | 1 => R.one
  | n + 2 => R.add (rnat (n + 1)) R.one

def rint : Int → R.E
  | Int.ofNat n => rnat R n
  | Int.negSucc n => R.neg (rnat R (n + 1))

def rpow (a : R.E) : Nat → R.E
  | 0 => R.one
  | n + 1 => R.mul (rpow a n) a

instance instAddR : Add R.E := ⟨R.add⟩
instance instMulR : Mul R.E := ⟨R.mul⟩
instance instNegR : Neg R.E := ⟨R.neg⟩
instance instSubR : Sub R.E := ⟨fun a b => R.add a (R.neg b)⟩
instance instNatCastR : NatCast R.E := ⟨rnat R⟩
instance instIntCastR : IntCast R.E := ⟨rint R⟩
instance instOfNatR (n : Nat) : OfNat R.E n := ⟨rnat R n⟩
instance instNSmulR : SMul Nat R.E := ⟨fun n a => R.mul (rnat R n) a⟩
instance instZSmulR : SMul Int R.E := ⟨fun i a => R.mul (rint R i) a⟩
instance instPowR : HPow R.E Nat R.E := ⟨rpow R⟩

theorem rint_neg (i : Int) : rint R (-i) = R.neg (rint R i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => show rint R 0 = R.neg R.zero; rw [r_neg_zero]; rfl
    | succ n => rfl
  | negSucc n => exact (r_neg_neg R _).symm

instance instCommRingR : Lean.Grind.CommRing R.E where
  add_zero := R.add_zero
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  mul_assoc := R.mul_assoc
  mul_one := R.mul_one
  one_mul := R.one_mul
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := r_zero_mul R
  mul_zero := r_mul_zero R
  pow_zero := fun a => rfl
  pow_succ := fun a n => rfl
  ofNat_succ := fun n => by
    cases n with
    | zero => exact (R.zero_add R.one).symm
    | succ n => rfl
  ofNat_eq_natCast := fun n => rfl
  nsmul_eq_natCast_mul := fun n a => rfl
  neg_add_cancel := r_neg_add_cancel R
  sub_eq_add_neg := fun a b => rfl
  neg_zsmul := fun i a => by
    show R.mul (rint R (-i)) a = R.neg (R.mul (rint R i) a)
    rw [rint_neg, r_neg_mul]
  zsmul_natCast_eq_nsmul := fun n a => rfl
  intCast_ofNat := fun n => rfl
  intCast_neg := fun i => rint_neg R i
  mul_comm := R.mul_comm

end ringR

section S
variable (R : CommRingS)

theorem sn_succ (n : Nat) (f : Nat → R.E) : sumNat R (n + 1) f = sumNat R n f + f n := rfl

theorem sn_zero (n : Nat) (f : Nat → R.E) (h : ∀ k, k < n → f k = 0) : sumNat R n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sn_succ, ih (fun k hk => h k (by omega)), h n (by omega)]
    grind

theorem sn_single (n : Nat) (f : Nat → R.E) (k0 : Nat) (hk : k0 < n)
    (h : ∀ k, k < n → k ≠ k0 → f k = 0) : sumNat R n f = f k0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sn_succ]
    by_cases hn : n = k0
    · subst hn
      rw [sn_zero R n f (fun k hk' => h k (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun k hk' hne => h k (by omega) hne), h n (by omega) hn]
      grind

theorem sn_ext (n : Nat) (f g : Nat → R.E) (h : ∀ k, k < n → f k = g k) :
    sumNat R n f = sumNat R n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sn_succ, sn_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sn_add (n : Nat) (f g : Nat → R.E) :
    sumNat R n (fun k => f k + g k) = sumNat R n f + sumNat R n g := by
  induction n with
  | zero => show (0 : R.E) = 0 + 0; grind
  | succ n ih => rw [sn_succ, sn_succ, sn_succ, ih]; grind

theorem sn_mulL (n : Nat) (c : R.E) (f : Nat → R.E) :
    sumNat R n (fun k => c * f k) = c * sumNat R n f := by
  induction n with
  | zero => show (0 : R.E) = c * 0; grind
  | succ n ih => rw [sn_succ, sn_succ, ih]; grind

theorem sn_mulR (n : Nat) (c : R.E) (f : Nat → R.E) :
    sumNat R n (fun k => f k * c) = sumNat R n f * c := by
  induction n with
  | zero => show (0 : R.E) = 0 * c; grind
  | succ n ih => rw [sn_succ, sn_succ, ih]; grind

def dl (n m : Nat) : R.E := if n = m then 1 else 0

theorem sdelta (A a a' : Nat) :
    sumNat R (A + 1) (fun i => dl R i a * dl R (A - i) a') = dl R A (a + a') := by
  by_cases ha : a ≤ A
  · rw [sn_single R _ _ a (by omega) (fun k _ hk => by unfold dl; rw [if_neg hk]; grind)]
    unfold dl
    rw [if_pos rfl]
    by_cases h2 : A - a = a'
    · rw [if_pos h2, if_pos (by omega)]; grind
    · rw [if_neg h2, if_neg (by omega)]; grind
  · rw [sn_zero R _ _ (fun k hk => by unfold dl; rw [if_neg (by omega)]; grind)]
    unfold dl; rw [if_neg (by omega)]

end S

section T
variable (R : CommRingS)

def m3 (a b c : Nat) : FPS3 R := fun i j k => dl R i a * dl R j b * dl R k c
def add3 (f g : FPS3 R) : FPS3 R := fun i j k => f i j k + g i j k
def sm3 (c : R.E) (f : FPS3 R) : FPS3 R := fun i j k => c * f i j k

theorem r1 : R.one = (1 : R.E) := rfl
theorem r0 : R.zero = (0 : R.E) := rfl
theorem rm (a b : R.E) : R.mul a b = a * b := rfl
theorem ra (a b : R.E) : R.add a b = a + b := rfl
theorem rn (a : R.E) : R.neg a = -a := rfl

theorem ite3 (i j k a b c : Nat) :
    (if i = a ∧ j = b ∧ k = c then R.one else R.zero) = dl R i a * dl R j b * dl R k c := by
  rw [r1, r0]
  unfold dl
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : k = c <;> simp [h1, h2, h3] <;> grind

theorem one3_eq : oneFPS3 R = m3 R 0 0 0 := by
  funext i j k; exact ite3 R i j k 0 0 0
theorem X3_eq : varX3 R = m3 R 1 0 0 := by
  funext i j k; exact ite3 R i j k 1 0 0
theorem Y3_eq : varY3 R = m3 R 0 1 0 := by
  funext i j k; exact ite3 R i j k 0 1 0
theorem Z3_eq : varZ3 R = m3 R 0 0 1 := by
  funext i j k; exact ite3 R i j k 0 0 1

theorem sn3_prod (n1 n2 n3 : Nat) (x y z : Nat → R.E) :
    sumNat R n1 (fun i => sumNat R n2 (fun j => sumNat R n3 (fun k => x i * y j * z k))) =
      sumNat R n1 x * sumNat R n2 y * sumNat R n3 z := by
  have e1 : ∀ i, sumNat R n2 (fun j => sumNat R n3 (fun k => x i * y j * z k)) =
      x i * (sumNat R n2 y * sumNat R n3 z) := by
    intro i
    have e2 : ∀ j, sumNat R n3 (fun k => x i * y j * z k) = (x i * y j) * sumNat R n3 z :=
      fun j => sn_mulL R n3 (x i * y j) z
    rw [sn_ext R n2 _ _ (fun j _ => e2 j), sn_mulR R n2 _ (fun j => x i * y j), sn_mulL R n2 (x i) y]
    grind
  rw [sn_ext R n1 _ _ (fun i _ => e1 i), sn_mulR R n1 _ x]
  grind

theorem m3_mul (a b c a' b' c' : Nat) :
    mulFPS3 R (m3 R a b c) (m3 R a' b' c') = m3 R (a + a') (b + b') (c + c') := by
  funext A B C
  unfold mulFPS3
  have e : ∀ i j k, R.mul (m3 R a b c i j k) (m3 R a' b' c' (A - i) (B - j) (C - k)) =
      (dl R i a * dl R (A - i) a') * (dl R j b * dl R (B - j) b') * (dl R k c * dl R (C - k) c') := by
    intro i j k; unfold m3; simp only [rm]; grind
  rw [sn_ext R _ _ _ (fun i _ => sn_ext R _ _ _ (fun j _ => sn_ext R _ _ _ (fun k _ => e i j k)))]
  rw [sn3_prod R (A + 1) (B + 1) (C + 1) (fun i => dl R i a * dl R (A - i) a')
    (fun j => dl R j b * dl R (B - j) b') (fun k => dl R k c * dl R (C - k) c')]
  rw [sdelta, sdelta, sdelta]
  rfl

theorem mul3_addL (f g h : FPS3 R) :
    mulFPS3 R (add3 R f g) h = add3 R (mulFPS3 R f h) (mulFPS3 R g h) := by
  funext A B C
  unfold mulFPS3 add3
  rw [← sn_add]
  apply sn_ext; intro i _
  rw [← sn_add]
  apply sn_ext; intro j _
  rw [← sn_add]
  apply sn_ext; intro k _
  simp only [rm]; grind

theorem mul3_addR (f g h : FPS3 R) :
    mulFPS3 R f (add3 R g h) = add3 R (mulFPS3 R f g) (mulFPS3 R f h) := by
  funext A B C
  unfold mulFPS3 add3
  rw [← sn_add]
  apply sn_ext; intro i _
  rw [← sn_add]
  apply sn_ext; intro j _
  rw [← sn_add]
  apply sn_ext; intro k _
  simp only [rm]; grind

theorem one_mul3 (g : FPS3 R) : mulFPS3 R (m3 R 0 0 0) g = g := by
  funext A B C
  unfold mulFPS3
  rw [sn_single R _ _ 0 (by omega) (fun i _ hi => sn_zero R _ _ (fun j _ => sn_zero R _ _
    (fun k _ => by unfold m3 dl; rw [if_neg hi]; simp only [rm]; grind)))]
  rw [sn_single R _ _ 0 (by omega) (fun j _ hj => sn_zero R _ _
    (fun k _ => by unfold m3 dl; rw [if_neg hj]; simp only [rm]; grind))]
  rw [sn_single R _ _ 0 (by omega) (fun k _ hk => by unfold m3 dl; rw [if_neg hk]; simp only [rm]; grind)]
  unfold m3 dl
  simp only [if_pos, Nat.sub_zero, rm]
  grind

theorem m3_ne (x y z : Nat) (h : ¬(x = 0 ∧ y = 0 ∧ z = 0)) : m3 R 0 0 0 x y z = 0 := by
  unfold m3 dl
  by_cases h1 : x = 0 <;> by_cases h2 : y = 0 <;> by_cases h3 : z = 0 <;> simp [h1, h2, h3] <;> grind

theorem mul_one3 (g : FPS3 R) : mulFPS3 R g (m3 R 0 0 0) = g := by
  funext A B C
  unfold mulFPS3
  rw [sn_single R _ _ A (by omega) (fun i hi hne => sn_zero R _ _ (fun j _ => sn_zero R _ _
    (fun k _ => by rw [m3_ne R _ _ _ (by omega)]; simp only [rm]; grind)))]
  rw [sn_single R _ _ B (by omega) (fun j hj hne => sn_zero R _ _
    (fun k _ => by rw [m3_ne R _ _ _ (by omega)]; simp only [rm]; grind))]
  rw [sn_single R _ _ C (by omega) (fun k hk hne => by rw [m3_ne R _ _ _ (by omega)]; simp only [rm]; grind)]
  unfold m3 dl
  simp only [Nat.sub_self, if_pos, rm]
  grind

end T

section U
variable (R : CommRingS)

theorem sn_upto2 (n : Nat) (f : Nat → R.E) (h : ∀ k, k < n → 2 ≤ k → f k = 0) :
    sumNat R n f = (if 0 < n then f 0 else 0) + (if 1 < n then f 1 else 0) := by
  induction n with
  | zero => show (0 : R.E) = (if 0 < 0 then f 0 else 0) + (if 1 < 0 then f 1 else 0); simp; grind
  | succ n ih =>
    rw [sn_succ, ih (fun k hk h2 => h k (by omega) h2)]
    by_cases h0 : n = 0
    · subst h0; simp; grind
    · by_cases h1 : n = 1
      · subst h1; simp; grind
      · rw [h n (by omega) (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
          if_pos (by omega)]
        grind

theorem gh_low (g h : FPS3 R) (hg : g 0 0 0 = 0) (hh : h 0 0 0 = 0) (a b c : Nat)
    (hn : a + b + c ≤ 1) : mulFPS3 R g h a b c = 0 := by
  unfold mulFPS3
  apply sn_zero; intro i hi
  apply sn_zero; intro j hj
  apply sn_zero; intro k hk
  by_cases h0 : i = 0 ∧ j = 0 ∧ k = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    rw [hg]; simp only [rm]; grind
  · have e1 : a - i = 0 := by omega
    have e2 : b - j = 0 := by omega
    have e3 : c - k = 0 := by omega
    rw [e1, e2, e3, hh]; simp only [rm]; grind

theorem pow3_0 (g : FPS3 R) : powFPS3 R g 0 = m3 R 0 0 0 := one3_eq R
theorem pow3_1 (g : FPS3 R) : powFPS3 R g 1 = g := by
  show mulFPS3 R (oneFPS3 R) g = g
  rw [one3_eq, one_mul3]

theorem ev3 (F : FPS2 R) (g h : FPS3 R) (hF : ∀ i j, 2 ≤ i ∨ 2 ≤ j → F i j = 0)
    (h00 : F 0 0 = 0) (hg : g 0 0 0 = 0) (hh : h 0 0 0 = 0) :
    eval2In3 R F g h = add3 R (add3 R (sm3 R (F 1 0) g) (sm3 R (F 0 1) h))
      (sm3 R (F 1 1) (mulFPS3 R g h)) := by
  funext a b c
  unfold eval2In3
  rw [sn_upto2 R _ _ (fun i _ hi => sn_zero R _ _ (fun j _ => by
    rw [hF i j (Or.inl hi)]; simp only [rm]; grind))]
  rw [sn_upto2 R _ _ (fun j _ hj => by rw [hF 0 j (Or.inr hj)]; simp only [rm]; grind)]
  rw [sn_upto2 R _ _ (fun j _ hj => by rw [hF 1 j (Or.inr hj)]; simp only [rm]; grind)]
  rw [pow3_0, pow3_0, pow3_1, pow3_1, h00]
  simp only [one_mul3, mul_one3]
  unfold add3 sm3
  simp only [rm]
  by_cases hN : a + b + c = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst ha hb hc
    rw [hg, hh, gh_low R g h hg hh 0 0 0 (by omega)]
    simp
    grind
  · by_cases h1 : a + b + c = 1
    · rw [gh_low R g h hg hh a b c (by omega)]
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_neg (by omega)]
      grind
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega)]
      grind

end U

section V
variable (R : CommRingS)

theorem mul3_smL (c : R.E) (f g : FPS3 R) : mulFPS3 R (sm3 R c f) g = sm3 R c (mulFPS3 R f g) := by
  funext A B C
  unfold mulFPS3 sm3
  rw [← sn_mulL]; apply sn_ext; intro i _
  rw [← sn_mulL]; apply sn_ext; intro j _
  rw [← sn_mulL]; apply sn_ext; intro k _
  simp only [rm]; grind

theorem mul3_smR (c : R.E) (f g : FPS3 R) : mulFPS3 R f (sm3 R c g) = sm3 R c (mulFPS3 R f g) := by
  funext A B C
  unfold mulFPS3 sm3
  rw [← sn_mulL]; apply sn_ext; intro i _
  rw [← sn_mulL]; apply sn_ext; intro j _
  rw [← sn_mulL]; apply sn_ext; intro k _
  simp only [rm]; grind

def Fss : FPS2 R := fun i j => dl R i 1 * dl R j 0 + dl R i 0 * dl R j 1
def Ford : FPS2 R := fun i j => dl R i 1 * dl R j 0 + dl R i 0 * dl R j 1 + dl R i 1 * dl R j 1

theorem dl_ge (i m : Nat) (h : 2 ≤ i) (hm : m ≤ 1) : dl R i m = 0 := by
  unfold dl; rw [if_neg (by omega)]

theorem dl_eq (i : Nat) : dl R i i = 1 := by unfold dl; rw [if_pos rfl]
theorem dl_ne (i m : Nat) (h : i ≠ m) : dl R i m = 0 := by unfold dl; rw [if_neg h]

theorem m3_000 (a b c : Nat) (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) : m3 R a b c 0 0 0 = 0 := by
  unfold m3
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => h ⟨ha, hb, hc⟩
      rw [dl_ne R 0 c (fun e => hc e.symm)]; grind
    · rw [dl_ne R 0 b (fun e => hb e.symm)]; grind
  · rw [dl_ne R 0 a (fun e => ha e.symm)]; grind

theorem Fss_supp : ∀ i j, 2 ≤ i ∨ 2 ≤ j → Fss R i j = 0 := by
  intro i j h
  unfold Fss
  rcases h with h | h
  · rw [dl_ge R i 1 h (by omega), dl_ge R i 0 h (by omega)]; grind
  · rw [dl_ge R j 1 h (by omega), dl_ge R j 0 h (by omega)]; grind

theorem Ford_supp : ∀ i j, 2 ≤ i ∨ 2 ≤ j → Ford R i j = 0 := by
  intro i j h
  unfold Ford
  rcases h with h | h
  · rw [dl_ge R i 1 h (by omega), dl_ge R i 0 h (by omega)]; grind
  · rw [dl_ge R j 1 h (by omega), dl_ge R j 0 h (by omega)]; grind

theorem Fss_vals : Fss R 0 0 = 0 ∧ Fss R 1 0 = 1 ∧ Fss R 0 1 = 1 ∧ Fss R 1 1 = 0 := by
  unfold Fss
  rw [dl_eq, dl_eq, dl_ne R 0 1 (by omega), dl_ne R 1 0 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem Ford_vals : Ford R 0 0 = 0 ∧ Ford R 1 0 = 1 ∧ Ford R 0 1 = 1 ∧ Ford R 1 1 = 1 := by
  unfold Ford
  rw [dl_eq, dl_eq, dl_ne R 0 1 (by omega), dl_ne R 1 0 (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem ev_zero (F : FPS2 R) (g h : FPS3 R) (hF : ∀ i j, 2 ≤ i ∨ 2 ≤ j → F i j = 0)
    (h00 : F 0 0 = 0) (hg : g 0 0 0 = 0) (hh : h 0 0 0 = 0) : eval2In3 R F g h 0 0 0 = 0 := by
  rw [ev3 R F g h hF h00 hg hh]
  unfold add3 sm3
  rw [hg, hh, gh_low R g h hg hh 0 0 0 (by omega)]
  grind

theorem unitR (F : FPS2 R) (hF : ∀ i j, 2 ≤ i ∨ 2 ≤ j → F i j = 0) (h00 : F 0 0 = 0) (h10 : F 1 0 = 1) :
    ∀ i, F i 0 = if i = 1 then R.one else R.zero := by
  intro i
  by_cases h0 : i = 0
  · subst h0; rw [h00, if_neg (by omega)]; rfl
  · by_cases h1 : i = 1
    · subst h1; rw [h10, if_pos rfl]; rfl
    · rw [hF i 0 (Or.inl (by omega)), if_neg h1]; rfl

end V

section W
variable (R : CommRingS)

theorem assoc_gen (F : FPS2 R) (hF : ∀ i j, 2 ≤ i ∨ 2 ≤ j → F i j = 0) (h00 : F 0 0 = 0)
    (h10 : F 1 0 = 1) (h01 : F 0 1 = 1) :
    eval2In3 R F (eval2In3 R F (varX3 R) (varY3 R)) (varZ3 R) =
    eval2In3 R F (varX3 R) (eval2In3 R F (varY3 R) (varZ3 R)) := by
  rw [X3_eq, Y3_eq, Z3_eq]
  have hX : m3 R 1 0 0 0 0 0 = 0 := m3_000 R 1 0 0 (by omega)
  have hY : m3 R 0 1 0 0 0 0 = 0 := m3_000 R 0 1 0 (by omega)
  have hZ : m3 R 0 0 1 0 0 0 = 0 := m3_000 R 0 0 1 (by omega)
  rw [ev3 R F (eval2In3 R F (m3 R 1 0 0) (m3 R 0 1 0)) (m3 R 0 0 1) hF h00
    (ev_zero R F _ _ hF h00 hX hY) hZ]
  rw [ev3 R F (m3 R 1 0 0) (eval2In3 R F (m3 R 0 1 0) (m3 R 0 0 1)) hF h00 hX
    (ev_zero R F _ _ hF h00 hY hZ)]
  rw [ev3 R F (m3 R 1 0 0) (m3 R 0 1 0) hF h00 hX hY, ev3 R F (m3 R 0 1 0) (m3 R 0 0 1) hF h00 hY hZ]
  simp only [mul3_addL, mul3_addR, mul3_smL, mul3_smR, m3_mul, Nat.add_zero, Nat.zero_add]
  funext a b c
  simp only [add3, sm3]
  rw [h10, h01]
  grind

theorem comm_gen (F : FPS2 R) (h : ∀ i j, F i j = F j i) : ∀ i j, F i j = F j i := h

theorem unitL (F : FPS2 R) (hc : ∀ i j, F i j = F j i)
    (hR : ∀ i, F i 0 = if i = 1 then R.one else R.zero) :
    ∀ j, F 0 j = if j = 1 then R.one else R.zero := fun j => (hc 0 j).trans (hR j)

theorem Fss_comm : ∀ i j, Fss R i j = Fss R j i := by
  intro i j; unfold Fss; grind
theorem Ford_comm : ∀ i j, Ford R i j = Ford R j i := by
  intro i j; unfold Ford; grind

def Gss : FormalGroupLaw R where
  F := Fss R
  unit_right := unitR R (Fss R) (Fss_supp R) (Fss_vals R).1 (Fss_vals R).2.1
  unit_left := unitL R (Fss R) (Fss_comm R) (unitR R (Fss R) (Fss_supp R) (Fss_vals R).1 (Fss_vals R).2.1)
  comm := Fss_comm R
  assoc := assoc_gen R (Fss R) (Fss_supp R) (Fss_vals R).1 (Fss_vals R).2.1 (Fss_vals R).2.2.1

def Gord : FormalGroupLaw R where
  F := Ford R
  unit_right := unitR R (Ford R) (Ford_supp R) (Ford_vals R).1 (Ford_vals R).2.1
  unit_left := unitL R (Ford R) (Ford_comm R) (unitR R (Ford R) (Ford_supp R) (Ford_vals R).1 (Ford_vals R).2.1)
  comm := Ford_comm R
  assoc := assoc_gen R (Ford R) (Ford_supp R) (Ford_vals R).1 (Ford_vals R).2.1 (Ford_vals R).2.2.1

end W

section X1
variable (R : CommRingS)

theorem one_eq : oneFPS R = fun n => dl R n 0 := by
  funext n; unfold oneFPS dl; by_cases h : n = 0 <;> simp [h] <;> rfl
theorem T_eq : varT R = fun n => dl R n 1 := by
  funext n; unfold varT dl; by_cases h : n = 1 <;> simp [h] <;> rfl

theorem one_mul1 (f : FPS R) : mulFPS R (fun n => dl R n 0) f = f := by
  funext n
  unfold mulFPS
  rw [sn_single R _ _ 0 (by omega) (fun i _ hi => by dsimp only; rw [dl_ne R i 0 hi]; simp only [rm]; grind)]
  dsimp only; rw [dl_eq, Nat.sub_zero]; simp only [rm]; grind

theorem mul_one1 (f : FPS R) : mulFPS R f (fun n => dl R n 0) = f := by
  funext n
  unfold mulFPS
  rw [sn_single R _ _ n (by omega) (fun i hi hne => by dsimp only; rw [dl_ne R (n - i) 0 (by omega)]; simp only [rm]; grind)]
  dsimp only; rw [Nat.sub_self, dl_eq]; simp only [rm]; grind

theorem mul_T (g : FPS R) (n : Nat) : mulFPS R g (fun n => dl R n 1) n = if n = 0 then 0 else g (n - 1) := by
  unfold mulFPS
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl]
    show (0 : R.E) + R.mul (g 0) (dl R 0 1) = 0
    rw [dl_ne R 0 1 (by omega)]; simp only [rm]; grind
  · rw [if_neg h0]
    rw [sn_single R _ _ (n - 1) (by omega) (fun i hi hne => by dsimp only; rw [dl_ne R (n - i) 1 (by omega)]; simp only [rm]; grind)]
    dsimp only; rw [show n - (n - 1) = 1 by omega, dl_eq]; simp only [rm]; grind

theorem low1 (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (n : Nat) (hn : n ≤ 1) : mulFPS R g h n = 0 := by
  unfold mulFPS
  apply sn_zero; intro i hi
  by_cases h0 : i = 0
  · subst h0; rw [hg]; simp only [rm]; grind
  · rw [show n - i = 0 by omega, hh]; simp only [rm]; grind

theorem pow1_0 (g : FPS R) : powFPS R g 0 = fun n => dl R n 0 := one_eq R
theorem pow1_1 (g : FPS R) : powFPS R g 1 = g := by
  show mulFPS R (oneFPS R) g = g
  rw [one_eq, one_mul1]

theorem ev1 (F : FPS2 R) (g h : FPS R) (hF : ∀ i j, 2 ≤ i ∨ 2 ≤ j → F i j = 0)
    (h00 : F 0 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0) (n : Nat) :
    eval2 R F g h n = F 1 0 * g n + F 0 1 * h n + F 1 1 * mulFPS R g h n := by
  unfold eval2
  rw [sn_upto2 R _ _ (fun i _ hi => sn_zero R _ _ (fun j _ => by
    rw [hF i j (Or.inl hi)]; simp only [rm]; grind))]
  rw [sn_upto2 R _ _ (fun j _ hj => by rw [hF 0 j (Or.inr hj)]; simp only [rm]; grind)]
  rw [sn_upto2 R _ _ (fun j _ hj => by rw [hF 1 j (Or.inr hj)]; simp only [rm]; grind)]
  rw [pow1_0, pow1_0, pow1_1, pow1_1, h00]
  simp only [one_mul1, mul_one1, rm]
  by_cases hN : n = 0
  · subst hN
    rw [hg, hh, low1 R g h hg hh 0 (by omega)]
    simp
    grind
  · by_cases h1 : n = 1
    · subst h1
      rw [low1 R g h hg hh 1 (by omega)]
      simp
      grind
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega)]
      grind

end X1

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, n + 1 => bin m n + bin m (n + 1)

theorem bin_gt : ∀ m n, m < n → bin m n = 0 := by
  intro m
  induction m with
  | zero => intro n h; cases n with | zero => omega | succ n => rfl
  | succ m ih =>
    intro n h
    cases n with
    | zero => omega
    | succ n => show bin m n + bin m (n + 1) = 0; rw [ih n (by omega), ih (n + 1) (by omega)]

theorem bin_self : ∀ m, bin m m = 1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show bin m m + bin m (m + 1) = 1; rw [ih, bin_gt m (m + 1) (by omega)]

section X2
variable (R : CommRingS)

theorem nc_succ (m : Nat) : ((m + 1 : Nat) : R.E) = (m : R.E) + 1 := by
  cases m with
  | zero => show R.one = R.add R.zero R.one; rw [R.zero_add]
  | succ m => rfl

theorem ncR (n : Nat) : natCastR R n = (n : R.E) := by
  induction n with
  | zero => rfl
  | succ n ih => show R.add (natCastR R n) R.one = _; rw [ih, nc_succ]; rfl

theorem mulBy_ss (m : Nat) : mulBy (Gss R) m = fun n => (m : R.E) * dl R n 1 := by
  induction m with
  | zero => funext n; show R.zero = (0 : R.E) * dl R n 1; simp only [r0]; grind
  | succ m ih =>
    funext n
    show eval2 R (Fss R) (mulBy (Gss R) m) (varT R) n = _
    rw [T_eq, ev1 R (Fss R) _ _ (Fss_supp R) (Fss_vals R).1
      (by rw [ih]; show (m : R.E) * dl R 0 1 = 0; rw [dl_ne R 0 1 (by omega)]; grind) (dl_ne R 0 1 (by omega)) n]
    rw [(Fss_vals R).2.1, (Fss_vals R).2.2.1, (Fss_vals R).2.2.2, ih, nc_succ]
    grind

theorem hV_ss (p : Nat) (hp : 2 ≤ p) : hasseVerschiebung (Gss R) p = R.zero := by
  show mulBy (Gss R) p p = R.zero
  rw [mulBy_ss]; dsimp only; rw [dl_ne R p 1 (by omega)]; simp only [r0]; grind

theorem mulBy_ord (m : Nat) : mulBy (Gord R) m = fun n => if n = 0 then (0 : R.E) else (bin m n : R.E) := by
  induction m with
  | zero =>
    funext n
    show R.zero = _
    by_cases h : n = 0
    · rw [if_pos h]; rfl
    · rw [if_neg h, bin_gt 0 n (by omega)]; rfl
  | succ m ih =>
    funext n
    show eval2 R (Ford R) (mulBy (Gord R) m) (varT R) n = _
    rw [T_eq, ev1 R (Ford R) _ _ (Ford_supp R) (Ford_vals R).1
      (by rw [ih]; show (if 0 = 0 then (0 : R.E) else _) = 0; rw [if_pos rfl]) (dl_ne R 0 1 (by omega)) n]
    rw [(Ford_vals R).2.1, (Ford_vals R).2.2.1, (Ford_vals R).2.2.2, mul_T, ih]
    by_cases h0 : n = 0
    · subst h0; simp only [if_pos]; rw [dl_ne R 0 1 (by omega)]; grind
    · by_cases h1 : n = 1
      · subst h1
        simp only [if_neg (show (1 : Nat) ≠ 0 by omega), if_pos, dl_eq]
        show (1 : R.E) * (bin m 1 : R.E) + 1 * 1 + 1 * 0 = ((bin m 0 + bin m 1 : Nat) : R.E)
        have : bin m 0 = 1 := by cases m <;> rfl
        rw [this, Nat.add_comm, nc_succ]; grind
      · dsimp only
        rw [if_neg h0, if_neg h0, if_neg (show n - 1 ≠ 0 by omega), dl_ne R n 1 h1]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        show (1 : R.E) * (bin m (k + 1) : R.E) + 1 * 0 + 1 * (bin m (k + 1 - 1) : R.E) =
          ((bin m k + bin m (k + 1) : Nat) : R.E)
        rw [show k + 1 - 1 = k by omega]
        have hc : ∀ a b : Nat, ((a + b : Nat) : R.E) = (a : R.E) + (b : R.E) := by
          intro a b
          induction b with
          | zero => show (a : R.E) = (a : R.E) + 0; grind
          | succ b ihb => rw [← Nat.add_assoc, nc_succ, nc_succ, ihb]; grind
        rw [hc]; grind

theorem hV_ord (p : Nat) (hp : 2 ≤ p) : hasseVerschiebung (Gord R) p = R.one := by
  show mulBy (Gord R) p p = R.one
  rw [mulBy_ord]; dsimp only; rw [if_neg (by omega), bin_self]; rfl

theorem iu_ss : invDiffUnit (Gss R) = fun n => dl R n 0 := by
  funext i; show Fss R i 1 = dl R i 0
  unfold Fss; rw [dl_eq, dl_ne R 1 0 (by omega)]; grind

theorem iu_ord : invDiffUnit (Gord R) = fun n => dl R n 0 + dl R n 1 := by
  funext i; show Ford R i 1 = _
  unfold Ford; rw [dl_eq, dl_ne R 1 0 (by omega)]; grind

theorem dT : derivFPS R (varT R) = fun n => dl R n 0 := by
  funext n
  unfold derivFPS
  rw [T_eq]; dsimp only
  rw [ncR]
  by_cases h : n = 0
  · subst h; rw [dl_eq, dl_eq]; simp only [rm]; rw [show ((0 + 1 : Nat) : R.E) = 1 from rfl]; grind
  · rw [dl_ne R (n + 1) 1 (by omega), dl_ne R n 0 h]; simp only [rm]; grind

theorem dOne : derivFPS R (fun n => dl R n 0) = fun _ => 0 := by
  funext n; unfold derivFPS; dsimp only; rw [dl_ne R (n + 1) 0 (by omega)]; simp only [rm]; grind

theorem dZero : derivFPS R (fun _ => (0 : R.E)) = fun _ => 0 := by
  funext n; unfold derivFPS; simp only [rm]; grind

theorem mulZero1 (u : FPS R) : mulFPS R u (fun _ => (0 : R.E)) = fun _ => 0 := by
  funext n; unfold mulFPS; apply sn_zero; intro i _; simp only [rm]; grind

theorem dU : derivFPS R (fun n => dl R n 0 + dl R n 1) = fun n => dl R n 0 := by
  funext n
  unfold derivFPS
  dsimp only
  rw [ncR]
  by_cases h : n = 0
  · subst h; rw [dl_ne R 1 0 (by omega), dl_eq, dl_eq]; simp only [rm]
    show ((1 : Nat) : R.E) * (0 + 1) = 1; show R.one * (0 + 1) = R.one; grind
  · rw [dl_ne R (n + 1) 0 (by omega), dl_ne R (n + 1) 1 (by omega), dl_ne R n 0 h]; simp only [rm]; grind

theorem it_ss (k : Nat) : iterDeriv (Gss R) (k + 2) (varT R) = fun _ => 0 := by
  induction k with
  | zero =>
    show invDeriv (Gss R) (invDeriv (Gss R) (varT R)) = _
    unfold invDeriv
    rw [iu_ss, dT]
    simp only [one_mul1]
    rw [dOne]
  | succ k ih =>
    show invDeriv (Gss R) (iterDeriv (Gss R) (k + 2) (varT R)) = _
    rw [ih]; unfold invDeriv; rw [dZero, mulZero1]

theorem hKM_ss (p : Nat) (hp : 2 ≤ p) : hasseKM (Gss R) p = R.zero := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  show iterDeriv (Gss R) (k + 2) (varT R) 0 = R.zero
  rw [it_ss]; rfl

theorem it_ord (k : Nat) : iterDeriv (Gord R) (k + 1) (varT R) = fun n => dl R n 0 + dl R n 1 := by
  induction k with
  | zero =>
    show invDeriv (Gord R) (varT R) = _
    unfold invDeriv
    rw [iu_ord, dT, mul_one1]
  | succ k ih =>
    show invDeriv (Gord R) (iterDeriv (Gord R) (k + 1) (varT R)) = _
    rw [ih]; unfold invDeriv; rw [iu_ord, dU, mul_one1]

theorem hKM_ord (p : Nat) (hp : 2 ≤ p) : hasseKM (Gord R) p = R.one := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  show iterDeriv (Gord R) (k + 1) (varT R) 0 = R.one
  rw [it_ord]; dsimp only; rw [dl_eq, dl_ne R 0 1 (by omega)]; show R.one + R.zero = R.one
  simp only [ra, r0, r1]; grind

end X2

def zp (q : Nat) : CommRingS where
  E := Fin (q + 2)
  zero := 0
  one := 1
  add a b := a + b
  neg a := -a
  mul a b := a * b
  add_assoc a b c := by grind
  zero_add a := by grind
  add_zero a := by grind
  add_comm a b := by grind
  add_neg a := by grind
  mul_assoc a b c := by grind
  one_mul a := by grind
  mul_one a := by grind
  mul_comm a b := by grind
  left_distrib a b c := by grind
  right_distrib a b c := by grind

theorem zp_val (q n : Nat) : (natCastR (zp q) n).val = n % (q + 2) := by
  induction n with
  | zero => show (0 : Fin (q + 2)).val = 0 % (q + 2); rw [Nat.zero_mod]; rfl
  | succ n ih =>
    have h1 : (1 : Fin (q + 2)).val = 1 % (q + 2) := rfl
    have e : (@HAdd.hAdd (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) _ (natCastR (zp q) n) 1).val =
        ((natCastR (zp q) n).val + (1 : Fin (q + 2)).val) % (q + 2) := Fin.val_add _ _
    refine e.trans ?_
    rw [ih, h1, ← Nat.add_mod]

theorem zp_char (q : Nat) : natCastR (zp q) (q + 2) = (zp q).zero := by
  apply Fin.ext
  rw [zp_val, Nat.mod_self]
  rfl

theorem zp_ne (q : Nat) : (zp q).one ≠ (zp q).zero := by
  intro h
  have := congrArg Fin.val h
  change (1 : Fin (q + 2)).val = (0 : Fin (q + 2)).val at this
  simp at this

theorem part2 : ∀ (p : Nat), NatPrime p →
      ∃ (R : CommRingS) (Gord Gss : FormalGroupLaw R),
        natCastR R p = R.zero ∧
        R.one ≠ R.zero ∧
        hasseVerschiebung Gord p = R.one ∧
        hasseKM Gord p = R.one ∧
        hasseVerschiebung Gss p = R.zero ∧
        hasseKM Gss p = R.zero := by
  intro p hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.1; omega⟩
  exact ⟨zp q, Gord (zp q), Gss (zp q), zp_char q, zp_ne q, hV_ord _ _ (by omega), hKM_ord _ _ (by omega),
    hV_ss _ _ (by omega), hKM_ss _ _ (by omega)⟩

section Y
variable {R : CommRingS}

theorem mulBy_zero_coeff (G : FormalGroupLaw R) (m : Nat) : mulBy G m 0 = R.zero := by
  cases m with
  | zero => rfl
  | succ m =>
    show eval2 R G.F (mulBy G m) (varT R) 0 = R.zero
    unfold eval2
    show (0 : R.E) + (sumNat R (0 + 1 - 0) (fun j => R.mul (G.F 0 j) (mulFPS R (powFPS R (mulBy G m) 0) (powFPS R (varT R) j) 0))) = R.zero
    have h00 : G.F 0 0 = R.zero := by rw [G.unit_right 0, if_neg (by omega)]
    show (0 : R.E) + ((0 : R.E) + R.mul (G.F 0 0) _) = R.zero
    rw [h00]; simp only [rm, r0]; grind

theorem invDeriv_smul (G : FormalGroupLaw R) (c : R.E) (f : FPS R) :
    invDeriv G (smulFPS R c f) = smulFPS R c (invDeriv G f) := by
  funext n
  unfold invDeriv mulFPS derivFPS smulFPS
  dsimp only
  rw [rm, ← sn_mulL]
  apply sn_ext; intro i _
  simp only [rm]; grind

theorem iterScaled_eq (G : FormalGroupLaw R) (lam : R.E) (k : Nat) (f : FPS R) :
    iterScaledDeriv G lam k f = smulFPS R (powR R lam k) (iterDeriv G k f) := by
  induction k with
  | zero => funext n; show f n = R.mul R.one (f n); rw [R.one_mul]
  | succ k ih =>
    show smulFPS R lam (invDeriv G (iterScaledDeriv G lam k f)) =
      smulFPS R (R.mul (powR R lam k) lam) (invDeriv G (iterDeriv G k f))
    rw [ih, invDeriv_smul]
    funext n; unfold smulFPS; simp only [rm]; grind

/-- Reduction of Part 1 of the main theorem to three core facts about the formal group:
(H1) the `p`-series has no coefficients at exponents prime to `p`;
(H2) the `p`-th iterate of the invariant derivation is `hasseKM` times the invariant derivation;
(H3) the two Hasse invariants agree. -/
theorem part1_of (p : Nat) (hp : NatPrime p) (G : FormalGroupLaw R)
    (H1 : ∀ n, ¬ p ∣ n → mulBy G p n = R.zero)
    (H2 : ∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f))
    (H3 : hasseVerschiebung G p = hasseKM G p) :
    (∃ V : FPS R,
      V 0 = R.zero ∧
      (∀ n, mulBy G p n = if p ∣ n then V (n / p) else R.zero) ∧
      V 1 = hasseVerschiebung G p) ∧
    (∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f)) ∧
    hasseVerschiebung G p = hasseKM G p ∧
    (∀ (lam : R.E) (f : FPS R),
      iterScaledDeriv G lam p f =
        smulFPS R (R.mul (powR R lam (p - 1)) (hasseVerschiebung G p))
          (smulFPS R lam (invDeriv G f))) := by
  have hp2 := hp.1
  refine ⟨⟨fun k => mulBy G p (k * p), ?_, ?_, ?_⟩, H2, H3, ?_⟩
  · show mulBy G p (0 * p) = R.zero
    rw [Nat.zero_mul]; exact mulBy_zero_coeff G p
  · intro n
    by_cases hd : p ∣ n
    · rw [if_pos hd]
      obtain ⟨k, rfl⟩ := hd
      show mulBy G p (p * k) = mulBy G p (p * k / p * p)
      rw [Nat.mul_div_cancel_left k (by omega), Nat.mul_comm]
    · rw [if_neg hd]; exact H1 n hd
  · show mulBy G p (1 * p) = mulBy G p p
    rw [Nat.one_mul]
  · intro lam f
    rw [iterScaled_eq, H2, H3]
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    funext n
    unfold smulFPS
    show R.mul (R.mul (powR R lam k) lam) (R.mul (hasseKM G (k + 1)) (invDeriv G f n)) =
      R.mul (R.mul (powR R lam (k + 1 - 1)) (hasseKM G (k + 1))) (R.mul lam (invDeriv G f n))
    rw [Nat.add_sub_cancel]
    simp only [rm]; grind

end Y

section Z
variable (R : CommRingS)

theorem sn_shift (n : Nat) (φ : Nat → R.E) :
    sumNat R (n + 1) φ = φ 0 + sumNat R n (fun i => φ (i + 1)) := by
  induction n with
  | zero => show (0 : R.E) + φ 0 = φ 0 + 0; grind
  | succ n ih => rw [sn_succ, ih, sn_succ]; grind

theorem sn_rev (n : Nat) (φ : Nat → R.E) :
    sumNat R (n + 1) φ = sumNat R (n + 1) (fun i => φ (n - i)) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [sn_shift R (n + 1) φ, ih (fun i => φ (i + 1)), sn_succ R (n + 1) (fun i => φ (n + 1 - i))]
    rw [Nat.sub_self]
    have : sumNat R (n + 1) (fun i => φ (n - i + 1)) = sumNat R (n + 1) (fun i => φ (n + 1 - i)) :=
      sn_ext R _ _ _ (fun i hi => by rw [show n - i + 1 = n + 1 - i by omega])
    rw [this]; grind

theorem mul1_comm (f g : FPS R) : mulFPS R f g = mulFPS R g f := by
  funext n
  unfold mulFPS
  rw [sn_rev R n]
  apply sn_ext; intro i hi
  rw [show n - (n - i) = i by omega]
  simp only [rm]; grind

theorem tri_swap (n : Nat) (A : Nat → Nat → R.E) :
    sumNat R (n + 1) (fun i => sumNat R (i + 1) (fun j => A j i)) =
      sumNat R (n + 1) (fun j => sumNat R (n - j + 1) (fun k => A j (j + k))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sn_succ R (n + 1), ih]
    rw [sn_succ R (n + 1) (fun j => sumNat R (n + 1 - j + 1) (fun k => A j (j + k)))]
    have e1 : ∀ j, j < n + 1 → sumNat R (n + 1 - j + 1) (fun k => A j (j + k)) =
        sumNat R (n - j + 1) (fun k => A j (j + k)) + A j (n + 1) := by
      intro j hj
      rw [show n + 1 - j + 1 = (n - j + 1) + 1 by omega, sn_succ, show j + (n - j + 1) = n + 1 by omega]
    rw [sn_ext R _ _ _ e1, sn_add]
    rw [sn_succ R (n + 1) (fun j => A j (n + 1))]
    rw [Nat.sub_self]
    show _ = _ + _ + sumNat R 1 (fun k => A (n + 1) (n + 1 + k))
    show _ = _ + _ + ((0 : R.E) + A (n + 1) (n + 1 + 0))
    grind

theorem mul1_assoc (f g h : FPS R) : mulFPS R (mulFPS R f g) h = mulFPS R f (mulFPS R g h) := by
  funext n
  unfold mulFPS
  have e1 : sumNat R (n + 1) (fun i => R.mul (sumNat R (i + 1) (fun j => R.mul (f j) (g (i - j)))) (h (n - i))) =
      sumNat R (n + 1) (fun i => sumNat R (i + 1) (fun j => f j * g (i - j) * h (n - i))) := by
    apply sn_ext; intro i _
    rw [rm, ← sn_mulR]; apply sn_ext; intro j _; simp only [rm]
  rw [e1, tri_swap R n (fun j i => f j * g (i - j) * h (n - i))]
  apply sn_ext; intro j hj
  rw [rm, ← sn_mulL]
  apply sn_ext; intro k hk
  rw [show j + k - j = k by omega, show n - (j + k) = n - j - k by omega]
  simp only [rm]; grind

theorem mul1_addL (f g h : FPS R) :
    mulFPS R (fun n => f n + g n) h = fun n => mulFPS R f h n + mulFPS R g h n := by
  funext n; unfold mulFPS; rw [← sn_add]; apply sn_ext; intro i _; simp only [rm]; grind

theorem mul1_addR (f g h : FPS R) :
    mulFPS R f (fun n => g n + h n) = fun n => mulFPS R f g n + mulFPS R f h n := by
  funext n; unfold mulFPS; rw [← sn_add]; apply sn_ext; intro i _; simp only [rm]; grind

end Z

section Z2
variable (R : CommRingS)

theorem nc_add (a b : Nat) : ((a + b : Nat) : R.E) = (a : R.E) + (b : R.E) := by
  induction b with
  | zero => show (a : R.E) = (a : R.E) + 0; grind
  | succ b ihb => rw [← Nat.add_assoc, nc_succ, nc_succ, ihb]; grind

theorem deriv_eq (f : FPS R) (n : Nat) : derivFPS R f n = ((n + 1 : Nat) : R.E) * f (n + 1) := by
  unfold derivFPS; rw [ncR]; rfl

theorem leibniz (f g : FPS R) :
    derivFPS R (mulFPS R f g) = fun n => mulFPS R (derivFPS R f) g n + mulFPS R f (derivFPS R g) n := by
  funext n
  rw [deriv_eq]
  unfold mulFPS
  have e0 : ∀ i, i < n + 1 + 1 → ((n + 1 : Nat) : R.E) * R.mul (f i) (g (n + 1 - i)) =
      (i : R.E) * (f i * g (n + 1 - i)) + ((n + 1 - i : Nat) : R.E) * (f i * g (n + 1 - i)) := by
    intro i hi
    have : ((n + 1 : Nat) : R.E) = (i : R.E) + ((n + 1 - i : Nat) : R.E) := by
      rw [← nc_add, show i + (n + 1 - i) = n + 1 by omega]
    rw [this]; simp only [rm]; grind
  rw [← sn_mulL, sn_ext R _ _ _ e0, sn_add]
  congr 1
  · rw [sn_shift]
    show (0 : R.E) * _ + _ = _
    have e1 : ∀ i, i < n + 1 → ((i + 1 : Nat) : R.E) * (f (i + 1) * g (n + 1 - (i + 1))) =
        R.mul (derivFPS R f i) (g (n - i)) := by
      intro i hi
      rw [deriv_eq, show n + 1 - (i + 1) = n - i by omega]; simp only [rm]; grind
    rw [sn_ext R _ _ _ e1]; grind
  · rw [sn_succ]
    rw [Nat.sub_self]
    show _ + ((0 : Nat) : R.E) * _ = _
    have e2 : ∀ i, i < n + 1 → ((n + 1 - i : Nat) : R.E) * (f i * g (n + 1 - i)) =
        R.mul (f i) (derivFPS R g (n - i)) := by
      intro i hi
      rw [deriv_eq, show n + 1 - i = n - i + 1 by omega]; simp only [rm]; grind
    rw [sn_ext R _ _ _ e2]
    show _ + (0 : R.E) * _ = _
    grind

end Z2

section P
variable (R : CommRingS)

def smF (c : R.E) (f : FPS R) : FPS R := fun n => c * f n

theorem pow_succ1 (g : FPS R) (i : Nat) : powFPS R g (i + 1) = mulFPS R (powFPS R g i) g := rfl

theorem pow_low (g : FPS R) (hg : g 0 = 0) : ∀ i n, n < i → powFPS R g i n = 0 := by
  intro i
  induction i with
  | zero => intro n h; omega
  | succ i ih =>
    intro n hn
    rw [pow_succ1]
    unfold mulFPS
    apply sn_zero; intro k hk
    by_cases hki : k < i
    · rw [ih k hki]; simp only [rm]; grind
    · rw [show n - k = 0 by omega, hg]; simp only [rm]; grind

theorem mul_smL (c : R.E) (f g : FPS R) : mulFPS R (smF R c f) g = smF R c (mulFPS R f g) := by
  funext n; unfold mulFPS smF; rw [← sn_mulL]; apply sn_ext; intro i _; simp only [rm]; grind

theorem mul_smR (c : R.E) (f g : FPS R) : mulFPS R f (smF R c g) = smF R c (mulFPS R f g) := by
  funext n; unfold mulFPS smF; rw [← sn_mulL]; apply sn_ext; intro i _; simp only [rm]; grind

theorem power_rule (g : FPS R) (i : Nat) :
    derivFPS R (powFPS R g (i + 1)) = smF R ((i + 1 : Nat) : R.E) (mulFPS R (powFPS R g i) (derivFPS R g)) := by
  induction i with
  | zero =>
    rw [pow_succ1, leibniz]
    funext n
    show _ = ((0 + 1 : Nat) : R.E) * _
    rw [show ((0 + 1 : Nat) : R.E) = 1 from rfl]
    have h0 : derivFPS R (powFPS R g 0) = fun _ => 0 := by
      show derivFPS R (oneFPS R) = _
      rw [one_eq, dOne]
    rw [h0, mul1_comm R (fun _ => (0 : R.E)), mulZero1]
    grind
  | succ i ih =>
    rw [pow_succ1, leibniz, ih, mul_smL, mul1_assoc, mul1_comm R (derivFPS R g) g, ← mul1_assoc, ← pow_succ1]
    funext n
    unfold smF
    rw [nc_succ R (i + 1)]
    grind

end P

section Q
variable (R : CommRingS)

def compS (φ g : FPS R) : FPS R := fun n => sumNat R (n + 1) (fun i => φ i * powFPS R g i n)

theorem sn_split (j m : Nat) (f : Nat → R.E) :
    sumNat R (j + m) f = sumNat R j f + sumNat R m (fun t => f (j + t)) := by
  induction m with
  | zero => show sumNat R j f = sumNat R j f + 0; grind
  | succ m ih => rw [← Nat.add_assoc, sn_succ, ih, sn_succ]; grind

theorem mul_from (h g : FPS R) (j n : Nat) (hj : j ≤ n) (hlow : ∀ k, k < j → h k = 0) :
    mulFPS R h g n = sumNat R (n - j + 1) (fun t => h (j + t) * g (n - (j + t))) := by
  unfold mulFPS
  rw [show n + 1 = j + (n - j + 1) by omega, sn_split]
  rw [sn_zero R j _ (fun k hk => by rw [hlow k hk]; simp only [rm]; grind)]
  simp only [rm]; grind

theorem chain1 (φ g : FPS R) (hg : g 0 = 0) :
    derivFPS R (compS R φ g) = mulFPS R (compS R (derivFPS R φ) g) (derivFPS R g) := by
  funext n
  rw [deriv_eq]
  unfold compS
  have eL : ((n + 1 : Nat) : R.E) * sumNat R (n + 1 + 1) (fun i => φ i * powFPS R g i (n + 1)) =
      sumNat R (n + 1) (fun j => ((j + 1 : Nat) : R.E) * φ (j + 1) * mulFPS R (powFPS R g j) (derivFPS R g) n) := by
    rw [← sn_mulL, sn_shift]
    have e0 : ((n + 1 : Nat) : R.E) * (φ 0 * powFPS R g 0 (n + 1)) = 0 := by
      show ((n + 1 : Nat) : R.E) * (φ 0 * oneFPS R (n + 1)) = 0
      rw [one_eq]; dsimp only; rw [dl_ne R (n + 1) 0 (by omega)]; grind
    rw [e0]
    have e1 : ∀ j, j < n + 1 → ((n + 1 : Nat) : R.E) * (φ (j + 1) * powFPS R g (j + 1) (n + 1)) =
        ((j + 1 : Nat) : R.E) * φ (j + 1) * mulFPS R (powFPS R g j) (derivFPS R g) n := by
      intro j _
      have hp := congrFun (power_rule R g j) n
      rw [deriv_eq] at hp
      unfold smF at hp
      grind
    rw [sn_ext R _ _ _ e1]; grind
  rw [eL]
  unfold mulFPS
  have eR1 : ∀ k, k < n + 1 → R.mul (sumNat R (k + 1) (fun j => derivFPS R φ j * powFPS R g j k)) (derivFPS R g (n - k)) =
      sumNat R (k + 1) (fun j => derivFPS R φ j * powFPS R g j k * derivFPS R g (n - k)) := by
    intro k _; rw [rm, ← sn_mulR]
  rw [sn_ext R _ _ _ eR1]
  rw [tri_swap R n (fun j k => derivFPS R φ j * powFPS R g j k * derivFPS R g (n - k))]
  apply sn_ext; intro j hj
  have hm := mul_from R (powFPS R g j) (derivFPS R g) j n (by omega) (fun k hk => pow_low R g hg j k hk)
  unfold mulFPS at hm
  rw [hm, deriv_eq R φ j, ← sn_mulL]
  apply sn_ext; intro t _
  grind

end Q

section Q2
variable (R : CommRingS)

theorem sn_swap (A B : Nat) (f : Nat → Nat → R.E) :
    sumNat R A (fun a => sumNat R B (fun b => f a b)) = sumNat R B (fun b => sumNat R A (fun a => f a b)) := by
  induction A with
  | zero => show (0 : R.E) = sumNat R B (fun b => 0); rw [sn_zero R B _ (fun _ _ => rfl)]
  | succ A ih =>
    rw [sn_succ, ih]
    have : sumNat R B (fun b => sumNat R (A + 1) (fun a => f a b)) =
        sumNat R B (fun b => sumNat R A (fun a => f a b) + f A b) := sn_ext R _ _ _ (fun b _ => sn_succ R A _)
    rw [this, sn_add]

theorem prod_low (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (i j n : Nat) (hn : n < i + j) :
    mulFPS R (powFPS R g i) (powFPS R h j) n = 0 := by
  unfold mulFPS
  apply sn_zero; intro k hk
  by_cases hki : k < i
  · rw [pow_low R g hg i k hki]; simp only [rm]; grind
  · rw [pow_low R h hh j (n - k) (by omega)]; simp only [rm]; grind

theorem sum_prefix (N m : Nat) (f : Nat → R.E) (hm : m ≤ N) (hz : ∀ k, m ≤ k → k < N → f k = 0) :
    sumNat R N f = sumNat R m f := by
  rw [show N = m + (N - m) by omega, sn_split]
  rw [sn_zero R _ (fun t => f (m + t)) (fun t ht => hz (m + t) (by omega) (by omega))]
  grind

theorem ev_square (Φ : FPS2 R) (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (n N : Nat) (hN : n + 1 ≤ N) :
    eval2 R Φ g h n = sumNat R N (fun i => sumNat R N (fun j =>
      Φ i j * mulFPS R (powFPS R g i) (powFPS R h j) n)) := by
  unfold eval2
  rw [sum_prefix R N (n + 1) _ hN (fun i hi _ => sn_zero R _ _ (fun j _ => by
    rw [prod_low R g h hg hh i j n (by omega)]; grind))]
  apply sn_ext; intro i hi
  rw [sum_prefix R N (n + 1 - i) _ (by omega) (fun j hj _ => by
    rw [prod_low R g h hg hh i j n (by omega)]; grind)]
  apply sn_ext; intro j _
  simp only [rm]

end Q2

section Q3
variable (R : CommRingS)

def D1 (Φ : FPS2 R) : FPS2 R := fun i j => ((i + 1 : Nat) : R.E) * Φ (i + 1) j
def D2 (Φ : FPS2 R) : FPS2 R := fun i j => ((j + 1 : Nat) : R.E) * Φ i (j + 1)

theorem mulP_low (g h f : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (i j n : Nat) (hn : n < i + j) :
    mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) f n = 0 := by
  unfold mulFPS
  apply sn_zero; intro k hk
  have := prod_low R g h hg hh i j k (by omega)
  unfold mulFPS at this
  rw [this]; simp only [rm]; grind

theorem mul_eval_square (Φ : FPS2 R) (g h f : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (n : Nat) :
    mulFPS R (eval2 R Φ g h) f n = sumNat R (n + 2) (fun i => sumNat R (n + 2) (fun j =>
      Φ i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) f n)) := by
  unfold mulFPS
  have e1 : ∀ k, k < n + 1 → R.mul (eval2 R Φ g h k) (f (n - k)) =
      sumNat R (n + 2) (fun i => sumNat R (n + 2) (fun j =>
        Φ i j * mulFPS R (powFPS R g i) (powFPS R h j) k * f (n - k))) := by
    intro k hk
    rw [ev_square R Φ g h hg hh k (n + 2) (by omega), rm, ← sn_mulR]
    apply sn_ext; intro i _
    rw [← sn_mulR]
  rw [sn_ext R _ _ _ e1, sn_swap]
  apply sn_ext; intro i _
  rw [sn_swap]
  apply sn_ext; intro j _
  rw [← sn_mulL]
  apply sn_ext; intro k _
  unfold mulFPS
  simp only [rm]; grind

end Q3

section Q4
variable (R : CommRingS)

theorem dpow0 (g : FPS R) : derivFPS R (powFPS R g 0) = fun _ => 0 := by
  show derivFPS R (oneFPS R) = _
  rw [one_eq, dOne]

theorem zero_mul1 (f : FPS R) : mulFPS R (fun _ => (0 : R.E)) f = fun _ => 0 := by
  rw [mul1_comm, mulZero1]

theorem chain2 (Φ : FPS2 R) (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) :
    derivFPS R (eval2 R Φ g h) = fun n => mulFPS R (eval2 R (D1 R Φ) g h) (derivFPS R g) n +
      mulFPS R (eval2 R (D2 R Φ) g h) (derivFPS R h) n := by
  funext n
  rw [mul_eval_square R _ g h _ hg hh n, mul_eval_square R _ g h _ hg hh n]
  rw [deriv_eq, ev_square R Φ g h hg hh (n + 1) (n + 2) (by omega)]
  have eL : ∀ i j, ((n + 1 : Nat) : R.E) * (Φ i j * mulFPS R (powFPS R g i) (powFPS R h j) (n + 1)) =
      Φ i j * mulFPS R (derivFPS R (powFPS R g i)) (powFPS R h j) n +
      Φ i j * mulFPS R (powFPS R g i) (derivFPS R (powFPS R h j)) n := by
    intro i j
    have hl := congrFun (leibniz R (powFPS R g i) (powFPS R h j)) n
    rw [deriv_eq] at hl
    grind
  rw [← sn_mulL]
  have e2 : ∀ i, i < n + 2 → ((n + 1 : Nat) : R.E) * sumNat R (n + 2) (fun j =>
      Φ i j * mulFPS R (powFPS R g i) (powFPS R h j) (n + 1)) =
      sumNat R (n + 2) (fun j => Φ i j * mulFPS R (derivFPS R (powFPS R g i)) (powFPS R h j) n) +
      sumNat R (n + 2) (fun j => Φ i j * mulFPS R (powFPS R g i) (derivFPS R (powFPS R h j)) n) := by
    intro i _
    rw [← sn_mulL, ← sn_add]
    exact sn_ext R _ _ _ (fun j _ => eL i j)
  rw [sn_ext R _ _ _ e2, sn_add]
  congr 1
  · -- first-variable part
    rw [sn_shift R (n + 1) (fun i => sumNat R (n + 2) (fun j => Φ i j *
        mulFPS R (derivFPS R (powFPS R g i)) (powFPS R h j) n))]
    rw [sn_succ R (n + 1) (fun i => sumNat R (n + 2) (fun j => D1 R Φ i j *
        mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (derivFPS R g) n))]
    have z0 : sumNat R (n + 2) (fun j => Φ 0 j * mulFPS R (derivFPS R (powFPS R g 0)) (powFPS R h j) n) = 0 := by
      apply sn_zero; intro j _
      rw [dpow0, zero_mul1]; grind
    have zl : sumNat R (n + 2) (fun j => D1 R Φ (n + 1) j *
        mulFPS R (mulFPS R (powFPS R g (n + 1)) (powFPS R h j)) (derivFPS R g) n) = 0 := by
      apply sn_zero; intro j _
      rw [mulP_low R g h _ hg hh (n + 1) j n (by omega)]; grind
    rw [z0, zl]
    have em : ∀ i, i < n + 1 → sumNat R (n + 2) (fun j => Φ (i + 1) j *
        mulFPS R (derivFPS R (powFPS R g (i + 1))) (powFPS R h j) n) =
        sumNat R (n + 2) (fun j => D1 R Φ i j *
        mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (derivFPS R g) n) := by
      intro i _
      apply sn_ext; intro j _
      rw [power_rule, mul_smL, mul1_assoc, mul1_comm R (derivFPS R g) (powFPS R h j), ← mul1_assoc]
      unfold smF D1
      grind
    rw [sn_ext R _ _ _ em]
    grind
  · -- second-variable part
    have em : ∀ i, i < n + 2 → sumNat R (n + 2) (fun j => Φ i j *
        mulFPS R (powFPS R g i) (derivFPS R (powFPS R h j)) n) =
        sumNat R (n + 2) (fun j => D2 R Φ i j *
        mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (derivFPS R h) n) := by
      intro i _
      rw [sn_shift R (n + 1) (fun j => Φ i j * mulFPS R (powFPS R g i) (derivFPS R (powFPS R h j)) n)]
      rw [sn_succ R (n + 1) (fun j => D2 R Φ i j *
        mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (derivFPS R h) n)]
      have z0 : Φ i 0 * mulFPS R (powFPS R g i) (derivFPS R (powFPS R h 0)) n = 0 := by
        rw [dpow0, mulZero1]; grind
      have zl : D2 R Φ i (n + 1) * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h (n + 1))) (derivFPS R h) n = 0 := by
        rw [mulP_low R g h _ hg hh i (n + 1) n (by omega)]; grind
      rw [z0, zl]
      have em2 : ∀ j, j < n + 1 → Φ i (j + 1) * mulFPS R (powFPS R g i) (derivFPS R (powFPS R h (j + 1))) n =
          D2 R Φ i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (derivFPS R h) n := by
        intro j _
        rw [power_rule, mul_smR, ← mul1_assoc]
        unfold smF D2
        grind
      rw [sn_ext R _ _ _ em2]
      grind
    exact sn_ext R _ _ _ em

end Q4

section H
variable (R : CommRingS)

theorem compS_T (φ : FPS R) : compS R φ (varT R) = φ := by
  funext n
  unfold compS
  have hT : ∀ i, powFPS R (varT R) i = fun m => dl R m i := by
    intro i
    induction i with
    | zero => exact one_eq R
    | succ i ih =>
      rw [pow_succ1, ih, T_eq]
      funext m
      rw [mul_T]
      by_cases h0 : m = 0
      · subst h0; rw [if_pos rfl, dl_ne R 0 (i + 1) (by omega)]
      · rw [if_neg h0]
        by_cases hm : m = i + 1
        · subst hm; rw [show i + 1 - 1 = i by omega, dl_eq, dl_eq]
        · rw [dl_ne R m (i + 1) hm, dl_ne R (m - 1) i (by omega)]
  rw [sn_single R _ _ n (by omega) (fun i hi hne => by rw [hT]; dsimp only; rw [dl_ne R n i (Ne.symm hne)]; grind)]
  rw [hT]; dsimp only; rw [dl_eq]; grind

theorem smF_zero (f : FPS R) : smF R 0 f = fun _ => 0 := by
  funext n; unfold smF; grind

theorem unit_cancel (u f : FPS R) (hu : u 0 = 1) (h : mulFPS R u f = fun _ => 0) : f = fun _ => 0 := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn := congrFun h n
    unfold mulFPS at hn
    rw [sn_shift R n] at hn
    rw [sn_zero R n _ (fun k hk => by rw [ih (n - (k + 1)) (by omega)]; simp only [rm]; grind)] at hn
    rw [hu, Nat.sub_zero] at hn
    simp only [rm] at hn
    grind

end H

section H2
variable {R : CommRingS}

theorem inv_ident (G : FormalGroupLaw R)
    (I1 : ∀ m, mulFPS R (eval2 R (D1 R G.F) (mulBy G m) (varT R)) (compS R (invDiffUnit G) (mulBy G m)) =
      compS R (invDiffUnit G) (mulBy G (m + 1)))
    (I2 : ∀ m, mulFPS R (eval2 R (D2 R G.F) (mulBy G m) (varT R)) (compS R (invDiffUnit G) (varT R)) =
      compS R (invDiffUnit G) (mulBy G (m + 1))) :
    ∀ m, mulFPS R (invDiffUnit G) (derivFPS R (mulBy G m)) =
      smF R (m : R.E) (compS R (invDiffUnit G) (mulBy G m)) := by
  intro m
  induction m with
  | zero =>
    show mulFPS R (invDiffUnit G) (derivFPS R (fun _ => (0 : R.E))) = _
    rw [dZero, mulZero1]
    funext n; unfold smF; show (0 : R.E) = (0 : R.E) * _; grind
  | succ m ih =>
    have hg : mulBy G m 0 = 0 := mulBy_zero_coeff G m
    have hT : varT R 0 = 0 := by rw [T_eq]; exact dl_ne R 0 1 (by omega)
    show mulFPS R (invDiffUnit G) (derivFPS R (eval2 R G.F (mulBy G m) (varT R))) = _
    rw [chain2 R G.F _ _ hg hT, dT, mul1_addR, mul_one1]
    have e1 : mulFPS R (invDiffUnit G) (mulFPS R (eval2 R (D1 R G.F) (mulBy G m) (varT R)) (derivFPS R (mulBy G m))) =
        smF R (m : R.E) (compS R (invDiffUnit G) (mulBy G (m + 1))) := by
      rw [← mul1_assoc, mul1_comm R (invDiffUnit G), mul1_assoc, ih, mul_smR, I1]
    have e2 : mulFPS R (invDiffUnit G) (eval2 R (D2 R G.F) (mulBy G m) (varT R)) =
        compS R (invDiffUnit G) (mulBy G (m + 1)) := by
      rw [mul1_comm, ← I2 m, compS_T]
    rw [e1, e2]
    funext n
    unfold smF
    rw [nc_succ]
    grind

theorem gcd_kill (x : R.E) : ∀ a b : Nat, (a : R.E) * x = 0 → (b : R.E) * x = 0 →
    ((Nat.gcd a b : Nat) : R.E) * x = 0 := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 b => intro _ hb; rw [Nat.gcd_zero_left]; exact hb
  | H1 a b ha ih =>
    intro hA hB
    rw [Nat.gcd_rec]
    apply ih _ hA
    have hm : ((b : Nat) : R.E) = ((b / a * a : Nat) : R.E) + ((b % a : Nat) : R.E) := by
      rw [← nc_add, Nat.div_add_mod']
    have hmul : ∀ c d : Nat, ((c * d : Nat) : R.E) = (c : R.E) * (d : R.E) := by
      intro c d
      induction d with
      | zero => show (0 : R.E) = (c : R.E) * 0; grind
      | succ d ihd => rw [Nat.mul_succ, nc_add, ihd, nc_succ]; grind
    rw [hm, hmul] at hB
    grind

theorem H1_of (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R)
    (I1 : ∀ m, mulFPS R (eval2 R (D1 R G.F) (mulBy G m) (varT R)) (compS R (invDiffUnit G) (mulBy G m)) =
      compS R (invDiffUnit G) (mulBy G (m + 1)))
    (I2 : ∀ m, mulFPS R (eval2 R (D2 R G.F) (mulBy G m) (varT R)) (compS R (invDiffUnit G) (varT R)) =
      compS R (invDiffUnit G) (mulBy G (m + 1))) :
    ∀ n, ¬ p ∣ n → mulBy G p n = R.zero := by
  intro n hn
  have hp0 : (p : R.E) = 0 := by rw [← ncR]; exact hR
  have key := inv_ident G I1 I2 p
  rw [hp0, smF_zero] at key
  have hu : invDiffUnit G 0 = 1 := by
    show G.F 0 1 = 1
    rw [G.unit_left 1, if_pos rfl]; rfl
  have hd := unit_cancel R _ _ hu key
  cases n with
  | zero => exact absurd (Nat.dvd_zero p) hn
  | succ k =>
    have h1 := congrFun hd k
    rw [deriv_eq] at h1
    have h2 : (p : R.E) * mulBy G p (k + 1) = 0 := by rw [hp0]; grind
    have hg := gcd_kill (mulBy G p (k + 1)) (k + 1) p h1 h2
    have hgcd : Nat.gcd (k + 1) p = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_right (k + 1) p) with h | h
      · exact h
      · exfalso; apply hn; rw [← h]; exact Nat.gcd_dvd_left (k + 1) p
    rw [hgcd] at hg
    show mulBy G p (k + 1) = 0
    rw [show ((1 : Nat) : R.E) = 1 from rfl] at hg
    grind

end H2

section TM
variable (R : CommRingS)

def mono (M : Nat) : FPS R := fun m => dl R m M

theorem mul_mono (f : FPS R) (M m : Nat) : mulFPS R f (mono R M) m = if M ≤ m then f (m - M) else 0 := by
  unfold mulFPS mono
  by_cases h : M ≤ m
  · rw [if_pos h, sn_single R _ _ (m - M) (by omega) (fun i hi hne => by rw [dl_ne R (m - i) M (by omega)]; simp only [rm]; grind)]
    rw [show m - (m - M) = M by omega, dl_eq]; simp only [rm]; grind
  · rw [if_neg h]
    apply sn_zero; intro i hi
    rw [dl_ne R (m - i) M (by omega)]; simp only [rm]; grind

theorem pow_mono (M j : Nat) : powFPS R (mono R M) j = mono R (j * M) := by
  induction j with
  | zero => show oneFPS R = _; rw [one_eq, Nat.zero_mul]; rfl
  | succ j ih =>
    rw [pow_succ1, ih]
    funext m
    rw [mul_mono]
    unfold mono
    by_cases h : M ≤ m
    · rw [if_pos h]
      by_cases h2 : m - M = j * M
      · rw [h2, dl_eq, show m = (j + 1) * M by rw [Nat.succ_mul]; omega, dl_eq]
      · rw [dl_ne R _ _ h2, dl_ne R m ((j + 1) * M) (by rw [Nat.succ_mul]; omega)]
    · rw [if_neg h, dl_ne R m ((j + 1) * M) (by rw [Nat.succ_mul]; have := Nat.zero_le (j * M); omega)]

def ordGE (f : FPS R) (L : Nat) : Prop := ∀ m, m < L → f m = 0

theorem ord_mulL (f g : FPS R) (L : Nat) (h : ordGE R f L) : ordGE R (mulFPS R f g) L := by
  intro m hm; unfold mulFPS; apply sn_zero; intro i hi; rw [h i (by omega)]; simp only [rm]; grind

theorem ord_mulR (f g : FPS R) (L : Nat) (h : ordGE R g L) : ordGE R (mulFPS R f g) L := by
  rw [mul1_comm]; exact ord_mulL R g f L h

theorem ord_mul2 (f g : FPS R) (a b : Nat) (hf : ordGE R f a) (hg : ordGE R g b) : ordGE R (mulFPS R f g) (a + b) := by
  intro m hm; unfold mulFPS; apply sn_zero; intro i hi
  by_cases h1 : i < a
  · rw [hf i h1]; simp only [rm]; grind
  · rw [hg (m - i) (by omega)]; simp only [rm]; grind

end TM

section TM2
variable (R : CommRingS)

def addF (f g : FPS R) : FPS R := fun m => f m + g m

theorem ord_add (f g : FPS R) (L : Nat) (hf : ordGE R f L) (hg : ordGE R g L) : ordGE R (addF R f g) L := by
  intro m hm; unfold addF; rw [hf m hm, hg m hm]; grind

theorem binom1 (h δ : FPS R) (M : Nat) (hδ : ordGE R δ M) (j : Nat) :
    ∃ E : FPS R, ordGE R E (2 * M) ∧
      powFPS R (addF R h δ) (j + 1) =
        addF R (addF R (powFPS R h (j + 1)) (smF R ((j + 1 : Nat) : R.E) (mulFPS R (powFPS R h j) δ))) E := by
  induction j with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    rw [pow1_1, pow1_1, pow1_0, one_mul1]
    funext m; unfold addF smF
    rw [show ((0 + 1 : Nat) : R.E) = 1 from rfl]
    grind
  | succ j ih =>
    obtain ⟨E, hE, he⟩ := ih
    refine ⟨addF R (smF R ((j + 1 : Nat) : R.E) (mulFPS R (mulFPS R (powFPS R h j) δ) δ))
      (mulFPS R E (addF R h δ)), ?_, ?_⟩
    · apply ord_add
      · intro m hm
        unfold smF
        have := ord_mul2 R (mulFPS R (powFPS R h j) δ) δ M M (ord_mulR R _ δ M hδ) hδ m (by omega)
        rw [this]; grind
      · exact ord_mulL R E _ (2 * M) hE
    · rw [pow_succ1, he]
      have hA : ∀ (a b c : FPS R) (d : FPS R), mulFPS R (addF R (addF R a b) c) d =
          addF R (addF R (mulFPS R a d) (mulFPS R b d)) (mulFPS R c d) := by
        intro a b c d
        unfold addF
        rw [mul1_addL, mul1_addL]
      rw [hA]
      have hB : ∀ (a d e : FPS R), mulFPS R a (addF R d e) = addF R (mulFPS R a d) (mulFPS R a e) := by
        intro a d e; unfold addF; rw [mul1_addR]
      rw [hB (powFPS R h (j + 1)), hB (smF R _ _), mul_smL, mul_smL]
      rw [← pow_succ1]
      rw [mul1_assoc R (powFPS R h j) δ h, mul1_comm R δ h, ← mul1_assoc R (powFPS R h j) h δ, ← pow_succ1]
      funext m
      unfold addF smF
      rw [nc_succ R (j + 1)]
      grind

end TM2

section TM3
variable {R : CommRingS}

theorem compS_prefix (φ A : FPS R) (hA : A 0 = 0) (n L : Nat) (hL : n + 1 ≤ L) :
    compS R φ A n = sumNat R L (fun i => φ i * powFPS R A i n) := by
  unfold compS
  rw [sum_prefix R L (n + 1) _ hL (fun i hi _ => by rw [pow_low R A hA i n (by omega)]; grind)]

theorem E1 (G : FormalGroupLaw R) (A : FPS R) (hA : A 0 = 0) (M m : Nat) (hM : 1 ≤ M) (hm : m < 2 * M) :
    eval2 R G.F A (mono R M) m =
      A m + (if M ≤ m then compS R (invDiffUnit G) A (m - M) else 0) := by
  have hk : mono R M 0 = 0 := dl_ne R 0 M (by omega)
  have hF0 : ∀ i, G.F i 0 = if i = 1 then (1 : R.E) else 0 := fun i => G.unit_right i
  rw [ev_square R G.F A (mono R M) hA hk m (m + 1) (by omega)]
  by_cases h0 : m = 0
  · subst h0
    rw [if_neg (by omega)]
    rw [sn_single R 1 _ 0 (by omega) (fun i hi hne => by omega)]
    rw [sn_single R 1 _ 0 (by omega) (fun i hi hne => by omega)]
    rw [hF0, if_neg (by omega), hA]; grind
  · have inner : ∀ i, i < m + 1 → sumNat R (m + 1) (fun j => G.F i j *
        mulFPS R (powFPS R A i) (powFPS R (mono R M) j) m) =
        G.F i 0 * powFPS R A i m + G.F i 1 * (if M ≤ m then powFPS R A i (m - M) else 0) := by
      intro i _
      rw [sn_upto2 R _ _ (fun j _ hj => by
        rw [pow_mono, mul_mono, if_neg (by have : 2 * M ≤ j * M := Nat.mul_le_mul_right M hj; omega)]; grind)]
      rw [if_pos (by omega), if_pos (by omega), pow_mono, pow_mono, mul_mono, mul_mono, Nat.zero_mul, Nat.one_mul,
        if_pos (Nat.zero_le _), Nat.sub_zero]
    rw [sn_ext R _ _ _ inner, sn_add]
    rw [sn_single R (m + 1) (fun i => G.F i 0 * powFPS R A i m) 1 (by omega)
      (fun i _ hi => by rw [hF0, if_neg hi]; grind)]
    rw [hF0, if_pos rfl, pow1_1]
    by_cases hMm : M ≤ m
    · rw [if_pos hMm, compS_prefix (invDiffUnit G) A hA (m - M) (m + 1) (by omega)]
      have : ∀ i, i < m + 1 → G.F i 1 * (if M ≤ m then powFPS R A i (m - M) else 0) =
          invDiffUnit G i * powFPS R A i (m - M) := by
        intro i _; rw [if_pos hMm]; rfl
      rw [sn_ext R _ _ _ this]; grind
    · rw [if_neg hMm]
      rw [sn_zero R _ _ (fun i _ => by rw [if_neg hMm]; grind)]
      grind

end TM3

section TM4
variable {R : CommRingS}

theorem sq_to_box (Φ : FPS2 R) (g h w : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (n A B : Nat)
    (hA : n + 1 ≤ A) (hB : n + 1 ≤ B) :
    sumNat R A (fun i => sumNat R B (fun j => Φ i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) w n)) =
    sumNat R (n + 1) (fun i => sumNat R (n + 1) (fun j => Φ i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) w n)) := by
  rw [sum_prefix R A (n + 1) _ hA (fun i hi _ => sn_zero R _ _ (fun j _ => by
    rw [mulP_low R g h w hg hh i j n (by omega)]; grind))]
  apply sn_ext; intro i _
  rw [sum_prefix R B (n + 1) _ hB (fun j hj _ => by rw [mulP_low R g h w hg hh i j n (by omega)]; grind)]

theorem E3 (G : FormalGroupLaw R) (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (n : Nat) :
    eval2 R G.F g (eval2 R G.F h (mono R (n + 1))) (n + 1 + n) =
      eval2 R G.F g h (n + 1 + n) +
      mulFPS R (eval2 R (D2 R G.F) g h) (compS R (invDiffUnit G) h) n := by
  let M := n + 1
  let K := eval2 R G.F h (mono R M)
  let w := compS R (invDiffUnit G) h
  let δ := mulFPS R w (mono R M)
  have hK : ∀ m, m < 2 * M → K m = h m + δ m := by
    intro m hm
    show eval2 R G.F h (mono R M) m = h m + mulFPS R w (mono R M) m
    rw [E1 G h hh M m (by omega) hm, mul_mono]
  let E : FPS R := fun m => K m + -(h m) + -(δ m)
  have hE : ordGE R E (2 * M) := by
    intro m hm; show K m + -(h m) + -(δ m) = 0; rw [hK m hm]; grind
  have hδ : ordGE R δ M := by
    intro m hm; show mulFPS R w (mono R M) m = 0; rw [mul_mono, if_neg (by omega)]
  let δ' := addF R δ E
  have hδ' : ordGE R δ' M := ord_add R δ E M hδ (fun m hm => hE m (by omega))
  have hKd : K = addF R h δ' := by
    funext m; unfold addF; show K m = h m + (δ m + (K m + -(h m) + -(δ m))); grind
  have hK0 : K 0 = 0 := by rw [hK 0 (by omega)]; rw [hh, hδ 0 (by omega)]; grind
  -- per-term identity
  have term : ∀ i j, mulFPS R (powFPS R g i) (powFPS R K (j + 1)) (M + n) =
      mulFPS R (powFPS R g i) (powFPS R h (j + 1)) (M + n) +
      ((j + 1 : Nat) : R.E) * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) w n := by
    intro i j
    obtain ⟨Ej, hEj, hb⟩ := binom1 R h δ' M hδ' j
    rw [hKd, hb]
    unfold addF
    rw [mul1_addR, mul1_addR]
    dsimp only
    rw [ord_mulR R _ Ej (2 * M) hEj (M + n) (by omega)]
    rw [mul_smR]
    unfold smF
    rw [← mul1_assoc, show δ' = addF R δ E from rfl]
    unfold addF
    rw [mul1_addR]
    dsimp only
    rw [ord_mulR R _ E (2 * M) hE (M + n) (by omega)]
    show _ + ((j + 1 : Nat) : R.E) * (mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) (mulFPS R w (mono R M)) (M + n) + 0) + 0 = _
    rw [← mul1_assoc, mul_mono, if_pos (by omega), show M + n - M = n by omega]
    grind
  show eval2 R G.F g K (M + n) = eval2 R G.F g h (M + n) + mulFPS R (eval2 R (D2 R G.F) g h) w n
  rw [ev_square R G.F g K hg hK0 (M + n) (M + n + 1) (by omega),
    ev_square R G.F g h hg hh (M + n) (M + n + 1) (by omega),
    mul_eval_square R (D2 R G.F) g h w hg hh n,
    sq_to_box (D2 R G.F) g h w hg hh n (n + 2) (n + 2) (by omega) (by omega),
    ← sq_to_box (D2 R G.F) g h w hg hh n (M + n + 1) (M + n + 1) (by omega) (by omega), ← sn_add]
  apply sn_ext; intro i _
  rw [sn_shift R (M + n) (fun j => G.F i j * mulFPS R (powFPS R g i) (powFPS R K j) (M + n)),
    sn_shift R (M + n) (fun j => G.F i j * mulFPS R (powFPS R g i) (powFPS R h j) (M + n)),
    sn_succ R (M + n) (fun j => D2 R G.F i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) w n)]
  rw [mulP_low R g h w hg hh i (M + n) n (by omega), pow1_0, pow1_0]
  have hs : ∀ j, j < M + n → G.F i (j + 1) * mulFPS R (powFPS R g i) (powFPS R K (j + 1)) (M + n) =
      G.F i (j + 1) * mulFPS R (powFPS R g i) (powFPS R h (j + 1)) (M + n) +
      D2 R G.F i j * mulFPS R (mulFPS R (powFPS R g i) (powFPS R h j)) w n := by
    intro j _
    rw [term i j]; unfold D2; grind
  rw [sn_ext R _ _ _ hs, sn_add]
  grind

end TM4

section TM5
variable {R : CommRingS}

theorem ev0 (Φ : FPS2 R) (h00 : Φ 0 0 = 0) (g h : FPS R) : eval2 R Φ g h 0 = 0 := by
  unfold eval2
  rw [sn_single R 1 _ 0 (by omega) (fun i hi hne => by omega)]
  rw [sn_single R 1 _ 0 (by omega) (fun i hi hne => by omega)]
  rw [h00]; simp only [rm]; grind

theorem ev_swap (Φ Ψ : FPS2 R) (hs : ∀ i j, Φ i j = Ψ j i) (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) :
    eval2 R Φ g h = eval2 R Ψ h g := by
  funext n
  rw [ev_square R Φ g h hg hh n (n + 1) (by omega), ev_square R Ψ h g hh hg n (n + 1) (by omega), sn_swap]
  apply sn_ext; intro j _
  apply sn_ext; intro i _
  rw [hs, mul1_comm R (powFPS R g i)]

theorem I2gen (G : FormalGroupLaw R)
    (S : ∀ a b c : FPS R, a 0 = 0 → b 0 = 0 → c 0 = 0 →
      eval2 R G.F (eval2 R G.F a b) c = eval2 R G.F a (eval2 R G.F b c))
    (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) :
    mulFPS R (eval2 R (D2 R G.F) g h) (compS R (invDiffUnit G) h) =
      compS R (invDiffUnit G) (eval2 R G.F g h) := by
  have h00 : G.F 0 0 = 0 := by rw [G.unit_right 0, if_neg (by omega)]; rfl
  funext n
  have hm0 : mono R (n + 1) 0 = 0 := dl_ne R 0 (n + 1) (by omega)
  have hS := congrFun (S g h (mono R (n + 1)) hg hh hm0) (n + 1 + n)
  rw [E3 G g h hg hh n] at hS
  rw [E1 G (eval2 R G.F g h) (ev0 G.F h00 g h) (n + 1) (n + 1 + n) (by omega) (by omega),
    if_pos (by omega), show n + 1 + n - (n + 1) = n by omega] at hS
  grind

theorem I1gen (G : FormalGroupLaw R)
    (S : ∀ a b c : FPS R, a 0 = 0 → b 0 = 0 → c 0 = 0 →
      eval2 R G.F (eval2 R G.F a b) c = eval2 R G.F a (eval2 R G.F b c))
    (g h : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) :
    mulFPS R (eval2 R (D1 R G.F) g h) (compS R (invDiffUnit G) g) =
      compS R (invDiffUnit G) (eval2 R G.F g h) := by
  rw [ev_swap (D1 R G.F) (D2 R G.F) (fun i j => by unfold D1 D2; rw [G.comm]) g h hg hh,
    I2gen G S h g hh hg, ev_swap G.F G.F G.comm h g hh hg]

theorem H1_of_S (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R)
    (S : ∀ a b c : FPS R, a 0 = 0 → b 0 = 0 → c 0 = 0 →
      eval2 R G.F (eval2 R G.F a b) c = eval2 R G.F a (eval2 R G.F b c)) :
    ∀ n, ¬ p ∣ n → mulBy G p n = R.zero := by
  have hT : varT R 0 = 0 := by rw [T_eq]; exact dl_ne R 0 1 (by omega)
  exact H1_of p hp hR G
    (fun m => I1gen G S (mulBy G m) (varT R) (mulBy_zero_coeff G m) hT)
    (fun m => I2gen G S (mulBy G m) (varT R) (mulBy_zero_coeff G m) hT)

end TM5

section SB
variable (R : CommRingS)

def Q3 (g h k : FPS R) (a b c : Nat) : FPS R :=
  mulFPS R (mulFPS R (powFPS R g a) (powFPS R h b)) (powFPS R k c)

def sub3 (Ψ : FPS3 R) (g h k : FPS R) : FPS R := fun n =>
  sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c =>
    Ψ a b c * Q3 R g h k a b c n)))

theorem pow_ord (g : FPS R) (hg : g 0 = 0) (a : Nat) : ordGE R (powFPS R g a) a :=
  fun m hm => pow_low R g hg a m hm

theorem Q3_low (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) (a b c n : Nat)
    (hn : n < a + b + c) : Q3 R g h k a b c n = 0 :=
  ord_mul2 R _ _ (a + b) c (ord_mul2 R _ _ a b (pow_ord R g hg a) (pow_ord R h hh b)) (pow_ord R k hk c) n hn

theorem sub3_box (Ψ : FPS3 R) (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) (n B : Nat)
    (hB : n + 1 ≤ B) :
    sub3 R Ψ g h k n = sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c =>
      Ψ a b c * Q3 R g h k a b c n))) := by
  unfold sub3
  rw [sum_prefix R B (n + 1) _ hB (fun a ha _ => sn_zero R _ _ (fun b _ => sn_zero R _ _ (fun c _ => by
    rw [Q3_low R g h k hg hh hk a b c n (by omega)]; grind)))]
  apply sn_ext; intro a _
  rw [sum_prefix R B (n + 1) _ hB (fun b hb _ => sn_zero R _ _ (fun c _ => by
    rw [Q3_low R g h k hg hh hk a b c n (by omega)]; grind))]
  apply sn_ext; intro b _
  rw [sum_prefix R B (n + 1) _ hB (fun c hc _ => by
    rw [Q3_low R g h k hg hh hk a b c n (by omega)]; grind)]

theorem pow_add1 (g : FPS R) (a b : Nat) : powFPS R g (a + b) = mulFPS R (powFPS R g a) (powFPS R g b) := by
  induction b with
  | zero => rw [Nat.add_zero, pow1_0, mul_one1]
  | succ b ih => rw [← Nat.add_assoc, pow_succ1, ih, pow_succ1, mul1_assoc]

instance instAssocMul : Std.Associative (mulFPS R) := ⟨mul1_assoc R⟩
instance instCommMul : Std.Commutative (mulFPS R) := ⟨mul1_comm R⟩

theorem Q3_mul (g h k : FPS R) (a b c a' b' c' : Nat) :
    mulFPS R (Q3 R g h k a b c) (Q3 R g h k a' b' c') = Q3 R g h k (a + a') (b + b') (c + c') := by
  unfold Q3
  rw [pow_add1, pow_add1, pow_add1]
  ac_rfl

end SB

section SB2
variable (R : CommRingS)

/-- Reindex one coordinate: sum over A ≤ n of sum over a ≤ A equals sum over a ≤ n, t ≤ n,
provided terms with a + t > n vanish. -/
theorem reidx (n : Nat) (φ : Nat → Nat → R.E) (hz : ∀ a t, n < a + t → φ a (a + t) = 0) :
    sumNat R (n + 1) (fun A => sumNat R (A + 1) (fun a => φ a A)) =
    sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun t => φ a (a + t))) := by
  rw [tri_swap R n (fun a A => φ a A)]
  apply sn_ext; intro a ha
  rw [sum_prefix R (n + 1) (n - a + 1) _ (by omega) (fun t ht _ => hz a t (by omega))]

theorem S3_mul (B : Nat) (f g : Nat → Nat → Nat → R.E) :
    sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c => f a b c))) *
    sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c => g a b c))) =
    sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c =>
      sumNat R B (fun a' => sumNat R B (fun b' => sumNat R B (fun c' => f a b c * g a' b' c')))))) := by
  rw [← sn_mulR]; apply sn_ext; intro a _
  rw [← sn_mulR]; apply sn_ext; intro b _
  rw [← sn_mulR]; apply sn_ext; intro c _
  rw [← sn_mulL]; apply sn_ext; intro a' _
  rw [← sn_mulL]; apply sn_ext; intro b' _
  rw [← sn_mulL]

theorem S6_swap_out (M B : Nat) (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat → R.E) :
    sumNat R M (fun m => sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c =>
      sumNat R B (fun a' => sumNat R B (fun b' => sumNat R B (fun c' => F m a b c a' b' c'))))))) =
    sumNat R B (fun a => sumNat R B (fun b => sumNat R B (fun c =>
      sumNat R B (fun a' => sumNat R B (fun b' => sumNat R B (fun c' =>
        sumNat R M (fun m => F m a b c a' b' c'))))))) := by
  rw [sn_swap]; apply sn_ext; intro a _
  rw [sn_swap]; apply sn_ext; intro b _
  rw [sn_swap]; apply sn_ext; intro c _
  rw [sn_swap]; apply sn_ext; intro a' _
  rw [sn_swap]; apply sn_ext; intro b' _
  rw [sn_swap]

end SB2

section SB3
variable (R : CommRingS)

theorem sub3_mul (P Q : FPS3 R) (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) :
    sub3 R (mulFPS3 R P Q) g h k = mulFPS R (sub3 R P g h k) (sub3 R Q g h k) := by
  funext n
  -- right-hand side
  have eR : mulFPS R (sub3 R P g h k) (sub3 R Q g h k) n =
      sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c =>
        sumNat R (n + 1) (fun a' => sumNat R (n + 1) (fun b' => sumNat R (n + 1) (fun c' =>
          P a b c * Q a' b' c' * Q3 R g h k (a + a') (b + b') (c + c') n)))))) := by
    unfold mulFPS
    have e1 : ∀ m, m < n + 1 → R.mul (sub3 R P g h k m) (sub3 R Q g h k (n - m)) =
        sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c =>
        sumNat R (n + 1) (fun a' => sumNat R (n + 1) (fun b' => sumNat R (n + 1) (fun c' =>
          (P a b c * Q3 R g h k a b c m) * (Q a' b' c' * Q3 R g h k a' b' c' (n - m)))))))) := by
      intro m hm
      rw [sub3_box R P g h k hg hh hk m (n + 1) (by omega), sub3_box R Q g h k hg hh hk (n - m) (n + 1) (by omega),
        rm, S3_mul]
    rw [sn_ext R _ _ _ e1, S6_swap_out]
    apply sn_ext; intro a _; apply sn_ext; intro b _; apply sn_ext; intro c _
    apply sn_ext; intro a' _; apply sn_ext; intro b' _; apply sn_ext; intro c' _
    rw [← Q3_mul R g h k a b c a' b' c']
    unfold mulFPS
    rw [← sn_mulL]
    apply sn_ext; intro m _
    simp only [rm]; grind
  rw [eR]
  -- left-hand side
  unfold sub3 mulFPS3
  have eL1 : ∀ A, A < n + 1 → ∀ B, B < n + 1 → ∀ C, C < n + 1 →
      sumNat R (A + 1) (fun a => sumNat R (B + 1) (fun b => sumNat R (C + 1) (fun c =>
        R.mul (P a b c) (Q (A - a) (B - b) (C - c))))) * Q3 R g h k A B C n =
      sumNat R (A + 1) (fun a => sumNat R (B + 1) (fun b => sumNat R (C + 1) (fun c =>
        P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n))) := by
    intro A _ B _ C _
    rw [← sn_mulR]; apply sn_ext; intro a _
    rw [← sn_mulR]; apply sn_ext; intro b _
    rw [← sn_mulR]; apply sn_ext; intro c _
    simp only [rm]
  rw [sn_ext R _ _ _ (fun A hA => sn_ext R _ _ _ (fun B hB => sn_ext R _ _ _ (fun C hC => eL1 A hA B hB C hC)))]
  -- reorder sums: A a B b C c
  have r1 : ∀ A, A < n + 1 → sumNat R (n + 1) (fun B => sumNat R (n + 1) (fun C =>
      sumNat R (A + 1) (fun a => sumNat R (B + 1) (fun b => sumNat R (C + 1) (fun c =>
        P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n))))) =
      sumNat R (A + 1) (fun a => sumNat R (n + 1) (fun B => sumNat R (B + 1) (fun b =>
        sumNat R (n + 1) (fun C => sumNat R (C + 1) (fun c =>
          P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n))))) := by
    intro A _
    have s1 : ∀ B, B < n + 1 → sumNat R (n + 1) (fun C =>
        sumNat R (A + 1) (fun a => sumNat R (B + 1) (fun b => sumNat R (C + 1) (fun c =>
          P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n)))) =
        sumNat R (A + 1) (fun a => sumNat R (B + 1) (fun b => sumNat R (n + 1) (fun C =>
          sumNat R (C + 1) (fun c => P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n)))) := by
      intro B _
      rw [sn_swap]; apply sn_ext; intro a _
      rw [sn_swap]
    rw [sn_ext R _ _ _ s1, sn_swap]
  rw [sn_ext R _ _ _ r1]
  -- reindex C,c
  have r2 : ∀ A, A < n + 1 → ∀ a, a < A + 1 → ∀ B, B < n + 1 → ∀ b, b < B + 1 →
      sumNat R (n + 1) (fun C => sumNat R (C + 1) (fun c =>
        P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n)) =
      sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
        P a b c * Q (A - a) (B - b) t * Q3 R g h k A B (c + t) n)) := by
    intro A _ a _ B _ b _
    have e := reidx R n (fun c C => P a b c * Q (A - a) (B - b) (C - c) * Q3 R g h k A B C n)
      (fun c t ht => by
        show P a b c * Q (A - a) (B - b) (c + t - c) * Q3 R g h k A B (c + t) n = 0
        rw [Q3_low R g h k hg hh hk A B (c + t) n (by omega)]; grind)
    rw [e]
    apply sn_ext; intro c _; apply sn_ext; intro t _
    rw [Nat.add_sub_cancel_left]
  rw [sn_ext R _ _ _ (fun A hA => sn_ext R _ _ _ (fun a ha => sn_ext R _ _ _ (fun B hB =>
    sn_ext R _ _ _ (fun b hb => r2 A hA a ha B hB b hb))))]
  -- reindex B,b
  have r3 : ∀ A, A < n + 1 → ∀ a, a < A + 1 →
      sumNat R (n + 1) (fun B => sumNat R (B + 1) (fun b => sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
        P a b c * Q (A - a) (B - b) t * Q3 R g h k A B (c + t) n)))) =
      sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun s => sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
        P a b c * Q (A - a) s t * Q3 R g h k A (b + s) (c + t) n)))) := by
    intro A _ a _
    have e := reidx R n (fun b B => sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
        P a b c * Q (A - a) (B - b) t * Q3 R g h k A B (c + t) n)))
      (fun b s hs => sn_zero R _ _ (fun c _ => sn_zero R _ _ (fun t _ => by
        rw [Q3_low R g h k hg hh hk A (b + s) (c + t) n (by omega)]; grind)))
    rw [e]
    apply sn_ext; intro b _; apply sn_ext; intro s _
    rw [Nat.add_sub_cancel_left]
  rw [sn_ext R _ _ _ (fun A hA => sn_ext R _ _ _ (fun a ha => r3 A hA a ha))]
  -- reindex A,a
  have e4 := reidx R n (fun a A => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun s =>
      sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
        P a b c * Q (A - a) s t * Q3 R g h k A (b + s) (c + t) n)))))
    (fun a r hr => sn_zero R _ _ (fun b _ => sn_zero R _ _ (fun s _ => sn_zero R _ _ (fun c _ =>
      sn_zero R _ _ (fun t _ => by rw [Q3_low R g h k hg hh hk (a + r) (b + s) (c + t) n (by omega)]; grind)))))
  rw [e4]
  apply sn_ext; intro a _
  -- now: Σ_r Σ_b Σ_s Σ_c Σ_t  ->  Σ_b Σ_c Σ_r Σ_s Σ_t
  rw [sn_swap]; apply sn_ext; intro b _
  have r5 : ∀ r, r < n + 1 → sumNat R (n + 1) (fun s => sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun t =>
      P a b c * Q (a + r - a) s t * Q3 R g h k (a + r) (b + s) (c + t) n))) =
      sumNat R (n + 1) (fun c => sumNat R (n + 1) (fun s => sumNat R (n + 1) (fun t =>
      P a b c * Q r s t * Q3 R g h k (a + r) (b + s) (c + t) n))) := by
    intro r _
    rw [sn_swap]
    apply sn_ext; intro c _; apply sn_ext; intro s _; apply sn_ext; intro t _
    rw [Nat.add_sub_cancel_left]
  rw [sn_ext R _ _ _ r5, sn_swap]

end SB3

section SB4
variable (R : CommRingS)

theorem sub3_m3 (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) (x y z : Nat) :
    sub3 R (m3 R x y z) g h k = Q3 R g h k x y z := by
  funext n
  by_cases hn : x + y + z ≤ n
  · unfold sub3
    rw [sn_single R _ _ x (by omega) (fun a _ ha => sn_zero R _ _ (fun b _ => sn_zero R _ _ (fun c _ => by
      unfold m3; rw [dl_ne R a x ha]; grind)))]
    rw [sn_single R _ _ y (by omega) (fun b _ hb => sn_zero R _ _ (fun c _ => by
      unfold m3; rw [dl_ne R b y hb]; grind))]
    rw [sn_single R _ _ z (by omega) (fun c _ hc => by unfold m3; rw [dl_ne R c z hc]; grind)]
    unfold m3; rw [dl_eq, dl_eq, dl_eq]; grind
  · rw [Q3_low R g h k hg hh hk x y z n (by omega)]
    unfold sub3
    apply sn_zero; intro a _; apply sn_zero; intro b _; apply sn_zero; intro c _
    unfold m3
    by_cases e : a = x ∧ b = y ∧ c = z
    · obtain ⟨rfl, rfl, rfl⟩ := e
      rw [Q3_low R g h k hg hh hk a b c n (by omega)]; grind
    · have : dl R a x * dl R b y * dl R c z = 0 := by
        by_cases e1 : a = x
        · by_cases e2 : b = y
          · rw [dl_ne R c z (fun e3 => e ⟨e1, e2, e3⟩)]; grind
          · rw [dl_ne R b y e2]; grind
        · rw [dl_ne R a x e1]; grind
      rw [this]; grind

theorem Q3_X (g h k : FPS R) : Q3 R g h k 1 0 0 = g := by
  unfold Q3; rw [pow1_1, pow1_0, pow1_0, mul_one1, mul_one1]
theorem Q3_Y (g h k : FPS R) : Q3 R g h k 0 1 0 = h := by
  unfold Q3; rw [pow1_1, pow1_0, pow1_0, one_mul1, mul_one1]
theorem Q3_Z (g h k : FPS R) : Q3 R g h k 0 0 1 = k := by
  unfold Q3; rw [pow1_1, pow1_0, pow1_0, one_mul1, one_mul1]
theorem Q3_0 (g h k : FPS R) : Q3 R g h k 0 0 0 = fun n => dl R n 0 := by
  unfold Q3; rw [pow1_0, pow1_0, pow1_0, one_mul1, one_mul1]

theorem sub3_pow (A : FPS3 R) (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) (i : Nat) :
    sub3 R (powFPS3 R A i) g h k = powFPS R (sub3 R A g h k) i := by
  induction i with
  | zero =>
    show sub3 R (oneFPS3 R) g h k = oneFPS R
    rw [one3_eq, sub3_m3 R g h k hg hh hk, Q3_0, one_eq]
  | succ i ih =>
    show sub3 R (mulFPS3 R (powFPS3 R A i) A) g h k = mulFPS R (powFPS R (sub3 R A g h k) i) (sub3 R A g h k)
    rw [sub3_mul R _ _ g h k hg hh hk, ih]

end SB4

section SB5
variable (R : CommRingS)

def ord3 (P : FPS3 R) (L : Nat) : Prop := ∀ a b c, a + b + c < L → P a b c = 0

theorem ord3_mul (P Q : FPS3 R) (L1 L2 : Nat) (hP : ord3 R P L1) (hQ : ord3 R Q L2) :
    ord3 R (mulFPS3 R P Q) (L1 + L2) := by
  intro a b c habc
  unfold mulFPS3
  apply sn_zero; intro a' ha'; apply sn_zero; intro b' hb'; apply sn_zero; intro c' hc'
  by_cases h1 : a' + b' + c' < L1
  · rw [hP a' b' c' h1]; simp only [rm]; grind
  · rw [hQ (a - a') (b - b') (c - c') (by omega)]; simp only [rm]; grind

theorem ord3_pow (A : FPS3 R) (hA : A 0 0 0 = 0) : ∀ i, ord3 R (powFPS3 R A i) i := by
  intro i
  induction i with
  | zero => intro a b c h; omega
  | succ i ih =>
    have hA1 : ord3 R A 1 := by
      intro a b c h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      subst ha hb hc; exact hA
    exact ord3_mul R _ _ i 1 ih hA1

theorem ev3_square (F : FPS2 R) (A B : FPS3 R) (hA : A 0 0 0 = 0) (hB : B 0 0 0 = 0) (a b c N : Nat)
    (hN : a + b + c + 1 ≤ N) :
    eval2In3 R F A B a b c = sumNat R N (fun i => sumNat R N (fun j =>
      F i j * mulFPS3 R (powFPS3 R A i) (powFPS3 R B j) a b c)) := by
  unfold eval2In3
  have hz : ∀ i j, a + b + c < i + j → mulFPS3 R (powFPS3 R A i) (powFPS3 R B j) a b c = 0 :=
    fun i j h => ord3_mul R _ _ i j (ord3_pow R A hA i) (ord3_pow R B hB j) a b c h
  rw [sum_prefix R N (a + b + c + 1) _ hN (fun i hi _ => sn_zero R _ _ (fun j _ => by
    rw [hz i j (by omega)]; grind))]
  apply sn_ext; intro i hi
  rw [sum_prefix R N (a + b + c + 1 - i) _ (by omega) (fun j hj _ => by rw [hz i j (by omega)]; grind)]
  apply sn_ext; intro j _
  simp only [rm]

theorem sub3_eval (F : FPS2 R) (A B : FPS3 R) (hA : A 0 0 0 = 0) (hB : B 0 0 0 = 0)
    (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) :
    sub3 R (eval2In3 R F A B) g h k = eval2 R F (sub3 R A g h k) (sub3 R B g h k) := by
  have sA0 : sub3 R A g h k 0 = 0 := by
    show sumNat R 1 (fun a => sumNat R 1 (fun b => sumNat R 1 (fun c => A a b c * Q3 R g h k a b c 0))) = 0
    rw [sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega),
      sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), hA]; grind
  have sB0 : sub3 R B g h k 0 = 0 := by
    show sumNat R 1 (fun a => sumNat R 1 (fun b => sumNat R 1 (fun c => B a b c * Q3 R g h k a b c 0))) = 0
    rw [sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega),
      sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), hB]; grind
  funext n
  rw [ev_square R F _ _ sA0 sB0 n (3 * n + 3) (by omega)]
  unfold sub3
  have e1 : ∀ a, a < n + 1 → ∀ b, b < n + 1 → ∀ c, c < n + 1 →
      eval2In3 R F A B a b c * Q3 R g h k a b c n =
      sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j =>
        F i j * mulFPS3 R (powFPS3 R A i) (powFPS3 R B j) a b c * Q3 R g h k a b c n)) := by
    intro a _ b _ c _
    rw [ev3_square R F A B hA hB a b c (3 * n + 3) (by omega), ← sn_mulR]
    apply sn_ext; intro i _
    rw [← sn_mulR]
  rw [sn_ext R _ _ _ (fun a ha => sn_ext R _ _ _ (fun b hb => sn_ext R _ _ _ (fun c hc => e1 a ha b hb c hc)))]
  -- move i, j outside
  have sw : ∀ (f : Nat → Nat → Nat → Nat → Nat → R.E),
      sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c =>
        sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j => f a b c i j))))) =
      sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j =>
        sumNat R (n + 1) (fun a => sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c => f a b c i j))))) := by
    intro f
    have s1 : ∀ a, sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c =>
        sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j => f a b c i j)))) =
        sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j =>
        sumNat R (n + 1) (fun b => sumNat R (n + 1) (fun c => f a b c i j)))) := by
      intro a
      have s2 : ∀ b, sumNat R (n + 1) (fun c => sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j => f a b c i j))) =
          sumNat R (3 * n + 3) (fun i => sumNat R (3 * n + 3) (fun j => sumNat R (n + 1) (fun c => f a b c i j))) := by
        intro b
        rw [sn_swap]; apply sn_ext; intro i _; rw [sn_swap]
      rw [sn_ext R _ _ _ (fun b _ => s2 b), sn_swap]; apply sn_ext; intro i _; rw [sn_swap]
    rw [sn_ext R _ _ _ (fun a _ => s1 a), sn_swap]; apply sn_ext; intro i _; rw [sn_swap]
  rw [sw]
  apply sn_ext; intro i _; apply sn_ext; intro j _
  have hsub := congrFun (sub3_mul R (powFPS3 R A i) (powFPS3 R B j) g h k hg hh hk) n
  rw [sub3_pow R A g h k hg hh hk, sub3_pow R B g h k hg hh hk] at hsub
  unfold sub3 at hsub
  rw [← hsub, ← sn_mulL]
  apply sn_ext; intro a _; rw [← sn_mulL]; apply sn_ext; intro b _; rw [← sn_mulL]; apply sn_ext; intro c _
  grind

end SB5

section SB6
variable {R : CommRingS}

theorem ev3_000 (F : FPS2 R) (h00 : F 0 0 = 0) (A B : FPS3 R) : eval2In3 R F A B 0 0 0 = 0 := by
  unfold eval2In3
  rw [sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), sn_single R 1 _ 0 (by omega) (fun _ _ h => by omega), h00]
  simp only [rm]; grind

theorem S_of_assoc (G : FormalGroupLaw R) (a b c : FPS R) (ha : a 0 = 0) (hb : b 0 = 0) (hc : c 0 = 0) :
    eval2 R G.F (eval2 R G.F a b) c = eval2 R G.F a (eval2 R G.F b c) := by
  have h00 : G.F 0 0 = 0 := by rw [G.unit_right 0, if_neg (by omega)]; rfl
  have hX : varX3 R 0 0 0 = 0 := by rw [X3_eq]; exact m3_000 R 1 0 0 (by omega)
  have hY : varY3 R 0 0 0 = 0 := by rw [Y3_eq]; exact m3_000 R 0 1 0 (by omega)
  have hZ : varZ3 R 0 0 0 = 0 := by rw [Z3_eq]; exact m3_000 R 0 0 1 (by omega)
  have e := congrArg (fun P => sub3 R P a b c) G.assoc
  rw [sub3_eval R G.F _ _ (ev3_000 G.F h00 _ _) hZ a b c ha hb hc,
    sub3_eval R G.F _ _ hX hY a b c ha hb hc,
    sub3_eval R G.F _ _ hX (ev3_000 G.F h00 _ _) a b c ha hb hc,
    sub3_eval R G.F _ _ hY hZ a b c ha hb hc] at e
  rw [X3_eq, Y3_eq, Z3_eq, sub3_m3 R a b c ha hb hc, sub3_m3 R a b c ha hb hc, sub3_m3 R a b c ha hb hc,
    Q3_X, Q3_Y, Q3_Z] at e
  exact e

theorem H1 (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) :
    ∀ n, ¬ p ∣ n → mulBy G p n = R.zero :=
  H1_of_S p hp hR G (S_of_assoc G)

end SB6

/-- Part 1 of main for given p, R, G, now only modulo H2 and H3 (H1 is proved: theorem H1). -/
theorem part1_of_H2H3 {R : CommRingS} (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero)
    (G : FormalGroupLaw R)
    (H2 : ∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f))
    (H3 : hasseVerschiebung G p = hasseKM G p) :
    (∃ V : FPS R,
      V 0 = R.zero ∧
      (∀ n, mulBy G p n = if p ∣ n then V (n / p) else R.zero) ∧
      V 1 = hasseVerschiebung G p) ∧
    (∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f)) ∧
    hasseVerschiebung G p = hasseKM G p ∧
    (∀ (lam : R.E) (f : FPS R),
      iterScaledDeriv G lam p f =
        smulFPS R (R.mul (powR R lam (p - 1)) (hasseVerschiebung G p))
          (smulFPS R lam (invDeriv G f))) :=
  part1_of p hp G (H1 p hp hR G) H2 H3

section DP
variable {R : CommRingS}

theorem invDeriv_leib (G : FormalGroupLaw R) (f g : FPS R) :
    invDeriv G (mulFPS R f g) = fun n => mulFPS R f (invDeriv G g) n + mulFPS R (invDeriv G f) g n := by
  unfold invDeriv
  rw [leibniz]
  have e := mul1_addR R (invDiffUnit G) (mulFPS R (derivFPS R f) g) (mulFPS R f (derivFPS R g))
  rw [e]
  funext n
  rw [← mul1_assoc, mul1_comm R (invDiffUnit G) (derivFPS R f), mul1_assoc,
    ← mul1_assoc R (invDiffUnit G) f, mul1_comm R (invDiffUnit G) f, mul1_assoc]
  grind

theorem invDeriv_add (G : FormalGroupLaw R) (f g : FPS R) :
    invDeriv G (fun n => f n + g n) = fun n => invDeriv G f n + invDeriv G g n := by
  unfold invDeriv
  have : derivFPS R (fun n => f n + g n) = fun n => derivFPS R f n + derivFPS R g n := by
    funext n; unfold derivFPS; simp only [rm, ra]; grind
  rw [this, mul1_addR]

theorem iter_add (G : FormalGroupLaw R) (k : Nat) (f g : FPS R) :
    iterDeriv G k (fun n => f n + g n) = fun n => iterDeriv G k f n + iterDeriv G k g n := by
  induction k with
  | zero => rfl
  | succ k ih => show invDeriv G (iterDeriv G k _) = _; rw [ih, invDeriv_add]; rfl

theorem iter_smul (G : FormalGroupLaw R) (k : Nat) (c : R.E) (f : FPS R) :
    iterDeriv G k (smulFPS R c f) = smulFPS R c (iterDeriv G k f) := by
  induction k with
  | zero => rfl
  | succ k ih => show invDeriv G (iterDeriv G k _) = _; rw [ih, invDeriv_smul]; rfl

theorem invDeriv_sum (G : FormalGroupLaw R) (K : Nat) (φ : Nat → FPS R) :
    invDeriv G (fun n => sumNat R K (fun k => φ k n)) = fun n => sumNat R K (fun k => invDeriv G (φ k) n) := by
  induction K with
  | zero =>
    show invDeriv G (fun _ => (0 : R.E)) = fun _ => (0 : R.E)
    unfold invDeriv; rw [dZero, mulZero1]
  | succ K ih =>
    have e : (fun n => sumNat R (K + 1) (fun k => φ k n)) = fun n => sumNat R K (fun k => φ k n) + φ K n := rfl
    rw [e, invDeriv_add, ih]; rfl

theorem invDeriv_cmul (G : FormalGroupLaw R) (c : R.E) (f : FPS R) :
    invDeriv G (fun n => c * f n) = fun n => c * invDeriv G f n := invDeriv_smul G c f

theorem bin_succ_succ (m k : Nat) : bin (m + 1) (k + 1) = bin m k + bin m (k + 1) := rfl

/-- General Leibniz rule for the iterated invariant derivation. -/
theorem iter_leib (G : FormalGroupLaw R) (f g : FPS R) : ∀ m : Nat,
    iterDeriv G m (mulFPS R f g) = fun n => sumNat R (m + 1) (fun k =>
      ((bin m k : Nat) : R.E) * mulFPS R (iterDeriv G k f) (iterDeriv G (m - k) g) n) := by
  intro m
  induction m with
  | zero =>
    funext n
    show mulFPS R f g n = (0 : R.E) + ((1 : Nat) : R.E) * mulFPS R f g n
    rw [show ((1 : Nat) : R.E) = 1 from rfl]; grind
  | succ m ih =>
    show invDeriv G (iterDeriv G m (mulFPS R f g)) = _
    rw [ih, invDeriv_sum]
    funext n
    have e1 : ∀ k, k < m + 1 → invDeriv G (fun n => ((bin m k : Nat) : R.E) *
        mulFPS R (iterDeriv G k f) (iterDeriv G (m - k) g) n) n =
        ((bin m k : Nat) : R.E) * mulFPS R (iterDeriv G k f) (iterDeriv G (m + 1 - k) g) n +
        ((bin m k : Nat) : R.E) * mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m - k) g) n := by
      intro k hk
      rw [invDeriv_cmul, invDeriv_leib]
      dsimp only
      rw [show m + 1 - k = (m - k) + 1 by omega,
        show iterDeriv G (m - k + 1) g = invDeriv G (iterDeriv G (m - k) g) from rfl,
        show iterDeriv G (k + 1) f = invDeriv G (iterDeriv G k f) from rfl]
      grind
    rw [sn_ext R _ _ _ e1, sn_add]
    -- target: sum_{k < m+2} bin (m+1) k * D^k f D^(m+1-k) g
    rw [sn_shift R (m + 1) (fun k => ((bin (m + 1) k : Nat) : R.E) *
      mulFPS R (iterDeriv G k f) (iterDeriv G (m + 1 - k) g) n)]
    rw [sn_shift R m (fun k => ((bin m k : Nat) : R.E) *
      mulFPS R (iterDeriv G k f) (iterDeriv G (m + 1 - k) g) n)]
    have e2 : ∀ k, k < m + 1 → ((bin (m + 1) (k + 1) : Nat) : R.E) *
        mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m + 1 - (k + 1)) g) n =
        ((bin m (k + 1) : Nat) : R.E) * mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m + 1 - (k + 1)) g) n +
        ((bin m k : Nat) : R.E) * mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m - k) g) n := by
      intro k hk
      rw [bin_succ_succ, nc_add, show m + 1 - (k + 1) = m - k by omega]
      grind
    rw [sn_ext R _ _ _ e2, sn_add]
    have hz : ((bin m (m + 1) : Nat) : R.E) = 0 := by rw [bin_gt m (m + 1) (by omega)]; rfl
    have e3 : sumNat R (m + 1) (fun k => ((bin m (k + 1) : Nat) : R.E) *
        mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m + 1 - (k + 1)) g) n) =
        sumNat R m (fun k => ((bin m (k + 1) : Nat) : R.E) *
        mulFPS R (iterDeriv G (k + 1) f) (iterDeriv G (m + 1 - (k + 1)) g) n) := by
      rw [sn_succ, hz]; grind
    rw [e3]
    have h0 : bin (m + 1) 0 = bin m 0 := by cases m <;> rfl
    rw [h0, show m + 1 - 0 = m + 1 by omega]
    grind

end DP

theorem bin_one : ∀ m, bin m 1 = m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => show bin m 0 + bin m 1 = m + 1; rw [ih]; cases m <;> (show 1 + _ = _; omega)

theorem bin_absorb : ∀ m k, (k + 1) * bin (m + 1) (k + 1) = (m + 1) * bin m k := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ k => show (k + 1 + 1) * (bin 0 (k + 1) + bin 0 (k + 1 + 1)) = 1 * bin 0 (k + 1); rfl
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      show 1 * (bin (m + 1) 0 + bin (m + 1) 1) = (m + 1 + 1) * bin (m + 1) 0
      rw [bin_one, show bin (m + 1) 0 = 1 by cases m <;> rfl]; omega
    | succ k =>
      show (k + 1 + 1) * (bin (m + 1) (k + 1) + bin (m + 1) (k + 1 + 1)) = (m + 1 + 1) * bin (m + 1) (k + 1)
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [show bin (m + 1) (k + 1) = bin m k + bin m (k + 1) from rfl] at h1 ⊢
      rw [show bin (m + 1) (k + 1 + 1) = bin m (k + 1) + bin m (k + 1 + 1) from rfl] at h2 ⊢
      grind

section DP2
variable {R : CommRingS}

theorem nc_mul (a b : Nat) : ((a * b : Nat) : R.E) = (a : R.E) * (b : R.E) := by
  induction b with
  | zero => show (0 : R.E) = (a : R.E) * 0; grind
  | succ b ih => rw [Nat.mul_succ, nc_add, ih, nc_succ]; grind

theorem bin_prime_zero (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (k : Nat) (hk0 : 0 < k) (hkp : k < p) :
    ((bin p k : Nat) : R.E) = 0 := by
  have hp0 : (p : R.E) = 0 := by rw [← ncR]; exact hR
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  have hab := bin_absorb m k'
  rw [← hm] at hab
  have h1 : ((k' + 1 : Nat) : R.E) * ((bin p (k' + 1) : Nat) : R.E) = 0 := by
    rw [← nc_mul, hab, nc_mul, hp0]; grind
  have h2 : (p : R.E) * ((bin p (k' + 1) : Nat) : R.E) = 0 := by rw [hp0]; grind
  have hg := gcd_kill _ (k' + 1) p h1 h2
  have hgcd : Nat.gcd (k' + 1) p = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right (k' + 1) p) with h | h
    · exact h
    · exfalso
      have := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_left (k' + 1) p)
      omega
  rw [hgcd] at hg
  rw [show ((1 : Nat) : R.E) = 1 from rfl] at hg
  grind

/-- In characteristic p the p-th iterate of the invariant derivation is again a derivation. -/
theorem iterp_derivation (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R)
    (f g : FPS R) :
    iterDeriv G p (mulFPS R f g) = fun n => mulFPS R f (iterDeriv G p g) n + mulFPS R (iterDeriv G p f) g n := by
  rw [iter_leib]
  funext n
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [hm, sn_shift, sn_succ]
  rw [sn_zero R m _ (fun k hk => by
    rw [← hm, bin_prime_zero p hp hR (k + 1) (by omega) (by omega)]; grind)]
  rw [show bin (m + 1) 0 = 1 by cases m <;> rfl, bin_self, show m + 1 - 0 = m + 1 by omega, Nat.sub_self]
  rw [show ((1 : Nat) : R.E) = 1 from rfl]
  show 1 * mulFPS R f (iterDeriv G (m + 1) g) n + (0 + 1 * mulFPS R (iterDeriv G (m + 1) f) g n) = _
  grind

end DP2

section DB
variable {R : CommRingS}

theorem ord_deriv (f : FPS R) (L : Nat) (h : ordGE R f (L + 1)) : ordGE R (derivFPS R f) L := by
  intro m hm; rw [deriv_eq, h (m + 1) (by omega)]; grind

theorem ord_iter (G : FormalGroupLaw R) (f : FPS R) : ∀ k L, ordGE R f (L + k) → ordGE R (iterDeriv G k f) L := by
  intro k
  induction k with
  | zero => intro L h; exact h
  | succ k ih =>
    intro L h
    show ordGE R (mulFPS R (invDiffUnit G) (derivFPS R (iterDeriv G k f))) L
    apply ord_mulR
    apply ord_deriv
    apply ih
    rw [show L + 1 + k = L + (k + 1) by omega]; exact h

theorem iter_zero_fn (G : FormalGroupLaw R) : ∀ k, iterDeriv G k (fun _ => (0 : R.E)) = fun _ => 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => show invDeriv G (iterDeriv G k _) = _; rw [ih]; unfold invDeriv; rw [dZero, mulZero1]

theorem iter_one (G : FormalGroupLaw R) : ∀ k, iterDeriv G (k + 1) (fun n => dl R n 0) = fun _ => 0 := by
  intro k
  induction k with
  | zero =>
    show mulFPS R (invDiffUnit G) (derivFPS R (fun n => dl R n 0)) = _
    rw [dOne, mulZero1]
  | succ k ih => show invDeriv G (iterDeriv G (k + 1) _) = _; rw [ih]; unfold invDeriv; rw [dZero, mulZero1]

theorem iter_sum (G : FormalGroupLaw R) (k K : Nat) (φ : Nat → FPS R) :
    iterDeriv G k (fun n => sumNat R K (fun i => φ i n)) = fun n => sumNat R K (fun i => iterDeriv G k (φ i) n) := by
  induction K with
  | zero => exact iter_zero_fn G k
  | succ K ih =>
    have e : (fun n => sumNat R (K + 1) (fun i => φ i n)) = fun n => sumNat R K (fun i => φ i n) + φ K n := rfl
    rw [e, iter_add, ih]; rfl

theorem mono_succ (k : Nat) : mono R (k + 1) = mulFPS R (mono R k) (varT R) := by
  rw [T_eq]
  funext m
  rw [mul_T]
  unfold mono
  by_cases h0 : m = 0
  · subst h0; rw [if_pos rfl, dl_ne R 0 (k + 1) (by omega)]
  · rw [if_neg h0]
    by_cases hm : m = k + 1
    · subst hm; rw [show k + 1 - 1 = k by omega, dl_eq, dl_eq]
    · rw [dl_ne R m (k + 1) hm, dl_ne R (m - 1) k (by omega)]

theorem mono_zero : mono R 0 = fun n => dl R n 0 := rfl

theorem T_mono : varT R = mono R 1 := by rw [T_eq]; rfl

/-- The p-th iterate applied to monomials. -/
theorem iterp_mono (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) :
    ∀ k, iterDeriv G p (mono R (k + 1)) =
      fun n => ((k + 1 : Nat) : R.E) * mulFPS R (mono R k) (iterDeriv G p (varT R)) n := by
  have hp1 : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨q, hq⟩ := hp1
  intro k
  induction k with
  | zero =>
    rw [← T_mono]
    funext n
    rw [mono_zero, one_mul1]
    show _ = ((1 : Nat) : R.E) * _
    rw [show ((1 : Nat) : R.E) = 1 from rfl]; grind
  | succ k ih =>
    rw [mono_succ (k + 1), iterp_derivation p hp hR G, ih]
    funext n
    have e1 : (fun n => ((k + 1 : Nat) : R.E) * mulFPS R (mono R k) (iterDeriv G p (varT R)) n) =
        smF R ((k + 1 : Nat) : R.E) (mulFPS R (mono R k) (iterDeriv G p (varT R))) := rfl
    rw [e1, mul_smL, mul1_assoc, mul1_comm R (iterDeriv G p (varT R)) (varT R), ← mul1_assoc, ← mono_succ]
    unfold smF
    rw [nc_succ R (k + 1)]
    grind

end DB

section DB2
variable {R : CommRingS}

theorem iterp_formula (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) (f : FPS R) :
    iterDeriv G p f = mulFPS R (derivFPS R f) (iterDeriv G p (varT R)) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
  funext n
  let N := n + p + 2
  let P : FPS R := fun m => sumNat R N (fun k => f k * mono R k m)
  let Rr : FPS R := fun m => f m + -(P m)
  have hPm : ∀ m, m < N → P m = f m := by
    intro m hm
    show sumNat R N (fun k => f k * mono R k m) = f m
    rw [sn_single R N _ m hm (fun k _ hk => by unfold mono; rw [dl_ne R m k (Ne.symm hk)]; grind)]
    unfold mono; rw [dl_eq]; grind
  have hRr : ordGE R Rr ((n + 2) + p) := by
    intro m hm; show f m + -(P m) = 0; rw [hPm m (by omega)]; grind
  have hf : f = fun m => P m + Rr m := by funext m; show f m = P m + (f m + -(P m)); grind
  rw [hf, iter_add]
  show iterDeriv G p P n + iterDeriv G p Rr n = _
  rw [ord_iter G Rr p (n + 2) hRr n (by omega)]
  have hP : iterDeriv G p P = fun m => sumNat R N (fun k => f k * iterDeriv G p (mono R k) m) := by
    show iterDeriv G p (fun m => sumNat R N (fun k => f k * mono R k m)) = _
    rw [iter_sum]
    funext m
    apply sn_ext; intro k _
    have := congrFun (iter_smul G p (f k) (mono R k)) m
    exact this
  rw [hP]
  dsimp only
  rw [show N = (n + p + 1) + 1 from rfl, sn_shift]
  have h0 : iterDeriv G p (mono R 0) n = 0 := by
    rw [mono_zero, hq, iter_one]
  rw [h0]
  have e1 : ∀ j, j < n + p + 1 → f (j + 1) * iterDeriv G p (mono R (j + 1)) n =
      (if j ≤ n then ((j + 1 : Nat) : R.E) * f (j + 1) * iterDeriv G p (varT R) (n - j) else 0) := by
    intro j _
    rw [iterp_mono p hp hR G j]
    dsimp only
    rw [mul1_comm, mul_mono]
    by_cases hj : j ≤ n
    · rw [if_pos hj, if_pos hj]; grind
    · rw [if_neg hj, if_neg hj]; grind
  rw [sn_ext R _ _ _ e1]
  rw [sum_prefix R (n + p + 1) (n + 1) _ (by omega) (fun j hj _ => by rw [if_neg (by omega)])]
  unfold mulFPS
  have e2 : ∀ j, j < n + 1 → (if j ≤ n then ((j + 1 : Nat) : R.E) * f (j + 1) * iterDeriv G p (varT R) (n - j) else 0) =
      R.mul (derivFPS R f j) (iterDeriv G p (varT R) (n - j)) := by
    intro j hj
    rw [if_pos (by omega), deriv_eq]; simp only [rm]
  rw [sn_ext R _ _ _ e2]
  grind

end DB2

section RYs
variable (R : CommRingS)

/-- The power series ring R[[Y]] as a `CommRingS`. -/
abbrev RY : CommRingS where
  E := FPS R
  zero := fun _ => 0
  one := fun n => dl R n 0
  add := fun f g n => f n + g n
  neg := fun f n => -(f n)
  mul := mulFPS R
  add_assoc := by intro a b c; funext n; show a n + b n + c n = a n + (b n + c n); grind
  zero_add := by intro a; funext n; show 0 + a n = a n; grind
  add_zero := by intro a; funext n; show a n + 0 = a n; grind
  add_comm := by intro a b; funext n; show a n + b n = b n + a n; grind
  add_neg := by intro a; funext n; show a n + -(a n) = 0; grind
  mul_assoc := mul1_assoc R
  one_mul := one_mul1 R
  mul_one := mul_one1 R
  mul_comm := mul1_comm R
  left_distrib := fun a b c => mul1_addR R a b c
  right_distrib := fun a b c => mul1_addL R a b c

/-- constant series -/
def iota (a : R.E) : FPS R := smF R a (fun n => dl R n 0)

theorem iota_mul (a : R.E) (q : FPS R) : mulFPS R (iota R a) q = smF R a q := by
  unfold iota; rw [mul_smL, one_mul1]

theorem iota_hadd (a b : R.E) : iota R (R.add a b) = (RY R).add (iota R a) (iota R b) := by
  funext n; show (a + b) * dl R n 0 = a * dl R n 0 + b * dl R n 0; grind

theorem iota_hmul (a b : R.E) : iota R (R.mul a b) = (RY R).mul (iota R a) (iota R b) := by
  show iota R (R.mul a b) = mulFPS R (iota R a) (iota R b)
  rw [iota_mul R a (iota R b)]; funext n; show (a * b) * dl R n 0 = a * (b * dl R n 0); grind

theorem iota_h0 : iota R R.zero = (RY R).zero := by
  funext n; show (0 : R.E) * dl R n 0 = 0; grind

theorem iota_h1 : iota R R.one = (RY R).one := by
  funext n; show (1 : R.E) * dl R n 0 = dl R n 0; grind

theorem sn_RY (N : Nat) (g : Nat → (RY R).E) : sumNat (RY R) N g = fun m => sumNat R N (fun i => g i m) := by
  induction N with
  | zero => rfl
  | succ N ih => funext m; show sumNat (RY R) N g m + g N m = _; rw [ih]; rfl

end RYs

section Hom
variable {R S : CommRingS} (φ : R.E → S.E)
  (ha : ∀ a b, φ (R.add a b) = S.add (φ a) (φ b))
  (hm : ∀ a b, φ (R.mul a b) = S.mul (φ a) (φ b))
  (h0 : φ R.zero = S.zero) (h1 : φ R.one = S.one)
include ha h0

theorem hsn (n : Nat) (f : Nat → R.E) : sumNat S n (fun i => φ (f i)) = φ (sumNat R n f) := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => show S.add (sumNat S n (fun i => φ (f i))) (φ (f n)) = φ (R.add (sumNat R n f) (f n)); rw [ih, ha]

include hm

theorem hmul3 (f g : FPS3 R) :
    mulFPS3 S (fun a b c => φ (f a b c)) (fun a b c => φ (g a b c)) = fun a b c => φ (mulFPS3 R f g a b c) := by
  funext a b c
  unfold mulFPS3
  simp only [← hm, hsn φ ha h0]

theorem hmul1 (f g : FPS R) :
    mulFPS S (fun a => φ (f a)) (fun a => φ (g a)) = fun a => φ (mulFPS R f g a) := by
  funext a
  unfold mulFPS
  simp only [← hm, hsn φ ha h0]

include h1

theorem hone3 : oneFPS3 S = fun a b c => φ (oneFPS3 R a b c) := by
  funext a b c; unfold oneFPS3; split <;> simp only [h0, h1]

theorem hpow3 (f : FPS3 R) (k : Nat) :
    powFPS3 S (fun a b c => φ (f a b c)) k = fun a b c => φ (powFPS3 R f k a b c) := by
  induction k with
  | zero => exact hone3 φ ha hm h0 h1
  | succ k ih => show mulFPS3 S _ _ = _; rw [ih, hmul3 φ ha hm h0]; rfl

theorem hone1 : oneFPS S = fun a => φ (oneFPS R a) := by
  funext a; unfold oneFPS; split <;> simp only [h0, h1]

theorem hpow1 (f : FPS R) (k : Nat) :
    powFPS S (fun a => φ (f a)) k = fun a => φ (powFPS R f k a) := by
  induction k with
  | zero => exact hone1 φ ha hm h0 h1
  | succ k ih => show mulFPS S _ _ = _; rw [ih, hmul1 φ ha hm h0]; rfl

theorem hev3 (F : FPS2 R) (g h : FPS3 R) :
    eval2In3 S (fun i j => φ (F i j)) (fun a b c => φ (g a b c)) (fun a b c => φ (h a b c)) =
      fun a b c => φ (eval2In3 R F g h a b c) := by
  funext a b c
  unfold eval2In3
  simp only [hpow3 φ ha hm h0 h1, hmul3 φ ha hm h0]
  simp only [← hm, hsn φ ha h0]

theorem hev2 (F : FPS2 R) (g h : FPS R) :
    eval2 S (fun i j => φ (F i j)) (fun a => φ (g a)) (fun a => φ (h a)) =
      fun a => φ (eval2 R F g h a) := by
  funext a
  unfold eval2
  simp only [hpow1 φ ha hm h0 h1, hmul1 φ ha hm h0]
  simp only [← hm, hsn φ ha h0]

theorem hX3 : varX3 S = fun a b c => φ (varX3 R a b c) := by
  funext a b c; unfold varX3; split <;> simp only [h0, h1]
theorem hY3 : varY3 S = fun a b c => φ (varY3 R a b c) := by
  funext a b c; unfold varY3; split <;> simp only [h0, h1]
theorem hZ3 : varZ3 S = fun a b c => φ (varZ3 R a b c) := by
  funext a b c; unfold varZ3; split <;> simp only [h0, h1]
theorem hT : varT S = fun a => φ (varT R a) := by
  funext a; unfold varT; split <;> simp only [h0, h1]

theorem hnat (n : Nat) : natCastR S n = φ (natCastR R n) := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => show S.add (natCastR S n) S.one = φ (R.add (natCastR R n) R.one); rw [ih, ha, h1]

theorem hderiv (f : FPS R) : derivFPS S (fun a => φ (f a)) = fun a => φ (derivFPS R f a) := by
  funext a; unfold derivFPS; rw [hnat φ ha hm h0 h1, hm]

/-- transport of a formal group law along a ring map -/
def mapFGL (G : FormalGroupLaw R) : FormalGroupLaw S where
  F := fun i j => φ (G.F i j)
  unit_right := by intro i; rw [G.unit_right]; split <;> simp only [h0, h1]
  unit_left := by intro j; rw [G.unit_left]; split <;> simp only [h0, h1]
  comm := by intro i j; rw [G.comm]
  assoc := by
    rw [hX3 φ ha hm h0 h1, hY3 φ ha hm h0 h1, hZ3 φ ha hm h0 h1, hev3 φ ha hm h0 h1, hev3 φ ha hm h0 h1,
      hev3 φ ha hm h0 h1, hev3 φ ha hm h0 h1, G.assoc]

theorem map_invDeriv (G : FormalGroupLaw R) (f : FPS R) :
    invDeriv (mapFGL φ ha hm h0 h1 G) (fun a => φ (f a)) = fun a => φ (invDeriv G f a) := by
  unfold invDeriv
  rw [hderiv φ ha hm h0 h1]
  exact hmul1 φ ha hm h0 (invDiffUnit G) (derivFPS R f)

theorem map_iter (G : FormalGroupLaw R) (k : Nat) (f : FPS R) :
    iterDeriv (mapFGL φ ha hm h0 h1 G) k (fun a => φ (f a)) = fun a => φ (iterDeriv G k f a) := by
  induction k with
  | zero => rfl
  | succ k ih => show invDeriv _ (iterDeriv _ k _) = _; rw [ih, map_invDeriv]; rfl

end Hom

section E2s
variable {R : CommRingS}

/-- base change of G to R[[Y]] -/
def GY (G : FormalGroupLaw R) : FormalGroupLaw (RY R) :=
  mapFGL (iota R) (iota_hadd R) (iota_hmul R) (iota_h0 R) (iota_h1 R) G

theorem natRY (k : Nat) : natCastR (RY R) k = iota R (natCastR R k) :=
  hnat (R := R) (S := RY R) (iota R) (iota_hadd R) (iota_hmul R) (iota_h0 R) (iota_h1 R) k

theorem derivRY (P : FPS (RY R)) (k : Nat) :
    derivFPS (RY R) P k = smF R ((k + 1 : Nat) : R.E) (P (k + 1)) := by
  show mulFPS R (natCastR (RY R) (k + 1)) (P (k + 1)) = _
  rw [natRY, iota_mul, ncR]

/-- coordinate formula for the invariant derivation of the base-changed law (D_X) -/
theorem XA (G : FormalGroupLaw R) (P : FPS (RY R)) (n m : Nat) :
    invDeriv (GY G) P n m =
      sumNat R (n + 1) (fun i => invDiffUnit G i * (((n - i + 1 : Nat) : R.E) * P (n - i + 1) m)) := by
  show sumNat (RY R) (n + 1) (fun i => mulFPS R (iota R (G.F i 1)) (derivFPS (RY R) P (n - i))) m = _
  rw [sn_RY]
  apply sn_ext; intro i _
  rw [iota_mul, derivRY]
  rfl

theorem comm1 (G : FormalGroupLaw R) (P : FPS (RY R)) :
    invDeriv (GY G) (fun n => invDeriv G (P n)) = fun n => invDeriv G (invDeriv (GY G) P n) := by
  funext n
  have e : invDeriv (GY G) P n =
      fun m => sumNat R (n + 1) (fun i => invDiffUnit G i * (((n - i + 1 : Nat) : R.E) * P (n - i + 1) m)) :=
    funext (XA G P n)
  rw [e, invDeriv_sum]
  funext m
  rw [XA]
  apply sn_ext; intro i _
  have h1 := invDeriv_cmul G (invDiffUnit G i) (fun m => ((n - i + 1 : Nat) : R.E) * P (n - i + 1) m)
  have h2 := invDeriv_cmul G ((n - i + 1 : Nat) : R.E) (P (n - i + 1))
  rw [h1]
  show _ = invDiffUnit G i * invDeriv G (fun n_1 => ((n - i + 1 : Nat) : R.E) * P (n - i + 1) n_1) m
  rw [h2]

theorem commk (G : FormalGroupLaw R) : ∀ (k : Nat) (P : FPS (RY R)),
    invDeriv (GY G) (fun n => iterDeriv G k (P n)) = fun n => iterDeriv G k (invDeriv (GY G) P n) := by
  intro k
  induction k with
  | zero => intro P; rfl
  | succ k ih =>
    intro P
    show invDeriv (GY G) (fun n => invDeriv G ((fun n => iterDeriv G k (P n)) n)) = _
    rw [comm1, ih]
    rfl

theorem iter_succ' (G : FormalGroupLaw R) : ∀ (k : Nat) (f : FPS R),
    iterDeriv G (k + 1) f = iterDeriv G k (invDeriv G f) := by
  intro k
  induction k with
  | zero => intro f; rfl
  | succ k ih => intro f; show invDeriv G (iterDeriv G (k + 1) f) = invDeriv G (iterDeriv G k (invDeriv G f)); rw [ih]

theorem iterXY (G : FormalGroupLaw R)
    (hI : invDeriv (GY G) G.F = fun n => invDeriv G (G.F n)) :
    ∀ k, iterDeriv (GY G) k G.F = fun n => iterDeriv G k (G.F n) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show invDeriv (GY G) (iterDeriv (GY G) k G.F) = _
    rw [ih, commk, hI]
    funext n
    rw [iter_succ']

theorem H2_of_hI (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R)
    (hI : invDeriv (GY G) G.F = fun n => invDeriv G (G.F n)) :
    ∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f) := by
  have hR' : natCastR (RY R) p = (RY R).zero := by rw [natRY, hR, iota_h0]
  have A := iterp_formula p hp hR' (GY G) G.F
  rw [iterXY G hI p] at A
  have hTT : varT (RY R) = fun a => iota R (varT R a) :=
    hT (R := R) (S := RY R) (iota R) (iota_hadd R) (iota_hmul R) (iota_h0 R) (iota_h1 R)
  have C := map_iter (R := R) (S := RY R) (iota R) (iota_hadd R) (iota_hmul R) (iota_h0 R) (iota_h1 R) G p (varT R)
  have C' : iterDeriv (GY G) p (varT (RY R)) = fun a => iota R (iterDeriv G p (varT R) a) := by
    rw [hTT]; exact C
  rw [C'] at A
  have A0 := congrFun A 0
  have hF0 : G.F 0 = varT R := by funext j; rw [G.unit_left]; rfl
  rw [hF0] at A0
  have hw : iterDeriv G p (varT R) = fun m => hasseKM G p * invDiffUnit G m := by
    rw [A0]
    funext m
    show (0 : R.E) + mulFPS R (derivFPS (RY R) G.F 0) (iota R (iterDeriv G p (varT R) 0)) m = _
    rw [derivRY, mul1_comm, iota_mul]
    show (0 : R.E) + hasseKM G p * (((0 + 1 : Nat) : R.E) * G.F (0 + 1) m) = _
    rw [show ((0 + 1 : Nat) : R.E) = 1 from rfl, G.comm]
    show _ = hasseKM G p * G.F m 1
    grind
  intro f
  rw [iterp_formula p hp hR G f, hw]
  funext n
  show mulFPS R (derivFPS R f) (smF R (hasseKM G p) (invDiffUnit G)) n = R.mul (hasseKM G p) (mulFPS R (invDiffUnit G) (derivFPS R f) n)
  rw [mul_smR, mul1_comm]
  rfl

end E2s

section E3g
variable (S : CommRingS)

theorem mono_add (a b : Nat) : mulFPS S (mono S a) (mono S b) = mono S (a + b) := by
  funext m
  rw [mul_mono]
  unfold mono
  by_cases h : b ≤ m
  · rw [if_pos h]
    by_cases h2 : m - b = a
    · rw [h2, dl_eq, show m = a + b by omega, dl_eq]
    · rw [dl_ne S _ _ h2, dl_ne S m (a + b) (by omega)]
  · rw [if_neg h, dl_ne S m (a + b) (by omega)]

theorem smF_smF (a b : S.E) (f : FPS S) : smF S a (smF S b f) = smF S (a * b) f := by
  funext n; unfold smF; grind

end E3g

section E3s
variable {R : CommRingS}

/-- the series Y*T over R[[Y]] -/
def yT (R : CommRingS) : FPS (RY R) := smF (RY R) (mono R 1) (mono (RY R) 1)

theorem powY (j : Nat) : powFPS (RY R) (yT R) j = smF (RY R) (mono R j) (mono (RY R) j) := by
  induction j with
  | zero =>
    show oneFPS (RY R) = _
    rw [one_eq (RY R)]
    funext n
    show dl (RY R) n 0 = (RY R).mul (RY R).one (dl (RY R) n 0)
    rw [(RY R).one_mul]
  | succ j ih =>
    rw [pow_succ1 (RY R), ih]
    unfold yT
    rw [mul_smL, mul_smR, smF_smF, mono_add (RY R)]
    congr 1
    exact mono_add R j 1

theorem powTT (i : Nat) : powFPS (RY R) (varT (RY R)) i = mono (RY R) i := by
  rw [T_mono, pow_mono, Nat.mul_one]

theorem prodTY (i j : Nat) :
    mulFPS (RY R) (powFPS (RY R) (varT (RY R)) i) (powFPS (RY R) (yT R) j) =
      smF (RY R) (mono R j) (mono (RY R) (i + j)) := by
  rw [powTT, powY, mul_smR, mono_add]

theorem evalTY (Ψ : FPS2 R) (N l : Nat) :
    eval2 (RY R) (fun i j => iota R (Ψ i j)) (varT (RY R)) (yT R) N l = if l ≤ N then Ψ (N - l) l else 0 := by
  unfold eval2
  simp only [prodTY]
  have hin : ∀ i, i < N + 1 →
      sumNat (RY R) (N + 1 - i) (fun j => (RY R).mul (iota R (Ψ i j)) (smF (RY R) (mono R j) (mono (RY R) (i + j)) N)) =
        smF R (Ψ i (N - i)) (mono R (N - i)) := by
    intro i hi
    rw [sn_single (RY R) _ _ (N - i) (by omega) (fun j hj hne => by
      unfold smF mono
      rw [dl_ne (RY R) N (i + j) (by omega)]
      show (RY R).mul _ ((RY R).mul _ (RY R).zero) = (RY R).zero
      rw [r_mul_zero, r_mul_zero])]
    unfold smF
    unfold mono
    rw [show i + (N - i) = N by omega, dl_eq (RY R)]
    show (RY R).mul (iota R _) ((RY R).mul (mono R (N - i)) (RY R).one) = _
    rw [(RY R).mul_one]
    exact iota_mul R _ _
  rw [sn_ext (RY R) (N + 1) _ (fun i => smF R (Ψ i (N - i)) (mono R (N - i))) hin, sn_RY]
  show sumNat R (N + 1) (fun i => smF R (Ψ i (N - i)) (mono R (N - i)) l) = _
  unfold smF mono
  by_cases hl : l ≤ N
  · rw [if_pos hl, sn_single R _ _ (N - l) (by omega) (fun i hi hne => by
      rw [dl_ne R l (N - i) (by omega)]; grind)]
    rw [show N - (N - l) = l by omega, dl_eq]; grind
  · rw [if_neg hl]
    apply sn_zero; intro i hi
    rw [dl_ne R l (N - i) (by omega)]; grind

theorem compY (a : FPS R) : compS (RY R) (fun i => iota R (a i)) (yT R) = fun k => smF R (a k) (mono R k) := by
  funext k
  unfold compS
  simp only [powY]
  rw [sn_single (RY R) _ _ k (by omega) (fun i hi hne => by
      unfold smF mono
      rw [dl_ne (RY R) k i (by omega)]
      show (RY R).mul _ ((RY R).mul _ (RY R).zero) = (RY R).zero
      rw [r_mul_zero, r_mul_zero])]
  unfold smF
  unfold mono
  rw [dl_eq (RY R)]
  show (RY R).mul (iota R _) ((RY R).mul (mono R k) (RY R).one) = _
  rw [(RY R).mul_one]
  exact iota_mul R _ _

theorem D1RY (G : FormalGroupLaw R) : D1 (RY R) (GY G).F = fun i j => iota R (D1 R G.F i j) := by
  funext i j
  unfold D1
  rw [← ncR (RY R), natRY, ncR R]
  show (RY R).mul (iota R _) (iota R (G.F (i + 1) j)) = _
  rw [← iota_hmul]; rfl

theorem D2RY (G : FormalGroupLaw R) : D2 (RY R) (GY G).F = fun i j => iota R (D2 R G.F i j) := by
  funext i j
  unfold D2
  rw [← ncR (RY R), natRY, ncR R]
  show (RY R).mul (iota R _) (iota R (G.F i (j + 1))) = _
  rw [← iota_hmul]; rfl

theorem mulRY_iota (A : FPS (RY R)) (c : FPS R) (N l : Nat) :
    mulFPS (RY R) A (fun i => iota R (c i)) N l = sumNat R (N + 1) (fun k => c (N - k) * A k l) := by
  unfold mulFPS
  rw [sn_RY]
  apply sn_ext; intro k _
  show mulFPS R (A k) (iota R (c (N - k))) l = _
  rw [mul1_comm, iota_mul]; rfl

theorem mulRY_B (A : FPS (RY R)) (c : FPS R) (N l : Nat) :
    mulFPS (RY R) A (fun j => smF R (c j) (mono R j)) N l =
      sumNat R (N + 1) (fun k => c (N - k) * (if N - k ≤ l then A k (l - (N - k)) else 0)) := by
  unfold mulFPS
  rw [sn_RY]
  apply sn_ext; intro k _
  show mulFPS R (A k) (smF R (c (N - k)) (mono R (N - k))) l = _
  rw [mul_smR]
  show c (N - k) * mulFPS R (A k) (mono R (N - k)) l = _
  rw [mul_mono]

/-- invariance of the base-changed derivation: u(X) F_1(X,Y) = u(Y) F_2(X,Y) -/
theorem hI (G : FormalGroupLaw R) : invDeriv (GY G) G.F = fun n => invDeriv G (G.F n) := by
  have hS := S_of_assoc (GY G)
  have E1 := I1gen (GY G) hS (varT (RY R)) (yT R) ?_ ?_
  have E2 := I2gen (GY G) hS (varT (RY R)) (yT R) ?_ ?_
  rotate_left
  · unfold varT; rw [if_neg (by omega)]; rfl
  · unfold yT smF mono; rw [dl_ne (RY R) 0 1 (by omega)]; exact r_mul_zero (RY R) _
  · unfold varT; rw [if_neg (by omega)]; rfl
  · unfold yT smF mono; rw [dl_ne (RY R) 0 1 (by omega)]; exact r_mul_zero (RY R) _
  rw [← E2, compS_T, D1RY, D2RY] at E1
  have hu : compS (RY R) (invDiffUnit (GY G)) (yT R) = fun k => smF R (invDiffUnit G k) (mono R k) :=
    compY (invDiffUnit G)
  rw [hu] at E1
  funext n m
  have E := congrFun (congrFun E1 (n + m)) m
  have hL := mulRY_iota (eval2 (RY R) (fun i j => iota R (D1 R G.F i j)) (varT (RY R)) (yT R)) (invDiffUnit G) (n + m) m
  have hR := mulRY_B (eval2 (RY R) (fun i j => iota R (D2 R G.F i j)) (varT (RY R)) (yT R)) (invDiffUnit G) (n + m) m
  simp only [evalTY] at hL hR
  have hL' : mulFPS (RY R) (eval2 (RY R) (fun i j => iota R (D1 R G.F i j)) (varT (RY R)) (yT R)) (invDiffUnit (GY G)) (n + m) m =
      sumNat R (n + m + 1) (fun k => invDiffUnit G (n + m - k) * (if m ≤ k then D1 R G.F (k - m) m else 0)) := hL
  rw [hL', hR] at E
  rw [XA]
  have eL : sumNat R (n + 1) (fun t => invDiffUnit G (n + m - (m + t)) * (if m ≤ m + t then D1 R G.F (m + t - m) m else 0)) =
      sumNat R (n + 1) (fun i => invDiffUnit G i * (((n - i + 1 : Nat) : R.E) * G.F (n - i + 1) m)) := by
    rw [sn_rev]
    apply sn_ext; intro i hi
    rw [if_pos (by omega), show n + m - (m + (n - i)) = i by omega, show m + (n - i) - m = n - i by omega]
    rfl
  have eR : sumNat R (m + 1) (fun t => invDiffUnit G (n + m - (n + t)) *
      (if n + m - (n + t) ≤ m then (if m - (n + m - (n + t)) ≤ n + t then
        D2 R G.F (n + t - (m - (n + m - (n + t)))) (m - (n + m - (n + t))) else 0) else 0)) =
      invDeriv G (G.F n) m := by
    show _ = sumNat R (m + 1) (fun j => R.mul (invDiffUnit G j) (derivFPS R (G.F n) (m - j)))
    rw [sn_rev R m (fun j => R.mul (invDiffUnit G j) (derivFPS R (G.F n) (m - j)))]
    apply sn_ext; intro t ht
    rw [if_pos (by omega), if_pos (by omega), show n + m - (n + t) = m - t by omega,
      show m - (m - t) = t by omega, show n + t - t = n by omega, deriv_eq]
    simp only [rm]
    rfl
  have hLs : sumNat R (n + m + 1) (fun k => invDiffUnit G (n + m - k) * (if m ≤ k then D1 R G.F (k - m) m else 0)) =
      sumNat R (n + 1) (fun i => invDiffUnit G i * (((n - i + 1 : Nat) : R.E) * G.F (n - i + 1) m)) := by
    rw [show n + m + 1 = m + (n + 1) by omega, sn_split]
    rw [sn_zero R m _ (fun k hk => by rw [if_neg (by omega)]; grind), ← eL]
    grind
  have hRs : sumNat R (n + m + 1) (fun k => invDiffUnit G (n + m - k) *
      (if n + m - k ≤ m then (if m - (n + m - k) ≤ k then D2 R G.F (k - (m - (n + m - k))) (m - (n + m - k)) else 0)
        else 0)) = invDeriv G (G.F n) m := by
    rw [show n + m + 1 = n + (m + 1) by omega, sn_split]
    rw [sn_zero R n _ (fun k hk => by rw [if_neg (by omega)]; grind), ← eR]
    grind
  rw [← hLs, E, hRs]

end E3s

theorem H2 {R : CommRingS} (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) :
    ∀ f : FPS R, iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f) :=
  H2_of_hI p hp hR G (hI G)

/-- the w = D^p T = c * u form of H2 -/
theorem H2w {R : CommRingS} (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) :
    iterDeriv G p (varT R) = fun m => hasseKM G p * invDiffUnit G m := by
  rw [H2 p hp hR G (varT R)]
  funext m
  show R.mul (hasseKM G p) (mulFPS R (invDiffUnit G) (derivFPS R (varT R)) m) = _
  rw [dT, mul_one1]
  rfl

section G1s
variable {R : CommRingS}

/-- a 3-variable series with no Z-dependence -/
def nz (C : FPS3 R) : Prop := ∀ a b c, c ≠ 0 → C a b c = 0

theorem nz_mul (C D : FPS3 R) (hC : nz C) (hD : nz D) : nz (mulFPS3 R C D) := by
  intro a b c hc
  unfold mulFPS3
  apply sn_zero; intro i _; apply sn_zero; intro j _; apply sn_zero; intro k hk
  by_cases h0 : k = 0
  · subst h0; rw [hD (a - i) (b - j) (c - 0) (by omega)]; simp only [rm]; grind
  · rw [hC i j k h0]; simp only [rm]; grind

theorem nz_one : nz (oneFPS3 R) := by
  intro a b c hc; unfold oneFPS3; rw [if_neg (by omega)]; rfl

theorem nz_pow (C : FPS3 R) (hC : nz C) : ∀ i, nz (powFPS3 R C i) := by
  intro i
  induction i with
  | zero => exact nz_one
  | succ i ih => exact nz_mul _ _ ih hC

theorem nz_X : nz (varX3 R) := by
  intro a b c hc; unfold varX3; rw [if_neg (by omega)]; rfl
theorem nz_Y : nz (varY3 R) := by
  intro a b c hc; unfold varY3; rw [if_neg (by omega)]; rfl

theorem nz_ev (F : FPS2 R) (C D : FPS3 R) (hC : nz C) (hD : nz D) : nz (eval2In3 R F C D) := by
  intro a b c hc
  unfold eval2In3
  apply sn_zero; intro i _; apply sn_zero; intro j _
  rw [nz_mul _ _ (nz_pow C hC i) (nz_pow D hD j) a b c hc]; simp only [rm]; grind

theorem sub3_nz (C : FPS3 R) (hC : nz C) (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) :
    sub3 R C g h k = eval2 R (fun a b => C a b 0) g h := by
  funext n
  rw [ev_square R _ g h hg hh n (n + 1) (by omega)]
  unfold sub3
  apply sn_ext; intro a _; apply sn_ext; intro b _
  rw [sn_single R _ _ 0 (by omega) (fun c _ hc => by rw [hC a b c hc]; grind)]
  unfold Q3
  rw [pow1_0, mul_one1]

/-- F(X,Y) as a 3-variable series -/
def A3 (G : FormalGroupLaw R) : FPS3 R := eval2In3 R G.F (varX3 R) (varY3 R)

/-- translation operator: (Tr P)(X,Y) = P(F(X,Y),Y) -/
def Tr (G : FormalGroupLaw R) (P : FPS2 R) : FPS2 R :=
  fun a b => eval2In3 R P (A3 G) (varY3 R) a b 0

theorem h00 (G : FormalGroupLaw R) : G.F 0 0 = 0 := by rw [G.unit_right 0, if_neg (by omega)]; rfl

theorem A3_000 (G : FormalGroupLaw R) : A3 G 0 0 0 = 0 := ev3_000 G.F (h00 G) _ _

theorem Y3_000 : varY3 R 0 0 0 = 0 := by rw [Y3_eq]; exact m3_000 R 0 1 0 (by omega)
theorem X3_000 : varX3 R 0 0 0 = 0 := by rw [X3_eq]; exact m3_000 R 1 0 0 (by omega)

theorem sub3_X (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) : sub3 R (varX3 R) g h k = g := by
  rw [X3_eq, sub3_m3 R g h k hg hh hk, Q3_X]
theorem sub3_Y (g h k : FPS R) (hg : g 0 = 0) (hh : h 0 = 0) (hk : k 0 = 0) : sub3 R (varY3 R) g h k = h := by
  rw [Y3_eq, sub3_m3 R g h k hg hh hk, Q3_Y]

theorem T0 : varT R 0 = 0 := by unfold varT; rw [if_neg (by omega)]; rfl

/-- evaluating a translate at (g(T), T) -/
theorem ev_Tr (G : FormalGroupLaw R) (P : FPS2 R) (g : FPS R) (hg : g 0 = 0) :
    eval2 R (Tr G P) g (varT R) = eval2 R P (eval2 R G.F g (varT R)) (varT R) := by
  have hnz : nz (eval2In3 R P (A3 G) (varY3 R)) := nz_ev P _ _ (nz_ev G.F _ _ nz_X nz_Y) nz_Y
  have e1 := sub3_nz _ hnz g (varT R) (varT R) hg T0 T0
  have e2 := sub3_eval R P (A3 G) (varY3 R) (A3_000 G) Y3_000 g (varT R) (varT R) hg T0 T0
  have e3 := sub3_eval R G.F (varX3 R) (varY3 R) X3_000 Y3_000 g (varT R) (varT R) hg T0 T0
  rw [sub3_X g _ _ hg T0 T0, sub3_Y g _ _ hg T0 T0] at e3
  rw [show A3 G = eval2In3 R G.F (varX3 R) (varY3 R) from rfl, e3, sub3_Y g _ _ hg T0 T0] at e2
  rw [show A3 G = eval2In3 R G.F (varX3 R) (varY3 R) from rfl] at e1
  exact e1.symm.trans e2

/-- the 2-variable series X -/
def X2 (R : CommRingS) : FPS2 R := fun a b => varX3 R a b 0

def Trk (G : FormalGroupLaw R) : Nat → FPS2 R → FPS2 R
  | 0, P => P
  | k + 1, P => Tr G (Trk G k P)

theorem ev_X2 (g : FPS R) (hg : g 0 = 0) : eval2 R (X2 R) g (varT R) = g := by
  have := sub3_nz (varX3 R) nz_X g (varT R) (varT R) hg T0 T0
  rw [sub3_X g _ _ hg T0 T0] at this
  exact this.symm

theorem ev_Trk (G : FormalGroupLaw R) : ∀ k j,
    eval2 R (Trk G k (X2 R)) (mulBy G j) (varT R) = mulBy G (j + k) := by
  intro k
  induction k with
  | zero => intro j; exact ev_X2 _ (mulBy_zero_coeff G j)
  | succ k ih =>
    intro j
    show eval2 R (Tr G (Trk G k (X2 R))) (mulBy G j) (varT R) = _
    rw [ev_Tr G _ _ (mulBy_zero_coeff G j)]
    have := ih (j + 1)
    rw [show j + 1 + k = j + (k + 1) by omega] at this
    exact this

theorem pow_zero1 : ∀ i, powFPS R (zeroFPS R) (i + 1) = fun _ => 0 := by
  intro i
  show mulFPS R (powFPS R (zeroFPS R) i) (fun _ => R.zero) = _
  exact mulZero1 R _

theorem evZ (Q : FPS2 R) (n : Nat) : eval2 R Q (zeroFPS R) (varT R) n = Q 0 n := by
  have hz : zeroFPS R 0 = 0 := rfl
  rw [ev_square R Q _ _ hz T0 n (n + 1) (by omega)]
  rw [sn_single R _ _ 0 (by omega) (fun i _ hi => by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    apply sn_zero; intro j _
    rw [pow_zero1, zero_mul1]; grind)]
  rw [sn_single R _ _ n (by omega) (fun j _ hj => by
    rw [show powFPS R (zeroFPS R) 0 = fun n => dl R n 0 from pow1_0 R _, one_mul1, T_mono, pow_mono]
    unfold mono; rw [dl_ne R n (j * 1) (by omega)]; grind)]
  rw [show powFPS R (zeroFPS R) 0 = fun n => dl R n 0 from pow1_0 R _, one_mul1, T_mono, pow_mono]
  unfold mono; rw [Nat.mul_one, dl_eq]; grind

theorem hV_Trk (G : FormalGroupLaw R) (p : Nat) : hasseVerschiebung G p = Trk G p (X2 R) 0 p := by
  have := congrFun (ev_Trk G p 0) p
  rw [show mulBy G 0 = zeroFPS R from rfl, evZ, Nat.zero_add] at this
  exact this.symm

end G1s

section G2s
variable {R : CommRingS}

theorem powY3 (j : Nat) : powFPS3 R (varY3 R) j = m3 R 0 j 0 := by
  induction j with
  | zero => exact one3_eq R
  | succ j ih => show mulFPS3 R _ _ = _; rw [ih, Y3_eq, m3_mul]

theorem powX3 (i : Nat) : powFPS3 R (varX3 R) i = m3 R i 0 0 := by
  induction i with
  | zero => exact one3_eq R
  | succ i ih => show mulFPS3 R _ _ = _; rw [ih, X3_eq, m3_mul]

theorem mulY (C : FPS3 R) (j a b c : Nat) :
    mulFPS3 R C (powFPS3 R (varY3 R) j) a b c = if j ≤ b then C a (b - j) c else 0 := by
  rw [powY3]
  unfold mulFPS3
  rw [sn_single R _ _ a (by omega) (fun i _ hi => sn_zero R _ _ (fun l _ => sn_zero R _ _ (fun k _ => by
    unfold m3; rw [dl_ne R (a - i) 0 (by omega)]; simp only [rm]; grind)))]
  by_cases hj : j ≤ b
  · rw [if_pos hj]
    rw [sn_single R _ _ (b - j) (by omega) (fun l _ hl => sn_zero R _ _ (fun k _ => by
      unfold m3; rw [dl_ne R (b - l) j (by omega)]; simp only [rm]; grind))]
    rw [sn_single R _ _ c (by omega) (fun k _ hk => by
      unfold m3; rw [dl_ne R (c - k) 0 (by omega)]; simp only [rm]; grind)]
    unfold m3
    simp only [Nat.sub_self, show b - (b - j) = j by omega, dl_eq, rm]; grind
  · rw [if_neg hj]
    apply sn_zero; intro l _; apply sn_zero; intro k _
    unfold m3; rw [dl_ne R (b - l) j (by omega)]; simp only [rm]; grind

theorem A3_c0 (G : FormalGroupLaw R) (a b : Nat) : A3 G a b 0 = G.F a b := by
  unfold A3 eval2In3
  simp only [powX3, powY3, m3_mul]
  rw [sn_single R _ _ a (by omega) (fun i _ hi => sn_zero R _ _ (fun j _ => by
    unfold m3; rw [dl_ne R a (i + 0) (by omega)]; simp only [rm]; grind))]
  rw [sn_single R _ _ b (by omega) (fun j _ hj => by
    unfold m3; rw [dl_ne R b (0 + j) (by omega)]; simp only [rm]; grind)]
  unfold m3
  rw [Nat.add_zero, Nat.zero_add, Nat.add_zero, dl_eq, dl_eq, dl_eq]
  simp only [rm]; grind

/-- three-variable product at Z-degree 0 and Y-degree 0 / 1 -/
theorem mul3_00 (P Q : FPS3 R) (a : Nat) :
    mulFPS3 R P Q a 0 0 = sumNat R (a + 1) (fun i => P i 0 0 * Q (a - i) 0 0) := by
  unfold mulFPS3
  apply sn_ext; intro i _
  show (0 : R.E) + ((0 : R.E) + R.mul (P i 0 0) (Q (a - i) (0 - 0) (0 - 0))) = _
  simp only [rm]; grind

theorem mul3_10 (P Q : FPS3 R) (a : Nat) :
    mulFPS3 R P Q a 1 0 = sumNat R (a + 1) (fun i => P i 0 0 * Q (a - i) 1 0 + P i 1 0 * Q (a - i) 0 0) := by
  unfold mulFPS3
  apply sn_ext; intro i _
  show (0 : R.E) + ((0 : R.E) + R.mul (P i 0 0) (Q (a - i) (1 - 0) (0 - 0))) +
    ((0 : R.E) + R.mul (P i 1 0) (Q (a - i) (1 - 1) (0 - 0))) = _
  simp only [rm]; grind

theorem Ai0 (G : FormalGroupLaw R) : ∀ i a, powFPS3 R (A3 G) i a 0 0 = dl R a i := by
  intro i
  induction i with
  | zero => intro a; show oneFPS3 R a 0 0 = _; rw [one3_eq]; unfold m3; simp only [dl_eq]; grind
  | succ i ih =>
    intro a
    show mulFPS3 R _ _ a 0 0 = _
    rw [mul3_00]
    simp only [ih, A3_c0, G.unit_right]
    by_cases ha : i ≤ a
    · rw [sn_single R _ _ i (by omega) (fun k _ hk => by rw [dl_ne R k i hk]; grind), dl_eq]
      unfold dl
      by_cases h1 : a = i + 1
      · rw [if_pos (by omega), if_pos h1, r1]; grind
      · rw [if_neg (by omega), if_neg h1, r0]; grind
    · rw [sn_zero R _ _ (fun k hk => by rw [dl_ne R k i (by omega)]; grind)]
      unfold dl; rw [if_neg (by omega)]

theorem Ai1 (G : FormalGroupLaw R) : ∀ i a, powFPS3 R (A3 G) i a 1 0 =
    if i ≤ a + 1 then ((i : Nat) : R.E) * invDiffUnit G (a + 1 - i) else 0 := by
  intro i
  induction i with
  | zero =>
    intro a
    show oneFPS3 R a 1 0 = _
    rw [one3_eq, if_pos (by omega)]; unfold m3; rw [dl_ne R 1 0 (by omega)]
    show _ = ((0 : Nat) : R.E) * _
    rw [show ((0 : Nat) : R.E) = 0 from rfl]; grind
  | succ i ih =>
    intro a
    show mulFPS3 R _ _ a 1 0 = _
    rw [mul3_10, sn_add]
    simp only [ih, Ai0, A3_c0, G.unit_right]
    have s1 : sumNat R (a + 1) (fun k => dl R k i * G.F (a - k) 1) =
        if i ≤ a then invDiffUnit G (a - i) else 0 := by
      by_cases ha : i ≤ a
      · rw [if_pos ha, sn_single R _ _ i (by omega) (fun k _ hk => by rw [dl_ne R k i hk]; grind), dl_eq]
        show 1 * G.F (a - i) 1 = G.F (a - i) 1
        grind
      · rw [if_neg ha]; apply sn_zero; intro k hk; rw [dl_ne R k i (by omega)]; grind
    have s2 : sumNat R (a + 1) (fun k => (if i ≤ k + 1 then ((i : Nat) : R.E) * invDiffUnit G (k + 1 - i) else 0) *
        (if a - k = 1 then R.one else R.zero)) =
        if 1 ≤ a ∧ i ≤ a then ((i : Nat) : R.E) * invDiffUnit G (a - i) else 0 := by
      by_cases ha : 1 ≤ a
      · rw [sn_single R _ _ (a - 1) (by omega) (fun k _ hk => by rw [if_neg (show ¬ a - k = 1 by omega), r0]; grind)]
        rw [if_pos (show a - (a - 1) = 1 by omega), r1, show a - 1 + 1 = a by omega]
        by_cases hi : i ≤ a
        · rw [if_pos hi, if_pos ⟨ha, hi⟩]; grind
        · rw [if_neg hi, if_neg (fun h => hi h.2)]; grind
      · rw [if_neg (fun h => ha h.1)]
        apply sn_zero; intro k hk; rw [if_neg (show ¬ a - k = 1 by omega), r0]; grind
    rw [s1, s2]
    by_cases hi : i ≤ a
    · rw [if_pos hi, if_pos (show i + 1 ≤ a + 1 by omega), show a + 1 - (i + 1) = a - i by omega, nc_succ]
      by_cases ha : 1 ≤ a
      · rw [if_pos ⟨ha, hi⟩]; grind
      · rw [if_neg (fun h => ha h.1)]
        have : i = 0 := by omega
        subst this
        rw [show ((0 : Nat) : R.E) = 0 from rfl]; grind
    · rw [if_neg hi, if_neg (fun h => hi h.2), if_neg (show ¬ i + 1 ≤ a + 1 by omega)]; grind

end G2s

section G3s
variable {R : CommRingS}

theorem Tr_box (G : FormalGroupLaw R) (P : FPS2 R) (a b : Nat) :
    Tr G P a b = sumNat R (b + 1) (fun j => sumNat R (a + b + 1) (fun i =>
      P i j * powFPS3 R (A3 G) i a (b - j) 0)) := by
  unfold Tr
  rw [ev3_square R P (A3 G) (varY3 R) (A3_000 G) Y3_000 a b 0 (a + b + 1) (by omega)]
  simp only [mulY]
  rw [sn_swap]
  rw [sum_prefix R (a + b + 1) (b + 1) _ (by omega) (fun j hj _ => sn_zero R _ _ (fun i _ => by
    rw [if_neg (by omega)]; grind))]
  apply sn_ext; intro j hj; apply sn_ext; intro i _
  rw [if_pos (by omega)]

theorem Tr_add (G : FormalGroupLaw R) (P Q : FPS2 R) (a b : Nat) :
    Tr G (fun a b => P a b + Q a b) a b = Tr G P a b + Tr G Q a b := by
  simp only [Tr_box]
  rw [← sn_add]; apply sn_ext; intro j _
  rw [← sn_add]; apply sn_ext; intro i _
  grind

theorem Tr_smul (G : FormalGroupLaw R) (c : R.E) (P : FPS2 R) (a b : Nat) :
    Tr G (fun a b => c * P a b) a b = c * Tr G P a b := by
  simp only [Tr_box]
  rw [← sn_mulL]; apply sn_ext; intro j _
  rw [← sn_mulL]; apply sn_ext; intro i _
  grind

theorem Tr_zero (G : FormalGroupLaw R) (a b : Nat) : Tr G (fun _ _ => 0) a b = 0 := by
  rw [Tr_box]
  apply sn_zero; intro j _; apply sn_zero; intro i _; grind

theorem Tr_sum (G : FormalGroupLaw R) (c : Nat → R.E) (Q : Nat → FPS2 R) (a b : Nat) : ∀ K,
    Tr G (fun a b => sumNat R K (fun k => c k * Q k a b)) a b = sumNat R K (fun k => c k * Tr G (Q k) a b) := by
  intro K
  induction K with
  | zero => exact Tr_zero G a b
  | succ K ih =>
    show Tr G (fun a b => sumNat R K (fun k => c k * Q k a b) + c K * Q K a b) a b = _
    rw [Tr_add, ih, Tr_smul]
    rfl

/-- order lemma for the translation operator -/
theorem Tr_ord (G : FormalGroupLaw R) (P : FPS2 R) (k : Nat) (hP : ∀ a b, b < k → P a b = 0) :
    (∀ a b, b < k → Tr G P a b = 0) ∧ (∀ a, Tr G P a k = P a k) ∧
    (∀ a, Tr G P a (k + 1) = P a (k + 1) + invDeriv G (fun a => P a k) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    rw [Tr_box]
    apply sn_zero; intro j hj; apply sn_zero; intro i _
    rw [hP i j (by omega)]; grind
  · intro a
    rw [Tr_box, sn_succ, sn_zero R k _ (fun j hj => sn_zero R _ _ (fun i _ => by rw [hP i j hj]; grind))]
    rw [Nat.sub_self]
    simp only [Ai0]
    rw [sn_single R _ _ a (by omega) (fun i _ hi => by rw [dl_ne R a i (Ne.symm hi)]; grind), dl_eq]
    grind
  · intro a
    rw [Tr_box, sn_succ, sn_succ, sn_zero R k _ (fun j hj => sn_zero R _ _ (fun i _ => by rw [hP i j hj]; grind))]
    rw [Nat.sub_self, show k + 1 - k = 1 by omega]
    simp only [Ai0, Ai1]
    rw [sn_single R (a + (k + 1) + 1) (fun i => P i (k + 1) * dl R a i) a (by omega)
      (fun i _ hi => by rw [dl_ne R a i (Ne.symm hi)]; grind), dl_eq]
    rw [sum_prefix R (a + (k + 1) + 1) (a + 1 + 1) _ (by omega) (fun i hi _ => by rw [if_neg (by omega)]; grind)]
    rw [sn_shift]
    rw [if_pos (by omega), show ((0 : Nat) : R.E) = 0 from rfl]
    show _ = _ + sumNat R (a + 1) (fun l => R.mul (invDiffUnit G l) (derivFPS R (fun a => P a k) (a - l)))
    rw [sn_rev R a (fun l => R.mul (invDiffUnit G l) (derivFPS R (fun a => P a k) (a - l)))]
    have e : ∀ t, t < a + 1 → P (t + 1) k * (if t + 1 ≤ a + 1 then ((t + 1 : Nat) : R.E) * invDiffUnit G (a + 1 - (t + 1)) else 0) =
        R.mul (invDiffUnit G (a - t)) (derivFPS R (fun a => P a k) (a - (a - t))) := by
      intro t ht
      rw [if_pos (by omega), deriv_eq, show a + 1 - (t + 1) = a - t by omega, show a - (a - t) = t by omega]
      simp only [rm]; grind
    rw [sn_ext R _ _ _ e]
    grind

def Nop (G : FormalGroupLaw R) (P : FPS2 R) : FPS2 R := fun a b => Tr G P a b + -(P a b)

def Nk (G : FormalGroupLaw R) : Nat → FPS2 R → FPS2 R
  | 0, P => P
  | k + 1, P => Nop G (Nk G k P)

theorem Nk_X (G : FormalGroupLaw R) : ∀ k, (∀ a b, b < k → Nk G k (X2 R) a b = 0) ∧
    (fun a => Nk G k (X2 R) a k) = iterDeriv G k (varT R) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun a b h => by omega, ?_⟩
    funext a
    show varX3 R a 0 0 = varT R a
    unfold varX3 varT
    by_cases h : a = 1
    · rw [if_pos ⟨h, rfl, rfl⟩, if_pos h]
    · rw [if_neg (fun e => h e.1), if_neg h]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨o1, o2, o3⟩ := Tr_ord G (Nk G k (X2 R)) k h1
    refine ⟨fun a b hb => ?_, ?_⟩
    · show Tr G _ a b + -(Nk G k (X2 R) a b) = 0
      by_cases hbk : b < k
      · rw [o1 a b hbk, h1 a b hbk]; grind
      · have : b = k := by omega
        subst this; rw [o2 a]; grind
    · funext a
      show Tr G _ a (k + 1) + -(Nk G k (X2 R) a (k + 1)) = invDeriv G (iterDeriv G k (varT R)) a
      rw [o3 a, h2]; grind

theorem Trk_bin (G : FormalGroupLaw R) (P : FPS2 R) : ∀ m a b,
    Trk G m P a b = sumNat R (m + 1) (fun k => ((bin m k : Nat) : R.E) * Nk G k P a b) := by
  intro m
  induction m with
  | zero =>
    intro a b
    show P a b = (0 : R.E) + ((1 : Nat) : R.E) * P a b
    rw [show ((1 : Nat) : R.E) = 1 from rfl]; grind
  | succ m ih =>
    intro a b
    show Tr G (Trk G m P) a b = _
    have e0 : Trk G m P = fun a b => sumNat R (m + 1) (fun k => ((bin m k : Nat) : R.E) * Nk G k P a b) := by
      funext a b; exact ih a b
    rw [e0, Tr_sum]
    have e1 : ∀ k, k < m + 1 → ((bin m k : Nat) : R.E) * Tr G (Nk G k P) a b =
        ((bin m k : Nat) : R.E) * Nk G k P a b + ((bin m k : Nat) : R.E) * Nk G (k + 1) P a b := by
      intro k _
      show _ = _ + _ * (Tr G (Nk G k P) a b + -(Nk G k P a b))
      grind
    rw [sn_ext R _ _ _ e1, sn_add]
    rw [sn_shift R (m + 1) (fun k => ((bin (m + 1) k : Nat) : R.E) * Nk G k P a b)]
    rw [sn_shift R m (fun k => ((bin m k : Nat) : R.E) * Nk G k P a b)]
    have e2 : ∀ k, k < m + 1 → ((bin (m + 1) (k + 1) : Nat) : R.E) * Nk G (k + 1) P a b =
        ((bin m (k + 1) : Nat) : R.E) * Nk G (k + 1) P a b + ((bin m k : Nat) : R.E) * Nk G (k + 1) P a b := by
      intro k hk
      rw [bin_succ_succ, nc_add]
      grind
    rw [sn_ext R _ _ _ e2, sn_add]
    have hz : ((bin m (m + 1) : Nat) : R.E) = 0 := by rw [bin_gt m (m + 1) (by omega)]; rfl
    have e3 : sumNat R (m + 1) (fun k => ((bin m (k + 1) : Nat) : R.E) * Nk G (k + 1) P a b) =
        sumNat R m (fun k => ((bin m (k + 1) : Nat) : R.E) * Nk G (k + 1) P a b) := by
      rw [sn_succ, hz]; grind
    rw [e3]
    have h0 : bin (m + 1) 0 = bin m 0 := by cases m <;> rfl
    rw [h0]
    grind

theorem Trk_p (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) (P : FPS2 R) (a b : Nat) :
    Trk G p P a b = P a b + Nk G p P a b := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
  rw [Trk_bin, hq, sn_shift, sn_succ, ← hq]
  rw [sn_zero R q _ (fun k hk => by rw [bin_prime_zero p hp hR (k + 1) (by omega) (by omega)]; grind)]
  rw [show bin p 0 = 1 by cases p <;> rfl, bin_self, show ((1 : Nat) : R.E) = 1 from rfl]
  show 1 * P a b + (0 + 1 * Nk G p P a b) = _
  grind

theorem H3 (p : Nat) (hp : NatPrime p) (hR : natCastR R p = R.zero) (G : FormalGroupLaw R) :
    hasseVerschiebung G p = hasseKM G p := by
  rw [hV_Trk, Trk_p p hp hR]
  have h2 := congrFun (Nk_X G p).2 0
  have hx : X2 R 0 p = 0 := by
    show varX3 R 0 p 0 = 0; unfold varX3; rw [if_neg (fun e => by omega)]; rfl
  rw [hx]
  show _ = iterDeriv G p (varT R) 0
  rw [← h2]
  grind

end G3s

end OMA.S_mo_236276

theorem OMA.solution : type_of% @OMA.S_mo_236276.main :=
  ⟨fun p hp R hR G => OMA.S_mo_236276.part1_of_H2H3 p hp hR G (OMA.S_mo_236276.H2 p hp hR G)
    (OMA.S_mo_236276.H3 p hp hR G), OMA.S_mo_236276.part2⟩
