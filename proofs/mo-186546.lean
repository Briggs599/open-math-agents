import OMAStatements.S_mo_186546

/-!
# Proof of mo-186546

* Box sums `∑_{|a|,|b| ≤ n}` are invariant under `a ↦ -a`, `b ↦ -b` and swapping, and, for
  summands supported in the hexagon `|a|, |b|, |a+b| ≤ n` (which contains every point of norm
  `a² + ab + b² = n`), under the reflections `b ↦ -a - b` and `a ↦ -a - b`; composing gives
  multiplication by the unit `-ω`. Powers transform by the corresponding unit powers, so the
  theta coefficients vanish unless `4 ∣ k - 1` (resp. `6 ∣ k - 1`).
* The CM conditions follow from `a² + b² ≢ 3 (mod 4)` and `a² + ab + b² ≢ 2 (mod 3)`.
* Leading coefficients: the four (resp. six) units have trivial `(k-1)`-th powers;
  `θ₄(2) = 4·(-64)^m` at weight `12m + 1` while `θ₃(2) = 0`, giving independence.
* Oldforms: evaluate at `n = d_j` by induction on `j`; support counts by periodicity.
-/

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

/-! ## Finite sums -/

theorem ns_congr : ∀ (N : Nat) (f g : Nat → Int), (∀ j, j < N → f j = g j) →
    natSum N f = natSum N g := by
  intro N
  induction N with
  | zero => intro f g _; rfl
  | succ N ih =>
    intro f g h
    show natSum N f + f N = natSum N g + g N
    rw [ih f g (fun j hj => h j (by omega)), h N (by omega)]

theorem ns_zero : ∀ N : Nat, natSum N (fun _ => 0) = 0 := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih => show natSum N (fun _ => 0) + 0 = 0; rw [ih]; rfl

theorem ns_allzero (N : Nat) (f : Nat → Int) (h : ∀ j, j < N → f j = 0) : natSum N f = 0 := by
  rw [ns_congr N f (fun _ => 0) h]; exact ns_zero N

theorem ns_add : ∀ (N : Nat) (f g : Nat → Int),
    natSum N (fun j => f j + g j) = natSum N f + natSum N g := by
  intro N
  induction N with
  | zero => intro f g; rfl
  | succ N ih =>
    intro f g
    show natSum N (fun j => f j + g j) + (f N + g N) = (natSum N f + f N) + (natSum N g + g N)
    rw [ih]; omega

theorem ns_smul : ∀ (N : Nat) (c : Int) (f : Nat → Int),
    natSum N (fun j => c * f j) = c * natSum N f := by
  intro N
  induction N with
  | zero => intro c f; show (0 : Int) = c * 0; rw [Int.mul_zero]
  | succ N ih =>
    intro c f
    show natSum N (fun j => c * f j) + c * f N = c * (natSum N f + f N)
    rw [ih, Int.mul_add]

theorem ns_neg (N : Nat) (f : Nat → Int) : natSum N (fun j => -f j) = -natSum N f := by
  have := ns_smul N (-1) f
  rw [ns_congr N (fun j => -f j) (fun j => -1 * f j) (fun j _ => by omega), this]
  omega

theorem ns_comm : ∀ (N M : Nat) (f : Nat → Nat → Int),
    natSum N (fun i => natSum M (fun j => f i j)) = natSum M (fun j => natSum N (fun i => f i j)) := by
  intro N
  induction N with
  | zero => intro M f; exact (ns_zero M).symm
  | succ N ih =>
    intro M f
    show natSum N (fun i => natSum M (fun j => f i j)) + natSum M (fun j => f N j) =
      natSum M (fun j => natSum N (fun i => f i j) + f N j)
    rw [ih, ns_add]

theorem ns_front : ∀ (N : Nat) (f : Nat → Int), natSum (N + 1) f = f 0 + natSum N (fun j => f (j + 1)) := by
  intro N
  induction N with
  | zero => intro f; show (0 : Int) + f 0 = f 0 + 0; omega
  | succ N ih =>
    intro f
    show natSum (N + 1) f + f (N + 1) = f 0 + (natSum N (fun j => f (j + 1)) + f (N + 1))
    rw [ih]; omega

theorem ns_rev : ∀ (N : Nat) (f : Nat → Int), natSum N f = natSum N (fun j => f (N - 1 - j)) := by
  intro N
  induction N with
  | zero => intro f; rfl
  | succ N ih =>
    intro f
    rw [ns_front N (fun j => f (N + 1 - 1 - j))]
    show natSum N f + f N = _
    rw [ih f, show N + 1 - 1 - 0 = N by omega]
    have : natSum N (fun j => f (N - 1 - j)) = natSum N (fun j => f (N + 1 - 1 - (j + 1))) :=
      ns_congr N _ _ (fun j hj => by rw [show N + 1 - 1 - (j + 1) = N - 1 - j by omega])
    rw [this]; omega

theorem ns_single (N : Nat) (f : Nat → Int) (j0 : Nat) (hj0 : j0 < N)
    (h : ∀ j, j < N → j ≠ j0 → f j = 0) : natSum N f = f j0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    show natSum N f + f N = f j0
    by_cases hN : j0 = N
    · subst hN
      rw [ns_allzero j0 f (fun j hj => h j (by omega) (by omega))]
      omega
    · rw [ih (by omega) (fun j hj hne => h j (by omega) hne), h N (by omega) (fun e => hN e.symm)]
      omega

/-! ## Windows of integers -/

def W (f : Int → Int) (lo : Int) (N : Nat) : Int := natSum N (fun j => f (lo + j))

theorem W_shift1 (f : Int → Int) (lo : Int) (N : Nat) :
    W f (lo + 1) N = W f lo N - f lo + f (lo + N) := by
  have h1 : W f lo (N + 1) = W f lo N + f (lo + N) := rfl
  have h2 : W f lo (N + 1) = f (lo + 0) + W f (lo + 1) N := by
    unfold W
    rw [ns_front]
    congr 1
    apply ns_congr
    intro j _
    congr 1
    omega
  rw [Int.add_zero] at h2
  omega

theorem W_shift (f : Int → Int) (lo : Int) (N : Nat) : ∀ d : Nat,
    (∀ i : Nat, i < d → f (lo + i) = 0) → (∀ i : Nat, i < d → f (lo + N + i) = 0) →
    W f (lo + d) N = W f lo N := by
  intro d
  induction d with
  | zero => intro _ _; show W f (lo + 0) N = _; rw [Int.add_zero]
  | succ d ih =>
    intro h1 h2
    have e : lo + ((d + 1 : Nat) : Int) = (lo + d) + 1 := by omega
    rw [e, W_shift1, ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)),
      h1 d (by omega), show lo + d + N = lo + N + d by omega, h2 d (by omega)]
    omega

theorem irs_eq_W (B : Nat) (g : Int → Int) : intRangeSum B g = W g (-(B : Int)) (2 * B + 1) := by
  unfold intRangeSum W
  apply ns_congr
  intro j _
  congr 1
  omega

theorem irs_refl0 (B : Nat) (h : Int → Int) : intRangeSum B h = intRangeSum B (fun x => h (-x)) := by
  unfold intRangeSum
  rw [ns_rev]
  apply ns_congr
  intro j hj
  congr 1
  omega

theorem irs_refl (B : Nat) (h : Int → Int) (c : Int)
    (hs : ∀ y : Int, (y < -(B : Int) ∨ (B : Int) < y ∨ y + c < -(B : Int) ∨ (B : Int) < y + c) → h y = 0) :
    intRangeSum B (fun x => h (-c - x)) = intRangeSum B h := by
  have e1 : intRangeSum B (fun x => h (-c - x)) = W h (-(B : Int) - c) (2 * B + 1) := by
    unfold intRangeSum W
    rw [ns_rev]
    apply ns_congr
    intro j hj
    show h (-c - (((2 * B + 1 - 1 - j : Nat) : Int) - B)) = h (-(B : Int) - c + j)
    congr 1
    omega
  rw [e1, irs_eq_W]
  by_cases hc : 0 ≤ c
  · obtain ⟨d, hd⟩ : ∃ d : Nat, c = d := ⟨c.toNat, by omega⟩
    have := W_shift h (-(B : Int) - c) (2 * B + 1) d
      (fun i hi => hs _ (by omega)) (fun i hi => hs _ (by omega))
    rw [show -(B : Int) - c + d = -(B : Int) by omega] at this
    exact this.symm
  · obtain ⟨d, hd⟩ : ∃ d : Nat, c = -(d : Int) := ⟨(-c).toNat, by omega⟩
    have := W_shift h (-(B : Int)) (2 * B + 1) d
      (fun i hi => hs _ (by omega)) (fun i hi => hs _ (by omega))
    rw [show -(B : Int) + d = -(B : Int) - c by omega] at this
    exact this

/-! ## Double sums over the box -/

def DS (B : Nat) (g : Int → Int → Int) : Int :=
  intRangeSum B (fun a => intRangeSum B (fun b => g a b))

theorem DS_congr (B : Nat) (f g : Int → Int → Int) (h : ∀ a b, f a b = g a b) : DS B f = DS B g := by
  have : f = g := funext (fun a => funext (fun b => h a b))
  rw [this]

theorem DS_swap (B : Nat) (g : Int → Int → Int) : DS B (fun a b => g b a) = DS B g := by
  unfold DS intRangeSum
  rw [ns_comm]

theorem DS_negA (B : Nat) (g : Int → Int → Int) : DS B (fun a b => g (-a) b) = DS B g := by
  unfold DS
  rw [irs_refl0 B (fun a => intRangeSum B (fun b => g a b))]

theorem DS_negB (B : Nat) (g : Int → Int → Int) : DS B (fun a b => g a (-b)) = DS B g := by
  unfold DS
  congr 1
  funext a
  rw [irs_refl0 B (fun b => g a b)]

/-- Support in the hexagon `|a|, |b|, |a + b| ≤ B`. -/
def InHex (B : Nat) (g : Int → Int → Int) : Prop :=
  ∀ a b, g a b ≠ 0 →
    -(B : Int) ≤ a ∧ a ≤ B ∧ -(B : Int) ≤ b ∧ b ≤ B ∧ -(B : Int) ≤ a + b ∧ a + b ≤ B

theorem DS_R1 (B : Nat) (g : Int → Int → Int) (hg : InHex B g) :
    DS B (fun a b => g a (-a - b)) = DS B g := by
  unfold DS
  congr 1
  funext a
  apply irs_refl B (fun b => g a b) a
  intro y hy
  apply Classical.byContradiction
  intro hne
  have := hg a y hne
  omega

theorem DS_R2 (B : Nat) (g : Int → Int → Int) (hg : InHex B g) :
    DS B (fun a b => g (-a - b) b) = DS B g := by
  rw [← DS_swap B (fun a b => g (-a - b) b), ← DS_swap B g]
  rw [DS_congr B (fun a b => g (-b - a) a) (fun a b => g (-a - b) a)
    (fun a b => by rw [show -b - a = -a - b by omega])]
  apply DS_R1 B (fun a b => g b a)
  intro a b hne
  have := hg b a hne
  omega

end OMA.mo_186546_proof

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

/-! ## Powers in `ℤ[i]` and `ℤ[ω]` -/

def sg (m : Nat) : Int := if m % 2 = 0 then 1 else -1

theorem sg_succ (m : Nat) : sg (m + 1) = -sg m := by
  unfold sg
  by_cases h : m % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]; rfl

theorem gp_succ (a b : Int) (m : Nat) :
    gaussPow a b (m + 1) = gaussMul (gaussPow a b m).1 (gaussPow a b m).2 a b := rfl

theorem ep_succ (a b : Int) (m : Nat) :
    eisPow a b (m + 1) = eisMul (eisPow a b m).1 (eisPow a b m).2 a b := rfl

theorem gp_neg (a b : Int) : ∀ m : Nat,
    gaussPow (-a) (-b) m = (sg m * (gaussPow a b m).1, sg m * (gaussPow a b m).2) := by
  intro m
  induction m with
  | zero => show ((1 : Int), (0 : Int)) = (sg 0 * 1, sg 0 * 0); rfl
  | succ m ih =>
    rw [gp_succ, gp_succ, ih, sg_succ]
    unfold gaussMul
    apply Prod.ext <;> (show _ = _; grind)

theorem ep_neg (a b : Int) : ∀ m : Nat,
    eisPow (-a) (-b) m = (sg m * (eisPow a b m).1, sg m * (eisPow a b m).2) := by
  intro m
  induction m with
  | zero => show ((1 : Int), (0 : Int)) = (sg 0 * 1, sg 0 * 0); rfl
  | succ m ih =>
    rw [ep_succ, ep_succ, ih, sg_succ]
    unfold eisMul
    apply Prod.ext <;> (show _ = _; grind)

def rot1 (p : Int × Int) : Int × Int := (-p.2, p.1)

def rotIter : Nat → Int × Int → Int × Int
  | 0, p => p
  | k + 1, p => rot1 (rotIter k p)

theorem rotIter_mul (a b : Int) : ∀ (k : Nat) (p : Int × Int),
    gaussMul (rotIter k p).1 (rotIter k p).2 a b = rotIter k (gaussMul p.1 p.2 a b) := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    show gaussMul (rot1 (rotIter k p)).1 (rot1 (rotIter k p)).2 a b =
      rot1 (rotIter k (gaussMul p.1 p.2 a b))
    rw [← ih]
    unfold rot1 gaussMul
    apply Prod.ext <;> (show _ = _; grind)

theorem gp_rot (a b : Int) : ∀ m : Nat, gaussPow (-b) a m = rotIter m (gaussPow a b m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gp_succ, gp_succ, ih, rotIter_mul (-b) a m]
    show rotIter m (gaussMul (gaussPow a b m).1 (gaussPow a b m).2 (-b) a) =
      rot1 (rotIter m (gaussMul (gaussPow a b m).1 (gaussPow a b m).2 a b))
    have hc : ∀ (k : Nat) (p : Int × Int), rotIter k (rot1 p) = rot1 (rotIter k p) := by
      intro k
      induction k with
      | zero => intro p; rfl
      | succ k ihk => intro p; show rot1 (rotIter k (rot1 p)) = rot1 (rot1 (rotIter k p)); rw [ihk]
    rw [← hc]
    congr 1
    unfold rot1 gaussMul
    apply Prod.ext <;> (show _ = _; grind)

theorem rotIter_4 : ∀ (q : Nat) (r : Nat) (p : Int × Int), rotIter (4 * q + r) p = rotIter r p := by
  intro q
  induction q with
  | zero => intro r p; rw [Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
    intro r p
    have e : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
    rw [e]
    show rot1 (rot1 (rot1 (rot1 (rotIter (4 * q + r) p)))) = _
    rw [ih]
    unfold rot1
    apply Prod.ext <;> (show _ = _; grind)

def rho1 (p : Int × Int) : Int × Int := (p.2, -p.1 - p.2)

def rhoIter : Nat → Int × Int → Int × Int
  | 0, p => p
  | k + 1, p => rho1 (rhoIter k p)

theorem rhoIter_comm : ∀ (k : Nat) (p : Int × Int), rhoIter k (rho1 p) = rho1 (rhoIter k p) := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ihk => intro p; show rho1 (rhoIter k (rho1 p)) = rho1 (rho1 (rhoIter k p)); rw [ihk]

theorem rhoIter_mul (a b : Int) : ∀ (k : Nat) (p : Int × Int),
    eisMul (rhoIter k p).1 (rhoIter k p).2 a b = rhoIter k (eisMul p.1 p.2 a b) := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
    intro p
    show eisMul (rho1 (rhoIter k p)).1 (rho1 (rhoIter k p)).2 a b =
      rho1 (rhoIter k (eisMul p.1 p.2 a b))
    rw [← ih]
    unfold rho1 eisMul
    apply Prod.ext <;> (show _ = _; grind)

theorem ep_rho (a b : Int) : ∀ m : Nat, eisPow b (-a - b) m = rhoIter m (eisPow a b m) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ep_succ, ep_succ, ih, rhoIter_mul b (-a - b) m]
    show rhoIter m (eisMul (eisPow a b m).1 (eisPow a b m).2 b (-a - b)) =
      rho1 (rhoIter m (eisMul (eisPow a b m).1 (eisPow a b m).2 a b))
    rw [← rhoIter_comm]
    congr 1
    unfold rho1 eisMul
    apply Prod.ext <;> (show _ = _; grind)

theorem rhoIter_3 : ∀ (q : Nat) (r : Nat) (p : Int × Int), rhoIter (3 * q + r) p = rhoIter r p := by
  intro q
  induction q with
  | zero => intro r p; rw [Nat.mul_zero, Nat.zero_add]
  | succ q ih =>
    intro r p
    have e : 3 * (q + 1) + r = (3 * q + r) + 3 := by omega
    rw [e]
    show rho1 (rho1 (rho1 (rhoIter (3 * q + r) p))) = _
    rw [ih]
    unfold rho1
    apply Prod.ext <;> (show _ = _; grind)

end OMA.mo_186546_proof

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

/-! ## Linearity of box sums -/

theorem irs_congr (B : Nat) (f g : Int → Int) (h : ∀ x, f x = g x) : intRangeSum B f = intRangeSum B g := by
  have : f = g := funext h
  rw [this]

theorem DS_add (B : Nat) (f g : Int → Int → Int) :
    DS B (fun a b => f a b + g a b) = DS B f + DS B g := by
  unfold DS intRangeSum
  rw [← ns_add]
  apply ns_congr
  intro j _
  exact ns_add _ _ _

theorem DS_smul (B : Nat) (c : Int) (f : Int → Int → Int) :
    DS B (fun a b => c * f a b) = c * DS B f := by
  unfold DS intRangeSum
  rw [← ns_smul]
  apply ns_congr
  intro j _
  exact ns_smul _ _ _

theorem DS_neg (B : Nat) (f : Int → Int → Int) : DS B (fun a b => -f a b) = -DS B f := by
  have := DS_smul B (-1) f
  rw [DS_congr B (fun a b => -f a b) (fun a b => -1 * f a b) (fun a b => by omega), this]
  omega

theorem DS_allzero (B : Nat) (f : Int → Int → Int) (h : ∀ a b, f a b = 0) : DS B f = 0 := by
  rw [DS_congr B f (fun _ _ => 0) h]
  unfold DS intRangeSum
  apply ns_allzero
  intro j _
  exact ns_zero _

theorem sqnn (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have : x * x = (-x) * (-x) := by grind
    rw [this]; exact Int.mul_nonneg (by omega) (by omega)

theorem bound1 (a b n : Int) (hn : 1 ≤ n) (h : a * a + a * b + b * b = n) : -n ≤ b ∧ b ≤ n := by
  have h1 : 4 * n = (2 * a + b) * (2 * a + b) + 3 * (b * b) := by grind
  have h2 := sqnn (2 * a + b)
  have h3 := sqnn n
  have e : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by grind
  apply Classical.byContradiction
  intro hc
  have h4 : (n + 1) * (n + 1) ≤ b * b := by
    by_cases hb : 0 ≤ b
    · exact Int.mul_self_le_mul_self (by omega) (by omega)
    · have : b * b = (-b) * (-b) := by grind
      rw [this]; exact Int.mul_self_le_mul_self (by omega) (by omega)
  omega

theorem hexBound (a b : Int) (n : Nat) (hn : n ≠ 0) (h : a * a + a * b + b * b = (n : Int)) :
    -(n : Int) ≤ a ∧ a ≤ n ∧ -(n : Int) ≤ b ∧ b ≤ n ∧ -(n : Int) ≤ a + b ∧ a + b ≤ n := by
  have hb := bound1 a b n (by omega) h
  have ha := bound1 b a n (by omega) (by grind)
  have hc := bound1 b (-a - b) n (by omega) (by grind)
  omega

/-! ## Vanishing by unit symmetries -/

theorem theta4_zero_of (k n : Nat) (hk : (k - 1) % 4 ≠ 0) : theta4 k n = 0 := by
  unfold theta4
  by_cases hn : n = 0
  · rw [if_pos hn]
  rw [if_neg hn]
  let m := k - 1
  let G : Int → Int → Int := fun a b => if a * a + b * b = (n : Int) then (gaussPow a b m).1 else 0
  show DS n G = 0
  by_cases hodd : m % 2 = 1
  · have e : DS n G = DS n (fun a b => G (-a) (-b)) := by
      rw [DS_negA n (fun a b => G a (-b)), DS_negB]
    have e2 : DS n (fun a b => G (-a) (-b)) = DS n (fun a b => -G a b) := by
      apply DS_congr
      intro a b
      show (if (-a) * (-a) + (-b) * (-b) = (n : Int) then (gaussPow (-a) (-b) m).1 else 0) =
        -(if a * a + b * b = (n : Int) then (gaussPow a b m).1 else 0)
      rw [show (-a) * (-a) + (-b) * (-b) = a * a + b * b by grind, gp_neg]
      have hs : sg m = -1 := by unfold sg; rw [if_neg (by omega)]
      split
      · show sg m * _ = _; rw [hs]; omega
      · rfl
    rw [e2, DS_neg] at e
    omega
  · have hm2 : m % 4 = 2 := by omega
    have e : DS n G = DS n (fun a b => G (-b) a) := by
      rw [DS_swap n (fun a b => G (-a) b), DS_negA]
    have e2 : DS n (fun a b => G (-b) a) = DS n (fun a b => -G a b) := by
      apply DS_congr
      intro a b
      show (if (-b) * (-b) + a * a = (n : Int) then (gaussPow (-b) a m).1 else 0) =
        -(if a * a + b * b = (n : Int) then (gaussPow a b m).1 else 0)
      rw [show (-b) * (-b) + a * a = a * a + b * b by grind, gp_rot]
      have key : ∀ p, rotIter m p = rotIter 2 p := by
        intro p
        have := rotIter_4 (m / 4) 2 p
        rw [show 4 * (m / 4) + 2 = m by omega] at this
        exact this
      rw [key]
      split
      · rfl
      · rfl
    rw [e2, DS_neg] at e
    omega

theorem theta3_zero_of (k n : Nat) (hk : (k - 1) % 6 ≠ 0) : theta3 k n = 0 := by
  unfold theta3
  by_cases hn : n = 0
  · rw [if_pos hn]
  rw [if_neg hn]
  let m := k - 1
  let N3 : Int → Int → Int := fun a b => a * a + a * b + b * b
  let G : Int → Int → Int := fun a b =>
    if N3 a b = (n : Int) then 2 * (eisPow a b m).1 + (eisPow a b m).2 else 0
  show DS n G = 0
  by_cases hodd : m % 2 = 1
  · have e : DS n G = DS n (fun a b => G (-a) (-b)) := by
      rw [DS_negA n (fun a b => G a (-b)), DS_negB]
    have e2 : DS n (fun a b => G (-a) (-b)) = DS n (fun a b => -G a b) := by
      apply DS_congr
      intro a b
      show (if N3 (-a) (-b) = (n : Int) then 2 * (eisPow (-a) (-b) m).1 + (eisPow (-a) (-b) m).2
        else 0) = -(if N3 a b = (n : Int) then 2 * (eisPow a b m).1 + (eisPow a b m).2 else 0)
      rw [show N3 (-a) (-b) = N3 a b by show _ = _; grind, ep_neg]
      have hs : sg m = -1 := by unfold sg; rw [if_neg (by omega)]
      split
      · show 2 * (sg m * _) + sg m * _ = _; rw [hs]; omega
      · rfl
    rw [e2, DS_neg] at e
    omega
  · let G1 : Int → Int → Int := fun a b => if N3 a b = (n : Int) then (eisPow a b m).1 else 0
    let G2 : Int → Int → Int := fun a b => if N3 a b = (n : Int) then (eisPow a b m).2 else 0
    have hG : DS n G = 2 * DS n G1 + DS n G2 := by
      rw [← DS_smul, ← DS_add]
      apply DS_congr
      intro a b
      show (if N3 a b = (n : Int) then 2 * (eisPow a b m).1 + (eisPow a b m).2 else 0) =
        2 * (if N3 a b = (n : Int) then (eisPow a b m).1 else 0) +
          (if N3 a b = (n : Int) then (eisPow a b m).2 else 0)
      split <;> omega
    have hexG : ∀ (g : Int → Int → Int), (∀ a b, g a b ≠ 0 → N3 a b = (n : Int)) → InHex n g := by
      intro g hg a b hne
      exact hexBound a b n hn (hg a b hne)
    have rot : ∀ (g : Int → Int → Int), InHex n g → DS n (fun a b => g b (-a - b)) = DS n g := by
      intro g hg
      have h1 : InHex n (fun a b => g (-a - b) b) := by
        intro a b hne
        have := hg _ _ hne
        omega
      have := DS_R1 n (fun a b => g (-a - b) b) h1
      rw [DS_R2 n g hg] at this
      rw [← this]
      apply DS_congr
      intro a b
      show g b (-a - b) = g (-a - (-a - b)) (-a - b)
      rw [show -a - (-a - b) = b by omega]
    have hN : ∀ a b, N3 b (-a - b) = N3 a b := by intro a b; show _ = _; grind
    have h1 := rot G1 (hexG G1 (fun a b hne => by
      apply Classical.byContradiction; intro hh; exact hne (if_neg hh)))
    have h2 := rot G2 (hexG G2 (fun a b hne => by
      apply Classical.byContradiction; intro hh; exact hne (if_neg hh)))
    have hm3 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have key : ∀ p, rhoIter m p = rhoIter (m % 3) p := by
      intro p
      have := rhoIter_3 (m / 3) (m % 3) p
      rw [show 3 * (m / 3) + m % 3 = m by omega] at this
      exact this
    rcases hm3 with hr | hr
    · have e1 : DS n (fun a b => G1 b (-a - b)) = DS n G2 := by
        apply DS_congr; intro a b
        show (if N3 b (-a - b) = (n : Int) then (eisPow b (-a - b) m).1 else 0) = _
        rw [hN, ep_rho, key, hr]
        rfl
      have e2 : DS n (fun a b => G2 b (-a - b)) = DS n (fun a b => -G1 a b + -G2 a b) := by
        apply DS_congr; intro a b
        show (if N3 b (-a - b) = (n : Int) then (eisPow b (-a - b) m).2 else 0) = _
        rw [hN, ep_rho, key, hr]
        show _ = -(if N3 a b = (n : Int) then (eisPow a b m).1 else 0) +
          -(if N3 a b = (n : Int) then (eisPow a b m).2 else 0)
        split
        · show -(eisPow a b m).1 - (eisPow a b m).2 = _; omega
        · rfl
      rw [DS_add, DS_neg, DS_neg] at e2
      rw [e1] at h1
      omega
    · have e1 : DS n (fun a b => G1 b (-a - b)) = DS n (fun a b => -G1 a b + -G2 a b) := by
        apply DS_congr; intro a b
        show (if N3 b (-a - b) = (n : Int) then (eisPow b (-a - b) m).1 else 0) = _
        rw [hN, ep_rho, key, hr]
        show _ = -(if N3 a b = (n : Int) then (eisPow a b m).1 else 0) +
          -(if N3 a b = (n : Int) then (eisPow a b m).2 else 0)
        split
        · show -(eisPow a b m).1 - (eisPow a b m).2 = _; omega
        · rfl
      have e2 : DS n (fun a b => G2 b (-a - b)) = DS n G1 := by
        apply DS_congr; intro a b
        show (if N3 b (-a - b) = (n : Int) then (eisPow b (-a - b) m).2 else 0) =
          (if N3 a b = (n : Int) then (eisPow a b m).1 else 0)
        rw [hN, ep_rho, key, hr]
        split
        · show -(eisPow a b m).2 - (-(eisPow a b m).1 - (eisPow a b m).2) = _
          omega
        · rfl
      rw [DS_add, DS_neg, DS_neg] at e1
      rw [e2] at h2
      omega

end OMA.mo_186546_proof

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

theorem DS1 (g : Int → Int → Int) : DS 1 g = (((0 + ((((0 + g (-1) (-1)) + g (-1) (0)) + g (-1) (1)))) + ((((0 + g (0) (-1)) + g (0) (0)) + g (0) (1)))) + ((((0 + g (1) (-1)) + g (1) (0)) + g (1) (1)))) := rfl

theorem DS2 (g : Int → Int → Int) : DS 2 g = (((((0 + ((((((0 + g (-2) (-2)) + g (-2) (-1)) + g (-2) (0)) + g (-2) (1)) + g (-2) (2)))) + ((((((0 + g (-1) (-2)) + g (-1) (-1)) + g (-1) (0)) + g (-1) (1)) + g (-1) (2)))) + ((((((0 + g (0) (-2)) + g (0) (-1)) + g (0) (0)) + g (0) (1)) + g (0) (2)))) + ((((((0 + g (1) (-2)) + g (1) (-1)) + g (1) (0)) + g (1) (1)) + g (1) (2)))) + ((((((0 + g (2) (-2)) + g (2) (-1)) + g (2) (0)) + g (2) (1)) + g (2) (2)))) := rfl

/-! ## Characters -/

def g4 (r : Nat) : Int :=
  match r with
  | 1 => 1
  | 3 => -1
  | _ => 0

def g3 (r : Nat) : Int :=
  match r with
  | 1 => 1
  | 2 => -1
  | _ => 0

theorem chi4_eq (n : Nat) : chi4 n = g4 (n % 4) := rfl
theorem chi3_eq (n : Nat) : chi3 n = g3 (n % 3) := rfl

def Q4 : QuadChar where
  val := chi4
  val_one := rfl
  val_mul m n := by
    rw [chi4_eq, chi4_eq, chi4_eq, Nat.mul_mod]
    have key : ∀ r, r < 4 → ∀ s, s < 4 → g4 (r * s % 4) = g4 r * g4 s := by decide
    exact key _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  val_range n := by
    rw [chi4_eq]
    have key : ∀ r, r < 4 → (g4 r = -1 ∨ g4 r = 0 ∨ g4 r = 1) := by decide
    exact key _ (Nat.mod_lt _ (by decide))

def Q3 : QuadChar where
  val := chi3
  val_one := rfl
  val_mul m n := by
    rw [chi3_eq, chi3_eq, chi3_eq, Nat.mul_mod]
    have key : ∀ r, r < 3 → ∀ s, s < 3 → g3 (r * s % 3) = g3 r * g3 s := by decide
    exact key _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))
  val_range n := by
    rw [chi3_eq]
    have key : ∀ r, r < 3 → (g3 r = -1 ∨ g3 r = 0 ∨ g3 r = 1) := by decide
    exact key _ (Nat.mod_lt _ (by decide))

theorem chi4_neg (n : Nat) (h : chi4 n = -1) : n % 4 = 3 := by
  rw [chi4_eq] at h
  have key : ∀ r, r < 4 → g4 r = -1 → r = 3 := by decide
  exact key _ (Nat.mod_lt _ (by decide)) h

theorem chi3_neg (n : Nat) (h : chi3 n = -1) : n % 3 = 2 := by
  rw [chi3_eq] at h
  have key : ∀ r, r < 3 → g3 r = -1 → r = 2 := by decide
  exact key _ (Nat.mod_lt _ (by decide)) h

/-! ## Congruence obstructions -/

theorem sq4 (a b : Int) : (a * a + b * b) % 4 ≠ 3 := by
  have ha : a % 4 + 4 * (a / 4) = a := by omega
  have hb : b % 4 + 4 * (b / 4) = b := by omega
  have ra : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have rb : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  generalize a % 4 = r at *
  generalize a / 4 = q at *
  generalize b % 4 = s at *
  generalize b / 4 = p at *
  subst ha hb
  have e : (r + 4 * q) * (r + 4 * q) + (s + 4 * p) * (s + 4 * p) =
      r * r + s * s + 4 * (4 * (q * q) + 2 * (q * r) + 4 * (p * p) + 2 * (p * s)) := by grind
  rw [e]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;> omega

theorem sq3 (a b : Int) : (a * a + a * b + b * b) % 3 ≠ 2 := by
  have ha : a % 3 + 3 * (a / 3) = a := by omega
  have hb : b % 3 + 3 * (b / 3) = b := by omega
  have ra : 0 ≤ a % 3 ∧ a % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have rb : 0 ≤ b % 3 ∧ b % 3 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  generalize a % 3 = r at *
  generalize a / 3 = q at *
  generalize b % 3 = s at *
  generalize b / 3 = p at *
  subst ha hb
  have e : (r + 3 * q) * (r + 3 * q) + (r + 3 * q) * (s + 3 * p) + (s + 3 * p) * (s + 3 * p) =
      r * r + r * s + s * s + 3 * (3 * (q * q) + 2 * (q * r) + 3 * (q * p) + q * s + p * r +
        3 * (p * p) + 2 * (p * s)) := by grind
  rw [e]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega

theorem theta4_cm (k : Nat) : HasCMBy chi4 (theta4 k) := by
  refine ⟨rfl, ?_⟩
  intro n hn
  have h4 := chi4_neg n hn
  unfold theta4
  rw [if_neg (by omega)]
  show DS n _ = 0
  apply DS_allzero
  intro a b
  rw [if_neg]
  intro h
  have := sq4 a b
  omega

theorem theta3_cm (k : Nat) : HasCMBy chi3 (theta3 k) := by
  refine ⟨rfl, ?_⟩
  intro n hn
  have h3 := chi3_neg n hn
  unfold theta3
  rw [if_neg (by omega)]
  show DS n _ = 0
  apply DS_allzero
  intro a b
  rw [if_neg]
  intro h
  have := sq3 a b
  omega

/-! ## Values of powers at units -/

theorem gp_mul (a b : Int) (p : Nat) : ∀ q : Nat,
    gaussPow a b (p + q) =
      gaussMul (gaussPow a b p).1 (gaussPow a b p).2 (gaussPow a b q).1 (gaussPow a b q).2 := by
  intro q
  induction q with
  | zero =>
    show gaussPow a b p = gaussMul _ _ 1 0
    unfold gaussMul
    apply Prod.ext <;> (show _ = _; grind)
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega, gp_succ, gp_succ, ih]
    unfold gaussMul
    apply Prod.ext <;> (show _ = _; grind)

theorem ep_mul (a b : Int) (p : Nat) : ∀ q : Nat,
    eisPow a b (p + q) =
      eisMul (eisPow a b p).1 (eisPow a b p).2 (eisPow a b q).1 (eisPow a b q).2 := by
  intro q
  induction q with
  | zero =>
    show eisPow a b p = eisMul _ _ 1 0
    unfold eisMul
    apply Prod.ext <;> (show _ = _; grind)
  | succ q ih =>
    rw [show p + (q + 1) = (p + q) + 1 by omega, ep_succ, ep_succ, ih]
    unfold eisMul
    apply Prod.ext <;> (show _ = _; grind)

theorem gp10 : ∀ j : Nat, gaussPow 1 0 j = (1, 0) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [gp_succ, ih]; rfl

theorem ep10 : ∀ j : Nat, eisPow 1 0 j = (1, 0) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [ep_succ, ih]; rfl

theorem sg_even (j : Nat) (h : j % 2 = 0) : sg j = 1 := by unfold sg; rw [if_pos h]

theorem gp_unit (m : Nat) :
    gaussPow 1 0 (4 * m) = (1, 0) ∧ gaussPow (-1) 0 (4 * m) = (1, 0) ∧
    gaussPow 0 1 (4 * m) = (1, 0) ∧ gaussPow 0 (-1) (4 * m) = (1, 0) := by
  have h1 := gp10 (4 * m)
  have hs : sg (4 * m) = 1 := sg_even _ (by omega)
  have h2 : gaussPow (-1) 0 (4 * m) = (1, 0) := by
    have := gp_neg 1 0 (4 * m)
    rw [show (-0 : Int) = 0 by decide, h1, hs] at this
    exact this
  have h3 : gaussPow 0 1 (4 * m) = (1, 0) := by
    have := gp_rot 1 0 (4 * m)
    rw [show (-0 : Int) = 0 by decide, h1] at this
    rw [this, show 4 * m = 4 * m + 0 by omega, rotIter_4]
    rfl
  have h4 : gaussPow 0 (-1) (4 * m) = (1, 0) := by
    have := gp_neg 0 1 (4 * m)
    rw [show (-0 : Int) = 0 by decide, h3, hs] at this
    exact this
  exact ⟨h1, h2, h3, h4⟩

theorem ep_unit (m : Nat) :
    eisPow 1 0 (6 * m) = (1, 0) ∧ eisPow (-1) 0 (6 * m) = (1, 0) ∧
    eisPow 0 1 (6 * m) = (1, 0) ∧ eisPow 0 (-1) (6 * m) = (1, 0) ∧
    eisPow 1 (-1) (6 * m) = (1, 0) ∧ eisPow (-1) 1 (6 * m) = (1, 0) := by
  have h1 := ep10 (6 * m)
  have hs : sg (6 * m) = 1 := sg_even _ (by omega)
  have hr : ∀ p, rhoIter (6 * m) p = p := by
    intro p
    have := rhoIter_3 (2 * m) 0 p
    rw [show 3 * (2 * m) + 0 = 6 * m by omega] at this
    rw [this]; rfl
  have h2 : eisPow (-1) 0 (6 * m) = (1, 0) := by
    have := ep_neg 1 0 (6 * m)
    rw [show (-0 : Int) = 0 by decide, h1, hs] at this
    exact this
  have h3 : eisPow 0 1 (6 * m) = (1, 0) := by
    have := ep_rho (-1) 0 (6 * m)
    rw [show (-(-1 : Int) - 0) = 1 by decide, h2, hr] at this
    exact this
  have h4 : eisPow 0 (-1) (6 * m) = (1, 0) := by
    have := ep_neg 0 1 (6 * m)
    rw [show (-0 : Int) = 0 by decide, h3, hs] at this
    exact this
  have h5 : eisPow 1 (-1) (6 * m) = (1, 0) := by
    have := ep_rho 0 1 (6 * m)
    rw [show (-(0 : Int) - 1) = -1 by decide, h3, hr] at this
    exact this
  have h6 : eisPow (-1) 1 (6 * m) = (1, 0) := by
    have := ep_neg 1 (-1) (6 * m)
    rw [show (-(-1 : Int)) = 1 by decide, h5, hs] at this
    exact this
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem theta4_one (m : Nat) : theta4 (4 * m + 1) 1 = 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := gp_unit m
  unfold theta4
  rw [if_neg (by decide)]
  show DS 1 (fun a b => if a * a + b * b = ((1 : Nat) : Int) then (gaussPow a b (4 * m + 1 - 1)).1
    else 0) = 4
  rw [DS1, show 4 * m + 1 - 1 = 4 * m by omega]
  simp only [h1, h2, h3, h4]
  simp

theorem theta3_one (m : Nat) : theta3 (6 * m + 1) 1 = 12 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ep_unit m
  unfold theta3
  rw [if_neg (by decide)]
  show DS 1 (fun a b => if a * a + a * b + b * b = ((1 : Nat) : Int) then
    2 * (eisPow a b (6 * m + 1 - 1)).1 + (eisPow a b (6 * m + 1 - 1)).2 else 0) = 12
  rw [DS1, show 6 * m + 1 - 1 = 6 * m by omega]
  simp only [h1, h2, h3, h4, h5, h6]
  simp

end OMA.mo_186546_proof

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

theorem gp11 : ∀ m : Nat, gaussPow 1 1 (12 * m) = ((-64) ^ m, 0) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 12 * (m + 1) = 12 * m + 12 by omega, gp_mul, ih]
    have e : gaussPow 1 1 12 = (-64, 0) := by decide
    rw [e]
    unfold gaussMul
    apply Prod.ext
    · show (-64) ^ m * (-64) - 0 * 0 = (-64) ^ (m + 1)
      rw [Int.pow_succ]; omega
    · show (-64) ^ m * 0 + 0 * (-64) = 0
      omega

theorem theta4_two (m : Nat) : theta4 (12 * m + 1) 2 = 4 * (-64) ^ m := by
  have hX := gp11 m
  have hs : sg (12 * m) = 1 := sg_even _ (by omega)
  have h2 : gaussPow (-1) (-1) (12 * m) = ((-64) ^ m, 0) := by
    rw [gp_neg, hX, hs]; apply Prod.ext <;> (show _ = _; omega)
  have h3 : gaussPow (-1) 1 (12 * m) = ((-64) ^ m, 0) := by
    rw [gp_rot 1 1, hX, show 12 * m = 4 * (3 * m) + 0 by omega, rotIter_4]
    rfl
  have h4 : gaussPow 1 (-1) (12 * m) = ((-64) ^ m, 0) := by
    have := gp_neg (-1) 1 (12 * m)
    rw [show (-(-1 : Int)) = 1 by decide, h3, hs] at this
    rw [this]; apply Prod.ext <;> (show _ = _; omega)
  unfold theta4
  rw [if_neg (by decide)]
  show DS 2 (fun a b => if a * a + b * b = ((2 : Nat) : Int) then (gaussPow a b (12 * m + 1 - 1)).1
    else 0) = _
  rw [DS2, show 12 * m + 1 - 1 = 12 * m by omega]
  simp only [hX, h2, h3, h4]
  simp
  omega

theorem theta3_two (k : Nat) : theta3 k 2 = 0 := (theta3_cm k).2 2 rfl

theorem part_indep : ∀ (m : Nat) (c₁ c₂ : Int),
      (∀ n : Nat, c₁ * theta4 (12 * m + 1) n + c₂ * theta3 (12 * m + 1) n = 0) →
      c₁ = 0 ∧ c₂ = 0 := by
  intro m c₁ c₂ h
  have e1 := h 1
  have e2 := h 2
  rw [show 12 * m + 1 = 4 * (3 * m) + 1 by omega, theta4_one] at e1
  rw [show 4 * (3 * m) + 1 = 6 * (2 * m) + 1 by omega, theta3_one] at e1
  rw [theta4_two, theta3_two] at e2
  have hX : ((-64 : Int)) ^ m ≠ 0 := Int.pow_ne_zero (by decide)
  have hc1 : c₁ = 0 := by
    have : c₁ * (4 * (-64) ^ m) = 0 := by omega
    rcases Int.mul_eq_zero.mp this with h' | h'
    · exact h'
    · exfalso; apply hX; omega
  subst hc1
  constructor
  · rfl
  · omega

theorem part_old_cm : ∀ (χ : QuadChar) (d : Nat) (f : QSeries),
      0 < d → χ.val d = 1 → HasCMBy χ.val f → HasCMBy χ.val (oldformShift d f) := by
  intro χ d f _ hχd ⟨h0, hf⟩
  refine ⟨?_, ?_⟩
  · show (if d ∣ 0 then f (0 / d) else 0) = 0
    rw [if_pos (Nat.dvd_zero d), Nat.zero_div]
    exact h0
  · intro n hn
    show (if d ∣ n then f (n / d) else 0) = 0
    split
    · next hdn =>
      apply hf
      have := χ.val_mul d (n / d)
      rw [Nat.mul_div_cancel' hdn, hχd, Int.one_mul] at this
      rw [← this]
      exact hn
    · rfl

theorem part_old_indep : ∀ (r : Nat) (d : Fin r → Nat) (f : QSeries),
      (∀ i : Fin r, 0 < d i) →
      (∀ i j : Fin r, i.val < j.val → d i < d j) →
      f 0 = 0 → f 1 ≠ 0 →
      ∀ c : Fin r → Int,
        (∀ n : Nat, linComb r c (fun i => oldformShift (d i) f) n = 0) →
        ∀ i : Fin r, c i = 0 := by
  intro r d f hd hinc _ h1 c hc
  have main : ∀ N, ∀ j (hj : j < r), j < N → c ⟨j, hj⟩ = 0 := by
    intro N
    induction N with
    | zero => intro j hj h; omega
    | succ N ih =>
      intro j hj hjN
      have e := hc (d ⟨j, hj⟩)
      unfold linComb at e
      rw [ns_single r _ j hj (fun i hi hne => by
        rw [dif_pos hi]
        by_cases hij : i < j
        · rw [ih i hi (by omega), Int.zero_mul]
        · have hlt : d ⟨j, hj⟩ < d ⟨i, hi⟩ := hinc ⟨j, hj⟩ ⟨i, hi⟩ (by show j < i; omega)
          show c ⟨i, hi⟩ * (if d ⟨i, hi⟩ ∣ d ⟨j, hj⟩ then f (d ⟨j, hj⟩ / d ⟨i, hi⟩) else 0) = 0
          rw [if_neg (fun hdv => by
            have := Nat.le_of_dvd (hd ⟨j, hj⟩) hdv
            omega), Int.mul_zero])] at e
      rw [dif_pos hj] at e
      have e' : c ⟨j, hj⟩ * (if d ⟨j, hj⟩ ∣ d ⟨j, hj⟩ then f (d ⟨j, hj⟩ / d ⟨j, hj⟩) else 0) = 0 := e
      rw [if_pos (Nat.dvd_refl _), Nat.div_self (hd ⟨j, hj⟩)] at e'
      rcases Int.mul_eq_zero.mp e' with h' | h'
      · exact h'
      · exact absurd h' h1
  intro i
  exact main (i.val + 1) i.val i.isLt (by omega)

theorem ind4 (n : Nat) : (if supp4 n then 1 else 0 : Nat) = if n % 4 = 3 then 0 else 1 := by
  have h := Nat.mod_lt n (show 0 < 4 by decide)
  show (if decide (g4 (n % 4) ≠ -1) then 1 else 0 : Nat) = _
  generalize n % 4 = r at *
  revert r
  decide

theorem ind3 (n : Nat) : (if supp3 n then 1 else 0 : Nat) = if n % 3 = 2 then 0 else 1 := by
  have h := Nat.mod_lt n (show 0 < 3 by decide)
  show (if decide (g3 (n % 3) ≠ -1) then 1 else 0 : Nat) = _
  generalize n % 3 = r at *
  revert r
  decide

theorem indB (n : Nat) :
    (if suppBoth n then 1 else 0 : Nat) = if n % 4 = 3 ∨ n % 3 = 2 then 0 else 1 := by
  have h4 := Nat.mod_lt n (show 0 < 4 by decide)
  have h3 := Nat.mod_lt n (show 0 < 3 by decide)
  show (if (decide (g4 (n % 4) ≠ -1) && decide (g3 (n % 3) ≠ -1)) then 1 else 0 : Nat) = _
  generalize n % 4 = r at *
  generalize n % 3 = s at *
  revert r s
  decide

theorem cp_step (P : Nat → Bool) (n : Nat) :
    countPred (n + 1) P = countPred n P + (if P (n + 1) then 1 else 0) := rfl

theorem part_count : ∀ t : Nat,
      countPred (4 * t) supp4 = 3 * t ∧
      countPred (3 * t) supp3 = 2 * t ∧
      countPred (12 * t) suppBoth = 6 * t := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [show 4 * (t + 1) = 4 * t + 3 + 1 by omega]
      rw [cp_step, cp_step, cp_step, cp_step, i1]
      simp only [ind4]
      repeat' (split <;> try omega)
    · rw [show 3 * (t + 1) = 3 * t + 2 + 1 by omega]
      rw [cp_step, cp_step, cp_step, i2]
      simp only [ind3]
      repeat' (split <;> try omega)
    · rw [show 12 * (t + 1) = 12 * t + 11 + 1 by omega]
      rw [cp_step, cp_step, cp_step, cp_step, cp_step, cp_step, cp_step, cp_step, cp_step,
        cp_step, cp_step, cp_step, i3]
      simp only [indB]
      repeat' (split <;> try omega)

end OMA.mo_186546_proof

namespace OMA.mo_186546_proof

open OMA.S_mo_186546

theorem part_cm_iff : ∀ (χ : QuadChar) (f : QSeries),
      HasCMBy χ.val f ↔ (f 0 = 0 ∧ ∀ n : Nat, χ.val n ≠ 0 → twistOp χ.val f n = f n) := by
  intro χ f
  constructor
  · intro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    show χ.val n * f n = f n
    rcases χ.val_range n with e | e | e
    · rw [h n e, Int.mul_zero]
    · exact absurd e hn
    · rw [e, Int.one_mul]
  · intro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    have := h n (by rw [hn]; decide)
    have e : χ.val n * f n = f n := this
    rw [hn] at e
    omega

theorem part_cm_lin : ∀ (χ : QuadChar) (f g : QSeries) (c₁ c₂ : Int),
      HasCMBy χ.val f → HasCMBy χ.val g →
      HasCMBy χ.val (fun n => c₁ * f n + c₂ * g n) := by
  intro χ f g c₁ c₂ ⟨hf0, hf⟩ ⟨hg0, hg⟩
  refine ⟨?_, fun n hn => ?_⟩
  · show c₁ * f 0 + c₂ * g 0 = 0
    rw [hf0, hg0, Int.mul_zero, Int.mul_zero]; rfl
  · show c₁ * f n + c₂ * g n = 0
    rw [hf n hn, hg n hn, Int.mul_zero, Int.mul_zero]; rfl

end OMA.mo_186546_proof

theorem OMA.solution : type_of% @OMA.S_mo_186546.main :=
  ⟨⟨OMA.mo_186546_proof.Q4, rfl⟩, ⟨OMA.mo_186546_proof.Q3, rfl⟩,
    OMA.mo_186546_proof.part_cm_iff, OMA.mo_186546_proof.part_cm_lin,
    fun k => ⟨OMA.mo_186546_proof.theta4_cm k, OMA.mo_186546_proof.theta3_cm k⟩,
    OMA.mo_186546_proof.theta4_zero_of, OMA.mo_186546_proof.theta3_zero_of,
    fun m => ⟨OMA.mo_186546_proof.theta4_one m, OMA.mo_186546_proof.theta3_one m⟩,
    OMA.mo_186546_proof.part_indep, OMA.mo_186546_proof.part_old_cm,
    OMA.mo_186546_proof.part_old_indep, OMA.mo_186546_proof.part_count⟩

