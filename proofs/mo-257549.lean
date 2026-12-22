import OMAStatements.S_mo_257549

namespace OMA.S_mo_257549.D216
open OMA.S_mo_257549

section ringW
variable (B : WittBase)

theorem w_add_zero (a : B.W) : B.add a B.zero = a := by rw [B.add_comm, B.zero_add]
theorem w_mul_one (a : B.W) : B.mul a B.one = a := by rw [B.mul_comm, B.one_mul]
theorem w_right_distrib (a b c : B.W) : B.mul (B.add a b) c = B.add (B.mul a c) (B.mul b c) := by
  rw [B.mul_comm, B.left_distrib, B.mul_comm c a, B.mul_comm c b]
theorem w_mul_zero (a : B.W) : B.mul a B.zero = B.zero := by
  have h1 : B.add (B.mul a B.zero) (B.mul a B.zero) = B.mul a B.zero := by
    rw [← B.left_distrib, B.zero_add]
  have h2 := congrArg (B.add (B.neg (B.mul a B.zero))) h1
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2
theorem w_zero_mul (a : B.W) : B.mul B.zero a = B.zero := by rw [B.mul_comm, w_mul_zero]
theorem w_neg_unique {a b : B.W} (h : B.add a b = B.zero) : B.neg a = b := by
  have := congrArg (B.add (B.neg a)) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add, w_add_zero] at this
  exact this.symm
theorem w_neg_neg (a : B.W) : B.neg (B.neg a) = a := by
  apply w_neg_unique; exact B.add_left_neg a
theorem w_neg_mul (a b : B.W) : B.mul (B.neg a) b = B.neg (B.mul a b) := by
  apply Eq.symm; apply w_neg_unique
  rw [← w_right_distrib, B.add_comm, B.add_left_neg, w_zero_mul]
theorem w_neg_zero : B.neg B.zero = B.zero := by
  apply w_neg_unique; exact B.zero_add B.zero

def wnat : Nat → B.W
  | 0 => B.zero
  | n + 1 => B.add (wnat n) B.one

def wint : Int → B.W
  | Int.ofNat n => wnat B n
  | Int.negSucc n => B.neg (wnat B (n + 1))

def wpow (a : B.W) : Nat → B.W
  | 0 => wnat B 1
  | n + 1 => B.mul (wpow a n) a

instance instAddW : Add B.W := ⟨B.add⟩
instance instMulW : Mul B.W := ⟨B.mul⟩
instance instNegW : Neg B.W := ⟨B.neg⟩
instance instSubW : Sub B.W := ⟨fun a b => B.add a (B.neg b)⟩
instance instNatCastW : NatCast B.W := ⟨wnat B⟩
instance instIntCastW : IntCast B.W := ⟨wint B⟩
instance instOfNatW (n : Nat) : OfNat B.W n := ⟨wnat B n⟩
instance instNSmulW : SMul Nat B.W := ⟨fun n a => B.mul (wnat B n) a⟩
instance instZSmulW : SMul Int B.W := ⟨fun i a => B.mul (wint B i) a⟩
instance instPowW : HPow B.W Nat B.W := ⟨wpow B⟩

theorem wint_neg (i : Int) : wint B (-i) = B.neg (wint B i) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => show wint B 0 = B.neg B.zero; rw [w_neg_zero]; rfl
    | succ n => rfl
  | negSucc n => show wnat B (n + 1) = B.neg (B.neg (wnat B (n + 1))); rw [w_neg_neg]

instance instCommRingW : Lean.Grind.CommRing B.W where
  add_zero := fun a => w_add_zero B a
  add_comm := B.add_comm
  add_assoc := B.add_assoc
  mul_assoc := B.mul_assoc
  mul_one := fun a => by
    show B.mul a (B.add B.zero B.one) = a
    rw [B.zero_add, w_mul_one]
  one_mul := fun a => by
    show B.mul (B.add B.zero B.one) a = a
    rw [B.zero_add, B.one_mul]
  left_distrib := B.left_distrib
  right_distrib := w_right_distrib B
  zero_mul := w_zero_mul B
  mul_zero := w_mul_zero B
  pow_zero := fun a => rfl
  pow_succ := fun a n => rfl
  ofNat_succ := fun n => by
    show B.add (wnat B n) B.one = B.add (wnat B n) (B.add B.zero B.one)
    rw [B.zero_add]
  ofNat_eq_natCast := fun n => rfl
  nsmul_eq_natCast_mul := fun n a => rfl
  neg_add_cancel := B.add_left_neg
  sub_eq_add_neg := fun a b => rfl
  neg_zsmul := fun i a => by
    show B.mul (wint B (-i)) a = B.neg (B.mul (wint B i) a)
    rw [wint_neg, w_neg_mul]
  zsmul_natCast_eq_nsmul := fun n a => rfl
  intCast_ofNat := fun n => rfl
  intCast_neg := fun i => wint_neg B i
  mul_comm := B.mul_comm

theorem add_def (a b : B.W) : B.add a b = a + b := rfl
theorem mul_def (a b : B.W) : B.mul a b = a * b := rfl
theorem neg_def (a : B.W) : B.neg a = -a := rfl
theorem zero_def : B.zero = (0 : B.W) := rfl
theorem one_def : B.one = (1 : B.W) := by
  show B.one = B.add B.zero B.one
  rw [B.zero_add]

theorem test1 (a b d c : B.W) (hd : d * c = 1) : d * (c * a + b) - d * b = a := by grind

end ringW

end OMA.S_mo_257549.D216

namespace OMA.S_mo_257549.D216
open OMA.S_mo_257549

def LD1 : CMQuarticLocalData where
  G := .V4
  inertiaGen := (show GaloisGroup4.Elem .V4 from (true, false))
  inertiaGen_ne_one := fun h => Bool.noConfusion (congrArg (fun z : Bool × Bool => z.1) h)
  inertiaGen_sq := rfl

def LD2 : CMQuarticLocalData where
  G := .V4
  inertiaGen := (show GaloisGroup4.Elem .V4 from (false, true))
  inertiaGen_ne_one := fun h => Bool.noConfusion (congrArg (fun z : Bool × Bool => z.2) h)
  inertiaGen_sq := rfl

theorem notQR2 : ¬ isQuadResidueMod3 2 := by
  intro ⟨x, hx⟩
  match x with
  | ⟨0, _⟩ => simp at hx
  | ⟨1, _⟩ => simp at hx
  | ⟨2, _⟩ => simp at hx

theorem notQRm1 : ¬ isQuadResidueMod3 (-1) := by
  intro ⟨x, hx⟩
  match x with
  | ⟨0, _⟩ => simp at hx
  | ⟨1, _⟩ => simp at hx
  | ⟨2, _⟩ => simp at hx

def W1 : BiquadraticCMWitnessAt3 where
  dPos := 2
  dNeg := 3
  dPos_pos := by decide
  dNeg_pos := by decide
  localData := LD1
  galois_v4 := rfl
  splitting_compat := Or.inl ⟨rfl, ⟨by decide, notQR2⟩, show (-3 : Int) % 3 = 0 by decide⟩

def W2 : BiquadraticCMWitnessAt3 where
  dPos := 3
  dNeg := 1
  dPos_pos := by decide
  dNeg_pos := by decide
  localData := LD2
  galois_v4 := rfl
  splitting_compat := Or.inr ⟨fun h => Bool.noConfusion (congrArg (fun z : Bool × Bool => z.1) h),
    show (3 : Int) % 3 = 0 by decide, ⟨by decide, notQRm1⟩⟩

theorem ram_V4 : ∀ D : CMQuarticLocalData, D.pRamifiedInKPlus → D.G = .V4 := by
  intro D h
  cases D with
  | mk G g hne hsq =>
    cases G with
    | V4 => rfl
    | C4 =>
      exfalso
      have hs : (g.val + g.val) % 4 = 0 := congrArg Fin.val hsq
      have h1 : g.val ≠ 0 := fun e => hne (Fin.ext e)
      have h2 : g.val ≠ 2 := fun e => h (Fin.ext e)
      have := g.isLt
      omega

/-! CM types: cardinality and signatures -/

theorem cardC4 (Φ : CMType .C4) : Φ.card = 2 := by
  have p0 := Φ.partition ⟨0, by decide⟩
  have p1 := Φ.partition ⟨1, by decide⟩
  unfold CMType.card GaloisGroup4.allElems
  revert p0 p1
  generalize Φ.mem = m
  intro p0 p1
  change m ⟨0, _⟩ ≠ m ⟨2, _⟩ at p0
  change m ⟨1, _⟩ ≠ m ⟨3, _⟩ at p1
  cases h0 : m ⟨0, by decide⟩ <;> cases h1 : m ⟨1, by decide⟩ <;> cases h2 : m ⟨2, by decide⟩ <;>
    cases h3 : m ⟨3, by decide⟩ <;> simp_all [List.filter] <;> rfl

theorem cardV4 (Φ : CMType .V4) : Φ.card = 2 := by
  have p0 := Φ.partition (show GaloisGroup4.Elem .V4 from (false, false))
  have p1 := Φ.partition (show GaloisGroup4.Elem .V4 from (false, true))
  unfold CMType.card GaloisGroup4.allElems
  revert p0 p1
  generalize Φ.mem = m
  intro p0 p1
  change m (false, false) ≠ m (true, false) at p0
  change m (false, true) ≠ m (true, true) at p1
  cases h0 : m (false, false) <;> cases h1 : m (false, true) <;> cases h2 : m (true, false) <;>
    cases h3 : m (true, true) <;> simp_all [List.filter] <;> rfl

theorem slope (D : CMQuarticLocalData) (Φ : CMType D.G) : ShimuraTaniyamaSlopeIsHalf Φ.card 4 := by
  have hc : Φ.card = 2 := by
    revert Φ
    cases D.G with
    | C4 => exact cardC4
    | V4 => exact cardV4
  rw [hc]
  exact ⟨rfl, by decide, by decide⟩

theorem sig_inert (D : CMQuarticLocalData) (hD : D.pInertInKPlus) (Φ : CMType D.G) :
    D.unramSignature Φ = (1, 1) := by
  cases D with
  | mk G g hne hsq =>
    unfold CMQuarticLocalData.pInertInKPlus at hD
    dsimp only at hD Φ
    subst hD
    unfold CMQuarticLocalData.unramSignature CMQuarticLocalData.inInertiaCoset
    dsimp only
    cases G with
    | C4 =>
      have p0 := Φ.partition ⟨0, by decide⟩
      have p1 := Φ.partition ⟨1, by decide⟩
      revert p0 p1
      generalize Φ.mem = m
      intro p0 p1
      change m ⟨0, _⟩ ≠ m ⟨2, _⟩ at p0
      change m ⟨1, _⟩ ≠ m ⟨3, _⟩ at p1
      cases h0 : m ⟨0, by decide⟩ <;> cases h1 : m ⟨1, by decide⟩ <;> cases h2 : m ⟨2, by decide⟩ <;>
        cases h3 : m ⟨3, by decide⟩ <;> simp_all [List.filter, GaloisGroup4.allElems, GaloisGroup4.beq,
          GaloisGroup4.one, GaloisGroup4.conj] <;> decide
    | V4 =>
      have p0 := Φ.partition (show GaloisGroup4.Elem .V4 from (false, false))
      have p1 := Φ.partition (show GaloisGroup4.Elem .V4 from (false, true))
      revert p0 p1
      generalize Φ.mem = m
      intro p0 p1
      change m (false, false) ≠ m (true, false) at p0
      change m (false, true) ≠ m (true, true) at p1
      cases h0 : m (false, false) <;> cases h1 : m (false, true) <;> cases h2 : m (true, false) <;>
        cases h3 : m (true, true) <;> simp_all [List.filter, GaloisGroup4.allElems, GaloisGroup4.beq,
          GaloisGroup4.one, GaloisGroup4.conj] <;> decide

def phiNotFirst : CMType .V4 where
  mem := fun z => !(show Bool × Bool from z).1
  partition := by
    intro g
    obtain ⟨a, b⟩ := (show Bool × Bool from g)
    cases a <;> cases b <;> decide

def phiEq : CMType .V4 where
  mem := fun z => (show Bool × Bool from z).1 == (show Bool × Bool from z).2
  partition := by
    intro g
    obtain ⟨a, b⟩ := (show Bool × Bool from g)
    cases a <;> cases b <;> decide

theorem sig_ram (D : CMQuarticLocalData) (hD : D.pRamifiedInKPlus) :
    (∃ Φ1 : CMType D.G, D.unramSignature Φ1 = (1, 1)) ∧
    (∃ Φ2 : CMType D.G, D.unramSignature Φ2 = (2, 0)) := by
  have hV := ram_V4 D hD
  cases D with
  | mk G g hne hsq =>
    dsimp only at hV
    subst hV
    unfold CMQuarticLocalData.pRamifiedInKPlus at hD
    dsimp only at hD
    revert hne hsq hD
    rcases (show Bool × Bool from g) with ⟨a, b⟩
    intro hne hsq hD
    cases a <;> cases b
    · exact absurd rfl hne
    · exact ⟨⟨phiEq, rfl⟩, ⟨phiNotFirst, rfl⟩⟩
    · exact absurd rfl hD
    · exact ⟨⟨phiNotFirst, rfl⟩, ⟨phiEq, rfl⟩⟩

end OMA.S_mo_257549.D216

namespace OMA.S_mo_257549.D216
open OMA.S_mo_257549

section dd
variable (B : WittBase)

theorem σInv_mul' (a b : B.W) : B.σInv (B.mul a b) = B.mul (B.σInv a) (B.σInv b) := by
  have h := B.σ_mul (B.σInv a) (B.σInv b)
  rw [B.σ_σInv, B.σ_σInv] at h; rw [← h, B.σInv_σ]

theorem σInv_add' (a b : B.W) : B.σInv (B.add a b) = B.add (B.σInv a) (B.σInv b) := by
  have h := B.σ_add (B.σInv a) (B.σInv b)
  rw [B.σ_σInv, B.σ_σInv] at h; rw [← h, B.σInv_σ]

theorem σInv_p' : B.σInv B.p = B.p := by
  have h := B.σ_p; rw [← h, B.σInv_σ, h]

theorem σInv_α' : B.σInv B.α = B.σ B.α := by
  have h := B.σ_σ_α; rw [← h, B.σInv_σ, h]

theorem σ_zero' : B.σ B.zero = B.zero := by
  have h := B.σ_add B.zero B.zero
  rw [B.zero_add] at h
  have h2 := congrArg (B.add (B.neg (B.σ B.zero))) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h2
  exact h2.symm

theorem σInv_zero' : B.σInv B.zero = B.zero := by
  have := σ_zero' B
  rw [← this, B.σInv_σ, this]

/-- p is not a unit -/
theorem p_nonunit (u : B.W) (h : B.mul B.p u = B.one) : False := by
  have := congrArg B.red h
  rw [B.red_mul, B.red_p, B.kZero_mul, B.red_one] at this
  exact B.kOne_ne_kZero this.symm

/-- if p * s = c with c = σα - α (a unit) then contradiction -/
theorem p_ne_diff (s : B.W) (h : B.mul B.p s = B.add (B.σ B.α) (B.neg B.α)) : False := by
  apply p_nonunit B (B.mul s B.diffInv)
  have hd := B.diffInv_mul
  rw [← B.mul_assoc, h, B.mul_comm]
  exact hd

theorem p_ne_negdiff (s : B.W) (h : B.mul B.p s = B.add B.α (B.neg (B.σ B.α))) : False := by
  apply p_nonunit B (B.mul s (B.neg B.diffInv))
  have hd := B.diffInv_mul
  simp only [add_def, mul_def, neg_def, one_def] at h hd ⊢
  grind

/-! vectors -/

theorem left_concat {r1 r2 : Nat} (x : Fin r1 → B.W) (y : Fin r2 → B.W) : vecLeft (vecConcat x y) = x := by
  funext i
  show (if h : i.val < r1 then x ⟨i.val, h⟩ else _) = x i
  rw [dif_pos i.isLt]

theorem right_concat {r1 r2 : Nat} (x : Fin r1 → B.W) (y : Fin r2 → B.W) : vecRight (vecConcat x y) = y := by
  funext i
  show (if h : r1 + i.val < r1 then _ else y ⟨r1 + i.val - r1, _⟩) = y i
  rw [dif_neg (by omega)]
  congr 1
  exact Fin.ext (by show r1 + i.val - r1 = i.val; omega)

theorem concat_split {r1 r2 : Nat} (z : Fin (r1 + r2) → B.W) : vecConcat (vecLeft z) (vecRight z) = z := by
  funext i
  show (if h : i.val < r1 then z _ else z _) = z i
  split
  · rfl
  · congr 1; exact Fin.ext (by show r1 + (i.val - r1) = i.val; omega)

/-! N_ss actions -/

def piSS : RamifiedQuadAction (supersingularRank2 B) where
  piAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul B.p (x ⟨1, by show 1 < 2; decide⟩)
    | ⟨1, _⟩ => x ⟨0, by show 0 < 2; decide⟩
  pi_add := by
    intro x y; funext i; match i with
    | ⟨0, _⟩ => exact B.left_distrib _ _ _
    | ⟨1, _⟩ => rfl
  pi_smul := by
    intro w x; funext i; match i with
    | ⟨0, _⟩ =>
      show B.mul B.p (B.mul w (x ⟨1, _⟩)) = B.mul w (B.mul B.p (x ⟨1, _⟩))
      simp only [mul_def]; grind
    | ⟨1, _⟩ => rfl
  pi_sq := by
    intro x; funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  pi_comm_F := by
    intro x; funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      show B.σ (B.mul B.p (x ⟨1, _⟩)) = B.mul B.p (B.σ (x ⟨1, _⟩))
      rw [B.σ_mul, B.σ_p]
  pi_comm_V := by
    intro x; funext i; match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      show B.σInv (B.mul B.p (x ⟨1, _⟩)) = B.mul B.p (B.σInv (x ⟨1, _⟩))
      rw [σInv_mul', σInv_p']

theorem piSS_kills : (piSS B).killsLie := by
  intro x
  refine ⟨fun i => B.σ (x i), ?_⟩
  funext i; match i with
  | ⟨0, _⟩ => show B.mul B.p (B.σInv (B.σ (x ⟨1, _⟩))) = B.mul B.p (x ⟨1, _⟩); rw [B.σInv_σ]
  | ⟨1, _⟩ => show B.σInv (B.σ (x ⟨0, _⟩)) = x ⟨0, _⟩; rw [B.σInv_σ]

theorem quadα (t : B.W) : B.mul B.α (B.mul B.α t) =
    B.add (B.mul (B.add B.α (B.σ B.α)) (B.mul B.α t)) (B.neg (B.mul (B.mul B.α (B.σ B.α)) t)) := by
  simp only [add_def, mul_def, neg_def]; grind

theorem quadσα (t : B.W) : B.mul (B.σ B.α) (B.mul (B.σ B.α) t) =
    B.add (B.mul (B.add B.α (B.σ B.α)) (B.mul (B.σ B.α) t)) (B.neg (B.mul (B.mul B.α (B.σ B.α)) t)) := by
  simp only [add_def, mul_def, neg_def]; grind

theorem mul_lc (a b c : B.W) : B.mul a (B.mul b c) = B.mul b (B.mul a c) := by
  simp only [mul_def]; grind

/-- weight (α, σα) -/
def A0 : UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul B.α (x ⟨0, by show 0 < 2; decide⟩)
    | ⟨1, _⟩ => B.mul (B.σ B.α) (x ⟨1, by show 1 < 2; decide⟩)
  alpha_add := by
    intro x y; funext i; match i with
    | ⟨0, _⟩ => exact B.left_distrib _ _ _
    | ⟨1, _⟩ => exact B.left_distrib _ _ _
  alpha_smul := by
    intro w x; funext i; match i with
    | ⟨0, _⟩ => exact mul_lc B _ _ _
    | ⟨1, _⟩ => exact mul_lc B _ _ _
  alpha_quad := by
    intro x; funext i; match i with
    | ⟨0, _⟩ => exact quadα B _
    | ⟨1, _⟩ => exact quadσα B _
  alpha_comm_F := by
    intro x; funext i; match i with
    | ⟨0, _⟩ =>
      show B.mul B.p (B.σ (B.mul (B.σ B.α) (x ⟨1, _⟩))) = B.mul B.α (B.mul B.p (B.σ (x ⟨1, _⟩)))
      rw [B.σ_mul, B.σ_σ_α, mul_lc]
    | ⟨1, _⟩ =>
      show B.σ (B.mul B.α (x ⟨0, _⟩)) = B.mul (B.σ B.α) (B.σ (x ⟨0, _⟩))
      rw [B.σ_mul]
  alpha_comm_V := by
    intro x; funext i; match i with
    | ⟨0, _⟩ =>
      show B.mul B.p (B.σInv (B.mul (B.σ B.α) (x ⟨1, _⟩))) = B.mul B.α (B.mul B.p (B.σInv (x ⟨1, _⟩)))
      rw [σInv_mul', B.σInv_σ, mul_lc]
    | ⟨1, _⟩ =>
      show B.σInv (B.mul B.α (x ⟨0, _⟩)) = B.mul (B.σ B.α) (B.σInv (x ⟨0, _⟩))
      rw [σInv_mul', σInv_α']

/-- weight (σα, α) -/
def A1 : UnramifiedQuadAction (supersingularRank2 B) where
  alphaAct := fun x i => match i with
    | ⟨0, _⟩ => B.mul (B.σ B.α) (x ⟨0, by show 0 < 2; decide⟩)
    | ⟨1, _⟩ => B.mul B.α (x ⟨1, by show 1 < 2; decide⟩)
  alpha_add := by
    intro x y; funext i; match i with
    | ⟨0, _⟩ => exact B.left_distrib _ _ _
    | ⟨1, _⟩ => exact B.left_distrib _ _ _
  alpha_smul := by
    intro w x; funext i; match i with
    | ⟨0, _⟩ => exact mul_lc B _ _ _
    | ⟨1, _⟩ => exact mul_lc B _ _ _
  alpha_quad := by
    intro x; funext i; match i with
    | ⟨0, _⟩ => exact quadσα B _
    | ⟨1, _⟩ => exact quadα B _
  alpha_comm_F := by
    intro x; funext i; match i with
    | ⟨0, _⟩ =>
      show B.mul B.p (B.σ (B.mul B.α (x ⟨1, _⟩))) = B.mul (B.σ B.α) (B.mul B.p (B.σ (x ⟨1, _⟩)))
      rw [B.σ_mul, mul_lc]
    | ⟨1, _⟩ =>
      show B.σ (B.mul (B.σ B.α) (x ⟨0, _⟩)) = B.mul B.α (B.σ (x ⟨0, _⟩))
      rw [B.σ_mul, B.σ_σ_α]
  alpha_comm_V := by
    intro x; funext i; match i with
    | ⟨0, _⟩ =>
      show B.mul B.p (B.σInv (B.mul B.α (x ⟨1, _⟩))) = B.mul (B.σ B.α) (B.mul B.p (B.σInv (x ⟨1, _⟩)))
      rw [σInv_mul', σInv_α', mul_lc]
    | ⟨1, _⟩ =>
      show B.σInv (B.mul (B.σ B.α) (x ⟨0, _⟩)) = B.mul B.α (B.σInv (x ⟨0, _⟩))
      rw [σInv_mul', B.σInv_σ]

end dd

end OMA.S_mo_257549.D216

namespace OMA.S_mo_257549.D216
open OMA.S_mo_257549

section isos
variable (B : WittBase)

def isoC1 : DieudonneIso (case1Model B) (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun := fun x i => match i with
    | ⟨0, _⟩ => x ⟨0, by show 0 < 4; decide⟩
    | ⟨1, _⟩ => x ⟨3, by show 3 < 4; decide⟩
    | ⟨2, _⟩ => x ⟨2, by show 2 < 4; decide⟩
    | ⟨3, _⟩ => x ⟨1, by show 1 < 4; decide⟩
  invFun := fun y i => match i with
    | ⟨0, _⟩ => y ⟨0, by show 0 < 2 + 2; decide⟩
    | ⟨1, _⟩ => y ⟨3, by show 3 < 2 + 2; decide⟩
    | ⟨2, _⟩ => y ⟨2, by show 2 < 2 + 2; decide⟩
    | ⟨3, _⟩ => y ⟨1, by show 1 < 2 + 2; decide⟩
  left_inv := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv := by
    intro y; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add := by
    intro x y; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul := by
    intro w x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_F := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_V := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

def isoC1eq : UnramifiedEquivIso (case1UnramifiedAction B) (unramifiedActionDirectSum (A0 B) (A1 B)) where
  iso := isoC1 B
  map_alpha := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

def isoC2 : DieudonneIso (case2Sig20Model B) (dmDirectSum (supersingularRank2 B) (supersingularRank2 B)) where
  toFun := fun x i => match i with
    | ⟨0, _⟩ => x ⟨0, by show 0 < 4; decide⟩
    | ⟨1, _⟩ => x ⟨2, by show 2 < 4; decide⟩
    | ⟨2, _⟩ => x ⟨1, by show 1 < 4; decide⟩
    | ⟨3, _⟩ => x ⟨3, by show 3 < 4; decide⟩
  invFun := fun y i => match i with
    | ⟨0, _⟩ => y ⟨0, by show 0 < 2 + 2; decide⟩
    | ⟨1, _⟩ => y ⟨2, by show 2 < 2 + 2; decide⟩
    | ⟨2, _⟩ => y ⟨1, by show 1 < 2 + 2; decide⟩
    | ⟨3, _⟩ => y ⟨3, by show 3 < 2 + 2; decide⟩
  left_inv := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  right_inv := by
    intro y; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_add := by
    intro x y; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul := by
    intro w x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_F := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_V := by
    intro x; funext i; match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-! general Serre iso -/

section serre
variable {B} (N : DieudonneModule B)

def serreTo (x : Fin (N.rank + N.rank) → B.W) : Fin (N.rank + N.rank) → B.W :=
  vecConcat (vecAdd (vecLeft x) (vecRight x)) (vecAdd (vecSmul B.α (vecLeft x)) (vecSmul (B.σ B.α) (vecRight x)))

def serreInv (y : Fin (N.rank + N.rank) → B.W) : Fin (N.rank + N.rank) → B.W :=
  vecConcat (vecSmul B.diffInv (vecAdd (vecSmul (B.σ B.α) (vecLeft y)) (vecNeg (vecRight y))))
    (vecSmul B.diffInv (vecAdd (vecRight y) (vecNeg (vecSmul B.α (vecLeft y)))))

theorem concat_eq {r : Nat} {a b : Fin r → B.W} {z : Fin (r + r) → B.W}
    (ha : vecLeft z = a) (hb : vecRight z = b) : vecConcat a b = z := by
  rw [← ha, ← hb, concat_split]

theorem serre_left_inv (x : Fin (N.rank + N.rank) → B.W) : serreInv N (serreTo N x) = x := by
  unfold serreInv serreTo
  rw [left_concat, right_concat]
  apply concat_eq
  · funext i
    have hd := B.diffInv_mul
    show vecLeft x i = B.mul B.diffInv (B.add (B.mul (B.σ B.α) (B.add (vecLeft x i) (vecRight x i)))
      (B.neg (B.add (B.mul B.α (vecLeft x i)) (B.mul (B.σ B.α) (vecRight x i)))))
    simp only [add_def, mul_def, neg_def, one_def] at hd ⊢
    grind
  · funext i
    have hd := B.diffInv_mul
    show vecRight x i = B.mul B.diffInv (B.add (B.add (B.mul B.α (vecLeft x i)) (B.mul (B.σ B.α) (vecRight x i)))
      (B.neg (B.mul B.α (B.add (vecLeft x i) (vecRight x i)))))
    simp only [add_def, mul_def, neg_def, one_def] at hd ⊢
    grind

theorem serre_right_inv (y : Fin (N.rank + N.rank) → B.W) : serreTo N (serreInv N y) = y := by
  unfold serreInv serreTo
  rw [left_concat, right_concat]
  apply concat_eq
  · funext i
    have hd := B.diffInv_mul
    show vecLeft y i = B.add (B.mul B.diffInv (B.add (B.mul (B.σ B.α) (vecLeft y i)) (B.neg (vecRight y i))))
      (B.mul B.diffInv (B.add (vecRight y i) (B.neg (B.mul B.α (vecLeft y i)))))
    simp only [add_def, mul_def, neg_def, one_def] at hd ⊢
    grind
  · funext i
    have hd := B.diffInv_mul
    show vecRight y i = B.add (B.mul B.α (B.mul B.diffInv (B.add (B.mul (B.σ B.α) (vecLeft y i)) (B.neg (vecRight y i)))))
      (B.mul (B.σ B.α) (B.mul B.diffInv (B.add (vecRight y i) (B.neg (B.mul B.α (vecLeft y i))))))
    simp only [add_def, mul_def, neg_def, one_def] at hd ⊢
    grind

theorem concat_add {r1 r2 : Nat} (a1 a2 : Fin r1 → B.W) (b1 b2 : Fin r2 → B.W) :
    vecConcat (vecAdd a1 a2) (vecAdd b1 b2) = vecAdd (vecConcat a1 b1) (vecConcat a2 b2) := by
  funext i
  show (if h : i.val < r1 then _ else _) = B.add (if h : i.val < r1 then _ else _) (if h : i.val < r1 then _ else _)
  split <;> rfl

theorem concat_smul {r1 r2 : Nat} (w : B.W) (a : Fin r1 → B.W) (b : Fin r2 → B.W) :
    vecConcat (vecSmul w a) (vecSmul w b) = vecSmul w (vecConcat a b) := by
  funext i
  show (if h : i.val < r1 then _ else _) = B.mul w (if h : i.val < r1 then _ else _)
  split <;> rfl

theorem concat_neg {r1 r2 : Nat} (a : Fin r1 → B.W) (b : Fin r2 → B.W) :
    vecConcat (vecNeg a) (vecNeg b) = vecNeg (vecConcat a b) := by
  funext i
  show (if h : i.val < r1 then _ else _) = B.neg (if h : i.val < r1 then _ else _)
  split <;> rfl

theorem vadd_comm {r : Nat} (a b : Fin r → B.W) : vecAdd a b = vecAdd b a := by
  funext i; exact B.add_comm _ _

theorem serre_map_add (x y : Fin (N.rank + N.rank) → B.W) :
    serreTo N (vecAdd x y) = vecAdd (serreTo N x) (serreTo N y) := by
  unfold serreTo
  rw [← concat_add]
  congr 1 <;> funext i <;>
  · show _ = B.add _ _
    simp only [vecAdd, vecSmul, vecLeft, vecRight, add_def, mul_def]
    grind

theorem serre_map_smul (w : B.W) (x : Fin (N.rank + N.rank) → B.W) :
    serreTo N (vecSmul w x) = vecSmul w (serreTo N x) := by
  unfold serreTo
  rw [← concat_smul]
  congr 1 <;> funext i <;>
  · simp only [vecAdd, vecSmul, vecLeft, vecRight, add_def, mul_def]
    grind

theorem serre_map_F (x : Fin (N.rank + N.rank) → B.W) :
    serreTo N ((serreTensorUnram N).F x) = (dmDirectSum N N).F (serreTo N x) := by
  show serreTo N (vecConcat (N.F (vecRight x)) (N.F (vecLeft x))) =
    vecConcat (N.F (vecLeft (serreTo N x))) (N.F (vecRight (serreTo N x)))
  unfold serreTo
  rw [left_concat, right_concat, left_concat, right_concat, N.F_add, N.F_add, N.F_smul, N.F_smul, B.σ_σ_α,
    vadd_comm (N.F (vecRight x)), vadd_comm (vecSmul B.α (N.F (vecRight x)))]

theorem serre_map_V (x : Fin (N.rank + N.rank) → B.W) :
    serreTo N ((serreTensorUnram N).V x) = (dmDirectSum N N).V (serreTo N x) := by
  show serreTo N (vecConcat (N.V (vecRight x)) (N.V (vecLeft x))) =
    vecConcat (N.V (vecLeft (serreTo N x))) (N.V (vecRight (serreTo N x)))
  unfold serreTo
  rw [left_concat, right_concat, left_concat, right_concat, N.V_add, N.V_add, N.V_smul, N.V_smul,
    σInv_α', B.σInv_σ, vadd_comm (N.V (vecRight x)), vadd_comm (vecSmul B.α (N.V (vecRight x)))]

def serreIso : DieudonneIso (serreTensorUnram N) (dmDirectSum N N) where
  toFun := serreTo N
  invFun := serreInv N
  left_inv := serre_left_inv N
  right_inv := serre_right_inv N
  map_add := serre_map_add N
  map_smul := serre_map_smul N
  map_F := serre_map_F N
  map_V := serre_map_V N

def serreRamIso (AN : RamifiedQuadAction N) :
    RamifiedEquivIso (serreTensorRamifiedAction AN) (ramifiedActionDirectSum AN AN) where
  iso := serreIso N
  map_pi := by
    intro x
    show serreTo N (vecConcat (AN.piAct (vecLeft x)) (AN.piAct (vecRight x))) =
      vecConcat (AN.piAct (vecLeft (serreTo N x))) (AN.piAct (vecRight (serreTo N x)))
    unfold serreTo
    rw [left_concat, right_concat, left_concat, right_concat, AN.pi_add, AN.pi_add, AN.pi_smul, AN.pi_smul]

end serre

end isos

end OMA.S_mo_257549.D216

namespace OMA.S_mo_257549.D216
open OMA.S_mo_257549

section obs
variable {B : WittBase}

/-! superspecial -/

theorem ss_of {M : DieudonneModule B}
    (hFV : ∀ x, M.F x = M.V (fun i => B.σ (B.σ (x i))))
    (hVF : ∀ x, M.V x = M.F (fun i => B.σInv (B.σInv (x i)))) : M.isSuperspecial := by
  intro y
  constructor
  · intro ⟨x, hx⟩; exact ⟨_, (hFV x).symm.trans hx⟩
  · intro ⟨x, hx⟩; exact ⟨_, (hVF x).symm.trans hx⟩

theorem nss_FV (x : Fin (supersingularRank2 B).rank → B.W) :
    (supersingularRank2 B).F x = (supersingularRank2 B).V (fun i => B.σ (B.σ (x i))) := by
  funext i; match i with
  | ⟨0, _⟩ => show B.mul B.p (B.σ (x _)) = B.mul B.p (B.σInv (B.σ (B.σ (x _)))); rw [B.σInv_σ]
  | ⟨1, _⟩ => show B.σ (x _) = B.σInv (B.σ (B.σ (x _))); rw [B.σInv_σ]

theorem nss_VF (x : Fin (supersingularRank2 B).rank → B.W) :
    (supersingularRank2 B).V x = (supersingularRank2 B).F (fun i => B.σInv (B.σInv (x i))) := by
  funext i; match i with
  | ⟨0, _⟩ => show B.mul B.p (B.σInv (x _)) = B.mul B.p (B.σ (B.σInv (B.σInv (x _)))); rw [B.σ_σInv]
  | ⟨1, _⟩ => show B.σInv (x _) = B.σ (B.σInv (B.σInv (x _))); rw [B.σ_σInv]

theorem ss_case1 (B : WittBase) : (case1Model B).isSuperspecial := by
  apply ss_of
  · intro x; funext i; match i with
    | ⟨0, _⟩ => show B.mul B.p (B.σ (x _)) = B.mul B.p (B.σInv (B.σ (B.σ (x _)))); rw [B.σInv_σ]
    | ⟨1, _⟩ => show B.σ (x _) = B.σInv (B.σ (B.σ (x _))); rw [B.σInv_σ]
    | ⟨2, _⟩ => show B.mul B.p (B.σ (x _)) = B.mul B.p (B.σInv (B.σ (B.σ (x _)))); rw [B.σInv_σ]
    | ⟨3, _⟩ => show B.σ (x _) = B.σInv (B.σ (B.σ (x _))); rw [B.σInv_σ]
  · intro x; funext i; match i with
    | ⟨0, _⟩ => show B.mul B.p (B.σInv (x _)) = B.mul B.p (B.σ (B.σInv (B.σInv (x _)))); rw [B.σ_σInv]
    | ⟨1, _⟩ => show B.σInv (x _) = B.σ (B.σInv (B.σInv (x _))); rw [B.σ_σInv]
    | ⟨2, _⟩ => show B.mul B.p (B.σInv (x _)) = B.mul B.p (B.σ (B.σInv (B.σInv (x _)))); rw [B.σ_σInv]
    | ⟨3, _⟩ => show B.σInv (x _) = B.σ (B.σInv (B.σInv (x _))); rw [B.σ_σInv]

theorem ss_case2 (B : WittBase) : (case2Sig20Model B).isSuperspecial := by
  apply ss_of
  · intro x; funext i; match i with
    | ⟨0, _⟩ => show B.mul B.p (B.σ (x _)) = B.mul B.p (B.σInv (B.σ (B.σ (x _)))); rw [B.σInv_σ]
    | ⟨1, _⟩ => show B.mul B.p (B.σ (x _)) = B.mul B.p (B.σInv (B.σ (B.σ (x _)))); rw [B.σInv_σ]
    | ⟨2, _⟩ => show B.σ (x _) = B.σInv (B.σ (B.σ (x _))); rw [B.σInv_σ]
    | ⟨3, _⟩ => show B.σ (x _) = B.σInv (B.σ (B.σ (x _))); rw [B.σInv_σ]
  · intro x; funext i; match i with
    | ⟨0, _⟩ => show B.mul B.p (B.σInv (x _)) = B.mul B.p (B.σ (B.σInv (B.σInv (x _)))); rw [B.σ_σInv]
    | ⟨1, _⟩ => show B.mul B.p (B.σInv (x _)) = B.mul B.p (B.σ (B.σInv (B.σInv (x _)))); rw [B.σ_σInv]
    | ⟨2, _⟩ => show B.σInv (x _) = B.σ (B.σInv (B.σInv (x _))); rw [B.σ_σInv]
    | ⟨3, _⟩ => show B.σInv (x _) = B.σ (B.σInv (B.σInv (x _))); rw [B.σ_σInv]

theorem ss_serre (B : WittBase) : (serreTensorUnram (supersingularRank2 B)).isSuperspecial := by
  apply ss_of
  · intro x
    show vecConcat ((supersingularRank2 B).F (vecRight x)) ((supersingularRank2 B).F (vecLeft x)) =
      vecConcat ((supersingularRank2 B).V (vecRight (fun i => B.σ (B.σ (x i)))))
        ((supersingularRank2 B).V (vecLeft (fun i => B.σ (B.σ (x i)))))
    rw [nss_FV, nss_FV]; rfl
  · intro x
    show vecConcat ((supersingularRank2 B).V (vecRight x)) ((supersingularRank2 B).V (vecLeft x)) =
      vecConcat ((supersingularRank2 B).F (vecRight (fun i => B.σInv (B.σInv (x i)))))
        ((supersingularRank2 B).F (vecLeft (fun i => B.σInv (B.σInv (x i)))))
    rw [nss_VF, nss_VF]; rfl

/-! iso transport kit -/

theorem vneg_smul {r : Nat} (z : Fin r → B.W) : vecNeg z = vecSmul (B.neg B.one) z := by
  funext i
  show B.neg (z i) = B.mul (B.neg B.one) (z i)
  rw [w_neg_mul, B.one_mul]

theorem T_neg {M N : DieudonneModule B} (T : DieudonneIso M N) (z : Fin M.rank → B.W) :
    T.toFun (vecNeg z) = vecNeg (T.toFun z) := by
  rw [vneg_smul, vneg_smul (T.toFun z), T.map_smul]

theorem inv_V {M N : DieudonneModule B} (T : DieudonneIso M N) (y : Fin N.rank → B.W) :
    T.invFun (N.V y) = M.V (T.invFun y) := by
  have h : T.toFun (M.V (T.invFun y)) = N.V y := by rw [T.map_V, T.right_inv]
  rw [← h, T.left_inv]

def PW {M : DieudonneModule B} (A : UnramifiedQuadAction M) (τ : B.W) : Prop :=
  ∀ x, ∃ y, M.V y = vecAdd (A.alphaAct x) (vecNeg (vecSmul τ x))

theorem PW_push {M N : DieudonneModule B} {AM : UnramifiedQuadAction M} {AN : UnramifiedQuadAction N}
    (T : UnramifiedEquivIso AM AN) (τ : B.W) (h : PW AM τ) : PW AN τ := by
  intro x
  obtain ⟨y', hy'⟩ := h (T.iso.invFun x)
  refine ⟨T.iso.toFun y', ?_⟩
  rw [← T.iso.map_V, hy', T.iso.map_add, T_neg, T.iso.map_smul, T.map_alpha, T.iso.right_inv]

theorem PW_pull {M N : DieudonneModule B} {AM : UnramifiedQuadAction M} {AN : UnramifiedQuadAction N}
    (T : UnramifiedEquivIso AM AN) (τ : B.W) (h : PW AN τ) : PW AM τ := by
  intro x
  obtain ⟨y, hy⟩ := h (T.iso.toFun x)
  refine ⟨T.iso.invFun y, ?_⟩
  rw [← inv_V, hy, ← T.map_alpha, ← T.iso.map_smul, ← T_neg, ← T.iso.map_add, T.iso.left_inv]

theorem PW_sum {N : DieudonneModule B} (AN : UnramifiedQuadAction N) (τ : B.W) (h : PW AN τ) :
    PW (unramifiedActionDirectSum AN AN) τ := by
  show ∀ x : Fin (N.rank + N.rank) → B.W, ∃ y : Fin (N.rank + N.rank) → B.W,
    (dmDirectSum N N).V y = vecAdd ((unramifiedActionDirectSum AN AN).alphaAct x) (vecNeg (vecSmul τ x))
  intro x
  obtain ⟨ya, ha⟩ := h (vecLeft x)
  obtain ⟨yb, hb⟩ := h (vecRight x)
  refine ⟨vecConcat ya yb, ?_⟩
  show vecConcat (N.V (vecLeft (vecConcat ya yb))) (N.V (vecRight (vecConcat ya yb))) =
    vecAdd (vecConcat (AN.alphaAct (vecLeft x)) (AN.alphaAct (vecRight x))) (vecNeg (vecSmul τ x))
  rw [left_concat, right_concat, ha, hb]
  have e : vecSmul τ x = vecConcat (vecSmul τ (vecLeft x)) (vecSmul τ (vecRight x)) := by
    rw [concat_smul, concat_split]
  rw [e, ← concat_neg, ← concat_add]

def KL {M : DieudonneModule B} (A : RamifiedQuadAction M) : Prop := ∀ x, ∃ y, M.V y = A.piAct x

theorem KL_pull {M N : DieudonneModule B} {AM : RamifiedQuadAction M} {AN : RamifiedQuadAction N}
    (T : RamifiedEquivIso AM AN) (h : KL AN) : KL AM := by
  intro x
  obtain ⟨y, hy⟩ := h (T.iso.toFun x)
  refine ⟨T.iso.invFun y, ?_⟩
  rw [← inv_V, hy, ← T.map_pi, T.iso.left_inv]

theorem KL_sum {N : DieudonneModule B} (AN : RamifiedQuadAction N) (h : KL AN) :
    KL (ramifiedActionDirectSum AN AN) := by
  intro x
  obtain ⟨ya, ha⟩ := h (vecLeft x)
  obtain ⟨yb, hb⟩ := h (vecRight x)
  refine ⟨vecConcat ya yb, ?_⟩
  show vecConcat (N.V (vecLeft (vecConcat ya yb))) (N.V (vecRight (vecConcat ya yb))) =
    vecConcat (AN.piAct (vecLeft x)) (AN.piAct (vecRight x))
  rw [left_concat, right_concat, ha, hb]

/-! concrete failures -/

def e4 (B : WittBase) (k : Nat) : Fin 4 → B.W := fun i => if i.val = k then B.one else B.zero
def e2v (B : WittBase) (k : Nat) : Fin 2 → B.W := fun i => if i.val = k then B.one else B.zero

theorem case2_not_KL (B : WittBase) : ¬ KL (case2Sig20RamifiedAction B) := by
  intro h
  obtain ⟨y, hy⟩ := h (e4 B 0)
  have h1 := congrFun hy ⟨1, by show 1 < 4; decide⟩
  change B.mul B.p (B.σInv (y _)) = B.one at h1
  exact p_nonunit B _ h1

theorem case1_not_PWα (B : WittBase) : ¬ PW (case1UnramifiedAction B) B.α := by
  intro h
  obtain ⟨y, hy⟩ := h (e4 B 2)
  have h1 := congrFun hy ⟨2, by show 2 < 4; decide⟩
  change B.mul B.p (B.σInv (y _)) = B.add (B.mul (B.σ B.α) B.one) (B.neg (B.mul B.α B.one)) at h1
  rw [w_mul_one, w_mul_one] at h1
  exact p_ne_diff B _ h1

theorem case1_not_PWσα (B : WittBase) : ¬ PW (case1UnramifiedAction B) (B.σ B.α) := by
  intro h
  obtain ⟨y, hy⟩ := h (e4 B 0)
  have h1 := congrFun hy ⟨0, by show 0 < 4; decide⟩
  change B.mul B.p (B.σInv (y _)) = B.add (B.mul B.α B.one) (B.neg (B.mul (B.σ B.α) B.one)) at h1
  rw [w_mul_one, w_mul_one] at h1
  exact p_ne_negdiff B _ h1

theorem A1_not_PW (B : WittBase) : ¬ PW (A1 B) B.α := by
  intro h
  obtain ⟨y, hy⟩ := h (e2v B 0)
  have h1 := congrFun hy ⟨0, by show 0 < 2; decide⟩
  change B.mul B.p (B.σInv (y _)) = B.add (B.mul (B.σ B.α) B.one) (B.neg (B.mul B.α B.one)) at h1
  rw [w_mul_one, w_mul_one] at h1
  exact p_ne_diff B _ h1

theorem A0_PW (B : WittBase) : PW (A0 B) B.α := by
  intro x
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => B.σ (B.add (B.mul (B.σ B.α) (x ⟨1, by show 1 < 2; decide⟩))
        (B.neg (B.mul B.α (x ⟨1, by show 1 < 2; decide⟩))))
    | ⟨1, _⟩ => B.zero, ?_⟩
  funext i; match i with
  | ⟨0, _⟩ =>
    show B.mul B.p (B.σInv B.zero) = B.add (B.mul B.α (x _)) (B.neg (B.mul B.α (x _)))
    rw [σInv_zero', w_mul_zero, B.add_comm, B.add_left_neg]
  | ⟨1, _⟩ =>
    show B.σInv (B.σ _) = B.add (B.mul (B.σ B.α) (x _)) (B.neg (B.mul B.α (x _)))
    rw [B.σInv_σ]

end obs

theorem part3 : ∀ B : WittBase,
      (case1Model B).isSuperspecial ∧
      (serreTensorUnram (supersingularRank2 B)).isSuperspecial ∧
      (case2Sig20Model B).isSuperspecial ∧
      Nonempty (DieudonneIso (case1Model B) (dmDirectSum (supersingularRank2 B) (supersingularRank2 B))) ∧
      Nonempty (DieudonneIso (serreTensorUnram (supersingularRank2 B))
        (dmDirectSum (supersingularRank2 B) (supersingularRank2 B))) ∧
      Nonempty (DieudonneIso (case2Sig20Model B)
        (dmDirectSum (supersingularRank2 B) (supersingularRank2 B))) :=
  fun B => ⟨ss_case1 B, ss_serre B, ss_case2 B, ⟨isoC1 B⟩, ⟨serreIso (supersingularRank2 B)⟩, ⟨isoC2 B⟩⟩

end OMA.S_mo_257549.D216

theorem OMA.solution : type_of% @OMA.S_mo_257549.main := by
  refine ⟨⟨OMA.S_mo_257549.D216.W1, rfl⟩, ⟨OMA.S_mo_257549.D216.W2, fun h => Bool.noConfusion (congrArg (fun z : Bool × Bool => z.1) h)⟩,
    OMA.S_mo_257549.D216.ram_V4, OMA.S_mo_257549.D216.slope, OMA.S_mo_257549.D216.sig_inert,
    OMA.S_mo_257549.D216.sig_ram, OMA.S_mo_257549.D216.part3,
    fun B N AN => ⟨OMA.S_mo_257549.D216.serreRamIso N AN⟩,
    fun B => ⟨OMA.S_mo_257549.D216.piSS B, OMA.S_mo_257549.D216.piSS_kills B⟩, ?_, ?_, ?_⟩
  · intro B N AN hk T
    exact OMA.S_mo_257549.D216.case2_not_KL B
      (OMA.S_mo_257549.D216.KL_pull T (OMA.S_mo_257549.D216.KL_sum AN hk))
  · intro B N AN hpw T
    rcases hpw with h | h
    · exact OMA.S_mo_257549.D216.case1_not_PWα B
        (OMA.S_mo_257549.D216.PW_pull T B.α (OMA.S_mo_257549.D216.PW_sum AN B.α h))
    · exact OMA.S_mo_257549.D216.case1_not_PWσα B
        (OMA.S_mo_257549.D216.PW_pull T (B.σ B.α) (OMA.S_mo_257549.D216.PW_sum AN (B.σ B.α) h))
  · intro B
    refine ⟨OMA.S_mo_257549.D216.A0 B, OMA.S_mo_257549.D216.A1 B, ⟨OMA.S_mo_257549.D216.isoC1eq B⟩, ?_⟩
    intro T
    exact OMA.S_mo_257549.D216.A1_not_PW B
      (OMA.S_mo_257549.D216.PW_push T B.α (OMA.S_mo_257549.D216.A0_PW B))


