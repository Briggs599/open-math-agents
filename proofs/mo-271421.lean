import OMAStatements.S_mo_271421

namespace OMA.S_mo_271421

theorem conj_symm {G : Grp0} {X : Type} (act : GrpAct G X) (x y : X) (h : AreConjugate act x y) :
    AreConjugate act y x := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨G.inv g, ?_⟩
  rw [← act.mul_smul, G.inv_mul_cancel, act.one_smul]

theorem conj_trans {G : Grp0} {X : Type} (act : GrpAct G X) (x y z : X)
    (h1 : AreConjugate act x y) (h2 : AreConjugate act y z) : AreConjugate act x z := by
  obtain ⟨g, rfl⟩ := h1
  obtain ⟨g', rfl⟩ := h2
  exact ⟨G.mul g' g, by rw [act.mul_smul]⟩

theorem borel_isMin (S : ReductiveParabolicSystem) (b : S.P) (hb : S.isBorel b) (hf : IsFixed S.galAct b) :
    IsMinFParabolic S b := ⟨hf, fun q _ hq => S.borel_minimal b q hb hq⟩

theorem part1 : ∀ (S : ReductiveParabolicSystem) (T : TitsIndexData S),
      (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
  intro S T
  have qs_every : IsQuasiSplit S → Form1EveryMinSolvable S := by
    rintro ⟨b, hb, hf⟩ p hp
    obtain ⟨g, rfl⟩ := S.minFParabolic_conj b p hf (borel_isMin S b hb hf).2 hp.1 hp.2
    exact S.isBorel_of_conj g b hb
  have every_some : Form1EveryMinSolvable S → Form1SomeMinSolvable S := by
    intro h
    obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
    exact ⟨p, ⟨hp1, hp2⟩, h p ⟨hp1, hp2⟩⟩
  have some_qs : Form1SomeMinSolvable S → IsQuasiSplit S := by
    rintro ⟨p, hp, hb⟩
    exact ⟨p, hb, hp.1⟩
  have some_f2 : Form1SomeMinSolvable S ↔ Form2NoTrivialSimpleRoot T := by
    constructor
    · rintro ⟨p, hp, hb⟩
      exact (T.minParabolic_isBorel_iff p hp).1 hb
    · intro h
      obtain ⟨p, hp1, hp2⟩ := S.minFParabolic_exists
      exact ⟨p, ⟨hp1, hp2⟩, (T.minParabolic_isBorel_iff p ⟨hp1, hp2⟩).2 h⟩
  have qs_f3 : IsQuasiSplit S → Form3GaloisConjClass S := by
    rintro ⟨b, hb, hf⟩ p hp
    obtain ⟨b', hb', hb'p⟩ := S.borel_le_of_parabolic p
    obtain ⟨g, hg⟩ := S.borel_conj b' b hb' hb
    refine ⟨S.conj.smul g p, ?_, ⟨g, rfl⟩⟩
    intro γ
    have hle : S.le b (S.conj.smul g p) := by rw [← hg]; exact S.conj_le g b' p hb'p
    have h1 : S.le b (S.galAct.smul γ (S.conj.smul g p)) := by
      have := S.gal_le γ _ _ hle
      rw [hf γ] at this; exact this
    have h2 : AreConjugate S.conj (S.galAct.smul γ (S.conj.smul g p)) (S.conj.smul g p) := by
      have a1 := S.gal_conj_preserve γ p (S.conj.smul g p) ⟨g, rfl⟩
      exact conj_trans _ _ _ _ (conj_symm _ _ _ a1) (conj_trans _ _ _ _ (hp γ) ⟨g, rfl⟩)
    exact S.std_conj_unique b _ _ hb h1 hle h2
  have f3_qs : Form3GaloisConjClass S → IsQuasiSplit S := by
    intro h
    obtain ⟨b, hb⟩ := S.borel_exists
    obtain ⟨q, hq, g, hg⟩ := h b (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b hb) hb)
    refine ⟨q, ?_, hq⟩
    rw [← hg]; exact S.isBorel_of_conj g b hb
  refine ⟨⟨qs_every, fun h => some_qs (every_some h)⟩, ⟨fun h => every_some (qs_every h), some_qs⟩,
    ⟨fun h => some_f2.1 (every_some (qs_every h)), fun h => some_qs (some_f2.2 h)⟩, ⟨qs_f3, f3_qs⟩⟩

theorem lang_fixed (H : FrobGrp) (hL : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b : B.Pt, B.frobPt b = b := by
  obtain ⟨b0, _⟩ := B.nonempty
  obtain ⟨g, hg⟩ := B.transitive b0 (B.frobPt b0)
  obtain ⟨a, ha⟩ := hL (H.grp.inv g)
  refine ⟨B.act.smul a b0, ?_⟩
  rw [B.frob_compat, ← hg, ← B.act.mul_smul]
  congr 1
  unfold langMap at ha
  have : H.frob a = H.grp.mul a (H.grp.inv g) := by
    rw [← ha, ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
  rw [this, H.grp.mul_assoc, H.grp.inv_mul_cancel, H.grp.mul_one]

def towerLift (T : SmoothLiftingTower) (x₀ : T.pts 0) : (n : Nat) → T.pts n
  | 0 => x₀
  | n + 1 => T.liftStep n (towerLift T x₀ n)

theorem tower_lim (T : SmoothLiftingTower) (x₀ : T.pts 0) : ∃ L : TowerLimitPoint T, L.val 0 = x₀ :=
  ⟨⟨towerLift T x₀, fun n => T.proj_liftStep n _⟩, rfl⟩

theorem part2 :
    ((∀ (H : FrobGrp),
        (LangSurjective H ↔ FrobH1Trivial H) ∧
        (LangSurjective H → ∀ (B : FrobBorelVariety H), ∃ b : B.Pt, B.frobPt b = b)) ∧
     (∀ (T : SmoothLiftingTower) (x₀ : T.pts 0),
        ∃ L : TowerLimitPoint T, L.val 0 = x₀) ∧
     (∀ (Place : Type 0) (M : GlobalReductiveModel Place) (v : Place),
        v ∉ M.badPlaces →
        IsQuasiSplit (M.localSys v) ∧
        Form1EveryMinSolvable (M.localSys v) ∧
        Form2NoTrivialSimpleRoot (M.localTits v) ∧
        Form3GaloisConjClass (M.localSys v))) := by
  refine ⟨fun H => ⟨Iff.rfl, lang_fixed H⟩, tower_lim, ?_⟩
  intro Place M v hv
  have hqs : IsQuasiSplit (M.localSys v) := by
    obtain ⟨D, hD⟩ := M.goodData v hv
    obtain ⟨b, hb⟩ := lang_fixed D.frobG D.langSurj D.frobBorel
    obtain ⟨L, _⟩ := tower_lim D.borelTower (D.specialFiberToTower b hb)
    obtain ⟨p, hp1, hp2⟩ := D.integralToRationalBorel L
    rw [← hD]; exact ⟨p, hp1, hp2⟩
  have e := part1 (M.localSys v) (M.localTits v)
  exact ⟨hqs, e.1.1 hqs, e.2.2.1.1 hqs, e.2.2.2.1 hqs⟩

theorem derivAux_eval (x : Int) : ∀ (cs : List Int) (k : Nat),
    evalPoly (derivPolyAux k cs) x = (k : Int) * evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  intro cs
  induction cs with
  | nil => intro k; simp [derivPolyAux, evalPoly, derivPoly]
  | cons c cs ih =>
    intro k
    simp only [derivPolyAux, evalPoly, derivPoly]
    rw [ih (k + 1), ih 1, Int.ofNat_eq_natCast]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

theorem taylor : ∀ (f : List Int) (x h : Int), ∃ R : Int,
    evalPoly f (x + h) = evalPoly f x + h * evalPoly (derivPoly f) x + h * h * R := by
  intro f
  induction f with
  | nil => intro x h; exact ⟨0, by simp [evalPoly, derivPoly]⟩
  | cons c cs ih =>
    intro x h
    obtain ⟨R, hR⟩ := ih x h
    refine ⟨x * R + evalPoly (derivPoly cs) x + h * R, ?_⟩
    have hd : evalPoly (derivPoly (c :: cs)) x = evalPoly cs x + x * evalPoly (derivPoly cs) x := by
      show evalPoly (derivPolyAux 1 cs) x = _
      rw [derivAux_eval]; simp
    simp only [evalPoly] at hR ⊢
    rw [hd, hR]
    grind

theorem dvd_mr {a b : Int} (h : a ∣ b) (c : Int) : a ∣ b * c := Int.dvd_trans h (Int.dvd_mul_right b c)

theorem dvd_ml {a b : Int} (h : a ∣ b) (c : Int) : a ∣ c * b := Int.dvd_trans h (Int.dvd_mul_left c b)

def henselSeq (f : List Int) (a₀ u : Int) : Nat → Int
  | 0 => a₀
  | n + 1 => henselSeq f a₀ u n - u * evalPoly f (henselSeq f a₀ u n)

theorem hensel (f : List Int) (m : Nat) (a₀ u : Int)
    (h1 : Int.ofNat m ∣ evalPoly f a₀) (h2 : Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) :
    ∃ a : Nat → Int,
      a 0 = a₀ ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
      (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n)) := by
  have key : ∀ n, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (henselSeq f a₀ u n) ∧
      (m : Int) ∣ henselSeq f a₀ u n - a₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa [henselSeq] using h1, ?_⟩
      show (m : Int) ∣ a₀ - a₀
      rw [Int.sub_self]; exact Int.dvd_zero _
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hm1 : (m : Int) ∣ evalPoly f (henselSeq f a₀ u n) := by
        apply Int.dvd_trans _ ih1
        rw [Int.ofNat_eq_natCast, Nat.pow_succ, Int.natCast_mul]; exact Int.dvd_mul_left _ _
      refine ⟨?_, ?_⟩
      · -- f(a - u f(a)) = f(a) (1 - u f'(a)) + (u f(a))^2 R
        generalize hA : henselSeq f a₀ u n = A at ih1 ih2 hm1
        show Int.ofNat (m ^ (n + 1 + 1)) ∣ evalPoly f (henselSeq f a₀ u (n + 1))
        simp only [henselSeq]; rw [hA]
        obtain ⟨R, hR⟩ := taylor f A (-(u * evalPoly f A))
        rw [show A - u * evalPoly f A = A + -(u * evalPoly f A) by omega, hR]
        obtain ⟨R2, hR2⟩ := taylor (derivPoly f) a₀ (A - a₀)
        rw [show a₀ + (A - a₀) = A by omega] at hR2
        have hmd : (m : Int) ∣ (1 - u * evalPoly (derivPoly f) A) := by
          rw [hR2]
          have e : 1 - u * (evalPoly (derivPoly f) a₀ + (A - a₀) * evalPoly (derivPoly (derivPoly f)) a₀
              + (A - a₀) * (A - a₀) * R2)
              = -(u * evalPoly (derivPoly f) a₀ - 1)
                - (A - a₀) * (u * evalPoly (derivPoly (derivPoly f)) a₀ + u * (A - a₀) * R2) := by grind
          rw [e]
          exact Int.dvd_sub (Int.dvd_neg.2 (by simpa using h2)) (dvd_mr ih2 _)
        have e2 : evalPoly f A + -(u * evalPoly f A) * evalPoly (derivPoly f) A
            + -(u * evalPoly f A) * -(u * evalPoly f A) * R
            = evalPoly f A * (1 - u * evalPoly (derivPoly f) A)
              + evalPoly f A * evalPoly f A * (u * u * R) := by grind
        rw [e2]
        have hp : Int.ofNat (m ^ (n + 1 + 1)) = Int.ofNat (m ^ (n + 1)) * (m : Int) := by
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.pow_succ, Int.natCast_mul]
        apply Int.dvd_add
        · rw [hp]; exact Int.mul_dvd_mul ih1 hmd
        · exact dvd_mr (by rw [hp]; exact Int.mul_dvd_mul ih1 hm1) _
      · show (m : Int) ∣ henselSeq f a₀ u n - u * evalPoly f (henselSeq f a₀ u n) - a₀
        have e : henselSeq f a₀ u n - u * evalPoly f (henselSeq f a₀ u n) - a₀
            = (henselSeq f a₀ u n - a₀) - u * evalPoly f (henselSeq f a₀ u n) := by omega
        rw [e]
        exact Int.dvd_sub ih2 (dvd_ml hm1 _)
  refine ⟨henselSeq f a₀ u, rfl, fun n => (key n).1, fun n => ?_⟩
  show Int.ofNat (m ^ (n + 1)) ∣ henselSeq f a₀ u n - u * evalPoly f (henselSeq f a₀ u n) - henselSeq f a₀ u n
  have e : henselSeq f a₀ u n - u * evalPoly f (henselSeq f a₀ u n) - henselSeq f a₀ u n
      = -(u * evalPoly f (henselSeq f a₀ u n)) := by omega
  rw [e]
  exact Int.dvd_neg.2 (dvd_ml (key n).1 _)

abbrev grpB : Grp0 :=
  { Carrier := Bool
    one := false
    mul := xor
    inv := id
    mul_assoc := by decide
    one_mul := by decide
    mul_one := by decide
    inv_mul_cancel := by decide
    mul_inv_cancel := by decide }

def sw3 (x : Fin 3) : Fin 3 := if x = 1 then 2 else if x = 2 then 1 else x

def swAct : GrpAct grpB (Fin 3) where
  smul := fun g x => if g = true then sw3 x else x
  one_smul := by decide
  mul_smul := by decide

def galB (s : Bool) : GrpAct grpB (Fin 3) where
  smul := fun g x => if s = true then x else (if g = true then sw3 x else x)
  one_smul := by cases s <;> decide
  mul_smul := by cases s <;> decide

def sysB (s : Bool) : ReductiveParabolicSystem where
  geomG := grpB
  gal := grpB
  P := Fin 3
  le := fun x y => x = y ∨ y = 0
  isBorel := fun x => x ≠ 0
  top := 0
  conj := swAct
  galAct := galB s
  le_refl := by decide
  le_antisymm := by decide
  le_trans := by decide
  le_top := by decide
  top_fixed := by unfold IsFixed; cases s <;> decide
  borel_exists := ⟨1, by decide⟩
  borel_minimal := by decide
  borel_le_of_parabolic := by decide
  borel_conj := by unfold AreConjugate; decide
  isBorel_of_conj := by decide
  isBorel_of_gal := by cases s <;> decide
  gal_le := by cases s <;> decide
  conj_le := by decide
  gal_conj_preserve := by unfold AreConjugate; cases s <;> decide
  std_conj_unique := by unfold AreConjugate; decide
  minFParabolic_exists := by unfold IsFixed; cases s <;> decide
  minFParabolic_conj := by unfold IsFixed AreConjugate; cases s <;> decide

def titsB (s : Bool) : TitsIndexData (sysB s) where
  Delta := Unit
  resTrivial := fun _ => s = false
  minParabolic_isBorel_iff := by
    have key : ∀ (Q : Prop), ((∀ _ : Unit, Q) ↔ Q) := fun Q => ⟨fun h => h (), fun h _ => h⟩
    intro p hp
    rw [key]
    revert p
    cases s
    · show ∀ p : Fin 3, ((∀ γ : Bool, (galB false).smul γ p = p) ∧ ∀ q : Fin 3,
          (∀ γ : Bool, (galB false).smul γ q = q) → (q = p ∨ p = 0) → q = p) → (p ≠ 0 ↔ ¬ false = false)
      decide
    · show ∀ p : Fin 3, ((∀ γ : Bool, (galB true).smul γ p = p) ∧ ∀ q : Fin 3,
          (∀ γ : Bool, (galB true).smul γ q = q) → (q = p ∨ p = 0) → q = p) → (p ≠ 0 ↔ ¬ true = false)
      decide

def one3 : Fin 3 := 1

theorem fixed_one (s : Bool) (hs : s = true) : IsFixed (sysB s).galAct one3 := by
  subst hs
  show ∀ γ : Bool, (galB true).smul γ one3 = one3
  decide

theorem qs_true : IsQuasiSplit (sysB true) := ⟨one3, (show one3 ≠ 0 by decide), fixed_one true rfl⟩

theorem not_qs_false : ¬ IsQuasiSplit (sysB false) := by
  show ¬ ∃ b : Fin 3, b ≠ 0 ∧ ∀ γ : Bool, (galB false).smul γ b = b
  decide

def frobTriv : FrobGrp where
  grp := grpB
  frob := fun _ => false
  frob_one := rfl
  frob_mul := by decide

def borelTriv : FrobBorelVariety frobTriv where
  Pt := Unit
  act := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  frobPt := id
  nonempty := ⟨(), trivial⟩
  transitive := fun _ _ => ⟨false, rfl⟩
  frob_compat := fun _ _ => rfl

def towerTriv : SmoothLiftingTower where
  pts := fun _ => Unit
  proj := fun _ _ => ()
  liftStep := fun _ _ => ()
  proj_liftStep := fun _ _ => rfl

def goodD (v : Nat) (hv : v ∉ [0, 1]) : GoodReductionLocalData where
  sys := sysB (decide (2 ≤ v))
  tits := titsB _
  frobG := frobTriv
  langSurj := fun h => ⟨h, by cases h <;> rfl⟩
  frobBorel := borelTriv
  borelTower := towerTriv
  specialFiberToTower := fun _ _ => ()
  integralToRationalBorel := fun _ =>
    ⟨one3, (show one3 ≠ 0 by decide), fixed_one _ (decide_eq_true (by
      have h0 : v ≠ 0 := fun h => hv (by simp [h])
      have h1 : v ≠ 1 := fun h => hv (by simp [h])
      omega))⟩

def globNat : GlobalReductiveModel Nat where
  badPlaces := [0, 1]
  localSys := fun v => sysB (decide (2 ≤ v))
  localTits := fun _ => titsB _
  goodData := fun v hv => ⟨goodD v hv, rfl⟩

theorem part3 :
    ((∀ (f : List Int) (m : Nat) (a₀ u : Int),
        (Int.ofNat m ∣ evalPoly f a₀) →
        (Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) →
        ∃ a : Nat → Int,
          a 0 = a₀ ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n))) ∧
     (∃ (S₁ : ReductiveParabolicSystem) (_ : TitsIndexData S₁)
        (S₂ : ReductiveParabolicSystem) (_ : TitsIndexData S₂),
        IsQuasiSplit S₁ ∧ ¬ IsQuasiSplit S₂) ∧
     (∃ (M : GlobalReductiveModel Nat),
        M.badPlaces = [0, 1] ∧
        ¬ IsQuasiSplit (M.localSys 0) ∧
        ¬ IsQuasiSplit (M.localSys 1) ∧
        (∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v)))) := by
  refine ⟨hensel, ⟨sysB true, titsB true, sysB false, titsB false, qs_true, not_qs_false⟩,
    ⟨globNat, rfl, (by show ¬ IsQuasiSplit (sysB false); exact not_qs_false),
      (by show ¬ IsQuasiSplit (sysB false); exact not_qs_false), fun v h0 h1 => ?_⟩⟩
  exact ⟨one3, (show one3 ≠ 0 by decide), fixed_one _ (decide_eq_true (by omega))⟩

theorem mainProof :
    (∀ (S : ReductiveParabolicSystem) (T : TitsIndexData S),
      (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S)) ∧
    ((∀ (H : FrobGrp),
        (LangSurjective H ↔ FrobH1Trivial H) ∧
        (LangSurjective H → ∀ (B : FrobBorelVariety H), ∃ b : B.Pt, B.frobPt b = b)) ∧
     (∀ (T : SmoothLiftingTower) (x₀ : T.pts 0),
        ∃ L : TowerLimitPoint T, L.val 0 = x₀) ∧
     (∀ (Place : Type 0) (M : GlobalReductiveModel Place) (v : Place),
        v ∉ M.badPlaces →
        IsQuasiSplit (M.localSys v) ∧
        Form1EveryMinSolvable (M.localSys v) ∧
        Form2NoTrivialSimpleRoot (M.localTits v) ∧
        Form3GaloisConjClass (M.localSys v))) ∧
    ((∀ (f : List Int) (m : Nat) (a₀ u : Int),
        (Int.ofNat m ∣ evalPoly f a₀) →
        (Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) →
        ∃ a : Nat → Int,
          a 0 = a₀ ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
          (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n))) ∧
     (∃ (S₁ : ReductiveParabolicSystem) (_ : TitsIndexData S₁)
        (S₂ : ReductiveParabolicSystem) (_ : TitsIndexData S₂),
        IsQuasiSplit S₁ ∧ ¬ IsQuasiSplit S₂) ∧
     (∃ (M : GlobalReductiveModel Nat),
        M.badPlaces = [0, 1] ∧
        ¬ IsQuasiSplit (M.localSys 0) ∧
        ¬ IsQuasiSplit (M.localSys 1) ∧
        (∀ v : Nat, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v)))) :=
  ⟨part1, part2, part3⟩

end OMA.S_mo_271421

theorem OMA.solution : type_of% @OMA.S_mo_271421.main := OMA.S_mo_271421.mainProof
