import OMAStatements.S_mo_206438


namespace OMA.S_mo_206438.D185
open OMA.S_mo_206438
section F
variable {K : Type} (KF : FieldData K)
theorem an (a : K) : KF.add a (KF.neg a) = KF.zero := by rw [KF.add_comm, KF.add_left_neg]
theorem acan (a b c : K) (h : KF.add a b = KF.add a c) : b = c := by
 rw [← KF.zero_add b, ← KF.add_left_neg a, KF.add_assoc, h, ← KF.add_assoc, KF.add_left_neg, KF.zero_add]
theorem nadd (a b : K) : KF.neg (KF.add a b) = KF.add (KF.neg a) (KF.neg b) := by
 apply acan KF (KF.add a b); rw [an]
 have : Std.Associative KF.add := ⟨KF.add_assoc⟩
 have : Std.Commutative KF.add := ⟨KF.add_comm⟩
 rw [show KF.add (KF.add a b) (KF.add (KF.neg a) (KF.neg b)) = KF.add (KF.add a (KF.neg a)) (KF.add b (KF.neg b)) by ac_rfl, an, an, KF.zero_add]
theorem nz (a b : K) (ha : a ≠ KF.zero) (hb : b ≠ KF.zero) : KF.mul a b ≠ KF.zero := fun h => ha (by
 rw [← KF.mul_one a, ← KF.mul_inv_cancel b hb, ← KF.mul_assoc, h, KF.zero_mul])
theorem nc (m n : Nat) : natCastK KF (m + n) = KF.add (natCastK KF m) (natCastK KF n) := by
 induction n with
 | zero => exact (KF.add_zero _).symm
 | succ n ih => show KF.add (natCastK KF (m + n)) KF.one = _; rw [ih, KF.add_assoc]; rfl
theorem sn (m n : Nat) : intCastK KF (Int.subNatNat m n) = KF.add (natCastK KF m) (KF.neg (natCastK KF n)) := by
 unfold Int.subNatNat
 cases h : n - m with
 | zero =>
   show natCastK KF (m - n) = _
   have e : natCastK KF m = KF.add (natCastK KF (m - n)) (natCastK KF n) := by rw [← nc]; congr 1; omega
   rw [e, KF.add_assoc, an, KF.add_zero]
 | succ k =>
   show KF.neg (natCastK KF (k + 1)) = _
   have e : natCastK KF n = KF.add (natCastK KF m) (natCastK KF (k + 1)) := by rw [← nc]; congr 1; omega
   rw [e, nadd, ← KF.add_assoc, an, KF.zero_add]
theorem ic (a b : Int) : intCastK KF (a + b) = KF.add (intCastK KF a) (intCastK KF b) := by
 cases a with
 | ofNat m => cases b with
   | ofNat n => exact nc KF m n
   | negSucc n => exact sn KF m (n + 1)
 | negSucc m => cases b with
   | ofNat n => show intCastK KF (Int.subNatNat n (m + 1)) = _; rw [sn, KF.add_comm]; rfl
   | negSucc n =>
     show KF.neg (natCastK KF (m + n + 1 + 1)) = KF.add (KF.neg (natCastK KF (m + 1))) (KF.neg (natCastK KF (n + 1)))
     rw [← nadd, ← nc]; congr 2; omega
end F
theorem b0 (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
theorem bz : ∀ n q, n < q → binom n q = 0
 | 0, q+1, _ => rfl
 | n+1, q+1, h => by show binom n q + binom n (q+1) = 0; rw [bz n q (by omega), bz n (q+1) (by omega)]
 | _, 0, h => absurd h (Nat.not_lt_zero _)
theorem b1 : ∀ n, binom n 1 = n
 | 0 => rfl
 | n+1 => by show binom n 0 + binom n 1 = n + 1; rw [b0, b1 n]; omega
theorem nsc (f g : Nat → Nat) : ∀ k, (∀ i, i ≤ k → f i = g i) → natSumIncl f k = natSumIncl g k
 | 0, h => h 0 (Nat.le_refl _)
 | k+1, h => by show natSumIncl f k + f (k+1) = natSumIncl g k + g (k+1); rw [nsc f g k fun i hi => h i (by omega), h (k+1) (Nat.le_refl _)]
theorem nsa (f g : Nat → Nat) : ∀ k, natSumIncl (fun i => f i + g i) k = natSumIncl f k + natSumIncl g k
 | 0 => rfl
 | k+1 => by show natSumIncl _ k + (f (k+1) + g (k+1)) = (natSumIncl f k + f (k+1)) + (natSumIncl g k + g (k+1)); rw [nsa f g k]; omega
theorem nss (f : Nat → Nat) : ∀ k, natSumIncl f (k+1) = f 0 + natSumIncl (fun i => f (i+1)) k
 | 0 => rfl
 | k+1 => by show natSumIncl f (k+1) + f (k+2) = f 0 + (natSumIncl _ k + f (k+2)); rw [nss f k]; omega
theorem ias (f : Nat → Nat) : ∀ k, intAltSum f (k+1) = (f 0 : Int) - intAltSum (fun i => f (i+1)) k
 | 0 => by show (f 0 : Int) + altSign 1 * (f 1 : Int) = (f 0 : Int) - (f 1 : Int); rw [show altSign 1 = -1 from rfl]; omega
 | k+1 => by
  show intAltSum f (k+1) + altSign (k+2) * (f (k+2) : Int) = (f 0 : Int) - (intAltSum (fun i => f (i+1)) k + altSign (k+1) * (f (k+2) : Int))
  rw [ias f k]; simp only [altSign]; split <;> split <;> omega
theorem iaa (f g : Nat → Nat) : ∀ k, intAltSum (fun i => f i + g i) k = intAltSum f k + intAltSum g k
 | 0 => by show ((f 0 + g 0 : Nat) : Int) = _; simp only [intAltSum]; omega
 | k+1 => by
  show intAltSum _ k + altSign (k+1) * ((f (k+1) + g (k+1) : Nat) : Int) = (intAltSum f k + altSign (k+1) * (f (k+1) : Int)) + (intAltSum g k + altSign (k+1) * (g (k+1) : Int))
  rw [iaa f g k]; simp only [altSign]; split <;> omega
theorem kA (dH : Nat → Nat) (n m : Nat) : kunnethDim dH (n+1) (m+1) = kunnethDim dH n (m+1) + kunnethDim dH n m := by
 unfold kunnethDim
 rw [nss _ m, nss (fun q => binom n q * dH (m + 1 - q)) m]
 show binom (n+1) 0 * dH (m+1-0) + natSumIncl (fun i => (binom n i + binom n (i+1)) * dH (m+1-(i+1))) m = _
 rw [nsc _ (fun i => binom n (i+1) * dH (m+1-(i+1)) + binom n i * dH (m - i)) m (fun i _ => by rw [Nat.add_mul, show m + 1 - (i + 1) = m - i by omega]; omega), nsa, b0, b0]
 omega
theorem kA0 (dH : Nat → Nat) (n : Nat) : kunnethDim dH n 0 = dH 0 := by show binom n 0 * dH (0 - 0) = dH 0; rw [b0]; simp
theorem kB (dH : Nat → Nat) (D n m : Nat) (h : ∀ p, D < p → dH p = 0) (hm : D + n < m) : kunnethDim dH n m = 0 := by
 unfold kunnethDim
 rw [nsc _ (fun _ => 0) m fun q _ => by
  by_cases hq : q ≤ n
  · rw [h (m - q) (by omega)]; simp
  · rw [bz n q (by omega)]; simp]
 clear hm; induction m with | zero => rfl | succ m ih => show natSumIncl _ m + 0 = 0; rw [ih]
theorem k0f (dH : Nat → Nat) : ∀ m, kunnethDim dH 0 m = dH m
 | 0 => kA0 dH 0
 | m+1 => by
  unfold kunnethDim; rw [nss]; show binom 0 0 * dH (m+1-0) + natSumIncl (fun q => binom 0 (q+1) * dH (m+1-(q+1))) m = dH (m+1)
  rw [nsc _ (fun _ => 0) m fun q _ => by rw [bz 0 (q+1) (by omega)]; simp]
  have : ∀ k, natSumIncl (fun _ => 0) k = 0 := fun k => by induction k with | zero => rfl | succ k ih => show natSumIncl _ k + 0 = 0; rw [ih]
  rw [this, b0]; simp
theorem kT (dH : Nat → Nat) (D : Nat) (h : ∀ p, D < p → dH p = 0) : ∀ n, natSumIncl (fun m => kunnethDim dH n m) (D + n) = 2 ^ n * natSumIncl dH D
 | 0 => by rw [Nat.pow_zero, Nat.one_mul]; exact nsc _ _ _ fun i _ => k0f dH i
 | n+1 => by
  show natSumIncl (fun m => kunnethDim dH (n+1) m) (D + n + 1) = _
  rw [nss, nsc _ (fun m => kunnethDim dH n (m+1) + kunnethDim dH n m) _ (fun i _ => kA dH n i), nsa, kA0]
  have e1 := nss (kunnethDim dH n) (D + n)
  have e2 : natSumIncl (kunnethDim dH n) (D + n + 1) = natSumIncl (kunnethDim dH n) (D + n) + kunnethDim dH n (D + n + 1) := rfl
  rw [kB dH D n (D + n + 1) h (by omega)] at e2
  have ih : natSumIncl (kunnethDim dH n) (D + n) = 2 ^ n * natSumIncl dH D := kT dH D h n
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
  generalize 2 ^ n * natSumIncl dH D = Z at ih ⊢
  simp only [kA0] at e1
  omega
theorem kE (dH : Nat → Nat) (D n : Nat) (h : ∀ p, D < p → dH p = 0) : intAltSum (fun m => kunnethDim dH (n+1) m) (D + (n+1)) = 0 := by
 show intAltSum (fun m => kunnethDim dH (n+1) m) (D + n + 1) = 0
 rw [ias, show (fun i => kunnethDim dH (n+1) (i+1)) = (fun i => kunnethDim dH n (i+1) + kunnethDim dH n i) from funext fun i => kA dH n i, iaa, kA0]
 have e1 := ias (kunnethDim dH n) (D + n)
 have e2 : intAltSum (kunnethDim dH n) (D + n + 1) = intAltSum (kunnethDim dH n) (D + n) + altSign (D + n + 1) * (kunnethDim dH n (D + n + 1) : Int) := rfl
 rw [kB dH D n (D + n + 1) h (by omega)] at e2
 simp only [kA0] at e1
 omega
section M
variable {G K V : Type} {GG : GroupData G} {KF : FieldData K} (M : GModule GG KF V)
theorem a0 (g : G) : M.act g M.vzero = M.vzero := by
 have h1 := M.act_smul g KF.zero M.vzero; rw [M.smul_zero_scalar, M.smul_zero_scalar] at h1; exact h1
theorem zc (c : K) (v : V) (h : M.smul c v = M.vzero) (hc : c ≠ KF.zero) : v = M.vzero := by
 rw [← M.smul_one v, ← KF.mul_inv_cancel c hc, KF.mul_comm, M.smul_assoc, h, M.smul_zero_vec]
theorem eqv (c d : K) (v : V) (h : M.smul c v = M.smul d v) (hcd : c ≠ d) : v = M.vzero := by
 refine zc M (KF.add c (KF.neg d)) v ?_ fun e => hcd ?_
 · rw [M.add_smul, h, ← M.add_smul, an, M.smul_zero_scalar]
 · rw [← KF.add_zero c, ← KF.add_left_neg d, ← KF.add_assoc, e, KF.zero_add]
theorem vz (a b : V) (h : M.vadd a b = a) : b = M.vzero := by
 rw [← M.vzero_add b, ← M.vadd_left_neg a, M.vadd_assoc, h]
end M
theorem kz {K : Type} (KF : FieldData K) : ∀ n (g : Fin n → K), (∀ j, g j = KF.zero) → kFinSum KF g = KF.zero
 | 0, _, _ => rfl
 | n+1, g, h => by show KF.add (kFinSum KF _) (g _) = _; rw [kz KF n _ fun j => h _, h, KF.add_zero]
theorem k1 {K : Type} (KF : FieldData K) : ∀ n (g : Fin n → K) (k : Fin n), (∀ j : Fin n, j.val ≠ k.val → g j = KF.zero) → kFinSum KF g = g k
 | 0, _, k, _ => k.elim0
 | n+1, g, k, h => by
  show KF.add (kFinSum KF fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g ⟨n, Nat.lt_succ_self n⟩) = g k
  by_cases e : k.val = n
  · rw [kz KF n _ fun j => h _ (by simp only []; have := j.isLt; omega), KF.zero_add]; congr 1; exact Fin.ext e.symm
  · have hk : k.val < n := by have := k.isLt; omega
    rw [k1 KF n (fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hk⟩ (fun j hj => h _ (by simp only [] at hj ⊢; omega)),
      h ⟨n, Nat.lt_succ_self n⟩ (by simp only []; omega), KF.add_zero]
end OMA.S_mo_206438.D185
open OMA.S_mo_206438 OMA.S_mo_206438.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
 refine ⟨⟨fun M₁ M₂ Z χ₁ χ₂ h1 h2 ⟨z, hz, hne⟩ f v => eqv M₂ (χ₁ z) (χ₂ z) (f.toFun v) (by rw [← f.map_smul, ← h1 z hz v, f.map_act, h2 z hz]) hne,
   fun P M₂ Z χ₁ χ₂ h1 h2 ⟨z, hz, hne⟩ i f x => eqv M₂ (χ₁ z) (χ₂ z) (f.toFun x) (by rw [← f.map_smul, ← h1 i z hz x, f.map_act, h2 z hz]) hne⟩,
  ⟨fun M η Z χ h z hz v => (congrArg _ (h z hz v)).trans (M.smul_assoc _ _ _).symm, fun M₁ M₂ η => ⟨fun f => rfl, fun g => rfl⟩⟩,
  ⟨fun M φ => ⟨fun v => rfl, fun u v h => congrArg Prod.fst h, fun v => ⟨(v, v), rfl⟩⟩, ?_, ?_, ?_⟩,
  ⟨kA0, fun dH n => by show binom n 0 * dH (1-0) + binom n 1 * dH (1-1) = dH 1 + n * dH 0; rw [b0, b1, Nat.one_mul],
   fun dH n D h => kT dH D h n, fun dH n D hn h => by obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; exact kE dH D n' h⟩⟩
 · intro G K V GG KF M φ Z χ hM hχ ⟨v, hv⟩
   refine ⟨fun hJ z hz => Classical.byContradiction fun hne => hv ?_, fun hφ z hz a => Prod.ext ?_ (hM z hz a.2)⟩
   · have e := congrArg Prod.fst (hJ z hz (M.vzero, v))
     change M.vadd (M.act z M.vzero) (M.smul (φ.toFun z) (M.act z v)) = M.smul (χ z) M.vzero at e
     rw [a0, M.vzero_add, M.smul_zero_vec, hM z hz v, ← M.smul_assoc] at e
     exact zc M _ v e (nz KF _ _ hne (hχ z hz))
   · show M.vadd (M.act z a.1) (M.smul (φ.toFun z) (M.act z a.2)) = M.smul (χ z) a.1
     rw [hφ z hz, M.smul_zero_scalar, M.vadd_zero, hM z hz]
 · intro G K V GG KF M φ Z χ hM ⟨v, hv⟩ ⟨z, hz, hχ, hφ⟩ ⟨s, hs⟩
   have e1 := s.map_act z v
   rw [hM z hz v, s.map_smul] at e1
   have e3 := congrArg Prod.fst e1
   change M.smul (χ z) (s.toFun v).1 = M.vadd (M.act z (s.toFun v).1) (M.smul (φ.toFun z) (M.act z (s.toFun v).2)) at e3
   have hs' : (s.toFun v).2 = v := hs v
   rw [hM z hz, hM z hz, hs'] at e3
   have e4 := vz M _ _ e3.symm
   rw [← M.smul_assoc] at e4
   exact hv (zc M _ v e4 (nz KF _ _ hφ hχ))
 · intro K KF n
   refine ⟨fun j => ⟨rfl, fun a b => ic KF (a j) (b j), fun k => ?_⟩, fun c hc j => ?_⟩
   · show intCastK KF (if j.val = k.val then 1 else 0) = _
     split
     · exact KF.zero_add _
     · rfl
   · have := hc (znBasis j)
     rw [k1 KF n _ j fun j' hj' => by
       show KF.mul (c j') (intCastK KF (if j'.val = j.val then 1 else 0)) = KF.zero
       rw [if_neg hj']; exact KF.mul_zero _] at this
     change KF.mul (c j) (intCastK KF (if j.val = j.val then 1 else 0)) = KF.zero at this
     rw [if_pos rfl] at this
     change KF.mul (c j) (KF.add KF.zero KF.one) = KF.zero at this
     rw [KF.zero_add, KF.mul_one] at this; exact this
