import OMAStatements.S_mo_338000
namespace OMA.S_mo_338000.P
open OMA.S_mo_338000
structure OG where
  V : Type
  O : OrdAbOps V
  h : IsOrdAbGrp O
section
variable (W : OG)
def zs : Int → W.V → W.V
  | .ofNat n, x => nsmul W.O n x
  | .negSucc n, x => W.O.neg (nsmul W.O (n+1) x)
theorem nl (x : W.V) : W.O.add (W.O.neg x) x = W.O.zero := by rw [W.h.add_comm]; exact W.h.add_neg_cancel x
theorem cn {x y z : W.V} (h : W.O.add x y = W.O.add x z) : y = z := by
  rw [← W.h.zero_add y, ← W.h.zero_add z, ← nl W x, W.h.add_assoc, W.h.add_assoc, h]
theorem nn (x : W.V) : W.O.neg (W.O.neg x) = x := cn W (x := W.O.neg x) (by rw [W.h.add_neg_cancel, nl])
theorem na (x y : W.V) : W.O.neg (W.O.add x y) = W.O.add (W.O.neg x) (W.O.neg y) := by
  apply cn W (x := W.O.add x y); rw [W.h.add_neg_cancel, W.h.add_assoc, ← W.h.add_assoc y, W.h.add_comm y,
    W.h.add_assoc, W.h.add_neg_cancel, W.h.add_zero, W.h.add_neg_cancel]
theorem sS (x : W.V) : ∀ k : Int, zs W (k+1) x = W.O.add (zs W k x) x
  | .ofNat n => W.h.add_comm _ _
  | .negSucc 0 => by
    show W.O.zero = W.O.add (W.O.neg (W.O.add x W.O.zero)) x
    rw [W.h.add_zero, nl]
  | .negSucc (n+1) => by
    show W.O.neg (nsmul W.O (n+1) x) = W.O.add (W.O.neg (W.O.add x (nsmul W.O (n+1) x))) x
    rw [na, W.h.add_comm (W.O.neg x), W.h.add_assoc, nl, W.h.add_zero]
theorem aZ (x : W.V) (m : Int) : ∀ k : Nat, zs W (m + k) x = W.O.add (zs W m x) (zs W k x)
  | 0 => by show zs W (m+0) x = W.O.add _ W.O.zero; rw [Int.add_zero, W.h.add_zero]
  | k+1 => by
    rw [show m + ((k+1 : Nat) : Int) = (m + k) + 1 by omega, sS, aZ x m k, W.h.add_assoc, ← sS]; rfl
theorem zN (x : W.V) (k : Int) : zs W (-k) x = W.O.neg (zs W k x) := by
  rcases k with (_ | n) | n
  · show W.O.zero = W.O.neg W.O.zero; apply cn W (x := W.O.zero); rw [W.h.add_neg_cancel, W.h.add_zero]
  · rfl
  · show nsmul W.O (n+1) x = W.O.neg (W.O.neg _); rw [nn]
theorem aZ' (x : W.V) (m k : Int) : zs W (m + k) x = W.O.add (zs W m x) (zs W k x) := by
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · exact aZ W x m j
  · have h := aZ W x (m + -(j:Int)) j
    rw [show m + -(j:Int) + (j:Int) = m by omega] at h
    rw [zN, h, W.h.add_assoc, W.h.add_neg_cancel, W.h.add_zero]
instance IM : Lean.Grind.IntModule W.V where
  zero := W.O.zero
  add := W.O.add
  neg := W.O.neg
  sub := osub W.O
  add_zero := W.h.add_zero
  add_comm := W.h.add_comm
  add_assoc := W.h.add_assoc
  neg_add_cancel := nl W
  sub_eq_add_neg := fun _ _ => rfl
  nsmul := ⟨nsmul W.O⟩
  zsmul := ⟨zs W⟩
  zero_zsmul := fun _ => rfl
  one_zsmul := fun a => W.h.add_zero a
  add_zsmul := fun n m a => aZ' W a n m
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
instance IL : LE W.V := ⟨W.O.le⟩
instance IT : LT W.V := ⟨fun a b => W.O.le a b ∧ ¬ W.O.le b a⟩
instance : Std.LawfulOrderLT W.V := ⟨fun _ _ => Iff.rfl⟩
instance : Std.IsLinearOrder W.V where
  le_refl := W.h.le_refl
  le_trans := W.h.le_trans
  le_antisymm := W.h.le_antisymm
  le_total := W.h.le_total
theorem ea (x y : W.V) : W.O.add x y = x + y := rfl
theorem en (x : W.V) : W.O.neg x = -x := rfl
theorem ez : W.O.zero = (0 : W.V) := rfl
theorem es (x y : W.V) : osub W.O x y = x - y := rfl
theorem el (x y : W.V) : W.O.le x y = (x ≤ y) := rfl
theorem eb (x d : W.V) : absLe W.O x d = (-d ≤ x ∧ x ≤ d) := rfl
theorem ec {G : Type} (o : GroupOps G) (φ : G → W.V) (g h : G) :
  coboundary o W.O φ g h = φ g + φ h - φ (o.mul g h) := rfl
instance : Lean.Grind.OrderedAdd W.V := ⟨fun {a b} c => ⟨fun h => by
    have := W.h.add_le_add_left a b c h; rw [W.h.add_comm c, W.h.add_comm c] at this; exact this,
  fun h => by
    have := W.h.add_le_add_left _ _ (-c) h
    have e : ∀ x : W.V, W.O.add (W.O.neg c) (W.O.add x c) = x := fun x => by rw [ea, ea, en]; grind
    rwa [show W.O.add (-c) (a + c) = a from e a, show W.O.add (-c) (b + c) = b from e b] at this⟩⟩
theorem lt (a b : W.V) : a ≤ b ∨ b ≤ a := W.h.le_total a b
theorem ah (x y : W.V) : 0 ≤ x → 0 ≤ y → (∀ n, nsmul W.O n x ≤ y) → x = 0 := W.h.archimedean x y
end
section
variable (W : OG)
theorem n0 (x : W.V) : nsmul W.O 0 x = 0 := rfl
theorem nS (n : Nat) (x : W.V) : nsmul W.O (n+1) x = x + nsmul W.O n x := rfl
theorem nA (x y : W.V) : ∀ n, nsmul W.O n (x + y) = nsmul W.O n x + nsmul W.O n y
  | 0 => by grind [n0]
  | n+1 => by grind [nS, nA x y n]
theorem nN (x : W.V) : ∀ n, nsmul W.O n (-x) = -nsmul W.O n x
  | 0 => by grind [n0]
  | n+1 => by grind [nS, nN x n]
theorem nP (x : W.V) (n : Nat) : ∀ m, nsmul W.O (m+n) x = nsmul W.O m x + nsmul W.O n x
  | 0 => by grind [n0]
  | m+1 => by rw [Nat.add_right_comm]; grind [nS, nP x n m]
theorem nM (x : W.V) (m : Nat) : ∀ k, nsmul W.O (m*k) x = nsmul W.O k (nsmul W.O m x)
  | 0 => rfl
  | k+1 => by rw [Nat.mul_succ, nP, nM x m k, nS]; grind
theorem np {x : W.V} (h : 0 ≤ x) : ∀ n, 0 ≤ nsmul W.O n x
  | 0 => by grind [n0]
  | n+1 => by grind [nS, np h n]
theorem nq {x : W.V} (h : 0 ≤ x) : ∀ n, 1 ≤ n → x ≤ nsmul W.O n x
  | 0, h1 => by omega
  | n+1, _ => by grind [nS, np W h n]
theorem nm {x : W.V} (h : 0 ≤ x) {m n : Nat} (hm : m ≤ n) : nsmul W.O m x ≤ nsmul W.O n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, nP]; grind [np W h d]
theorem nl' {x y : W.V} (h : x ≤ y) (n : Nat) : nsmul W.O n x ≤ nsmul W.O n y := by
  have := np W (x := y + -x) (by grind) n; rw [nA, nN] at this; grind
theorem nc {k : Nat} {u v : W.V} (hk : 1 ≤ k) (h : nsmul W.O k u ≤ nsmul W.O k v) : u ≤ v := by
  rcases lt W u v with h1 | h1
  · exact h1
  · have h2 := nl' W h1 k
    have h3 := nq W (x := u + -v) (by grind) k hk
    rw [nA, nN] at h3; grind
theorem nb {n : Nat} {x C : W.V} (hn : 1 ≤ n) (h : -C ≤ nsmul W.O n x ∧ nsmul W.O n x ≤ C) :
    -C ≤ x ∧ x ≤ C := by
  rcases lt W 0 x with h1 | h1
  · grind [nq W h1 n hn]
  · have := nq W (x := -x) (by grind) n hn; rw [nN] at this; grind
theorem ar {x y : W.V} (h : ∀ n, -y ≤ nsmul W.O n x ∧ nsmul W.O n x ≤ y) : x = 0 := by
  have hy := h 0; rw [n0] at hy
  rcases lt W 0 x with h1 | h1
  · exact ah W x y h1 (by grind) fun n => (h n).2
  · have := ah W (-x) y (by grind) (by grind) fun n => by rw [nN]; grind [h n]
    grind
end
section
variable {G : Type} (o : GroupOps G) (hG : IsGroup o)
include hG
theorem g1 (a x : G) : o.mul (o.inv a) (o.mul a x) = x := by
  rw [← hG.mul_assoc, hG.inv_mul_cancel, hG.one_mul]
theorem g2 (a x : G) : o.mul a (o.mul (o.inv a) x) = x := by
  rw [← hG.mul_assoc, hG.mul_inv_cancel, hG.one_mul]
theorem gc (a b : G) : ∀ n, gpow o (o.mul (o.mul a b) (o.inv a)) n = o.mul (o.mul a (gpow o b n)) (o.inv a)
  | 0 => by rw [gpow, gpow, hG.mul_one, hG.mul_inv_cancel]
  | n+1 => by rw [gpow, gpow, gc a b n]; simp only [hG.mul_assoc, g1 o hG]
theorem ga (hc : IsAbelian o) (g h : G) : ∀ n, gpow o (o.mul g h) n = o.mul (gpow o g n) (gpow o h n)
  | 0 => by rw [gpow, gpow, gpow, hG.one_mul]
  | n+1 => by
    rw [gpow, gpow, gpow, ga hc g h n, hG.mul_assoc, hG.mul_assoc, ← hG.mul_assoc h, hc h, hG.mul_assoc]
end
theorem nD (W : OG) (x y : W.V) (n : Nat) : nsmul W.O n (x - y) = nsmul W.O n x - nsmul W.O n y := by
  show nsmul W.O n (x + -y) = _; rw [nA, nN]; grind
theorem nZ (W : OG) : ∀ n, nsmul W.O n (0 : W.V) = 0
  | 0 => rfl
  | n+1 => by grind [nS, nZ W n]
section
variable {G : Type} (o : GroupOps G) (hG : IsGroup o) (W : OG)
include hG
theorem cy (φ : G → W.V) : IsTwoCocycle o W.O (coboundary o W.O φ) := fun g h k => by
  rw [ea, ea, ec, ec, ec, ec, hG.mul_assoc]; grind
theorem p1 : ComparisonKernelTrivial o W.O ↔
    ∀ φ : G → W.V, IsQuasimorphism o W.O φ → CloseToHom o W.O φ := by
  constructor
  · intro hK φ hq
    obtain ⟨b, ⟨B, hB, hb⟩, e⟩ := hK _ ⟨cy o hG W φ, hq, φ, fun _ _ => rfl⟩
    refine ⟨fun g => φ g - b g, fun g1 g2 => ?_, B, hB, fun g => ?_⟩
    · have := e g1 g2; rw [ec, ec] at this; rw [ea]; grind
    · show absLe W.O (φ g - (φ g - b g)) B; rw [eb]; have := hb g; rw [eb] at this; grind
  · rintro H f ⟨-, ⟨B, hB, hf⟩, φ, hφ⟩
    obtain ⟨h, hh, B', hB', hb⟩ := H φ ⟨B, hB, fun g h => hφ g h ▸ hf g h⟩
    exact ⟨fun g => φ g - h g, ⟨B', hB', hb⟩, fun g1 g2 => by
      rw [hφ, ec, ec]; have := hh g1 g2; rw [ea] at this; grind⟩
variable {o} {W} {φ : G → W.V} {D : W.V}
  (hD : ∀ g h, -D ≤ φ g + φ h - φ (o.mul g h) ∧ φ g + φ h - φ (o.mul g h) ≤ D)
include hD
theorem o1 : -D ≤ φ o.one ∧ φ o.one ≤ D := by have := hD o.one o.one; rw [hG.one_mul] at this; grind
theorem cm (a b : G) : -(D+D+D+D+D+D+D) ≤ φ (OMA.S_mo_338000.comm o a b) ∧ φ (OMA.S_mo_338000.comm o a b) ≤ D+D+D+D+D+D+D := by
  have := hD (o.mul (o.mul a b) (o.inv a)) (o.inv b); have := hD (o.mul a b) (o.inv a)
  have := hD a b; have h1 := hD a (o.inv a); have h2 := hD b (o.inv b)
  rw [hG.mul_inv_cancel] at h1 h2; have := o1 hG hD; unfold OMA.S_mo_338000.comm; grind
theorem pc : ∀ {k x}, IsProdOfCommutators o k x →
    -(D + nsmul W.O k (D+D+D+D+D+D+D+D)) ≤ φ x ∧ φ x ≤ D + nsmul W.O k (D+D+D+D+D+D+D+D)
  | _, _, .zero => by rw [n0]; grind [o1 hG hD]
  | _, _, .succ (x := x) a b h => by have := pc h; have := cm hG hD a b; have := hD (OMA.S_mo_338000.comm o a b) x; rw [nS]; grind
theorem pw (g : G) : ∀ n, -nsmul W.O (n+1) D ≤ φ (gpow o g n) - nsmul W.O n (φ g) ∧
    φ (gpow o g n) - nsmul W.O n (φ g) ≤ nsmul W.O (n+1) D
  | 0 => by rw [gpow, n0, nS, n0]; grind [o1 hG hD]
  | n+1 => by have := pw g n; have := hD g (gpow o g n); rw [gpow, nS W (n+1), nS W n (φ g)]; grind
end
section
variable {G : Type} (o : GroupOps G) (hG : IsGroup o) (W : OG)
include hG
theorem p2 : (IsUniformlyPerfect o → ComparisonKernelTrivial o W.O) ∧
    (HasBoundedExponent o → ComparisonKernelTrivial o W.O) := by
  constructor
  · rintro ⟨K, hK⟩ f ⟨-, ⟨D, hD0, hD⟩, φ, hφ⟩
    have hD' : ∀ g h, -D ≤ φ g + φ h - φ (o.mul g h) ∧ φ g + φ h - φ (o.mul g h) ≤ D := fun g h => by
      have := hD g h; rw [hφ, ec, eb] at this; exact this
    have h0 : (0 : W.V) ≤ D := hD0
    have h8 := np W (x := D+D+D+D+D+D+D+D) (by grind) K
    refine ⟨φ, ⟨D + nsmul W.O K (D+D+D+D+D+D+D+D), by rw [el, ez]; grind, fun g => ?_⟩, hφ⟩
    obtain ⟨k, hk, hx⟩ := hK g
    have := pc hG hD' hx; have := nm W (x := D+D+D+D+D+D+D+D) (by grind) hk; rw [eb]; grind
  · rintro ⟨N, hN, hN'⟩ f ⟨-, ⟨D, hD0, hD⟩, φ, hφ⟩
    have hD' : ∀ g h, -D ≤ φ g + φ h - φ (o.mul g h) ∧ φ g + φ h - φ (o.mul g h) ≤ D := fun g h => by
      have := hD g h; rw [hφ, ec, eb] at this; exact this
    have h0 : (0 : W.V) ≤ D := hD0
    have := np W h0 (N+1)
    refine ⟨φ, ⟨D + nsmul W.O (N+1) D, by rw [el, ez]; grind, fun g => ?_⟩, hφ⟩
    have := pw hG hD' g N; rw [hN'] at this; have := o1 hG hD'; rw [eb]
    exact nb W hN (by grind)
theorem p3 : (∀ φ : G → W.V, IsHomogeneousQM o W.O φ →
          ∀ a b : G, φ (o.mul (o.mul a b) (o.inv a)) = φ b) ∧
        (IsAbelian o → ∀ φ : G → W.V, IsHomogeneousQM o W.O φ → IsHom o W.O φ) ∧
        (HasVanishingScl o → ∀ φ : G → W.V, IsHomogeneousQM o W.O φ →
          ∀ g : G, φ g = W.O.zero) := by
  refine ⟨fun φ ⟨⟨D, hD0, hD⟩, hp, hi⟩ a b => ?_, fun hc φ ⟨⟨D, hD0, hD⟩, hp, hi⟩ g h => ?_,
    fun hs φ ⟨⟨D, hD0, hD⟩, hp, hi⟩ => ?_⟩ <;>
  have hD' : ∀ g h, -D ≤ φ g + φ h - φ (o.mul g h) ∧ φ g + φ h - φ (o.mul g h) ≤ D := fun g h => by
      have := hD g h; rw [ec, eb] at this; exact this
  · have := ar W (x := φ (o.mul (o.mul a b) (o.inv a)) - φ b) (y := D + D) fun n => by
      rw [nD, ← hp, ← hp, gc o hG]; have := hD' (o.mul a (gpow o b n)) (o.inv a)
      have := hD' a (gpow o b n); have := hi a; rw [en] at this; grind
    grind
  · have := ar W (x := φ (o.mul g h) - φ g - φ h) (y := D) fun n => by
      rw [nD, nD, ← hp, ← hp, ← hp, ga o hG hc]; have := hD' (gpow o g n) (gpow o h n); grind
    rw [ea]; grind
  · have h0 : (0 : W.V) ≤ D := hD0
    have pos : ∀ g, 0 ≤ φ g → φ g = 0 := fun g hz => by
      have h8 := np W (x := D+D+D+D+D+D+D+D) (by grind)
      refine ah W _ (D + (D+D+D+D+D+D+D+D)) hz (by grind) fun m => ?_
      obtain ⟨n, k, hn, hk, hlt⟩ := hs g (m+1) (by omega)
      have e := hp g n
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have e0 := hp g 0; rw [gpow, n0] at e0
        generalize gpow o g n = x at hk e; cases hk
        have := nq W hz n hn; have := np W hz m; have := nl' W (x := φ g) (y := 0) (by grind) m
        rw [nZ] at this; grind
      · have hb := pc hG hD' hk; rw [e] at hb
        have h1 := nm W hz (show m * k ≤ n by rw [Nat.succ_mul] at hlt; omega)
        rw [nM] at h1
        have := nq W h0 k hk1; have := nA W D (D+D+D+D+D+D+D+D) k
        exact nc W hk1 (by grind)
    intro g; rw [ez]
    rcases lt W 0 (φ g) with h | h
    · exact pos g h
    · have := pos (o.inv g) (by rw [hi, en]; grind); rw [hi, en] at this; grind
end
theorem iv (x : F2Letter) : f2LetterInv (f2LetterInv x) = x := by cases x <;> rfl
theorem rc {x : F2Letter} : ∀ {l}, isReduced (x :: l) = true → isReduced l = true
  | [], _ => rfl
  | _ :: _, h => by simp only [isReduced, ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h <;> exact h.2
theorem rh {x y : F2Letter} {r} (h : isReduced (x :: y :: r) = true) : y ≠ f2LetterInv x := by
  simp only [isReduced, ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h <;> exact h.1
theorem fcs (y : F2Letter) : ∀ l, (∃ l', l = f2LetterInv y :: l' ∧ f2Cons y l = l') ∨ f2Cons y l = y :: l
  | [] => .inr rfl
  | z :: l => by
    by_cases hz : z = f2LetterInv y
    · exact .inl ⟨l, by rw [hz], by simp only [f2Cons, hz, BEq.rfl, ↓reduceIte]⟩
    · exact .inr (by simp only [f2Cons, beq_iff_eq, hz, ↓reduceIte])
theorem cr (x : F2Letter) : ∀ l, isReduced l = true → isReduced (f2Cons x l) = true
  | [], _ => rfl
  | y :: r, h => by
    rcases fcs x (y :: r) with ⟨l', h1, h2⟩ | h1
    · injection h1 with _ h1; rw [h2, ← h1]; exact rc h
    · rw [h1]; have : y ≠ f2LetterInv x := fun e => by
        simp only [f2Cons, e, BEq.rfl, ↓reduceIte] at h1 <;> have := congrArg List.length h1; simp only [List.length_cons] at this <;> omega
      simp only [isReduced, ne_eq, this, not_false_eq_true, decide_true, h, Bool.and_self]
theorem fi (x : F2Letter) : ∀ m, isReduced m = true → f2Cons (f2LetterInv x) (f2Cons x m) = m
  | [], _ => by simp only [f2Cons, iv, BEq.rfl, ↓reduceIte]
  | [y], _ => by cases x <;> cases y <;> rfl
  | y :: z :: r, h => by
    have := rh h; cases x <;> cases y <;> cases z <;> simp_all only [f2LetterInv, ne_eq, reduceCtorEq, not_false_eq_true, f2Cons, beq_iff_eq, ↓reduceIte, BEq.rfl, not_true_eq_false]
theorem rA (m : List F2Letter) : ∀ l, f2Reduce (l ++ m) = l.foldr f2Cons (f2Reduce m)
  | [] => rfl
  | x :: l => by simp only [List.cons_append, f2Reduce, rA m l, List.foldr_cons]
theorem rF (l : List F2Letter) : f2Reduce l = l.foldr f2Cons [] := by have := rA [] l; simp only [List.append_nil] at this <;> exact this
theorem aR {m : List F2Letter} (hm : isReduced m = true) : ∀ l : List F2Letter, isReduced (l.foldr f2Cons m) = true
  | [] => hm
  | x :: l => cr x _ (aR hm l)
theorem rR (l : List F2Letter) : isReduced (f2Reduce l) = true := by rw [rF]; exact aR (m := []) rfl l
theorem rr : ∀ l, isReduced l = true → f2Reduce l = l
  | [], _ => rfl
  | x :: l, h => by
    show f2Cons x (f2Reduce l) = _; rw [rr l (rc h)]
    rcases fcs x l with ⟨l', rfl, _⟩ | h1
    · exact absurd rfl (rh h)
    · exact h1
theorem aC {x : F2Letter} {r m : List F2Letter} (hr : isReduced r = true) (hm : isReduced m = true) :
    (f2Cons x r).foldr f2Cons m = f2Cons x (r.foldr f2Cons m) := by
  rcases fcs x r with ⟨l', rfl, h1⟩ | h1
  · rw [h1]; have := fi (f2LetterInv x) _ (aR hm l'); rw [iv] at this; exact this.symm
  · rw [h1]; rfl
theorem aF {m : List F2Letter} (hm : isReduced m = true) : ∀ l, (f2Reduce l).foldr f2Cons m = l.foldr f2Cons m
  | [] => rfl
  | x :: l => by show (f2Cons x (f2Reduce l)).foldr f2Cons m = _; rw [aC (rR l) hm, aF hm l]; rfl
theorem iL {m : List F2Letter} (hm : isReduced m = true) : ∀ l, (f2InvList l).foldr f2Cons (l.foldr f2Cons m) = m
  | [] => rfl
  | x :: l => by
    simp only [f2InvList, List.reverse_cons, List.map_append, List.foldr_append, List.foldr_cons, List.map_cons,
      List.map_nil, List.foldr_nil]
    rw [fi x _ (aR hm l)]; exact iL hm l
theorem ii (l : List F2Letter) : f2InvList (f2InvList l) = l := by
  simp only [f2InvList, List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, iv, List.map_id_fun', id_eq]
theorem sR (x : F2Letter) : ∀ l : List F2Letter, isReduced (l ++ [x]) = true ↔
    isReduced l = true ∧ ∀ y, l.getLast? = some y → x ≠ f2LetterInv y
  | [] => by simp only [List.nil_append, isReduced, List.getLast?_nil, reduceCtorEq, ne_eq, false_implies, implies_true, and_self]
  | [z] => by simp only [List.cons_append, List.nil_append, isReduced, ne_eq, decide_not, Bool.and_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, List.getLast?_singleton, Option.some.injEq, forall_eq', true_and]
  | z :: w :: l' => by
    have := sR x (w :: l'); simp only [List.cons_append] at this ⊢ <;> simp only [isReduced, ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, this, List.getLast?_cons_cons, and_assoc]
theorem gl (u : List F2Letter) : (f2InvList u).getLast? = u.head?.map f2LetterInv := by
  simp only [f2InvList, List.map_reverse, List.getLast?_reverse, List.head?_map]
theorem iR : ∀ u : List F2Letter, isReduced u = true → isReduced (f2InvList u) = true
  | [], _ => rfl
  | y :: u, h => by
    have e : f2InvList (y :: u) = f2InvList u ++ [f2LetterInv y] := by simp only [f2InvList, List.reverse_cons, List.map_append, List.map_reverse, List.map_cons, List.map_nil]
    rw [e, sR, gl]; refine ⟨iR u (rc h), fun z hz => ?_⟩
    cases u with
    | nil => simp only [List.head?_nil, Option.map_none, reduceCtorEq] at hz
    | cons w u => simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hz <;> subst hz; have := rh h; intro e; rw [iv] at e; exact this e.symm
def fo : GroupOps F2 := ⟨fun u v => ⟨f2Reduce (u.1 ++ v.1), rR _⟩, ⟨[], rfl⟩, fun u => ⟨f2InvList u.1, iR u.1 u.2⟩⟩
theorem fG : IsGroup fo where
  mul_assoc a b c := Subtype.ext (by
    show f2Reduce (f2Reduce (a.1 ++ b.1) ++ c.1) = f2Reduce (a.1 ++ f2Reduce (b.1 ++ c.1))
    rw [rA c.1 (f2Reduce _), aF (rR _), List.foldr_append, rA (f2Reduce _) a.1, rr _ (rR _), rA c.1 b.1])
  one_mul a := Subtype.ext (rr _ a.2)
  mul_one a := Subtype.ext (by show f2Reduce (a.1 ++ []) = a.1; rw [List.append_nil]; exact rr _ a.2)
  inv_mul_cancel a := Subtype.ext (by show f2Reduce (f2InvList a.1 ++ a.1) = []; rw [rA, rF a.1]; exact iL rfl a.1)
  mul_inv_cancel a := Subtype.ext (by
    show f2Reduce (a.1 ++ f2InvList a.1) = []; rw [rA, rF]; have := iL (m := []) rfl (f2InvList a.1); rwa [ii] at this)
def J (l m : List F2Letter) : Int := match l.getLast?, m.head? with
  | some x, some y => brooksPairScore x y
  | _, _ => 0
theorem bA : ∀ l m : List F2Letter, brooksCount (l ++ m) = brooksCount l + brooksCount m + J l m
  | [], m => by simp only [List.nil_append, brooksCount, Int.zero_add, J, List.getLast?_nil, Int.add_zero]
  | [x], [] => by simp only [List.append_nil, brooksCount, Int.add_zero, J, List.getLast?_singleton, List.head?_nil]
  | [x], y :: m => by simp only [List.cons_append, List.nil_append, brooksCount, Int.zero_add, J, List.getLast?_singleton, List.head?_cons] <;> omega
  | x :: y :: l, m => by have := bA (y :: l) m; simp only [List.cons_append, J, brooksCount, List.getLast?_cons_cons] at this ⊢ <;> omega
theorem sc (x y : F2Letter) : brooksPairScore (f2LetterInv y) (f2LetterInv x) = -brooksPairScore x y := by
  cases x <;> cases y <;> rfl
theorem Jb (l m : List F2Letter) : -1 ≤ J l m ∧ J l m ≤ 1 := by
  unfold J; split
  · rename_i x y _ _; cases x <;> cases y <;> decide
  · decide
theorem bI : ∀ c : List F2Letter, brooksCount (f2InvList c) = -brooksCount c
  | [] => rfl
  | x :: c => by
    have e : f2InvList (x :: c) = f2InvList c ++ [f2LetterInv x] := by simp only [f2InvList, List.reverse_cons, List.map_append, List.map_reverse, List.map_cons, List.map_nil]
    rw [e, bA, bI c, show x :: c = [x] ++ c from rfl, bA [x] c]
    have : J (f2InvList c) [f2LetterInv x] = -J [x] c := by
      unfold J; rw [gl]; cases c <;> simp only [List.head?_nil, Option.map_none, List.head?_cons, List.getLast?_singleton, Int.neg_zero, Option.map_some, sc]
    rw [this]; show _ + 0 + _ = -(0 + _ + _); omega
theorem dc : ∀ u : List F2Letter, isReduced u = true → ∀ v : List F2Letter, ∃ u0 c v0,
    u = u0 ++ c ∧ v = f2InvList c ++ v0 ∧ u.foldr f2Cons v = u0 ++ v0
  | [], _, v => ⟨[], [], v, rfl, rfl, rfl⟩
  | y :: u', h, v => by
    obtain ⟨u0, c, v0, rfl, rfl, e⟩ := dc u' (rc h) v
    rw [List.foldr_cons, e]
    cases u0 with
    | cons y0 u1 =>
      refine ⟨y :: y0 :: u1, c, v0, rfl, rfl, ?_⟩
      rcases fcs y (y0 :: (u1 ++ v0)) with ⟨l', h1, _⟩ | h1
      · injection h1 with h1; exact absurd h1 (rh h)
      · exact h1
    | nil =>
      rcases fcs y v0 with ⟨l', rfl, h1⟩ | h1
      · exact ⟨[], y :: c, l', rfl, by simp only [f2InvList, List.map_reverse, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append], h1⟩
      · exact ⟨[y], c, v0, rfl, rfl, h1⟩
theorem ib (x d : Int) : absLe intOrdAbOps x d = (-d ≤ x ∧ x ≤ d) := rfl
theorem io (x y : Int) : osub intOrdAbOps x y = x - y := rfl
theorem ic {G : Type} (o : GroupOps G) (φ : G → Int) (g h : G) :
    coboundary o intOrdAbOps φ g h = φ g + φ h - φ (o.mul g h) := rfl
theorem bq : IsQuasimorphism fo intOrdAbOps (fun w => brooksCount w.val) := ⟨3, by show (0:Int) ≤ 3; decide, fun g h => by
  obtain ⟨u0, c, v0, e1, e2, e3⟩ := dc g.1 g.2 h.1
  rw [ib, ic]; show -3 ≤ brooksCount g.1 + brooksCount h.1 - brooksCount (f2Reduce (g.1 ++ h.1)) ∧
    brooksCount g.1 + brooksCount h.1 - brooksCount (f2Reduce (g.1 ++ h.1)) ≤ 3
  rw [rA, rr _ h.2, e3, e1, e2, bA, bA, bA, bI]
  have := Jb u0 c; have := Jb (f2InvList c) v0; have := Jb u0 v0; omega⟩
def cw : Nat → List F2Letter
  | 0 => []
  | n+1 => .a :: .b :: .aInv :: .bInv :: cw n
theorem cR : ∀ n, f2Reduce (cw n) = cw n
  | 0 => rfl
  | n+1 => by
    show f2Cons .a (f2Cons .b (f2Cons .aInv (f2Cons .bInv (f2Reduce (cw n))))) = _
    rw [cR n]; cases n <;> rfl
theorem cB : ∀ n, brooksCount (cw n) = n
  | 0 => rfl
  | n+1 => by
    cases n with
    | zero => rfl
    | succ m => have := cB (m+1); show 1 + (0 + (0 + (0 + brooksCount (cw (m+1))))) = _; omega
theorem cP : ∀ n, (gpow fo ⟨cw 1, rfl⟩ n).val = cw n
  | 0 => rfl
  | n+1 => by show f2Reduce (cw 1 ++ (gpow fo ⟨cw 1, rfl⟩ n).val) = _; rw [cP n]; exact cR (n+1)
theorem nc5 (k : Int) (hk : k ≠ 0) (h : F2 → Int) (hh : IsHom fo intOrdAbOps h) (B : Int)
    (hb : ∀ g : F2, -B ≤ k * brooksCount g.1 - h g ∧ k * brooksCount g.1 - h g ≤ B) : False := by
  have hm : ∀ g1 g2, h (fo.mul g1 g2) = h g1 + h g2 := hh
  have h1 : h fo.one = 0 := by
    have := hm fo.one fo.one; rw [show fo.mul fo.one fo.one = fo.one from rfl] at this; omega
  have hA := hm ⟨[.a], rfl⟩ ⟨[.aInv], rfl⟩; have hB := hm ⟨[.b], rfl⟩ ⟨[.bInv], rfl⟩
  have hC : h ⟨cw 1, rfl⟩ = h ⟨[.a], rfl⟩ + h ⟨[.b], rfl⟩ + (h ⟨[.aInv], rfl⟩ + h ⟨[.bInv], rfl⟩) := by
    rw [show (⟨cw 1, rfl⟩ : F2) = fo.mul (fo.mul ⟨[.a], rfl⟩ ⟨[.b], rfl⟩) (fo.mul ⟨[.aInv], rfl⟩ ⟨[.bInv], rfl⟩)
      from rfl, hm, hm, hm]
  rw [show fo.mul ⟨[.a], rfl⟩ ⟨[.aInv], rfl⟩ = fo.one from rfl] at hA
  rw [show fo.mul ⟨[.b], rfl⟩ ⟨[.bInv], rfl⟩ = fo.one from rfl] at hB
  have hP : ∀ n, h (gpow fo ⟨cw 1, rfl⟩ n) = 0 := fun n => by
    induction n with
    | zero => exact h1
    | succ n ih => rw [gpow, hm, ih]; omega
  have := hb (gpow fo ⟨cw 1, rfl⟩ (B.toNat + 1)); rw [cP, cB, hP] at this
  rcases Int.lt_or_gt_of_ne hk with h' | h'
  · have := Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (show (0:Int) ≤ ((B.toNat+1 : Nat) : Int) by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show (0:Int) ≤ ((B.toNat+1 : Nat) : Int) by omega)
    omega
theorem ia : IsOrdAbGrp intOrdAbOps where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg_cancel a := by show a + -a = 0; omega
  add_comm := Int.add_comm
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total
  add_le_add_left _ _ c h := Int.add_le_add_left h c
  archimedean x y hx hy h := by
    have nI : ∀ n : Nat, nsmul intOrdAbOps n x = n * x := fun n => by
      induction n with
      | zero => show (0:Int) = _; simp only [Int.cast_ofNat_Int, Int.zero_mul]
      | succ n ih => show x + nsmul intOrdAbOps n x = _; rw [ih]; grind
    have h2 : ((y.toNat + 1 : Nat) : Int) * x ≤ y := by have := h (y.toNat + 1); rw [nI] at this; exact this
    have hx' : (0:Int) ≤ x := hx
    have hy' : (0:Int) ≤ y := hy
    have : ¬ (1 ≤ x) := fun h1 => by
      have := Int.mul_le_mul_of_nonneg_left h1 (show (0:Int) ≤ ((y.toNat+1 : Nat) : Int) by omega)
      omega
    show x = 0; omega
def OI : OG := ⟨Int, intOrdAbOps, ia⟩
theorem p5 : ∃ ops : GroupOps F2,
      IsF2Ops ops ∧ IsGroup ops ∧ ¬ IsAbelian ops ∧
      IsQuasimorphism ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ CloseToHom ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ ComparisonKernelTrivial ops intOrdAbOps ∧
      (∀ k₁ k₂ : Int, k₁ ≠ k₂ →
        ¬ IsBoundedCoboundary ops intOrdAbOps
            (fun g h => (k₁ - k₂) * coboundary ops intOrdAbOps (fun w => brooksCount w.val) g h)) := by
  have nC : ¬ CloseToHom fo intOrdAbOps (fun w => brooksCount w.val) := fun ⟨h, hh, B, _, hb⟩ =>
    nc5 1 (by decide) h hh B fun g => by
      have : -B ≤ brooksCount g.1 - h g ∧ brooksCount g.1 - h g ≤ B := hb g; omega
  refine ⟨fo, ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩, fG, fun hc => ?_, bq, nC,
    fun hK => nC ((p1 fo fG OI).1 hK _ bq), fun k1 k2 hne ⟨b, ⟨B, _, hB⟩, hf⟩ => ?_⟩
  · have := congrArg Subtype.val (hc ⟨[.a], rfl⟩ ⟨[.b], rfl⟩); exact absurd this (by decide)
  · refine nc5 (k1 - k2) (by omega) (fun g => (k1 - k2) * brooksCount g.1 - b g) (fun g1 g2 => ?_) B
      fun g => by have := hB g; rw [ib] at this; omega
    have : (k1 - k2) * (brooksCount g1.1 + brooksCount g2.1 - brooksCount (fo.mul g1 g2).1) =
      b g1 + b g2 - b (fo.mul g1 g2) := hf g1 g2
    show (k1 - k2) * brooksCount (fo.mul g1 g2).1 - b (fo.mul g1 g2) =
      ((k1 - k2) * brooksCount g1.1 - b g1) + ((k1 - k2) * brooksCount g2.1 - b g2); grind
theorem p4 : IsOrdAbGrp intOrdAbOps ∧ IsGroup s3Ops ∧ ¬ IsAbelian s3Ops ∧
      HasBoundedExponent s3Ops ∧ ComparisonKernelTrivial s3Ops intOrdAbOps := by
  have hS : IsGroup s3Ops := ⟨fun a b c => by cases a <;> cases b <;> cases c <;> rfl,
    fun a => by cases a <;> rfl, fun a => by cases a <;> rfl, fun a => by cases a <;> rfl,
    fun a => by cases a <;> rfl⟩
  have hE : HasBoundedExponent s3Ops := ⟨6, by decide, fun g => by cases g <;> rfl⟩
  exact ⟨ia, hS, fun h => absurd (h .r .s) (by decide), hE, (p2 s3Ops hS OI).2 hE⟩
theorem main' : type_of% @OMA.S_mo_338000.main :=
  ⟨fun Gops Vops hG hV => p1 Gops hG ⟨_, Vops, hV⟩, fun Gops Vops hG hV => p2 Gops hG ⟨_, Vops, hV⟩,
   fun Gops Vops hG hV => p3 Gops hG ⟨_, Vops, hV⟩, p4, p5⟩
end OMA.S_mo_338000.P
theorem OMA.solution : type_of% @OMA.S_mo_338000.main := OMA.S_mo_338000.P.main'
