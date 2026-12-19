import OMAStatements.S_mo_511026
import Mathlib

namespace OMA.S_mo_511026.D166P

section Gen

variable {R : Type} [Ring R]

theorem z6N {X Y : CochainComplex R} {f g : ChainMap X Y}
    (hh : ∀ i x, f.f i x = g.f i x) : f = g := by
  obtain ⟨f1, c1⟩ := f
  obtain ⟨f2, c2⟩ := g
  have e : f1 = f2 := funext fun i => LinearMap.ext (hh i)
  subst e
  rfl

theorem z6G {X Y : CochainComplex R} {f g : ChainMap X Y} {H1 H2 : ChainHomotopy f g}
    (hh : ∀ i j (hji : j + 1 = i) x, H1.h i j hji x = H2.h i j hji x) : H1 = H2 := by
  obtain ⟨h1, c1⟩ := H1
  obtain ⟨h2, c2⟩ := H2
  have e : h1 = h2 :=
    funext fun i => funext fun j => funext fun hji => LinearMap.ext (hh i j hji)
  subst e
  rfl

theorem z6l (X : CochainComplex R) {a : ℤ} (e : a = a) (x : X.obj a) :
    castObj X e x = x := rfl

theorem z6h (X : CochainComplex R) {a b c : ℤ} (e1 : a = b) (e2 : b = c)
    (x : X.obj a) : castObj X e2 (castObj X e1 x) = castObj X (e1.trans e2) x := by
  subst e1
  subst e2
  rfl

theorem z6k (X : CochainComplex R) {a b : ℤ} (e1 : a = b) (e2 : b = a)
    (x : X.obj a) : castObj X e2 (castObj X e1 x) = x := by
  subst e1
  rfl

theorem z6f (X : CochainComplex R) {a b b' : ℤ} (e : b = b') (h : a + 1 = b)
    (h' : a + 1 = b') (x : X.obj a) : castObj X e (X.d a b h x) = X.d a b' h' x := by
  subst e
  rfl

theorem z6e (X : CochainComplex R) {a a' b : ℤ} (e : a = a') (h : a + 1 = b)
    (h' : a' + 1 = b) (x : X.obj a) : X.d a' b h' (castObj X e x) = X.d a b h x := by
  subst e
  rfl

theorem z6E {X Y : CochainComplex R} (g : ChainMap X Y) {a b : ℤ} (e : a = b)
    (x : X.obj a) : g.f b (castObj X e x) = castObj Y e (g.f a x) := by
  subst e
  rfl

theorem z6y {A B : CochainComplex R} (f : ChainMap A B) (a b : ℤ) (h : a + 1 = b)
    (p : B.obj a × A.obj (a + 1)) :
    (cofib f).d a b h p = (B.d a b h p.1 + f.f b (castObj A h p.2),
      -A.d (a + 1) (b + 1) (by omega) p.2) := by
  subst h
  rfl

theorem z6yo {A B : CochainComplex R} (f : ChainMap A B) (a b : ℤ) (h : a + 1 = b)
    (p : (cofib f).obj a) :
    (cofib f).d a b h p = ((B.d a b h p.1 + f.f b (castObj A h p.2),
      -A.d (a + 1) (b + 1) (by omega) p.2) : B.obj b × A.obj (b + 1)) := by
  subst h
  rfl

theorem z7f (i : ℤ) (x : (zeroComplex R).obj i) : x = 0 :=
  funext fun e => e.elim

def z7d {X X' Y : CochainComplex R} (e : ChainIso X X') :
    ChainMap X Y ≃ ChainMap X' Y where
  toFun g := compChainMap g e.invFun
  invFun g := compChainMap g e.toFun
  left_inv g := z6N fun i x => by
    show g.f i (e.invFun.f i (e.toFun.f i x)) = g.f i x
    rw [e.left_inv]
  right_inv g := z6N fun i x => by
    show g.f i (e.toFun.f i (e.invFun.f i x)) = g.f i x
    rw [e.right_inv]

def z7h {X Y : CochainComplex R} (e : ChainMap X Y) (g : ∀ i, Y.obj i →ₗ[R] X.obj i)
    (hl : ∀ i x, g i (e.f i x) = x) (hr : ∀ i y, e.f i (g i y) = y) : ChainIso X Y where
  toFun := e
  invFun := ⟨g, fun i j h y => by
    rw [← hl j (X.d i j h (g i y)), ← e.comm i j h (g i y), hr i y]⟩
  left_inv := hl
  right_inv := hr

end Gen

section Signs

theorem z6p (i : ℤ) : koszulSign i = 1 ∨ koszulSign i = -1 := by
  unfold koszulSign
  split_ifs <;> simp

theorem z6x (i : ℤ) : koszulSign (i + 1) = -koszulSign i := by
  unfold koszulSign
  split_ifs <;> omega

theorem z6t (i : ℤ) : koszulSign (i - 1) = -koszulSign i := by
  unfold koszulSign
  split_ifs <;> omega

theorem z6O (i : ℤ) : koszulSign (-i) = koszulSign i := by
  unfold koszulSign
  split_ifs <;> omega

theorem z6K (a b : ℤ) : koszulSign (a + b) = koszulSign a * koszulSign b := by
  unfold koszulSign
  split_ifs <;> omega

theorem z6D : koszulSign 1 = -1 := by
  unfold koszulSign
  decide

theorem z6X : koszulSign (-1) = -1 := by
  unfold koszulSign
  decide

theorem z6a (i : ℤ) {M : Type} [AddCommGroup M] {x : M}
    (h : (-koszulSign i) • x = 0) : x = 0 := by
  rcases z6p i with hk | hk <;> rw [hk] at h <;> simpa using h

theorem z6c (i : ℤ) {M : Type} [AddCommGroup M] {x : M}
    (h : koszulSign i • x = 0) : x = 0 := by
  rcases z6p i with hk | hk <;> rw [hk] at h <;> simpa using h

theorem z6Q (i : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    (-koszulSign i) • (-koszulSign i) • x = x := by
  rcases z6p i with hk | hk <;> rw [hk] <;> simp

theorem z6I (i : ℤ) {M : Type} [AddCommGroup M] (x : M) :
    koszulSign i • koszulSign i • x = x := by
  rcases z6p i with hk | hk <;> rw [hk] <;> simp

end Signs

section Balls

variable {k : Type} [CommRing k]

def z7r (m i : ℤ) : (sphereComplex k m).obj i :=
  show PLift (i + m = 0) → k from fun _ => 1

def z7A {m i : ℤ} (c : (sphereComplex k m).obj i) (h : i + m = 0) : k :=
  (show PLift (i + m = 0) → k from c) ⟨h⟩

theorem z6F {m i : ℤ} (c c' : (sphereComplex k m).obj i) (h : i + m = 0) :
    z7A (c + c') h = z7A c h + z7A c' h := rfl

theorem z6w {m i : ℤ} (a : k) (c : (sphereComplex k m).obj i) (h : i + m = 0) :
    z7A (a • c) h = a * z7A c h := rfl

theorem z6J {m i : ℤ} (h : i + m = 0) : z7A (z7r (k := k) m i) h = 1 := rfl

theorem z6o {m i : ℤ} (h : ¬ i + m = 0) (x : (sphereComplex k m).obj i) : x = 0 :=
  funext fun p => absurd p.down h

theorem z6g {m i : ℤ} (h : i + m = 0) (x : (sphereComplex k m).obj i) :
    x = z7A x h • z7r m i := by
  funext p
  exact (mul_one (z7A x h)).symm

theorem z6C {m i : ℤ} (h : i + m = 0) {M : Type} [AddCommGroup M] [Module k M]
    (L : (sphereComplex k m).obj i →ₗ[k] M) (x : (sphereComplex k m).obj i) :
    L x = z7A x h • L (z7r m i) :=
  (congrArg L (z6g h x)).trans (map_smul L _ _)

def z7q {m i : ℤ} (hi : i + m = 0) : (sphereComplex k m).obj i →ₗ[k] k where
  toFun x := z7A x hi
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def z7l (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) (φ : X.obj i →ₗ[k] k) (j : ℤ) :
    X.obj j →ₗ[k] (sphereComplex k m).obj j where
  toFun x := show PLift (j + m = 0) → k from
    fun p => φ (castObj X (show j = i by have := p.down; omega) x)
  map_add' x y := by
    funext p
    show φ (castObj X _ (x + y)) = φ (castObj X _ x) + φ (castObj X _ y)
    rw [map_add, map_add]
  map_smul' c x := by
    funext p
    show φ (castObj X _ (c • x)) = c * φ (castObj X _ x)
    rw [map_smul, map_smul, smul_eq_mul]

def z6v (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) :
    ChainMap X (sphereComplex k m) ≃
      {φ : X.obj i →ₗ[k] k // ∀ (a : ℤ) (h : a + 1 = i) (x : X.obj a), φ (X.d a i h x) = 0} where
  toFun ω := ⟨(z7q hi).comp (ω.f i), fun a h x => by
    show z7A (ω.f i (X.d a i h x)) hi = 0
    rw [← ω.comm a i h x]
    rfl⟩
  invFun φ := ⟨z7l X hi φ.1, fun a b h x => by
    funext p
    have e : b = i := by have := p.down; omega
    show (0 : k) = φ.1 (castObj X e (X.d a b h x))
    rw [z6f X e h (by omega)]
    exact (φ.2 a _ x).symm⟩
  left_inv ω := by
    apply z6N
    intro j x
    funext p
    have e : j = i := by have := p.down; omega
    subst e
    rfl
  right_inv φ := Subtype.ext (LinearMap.ext fun x => rfl)

def z7w (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) (x : X.obj i) (j : ℤ) :
    (sphereComplex k m).obj j →ₗ[k] X.obj j where
  toFun c := if hj : j = i then z7A c (by rw [hj]; exact hi) • castObj X hj.symm x else 0
  map_add' c c' := by
    split_ifs with hj
    · rw [z6F, add_smul]
    · rw [add_zero]
  map_smul' a c := by
    split_ifs with hj
    · rw [z6w, mul_smul, RingHom.id_apply]
    · rw [smul_zero]

theorem z6r (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) (x : X.obj i)
    (c : (sphereComplex k m).obj i) : z7w X hi x i c = z7A c hi • x := by
  show (if hj : i = i then z7A c _ • castObj X hj.symm x else 0) = z7A c hi • x
  rw [dif_pos rfl]
  rfl

theorem z6L (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) (x : X.obj i) {j : ℤ}
    (hj : j ≠ i) (c : (sphereComplex k m).obj j) : z7w X hi x j c = 0 := by
  show (if hj : j = i then z7A c _ • castObj X hj.symm x else 0) = 0
  rw [dif_neg hj]

theorem z6s (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) (x : X.obj i) :
    z7w X hi x i (z7r m i) = x := by
  rw [z6r, z6J, one_smul]

def z6H (X : CochainComplex k) {m i : ℤ} (hi : i + m = 0) :
    ChainMap (sphereComplex k m) X ≃
      {x : X.obj i // ∀ (j : ℤ) (h : i + 1 = j), X.d i j h x = 0} where
  toFun ξ := ⟨ξ.f i (z7r m i), fun j h => by
    rw [ξ.comm i j h (z7r m i)]
    exact map_zero (ξ.f j)⟩
  invFun x := ⟨z7w X hi x.1, fun a b h c => by
    have h0 : (sphereComplex k m).d a b h c = 0 := rfl
    rw [h0, map_zero]
    by_cases ha : a = i
    · subst ha
      rw [z6r, map_smul, x.2 b h, smul_zero]
    · rw [z6L X hi x.1 ha, map_zero]⟩
  left_inv ξ := by
    apply z6N
    intro j c
    by_cases hj : j = i
    · subst hj
      try dsimp only
      rw [z6r, z6C hi (ξ.f _) c]
    · rw [show c = 0 from z6o (by omega) c, map_zero, map_zero]
  right_inv x := by
    apply Subtype.ext
    show z7w X hi x.1 i (z7r m i) = x.1
    exact z6s X hi x.1

theorem z6q {X Y : CochainComplex k} (F : ChainMap X Y) {m i : ℤ} (hi : i + m = 0)
    (x : {x : X.obj i // ∀ (j : ℤ) (h : i + 1 = j), X.d i j h x = 0}) :
    (compChainMap F ((z6H X hi).symm x)).f i (z7r m i) = F.f i x.1 := by
  show F.f i (z7w X hi x.1 i (z7r m i)) = F.f i x.1
  rw [z6s]

def z7k (Y : CochainComplex k) {m i i' : ℤ} (hi : i + m = 0) (hi' : i' + 1 = i)
    (y : Y.obj i') (a b : ℤ) (hba : b + 1 = a) : (sphereComplex k m).obj a →ₗ[k] Y.obj b where
  toFun c := if ha : a = i then
      z7A c (by rw [ha]; exact hi) • castObj Y (show i' = b by omega) y else 0
  map_add' c c' := by
    split_ifs with ha
    · rw [z6F, add_smul]
    · rw [add_zero]
  map_smul' r c := by
    split_ifs with ha
    · rw [z6w, mul_smul, RingHom.id_apply]
    · rw [smul_zero]

theorem z6i (Y : CochainComplex k) {m i i' : ℤ} (hi : i + m = 0) (hi' : i' + 1 = i)
    (y : Y.obj i') (h : i' + 1 = i) (c : (sphereComplex k m).obj i) :
    z7k Y hi hi' y i i' h c = z7A c hi • y := by
  show (if ha : i = i then z7A c _ • castObj Y _ y else 0) = z7A c hi • y
  rw [dif_pos rfl]
  rfl

theorem z6A (Y : CochainComplex k) {m i i' : ℤ} (hi : i + m = 0) (hi' : i' + 1 = i)
    (y : Y.obj i') {a b : ℤ} (hba : b + 1 = a) (ha : a ≠ i) (c : (sphereComplex k m).obj a) :
    z7k Y hi hi' y a b hba c = 0 := by
  show (if ha : a = i then z7A c _ • castObj Y _ y else 0) = 0
  rw [dif_neg ha]

def z6B {Y : CochainComplex k} {m i i' : ℤ} (hi : i + m = 0) (hi' : i' + 1 = i)
    (g : ChainMap (sphereComplex k m) Y) :
    ChainHomotopy g (zeroChainMap _ _) ≃
      {y : Y.obj i' // g.f i (z7r m i) = Y.d i' i hi' y} where
  toFun H := ⟨H.h i i' hi' (z7r m i), by
    have e := H.homotopy i i' (i + 1) hi' rfl (z7r m i)
    have h1 : (zeroChainMap (sphereComplex k m) Y).f i (z7r m i) = 0 := rfl
    have h2 : (sphereComplex k m).d i (i + 1) rfl (z7r m i) = 0 := rfl
    rw [h1, h2, map_zero, sub_zero, add_zero] at e
    exact e⟩
  invFun y := ⟨z7k Y hi hi' y.1, fun a b l hba hal c => by
    have h2 : (sphereComplex k m).d a l hal c = 0 := rfl
    have h1 : (zeroChainMap (sphereComplex k m) Y).f a c = 0 := rfl
    rw [h1, h2, map_zero, sub_zero, add_zero]
    by_cases ha : a = i
    · subst ha
      have hb : b = i' := by omega
      subst hb
      rw [z6i, map_smul, ← y.2, z6C hi (g.f _) c]
    · rw [z6A Y hi hi' y.1 hba ha, map_zero,
        show c = 0 from z6o (by omega) c, map_zero]⟩
  left_inv H := by
    apply z6G
    intro a b hba c
    by_cases ha : a = i
    · subst ha
      have hb : b = i' := by omega
      subst hb
      try dsimp only
      rw [z6i, z6C hi (H.h _ _ hba) c]
    · rw [show c = 0 from z6o (by omega) c, map_zero, map_zero]
  right_inv y := by
    apply Subtype.ext
    show z7k Y hi hi' y.1 i i' hi' (z7r m i) = y.1
    rw [z6i, z6J, one_smul]

end Balls

section Items

variable {k : Type} [CommRing k]

theorem z6d {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : M × N →ₗ[k] k) (u : M) (v : N) : φ (u, v) = φ (u, 0) + φ (0, v) := by
  rw [← map_add]
  congr 1
  ext <;> simp

theorem z6m {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : M × N →ₗ[k] k) (u : M) (v : N) : φ (u, -v) = φ (u, 0) - φ (0, v) := by
  rw [z6d φ u (-v), sub_eq_add_neg, ← map_neg]
  congr 2
  ext <;> simp

theorem z6b (X : CochainComplex k) (i j : ℤ) (h : i + 1 = j)
    (φ : X.obj (-i) →ₗ[k] k) :
    (dualComplex X).d i j h φ = 0 ↔ ∀ x : X.obj (-j), φ (X.d (-j) (-i) (by omega) x) = 0 := by
  constructor
  · intro H x
    have H2 := LinearMap.congr_fun H x
    change (-koszulSign i) • φ (X.d (-j) (-i) _ x) = 0 at H2
    exact z6a i H2
  · intro H
    refine LinearMap.ext fun x => ?_
    show (-koszulSign i) • φ (X.d (-j) (-i) _ x) = 0
    rw [H x, smul_zero]

theorem z6n (X : CochainComplex k) (m p : ℤ) (φ : X.obj (-p + m) →ₗ[k] k) :
    (∀ (a : ℤ) (h : a + 1 = -p) (x : (shiftComplex X m).obj a),
        φ ((shiftComplex X m).d a (-p) h x) = 0) ↔
      (∀ (a : ℤ) (h : a + 1 = -p + m) (x : X.obj a), φ (X.d a (-p + m) h x) = 0) := by
  constructor
  · intro H a h x
    obtain ⟨b, rfl⟩ : ∃ b, a = b + m := ⟨a - m, by omega⟩
    have H2 := H b (by omega) x
    change φ (koszulSign m • X.d (b + m) (-p + m) _ x) = 0 at H2
    rw [map_zsmul] at H2
    exact z6c m H2
  · intro H a h x
    change φ (koszulSign m • X.d (a + m) (-p + m) _ x) = 0
    rw [map_zsmul, H (a + m) (by omega) x, smul_zero]

def z6z (X : CochainComplex k) (m p q : ℤ) (hq : q = p - m) :
    ChainMap (shiftComplex X m) (sphereComplex k p) ≃ ChainMap X (sphereComplex k q) := by
  subst hq
  exact (z6v (shiftComplex X m) (show -p + p = 0 by omega)).trans
    ((Equiv.subtypeEquivRight (z6n X m p)).trans
      (z6v X (show -p + m + (p - m) = 0 by omega)).symm)

theorem z6M (A : CochainComplex k) (n : ℤ) (ψ : A.obj (-(-n)) →ₗ[k] k) :
    (∀ (a : ℤ) (h : a + 1 = -(-n)) (x : A.obj a), ψ (A.d a (-(-n)) h x) = 0) ↔
      (∀ (j : ℤ) (h : -n + 1 = j), (dualComplex A).d (-n) j h ψ = 0) := by
  constructor
  · intro H j h
    exact (z6b A (-n) j h ψ).2 fun x => H (-j) _ x
  · intro H a h x
    obtain ⟨c, rfl⟩ : ∃ c, a = -c := ⟨-a, by omega⟩
    exact (z6b A (-n) c (by omega) ψ).1 (H c (by omega)) x

def z7v (A : CochainComplex k) (n : ℤ) :
    ChainMap A (sphereComplex k (-n)) ≃ ChainMap (sphereComplex k n) (dualComplex A) :=
  (z6v A (show -(-n) + -n = 0 by omega)).trans
    ((Equiv.subtypeEquivRight (z6M A n)).trans
      (z6H (dualComplex A) (show -n + n = 0 by omega)).symm)

def z7i {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    (Σ ξ : ChainMap (sphereComplex k n) (dualComplex B),
      ChainHomotopy (compChainMap (dualMap f) ξ)
        (zeroChainMap (sphereComplex k n) (dualComplex A))) ≃
    Σ x : {ψ : (dualComplex B).obj (-n) //
        ∀ (j : ℤ) (h : -n + 1 = j), (dualComplex B).d (-n) j h ψ = 0},
      {z : (dualComplex A).obj (-n - 1) //
        (compChainMap (dualMap f) ((z6H (dualComplex B) (show -n + n = 0 by omega)).symm x)).f
            (-n) (z7r n (-n)) =
          (dualComplex A).d (-n - 1) (-n) (by omega) z} :=
  (Equiv.sigmaCongrLeft' (β := fun ξ => ChainHomotopy (compChainMap (dualMap f) ξ)
      (zeroChainMap (sphereComplex k n) (dualComplex A)))
    (z6H (dualComplex B) (show -n + n = 0 by omega))).trans
  (Equiv.sigmaCongrRight fun x =>
    z6B (show -n + n = 0 by omega) (show -n - 1 + 1 = -n by omega) _)

def z7o {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    {φ : B.obj (-(-n)) × A.obj (-(-n) + 1) →ₗ[k] k //
        ∀ (a : ℤ) (h : a + 1 = -(-n)) (p : (cofib f).obj a), φ ((cofib f).d a (-(-n)) h p) = 0} ≃
    Σ x : {ψ : B.obj (-(-n)) →ₗ[k] k //
        ∀ (j : ℤ) (h : -n + 1 = j), (dualComplex B).d (-n) j h ψ = 0},
      {z : A.obj (-(-n - 1)) →ₗ[k] k //
        (compChainMap (dualMap f) ((z6H (dualComplex B) (show -n + n = 0 by omega)).symm x)).f
            (-n) (z7r n (-n)) =
          (dualComplex A).d (-n - 1) (-n) (by omega) z} where
  toFun φ := ⟨⟨φ.1.comp (LinearMap.inl k (B.obj (-(-n))) (A.obj (-(-n) + 1))), fun j h => by
      refine (z6b B (-n) j h _).2 fun y => ?_
      have H := φ.2 (-j) (by omega) ((y, 0) : B.obj (-j) × A.obj (-j + 1))
      simp only [z6y, map_zero, add_zero, neg_zero] at H
      exact H⟩,
    ⟨(-koszulSign (-n - 1)) •
        (φ.1.comp (LinearMap.inr k (B.obj (-(-n))) (A.obj (-(-n) + 1)))).comp
          (castObj A (show -(-n - 1) = -(-n) + 1 by omega)), by
      refine (z6q (dualMap f) _ _).trans ?_
      refine LinearMap.ext fun y => ?_
      show φ.1 (f.f (-(-n)) y, 0) = (-koszulSign (-n - 1)) • ((-koszulSign (-n - 1)) •
        φ.1 (0, castObj A _ (A.d (-(-n)) (-(-n - 1)) _ y)))
      rw [z6Q, z6f A _ _ (show -(-n) + 1 = -(-n) + 1 from rfl)]
      have H := φ.2 (-(-n) - 1) (by omega)
        ((0, castObj A (show -(-n) = -(-n) - 1 + 1 by omega) y) :
          B.obj (-(-n) - 1) × A.obj (-(-n) - 1 + 1))
      rw [z6y] at H
      simp only [map_zero, zero_add, z6k] at H
      rw [z6e A _ (show -(-n) + 1 = -(-n) + 1 from rfl), z6m] at H
      exact sub_eq_zero.mp H⟩⟩
  invFun xz := ⟨LinearMap.coprod xz.1.1 ((-koszulSign (-n - 1)) •
      xz.2.1.comp (castObj A (show -(-n) + 1 = -(-n - 1) by omega))), fun a h p => by
    obtain ⟨c, rfl⟩ : ∃ c, a = -c := ⟨-a, by omega⟩
    have T1 : xz.1.1 (B.d (-c) (-(-n)) h p.1) = 0 :=
      (z6b B (-n) c (by omega) xz.1.1).1 (xz.1.2 c (by omega)) p.1
    have T2 := LinearMap.congr_fun ((z6q (dualMap f) (show -n + n = 0 by omega) xz.1).symm.trans
      xz.2.2) (castObj A h p.2)
    change xz.1.1 (f.f (-(-n)) (castObj A h p.2)) =
      (-koszulSign (-n - 1)) • xz.2.1 (A.d (-(-n)) (-(-n - 1)) _ (castObj A h p.2)) at T2
    rw [z6e A h (show -c + 1 + 1 = -(-n - 1) by omega)] at T2
    rw [z6yo]
    simp only [LinearMap.coprod_apply, map_add, map_neg, LinearMap.smul_apply,
      LinearMap.comp_apply]
    rw [T1, zero_add, T2, z6f A _ _ (show -c + 1 + 1 = -(-n - 1) by omega),
      add_neg_cancel]⟩
  left_inv φ := by
    apply Subtype.ext
    refine LinearMap.ext fun p => ?_
    obtain ⟨b, a⟩ := p
    show φ.1 (b, 0) + (-koszulSign (-n - 1)) • ((-koszulSign (-n - 1)) •
      φ.1 (0, castObj A _ (castObj A _ a))) = φ.1 (b, a)
    rw [z6Q, z6k]
    exact (z6d φ.1 b a).symm
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    refine Sigma.subtype_ext (Subtype.ext ?_) ?_
    · refine LinearMap.ext fun y => ?_
      show x y + (-koszulSign (-n - 1)) • z (castObj A _ 0) = x y
      rw [map_zero, map_zero, smul_zero, add_zero]
    · refine LinearMap.ext fun y => ?_
      show (-koszulSign (-n - 1)) • (x 0 + (-koszulSign (-n - 1)) •
        z (castObj A _ (castObj A _ y))) = z y
      rw [map_zero, zero_add, z6Q, z6k]

def z7y {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    ChainMap (cofib f) (sphereComplex k (-n)) ≃
      Σ ξ : ChainMap (sphereComplex k n) (dualComplex B),
        ChainHomotopy (compChainMap (dualMap f) ξ)
          (zeroChainMap (sphereComplex k n) (dualComplex A)) :=
  (z6v (cofib f) (show -(-n) + -n = 0 by omega)).trans
    ((z7o f n).trans (z7i f n).symm)

def z7u {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    (Σ η : ChainMap (sphereComplex k (n - 1)) A,
      ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B)) ≃
    Σ x : {a : A.obj (-n + 1) // ∀ (j : ℤ) (h : -n + 1 + 1 = j), A.d (-n + 1) j h a = 0},
      {z : B.obj (-n) //
        (compChainMap f ((z6H A (show -n + 1 + (n - 1) = 0 by omega)).symm x)).f
            (-n + 1) (z7r (n - 1) (-n + 1)) = B.d (-n) (-n + 1) rfl z} :=
  (Equiv.sigmaCongrLeft' (β := fun η => ChainHomotopy (compChainMap f η)
      (zeroChainMap (sphereComplex k (n - 1)) B))
    (z6H A (show -n + 1 + (n - 1) = 0 by omega))).trans
  (Equiv.sigmaCongrRight fun x =>
    z6B (show -n + 1 + (n - 1) = 0 by omega) (show -n + 1 = -n + 1 from rfl) _)

def z7t {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    {p : B.obj (-n) × A.obj (-n + 1) //
        ∀ (j : ℤ) (h : -n + 1 = j), (cofib f).d (-n) j h p = 0} ≃
    Σ x : {a : A.obj (-n + 1) // ∀ (j : ℤ) (h : -n + 1 + 1 = j), A.d (-n + 1) j h a = 0},
      {z : B.obj (-n) //
        (compChainMap f ((z6H A (show -n + 1 + (n - 1) = 0 by omega)).symm x)).f
            (-n + 1) (z7r (n - 1) (-n + 1)) = B.d (-n) (-n + 1) rfl z} where
  toFun p := ⟨⟨p.1.2, fun j h => by
      subst h
      have H := congrArg Prod.snd (p.2 (-n + 1) rfl)
      rw [z6y] at H
      exact neg_eq_zero.mp H⟩,
    ⟨-p.1.1, by
      refine (z6q f _ _).trans ?_
      rw [map_neg]
      have H := congrArg Prod.fst (p.2 (-n + 1) rfl)
      rw [z6y] at H
      change B.d (-n) (-n + 1) rfl p.1.1 + f.f (-n + 1) (castObj A rfl p.1.2) = 0 at H
      rw [z6l] at H
      exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans H)⟩⟩
  invFun xz := ⟨((-xz.2.1, xz.1.1) : B.obj (-n) × A.obj (-n + 1)), fun j h => by
    subst h
    have hz := (z6q f (show -n + 1 + (n - 1) = 0 by omega) xz.1).symm.trans xz.2.2
    rw [z6y]
    refine Prod.ext ?_ ?_
    · show B.d (-n) (-n + 1) rfl (-xz.2.1) + f.f (-n + 1) (castObj A rfl xz.1.1) = 0
      rw [z6l, map_neg, hz, neg_add_cancel]
    · show -A.d (-n + 1) (-n + 1 + 1) _ xz.1.1 = 0
      rw [xz.1.2 _ _, neg_zero]⟩
  left_inv p := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨z, hz⟩⟩
    exact Sigma.subtype_ext rfl (neg_neg z)

def z7s {A B : CochainComplex k} (f : ChainMap A B) (n : ℤ) :
    ChainMap (sphereComplex k n) (cofib f) ≃
      Σ η : ChainMap (sphereComplex k (n - 1)) A,
        ChainHomotopy (compChainMap f η) (zeroChainMap (sphereComplex k (n - 1)) B) :=
  (z6H (cofib f) (show -n + n = 0 by omega)).trans ((z7t f n).trans (z7u f n).symm)

end Items

section Isos

variable {k : Type} [CommRing k]

def z7C {X : CochainComplex k} {i : ℤ} (ψ : (dualComplex X).obj i) : X.obj (-i) →ₗ[k] k := ψ

theorem z6j (X : CochainComplex k) {a b : ℤ} (e : a = b) (ψ : (dualComplex X).obj a)
    (y : X.obj (-b)) :
    z7C (castObj (dualComplex X) e ψ) y = z7C ψ (castObj X (show -b = -a by omega) y) := by
  subst e
  rfl

def z7b {A B : CochainComplex k} (f : ChainMap A B) :
    ChainMap (fib f) (shiftComplex (cofib f) (-1)) where
  f i := (LinearMap.fst k (B.obj (i - 1)) (A.obj i)).prod
    ((castObj A (show i = i + -1 + 1 by omega)).comp (LinearMap.snd k (B.obj (i - 1)) (A.obj i)))
  comm i j h p := by
    refine Prod.ext ?_ ?_
    · show (koszulSign (-1) • (cofib f).d (i + -1) (j + -1) (by omega)
          ((p.1, castObj A (show i = i + -1 + 1 by omega) p.2) :
            B.obj (i + -1) × A.obj (i + -1 + 1))).1 =
        -B.d (i + -1) (j + -1) (by omega) p.1 - castObj B (show i = j + -1 by omega) (f.f i p.2)
      rw [z6y, z6X]
      show (-1 : ℤ) • (B.d (i + -1) (j + -1) _ p.1 +
          f.f (j + -1) (castObj A _ (castObj A (show i = i + -1 + 1 by omega) p.2))) = _
      rw [neg_one_zsmul, z6h, z6E, neg_add]
      exact (sub_eq_add_neg _ _).symm
    · show (koszulSign (-1) • (cofib f).d (i + -1) (j + -1) (by omega)
          ((p.1, castObj A (show i = i + -1 + 1 by omega) p.2) :
            B.obj (i + -1) × A.obj (i + -1 + 1))).2 =
        castObj A (show j = j + -1 + 1 by omega) (A.d i j h p.2)
      rw [z6y, z6X]
      show (-1 : ℤ) • (-A.d (i + -1 + 1) (j + -1 + 1) _
          (castObj A (show i = i + -1 + 1 by omega) p.2)) = _
      rw [neg_one_zsmul, neg_neg, z6e A _ (show i + 1 = j + -1 + 1 by omega),
        z6f A _ h (show i + 1 = j + -1 + 1 by omega)]

def z6W {A B : CochainComplex k} (f : ChainMap A B) :
    ChainIso (fib f) (shiftComplex (cofib f) (-1)) :=
  z7h (z7b f)
    (fun i => (LinearMap.fst k (B.obj (i + -1)) (A.obj (i + -1 + 1))).prod
      ((castObj A (show i + -1 + 1 = i by omega)).comp
        (LinearMap.snd k (B.obj (i + -1)) (A.obj (i + -1 + 1)))))
    (fun i p => Prod.ext rfl (z6k A _ _ _))
    (fun i p => Prod.ext rfl (z6k A _ _ _))

def z6Z (A : CochainComplex k) (m : ℤ) :
    ChainMap (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) where
  f i := koszulSign (m * i) •
    LinearMap.lcomp k k (castObj A (show -(i + -m) = -i + m by omega))
  comm i j h := by
    subst h
    intro (φ : A.obj (-i + m) →ₗ[k] k)
    refine LinearMap.ext fun y => ?_
    show koszulSign (-m) • ((-koszulSign (i + -m)) • (koszulSign (m * i) •
        φ (castObj A (show -(i + -m) = -i + m by omega)
          (A.d (-(i + 1 + -m)) (-(i + -m)) (by omega) y)))) =
      koszulSign (m * (i + 1)) • ((-koszulSign i) •
        φ (koszulSign m • A.d (-(i + 1) + m) (-i + m) (by omega)
          (castObj A (show -(i + 1 + -m) = -(i + 1) + m by omega) y)))
    rw [map_zsmul, z6f A _ _ (show -(i + 1 + -m) + 1 = -i + m by omega),
      z6e A _ (show -(i + 1 + -m) + 1 = -i + m by omega)]
    rw [z6O, z6K, z6O, show m * (i + 1) = m * i + m by ring, z6K]
    simp only [smul_smul]
    congr 1
    ring

def z7a (A : CochainComplex k) (m : ℤ) :
    ChainIso (dualComplex (shiftComplex A m)) (shiftComplex (dualComplex A) (-m)) :=
  z7h (z6Z A m)
    (fun i => koszulSign (m * i) •
      LinearMap.lcomp k k (castObj A (show -i + m = -(i + -m) by omega)))
    (fun i (φ : A.obj (-i + m) →ₗ[k] k) => LinearMap.ext fun (y : A.obj (-i + m)) => by
      show koszulSign (m * i) • (koszulSign (m * i) • φ (castObj A _ (castObj A _ y))) = φ y
      rw [z6k, z6I])
    (fun i (ψ : A.obj (-(i + -m)) →ₗ[k] k) => LinearMap.ext fun y => by
      show koszulSign (m * i) • (koszulSign (m * i) • ψ (castObj A _ (castObj A _ y))) = ψ y
      rw [z6k, z6I])

def z7g (A B : CochainComplex k) (i : ℤ) :
    (B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) →ₗ[k]
      (A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k) :=
  ((-koszulSign i) • LinearMap.lcomp k k ((LinearMap.inr k (B.obj (-i)) (A.obj (-i + 1))).comp
      (castObj A (show -(i - 1) = -i + 1 by omega)))).prod
    (LinearMap.lcomp k k (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1))))

def z6P (A B : CochainComplex k) (i : ℤ) :
    (A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k) →ₗ[k]
      (B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) :=
  (LinearMap.lcomp k k (LinearMap.fst k (B.obj (-i)) (A.obj (-i + 1)))).comp
      (LinearMap.snd k (A.obj (-(i - 1)) →ₗ[k] k) (B.obj (-i) →ₗ[k] k)) +
    ((-koszulSign i) • LinearMap.lcomp k k ((castObj A (show -i + 1 = -(i - 1) by omega)).comp
      (LinearMap.snd k (B.obj (-i)) (A.obj (-i + 1))))).comp
      (LinearMap.fst k (A.obj (-(i - 1)) →ₗ[k] k) (B.obj (-i) →ₗ[k] k))

def z6U {A B : CochainComplex k} (f : ChainMap A B) :
    ChainMap (dualComplex (cofib f)) (fib (dualMap f)) where
  f i := z7g A B i
  comm i j h := by
    subst h
    intro (φ : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k)
    refine Prod.ext (LinearMap.ext fun y => ?_) (LinearMap.ext fun y => ?_)
    · show -((-koszulSign (i - 1)) • ((-koszulSign i) •
            φ (0, castObj A (show -(i - 1) = -i + 1 by omega)
              (A.d (-(i + 1 - 1)) (-(i - 1)) (by omega) y)))) -
          z7C (castObj (dualComplex A) (show i = i + 1 - 1 by omega)
            ((dualMap f).f i (φ.comp (LinearMap.inl k (B.obj (-i)) (A.obj (-i + 1)))))) y =
        (-koszulSign (i + 1)) • ((-koszulSign i) •
          φ ((cofib f).d (-(i + 1)) (-i) (by omega)
            ((0, castObj A (show -(i + 1 - 1) = -(i + 1) + 1 by omega) y) :
              B.obj (-(i + 1)) × A.obj (-(i + 1) + 1))))
      rw [z6j]
      show -((-koszulSign (i - 1)) • ((-koszulSign i) •
            φ (0, castObj A (show -(i - 1) = -i + 1 by omega)
              (A.d (-(i + 1 - 1)) (-(i - 1)) (by omega) y)))) -
          φ (f.f (-i) (castObj A (show -(i + 1 - 1) = -i by omega) y), 0) = _
      rw [z6y]
      simp only [map_zero, zero_add, z6h]
      rw [z6f A _ _ (show -(i + 1 - 1) + 1 = -i + 1 by omega),
        z6e A _ (show -(i + 1 - 1) + 1 = -i + 1 by omega), z6m,
        z6t, z6x]
      rcases z6p i with hk | hk <;> rw [hk] <;>
        simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_neg] <;> ring
    · show (-koszulSign i) • φ (B.d (-(i + 1)) (-i) (by omega) y, 0) =
        (-koszulSign i) • φ ((cofib f).d (-(i + 1)) (-i) (by omega)
          ((y, 0) : B.obj (-(i + 1)) × A.obj (-(i + 1) + 1)))
      rw [z6y]
      simp only [map_zero, add_zero, neg_zero]

def z6Y {A B : CochainComplex k} (f : ChainMap A B) :
    ChainIso (dualComplex (cofib f)) (fib (dualMap f)) :=
  z7h (z6U f) (fun i => z6P A B i)
    (fun i (φ : B.obj (-i) × A.obj (-i + 1) →ₗ[k] k) => LinearMap.ext fun p => by
      obtain ⟨b, a⟩ := p
      show φ (b, 0) + (-koszulSign i) • ((-koszulSign i) •
        φ (0, castObj A _ (castObj A _ a))) = φ (b, a)
      rw [z6Q, z6k]
      exact (z6d φ b a).symm)
    (fun i (αβ : (A.obj (-(i - 1)) →ₗ[k] k) × (B.obj (-i) →ₗ[k] k)) =>
      Prod.ext (LinearMap.ext fun y => by
          show (-koszulSign i) • (αβ.2 0 + (-koszulSign i) •
            αβ.1 (castObj A _ (castObj A _ y))) = αβ.1 y
          rw [map_zero, zero_add, z6Q, z6k])
        (LinearMap.ext fun y => by
          show αβ.2 y + (-koszulSign i) • αβ.1 (castObj A _ 0) = αβ.2 y
          rw [map_zero, map_zero, smul_zero, add_zero]))

def z6T {A : CochainComplex k} (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (cofib f₀) (shiftComplex A 1) :=
  z7h ⟨fun i => LinearMap.snd k ((zeroComplex k).obj i) (A.obj (i + 1)), fun i j h p => by
      show koszulSign 1 • A.d (i + 1) (j + 1) (by omega) p.2 = ((cofib f₀).d i j h p).2
      rw [z6yo, z6D, neg_one_zsmul]⟩
    (fun i => LinearMap.inr k ((zeroComplex k).obj i) (A.obj (i + 1)))
    (fun i p => Prod.ext (z7f _ _).symm rfl)
    (fun i y => rfl)

def z7c {A : CochainComplex k} (f₀ : ChainMap A (zeroComplex k)) :
    ChainIso (fib f₀) A :=
  z7h ⟨fun i => LinearMap.snd k ((zeroComplex k).obj (i - 1)) (A.obj i),
      fun i j h p => rfl⟩
    (fun i => LinearMap.inr k ((zeroComplex k).obj (i - 1)) (A.obj i))
    (fun i p => Prod.ext (z7f _ _).symm rfl)
    (fun i y => rfl)

def z6R {B : CochainComplex k} (g₀ : ChainMap (zeroComplex k) B) :
    ChainIso (cofib g₀) B :=
  z7h ⟨fun i => LinearMap.fst k (B.obj i) ((zeroComplex k).obj (i + 1)), fun i j h p => by
      show B.d i j h p.1 = ((cofib g₀).d i j h p).1
      rw [z6yo]
      show B.d i j h p.1 = B.d i j h p.1 + g₀.f j (castObj (zeroComplex k) h p.2)
      rw [z7f _ (castObj (zeroComplex k) h p.2), map_zero, add_zero]⟩
    (fun i => LinearMap.inl k (B.obj i) ((zeroComplex k).obj (i + 1)))
    (fun i p => Prod.ext rfl (z7f _ _).symm)
    (fun i y => rfl)

end Isos

section Hom

variable {k : Type} [CommRing k] {R : Type} [Ring R] [Algebra k R]

def z7B {M N : CochainComplex R} {i : ℤ} (Φ : (homComplex k M N).obj i) :
    ∀ (p q : ℤ), PLift (p + i = q) → M.obj p →ₗ[R] N.obj q := Φ

theorem z6S {M N : CochainComplex R} {i : ℤ} (Φ : (homComplex k M N).obj i)
    {p q q' j : ℤ} (e : q = q') (hq : PLift (p + i = q)) (hq' : PLift (p + i = q'))
    (h : q + 1 = j) (h' : q' + 1 = j) (x : M.obj p) :
    N.d q j h (z7B Φ p q hq x) = N.d q' j h' (z7B Φ p q' hq' x) := by
  subst e
  obtain ⟨_⟩ := hq
  obtain ⟨_⟩ := hq'
  rfl

theorem z6V {M N : CochainComplex R} {i : ℤ} (Φ : (homComplex k M N).obj i)
    {a p p' q : ℤ} (e : p = p') (hp : PLift (p + i = q)) (hp' : PLift (p' + i = q))
    (h : a + 1 = p) (h' : a + 1 = p') (x : M.obj a) :
    z7B Φ p q hp (M.d a p h x) = z7B Φ p' q hp' (M.d a p' h' x) := by
  subst e
  obtain ⟨_⟩ := hp
  obtain ⟨_⟩ := hp'
  rfl

def z8 {M N : CochainComplex R} {m : ℤ} (g : ChainMap (shiftComplex M m) N) (q : ℤ) :
    M.obj (q + m) →ₗ[R] N.obj q := g.f q

def z7x (M N : CochainComplex R) (m : ℤ) :
    {Φ : (homComplex k M N).obj (-m) //
        ∀ (j : ℤ) (h : -m + 1 = j), (homComplex k M N).d (-m) j h Φ = 0} ≃
      ChainMap (shiftComplex M m) N where
  toFun Φ := ⟨fun i => z7B Φ.1 (i + m) i ⟨by omega⟩, fun i j h x => by
    have H0 : z7B ((homComplex k M N).d (-m) (-m + 1) rfl Φ.1) (i + m) j ⟨by omega⟩ x = 0 := by
      rw [Φ.2 (-m + 1) rfl]
      rfl
    have H : N.d (i + m + -m) j (by omega) (z7B Φ.1 (i + m) (i + m + -m) ⟨rfl⟩ x) -
        koszulSign (-m) • z7B Φ.1 (i + m + 1) j ⟨by omega⟩ (M.d (i + m) (i + m + 1) rfl x) = 0 :=
      H0
    calc N.d i j h (z7B Φ.1 (i + m) i ⟨by omega⟩ x)
        = N.d (i + m + -m) j (by omega) (z7B Φ.1 (i + m) (i + m + -m) ⟨rfl⟩ x) :=
          z6S Φ.1 (by omega) _ _ _ _ x
      _ = koszulSign (-m) • z7B Φ.1 (i + m + 1) j ⟨by omega⟩
            (M.d (i + m) (i + m + 1) rfl x) := sub_eq_zero.mp H
      _ = z7B Φ.1 (j + m) j ⟨by omega⟩ ((shiftComplex M m).d i j h x) := by
          rw [z6O]
          show _ = z7B Φ.1 (j + m) j _ (koszulSign m • M.d (i + m) (j + m) (by omega) x)
          rw [map_zsmul]
          congr 1
          exact z6V Φ.1 (by omega) _ _ _ _ x⟩
  invFun g := ⟨show ∀ (p q : ℤ), PLift (p + -m = q) → M.obj p →ₗ[R] N.obj q from
      fun p q hpq => (g.f q).comp (castObj M (show p = q + m by have := hpq.down; omega)),
    fun j h => by
      funext p q hpq
      refine LinearMap.ext fun x => ?_
      have hpq' := hpq.down
      have hc := g.comm (p + -m) q (by omega) (castObj M (show p = p + -m + m by omega) x)
      show N.d (p + -m) q _ (g.f (p + -m) (castObj M (show p = p + -m + m by omega) x)) -
          koszulSign (-m) • g.f q (castObj M _ (M.d p (p + 1) rfl x)) = 0
      rw [hc]
      show z8 g q (koszulSign m • M.d (p + -m + m) (q + m) (by omega) (castObj M _ x)) -
          koszulSign (-m) • z8 g q (castObj M _ (M.d p (p + 1) rfl x)) = 0
      rw [map_zsmul, z6O, z6e M _ (show p + 1 = q + m by omega),
        z6f M _ _ (show p + 1 = q + m by omega), sub_self]⟩
  left_inv Φ := by
    apply Subtype.ext
    funext p q hpq
    refine LinearMap.ext fun x => ?_
    have e : p = q + m := by have := hpq.down; omega
    subst e
    rfl
  right_inv g := z6N fun i x => rfl

def z7z (M N : CochainComplex R) (m : ℤ) :
    ChainMap (sphereComplex k m) (homComplex k M N) ≃ ChainMap (shiftComplex M m) N :=
  (z6H (homComplex k M N) (show -m + m = 0 by omega)).trans (z7x M N m)

end Hom

section Witness

variable {k : Type} [CommRing k]

theorem z7j [Nontrivial k] (n : ℤ) :
    ∃ ω : ChainMap (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n))))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) ∧
      IsEmpty (ChainHomotopy (compChainMap ω (cofibInl _)) (zeroChainMap _ _)) := by
  refine ⟨⟨fun i => LinearMap.fst k ((sphereComplex k (-n)).obj i) ((zeroComplex k).obj (i + 1)),
    fun i j h p => ?_⟩, ⟨fun H => ?_⟩, ⟨fun H => ?_⟩⟩
  · show (0 : (sphereComplex k (-n)).obj j) =
      ((cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).d i j h p).1
    rw [z6yo]
    show (0 : (sphereComplex k (-n)).obj j) = 0 + 0
    rw [add_zero]
  · have e := H.homotopy n (n - 1) (n + 1) (by omega) rfl
      ((z7r (-n) n, 0) : (sphereComplex k (-n)).obj n × (zeroComplex k).obj (n + 1))
    have h1 : (cofib (zeroChainMap (zeroComplex k) (sphereComplex k (-n)))).d n (n + 1) rfl
        ((z7r (-n) n, 0) : (sphereComplex k (-n)).obj n × (zeroComplex k).obj (n + 1)) = 0 :=
      Prod.ext (z6o (by omega) _) (z7f _ _)
    rw [h1, map_zero, add_zero] at e
    have e3 : z7r (k := k) (-n) n - 0 = 0 := e
    have e4 : (1 : k) - 0 = 0 := congrArg (fun v => z7A v (show n + -n = 0 by omega)) e3
    rw [sub_zero] at e4
    exact one_ne_zero e4
  · have e := H.homotopy n (n - 1) (n + 1) (by omega) rfl (z7r (-n) n)
    have h1 : (sphereComplex k (-n)).d n (n + 1) rfl (z7r (-n) n) = 0 := rfl
    rw [h1, map_zero, add_zero] at e
    have e3 : z7r (k := k) (-n) n - 0 = 0 := e
    have e4 : (1 : k) - 0 = 0 := congrArg (fun v => z7A v (show n + -n = 0 by omega)) e3
    rw [sub_zero] at e4
    exact one_ne_zero e4

theorem z7m (n : ℤ) :
    ∀ ξ : ChainMap (sphereComplex k (n - 1)) (dualComplex (sphereComplex k (-n))),
      ξ = zeroChainMap _ _ := by
  intro ξ
  apply z6N
  intro i c
  show ξ.f i c = 0
  by_cases hi : i + (n - 1) = 0
  · refine LinearMap.ext fun y => ?_
    show z7C (ξ.f i c) y = 0
    rw [z6o (show ¬ (-i + -n = 0) by omega) y, map_zero]
  · rw [z6o hi c, map_zero]

theorem z7p (n : ℤ) :
    ∀ ω : ChainMap (cofib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      ω = zeroChainMap _ _ := by
  intro ω
  apply z6N
  intro i p
  show ω.f i p = 0
  by_cases hi : i + -n = 0
  · have hp : p = 0 := Prod.ext (z7f _ _) (z6o (by omega) _)
    rw [hp, map_zero]
  · exact z6o hi _

theorem z7n [Nontrivial k] (n : ℤ) :
    ∃ ω : ChainMap (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k)))
        (sphereComplex k (-n)),
      IsEmpty (ChainHomotopy ω (zeroChainMap _ _)) := by
  refine ⟨⟨fun i => LinearMap.snd k ((zeroComplex k).obj (i - 1)) ((sphereComplex k (-n)).obj i),
    fun i j h p => rfl⟩, ⟨fun H => ?_⟩⟩
  have e := H.homotopy n (n - 1) (n + 1) (by omega) rfl
    ((0, z7r (-n) n) : (zeroComplex k).obj (n - 1) × (sphereComplex k (-n)).obj n)
  have h1 : (fib (zeroChainMap (sphereComplex k (-n)) (zeroComplex k))).d n (n + 1) rfl
      ((0, z7r (-n) n) : (zeroComplex k).obj (n - 1) × (sphereComplex k (-n)).obj n) = 0 :=
    Prod.ext (z7f _ _) (z6o (by omega) _)
  rw [h1, map_zero, add_zero] at e
  have e3 : z7r (k := k) (-n) n - 0 = 0 := e
  have e4 : (1 : k) - 0 = 0 := congrArg (fun v => z7A v (show n + -n = 0 by omega)) e3
  rw [sub_zero] at e4
  exact one_ne_zero e4

end Witness

end OMA.S_mo_511026.D166P

open OMA.S_mo_511026.D166P in
theorem OMA.solution : type_of% @OMA.S_mo_511026.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A B f
    exact ⟨⟨z6Y f, fun i φ => rfl⟩,
      ⟨z6W f⟩, fun m => ⟨z7a A m⟩⟩
  · intro k _ n A B f
    exact ⟨⟨z7v A n⟩, ⟨z7y f n⟩⟩
  · intro k _ n A B f
    refine ⟨⟨(z7d (z6W f)).trans
      ((z6z (OMA.S_mo_511026.cofib f) (-1) (-n) (-(n - 1))
        (by ring)).trans (z7y f (n - 1)))⟩, ?_⟩
    rw [show (1 : ℤ) - n = -(n - 1) by ring]
    exact ⟨z7y f (n - 1)⟩
  · intro k _ n A f₀
    exact ⟨⟨z6T f₀⟩,
      ⟨(z7d (z6T f₀)).trans
        (z6z A 1 (-n) (-(n + 1)) (by ring))⟩,
      ⟨z7c f₀⟩,
      ⟨z7d (z7c f₀)⟩⟩
  · intro k _ n A B f g₀
    exact ⟨⟨z7s f n⟩, ⟨z6R g₀⟩⟩
  · intro k R _ _ _ M N m
    exact ⟨z7z M N m⟩
  · intro k _ _ n
    exact ⟨z7j n, z7m n,
      z7p n, z7n n⟩
