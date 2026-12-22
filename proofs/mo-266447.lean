import OMAStatements.S_mo_266447

/-! Own proof of mo-266447 (lane D152): Azumaya gives a central R-linear T with T(1)=1 whose
  preimage under A (x) A^op -> End_R(A) is a separability idempotent; separable averaging
  v -> sum x_k f(y_k v) transfers f.g. projectivity, chain retractions and compactness in K;
  Hom_R(A,-) is exact via the finite R-dual basis of A. -/

namespace OMA.S_mo_266447.Proof
open OMA.S_mo_266447

section G
variable {A : RingData}

theorem azM (M : ModData A) (x : M.Carrier) : M.add x M.zero = x := by
  rw [M.add_comm]; exact M.zero_add x
theorem anM (M : ModData A) (x : M.Carrier) : M.add x (M.neg x) = M.zero := by
  rw [M.add_comm]; exact M.add_left_neg x
theorem cancM (M : ModData A) {x y w : M.Carrier} (h : M.add x y = M.add x w) : y = w := by
  have h2 := congrArg (M.add (M.neg x)) h
  rwa [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
theorem idemM (M : ModData A) (x : M.Carrier) (h : M.add x x = x) : x = M.zero :=
  cancM M (by rw [h, azM])
theorem negU (M : ModData A) {a b : M.Carrier} (h : M.add a b = M.zero) : M.neg a = b :=
  cancM M (by rw [anM, h])
theorem homZ {B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero :=
  idemM N _ (by rw [← hf, M.zero_add])
theorem homN {B : RingData} (M : ModData A) (N : ModData B) (f : M.Carrier → N.Carrier)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : M.Carrier) :
    f (M.neg x) = N.neg (f x) :=
  (negU N (by rw [← hf, anM, homZ M N f hf])).symm
theorem smZ (M : ModData A) (a : A.Carrier) : M.smul a M.zero = M.zero :=
  homZ M M (M.smul a) (M.smul_add a)
theorem zSm (M : ModData A) (x : M.Carrier) : M.smul A.zero x = M.zero :=
  idemM M _ (by rw [← M.add_smul, A.zero_add])
theorem smN (M : ModData A) (a : A.Carrier) (x : M.Carrier) :
    M.smul a (M.neg x) = M.neg (M.smul a x) := homN M M (M.smul a) (M.smul_add a) x
theorem nAdd (M : ModData A) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := negU M (by
  rw [M.add_assoc, ← M.add_assoc y, M.add_comm y, M.add_assoc, anM, azM, anM])

theorem fsZ (M : ModData A) : ∀ n, finSum M n (fun _ => M.zero) = M.zero
  | 0 => rfl
  | n + 1 => by simp only [finSum]; rw [fsZ M n, M.zero_add]

theorem fsCongr (M : ModData A) {n : Nat} {f g : Fin n → M.Carrier} (h : ∀ i, f i = g i) :
    finSum M n f = finSum M n g := by rw [funext h]

theorem fsAdd (M : ModData A) : ∀ n (f g : Fin n → M.Carrier),
    finSum M n (fun i => M.add (f i) (g i)) = M.add (finSum M n f) (finSum M n g)
  | 0, _, _ => by simp only [finSum, M.zero_add]
  | n + 1, f, g => by
    simp only [finSum]; rw [fsAdd M n]
    haveI : Std.Associative M.add := ⟨M.add_assoc⟩
    haveI : Std.Commutative M.add := ⟨M.add_comm⟩
    ac_rfl

theorem fsHom {B : RingData} (M : ModData A) (N : ModData B) (φ : M.Carrier → N.Carrier)
    (hφ : ∀ x y, φ (M.add x y) = N.add (φ x) (φ y)) :
    ∀ n (f : Fin n → M.Carrier), φ (finSum M n f) = finSum N n (fun i => φ (f i))
  | 0, _ => homZ M N φ hφ
  | n + 1, f => by simp only [finSum]; rw [hφ, fsHom M N φ hφ n]

theorem fsComm (M : ModData A) : ∀ n m (f : Fin n → Fin m → M.Carrier),
    finSum M n (fun i => finSum M m (fun j => f i j)) =
      finSum M m (fun j => finSum M n (fun i => f i j))
  | 0, m, _ => (fsZ M m).symm
  | n + 1, m, f => by
    simp only [finSum]; rw [fsComm M n m]; exact (fsAdd M m _ _).symm

def cat {X : Type} {N p : Nat} (f : Fin N → X) (g : Fin p → X) (i : Fin (N + p)) : X :=
  if h : i.1 < N then f ⟨i.1, h⟩ else g ⟨i.1 - N, by omega⟩

theorem fsCat {X : Type} (M : ModData A) (N : Nat) (f : Fin N → X) (H : X → M.Carrier) :
    ∀ p (g : Fin p → X), finSum M (N + p) (fun i => H (cat f g i)) =
      M.add (finSum M N (fun i => H (f i))) (finSum M p (fun i => H (g i)))
  | 0, g => by
    show finSum M N (fun i => H (cat f g i)) = M.add _ M.zero
    rw [azM]; exact fsCongr M (fun i => by simp only [cat, dif_pos i.2])
  | p + 1, g => by
    have e : cat f g ⟨N + p, by omega⟩ = g ⟨p, by omega⟩ := by
      simp only [cat, dif_neg (show ¬ (N + p < N) by omega)]; congr 1; apply Fin.ext; simp only []; omega
    have := fsCat M N f H p (fun i => g ⟨i.1, by omega⟩)
    show M.add (finSum M (N + p) (fun i => H (cat f g ⟨i.1, by omega⟩))) (H (cat f g ⟨N + p, by omega⟩)) =
      M.add (finSum M N _) (M.add (finSum M p (fun i => H (g ⟨i.1, by omega⟩))) (H (g ⟨p, by omega⟩)))
    rw [e, ← M.add_assoc, ← this]
    congr 1

end G
theorem fsRes {R : CommRingData} (A : RAlgebra R) (M : ModData A.ring) :
    ∀ n (f : Fin n → M.Carrier), finSum (restrictMod A M) n f = finSum M n f
  | 0, _ => rfl
  | n + 1, f => by simp only [finSum]; rw [fsRes A M n]

theorem pt1 (R : CommRingData) (A : RAlgebra R) (h : IsAzumaya A) :
    IsFGProjective (restrictMod A (regMod A.ring)) ∧ IsSeparable A := by
  obtain ⟨hP, ⟨m, q, g, hg⟩, hs, hi⟩ := h
  refine ⟨hP, ?_⟩
  have AM := regMod A.ring
  let T : A.ring.Carrier → A.ring.Carrier := fun z =>
    A.algMap (finSum (regMod R.toRingData) m (fun j => (g j).fn (A.ring.mul (q j) z)))
  have Tadd : ∀ x y, T (A.ring.add x y) = A.ring.add (T x) (T y) := fun x y => by
    show A.algMap _ = A.ring.add (A.algMap _) (A.algMap _)
    rw [← A.map_add]; congr 1
    refine (fsCongr (regMod R.toRingData) (fun j => ?_)).trans (fsAdd (regMod R.toRingData) m _ _)
    rw [A.ring.left_distrib]; exact (g j).map_add _ _
  have Tsm : ∀ r z, T (A.ring.mul (A.algMap r) z) = A.ring.mul (A.algMap r) (T z) := fun r z => by
    show A.algMap _ = A.ring.mul (A.algMap r) (A.algMap _)
    rw [← A.map_mul]
    have e := fsHom (regMod R.toRingData) (regMod R.toRingData) (R.mul r) (R.left_distrib r) m
      (fun j => (g j).fn (A.ring.mul (q j) z))
    simp only [] at e
    rw [e]
    congr 1; apply fsCongr; intro j
    rw [← A.ring.mul_assoc, ← A.map_central, A.ring.mul_assoc]; exact (g j).map_smul _ _
  obtain ⟨s, u, v, huv⟩ := hs ⟨T, Tadd, Tsm⟩
  have hT : ∀ z, finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z) (v k)) = T z :=
    huv
  refine ⟨s, u, v, ?_, ?_⟩
  · have e := hT A.ring.one
    simp only [A.ring.mul_one] at e
    rw [e]
    show A.algMap (finSum _ m (fun j => (g j).fn (A.ring.mul (q j) A.ring.one))) = _
    simp only [A.ring.mul_one]
    rw [hg, A.map_one]
  · intro N B a
    let f1 : Fin s → A.ring.Carrier × A.ring.Carrier := fun k => (A.ring.mul a (u k), v k)
    let g1 : Fin s → A.ring.Carrier × A.ring.Carrier :=
      fun k => (u k, A.ring.neg (A.ring.mul (v k) a))
    obtain ⟨P, hP⟩ : ∃ P, P = cat f1 g1 := ⟨_, rfl⟩
    have hz : ∀ z, finSum (regMod A.ring) (s + s)
        (fun k => A.ring.mul (A.ring.mul (P k).1 z) (P k).2) = A.ring.zero := by
      intro z
      have e := fsCat (regMod A.ring) s f1
        (fun p : A.ring.Carrier × A.ring.Carrier => A.ring.mul (A.ring.mul p.1 z) p.2) s g1
      simp only [f1, g1] at e
      rw [hP, e]
      have e1 : finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (A.ring.mul a (u k)) z) (v k))
          = A.ring.mul a (T z) := by
        rw [← hT, fsHom (regMod A.ring) (regMod A.ring) (A.ring.mul a) (A.ring.left_distrib a)]
        apply fsCongr; intro k; simp only [A.ring.mul_assoc]
      have e2 : finSum (regMod A.ring) s (fun k => A.ring.mul (A.ring.mul (u k) z)
          (A.ring.neg (A.ring.mul (v k) a))) = A.ring.neg (A.ring.mul (T z) a) := by
        rw [← hT, fsHom (regMod A.ring) (regMod A.ring) (fun w => A.ring.neg (A.ring.mul w a))
          (fun x y => by simp only []; rw [A.ring.right_distrib]; exact nAdd (regMod A.ring) _ _)]
        apply fsCongr; intro k
        refine (smN (regMod A.ring) _ _).trans ?_
        rw [A.ring.mul_assoc]
      rw [e1, e2, A.map_central]
      exact anM (regMod A.ring) _
    have h0 := hi (s + s) (fun k => (P k).1) (fun k => (P k).2) hz N B
    have e := fsCat N s f1 (fun p : A.ring.Carrier × A.ring.Carrier => B.fn p.1 p.2) s g1
    simp only [f1, g1] at e
    rw [hP, e] at h0
    have e3 : finSum N s (fun k => B.fn (u k) (A.ring.neg (A.ring.mul (v k) a))) =
        N.neg (finSum N s (fun k => B.fn (u k) (A.ring.mul (v k) a))) := by
      rw [fsHom N N N.neg (nAdd N)]
      apply fsCongr; intro k
      exact homN (regMod A.ring) N (B.fn (u k)) (B.map_add_right (u k)) _
    rw [e3] at h0
    have h1 := congrArg (fun w => N.add w (finSum N s (fun k => B.fn (u k) (A.ring.mul (v k) a)))) h0
    rwa [N.add_assoc, N.add_left_neg, azM, N.zero_add] at h1
section AV
variable {R : CommRingData} (A : RAlgebra R) {r : Nat} (x y : Fin r → A.ring.Carrier)

def avg {X Y : ModData A.ring} (f : X.Carrier → Y.Carrier) (v : X.Carrier) : Y.Carrier :=
  finSum Y r (fun k => Y.smul (x k) (f (X.smul (y k) v)))

theorem avgAdd {X Y : ModData A.ring} (f : X.Carrier → Y.Carrier)
    (fa : ∀ v w, f (X.add v w) = Y.add (f v) (f w)) (v w : X.Carrier) :
    avg A x y f (X.add v w) = Y.add (avg A x y f v) (avg A x y f w) := by
  unfold avg; rw [← fsAdd]; apply fsCongr; intro k; rw [X.smul_add, fa, Y.smul_add]

theorem avgSm (hb : ∀ (N : ModData R.toRingData) (B : RBilinear A N) (a : A.ring.Carrier),
      finSum N r (fun k => B.fn (A.ring.mul a (x k)) (y k)) =
      finSum N r (fun k => B.fn (x k) (A.ring.mul (y k) a)))
    {X Y : ModData A.ring} (f : X.Carrier → Y.Carrier)
    (fa : ∀ v w, f (X.add v w) = Y.add (f v) (f w))
    (fs : ∀ c v, f (X.smul (A.algMap c) v) = Y.smul (A.algMap c) (f v)) (a : A.ring.Carrier)
    (v : X.Carrier) : avg A x y f (X.smul a v) = Y.smul a (avg A x y f v) := by
  let B : RBilinear A (restrictMod A Y) :=
    { fn := fun p q => Y.smul p (f (X.smul q v))
      map_add_left := fun p1 p2 q => Y.add_smul _ _ _
      map_add_right := fun p q1 q2 => by
        show Y.smul p (f (X.smul (A.ring.add q1 q2) v)) = _
        rw [X.add_smul, fa, Y.smul_add]
      map_smul_left := fun c p q => Y.mul_smul _ _ _
      map_smul_right := fun c p q => by
        show Y.smul p (f (X.smul (A.ring.mul (A.algMap c) q) v)) =
          Y.smul (A.algMap c) (Y.smul p (f (X.smul q v)))
        rw [X.mul_smul, fs, ← Y.mul_smul, ← A.map_central, Y.mul_smul] }
  have h := hb (restrictMod A Y) B a
  rw [fsRes, fsRes] at h
  unfold avg
  rw [fsHom Y Y (Y.smul a) (Y.smul_add a)]
  refine (fsCongr Y (fun k => ?_)).trans (h.symm.trans (fsCongr Y (fun k => ?_)))
  · show _ = Y.smul (x k) (f (X.smul (A.ring.mul (y k) a) v)); rw [X.mul_smul]
  · show Y.smul (A.ring.mul a (x k)) _ = _; rw [Y.mul_smul]

theorem avgId (hxy : finSum (regMod A.ring) r (fun k => A.ring.mul (x k) (y k)) = A.ring.one)
    {X Y : ModData A.ring} (f : X.Carrier → Y.Carrier)
    (fl : ∀ a v, f (X.smul a v) = Y.smul a (f v)) (v : X.Carrier) : avg A x y f v = f v := by
  unfold avg
  have e := fsHom (regMod A.ring) Y (fun c => Y.smul c (f v)) (fun c d => Y.add_smul c d _) r
    (fun k => A.ring.mul (x k) (y k))
  rw [hxy, Y.one_smul] at e
  rw [e]; apply fsCongr; intro k; rw [fl, ← Y.mul_smul]

end AV

theorem fgp2 {B : RingData} (M : ModData B) (p : Nat) :
    ∀ (n : Nat) (u : Fin n → Fin p → M.Carrier) (lam : Fin n → Fin p → ModHom M (regMod B)),
    ∃ (N : Nat) (w : Fin N → M.Carrier × ModHom M (regMod B)), ∀ v,
      finSum M N (fun i => M.smul ((w i).2.fn v) (w i).1) =
      finSum M n (fun i => finSum M p (fun j => M.smul ((lam i j).fn v) (u i j)))
  | 0, _, _ => ⟨0, fun i => i.elim0, fun _ => rfl⟩
  | n + 1, u, lam => by
    obtain ⟨N, w, hw⟩ := fgp2 M p n (fun i => u ⟨i.1, by omega⟩) (fun i => lam ⟨i.1, by omega⟩)
    refine ⟨N + p, cat w (fun j => (u ⟨n, by omega⟩ j, lam ⟨n, by omega⟩ j)), fun v => ?_⟩
    rw [fsCat M N w (fun q => M.smul (q.2.fn v) q.1) p, hw]
    rfl

theorem fgpOf {B : RingData} (M : ModData B) (n p : Nat) (u : Fin n → Fin p → M.Carrier)
    (lam : Fin n → Fin p → ModHom M (regMod B))
    (h : ∀ v, finSum M n (fun i => finSum M p (fun j => M.smul ((lam i j).fn v) (u i j))) = v) :
    IsFGProjective M := by
  obtain ⟨N, w, hw⟩ := fgp2 M p n u lam
  exact ⟨N, fun i => (w i).1, fun i => (w i).2, fun v => (hw v).trans (h v)⟩

theorem pt2 (R : CommRingData) (A : RAlgebra R) (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hS : IsSeparable A) (M : ModData A.ring) : IsFGProjective M ↔ IsFGProjective (restrictMod A M) := by
  obtain ⟨r, x, y, hxy, hb⟩ := hS
  constructor
  · rintro ⟨n, u, lam, hM⟩
    obtain ⟨p, a, mu, hA'⟩ := hA
    refine fgpOf (restrictMod A M) n p (fun i j => M.smul (a j) (u i)) (fun i j =>
      ⟨fun v => (mu j).fn ((lam i).fn v), fun v w => by simp only []; rw [(lam i).map_add]; exact (mu j).map_add _ _,
       fun c v => by
        show (mu j).fn ((lam i).fn (M.smul (A.algMap c) v)) = _
        rw [(lam i).map_smul]; exact (mu j).map_smul _ _⟩) (fun v => ?_)
    simp only [fsRes]
    conv => rhs; rw [← hM v]
    apply fsCongr; intro i
    have e := hA' ((lam i).fn v)
    rw [fsRes] at e
    conv => rhs; rw [← e]
    rw [fsHom (regMod A.ring) M (fun c => M.smul c (u i)) (fun c d => M.add_smul c d _)]
    apply fsCongr; intro j
    show _ = M.smul (A.ring.mul (A.algMap _) (a j)) (u i)
    rw [M.mul_smul]
  · rintro ⟨n, m, φ, hM⟩
    let f : Fin n → M.Carrier → A.ring.Carrier := fun i v => A.algMap ((φ i).fn v)
    have fa : ∀ i v w, f i (M.add v w) = A.ring.add (f i v) (f i w) := fun i v w => by
      simp only [f]; rw [← A.map_add]; exact congrArg A.algMap ((φ i).map_add v w)
    have fs : ∀ i c v, f i (M.smul (A.algMap c) v) = A.ring.mul (A.algMap c) (f i v) := fun i c v => by
      simp only [f]; rw [← A.map_mul]; exact congrArg A.algMap ((φ i).map_smul c v)
    refine ⟨n, m, fun i => ⟨avg A x y (Y := regMod A.ring) (f i), avgAdd A x y (Y := regMod A.ring) (f i) (fa i),
      avgSm A x y hb (Y := regMod A.ring) (f i) (fa i) (fs i)⟩, fun v => ?_⟩
    show finSum M n (fun i => M.smul (finSum (regMod A.ring) r (fun k =>
      A.ring.mul (x k) (f i (M.smul (y k) v)))) (m i)) = v
    simp only [fsHom (regMod A.ring) M (fun c => M.smul c _) (fun c d => M.add_smul c d _)]
    rw [fsComm]
    have e : ∀ k, finSum M n (fun i => M.smul (A.ring.mul (x k) (f i (M.smul (y k) v))) (m i)) =
        M.smul (A.ring.mul (x k) (y k)) v := fun k => by
      have h1 := hM (M.smul (y k) v)
      rw [fsRes] at h1
      conv => rhs; rw [M.mul_smul, ← h1]
      rw [fsHom M M (M.smul (x k)) (M.smul_add (x k))]
      apply fsCongr; intro i; rw [M.mul_smul]
    rw [fsCongr M e, ← fsHom (regMod A.ring) M (fun c => M.smul c v) (fun c d => M.add_smul c d _),
      hxy, M.one_smul]
theorem mhExt {B : RingData} {M N : ModData B} {f g : ModHom M N} (h : ∀ v, f.fn v = g.fn v) :
    f = g := by
  cases f; cases g; simp only [ModHom.mk.injEq]; exact funext h

theorem pt3a (R : CommRingData) (A : RAlgebra R) (M N : ChainComplex A.ring) (f : ChainMap M N) :
    IsQuasiIso f ↔ IsQuasiIso (restrictChainMap A f) := Iff.rfl

theorem pt3b (R : CommRingData) (A : RAlgebra R) (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hS : IsSeparable A) (P : ChainComplex A.ring) :
    IsBoundedFGProj P ↔ IsBoundedFGProj (restrictComplex A P) :=
  ⟨fun ⟨hb, hf⟩ => ⟨hb, fun n => (pt2 R A hA hS (P.obj n)).1 (hf n)⟩,
   fun ⟨hb, hf⟩ => ⟨hb, fun n => (pt2 R A hA hS (P.obj n)).2 (hf n)⟩⟩

theorem pt3c (R : CommRingData) (A : RAlgebra R) (hS : IsSeparable A) (M : ChainComplex A.ring) :
    ∃ (η : ChainMap M (homComplex A (restrictComplex A M)))
      (ρ : ChainMap (homComplex A (restrictComplex A M)) M),
      ∀ (n : Int) (x : (M.obj n).Carrier), (ρ.f n).fn ((η.f n).fn x) = x := by
  obtain ⟨r, x, y, hxy, hb⟩ := hS
  let η : ChainMap M (homComplex A (restrictComplex A M)) :=
    ⟨fun n => ⟨fun v => ⟨fun b => (M.obj n).smul b v, fun b c => (M.obj n).add_smul b c v,
        fun c b => (M.obj n).mul_smul _ _ _⟩,
      fun v w => mhExt (fun b => (M.obj n).smul_add b v w),
      fun a v => mhExt (fun b => ((M.obj n).mul_smul b a v).symm)⟩,
     fun n v => mhExt (fun b => (M.d n).map_smul b v)⟩
  let F : ∀ n, (homMod A (restrictMod A (M.obj n))).Carrier → (M.obj n).Carrier :=
    fun n φ => finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (y k)))
  have Fsm : ∀ n a φ, F n ((homMod A (restrictMod A (M.obj n))).smul a φ) = (M.obj n).smul a (F n φ) := by
    intro n a φ
    let B : RBilinear A (restrictMod A (M.obj n)) :=
      ⟨fun p q => (M.obj n).smul p (φ.fn q), fun p1 p2 q => (M.obj n).add_smul _ _ _,
       fun p q1 q2 => by
          show (M.obj n).smul p (φ.fn (A.ring.add q1 q2)) = _
          rw [φ.map_add, (M.obj n).smul_add],
       fun c p q => (M.obj n).mul_smul _ _ _,
       fun c p q => by
          show (M.obj n).smul p (φ.fn (A.ring.mul (A.algMap c) q)) =
            (M.obj n).smul (A.algMap c) ((M.obj n).smul p (φ.fn q))
          rw [φ.map_smul]
          show (M.obj n).smul p ((M.obj n).smul (A.algMap c) (φ.fn q)) = _
          rw [← (M.obj n).mul_smul, ← A.map_central, (M.obj n).mul_smul]⟩
    have h := hb (restrictMod A (M.obj n)) B a
    rw [fsRes, fsRes] at h
    show finSum (M.obj n) r (fun k => (M.obj n).smul (x k) (φ.fn (A.ring.mul (y k) a))) = _
    rw [← h]
    show _ = (M.obj n).smul a (finSum (M.obj n) r _)
    rw [fsHom (M.obj n) (M.obj n) ((M.obj n).smul a) ((M.obj n).smul_add a)]
    apply fsCongr; intro k; exact (M.obj n).mul_smul _ _ _
  let ρ : ChainMap (homComplex A (restrictComplex A M)) M :=
    ⟨fun n => ⟨F n, fun φ ψ => by
          show finSum (M.obj n) r (fun k => (M.obj n).smul (x k) ((M.obj n).add (φ.fn (y k)) (ψ.fn (y k)))) = _
          rw [← fsAdd]; apply fsCongr; intro k; exact (M.obj n).smul_add _ _ _,
        Fsm n⟩,
     fun n φ => by
        show (M.d n).fn (finSum (M.obj n) r _) = finSum (M.obj (n - 1)) r _
        rw [fsHom (M.obj n) (M.obj (n - 1)) (M.d n).fn (M.d n).map_add]
        apply fsCongr; intro k; exact (M.d n).map_smul _ _⟩
  refine ⟨η, ρ, fun n v => ?_⟩
  show finSum (M.obj n) r (fun k => (M.obj n).smul (x k) ((M.obj n).smul (y k) v)) = v
  have e := fsHom (regMod A.ring) (M.obj n) (fun c => (M.obj n).smul c v)
    (fun c d => (M.obj n).add_smul c d v) r (fun k => A.ring.mul (x k) (y k))
  rw [hxy, (M.obj n).one_smul] at e
  conv => rhs; rw [e]
  apply fsCongr; intro k; exact ((M.obj n).mul_smul _ _ _).symm
theorem castFn {R : CommRingData} (A : RAlgebra R) (N : ChainComplex R.toRingData) {k k' : Int}
    (e : k = k') (h1 : ((homComplex A N).obj k).Carrier = ((homComplex A N).obj k').Carrier)
    (h2 : (N.obj k).Carrier = (N.obj k').Carrier) (φ : ((homComplex A N).obj k).Carrier)
    (b : A.ring.Carrier) : (cast h1 φ).fn b = cast h2 (φ.fn b) := by subst e; rfl

theorem castLin {B : RingData} (F : Int → ModData B) {k k' : Int} (e : k = k')
    (h : (F k).Carrier = (F k').Carrier) (p : Nat) (c : Fin p → B.Carrier) (w : Fin p → (F k).Carrier) :
    cast h (finSum (F k) p (fun j => (F k).smul (c j) (w j))) =
      finSum (F k') p (fun j => (F k').smul (c j) (cast h (w j))) := by subst e; rfl

section HD
variable {R : CommRingData} (A : RAlgebra R) {p : Nat} (a : Fin p → A.ring.Carrier)
  (mu : Fin p → ModHom (restrictMod A (regMod A.ring)) (regMod R.toRingData))

def mkH (Y : ModData R.toRingData) (w : Fin p → Y.Carrier) :
    ModHom (restrictMod A (regMod A.ring)) Y :=
  ⟨fun b => finSum Y p (fun j => Y.smul ((mu j).fn b) (w j)),
   fun b c => by
    show finSum Y p (fun j => Y.smul ((mu j).fn (A.ring.add b c)) (w j)) = _
    rw [← fsAdd]; apply fsCongr; intro j; rw [(mu j).map_add]; exact Y.add_smul _ _ _,
   fun c b => by
    show finSum Y p (fun j => Y.smul ((mu j).fn (A.ring.mul (A.algMap c) b)) (w j)) = Y.smul c _
    rw [fsHom Y Y (Y.smul c) (Y.smul_add c)]; apply fsCongr; intro j
    rw [(mu j).map_smul]; exact Y.mul_smul _ _ _⟩

theorem expandH (ha : ∀ b, finSum (restrictMod A (regMod A.ring)) p
      (fun j => (restrictMod A (regMod A.ring)).smul ((mu j).fn b) (a j)) = b)
    {Y : ModData R.toRingData} (φ : ModHom (restrictMod A (regMod A.ring)) Y) (b : A.ring.Carrier) :
    φ.fn b = finSum Y p (fun j => Y.smul ((mu j).fn b) (φ.fn (a j))) := by
  conv => lhs; rw [← ha b]
  rw [fsHom (restrictMod A (regMod A.ring)) Y φ.fn φ.map_add]
  apply fsCongr; intro j; exact φ.map_smul _ _

end HD

theorem pt3d (R : CommRingData) (A : RAlgebra R) (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (Q N : ChainComplex R.toRingData) (g : ChainMap Q N) (hg : IsQuasiIso g) :
    IsQuasiIso (homChainMap A g) := by
  obtain ⟨p, a, mu, ha⟩ := hA
  intro n
  constructor
  · intro Z hZ
    have hZj : ∀ j, (N.d n).fn (Z.fn (a j)) = (N.obj (n - 1)).zero := fun j =>
      congrArg (fun φ : ModHom _ _ => φ.fn (a j)) hZ
    have hx := fun j => (hg n).1 (Z.fn (a j)) (hZj j)
    let xs := fun j => Classical.choose (hx j)
    let bs := fun j => Classical.choose (Classical.choose_spec (hx j))
    have hs : ∀ j, _ := fun j => Classical.choose_spec (Classical.choose_spec (hx j))
    refine ⟨mkH A mu (Q.obj n) xs, mkH A mu (N.obj (n + 1)) bs, ?_, ?_⟩
    · apply mhExt; intro b
      show (Q.d n).fn (finSum (Q.obj n) p _) = (Q.obj (n - 1)).zero
      rw [fsHom _ _ (Q.d n).fn (Q.d n).map_add,
        fsCongr _ (fun j => by rw [(Q.d n).map_smul, (hs j).1, smZ]), fsZ]
    · apply mhExt; intro b
      rw [castFn A N (Int.add_sub_cancel n 1) (h2 := by rw [Int.add_sub_cancel])]
      show (N.obj n).add ((g.f n).fn (finSum (Q.obj n) p _)) ((N.obj n).neg (Z.fn b)) =
        cast _ ((N.d (n + 1)).fn (finSum (N.obj (n + 1)) p _))
      rw [expandH A a mu ha Z b, fsHom _ _ (g.f n).fn (g.f n).map_add,
        fsHom _ _ (N.d (n + 1)).fn (N.d (n + 1)).map_add, fsHom _ _ (N.obj n).neg (nAdd _),
        ← fsAdd]
      simp only [(N.d (n + 1)).map_smul]
      rw [castLin N.obj (Int.add_sub_cancel n 1)]
      apply fsCongr; intro j
      rw [(g.f n).map_smul, ← smN, ← (N.obj n).smul_add, (hs j).2]
  · intro X B' hX hXB
    have hXj : ∀ j, (Q.d n).fn (X.fn (a j)) = (Q.obj (n - 1)).zero := fun j =>
      congrArg (fun φ : ModHom _ _ => φ.fn (a j)) hX
    have hgj : ∀ j, (g.f n).fn (X.fn (a j)) =
        cast (by rw [Int.add_sub_cancel]) ((N.d (n + 1)).fn (B'.fn (a j))) := fun j => by
      have h := congrArg (fun φ : ModHom _ _ => φ.fn (a j)) hXB
      rw [castFn A N (Int.add_sub_cancel n 1) (h2 := by rw [Int.add_sub_cancel])] at h
      exact h
    have hc := fun j => (hg n).2 (X.fn (a j)) (B'.fn (a j)) (hXj j) (hgj j)
    let cs := fun j => Classical.choose (hc j)
    have hs : ∀ j, _ := fun j => Classical.choose_spec (hc j)
    refine ⟨mkH A mu (Q.obj (n + 1)) cs, ?_⟩
    apply mhExt; intro b
    rw [castFn A Q (Int.add_sub_cancel n 1) (h2 := by rw [Int.add_sub_cancel]), expandH A a mu ha X b]
    show _ = cast _ ((Q.d (n + 1)).fn (finSum (Q.obj (n + 1)) p _))
    rw [fsHom _ _ (Q.d (n + 1)).fn (Q.d (n + 1)).map_add]
    simp only [(Q.d (n + 1)).map_smul]
    rw [castLin Q.obj (Int.add_sub_cancel n 1)]
    apply fsCongr; intro j
    rw [hs j]
theorem evalH {R : CommRingData} (A : RAlgebra R) (Y : ModData R.toRingData) (b : A.ring.Carrier)
    (m : Nat) (F : Fin m → (homMod A Y).Carrier) :
    (finSum (homMod A Y) m F).fn b = finSum Y m (fun j => (F j).fn b) :=
  fsHom (homMod A Y) Y (fun φ => φ.fn b) (fun _ _ => rfl) m F

theorem pt3e (R : CommRingData) (A : RAlgebra R) (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (hS : IsSeparable A) (Q : ChainComplex R.toRingData) (hQ : IsBoundedFGProj Q) :
    IsBoundedFGProj (homComplex A Q) := by
  obtain ⟨⟨lo, hi, hz⟩, hf⟩ := hQ
  refine ⟨⟨lo, hi, fun n hn φ => mhExt (fun b => hz n hn (φ.fn b))⟩, fun n => ?_⟩
  refine (pt2 R A hA hS (homMod A (Q.obj n))).2 ?_
  obtain ⟨p, a, mu, ha⟩ := hA
  obtain ⟨t, qv, nu, hq⟩ := hf n
  have Y := Q.obj n
  refine fgpOf (restrictMod A (homMod A (Q.obj n))) p t
    (fun j i => ⟨fun b => (Q.obj n).smul ((mu j).fn b) (qv i),
      fun b c => by
        show (Q.obj n).smul ((mu j).fn (A.ring.add b c)) (qv i) = _
        rw [(mu j).map_add]; exact (Q.obj n).add_smul _ _ _,
      fun c b => by
        show (Q.obj n).smul ((mu j).fn (A.ring.mul (A.algMap c) b)) (qv i) = _
        rw [(mu j).map_smul]; exact (Q.obj n).mul_smul _ _ _⟩)
    (fun j i => ⟨fun φ => (nu i).fn (φ.fn (a j)), fun φ ψ => (nu i).map_add _ _,
      fun c φ => by
        show (nu i).fn (φ.fn (A.ring.mul (a j) (A.algMap c))) = R.mul c ((nu i).fn (φ.fn (a j)))
        rw [← A.map_central]
        exact (congrArg (nu i).fn (φ.map_smul c (a j))).trans ((nu i).map_smul _ _)⟩) (fun φ => ?_)
  simp only [fsRes]
  apply mhExt; intro b
  simp only [evalH]
  show finSum (Q.obj n) p (fun j => finSum (Q.obj n) t (fun i => (Q.obj n).smul
    ((mu j).fn (A.ring.mul b (A.algMap ((nu i).fn (φ.fn (a j)))))) (qv i))) = φ.fn b
  rw [expandH A a mu ha φ b]
  apply fsCongr; intro j
  conv => rhs; rw [← hq (φ.fn (a j))]
  rw [fsHom _ _ ((Q.obj n).smul _) ((Q.obj n).smul_add _)]
  apply fsCongr; intro i
  rw [← A.map_central]
  show (Q.obj n).smul ((mu j).fn ((restrictMod A (regMod A.ring)).smul _ b)) (qv i) = _
  rw [(mu j).map_smul]
  show (Q.obj n).smul (R.mul _ _) (qv i) = _
  rw [R.mul_comm]; exact (Q.obj n).mul_smul _ _ _
theorem castAdd {B : RingData} (F : Int → ModData B) {k k' : Int} (e : k = k')
    (h : (F k).Carrier = (F k').Carrier) (u v : (F k).Carrier) :
    cast h ((F k).add u v) = (F k').add (cast h u) (cast h v) := by subst e; rfl

theorem castVal {B : RingData} {I : Type} (G : I → ChainComplex B) (i : I) {k k' : Int} (e : k = k')
    (h1 : ((directSumComplex I G).obj k).Carrier = ((directSumComplex I G).obj k').Carrier)
    (h2 : ((G i).obj k).Carrier = ((G i).obj k').Carrier) (u : ((directSumComplex I G).obj k).Carrier) :
    (cast h1 u).val i = cast h2 (u.val i) := by subst e; rfl

theorem dsVal {B : RingData} {I : Type} (G : I → ModData B) (i : I) (m : Nat)
    (F : Fin m → (directSumMod I G).Carrier) :
    (finSum (directSumMod I G) m F).val i = finSum (G i) m (fun j => (F j).val i) :=
  fsHom (directSumMod I G) (G i) (fun u => u.val i) (fun _ _ => rfl) m F

theorem pt4b (R : CommRingData) (A : RAlgebra R) (hS : IsSeparable A) (M : ChainComplex A.ring)
    (hc : IsCompactInK (restrictComplex A M)) : IsCompactInK M := by
  obtain ⟨r, x, y, hxy, hb⟩ := hS
  intro I F f
  obtain ⟨S, g', hsupp, ⟨H'⟩⟩ := hc I (fun i => restrictComplex A (F i)) (restrictChainMap A f)
  let D := directSumComplex I F
  let gR : ∀ n, (M.obj n).Carrier → (D.obj n).Carrier := fun n v => (g'.f n).fn v
  let hR : ∀ n, (M.obj n).Carrier → (D.obj (n + 1)).Carrier := fun n v => (H'.h n).fn v
  have gA : ∀ n v w, gR n ((M.obj n).add v w) = (D.obj n).add (gR n v) (gR n w) :=
    fun n => (g'.f n).map_add
  have gS : ∀ n c v, gR n ((M.obj n).smul (A.algMap c) v) = (D.obj n).smul (A.algMap c) (gR n v) :=
    fun n => (g'.f n).map_smul
  have gC : ∀ n v, (D.d n).fn (gR n v) = gR (n - 1) ((M.d n).fn v) := g'.comm
  have hA' : ∀ n v w, hR n ((M.obj n).add v w) = (D.obj (n + 1)).add (hR n v) (hR n w) :=
    fun n => (H'.h n).map_add
  have hS' : ∀ n c v, hR n ((M.obj n).smul (A.algMap c) v) =
      (D.obj (n + 1)).smul (A.algMap c) (hR n v) := fun n => (H'.h n).map_smul
  have hH : ∀ n v, (D.obj n).add ((f.f n).fn v) ((D.obj n).neg (gR n v)) =
      (D.obj n).add (cast (by rw [Int.add_sub_cancel]) ((D.d (n + 1)).fn (hR n v)))
        (cast (by rw [Int.sub_add_cancel]) (hR (n - 1) ((M.d n).fn v))) := H'.homotopy
  let gf : ∀ n, ModHom (M.obj n) (D.obj n) := fun n =>
    ⟨avg A x y (gR n), avgAdd A x y (gR n) (gA n), avgSm A x y hb (gR n) (gA n) (gS n)⟩
  let hf : ∀ n, ModHom (M.obj n) (D.obj (n + 1)) := fun n =>
    ⟨avg A x y (hR n), avgAdd A x y (hR n) (hA' n), avgSm A x y hb (hR n) (hA' n) (hS' n)⟩
  have dc : ∀ n v, (D.d n).fn ((gf n).fn v) = (gf (n - 1)).fn ((M.d n).fn v) := by
    intro n v
    show (D.d n).fn (finSum (D.obj n) r _) = finSum (D.obj (n - 1)) r _
    rw [fsHom _ _ _ (D.d n).map_add]
    apply fsCongr; intro k
    rw [(D.d n).map_smul, gC, (M.d n).map_smul]
  refine ⟨S, ⟨gf, dc⟩, fun n v i hi => ?_, ⟨⟨hf, fun n v => ?_⟩⟩⟩
  · refine (dsVal (fun i => (F i).obj n) i r _).trans ((fsCongr _ (fun k => ?_)).trans (fsZ _ r))
    show ((F i).obj n).smul (x k) ((gR n _).val i) = _
    have hz : (gR n ((M.obj n).smul (y k) v)).val i = ((F i).obj n).zero := hsupp n _ i hi
    rw [hz]; exact smZ _ _
  · have e1 : n + 1 - 1 = n := Int.add_sub_cancel n 1
    have e2 : n - 1 + 1 = n := Int.sub_add_cancel n 1
    have hfv : (f.f n).fn v = avg A x y (f.f n).fn v :=
      (avgId A x y hxy (f.f n).fn (f.f n).map_smul v).symm
    show (D.obj n).add ((f.f n).fn v) ((D.obj n).neg (finSum (D.obj n) r _)) =
      (D.obj n).add (cast _ ((D.d (n + 1)).fn (finSum (D.obj (n + 1)) r _)))
        (cast _ (finSum (D.obj (n - 1 + 1)) r _))
    rw [hfv]
    unfold avg
    rw [fsHom _ _ (D.obj n).neg (nAdd _), ← fsAdd, fsHom _ _ _ (D.d (n + 1)).map_add]
    simp only [(D.d (n + 1)).map_smul]
    rw [castLin D.obj e1, castLin D.obj e2, ← fsAdd]
    apply fsCongr; intro k
    rw [← smN, ← (D.obj n).smul_add, ← (D.obj n).smul_add, hH, (M.d n).map_smul]
def unionL {I : Type} : (p : Nat) → (Fin p → List I) → List I
  | 0, _ => []
  | p + 1, S => unionL p (fun j => S ⟨j.1, by omega⟩) ++ S ⟨p, by omega⟩

theorem notMemU {I : Type} (i : I) : ∀ (p : Nat) (S : Fin p → List I), i ∉ unionL p S → ∀ j, i ∉ S j
  | 0, _, _, j => j.elim0
  | p + 1, S, h, j => by
    simp only [unionL, List.mem_append, not_or] at h
    by_cases hj : j.1 < p
    · exact notMemU i p _ h.1 ⟨j.1, hj⟩
    · have : j = ⟨p, by omega⟩ := Fin.ext (by have := j.2; simp only []; omega)
      rw [this]; exact h.2

theorem pt4a (R : CommRingData) (A : RAlgebra R) (hA : IsFGProjective (restrictMod A (regMod A.ring)))
    (M : ChainComplex A.ring) (hc : IsCompactInK M) : IsCompactInK (restrictComplex A M) := by
  obtain ⟨p, a, mu, ha⟩ := hA
  intro I G f
  let E := directSumComplex I G
  let fR : ∀ n, (M.obj n).Carrier → (E.obj n).Carrier := fun n v => (f.f n).fn v
  have fA : ∀ n v w, fR n ((M.obj n).add v w) = (E.obj n).add (fR n v) (fR n w) :=
    fun n => (f.f n).map_add
  have fS : ∀ n c v, fR n ((M.obj n).smul (A.algMap c) v) = (E.obj n).smul c (fR n v) :=
    fun n => (f.f n).map_smul
  have fC : ∀ n v, (E.d n).fn (fR n v) = fR (n - 1) ((M.d n).fn v) := f.comm
  let F := fun i => homComplex A (G i)
  let D := directSumComplex I F
  let comp : ∀ n, (M.obj n).Carrier → ∀ i, ((F i).obj n).Carrier := fun n v i =>
    ⟨fun b => (fR n ((M.obj n).smul b v)).val i,
     fun b c => by
      show (fR n ((M.obj n).smul (A.ring.add b c) v)).val i = _
      rw [(M.obj n).add_smul, fA]; rfl,
     fun c b => by
      show (fR n ((M.obj n).smul (A.ring.mul (A.algMap c) b) v)).val i = _
      rw [(M.obj n).mul_smul, fS]; rfl⟩
  have csupp : ∀ n v, ∃ L : List I, ∀ i, i ∉ L → comp n v i = ((F i).obj n).zero := by
    intro n v
    have hS := fun j => (fR n ((M.obj n).smul (a j) v)).property
    refine ⟨unionL p (fun j => Classical.choose (hS j)), fun i hi => mhExt (fun b => ?_)⟩
    have hb : b = finSum (regMod A.ring) p (fun j => A.ring.mul (A.algMap ((mu j).fn b)) (a j)) :=
      ((fsRes A _ p _).symm.trans (ha b)).symm
    show (fR n ((M.obj n).smul b v)).val i = ((G i).obj n).zero
    rw [hb, fsHom (regMod A.ring) (M.obj n) (fun c => (M.obj n).smul c v) (fun c d => (M.obj n).add_smul c d v),
      fsHom _ _ (fR n) (fA n)]
    refine (dsVal (fun i => (G i).obj n) i p _).trans ((fsCongr _ (fun j => ?_)).trans (fsZ _ p))
    show ((fR n ((M.obj n).smul (A.ring.mul _ (a j)) v))).val i = _
    rw [(M.obj n).mul_smul, fS]
    show ((G i).obj n).smul _ ((fR n ((M.obj n).smul (a j) v)).val i) = _
    rw [Classical.choose_spec (hS j) i (notMemU i p _ hi j)]; exact smZ _ _
  let fsh : ∀ n, ModHom (M.obj n) (D.obj n) := fun n =>
    ⟨fun v => ⟨comp n v, csupp n v⟩,
     fun v w => Subtype.ext (funext fun i => mhExt (fun b => by
      show (fR n ((M.obj n).smul b ((M.obj n).add v w))).val i = _
      rw [(M.obj n).smul_add, fA]; rfl)),
     fun c v => Subtype.ext (funext fun i => mhExt (fun b => by
      show (fR n ((M.obj n).smul b ((M.obj n).smul c v))).val i = _
      rw [← (M.obj n).mul_smul]; rfl))⟩
  have fshC : ∀ n v, (D.d n).fn ((fsh n).fn v) = (fsh (n - 1)).fn ((M.d n).fn v) := fun n v =>
    Subtype.ext (funext fun i => mhExt (fun b => by
      have h := congrArg (fun u : (E.obj (n - 1)).Carrier => u.val i) (fC n ((M.obj n).smul b v))
      rw [(M.d n).map_smul] at h; exact h))
  obtain ⟨S, gs, hsupp, ⟨Hs⟩⟩ := hc I F ⟨fsh, fshC⟩
  have ev : ∀ k (i : I) (φ : ((F i).obj k).Carrier) (c : R.Carrier),
      φ.fn (A.ring.mul A.ring.one (A.algMap c)) = ((G i).obj k).smul c (φ.fn A.ring.one) := by
    intro k i φ c
    rw [A.ring.one_mul, ← A.ring.mul_one (A.algMap c)]; exact φ.map_smul c A.ring.one
  let gR : ∀ n, (M.obj n).Carrier → (E.obj n).Carrier := fun n v =>
    ⟨fun i => (((gs.f n).fn v).val i).fn A.ring.one,
     ⟨S, fun i hi => by
        show (((gs.f n).fn v).val i).fn A.ring.one = ((G i).obj n).zero
        rw [hsupp n v i hi]; rfl⟩⟩
  let hR : ∀ n, (M.obj n).Carrier → (E.obj (n + 1)).Carrier := fun n v =>
    ⟨fun i => (((Hs.h n).fn v).val i).fn A.ring.one,
     ((Hs.h n).fn v).property.elim fun L hL => ⟨L, fun i hi => by
        show (((Hs.h n).fn v).val i).fn A.ring.one = ((G i).obj (n + 1)).zero
        rw [hL i hi]; rfl⟩⟩
  refine ⟨S, ⟨fun n => ⟨gR n, fun v w => Subtype.ext (funext fun i =>
      congrArg (fun u : (D.obj n).Carrier => (u.val i).fn A.ring.one) ((gs.f n).map_add v w)),
    fun c v => Subtype.ext (funext fun i =>
      (congrArg (fun u : (D.obj n).Carrier => (u.val i).fn A.ring.one)
        ((gs.f n).map_smul (A.algMap c) v)).trans (ev n i _ c))⟩,
    fun n v => Subtype.ext (funext fun i =>
      congrArg (fun u : (D.obj (n - 1)).Carrier => (u.val i).fn A.ring.one) (gs.comm n v))⟩,
    fun n v i hi => by show (((gs.f n).fn v).val i).fn A.ring.one = _; rw [hsupp n v i hi]; rfl,
    ⟨⟨fun n => ⟨hR n, fun v w => Subtype.ext (funext fun i =>
      congrArg (fun u : (D.obj (n + 1)).Carrier => (u.val i).fn A.ring.one) ((Hs.h n).map_add v w)),
    fun c v => Subtype.ext (funext fun i =>
      (congrArg (fun u : (D.obj (n + 1)).Carrier => (u.val i).fn A.ring.one)
        ((Hs.h n).map_smul (A.algMap c) v)).trans (ev (n + 1) i _ c))⟩, fun n v => ?_⟩⟩⟩
  apply Subtype.ext; funext i
  have e1 : n + 1 - 1 = n := Int.add_sub_cancel n 1
  have e2 : n - 1 + 1 = n := Int.sub_add_cancel n 1
  have h := congrArg (fun u : (D.obj n).Carrier => (u.val i).fn A.ring.one) (Hs.homotopy n v)
  have k1 : ((cast (by rw [e1]) ((D.d (n + 1)).fn ((Hs.h n).fn v)) : (D.obj n).Carrier).val i).fn
      A.ring.one = (cast (by rw [e1]) ((E.d (n + 1)).fn (hR n v)) : (E.obj n).Carrier).val i := by
    rw [castVal F i e1 (h2 := by rw [e1]), castFn A (G i) e1 (h2 := by rw [e1]),
      castVal G i e1 (h2 := by rw [e1])] <;> rfl
  have k2 : ((cast (by rw [e2]) ((Hs.h (n - 1)).fn ((M.d n).fn v)) : (D.obj n).Carrier).val i).fn
      A.ring.one = (cast (by rw [e2]) (hR (n - 1) ((M.d n).fn v)) : (E.obj n).Carrier).val i := by
    rw [castVal F i e2 (h2 := by rw [e2]), castFn A (G i) e2 (h2 := by rw [e2]),
      castVal G i e2 (h2 := by rw [e2])] <;> rfl
  have hv : (fR n v).val i = (((fsh n).fn v).val i).fn A.ring.one :=
    congrArg (fun w => (fR n w).val i) ((M.obj n).one_smul v).symm
  show ((G i).obj n).add ((fR n v).val i) (((G i).obj n).neg ((gR n v).val i)) =
    ((G i).obj n).add ((cast _ ((E.d (n + 1)).fn (hR n v)) : (E.obj n).Carrier).val i)
      ((cast _ (hR (n - 1) ((M.d n).fn v)) : (E.obj n).Carrier).val i)
  rw [← k1, ← k2, hv]
  exact h

end OMA.S_mo_266447.Proof

open OMA.S_mo_266447 OMA.S_mo_266447.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_266447.main :=
  ⟨fun R A h => pt1 R A h, fun R A hA hS M => pt2 R A hA hS M,
   fun R A hA hS => ⟨fun M N f => pt3a R A M N f, fun P => pt3b R A hA hS P,
     fun M => pt3c R A hS M, fun Q N g hg => pt3d R A hA Q N g hg, fun Q hQ => pt3e R A hA hS Q hQ⟩,
   fun R A hA hS M => ⟨pt4a R A hA M, pt4b R A hS M⟩⟩
