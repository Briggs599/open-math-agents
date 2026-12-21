import OMAStatements.S_mo_180171

namespace P180
open OMA.S_mo_180171 renaming simplicesOfDim → SD, FinSimpComplex → FC, isSublist → iS, preimageSubcomplex → PS, coneComplex → CC, IsBoundary → IB, IsCycle → IC, InclInducesHomologyIso → II, preimageInclusion → PIn, F2HomologyEquiv → HE, Homologous → Ho, inclChainMap → IM, relSimplicesOfDim → RSD, IsF2Acyclic → FA, coneProj → CPj, homZero → HZ, vecZero → VZ, vecAdd → VA, IsHomologyQuasifib → HQ, HasHomologyQuasifib → HHQ, SimpMap → SM, cycleZero → CZ, cycleAdd → CA, IsRelCycle → IRC, IsRelBoundary → IRB, RelAcyclic → RAc, relDimC → RDC, FaceConn → FCn, IsConnected → ICn, matMulVec → MV, IsStrictlySorted → ISS, foldXor → FX, twoPts → TP, delta0 → D0, delta1 → D1
open OMA.S_mo_180171
def lx {α} (L : List α) (h : α → Bool) : Bool := L.foldr (λ a b => xor (h a) b) false
theorem Qa {α} (h : α → Bool) : lx [] h = false := rfl
theorem Qb {α} (a : α) (L) (h : α → Bool) : lx (a :: L) h = xor (h a) (lx L h) := rfl
theorem Qc {α} (L : List α) (h : α → Bool) :
  FX (m := L.length) (λ i => h (L.get i)) = lx L h := by
 induction L with
 | nil => rfl
 | cons a L ih => exact congrArg (xor (h a)) ih
theorem Qd {α} (L : List α) {f g : α → Bool} (e : ∀ a ∈ L, f a = g a) : lx L f = lx L g := by
 induction L with
 | nil => rfl
 | cons a L ih =>
  simp only [Qb, e a (List.mem_cons_self ..), ih (λ b hb => e b (List.mem_cons_of_mem _ hb))]
theorem Qe {α} (L : List α) (f g : α → Bool) : lx L (λ a => xor (f a) (g a)) = xor (lx L f) (lx L g) := by
 induction L with
 | nil => rfl
 | cons a L ih => simp only [Qb, ih]; cases f a <;> cases g a <;> cases lx L f <;> cases lx L g <;> rfl
theorem Qf {α} (L : List α) (c : Bool) (f : α → Bool) : lx L (λ a => c && f a) = (c && lx L f) := by
 induction L with
 | nil => cases c <;> rfl
 | cons a L ih => simp only [Qb, ih]; cases c <;> simp
theorem Qg {α} (L : List α) : lx L (λ _ => false) = false := by
 induction L with
 | nil => rfl
 | cons a L ih => simp [Qb, ih]
theorem Qh {α} (L M : List α) (h : α → Bool) : lx (L ++ M) h = xor (lx L h) (lx M h) := by
 induction L with
 | nil => simp [Qa]
 | cons a L ih => simp only [List.cons_append, Qb, ih, Bool.xor_assoc]
theorem Qi {α β} (L : List α) (f : α → β) (h : β → Bool) : lx (L.map f) h = lx L (λ a => h (f a)) := by
 induction L with
 | nil => rfl
 | cons a L ih => simp only [List.map_cons, Qb, ih]
theorem Qj {α} (L : List α) (p h : α → Bool) : lx (L.filter p) h = lx L (λ a => p a && h a) := by
 induction L with
 | nil => rfl
 | cons a L ih => cases hp : p a <;> simp [List.filter_cons, hp, Qb, ih]
theorem Qk {α β} (L : List α) (M : List β) (f : α → β → Bool) :
  lx L (λ a => lx M (f a)) = lx M (λ b => lx L (λ a => f a b)) := by
 induction L with
 | nil => exact (Qg M).symm
 | cons a L ih => simp only [Qb, ih]; rw [Qe]
theorem Ql {α} {L M : List α} (p : L.Perm M) (h : α → Bool) : lx L h = lx M h :=
 List.Perm.foldr_eq' p (λ x _ y _ z => by cases h x <;> cases h y <;> cases z <;> rfl) false
theorem Qm {α} {L M : List α} (dL : L.Nodup) (dM : M.Nodup) (h : α → Bool)
  (e : ∀ a, h a = true → (a ∈ L ↔ a ∈ M)) : lx L h = lx M h := by
 have k : ∀ N : List α, lx N h = lx (N.filter h) h := λ N => by
  rw [Qj]; exact Qd _ (λ a _ => by cases h a <;> rfl)
 rw [k L, k M]
 apply Ql
 rw [List.perm_ext_iff_of_nodup (dL.filter _) (dM.filter _)]
 intro a; simp only [List.mem_filter]
 constructor
 ·rintro ⟨h1, h2⟩; exact ⟨(e a h2).1 h1, h2⟩
 ·rintro ⟨h1, h2⟩; exact ⟨(e a h2).2 h1, h2⟩
theorem Qn {n} : ∀ (s t : List (Fin n)), iS s t = true ↔ s.Sublist t
 | [], t => by simp [iS]
 | a :: as, [] => by simp [iS]
 | a :: as, b :: bs => by
  simp only [iS]
  by_cases h : a = b
  ·subst h; simp [Qn as bs]
  ·have : (a == b) = false := by simpa using h
   rw [this]; simp only [Bool.false_eq_true, ↓reduceIte, Qn (a :: as) bs]
   rw [List.sublist_cons_iff]; simp [h]
variable {n : Nat}
abbrev LL (n : Nat) := List (List (Fin n))
def dc (L : LL n) (v : Fin L.length → Bool) (s : List (Fin n)) : Bool :=
 if h : s ∈ L then v ⟨L.idxOf s, List.idxOf_lt_length_of_mem h⟩ else false
theorem Qo {L : LL n} (nd : L.Nodup) (v : Fin L.length → Bool) (i : Fin L.length) :
  dc L v (L.get i) = v i := by
 have hm : L.get i ∈ L := List.get_mem L i
 simp only [dc, hm, dite_true]
 congr 1; apply Fin.ext; exact nd.idxOf_getElem i.1 i.2
theorem Qp {L : LL n} (v : Fin L.length → Bool) {s} (h : s ∉ L) : dc L v s = false := by
 simp [dc, h]
theorem Qq {L : LL n} (g : List (Fin n) → Bool) {s} (h : s ∈ L) :
  dc L (λ i => g (L.get i)) s = g s := by
 simp only [dc, h, dite_true]; exact congrArg g (List.getElem_idxOf _)
theorem Qr {L : LL n} (u v : Fin L.length → Bool) (s) :
  dc L (λ i => xor (u i) (v i)) s = xor (dc L u s) (dc L v s) := by
 unfold dc; split <;> rfl
theorem Qs {L : LL n} (s) : dc L (λ _ => false) s = false := by
 unfold dc; split <;> rfl
def gm (T : Nat → LL n) (d : Nat) : F2Mat (T d).length (T (d+1)).length :=
 λ i j => iS ((T d).get i) ((T (d+1)).get j)
def bf (M : LL n) (G : List (Fin n) → Bool) (s : List (Fin n)) : Bool :=
 lx M (λ t => iS s t && G t)
theorem Qt {M : LL n} {G H : List (Fin n) → Bool} (e : ∀ t ∈ M, G t = H t) (s) :
  bf M G s = bf M H s := Qd _ (λ t ht => by rw [e t ht])
theorem Qu (T : Nat → LL n) (nd : (T (d+1)).Nodup) (v) (i) :
  MV (gm T d) v i = bf (T (d+1)) (dc _ v) ((T d).get i) := by
 unfold MV bf
 rw [← Qc]
 exact congrArg FX (funext λ j => by simp only [gm, Qo nd])
theorem mz (T : Nat → LL n) (nd : (T (d+1)).Nodup) (v) :
  MV (gm T d) v = VZ _ ↔ ∀ s ∈ T d, bf (T (d+1)) (dc _ v) s = false := by
 constructor
 ·intro h s hs
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hs
  rw [← Qu T nd, h]; rfl
 ·intro h; funext i; rw [Qu T nd]; exact h _ (List.get_mem _ _)
def Bf (T : Nat → LL n) (d : Nat) (G : List (Fin n) → Bool) : Prop :=
 ∃ H, ∀ s ∈ T d, bf (T (d+1)) H s = G s
theorem mb (T : Nat → LL n) (nd0 : (T d).Nodup) (nd : (T (d+1)).Nodup) (v) :
  (∃ w, MV (gm T d) w = v) ↔ Bf T d (dc _ v) := by
 constructor
 ·rintro ⟨w, rfl⟩
  refine ⟨dc _ w, λ s hs => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hs
  rw [Qo nd0, Qu T nd]
 ·rintro ⟨H, hH⟩
  refine ⟨λ j => H ((T (d+1)).get j), funext λ i => ?_⟩
  rw [Qu T nd, Qt (λ t ht => Qq H ht), hH _ (List.get_mem _ _), Qo nd0]
variable {n : Nat}
def fc {α} : List α → List (List α)
 | [] => []
 | x :: u => u :: (fc u).map (x :: ·)
theorem Qv {α} : ∀ (u t : List α), t ∈ fc u ↔ t.Sublist u ∧ t.length + 1 = u.length
 | [], t => by simp [fc]
 | x :: u, t => by
  simp only [fc, List.mem_cons, List.mem_map, Qv u, List.length_cons]
  constructor
  ·rintro (rfl | ⟨r, ⟨h1, h2⟩, rfl⟩)
   ·exact ⟨List.sublist_cons_self _ _, rfl⟩
   ·exact ⟨h1.cons_cons _, by simp [h2]⟩
  ·rintro ⟨h1, h2⟩
   rcases List.sublist_cons_iff.1 h1 with h | ⟨r, rfl, hr⟩
   ·exact Or.inl (h.eq_of_length (by omega))
   ·exact Or.inr ⟨r, ⟨hr, by simp at h2; omega⟩, rfl⟩
theorem Qw {α} : ∀ (u : List α), u.Nodup → (fc u).Nodup
 | [], _ => List.nodup_nil
 | x :: u, h => by
  rw [List.nodup_cons] at h
  simp only [fc, List.nodup_cons, List.mem_map]
  refine ⟨?_, List.Pairwise.map _ (λ a b h e => h (List.cons.inj e).2) (Qw u h.2)⟩
  rintro ⟨r, hr, e⟩
  exact h.1 (e ▸ List.mem_cons_self ..)
theorem Qx : ∀ (u s : List (Fin n)), u.Nodup → s.Sublist u →
  lx (fc u) (λ t => iS s t) = decide ((u.length - s.length) % 2 = 1)
 | [], s, _, h => by rw [List.sublist_nil.1 h]; rfl
 | x :: u, s, nd, h => by
  rw [List.nodup_cons] at nd
  simp only [fc, Qb, Qi]
  rcases List.sublist_cons_iff.1 h with h' | ⟨r, rfl, hr⟩
  ·have hx : x ∉ s := λ m => nd.1 (h'.subset m)
   have e : ∀ t : List (Fin n), iS s (x :: t) = iS s t := by
    intro t
    apply Bool.eq_iff_iff.2
    rw [Qn, Qn, List.sublist_cons_iff]
    constructor
    ·rintro (h | ⟨r, rfl, _⟩)
     ·exact h
     ·exact absurd (List.mem_cons_self ..) hx
    ·exact Or.inl
   simp only [e, Qx u s nd.2 h', (Qn s u).2 h', List.length_cons]
   have := h'.length_le
   by_cases hp : (u.length - s.length) % 2 = 1
   ·have : ¬ (u.length + 1 - s.length) % 2 = 1 := by omega
    simp [hp, this]
   ·have : (u.length + 1 - s.length) % 2 = 1 := by omega
    simp [hp, this]
  ·have e1 : iS (x :: r) u = false := by
    apply Bool.eq_false_iff.2; intro hh; rw [Qn] at hh
    exact nd.1 (hh.subset (List.mem_cons_self ..))
   have e2 : ∀ t, iS (x :: r) (x :: t) = iS r t := by intro t; simp [iS]
   simp only [e1, e2, Qx u r nd.2 hr, List.length_cons]
   have : u.length + 1 - (r.length + 1) = u.length - r.length := by omega
   simp only [this, Bool.false_xor]
theorem Qy : ∀ l : List (Fin n), ISS l → l.Pairwise (λ a b => a.val < b.val)
 | [], _ => List.Pairwise.nil
 | [_], _ => List.pairwise_singleton _ _
 | a :: b :: t, ⟨h1, h2⟩ => by
  have ih := Qy (b :: t) h2
  refine List.pairwise_cons.2 ⟨?_, ih⟩
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  ·exact h1
  ·exact Nat.lt_trans h1 ((List.pairwise_cons.1 ih).1 x hx)
theorem Qz {l : List (Fin n)} (h : ISS l) : l.Nodup :=
 (Qy l h).imp (λ h e => by subst e; exact Nat.lt_irrefl _ h)
theorem QA {K : FC} {d s} : s ∈ SD K d ↔ s ∈ K.simplices ∧ s.length = d + 1 := by
 simp [SD, List.mem_filter]
theorem QB (K : FC) (d) : (SD K d).Nodup := K.nodup.filter _
theorem QC (K : FC) (k) (s u : List (Fin K.n)) (hu : u ∈ K.simplices) (hl : u.length = k + 2) :
  lx (SD K k) (λ t => iS s t && iS t u) =
   (iS s u && decide ((u.length - s.length) % 2 = 1)) := by
 have und := Qz (K.nonempty_sorted u hu).2
 rw [Qm (QB K k) (Qw u und)]
 ·rw [Qd _ (λ t ht => by rw [(Qn t u).2 ((Qv u t).1 ht).1, Bool.and_true])]
  cases hs : iS s u
  ·rw [Bool.false_and, ← Qg (fc u)]
   apply Qd; intro t ht
   apply Bool.eq_false_iff.2; intro h; rw [Qn] at h
   have := (Qn s u).2 (h.trans ((Qv u t).1 ht).1)
   rw [hs] at this; exact Bool.noConfusion this
  ·rw [Qx u s und ((Qn s u).1 hs)]; rfl
 ·intro t ht
  simp only [Bool.and_eq_true] at ht
  have htu := (Qn t u).1 ht.2
  rw [QA, Qv]
  constructor
  ·rintro ⟨_, h⟩; exact ⟨htu, by omega⟩
  ·rintro ⟨_, h⟩
   refine ⟨K.downward_closed u hu t ?_ ht.2, by omega⟩
   intro e; subst e; simp at h; omega
variable {n : Nat}
theorem QD {α} (L : List α) (c : Bool) (f : α → Bool) : lx L (λ a => f a && c) = (lx L f && c) := by
 rw [show (λ a => f a && c) = (λ a => c && f a) from funext λ a => Bool.and_comm _ _, Qf,
  Bool.and_comm]
theorem QE (M N : LL n) (E : List (Fin n) → Bool) (s) :
  bf M (bf N E) s = lx N (λ u => lx M (λ t => iS s t && iS t u) && E u) := by
 unfold bf
 rw [show (λ t => iS s t && lx N (λ u => iS t u && E u)) =
  (λ t => lx N (λ u => iS s t && (iS t u && E u))) from funext λ t => (Qf ..).symm,
  Qk]
 apply Qd; intro u _
 rw [← QD]; apply Qd; intro t _; rw [Bool.and_assoc]
theorem dd (K : FC) (k) (E : List (Fin K.n) → Bool) (s) (hs : s ∈ SD K k) :
  bf (SD K (k+1)) (bf (SD K (k+2)) E) s = false := by
 rw [QE, ← Qg (SD K (k+2))]
 apply Qd; intro u hu
 rw [QA] at hu hs
 obtain ⟨h1, h2⟩ := hu; obtain ⟨_, h3⟩ := hs
 rw [QC K (k+1) s u h1 (by omega)]
 have : ¬ (u.length - s.length) % 2 = 1 := by omega
 simp [this]
theorem ed (K : FC) (H : List (Fin K.n) → Bool) :
  lx (SD K 0) (bf (SD K 1) H) = false := by
 unfold bf
 rw [Qk, ← Qg (SD K 1)]
 apply Qd; intro u hu
 rw [QA] at hu
 have hk := QC K 0 [] u hu.1 hu.2
 simp only [iS, Bool.true_and] at hk
 rw [QD, hk, hu.2]; simp
def sp (L : LL n) (G : List (Fin n) → Bool) : Prop := ∀ s, G s = true → s ∈ L
def rs (L : LL n) (G : List (Fin n) → Bool) (s : List (Fin n)) : Bool := decide (s ∈ L) && G s
theorem QF (L : LL n) (G) : sp L (rs L G) := λ s h => by
 simp only [rs, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
theorem QG {L : LL n} (G) {s} (h : s ∈ L) : rs L G s = G s := by simp [rs, h]
theorem QH {L : LL n} (G) {s} (h : s ∉ L) : rs L G s = false := by simp [rs, h]
theorem QI {L : LL n} {G} (h : sp L G) {s} (hs : s ∉ L) : G s = false :=
 Bool.eq_false_iff.2 λ e => hs (h s e)
def Zf (T : Nat → LL n) : Nat → (List (Fin n) → Bool) → Prop
 | 0, _ => True
 | k+1, G => ∀ s ∈ T k, bf (T (k+1)) G s = false
structure Pr (n : Nat) where
 T1 : Nat → LL n
 T2 : Nat → LL n
 TR : Nat → LL n
 p : List (Fin n) → Bool
 n1 : ∀ d, (T1 d).Nodup
 n2 : ∀ d, (T2 d).Nodup
 h1 : ∀ d s, s ∈ T1 d ↔ s ∈ T2 d ∧ p s = true
 hR : ∀ d s, s ∈ TR d ↔ s ∈ T2 d ∧ p s = false
 dn : ∀ d s t, s ∈ T2 d → t ∈ T2 (d+1) → p t = true → iS s t = true → p s = true
 d2 : ∀ d E s, s ∈ T2 d → bf (T2 (d+1)) (bf (T2 (d+2)) E) s = false
 tr : ∀ d, TR d = (T2 d).filter (λ s => !p s)
namespace Pr
variable (X : Pr n)
theorem c1 {k G} (hG : sp (X.T1 (k+1)) G) (s) : bf (X.T2 (k+1)) G s = bf (X.T1 (k+1)) G s := by
 unfold bf
 apply Qm (X.n2 _) (X.n1 _)
 intro t ht
 have : t ∈ X.T1 (k+1) := hG t (by simp only [Bool.and_eq_true] at ht; exact ht.2)
 exact ⟨λ _ => this, λ _ => ((X.h1 _ _).1 this).1⟩
theorem c2 {k} (G) {s} (hs : s ∈ X.T2 k) (hp : p X s = false) : bf (X.T1 (k+1)) G s = false := by
 unfold bf; rw [← Qg (X.T1 (k+1))]; apply Qd; intro t ht
 rw [X.h1] at ht
 cases h : iS s t
 ·rfl
 ·have := X.dn k s t hs ht.1 ht.2 h; rw [hp] at this; exact Bool.noConfusion this
theorem c3 {k} (G) {s} (hs : s ∈ X.TR k) : bf (X.T2 (k+1)) G s = bf (X.TR (k+1)) G s := by
 rw [X.hR] at hs
 unfold bf; rw [X.tr, Qj]; apply Qd; intro t ht
 cases h : iS s t
 ·simp
 ·cases hp : X.p t
  ·rfl
  ·have := X.dn k s t hs.1 ht hp h; rw [hs.2] at this; exact Bool.noConfusion this
theorem mR {d s} (h : s ∈ X.TR d) : s ∈ X.T2 d := ((X.hR d s).1 h).1
theorem QJ {d s} (h : s ∈ X.T1 d) : s ∈ X.T2 d := ((X.h1 d s).1 h).1
theorem QK {d s} (h : s ∈ X.TR d) : s ∉ X.T1 d := λ h' => by
 have := ((X.h1 d s).1 h').2; rw [((X.hR d s).1 h).2] at this; exact Bool.noConfusion this
theorem QL {d s} (h : s ∈ X.T2 d) : s ∈ X.T1 d ∨ s ∈ X.TR d := by
 cases hp : X.p s
 ·exact Or.inr ((X.hR d s).2 ⟨h, hp⟩)
 ·exact Or.inl ((X.h1 d s).2 ⟨h, hp⟩)
def QM (d : Nat) : Prop :=
 (∀ G, sp (X.T1 d) G → Zf X.T1 d G → Zf X.T2 d G) ∧
 (∀ G, sp (X.T1 d) G → Zf X.T1 d G → Bf X.T2 d G → Bf X.T1 d G) ∧
 (∀ G, sp (X.T2 d) G → Zf X.T2 d G → ∃ G1, sp (X.T1 d) G1 ∧ Zf X.T1 d G1 ∧
  Bf X.T2 d (λ s => xor (G s) (G1 s)))
def RA (d : Nat) : Prop := ∀ q, sp (X.TR d) q → Zf X.TR d q → Bf X.TR d q
theorem QN : ∀ d G, sp (X.T1 d) G → Zf X.T1 d G → Zf X.T2 d G
 | 0, _, _, _ => trivial
 | k+1, G, hG, hz => λ s hs => by
  rw [X.c1 hG]
  rcases X.QL hs with h | h
  ·exact hz s h
  ·exact X.c2 G hs ((X.hR k s).1 h).2
theorem QO (h : ∀ d, X.QM d) (d) : X.RA d := by
 intro q hq hz
 cases d with
 | zero =>
  obtain ⟨G1, h1, _, H, hH⟩ := (h 0).2.2 q (λ s e => X.mR (hq s e)) trivial
  refine ⟨H, λ s hs => ?_⟩
  rw [← X.c3 H hs, hH s (X.mR hs)]; show xor (q s) (G1 s) = q s
  rw [QI h1 (X.QK hs)]; simp
 | succ k =>
  have hb : ∀ s ∈ X.T2 k, s ∉ X.T1 k → bf (X.T2 (k+1)) q s = false := by
   intro s hs hn
   rcases X.QL hs with h' | h'
   ·exact absurd h' hn
   ·rw [X.c3 q h']; exact hz s h'
  let c := rs (X.T1 k) (bf (X.T2 (k+1)) q)
  have hc : ∀ s ∈ X.T2 k, bf (X.T2 (k+1)) q s = c s := by
   intro s hs
   show _ = rs (X.T1 k) (bf (X.T2 (k+1)) q) s
   by_cases m : s ∈ X.T1 k
   ·rw [QG _ m]
   ·rw [QH _ m, hb s hs m]
  have zc : Zf X.T1 k c := by
   cases k with
   | zero => trivial
   | succ j =>
    intro s hs
    rw [← X.c1 (QF _ _), ← Qt (λ t ht => hc t ht)]
    exact X.d2 j q s (X.QJ hs)
  obtain ⟨A, hA⟩ := (h k).2.1 c (QF _ _) zc ⟨q, hc⟩
  let A' := rs (X.T1 (k+1)) A
  have hA' : ∀ s ∈ X.T1 k, bf (X.T1 (k+1)) A' s = c s := λ s hs => by
   rw [← hA s hs]; exact Qt (λ t ht => QG _ ht) s
  let b := λ s => xor (q s) (A' s)
  have zb : Zf X.T2 (k+1) b := by
   intro s hs
   show lx _ _ = _
   rw [show (λ t => iS s t && b t) = (λ t => xor (iS s t && q t) (iS s t && A' t))
    from funext λ t => by cases iS s t <;> rfl, Qe]
   show xor (bf _ q s) (bf _ A' s) = false
   rw [X.c1 (QF _ _)]
   rcases X.QL hs with h' | h'
   ·rw [hA' s h', hc s hs]; simp
   ·rw [X.c2 A' hs ((X.hR k s).1 h').2, hb s hs (X.QK h')]; rfl
  have sb : sp (X.T2 (k+1)) b := by
   intro s e
   change xor (q s) (A' s) = true at e
   cases e1 : q s
   ·rw [e1, Bool.false_xor] at e; exact X.QJ (QF _ _ s e)
   ·exact X.mR (hq s e1)
  obtain ⟨G1, h1, _, E, hE⟩ := (h (k+1)).2.2 b sb zb
  refine ⟨E, λ s hs => ?_⟩
  rw [← X.c3 E hs, hE s (X.mR hs)]
  show xor (xor (q s) (rs _ A s)) (G1 s) = q s
  rw [QI h1 (X.QK hs), QH _ (X.QK hs)]; simp
theorem QP (h : ∀ d, X.RA d) (d) : X.QM d := by
 refine ⟨X.QN d, ?_, ?_⟩
 ·intro G hG _ ⟨H, hH⟩
  have zq : Zf X.TR (d+1) (rs (X.TR (d+1)) H) := by
   intro s hs
   rw [← Qt (λ t ht => (QG H ht).symm), ← X.c3 H hs, hH s (X.mR hs), QI hG (X.QK hs)]
  obtain ⟨E, hE⟩ := h (d+1) _ (QF _ _) zq
  let H' := λ t => xor (H t) (bf (X.T2 (d+2)) E t)
  have h0 : ∀ t ∈ X.TR (d+1), H' t = false := by
   intro t ht
   show xor _ _ = _
   rw [X.c3 E ht, hE t ht, QG H ht]; simp
  refine ⟨rs (X.T1 (d+1)) H', λ s hs => ?_⟩
  rw [← X.c1 (QF _ _)]
  have : bf (X.T2 (d+1)) (rs (X.T1 (d+1)) H') s = bf (X.T2 (d+1)) H' s := by
   apply Qt; intro t ht
   rcases X.QL ht with h' | h'
   ·exact QG _ h'
   ·rw [QH _ (X.QK h'), h0 t h']
  rw [this]
  show lx _ _ = _
  rw [show (λ t => iS s t && H' t) = (λ t => xor (iS s t && H t)
   (iS s t && bf (X.T2 (d+2)) E t)) from funext λ t => by cases iS s t <;> rfl, Qe]
  show xor (bf _ H s) (bf _ (bf _ E) s) = _
  rw [hH s (X.QJ hs), X.d2 d E s (X.QJ hs)]; simp
 ·intro G hG hz
  have zq : Zf X.TR d (rs (X.TR d) G) := by
   cases d with
   | zero => trivial
   | succ k =>
    intro s hs
    rw [← Qt (λ t ht => (QG G ht).symm), ← X.c3 G hs]
    exact hz s (X.mR hs)
  obtain ⟨E, hE⟩ := h d _ (QF _ _) zq
  let G1 := rs (X.T1 d) (λ s => xor (G s) (bf (X.T2 (d+1)) E s))
  have eG : ∀ s ∈ X.T2 d, G1 s = xor (G s) (bf (X.T2 (d+1)) E s) := by
   intro s hs
   show rs (X.T1 d) _ s = _
   rcases X.QL hs with h' | h'
   ·exact QG _ h'
   ·rw [QH _ (X.QK h'), X.c3 E h', hE s h', QG G h']; simp
  refine ⟨G1, QF _ _, ?_, E, λ s hs => ?_⟩
  ·cases d with
   | zero => trivial
   | succ k =>
    intro s hs
    rw [← X.c1 (QF _ _), Qt eG]
    show lx _ _ = _
    rw [show (λ t => iS s t && xor (G t) (bf (X.T2 (k+2)) E t)) = (λ t => xor (iS s t && G t)
     (iS s t && bf (X.T2 (k+2)) E t)) from funext λ t => by cases iS s t <;> rfl, Qe]
    show xor (bf _ G s) (bf _ (bf _ E) s) = _
    rw [hz s (X.QJ hs), X.d2 k E s (X.QJ hs)]; rfl
  ·show _ = xor (G s) (G1 s)
   rw [eG s hs]; cases G s <;> cases bf (X.T2 (d+1)) E s <;> rfl
theorem QQ : (∀ d, X.QM d) ↔ (∀ d, X.RA d) := ⟨λ h => X.QO h, λ h => X.QP h⟩
end Pr
variable {n : Nat}
theorem QR {α} [BEq α] [LawfulBEq α] {L : List α} (nd : L.Nodup) (t : α) (g : α → Bool) :
  lx L (λ x => (x == t) && g x) = (decide (t ∈ L) && g t) := by
 by_cases h : t ∈ L
 ·rw [Qm (M := [t]) nd (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩) _ (λ x hx => by
   simp only [Bool.and_eq_true, beq_iff_eq] at hx; obtain ⟨rfl, -⟩ := hx; simp [h])]
  simp [Qb, Qa, h]
 ·rw [Qm (M := []) nd List.nodup_nil _ (λ x hx => by
   simp only [Bool.and_eq_true, beq_iff_eq] at hx; obtain ⟨rfl, -⟩ := hx; simp [h])]
  simp [Qa, h]
theorem QS (K : FC) (d) (v : F2Vec (dimC K d)) :
  IC K d v ↔ Zf (SD K) d (dc _ v) := by
 cases d with
 | zero => exact ⟨λ _ => trivial, λ _ => trivial⟩
 | succ k => exact mz (SD K) (QB K _) v
theorem QT (K : FC) (d) (v : F2Vec (dimC K d)) :
  IB K d v ↔ Bf (SD K) d (dc _ v) := mb _ (QB K _) (QB K _) v
theorem QU (L : LL n) (v) : sp L (dc L v) := λ s h => by
 by_cases m : s ∈ L
 ·exact m
 ·rw [Qp v m] at h; exact Bool.noConfusion h
theorem QV {L : LL n} {G} (h : sp L G) : dc L (λ i => G (L.get i)) = G := by
 funext s
 by_cases m : s ∈ L
 ·exact Qq G m
 ·rw [Qp _ m, QI h m]
theorem QW (h : n = n) : ∀ t : List (Fin n), t.map (Fin.cast h) = t
 | [] => rfl
 | a :: t => by rw [List.map_cons, QW h t]; rfl
theorem QX {T : Nat → LL n} {d G H} (e : ∀ s ∈ T d, G s = H s) : Bf T d G → Bf T d H :=
 λ ⟨E, hE⟩ => ⟨E, λ s hs => (hE s hs).trans (e s hs)⟩
theorem QY (L1 : LL n) (nd1 : L1.Nodup) (v : Fin L1.length → Bool) (t) (hh : n = n) :
  FX (m := L1.length) (λ i => if (L1.get i).map (Fin.cast hh) == t then v i else false) = dc L1 v t := by
 have e : (λ i => if (L1.get i).map (Fin.cast hh) == t then v i else false) =
   (λ i => (λ x => (x == t) && dc L1 v x) (L1.get i)) := funext λ i => by
  show _ = ((L1.get i == t) && dc L1 v (L1.get i))
  rw [QW, Qo nd1]; cases (L1.get i == t) <;> rfl
 rw [e]; refine (Qc L1 (λ x => (x == t) && dc L1 v x)).trans ?_; rw [QR nd1]
 by_cases h1 : t ∈ L1
 ·simp [h1]
 ·simp [h1, Qp v h1]
section PM
variable {n : Nat} (S1 : LL n) (a1 : S1.Nodup) (b1 : ∀ s ∈ S1, s ≠ [] ∧ ISS s)
 (c1 : ∀ s ∈ S1, ∀ t : List (Fin n), t ≠ [] → iS t s = true → t ∈ S1)
 (S2 : LL n) (a2 : S2.Nodup) (b2 : ∀ s ∈ S2, s ≠ [] ∧ ISS s)
 (c2 : ∀ s ∈ S2, ∀ t : List (Fin n), t ≠ [] → iS t s = true → t ∈ S2)
 (hn : n = n) (sub : ∀ s ∈ S1, s.map (Fin.cast hn) ∈ S2)
theorem QZ (s) : (S1.any (λ t => t.map (Fin.cast hn) == s)) = true ↔ s ∈ S1 := by
 simp only [List.any_eq_true, QW, beq_iff_eq]
 exact ⟨λ ⟨t, h, e⟩ => e ▸ h, λ h => ⟨s, h, rfl⟩⟩
include hn sub in
theorem Q0 (s) (h : s ∈ S1) : s ∈ S2 := by have := sub s h; rwa [QW] at this
def Q1 : Pr n where
 T1 := SD (⟨n, S1, a1, b1, c1⟩ : FC)
 T2 := SD (⟨n, S2, a2, b2, c2⟩ : FC)
 TR := RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩
 p := λ s => S1.any (λ t => t.map (Fin.cast hn) == s)
 n1 := QB (⟨n, S1, a1, b1, c1⟩ : FC)
 n2 := QB (⟨n, S2, a2, b2, c2⟩ : FC)
 h1 := λ d s => by
  show s ∈ SD (⟨n, S1, a1, b1, c1⟩ : FC) d ↔ s ∈ SD (⟨n, S2, a2, b2, c2⟩ : FC) d ∧ _ = true
  rw [QA, QA, QZ S1 hn]
  exact ⟨λ h => ⟨⟨Q0 S1 S2 hn sub s h.1, h.2⟩, h.1⟩, λ h => ⟨h.2, h.1.2⟩⟩
 hR := λ d s => by
  show s ∈ List.filter _ _ ↔ _
  rw [List.mem_filter, Bool.not_eq_true']
 dn := λ d s t hs ht hp hst => by
  show _ = true
  rw [QZ S1 hn] at hp ⊢
  refine c1 t hp s ?_ hst
  intro e; rw [QA] at hs; rw [e] at hs; exact Nat.noConfusion hs.2
 d2 := λ d E s hs => dd (⟨n, S2, a2, b2, c2⟩ : FC) d E s hs
 tr := λ d => rfl
theorem Q2 (d) (v : F2Vec (dimC (⟨n, S1, a1, b1, c1⟩ : FC) d)) :
  dc (SD (⟨n, S2, a2, b2, c2⟩ : FC) d) (IM (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d v) = dc (SD (⟨n, S1, a1, b1, c1⟩ : FC) d) v := by
 funext s
 by_cases hs : s ∈ SD (⟨n, S2, a2, b2, c2⟩ : FC) d
 ·obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hs
  refine (Qo (QB _ d) _ j).trans ?_
  exact QY _ (QB _ d) v _ hn
 ·refine (Qp _ hs).trans (Qp _ ?_).symm
  intro h; exact hs (((Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).h1 d s).1 h).1
theorem Q3 (d) : RAc (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d ↔ (Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).RA d := by
 have ndR : ∀ d, (RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d).Nodup := λ d => (QB _ d).filter _
 have rc : ∀ d v, IRC (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d v ↔ Zf (Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).TR d (dc _ v) := by
  intro d v; cases d with
  | zero => exact ⟨λ _ => trivial, λ _ => trivial⟩
  | succ k => exact mz (RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩) (ndR _) v
 have rb : ∀ d v, IRB (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d v ↔ Bf (Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).TR d (dc _ v) := λ d v =>
  mb (RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩) (ndR _) (ndR _) v
 constructor
 ·intro h q hq hz
  have e : dc (RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d) (λ i : Fin (RDC (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d) => q ((RSD (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d).get i)) = q := QV hq
  have := (rb d _).1 (h _ ((rc d _).2 (by rw [e]; exact hz)))
  rwa [e] at this
 ·intro h z hz
  exact (rb d z).2 (h _ (QU _ _) ((rc d z).1 hz))
theorem Q4 (d) : II (K₁ := (⟨n, S1, a1, b1, c1⟩ : FC)) (K₂ := (⟨n, S2, a2, b2, c2⟩ : FC)) ⟨hn, sub⟩ d ↔ (Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).QM d := by
 constructor
 ·rintro ⟨_, hB, hC⟩
  refine ⟨(Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).QN d, ?_, ?_⟩
  ·intro G hG hz hb
   have e : dc (SD (⟨n, S1, a1, b1, c1⟩ : FC) d) (λ i : Fin (dimC (⟨n, S1, a1, b1, c1⟩ : FC) d) => G ((SD (⟨n, S1, a1, b1, c1⟩ : FC) d).get i)) = G := QV hG
   have hz' : IC (⟨n, S1, a1, b1, c1⟩ : FC) d (λ i : Fin (dimC (⟨n, S1, a1, b1, c1⟩ : FC) d) => G ((SD (⟨n, S1, a1, b1, c1⟩ : FC) d).get i)) := (QS (⟨n, S1, a1, b1, c1⟩ : FC) d _).2 (by rw [e]; exact hz)
   have := (QT (⟨n, S1, a1, b1, c1⟩ : FC) d _).1 (hB ⟨_, hz'⟩ ((QT (⟨n, S2, a2, b2, c2⟩ : FC) d _).2 (by rw [Q2 S1 a1 b1 c1 S2 a2 b2 c2 hn sub, e]; exact hb)))
   rwa [e] at this
  ·intro G hG hz
   have e : dc (SD (⟨n, S2, a2, b2, c2⟩ : FC) d) (λ i : Fin (dimC (⟨n, S2, a2, b2, c2⟩ : FC) d) => G ((SD (⟨n, S2, a2, b2, c2⟩ : FC) d).get i)) = G := QV hG
   have hz' : IC (⟨n, S2, a2, b2, c2⟩ : FC) d (λ i : Fin (dimC (⟨n, S2, a2, b2, c2⟩ : FC) d) => G ((SD (⟨n, S2, a2, b2, c2⟩ : FC) d).get i)) := (QS (⟨n, S2, a2, b2, c2⟩ : FC) d _).2 (by rw [e]; exact hz)
   obtain ⟨z1, hz1⟩ := hC ⟨_, hz'⟩
   refine ⟨dc _ z1.1, QU _ _, (QS (⟨n, S1, a1, b1, c1⟩ : FC) d _).1 z1.2, ?_⟩
   have := (QT (⟨n, S2, a2, b2, c2⟩ : FC) d _).1 hz1
   exact QX (λ s _ => (Qr _ _ s).trans (by rw [Q2 S1 a1 b1 c1 S2 a2 b2 c2 hn sub, e] <;> rfl)) this
 ·rintro ⟨hA, hB, hC⟩
  refine ⟨λ z => (QS (⟨n, S2, a2, b2, c2⟩ : FC) d _).2 ?_, λ z hb => ?_, λ z2 => ?_⟩
  ·rw [Q2 S1 a1 b1 c1 S2 a2 b2 c2 hn sub]; exact hA _ (QU _ _) ((QS (⟨n, S1, a1, b1, c1⟩ : FC) d _).1 z.2)
  ·refine (QT (⟨n, S1, a1, b1, c1⟩ : FC) d _).2 (hB _ (QU _ _) ((QS (⟨n, S1, a1, b1, c1⟩ : FC) d _).1 z.2) ?_)
   have := (QT (⟨n, S2, a2, b2, c2⟩ : FC) d _).1 hb; rwa [Q2 S1 a1 b1 c1 S2 a2 b2 c2 hn sub] at this
  ·obtain ⟨G1, h1, hz1, hb⟩ := hC _ (QU _ _) ((QS (⟨n, S2, a2, b2, c2⟩ : FC) d _).1 z2.2)
   have e : dc (SD (⟨n, S1, a1, b1, c1⟩ : FC) d) (λ i : Fin (dimC (⟨n, S1, a1, b1, c1⟩ : FC) d) => G1 ((SD (⟨n, S1, a1, b1, c1⟩ : FC) d).get i)) = G1 := QV h1
   have hz' : IC (⟨n, S1, a1, b1, c1⟩ : FC) d (λ i : Fin (dimC (⟨n, S1, a1, b1, c1⟩ : FC) d) => G1 ((SD (⟨n, S1, a1, b1, c1⟩ : FC) d).get i)) := (QS (⟨n, S1, a1, b1, c1⟩ : FC) d _).2 (by rw [e]; exact hz1)
   refine ⟨⟨_, hz'⟩, (QT (⟨n, S2, a2, b2, c2⟩ : FC) d _).2 ?_⟩
   exact QX (λ s _ => ((Qr _ _ s).trans (by rw [Q2 S1 a1 b1 c1 S2 a2 b2 c2 hn sub, e] <;> rfl)).symm) hb
end PM
theorem Q5 : ∀ (K₁ K₂ : FC) (ι : SubcomplexInclusion K₁ K₂),
  (∀ d, II ι d) ↔ (∀ d, RAc ι d) := by
 intro K₁ K₂ ι
 rcases K₁ with ⟨n, S1, a1, b1, c1⟩
 rcases K₂ with ⟨m, S2, a2, b2, c2⟩
 rcases ι with ⟨hn, sub⟩
 have hn' : n = m := hn
 subst hn'
 exact ⟨λ h d => (Q3 S1 a1 b1 c1 S2 a2 b2 c2 hn sub d).2 ((Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).QQ.1
   (λ d => (Q4 S1 a1 b1 c1 S2 a2 b2 c2 hn sub d).1 (h d)) d),
  λ h d => (Q4 S1 a1 b1 c1 S2 a2 b2 c2 hn sub d).2 ((Q1 S1 a1 b1 c1 S2 a2 b2 c2 hn sub).QQ.2
   (λ d => (Q3 S1 a1 b1 c1 S2 a2 b2 c2 hn sub d).1 (h d)) d)⟩
theorem Q6 {n} (L : LL n) (s) : bf L (λ _ => false) s = false :=
 (Qd _ (λ t _ => Bool.and_false _)).trans (Qg _)
theorem Q7 {n} (L : LL n) (G H) (s) : bf L (λ t => xor (G t) (H t)) s = xor (bf L G s) (bf L H s) :=
 (Qd _ (λ t _ => by cases iS s t <;> rfl)).trans (Qe _ _ _)
theorem Q8 {n} (T : Nat → LL n) (d) : Bf T d (λ _ => false) := ⟨λ _ => false, λ s _ => Q6 _ s⟩
theorem Q9 {n} {T : Nat → LL n} {d G H} : Bf T d G → Bf T d H → Bf T d (λ s => xor (G s) (H s))
 | ⟨E, hE⟩, ⟨F, hF⟩ => ⟨_, λ s hs => (Q7 _ E F s).trans (by rw [hE s hs, hF s hs])⟩
theorem bz (K : FC) (d) : IB K d (VZ _) :=
 (QT K d _).2 (QX (λ s _ => (Qs s).symm) (Q8 _ d))
theorem Wa {K : FC} {d u v} (hu : IB K d u) (hv : IB K d v) :
  IB K d (VA u v) :=
 (QT K d _).2 (QX (λ s _ => (Qr u v s).symm) (Q9 ((QT K d _).1 hu) ((QT K d _).1 hv)))
theorem Wb {K : FC} {d u v} (e : u = v) (h : IB K d u) : IB K d v := e ▸ h
theorem Wc {K : FC} {d} {a b : Cycle K d} (h : Ho K d a b) : Ho K d b a :=
 Wb (funext λ i => Bool.xor_comm _ _) h
theorem Wd {K : FC} {d} {a b c : Cycle K d} (h : Ho K d a b) (h' : Ho K d b c) :
  Ho K d a c :=
 Wb (funext λ i => by simp only [VA]; cases a.1 i <;> cases b.1 i <;> cases c.1 i <;> rfl) (Wa h h')
theorem We {K : FC} {d} (a : Cycle K d) : Ho K d a a :=
 Wb (funext λ i => by simp [VA, VZ]) (bz K d)
theorem hq {K : FC} {d} {a b : Cycle K d} (h : Quot.mk (Ho K d) a = Quot.mk _ b) :
  Ho K d a b := by
 have := congrArg (Quot.lift (λ c => Ho K d a c)
  (λ c c' hc => propext ⟨λ h1 => Wd h1 hc, λ h1 => Wd h1 (Wc hc)⟩)) h
 exact cast this (We a)
noncomputable def Wf {K1 K2 : FC} {d} (f : F2Vec (dimC K1 d) → F2Vec (dimC K2 d))
  (ha : ∀ u v, f (VA u v) = VA (f u) (f v))
  (hc : ∀ z, IC K1 d z → IC K2 d (f z))
  (hb : ∀ u, IB K1 d u → IB K2 d (f u))
  (hi : ∀ z, IC K1 d z → IB K2 d (f z) → IB K1 d z)
  (hs : ∀ z, IC K2 d z → ∃ y, IC K1 d y ∧ IB K2 d (VA z (f y))) :
  HE K1 K2 d :=
 let F : Homology K1 d → Homology K2 d := Quot.lift (λ z => Quot.mk _ ⟨f z.1, hc _ z.2⟩)
  (λ a b h => Quot.sound (show IB K2 d (VA (f a.1) (f b.1)) from ha a.1 b.1 ▸ hb _ h))
 have sj : ∀ y, ∃ x, F x = y := by
  intro y; induction y using Quot.ind with | mk z => ?_
  obtain ⟨w, hw, hb'⟩ := hs z.1 z.2
  exact ⟨Quot.mk (Ho K1 d) ⟨w, hw⟩, Quot.sound (Wb (funext λ i => Bool.xor_comm _ _) hb')⟩
 have ij : ∀ x x', F x = F x' → x = x' := by
  intro x x'; induction x using Quot.ind with | mk a => ?_
  induction x' using Quot.ind with | mk b => ?_
  intro h
  have h2 := hq h
  exact Quot.sound (show IB K1 d (VA a.1 b.1) from
   hi _ (CA K1 d a b).2 (by rw [ha]; exact h2))
 ⟨F, λ y => Classical.choose (sj y), by
   apply Quot.sound
   show IB K2 d (VA (f (VZ _)) (VZ _))
   have e : f (VZ _) = VZ _ := by
    have := ha (VZ _) (VZ _)
    rw [show VA (VZ (dimC K1 d)) (VZ _) = VZ _ from funext λ _ => rfl] at this
    funext i; have := congrFun this i; revert this; simp only [VA, VZ]
    cases f (λ _ => false) i <;> simp
   rw [e]; exact We (CZ K2 d), by
   intro x y; induction x using Quot.ind with | mk a => ?_
   induction y using Quot.ind with | mk b => ?_
   exact congrArg (Quot.mk _) (Subtype.ext (ha a.1 b.1)),
  λ x => ij _ _ (Classical.choose_spec (sj (F x))), λ y => Classical.choose_spec (sj y)⟩
def eR (K : FC) (d) : HE K K d := ⟨id, id, rfl, λ _ _ => rfl, λ _ => rfl, λ _ => rfl⟩
def eS {K1 K2 : FC} {d} (e : HE K1 K2 d) : HE K2 K1 d where
 toFun := e.invFun
 invFun := e.toFun
 map_zero := by rw [← e.map_zero, e.left_inv]
 map_add x y := by
  rw [← e.right_inv x, ← e.right_inv y, ← e.map_add, e.left_inv, e.left_inv, e.left_inv]
 left_inv := e.right_inv
 right_inv := e.left_inv
def eT {K1 K2 K3 : FC} {d} (e : HE K1 K2 d) (e' : HE K2 K3 d) :
  HE K1 K3 d where
 toFun := e'.toFun ∘ e.toFun
 invFun := e.invFun ∘ e'.invFun
 map_zero := by simp only [Function.comp, e.map_zero, e'.map_zero]
 map_add x y := by simp only [Function.comp, e.map_add, e'.map_add]
 left_inv x := by simp only [Function.comp, e'.left_inv, e.left_inv]
 right_inv x := by simp only [Function.comp, e.right_inv, e'.right_inv]
def Ac {n} (T : Nat → LL n) : Prop := ∀ k G, Zf T (k+1) G → Bf T (k+1) G
def Bc {n} (T : Nat → LL n) (x : List (Fin n)) : Prop :=
 x ∈ T 0 ∧ ∀ G, Bf T 0 (λ s => xor (G s) (decide (s = x) && lx (T 0) G))
theorem Wg {n} {T : Nat → LL n} {d G H} (e : ∀ s ∈ T d, G s = H s) : Zf T d G → Zf T d H := by
 cases d with
 | zero => exact id
 | succ k => exact λ h s hs => (Qt (λ t ht => (e t ht).symm) s).trans (h s hs)
theorem cz (K : FC) (d) : IC K d (VZ _) :=
 (QS K d _).2 (Wg (λ s _ => (Qs s).symm) (by
  cases d with
  | zero => trivial
  | succ k => exact λ s _ => Q6 _ s))
theorem Wh (k) (z : F2Vec (dimC D0 (k+1))) : z = VZ _ := funext λ i => absurd i.2 (Nat.not_lt_zero _)
theorem Wi (v : F2Vec (dimC D0 0)) (h : IB D0 0 v) : v = VZ _ := by
 obtain ⟨w, rfl⟩ := h; funext i; rfl
theorem Wj (K : FC) (G) (h : Bf (SD K) 0 G) : lx (SD K 0) G = false := by
 obtain ⟨H, hH⟩ := h
 rw [← Qd _ hH]; exact ed K H
theorem Wk {n} (L : LL n) (nd : L.Nodup) {x} (hx : x ∈ L) (c : Bool) : lx L (λ s => decide (s = x) && c) = c := by
 rw [show (λ s => decide (s = x) && c) = (λ s => (s == x) && (λ _ => c) s) from
  funext λ s => by by_cases h : s = x <;> simp [h, beq_iff_eq], QR nd]; simp [hx]
theorem Wl (K : FC) (hA : Ac (SD K)) (x) (hB : Bc (SD K) x) :
  FA K := by
 intro d
 cases d with
 | succ k =>
  refine ⟨Wf (λ _ => VZ _) (λ _ _ => funext λ _ => rfl) (λ _ _ => cz _ _) (λ _ _ => bz _ _)
   (λ z hz _ => (QT K _ z).2 (hA k _ ((QS K _ z).1 hz))) (λ z _ => ⟨_, cz K _, ?_⟩)⟩
  rw [Wh k (VA _ _)]; exact bz _ _
 | zero =>
  have ep : ∀ u : F2Vec (dimC K 0), IB K 0 u → lx (SD K 0) (dc _ u) = false :=
   λ u h => Wj K _ ((QT K 0 u).1 h)
  refine ⟨Wf (λ v _ => lx (SD K 0) (dc _ v)) (λ u v => funext λ _ => ?_) (λ _ _ => trivial)
   (λ u h => ?_) (λ z _ h => ?_) (λ z _ => ?_)⟩
  ·show lx _ (dc _ (VA u v)) = _
   rw [show dc (SD K 0) (VA u v) = λ s => xor (dc _ u s) (dc _ v s) from funext (Qr u v),
    Qe]; rfl
  ·rw [show (λ _ => lx (SD K 0) (dc _ u)) = VZ _ from funext λ _ => ep u h]; exact bz _ _
  ·have e := congrFun (Wi _ h) ⟨0, by decide⟩
   refine (QT K 0 z).2 (QX (λ s _ => ?_) (hB.2 (dc _ z)))
   have e' : lx (SD K 0) (dc _ z) = false := e
   show xor (dc _ z s) (decide (s = x) && lx _ (dc _ z)) = dc _ z s
   rw [e']; simp
  ·have : lx (SD K 0) (dc _ (λ i => decide ((SD K 0).get i = x) && z ⟨0, by decide⟩)) =
     z ⟨0, by decide⟩ := by
    rw [QV (L := SD K 0) (G := λ s => decide (s = x) && z ⟨0, by decide⟩) (λ s h => by
     simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1]; exact hB.1)]
    exact Wk _ (QB K 0) hB.1 _
   refine ⟨λ i => decide ((SD K 0).get i = x) && z ⟨0, by decide⟩, trivial, Wb (funext λ i => ?_) (bz _ _)⟩
   show false = xor (z i) (lx (SD K 0) (dc (SD K 0)
    (λ i : Fin (SD K 0).length => decide ((SD K 0).get i = x) && z ⟨0, by decide⟩)))
   rw [this]
   have : i = ⟨0, by decide⟩ := Fin.ext (by have := i.2; simp [dimC, SD, D0] at this; omega)
   rw [this]; simp
theorem Wm (k) (x y : Homology D0 (k+1)) : x = y := by
 induction x using Quot.ind with | mk a => ?_
 induction y using Quot.ind with | mk b => ?_
 exact congrArg (Quot.mk _) (Subtype.ext ((Wh k a.1).trans (Wh k b.1).symm))
def Wn : Cycle D0 0 := ⟨λ _ => true, trivial⟩
theorem Wo (w : Homology D0 0) : w = HZ D0 0 ∨ w = Quot.mk _ Wn := by
 induction w using Quot.ind with | mk a => ?_
 have e : ∀ i : Fin (dimC D0 0), i = ⟨0, by decide⟩ :=
  λ i => Fin.ext (by have := i.2; simp [dimC, SD, D0] at this; omega)
 cases h : a.1 ⟨0, by decide⟩
 ·exact Or.inl (congrArg (Quot.mk _) (Subtype.ext (funext λ i => by rw [e i, h]; rfl)))
 ·exact Or.inr (congrArg (Quot.mk _) (Subtype.ext (funext λ i => by rw [e i, h]; rfl)))
theorem Wp : HZ D0 0 ≠ Quot.mk _ Wn := λ h => by
 have := congrFun (Wi _ (hq h)) ⟨0, by decide⟩
 exact Bool.noConfusion this
def ev (K : FC) (d) (G : List (Fin K.n) → Bool) : F2Vec (dimC K d) :=
 λ i => G ((SD K d).get i)
theorem Wq {K : FC} {d G s} (hs : s ∈ SD K d) : dc _ (ev K d G) s = G s := Qq G hs
theorem Wr {K : FC} {d} (s) : dc (SD K d) (VZ (dimC K d)) s = false := Qs s
theorem Ws {K : FC} {d} {a b : F2Vec (dimC K d)} {ha hb}
  (h : Quot.mk (Ho K d) ⟨a, ha⟩ = Quot.mk _ ⟨b, hb⟩) :
  Bf (SD K) d (λ s => xor (dc _ a s) (dc _ b s)) :=
 QX (λ s _ => Qr a b s) ((QT K d _).1 (hq h))
theorem Wt {K1 K2 : FC} {d} (e : HE K1 K2 d) {x y} (h : e.toFun x = e.toFun y) : x = y := by
 rw [← e.left_inv x, h, e.left_inv]
theorem Wu (K : FC) (h : FA K) : Ac (SD K) ∧ ∃ x, Bc (SD K) x := by
 refine ⟨λ k G hz => ?_, ?_⟩
 ·obtain ⟨e⟩ := h (k+1)
  have zc : IC K (k+1) (ev K _ G) := (QS K _ _).2 (Wg (λ s hs => (Wq hs).symm) hz)
  have : Quot.mk _ ⟨_, zc⟩ = HZ K (k+1) := Wt e (Wm k _ _)
  exact QX (λ s hs => by rw [Wq hs, Wr]; simp) (Ws this)
 ·obtain ⟨e⟩ := h 0
  by_cases hS : SD K 0 = []
  ·exfalso
   have : ∀ x y : Homology K 0, x = y := by
    intro x y
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    refine congrArg (Quot.mk _) (Subtype.ext (funext λ i => absurd i.2 ?_))
    show ¬ i.1 < (SD K 0).length
    rw [hS]; exact Nat.not_lt_zero _
   apply Wp
   have := congrArg e.toFun (this (e.invFun (HZ _ 0)) (e.invFun (Quot.mk _ Wn)))
   exact (e.right_inv _).symm.trans (this.trans (e.right_inv _))
  obtain ⟨x, hx⟩ : ∃ x, x ∈ SD K 0 := by
   cases h' : SD K 0 with
   | nil => exact absurd h' hS
   | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
  have hd : e.toFun (Quot.mk _ ⟨ev K 0 (λ s => decide (s = x)), trivial⟩) = Quot.mk _ Wn := by
   rcases Wo (e.toFun (Quot.mk _ ⟨ev K 0 (λ s => decide (s = x)), trivial⟩)) with h' | h'
   ·exfalso
    rw [← e.map_zero] at h'
    have := Wj K _ (Ws (Wt e h'))
    rw [Qd _ (λ s hs => by rw [Wq hs, Wr, Bool.xor_false]),
     show (λ s => decide (s = x)) = (λ s => decide (s = x) && true) from funext λ _ => by simp,
     Wk _ (QB K 0) hx true] at this
    exact Bool.noConfusion this
   ·exact h'
  refine ⟨x, hx, λ G => ?_⟩
  have eG : lx (SD K 0) G = lx (SD K 0) (dc _ (ev K 0 G)) :=
   Qd _ (λ s hs => (Wq hs).symm)
  rcases Wo (e.toFun (Quot.mk _ ⟨ev K 0 G, trivial⟩)) with h' | h'
  ·rw [← e.map_zero] at h'
   have b := Ws (Wt e h')
   have : lx (SD K 0) G = false := by
    rw [eG]; refine (Qd _ (λ s _ => ?_)).trans (Wj K _ b)
    show _ = xor _ (dc _ (VZ (dimC K 0)) s); rw [Wr]; simp
   rw [this]; exact QX (λ s hs => by rw [Wq hs, Wr]; simp) b
  ·rw [← hd] at h'
   have b := Ws (Wt e h')
   have : lx (SD K 0) G = true := by
    have := Wj K _ b
    rw [Qe, ← eG, Qd _ (λ s hs => Wq (G := λ s => decide (s = x)) hs),
     show (λ s => decide (s = x)) = (λ s => decide (s = x) && true) from funext λ _ => by simp,
     Wk _ (QB K 0) hx] at this
    revert this; cases lx (SD K 0) G <;> simp
   rw [this]; exact QX (λ s hs => by rw [Wq hs, Wq hs]; simp) b
theorem Wv {m n} (f : Fin m → Fin n) (hf : ∀ a b, f a = f b → a = b) :
  ∀ s t : List (Fin m), iS (s.map f) (t.map f) = iS s t
 | [], _ => by simp [iS]
 | _ :: _, [] => by simp [iS]
 | a :: as, b :: bs => by
  simp only [List.map_cons, iS]
  by_cases h : a = b
  ·subst h; simp [Wv f hf as bs]
  ·have h1 : (f a == f b) = false := by simpa using λ e => h (hf a b e)
   have h2 : (a == b) = false := by simpa using h
   rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
   exact Wv f hf (a :: as) bs
section TR
variable {m n : Nat} (T : Nat → LL m) (T' : Nat → LL n) (φ : List (Fin m) → List (Fin n))
 (ψ : List (Fin n) → List (Fin m)) (hT : ∀ d, T' d = (T d).map φ)
 (hφ : ∀ s t, iS (φ s) (φ t) = iS s t) (hψ : ∀ s, ψ (φ s) = s)
include hT hφ in
theorem Ww (k G s) : bf (T' k) G (φ s) = bf (T k) (λ t => G (φ t)) s := by
 unfold bf; rw [hT, Qi]; exact Qd _ (λ t _ => by rw [hφ])
include hT hφ in
theorem tZ (d G) : Zf T' d G ↔ Zf T d (λ t => G (φ t)) := by
 cases d with
 | zero => exact Iff.rfl
 | succ k =>
  show (∀ s ∈ T' k, _) ↔ (∀ s ∈ T k, _)
  rw [hT k]
  constructor
  ·intro h s hs; rw [← Ww T T' φ hT hφ]; exact h _ (List.mem_map_of_mem hs)
  ·intro h s' hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'; rw [Ww T T' φ hT hφ]; exact h s hs
include hT hφ in
theorem Wx {d G} : Bf T' d G → Bf T d (λ t => G (φ t)) := λ ⟨H, hH⟩ =>
 ⟨λ t => H (φ t), λ s hs => by rw [← Ww T T' φ hT hφ]; exact hH _ (by rw [hT]; exact List.mem_map_of_mem hs)⟩
include hT hφ hψ in
theorem Wy {d G} : Bf T d (λ t => G (φ t)) → Bf T' d G := λ ⟨H, hH⟩ =>
 ⟨λ t => H (ψ t), λ s' hs' => by
  rw [hT] at hs'; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hs'
  rw [Ww T T' φ hT hφ]; simp only [hψ]; exact hH s hs⟩
include hT hφ hψ in
theorem Wz (h : Ac T) : Ac T' := λ k G hz => Wy T T' φ ψ hT hφ hψ (h k _ ((tZ T T' φ hT hφ _ G).1 hz))
include hT hφ hψ in
theorem WA (h : Ac T') : Ac T := λ k G hz => by
 have : Zf T' (k+1) (λ t => G (ψ t)) := (tZ T T' φ hT hφ _ _).2 (by simp only [hψ]; exact hz)
 have := Wx T T' φ hT hφ (h k _ this)
 simp only [hψ] at this; exact this
include hT hφ hψ in
theorem WB {x} (h : Bc T x) : Bc T' (φ x) := by
 refine ⟨by rw [hT]; exact List.mem_map_of_mem h.1, λ G => Wy T T' φ ψ hT hφ hψ ?_⟩
 have e1 : ∀ s, decide (φ s = φ x) = decide (s = x) := λ s => by
  by_cases e : s = x
  ·simp [e]
  ·have : φ s ≠ φ x := λ h' => e (by rw [← hψ s, h', hψ])
   simp [e, this]
 simp only [e1, hT, Qi]; exact h.2 _
include hT hφ hψ in
theorem WC {x} (h : Bc T' (φ x)) : Bc T x := by
 have hx : x ∈ T 0 := by
  have := h.1; rw [hT] at this; obtain ⟨y, hy, e⟩ := List.mem_map.1 this
  rw [← hψ x, ← e, hψ]; exact hy
 refine ⟨hx, λ G => ?_⟩
 have := Wx T T' φ hT hφ (h.2 (λ t => G (ψ t)))
 have e1 : ∀ s, decide (φ s = φ x) = decide (s = x) := λ s => by
  by_cases e : s = x
  ·simp [e]
  ·have : φ s ≠ φ x := λ h' => e (by rw [← hψ s, h', hψ])
   simp [e, this]
 simp only [e1, hψ, hT, Qi] at this; exact this
end TR
theorem WD {n} (X : Pr n) (x1 x2) (hA1 : Ac X.T1) (hB1 : Bc X.T1 x1) (hA2 : Ac X.T2) (hB2 : Bc X.T2 x2)
  (eb : ∀ G, Bf X.T2 0 G → lx (X.T2 0) G = false) (d) : X.QM d := by
 refine ⟨X.QN d, λ G hG hz hb => ?_, λ G hG hz => ?_⟩
 ·cases d with
  | succ k => exact hA1 k G hz
  | zero =>
   have e : lx (X.T1 0) G = false := by
    rw [Qm (X.n1 0) (X.n2 0) G (λ s hs => ⟨X.QJ, λ _ => hG s hs⟩)]; exact eb G hb
   exact QX (λ s _ => by rw [e]; simp) (hB1.2 G)
 ·cases d with
  | succ k => exact ⟨λ _ => false, λ _ h => Bool.noConfusion h, λ s _ => Q6 _ s,
    QX (λ s _ => by simp) (hA2 k G hz)⟩
  | zero =>
   refine ⟨λ s => decide (s = x1) && lx (X.T2 0) G, λ s h => ?_, trivial, ?_⟩
   ·simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1]; exact hB1.1
   ·cases hc : lx (X.T2 0) G
    ·exact QX (λ s _ => by rw [hc]; simp) (hB2.2 G)
    ·have h2 := hB2.2 (λ s => decide (s = x1))
     rw [show (λ s => decide (s = x1)) = (λ s => decide (s = x1) && true) from funext λ _ => by simp,
      Wk _ (X.n2 0) (X.QJ hB1.1)] at h2
     refine QX (λ s _ => ?_) (Q9 (hB2.2 G) h2)
     rw [hc]; simp only [Bool.and_true]; cases G s <;> cases decide (s = x1) <;> cases decide (s = x2) <;> rfl
theorem WE {n} (X : Pr n) (h : X.T1 = X.T2) (d) : X.QM d := by
 refine ⟨X.QN d, λ G _ _ hb => h ▸ hb, λ G hG hz => ⟨G, h ▸ hG, h ▸ hz, QX (λ s _ => ?_) (Q8 _ d)⟩⟩
 cases G s <;> rfl
section C
variable (K : FC)
def ap : Fin (CC K).n := ⟨K.n, Nat.lt_succ_self K.n⟩
def bl (s : List (Fin K.n)) : List (Fin (CC K).n) := s.map Fin.castSucc
def cs (s : List (Fin K.n)) : List (Fin (CC K).n) := bl K s ++ [ap K]
theorem WF (d) : SD (CC K) d = (SD K d).map (bl K) ++
  (if d = 0 then [[ap K]] else []) ++ (K.simplices.filter (λ s => s.length == d)).map (cs K) := by
 show List.filter (λ s => s.length == d + 1) (K.simplices.map (bl K) ++ [[ap K]] ++ K.simplices.map (cs K)) = _
 rw [List.filter_append, List.filter_append, List.filter_map, List.filter_map]
 have e1 : (λ s => (s.length == d + 1)) ∘ bl K = (λ s => s.length == d + 1) := funext λ s => by
  show ((s.map Fin.castSucc).length == _) = _; rw [List.length_map]
 have e2 : (λ s => (s.length == d + 1)) ∘ cs K = (λ s => s.length == d) := funext λ s => by
  show ((s.map Fin.castSucc ++ [_]).length == _) = _; rw [List.length_append, List.length_map]
  show (s.length + 1 == d + 1) = (s.length == d)
  cases h : s.length == d <;> simp_all
 rw [e1, e2]; cases d <;> rfl
theorem WG (d) (h : List (Fin (CC K).n) → Bool) : lx (SD (CC K) d) h =
  xor (xor (lx (SD K d) (λ s => h (bl K s))) (decide (d = 0) && h [ap K]))
   (lx K.simplices (λ s => (s.length == d) && h (cs K s))) := by
 rw [WF, Qh, Qh, Qi, Qi, Qj]
 cases d <;> simp [Qb, Qa]
theorem WH (σ : List (Fin K.n)) : ap K ∉ bl K σ := λ h => by
 obtain ⟨a, _, e⟩ := List.mem_map.1 h
 have := congrArg Fin.val e; simp [ap] at this; exact Nat.ne_of_lt a.isLt this
theorem s1 (σ τ) : iS (bl K σ) (bl K τ) = iS σ τ :=
 Wv _ (λ a b e => Fin.ext (by simpa using congrArg Fin.val e)) σ τ
theorem s2 (σ τ) : iS (bl K σ) (cs K τ) = iS σ τ := by
 rw [← s1 K σ τ]; apply Bool.eq_iff_iff.2; rw [Qn, Qn]
 constructor
 ·intro h; rcases List.sublist_or_mem_of_sublist (l₂ := []) h with h | h
  ·simpa using h
  ·exact absurd h (WH K σ)
 ·intro h; exact h.trans (List.sublist_append_left _ _)
theorem s3 (σ τ) : iS (cs K σ) (bl K τ) = false := by
 apply Bool.eq_false_iff.2; intro h; rw [Qn] at h
 exact WH K τ (h.subset (List.mem_append_right _ (List.mem_singleton_self _)))
theorem s4 (σ τ) : iS (cs K σ) (cs K τ) = iS σ τ := by
 rw [← s1 K σ τ]; apply Bool.eq_iff_iff.2; rw [Qn, Qn]; exact List.append_sublist_append_right _
theorem s5 (τ) : iS [ap K] (bl K τ) = false := by
 apply Bool.eq_false_iff.2; intro h; rw [Qn, List.singleton_sublist] at h; exact WH K τ h
theorem s6 (τ) : iS [ap K] (cs K τ) = true := by
 rw [Qn, List.singleton_sublist]; exact List.mem_append_right _ (List.mem_singleton_self _)
theorem F1 (d G σ) (hσ : σ ∈ SD K d) :
  bf (SD (CC K) (d+1)) G (bl K σ) =
   xor (bf (SD K (d+1)) (λ t => G (bl K t)) σ) (G (cs K σ)) := by
 unfold bf; rw [WG]; simp only [s1, s2, Nat.add_one_ne_zero, decide_false, Bool.false_and, Bool.xor_false]
 congr 1
 rw [QA] at hσ
 rw [show (λ s => (s.length == d + 1) && (iS σ s && G (cs K s))) =
  (λ s => (s == σ) && G (cs K s)) from funext λ s => ?_, QR K.nodup]
 ·simp [hσ.1]
 ·by_cases e : s = σ
  ·subst e; simp [hσ.2, (Qn s s).2 (List.Sublist.refl _)]
  ·have : (s == σ) = false := by simpa using e
   rw [this]
   cases h1 : iS σ s
   ·simp
   ·have := ((Qn σ s).1 h1)
    cases h2 : (s.length == d + 1)
    ·rfl
    ·simp only [beq_iff_eq] at h2
     exact absurd (this.eq_of_length (by omega)).symm e
theorem F2 (G) : bf (SD (CC K) 1) G [ap K] = lx (SD K 0) (λ t => G (cs K t)) := by
 unfold bf; rw [WG]; simp only [s5, s6, Bool.false_and, Qg, Nat.one_ne_zero, decide_false, Bool.false_xor,
  Bool.xor_false, Bool.true_and]
 simp only [SD, Qj]
theorem F3 (d G σ) : bf (SD (CC K) (d+2)) G (cs K σ) =
  bf (SD K (d+1)) (λ t => G (cs K t)) σ := by
 unfold bf; rw [WG]; simp only [s3, s4, Bool.false_and, Qg, decide_false, Bool.false_xor, Bool.xor_false,
  Nat.add_one_ne_zero]
 simp only [SD, Qj]
theorem WI (d s) : s ∈ SD (CC K) d ↔ (∃ σ ∈ SD K d, s = bl K σ) ∨
  (d = 0 ∧ s = [ap K]) ∨ (∃ σ ∈ K.simplices, σ.length = d ∧ s = cs K σ) := by
 rw [WF]; simp only [List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
 constructor
 ·rintro ((⟨σ, h, rfl⟩ | h) | ⟨σ, ⟨h, hl⟩, rfl⟩)
  ·exact Or.inl ⟨σ, h, rfl⟩
  ·cases d
   ·exact Or.inr (Or.inl ⟨rfl, List.mem_singleton.1 h⟩)
   ·exact absurd h List.not_mem_nil
  ·exact Or.inr (Or.inr ⟨σ, h, hl, rfl⟩)
 ·rintro (⟨σ, h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨σ, h, hl, rfl⟩)
  ·exact Or.inl (Or.inl ⟨σ, h, rfl⟩)
  ·exact Or.inl (Or.inr (List.mem_singleton_self _))
  ·exact Or.inr ⟨σ, ⟨h, hl⟩, rfl⟩
def cE (G : List (Fin (CC K).n) → Bool) (t : List (Fin (CC K).n)) : Bool :=
 decide (t.getLast? = some (ap K)) && G t.dropLast
theorem WJ (G τ) : cE K G (bl K τ) = false := by
 simp only [cE, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left
 intro h; obtain ⟨ys, e⟩ := List.getLast?_eq_some_iff.1 h
 exact WH K τ (by rw [e]; exact List.mem_append_right _ (List.mem_singleton_self _))
theorem WK (G τ) : cE K G (cs K τ) = G (bl K τ) := by simp [cE, cs]
theorem WL : Ac (SD (CC K)) := by
 intro k G hz
 refine ⟨cE K G, λ s hs => ?_⟩
 rcases (WI K _ s).1 hs with ⟨σ, hσ, rfl⟩ | ⟨h, _⟩ | ⟨σ, h1, h2, rfl⟩
 ·rw [F1 K _ _ σ hσ, Qt (λ t _ => WJ K G t), Q6, WK]; simp
 ·exact absurd h (Nat.add_one_ne_zero k)
 ·have hσ : σ ∈ SD K k := QA.2 ⟨h1, by omega⟩
  have := hz (bl K σ) ((WI K _ _).2 (Or.inl ⟨σ, hσ, rfl⟩))
  rw [F1 K _ _ σ hσ] at this
  rw [F3, Qt (λ t _ => WK K G t)]
  revert this; cases bf (SD K (k+1)) (λ t => G (bl K t)) σ <;> cases G (cs K σ) <;> simp
theorem WM : Bc (SD (CC K)) [ap K] := by
 refine ⟨(WI K 0 _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), λ G => ⟨cE K G, λ s hs => ?_⟩⟩
 rcases (WI K _ s).1 hs with ⟨σ, hσ, rfl⟩ | ⟨_, rfl⟩ | ⟨σ, h1, h2, rfl⟩
 ·rw [F1 K _ _ σ hσ, Qt (λ t _ => WJ K G t), Q6, WK]
  have : bl K σ ≠ [ap K] := λ e => WH K σ (by rw [e]; exact List.mem_singleton_self _)
  simp [this]
 ·rw [F2, Qd _ (λ t _ => WK K G t), WG]
  have : lx K.simplices (λ s => (s.length == 0) && G (cs K s)) = false := by
   rw [← Qg K.simplices]; apply Qd; intro s hs
   have : s.length ≠ 0 := λ e => (K.nonempty_sorted s hs).1 (List.eq_nil_of_length_eq_zero e)
   simp [this]
  rw [this]; simp only [decide_true, Bool.true_and, Bool.xor_false]
  cases lx (SD K 0) (λ t => G (bl K t)) <;> cases G [ap K] <;> rfl
 ·have := (K.nonempty_sorted σ h1).1; exact absurd (List.eq_nil_of_length_eq_zero h2) this
theorem WN : FA (CC K) := Wl _ (WL K) _ (WM K)
end C
theorem Pr.WO {n} (X : Pr n) {d G} (hG : sp (X.T1 d) G) : Bf X.T1 d G → Bf X.T2 d G := λ ⟨A, hA⟩ =>
 ⟨rs (X.T1 (d+1)) A, λ s hs => by
  rw [X.c1 (QF _ _)]
  rcases X.QL hs with h | h
  ·rw [Qt (λ t ht => QG A ht)]; exact hA s h
  ·rw [X.c2 _ hs ((X.hR _ _).1 h).2, QI hG (X.QK h)]⟩
theorem WP {n} {L : LL n} (nd : L.Nodup) {u v : Fin L.length → Bool} (h : dc L u = dc L v) : u = v :=
 funext λ i => by rw [← Qo nd u i, h, Qo nd v i]
section PI
variable (E B : FC) (p : SM E B) {σ τ : List (Fin B.n)} (hf : iS σ τ = true)
abbrev XP := Q1 (PS E B p σ).simplices (PS E B p σ).nodup
 (PS E B p σ).nonempty_sorted (PS E B p σ).downward_closed
 (PS E B p τ).simplices (PS E B p τ).nodup
 (PS E B p τ).nonempty_sorted (PS E B p τ).downward_closed rfl
 (PIn E B p hf).subset
theorem pI (d v) : dc (SD (PS E B p τ) d) (IM (PIn E B p hf) d v) =
  dc (SD (PS E B p σ) d) v :=
 Q2 _ _ _ _ _ _ _ _ rfl (PIn E B p hf).subset d v
theorem WQ (h : ∀ d, (XP E B p hf).QM d) (d) : II (PIn E B p hf) d :=
 (Q4 _ _ _ _ _ _ _ _ rfl (PIn E B p hf).subset d).2 (h d)
noncomputable def WR {d} (h : II (PIn E B p hf) d) :
  HE (PS E B p σ) (PS E B p τ) d :=
 Wf (IM (PIn E B p hf) d)
  (λ u v => WP (QB _ d) (funext λ s =>
   ((congrFun (pI E B p hf d (VA u v)) s).trans (Qr u v s)).trans (by
    rw [← congrFun (pI E B p hf d u) s, ← congrFun (pI E B p hf d v) s]; exact (Qr _ _ s).symm)))
  (λ z hz => h.1 ⟨z, hz⟩)
  (λ u hu => (QT _ d _).2 (by
   rw [pI]; exact (XP E B p hf).WO (QU _ _) ((QT _ d _).1 hu)))
  (λ z hz hb => h.2.1 ⟨z, hz⟩ hb)
  (λ z hz => let ⟨y, hy⟩ := h.2.2 ⟨z, hz⟩; ⟨y.1, y.2, hy⟩)
end PI
theorem WS {E B : FC} {p : SM E B} {σ d s} : s ∈ SD (PS E B p σ) d ↔
  s ∈ SD E d ∧ s.all (λ v => σ.contains (p.toFun v)) = true := by
 constructor
 ·intro h; obtain ⟨h1, h2⟩ := QA.1 h; obtain ⟨a, b⟩ := List.mem_filter.1 h1; exact ⟨QA.2 ⟨a, h2⟩, b⟩
 ·rintro ⟨h, b⟩; obtain ⟨a, l⟩ := QA.1 h; exact QA.2 ⟨List.mem_filter.2 ⟨a, b⟩, l⟩
theorem WT : ∀ (E B : FC) (p : SM E B),
   B.simplices ≠ [] → ICn B →
   (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : iS σ τ = true), ∀ d : Nat,
    II (PIn E B p hface) d) →
   ∃ F : FC, HQ E B p F := by
 intro E B p W3 hc hb
 obtain ⟨σ0, h0⟩ : ∃ σ0, σ0 ∈ B.simplices := by
  cases h : B.simplices with
  | nil => exact absurd h W3
  | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
 refine ⟨PS E B p σ0, λ σ hσ d => ?_, hb⟩
 have QC : ∀ σ ρ, FCn B σ ρ → ∀ d, Nonempty (HE (PS E B p σ)
   (PS E B p ρ) d) := by
  intro σ ρ h
  induction h with
  | refl σ _ => exact λ d => ⟨eR _ d⟩
  | up h1 h2 hf _ ih => exact λ d => ⟨eT (WR E B p hf (hb _ h1 _ h2 hf d)) (Classical.choice (ih d))⟩
  | down h1 h2 hf _ ih => exact λ d => ⟨eT (eS (WR E B p hf (hb _ h2 _ h1 hf d))) (Classical.choice (ih d))⟩
 exact QC σ σ0 (hc σ hσ σ0 h0) d
section Q
variable (K : FC)
abbrev P0 := PS (CC K) D1 (CPj K) [⟨0, by decide⟩]
abbrev P1 := PS (CC K) D1 (CPj K) [⟨1, by decide⟩]
abbrev P2 := PS (CC K) D1 (CPj K) [⟨0, by decide⟩, ⟨1, by decide⟩]
theorem WU {σ : List (Fin D1.n)} (h : σ ∈ D1.simplices) :
  σ = [⟨0, by decide⟩] ∨ σ = [⟨1, by decide⟩] ∨ σ = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
 rcases List.mem_cons.1 h with h | h
 ·exact Or.inl h
 rcases List.mem_cons.1 h with h | h
 ·exact Or.inr (Or.inl h)
 rcases List.mem_cons.1 h with h | h
 ·exact Or.inr (Or.inr h)
 exact absurd h List.not_mem_nil
theorem WV (a : Fin K.n) : (CPj K).toFun (Fin.castSucc a) = ⟨0, by decide⟩ := by
 show (if a.val < K.n then _ else _) = _; rw [if_pos a.isLt]
theorem WW : (CPj K).toFun (ap K) = ⟨1, by decide⟩ := by
 show (if K.n < K.n then _ else _) = _; rw [if_neg (Nat.lt_irrefl _)]
theorem nb {s : List (Fin K.n)} (h : s ∈ K.simplices) : ∃ a, Fin.castSucc a ∈ bl K s ∧ Fin.castSucc a ∈ cs K s := by
 cases s with
 | nil => exact absurd rfl (K.nonempty_sorted _ h).1
 | cons a l => exact ⟨a, List.mem_cons_self .., List.mem_cons_self ..⟩
theorem q0 : (P0 K).simplices = K.simplices.map (bl K) := by
 show List.filter _ (K.simplices.map (bl K) ++ [[ap K]] ++ K.simplices.map (cs K)) = _
 rw [List.filter_append, List.filter_append]
 refine (?_ : _ = K.simplices.map (bl K) ++ [] ++ []).trans (by simp)
 congr 1; congr 1
 ·apply List.filter_eq_self.2
  intro τ hτ; obtain ⟨s, _, rfl⟩ := List.mem_map.1 hτ
  refine List.all_eq_true.2 (λ v hv => ?_)
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hv; rw [WV]; decide
 ·apply List.filter_eq_nil_iff.2
  intro τ hτ; obtain rfl := List.mem_singleton.1 hτ
  simp only [Bool.not_eq_true, List.all_eq_false]; exact ⟨_, List.mem_singleton_self _, by rw [WW]; decide⟩
 ·apply List.filter_eq_nil_iff.2
  intro τ hτ; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hτ
  simp only [Bool.not_eq_true, List.all_eq_false]
  exact ⟨ap K, List.mem_append_right _ (List.mem_singleton_self _), by rw [WW]; decide⟩
theorem q1 : (P1 K).simplices = [[ap K]] := by
 show List.filter _ (K.simplices.map (bl K) ++ [[ap K]] ++ K.simplices.map (cs K)) = _
 rw [List.filter_append, List.filter_append]
 refine (?_ : _ = [] ++ [[ap K]] ++ []).trans rfl
 congr 1; congr 1
 ·apply List.filter_eq_nil_iff.2
  intro τ hτ; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hτ; obtain ⟨a, ha, -⟩ := nb K hs
  simp only [Bool.not_eq_true, List.all_eq_false]; exact ⟨_, ha, by rw [WV]; decide⟩
 ·apply List.filter_eq_self.2
  intro τ hτ; obtain rfl := List.mem_singleton.1 hτ
  refine List.all_eq_true.2 (λ v hv => ?_); obtain rfl := List.mem_singleton.1 hv; rw [WW]; decide
 ·apply List.filter_eq_nil_iff.2
  intro τ hτ; obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hτ; obtain ⟨a, -, ha⟩ := nb K hs
  simp only [Bool.not_eq_true, List.all_eq_false]; exact ⟨_, ha, by rw [WV]; decide⟩
theorem q2 : SD (P2 K) = SD (CC K) := by
 funext d
 show List.filter _ (List.filter _ (CC K).simplices) = List.filter _ (CC K).simplices
 congr 1
 apply List.filter_eq_self.2; intro τ _; apply List.all_eq_true.2; intro v _
 show List.contains _ (if v.val < K.n then _ else _) = true
 split <;> decide
def WX (t : List (Fin (K.n+1))) : List (Fin K.n) :=
 t.filterMap (λ v => if h : v.val < K.n then some ⟨v.val, h⟩ else none)
theorem WY : ∀ s, WX K (bl K s) = s
 | [] => rfl
 | a :: s => by
  show List.filterMap (λ v : Fin (K.n+1) => if h : v.val < K.n then some (⟨v.val, h⟩ : Fin K.n) else none)
   (Fin.castSucc a :: (s.map Fin.castSucc)) = _
  rw [List.filterMap_cons, dif_pos (show (Fin.castSucc a).val < K.n from a.isLt)]
  exact congrArg (a :: ·) (WY s)
theorem WZ (d) : SD (P0 K) d = (SD K d).map (bl K) := by
 show List.filter _ (P0 K).simplices = _
 rw [q0]
 refine List.filter_map.trans ?_
 show List.map (bl K) (List.filter _ K.simplices) = List.map (bl K) (List.filter _ K.simplices)
 congr 2; funext s; show ((s.map Fin.castSucc).length == _) = _; rw [List.length_map]
theorem W0 {d s} (hs : s ∈ SD (P1 K) d) : s = [ap K] ∧ d = 0 := by
 have h := (QA.1 hs); have h1 := h.1; rw [q1] at h1
 have e := List.mem_singleton.1 h1; subst e
 exact ⟨rfl, by have h2 : 1 = d + 1 := h.2; omega⟩
theorem A1 : Ac (SD (P1 K)) := λ k G _ => ⟨G, λ s hs => absurd (W0 K hs).2 (by omega)⟩
theorem B1 : Bc (SD (P1 K)) [ap K] := by
 have h0 : SD (P1 K) 0 = [[ap K]] := by show List.filter _ _ = _; rw [q1]; rfl
 have h1 : SD (P1 K) 1 = [] := by show List.filter _ _ = _; rw [q1]; rfl
 refine ⟨by rw [h0]; exact List.mem_singleton_self _, λ G => ⟨G, λ s hs => ?_⟩⟩
 obtain ⟨rfl, -⟩ := W0 K hs
 unfold bf; rw [h1, h0]
 show false = xor (G [ap K]) (decide ([ap K] = [ap K]) && xor (G [ap K]) false); simp
theorem W1 : FA (CC K) ∧
  (HQ (CC K) D1 (CPj K) D0 ↔ FA K) := by
 refine ⟨WN K, λ h => ?_, λ hK => ?_⟩
 ·obtain ⟨A0, x', B0⟩ := Wu (P0 K) (h.1 _ (by decide))
  have hx := B0.1; rw [WZ] at hx; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hx
  exact Wl K (WA _ _ _ _ (WZ K) (s1 K) (WY K) A0) x (WC _ _ _ _ (WZ K) (s1 K) (WY K) B0)
 ·obtain ⟨hA, x, hB⟩ := Wu K hK
  have A0 := Wz _ _ _ _ (WZ K) (s1 K) (WY K) hA
  have B0 := WB _ _ _ _ (WZ K) (s1 K) (WY K) hB
  have A2 : Ac (SD (P2 K)) := q2 K ▸ WL K
  have B2 : Bc (SD (P2 K)) [ap K] := q2 K ▸ WM K
  refine ⟨λ σ hσ d => ?_, λ σ hσ τ hτ hf d => ?_⟩
  ·rcases WU hσ with rfl | rfl | rfl
   ·exact Wl _ A0 _ B0 d
   ·exact Wl _ (A1 K) _ (B1 K) d
   ·exact Wl _ A2 _ B2 d
  ·rcases WU hσ with rfl | rfl | rfl <;> rcases WU hτ with rfl | rfl | rfl
   all_goals first
    | exact absurd hf (by decide)
    | exact WQ (CC K) D1 (CPj K) hf (WE _ rfl) d
    | exact WQ (CC K) D1 (CPj K) hf (WD _ _ _ A0 B0 A2 B2 (λ G => Wj (P2 K) G)) d
    | exact WQ (CC K) D1 (CPj K) hf (WD _ _ _ (A1 K) (B1 K) A2 B2 (λ G => Wj (P2 K) G)) d
end Q
theorem W2 (K : FC) (h : ∀ s, s ∉ SD K 0) (x y : Homology K 0) : x = y := by
 have hS : SD K 0 = [] := List.eq_nil_iff_forall_not_mem.2 h
 induction x using Quot.ind with | mk a => ?_
 induction y using Quot.ind with | mk b => ?_
 refine congrArg (Quot.mk _) (Subtype.ext (funext λ i => absurd i.2 ?_))
 show ¬ i.1 < (SD K 0).length
 rw [hS]; exact Nat.not_lt_zero _
theorem W3 (K : FC) {x} (hx : x ∈ SD K 0) :
  HZ K 0 ≠ Quot.mk _ ⟨ev K 0 (λ s => decide (s = x)), trivial⟩ := λ h' => by
 have := Wj K _ (Ws h')
 rw [Qd _ (λ s hs => by rw [Wq hs, Wr, Bool.false_xor]),
  show (λ s => decide (s = x)) = (λ s => decide (s = x) && true) from funext λ _ => by simp,
  Wk _ (QB K 0) hx true] at this
 exact Bool.noConfusion this
theorem W4 {E B : FC} (p : SM E B) {σ τ} (hσ : σ ∈ B.simplices) (hτ : τ ∈ B.simplices) {x}
  (hx : x ∈ SD (PS E B p σ) 0) (hw : ∀ s, s ∉ SD (PS E B p τ) 0)
  (F) : ¬ HQ E B p F := λ h => by
 obtain ⟨e1⟩ := h.1 σ hσ 0; obtain ⟨e2⟩ := h.1 τ hτ 0
 exact W3 _ hx (Wt (eT e1 (eS e2)) (W2 _ hw _ _))
theorem W5 {K : FC} {d} (v : F2Vec (dimC K d)) {s} (h : s ∉ SD K d) :
  dc _ v s = false := Qp v h
theorem W6 (K : FC) {x} (h : ∀ s ∈ SD K 0, s = x) (c : Homology K 0) :
  c = HZ K 0 ∨ c = Quot.mk _ ⟨ev K 0 (λ s => decide (s = x)), trivial⟩ := by
 induction c using Quot.ind with | mk a => ?_
 cases hc : dc _ a.1 x
 ·refine Or.inl (congrArg (Quot.mk _) (Subtype.ext (WP (QB K 0) (funext λ s => ?_))))
  by_cases hs : s ∈ SD K 0
  ·rw [h s hs, hc]; exact (Wr _).symm
  ·rw [W5 _ hs]; exact (Wr _).symm
 ·refine Or.inr (congrArg (Quot.mk _) (Subtype.ext (WP (QB K 0) (funext λ s => ?_))))
  by_cases hs : s ∈ SD K 0
  ·rw [Wq hs, h s hs, hc]; simp
  ·rw [W5 _ hs, W5 _ hs]
theorem W7 {E B : FC} (p : SM E B) {σ τ} (hσ : σ ∈ B.simplices) (hτ : τ ∈ B.simplices) {x x1 y}
  (h1 : ∀ s ∈ SD (PS E B p σ) 0, s = x1)
  (hx : x ∈ SD (PS E B p τ) 0) (hy : y ∈ SD (PS E B p τ) 0)
  (hxy : x ≠ y) (h0 : ∀ s, s ∉ SD (PS E B p τ) 1) (F) :
  ¬ HQ E B p F := λ h => by
 obtain ⟨e1⟩ := h.1 σ hσ 0; obtain ⟨e2⟩ := h.1 τ hτ 0
 have e := eT e2 (eS e1)
 have d3 : Quot.mk (Ho _ 0) ⟨ev _ 0 (λ s => decide (s = x)), trivial⟩ ≠
   Quot.mk _ ⟨ev _ 0 (λ s => decide (s = y)), trivial⟩ := λ h' => by
  obtain ⟨H, hH⟩ := Ws h'
  have := hH x hx
  dsimp only at this
  rw [Wq hx, Wq hx, List.eq_nil_iff_forall_not_mem.2 h0] at this
  simp [bf, Qa] at this; exact hxy this
 rcases W6 _ h1 (e.toFun (HZ _ 0)) with a | a <;>
 rcases W6 _ h1 (e.toFun (Quot.mk _ ⟨ev _ 0 (λ s => decide (s = x)), trivial⟩)) with b | b <;>
 rcases W6 _ h1 (e.toFun (Quot.mk _ ⟨ev _ 0 (λ s => decide (s = y)), trivial⟩)) with c | c
 all_goals first
  | exact W3 _ hx (Wt e (a.trans b.symm))
  | exact W3 _ hy (Wt e (a.trans c.symm))
  | exact d3 (Wt e (b.trans c.symm))
theorem f2 (v : Fin 2) : v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ := by
 obtain ⟨k, hk⟩ := v
 cases k with
 | zero => exact Or.inl rfl
 | succ k => cases k with
  | zero => exact Or.inr rfl
  | succ k => omega
theorem m0 {s : List (Fin 1)} (h : s ∈ SD D0 0) : s = [⟨0, by decide⟩] :=
 List.mem_singleton.1 (QA.1 h).1
theorem m2 {s : List (Fin 2)} (h : s ∈ SD TP 0) : s = [⟨0, by decide⟩] ∨ s = [⟨1, by decide⟩] := by
 have h := (QA.1 h).1
 rcases List.mem_cons.1 h with h | h
 ·exact Or.inl h
 ·exact Or.inr (List.mem_singleton.1 h)
theorem W8 {s : List (Fin 2)} (h : s ∈ SD TP 1) : False := by
 have h' := QA.1 h
 rcases List.mem_cons.1 h'.1 with e | e
 ·subst e; exact absurd h'.2 (by decide)
 ·rw [List.mem_singleton.1 e] at h'; exact absurd h'.2 (by decide)
theorem W9 {σ : List (Fin TP.n)} (h : σ ∈ TP.simplices) : σ = [⟨0, by decide⟩] ∨ σ = [⟨1, by decide⟩] := by
 rcases List.mem_cons.1 h with h | h
 ·exact Or.inl h
 ·exact Or.inr (List.mem_singleton.1 h)
def pc : SM D0 TP := ⟨λ _ => ⟨0, by decide⟩, λ s hs => by
 obtain rfl := List.mem_singleton.1 hs; exact List.mem_cons_self ..⟩
theorem Xa : ∃ (E B : FC) (p : SM E B),
   (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : iS σ τ = true), ∀ d : Nat,
    II (PIn E B p hface) d) ∧
   ∀ F : FC, ¬ HQ E B p F := by
 refine ⟨D0, TP, pc, λ σ hσ τ hτ hf d => ?_, W4 pc (σ := [⟨0, by decide⟩]) (τ := [⟨1, by decide⟩])
  (by decide) (by decide) (x := [⟨0, Nat.zero_lt_one⟩]) (WS.2 ⟨QA.2 ⟨List.mem_singleton_self _, rfl⟩, rfl⟩) (λ s hs => ?_)⟩
 ·rcases W9 hσ with rfl | rfl <;> rcases W9 hτ with rfl | rfl
  all_goals first
   | exact absurd hf (by decide)
   | exact WQ D0 TP pc hf (WE _ rfl) d
 ·obtain ⟨h1, h2⟩ := WS.1 hs; obtain rfl := m0 h1; exact absurd h2 (by decide)
theorem Xb {n} {h h'} : (⟨0, h⟩ : Fin n) ≠ ⟨1, h'⟩ := λ e => Nat.noConfusion (congrArg Fin.val e)
theorem Xc {n} {h h'} : (⟨1, h⟩ : Fin n) ≠ ⟨0, h'⟩ := λ e => Nat.noConfusion (congrArg Fin.val e)
theorem Xd {m n} {f : Fin m → Fin n} {x : Fin m} {b : Fin n} (h : [x].all (λ v => [b].contains (f v)) = true) :
  f x = b := by simpa using h
theorem Xe {m n} {f : Fin m → Fin n} {x : Fin m} {b : Fin n} (h : f x = b) :
  [x].all (λ v => [b].contains (f v)) = true := by simp [h]
theorem Xf {m} (f : Fin m → Fin 2) (x : Fin m) :
  [x].all (λ v => [⟨0, by decide⟩, ⟨1, by decide⟩].contains (f v)) = true := by
 rcases f2 (f x) with h | h <;> simp [h]
theorem Xg : HHQ (CC D0) D1 ∧ HHQ (CC D1) D1 ∧
  ¬ HHQ D0 D1 ∧ ¬ HHQ TP D1 := by
 refine ⟨⟨CPj D0, D0, (W1 D0).2.2 (λ d => ⟨eR D0 d⟩)⟩,
  ⟨CPj D1, D0, (W1 D1).2.2 (WN D0 : FA D1)⟩, ?_, ?_⟩
 ·rintro ⟨p, F, h⟩
  have m00 : [⟨0, Nat.zero_lt_one⟩] ∈ SD D0 0 := QA.2 ⟨List.mem_singleton_self _, rfl⟩
  rcases f2 (p.toFun ⟨0, Nat.zero_lt_one⟩) with hv | hv
  ·refine W4 p (σ := [⟨0, by decide⟩]) (τ := [⟨1, by decide⟩]) (by decide) (by decide)
    (WS.2 ⟨m00, Xe hv⟩) (λ s hs => ?_) F h
   obtain ⟨h1, h2⟩ := WS.1 hs; obtain rfl := m0 h1; exact absurd (hv.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
  ·refine W4 p (σ := [⟨1, by decide⟩]) (τ := [⟨0, by decide⟩]) (by decide) (by decide)
    (WS.2 ⟨m00, Xe hv⟩) (λ s hs => ?_) F h
   obtain ⟨h1, h2⟩ := WS.1 hs; obtain rfl := m0 h1; exact absurd (hv.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
 ·rintro ⟨p, F, h⟩
  have mA : [⟨0, Nat.zero_lt_two⟩] ∈ SD TP 0 := QA.2 ⟨List.mem_cons_self .., rfl⟩
  have mB : [⟨1, Nat.one_lt_two⟩] ∈ SD TP 0 :=
   QA.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl⟩
  have hE : ∀ {σ : List (Fin D1.n)} s, s ∉ SD (PS TP D1 p σ) 1 :=
   λ s hs => W8 (WS.1 hs).1
  rcases f2 (p.toFun ⟨0, Nat.zero_lt_two⟩) with ha | ha <;> rcases f2 (p.toFun ⟨1, Nat.one_lt_two⟩) with hb | hb
  ·refine W4 p (σ := [⟨0, by decide⟩]) (τ := [⟨1, by decide⟩]) (by decide) (by decide)
    (WS.2 ⟨mA, Xe ha⟩) (λ s hs => ?_) F h
   obtain ⟨h1, h2⟩ := WS.1 hs; rcases m2 h1 with rfl | rfl
   ·exact absurd (ha.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
   ·exact absurd (hb.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
  ·refine W7 p (σ := [⟨0, by decide⟩]) (τ := [⟨0, by decide⟩, ⟨1, by decide⟩]) (by decide) (by decide)
    (x1 := [⟨0, Nat.zero_lt_two⟩]) (λ s hs => ?_) (WS.2 ⟨mA, Xf _ _⟩) (WS.2 ⟨mB, Xf _ _⟩) (λ e => Xb (List.cons.inj e).1) hE F h
   obtain ⟨h1, h2⟩ := WS.1 hs; rcases m2 h1 with rfl | rfl
   ·rfl
   ·exact absurd (hb.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
  ·refine W7 p (σ := [⟨0, by decide⟩]) (τ := [⟨0, by decide⟩, ⟨1, by decide⟩]) (by decide) (by decide)
    (x1 := [⟨1, Nat.one_lt_two⟩]) (λ s hs => ?_) (WS.2 ⟨mA, Xf _ _⟩) (WS.2 ⟨mB, Xf _ _⟩) (λ e => Xb (List.cons.inj e).1) hE F h
   obtain ⟨h1, h2⟩ := WS.1 hs; rcases m2 h1 with rfl | rfl
   ·exact absurd (ha.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
   ·rfl
  ·refine W4 p (σ := [⟨1, by decide⟩]) (τ := [⟨0, by decide⟩]) (by decide) (by decide)
    (WS.2 ⟨mA, Xe ha⟩) (λ s hs => ?_) F h
   obtain ⟨h1, h2⟩ := WS.1 hs; rcases m2 h1 with rfl | rfl
   ·exact absurd (ha.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
   ·exact absurd (hb.symm.trans (Xd h2)) (by first | exact Xb | exact Xc)
end P180
open P180 in
theorem OMA.solution : type_of% @OMA.S_mo_180171.main :=
 ⟨⟨λ E B => @decide _ (Classical.propDecidable _), λ E B => @decide_eq_true_iff _ (Classical.propDecidable _)⟩,
  Q5, WT, Xa, W1, Xg⟩
