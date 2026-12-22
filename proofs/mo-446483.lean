import OMAStatements.S_mo_446483
import Mathlib
namespace OMA.mo_446483_proof
open FirstOrder OMA.S_mo_446483
abbrev Od:=Ordinal.{0}
abbrev Zs:=ZFSet.{0}
abbrev Sz:=Set Zs
noncomputable abbrev W1:Od:=Ordinal.omega 1
noncomputable abbrev W2:Od:=Ordinal.omega 2
abbrev Ls:=LStage
abbrev fM:=firstMoves
abbrev PT (n:ℕ):=(A X:Sz)→(Fin n→X)→Prop
theorem nlt {a:Od} {P:Prop} (h:a<a):P:=absurd h (lt_irrefl _)
theorem ltl {a b c:Od} (h:a<b) (k:b≤c):a<c:=lt_of_lt_of_le h k
theorem lel {a b c:Od} (h:a≤b) (k:b<c):a<c:=lt_of_le_of_lt h k
theorem cSp {α:Sort _} {p:α→Prop} (h:∃ x,p x):p (Classical.choose h):=Classical.choose_spec h
noncomputable abbrev cCh {α:Sort _} {p:α→Prop} (h:∃ x,p x):α:=Classical.choose h
theorem sv {X:Sz} {a b:X} (h:a=b):a.1=b.1:=congrArg Subtype.val h
theorem sx {X:Sz} {a b:X} (h:a.1=b.1):a=b:=Subtype.ext h
theorem il {a b:Prop} (h:a):a∨b:=Or.inl h
theorem ir {a b:Prop} (h:b):a∨b:=Or.inr h
theorem c2 {α β γ:Sort _} (f:α→β→γ) {a a':α} {b b':β} (h:a=a') (k:b=b'):f a b=f a' b':=by rw [h,k]
theorem cBC {p:Prop} (h:¬p→False):p:=Classical.byContradiction h

theorem bH (a b:Od):∃ c,a≤ c∧b≤ c∧(c=a∨c=b):=
 ⟨max a b,le_max_left _ _,le_max_right _ _,max_choice a b⟩
theorem aW {a b:Od} (h:a≤b):a=b∨a<b:=h.eq_or_lt
theorem aD (a:Od):a<a+1:=Order.lt_add_one_iff.2 (le_refl a)
theorem bX {a b:Od} (h:a<b):a+1≤b:=Order.add_one_le_of_lt h
theorem aK {a b:Od} (h:a<b+1):a≤b:=Order.lt_add_one_iff.1 h
theorem aX {a b:Od} (h:a+1=b+1):a=b:=
 le_antisymm (aK (h▸aD a)) (aK (h▸aD b))
theorem aE {a b c:Od} (h:b< c):a+b<a+ c:=by
 gcongr
theorem bM {a b c:Od} (h:b≤ c):a+b≤a+ c:=by
 gcongr
theorem aQ {a b c:Od} (h:a+b=a+ c):b= c:=add_left_cancel h
theorem aF {a b c:Od} (h:a+b<a+ c):b< c:=by
 rcases lt_or_ge b c with h1|h1
 ·exact h1
 ·exact nlt (ltl h (bM h1))
theorem aG {a b:Od} (h:a≤b):∃ c,b=a+ c:=
 ⟨b - a,(Ordinal.add_sub_cancel_of_le h).symm⟩
theorem bK (a:Od):0≤a:=by simp
theorem aJ (a b:Od):a≤a+b:=by
 have h:=bM (a:=a) (bK b);rwa [add_zero] at h
theorem bY {P:Od→Prop} (h:∀ a,(∀ b,b<a→P b)→P a) (a:Od) :
  P a:=
 (wellFounded_lt (α:=Od)).induction (C:=P) a h
theorem bG (a:Od) :
  Order.IsSuccPrelimit a↔∀ b,b<a→b+1<a:=by
 constructor
 ·intro h b hb;have h1:=h.succ_lt hb;rwa [Order.succ_eq_add_one] at h1
 ·intro h;refine Order.isSuccPrelimit_iff_succ_lt.2 fun b hb=>?_;rw [Order.succ_eq_add_one];exact h b hb
theorem aY (l:Od) (n:ℕ) :
  l+((n+1:ℕ):Od)=l+(n:Od)+1:=by
 rw [Nat.cast_add,Nat.cast_one,add_assoc]
theorem aZ (l:Od):l+((0:ℕ):Od)=l:=by
 rw [Nat.cast_zero,add_zero]
theorem cX {m n:ℕ} (h:(m:Od)=(n:Od)):m=n:=by
 exact_mod_cast h
theorem cN (f:ℕ→Od):∃ s:Od,(∀ n,f n≤ s) ∧
  (∀ b,b< s→∃ n,b<f n)∧((∀ n,f n<W1)→ s<W1):=
 ⟨⨆ n,f n,fun n=>Ordinal.le_iSup f n,fun _ hb=>Ordinal.lt_iSup_iff.1 hb,
  fun h=>Ordinal.iSup_lt_omega_one h⟩
theorem cP:(2:Od)=1+1:=one_add_one_eq_two.symm
theorem dF (l:Od) (hl:l<W2) (F:Od→Od)
  (hF:∀ x,x<l→F x<W2) :
  ∃ d,d<W2∧∀ x,x<l→F x≤d:=by
 have hc:Cardinal.mk l.ToType<(W2).cof:=by
  rw [W2,cP,← Cardinal.ord_aleph,Cardinal.lt_ord] at hl;rw [W2,cP,Cardinal.cof_omega_add_one,Cardinal.mk_toType];exact hl
 refine ⟨⨆ i:l.ToType,F ((Ordinal.ToType.mk.symm i:Set.Iio l):Od),
  Ordinal.iSup_lt_of_lt_cof hc fun i=>hF _ (Ordinal.ToType.mk.symm i).2,fun x hx=>?_⟩
 have h:=Ordinal.le_iSup
  (fun i:l.ToType=>F ((Ordinal.ToType.mk.symm i:Set.Iio l):Od))
  (Ordinal.ToType.mk ⟨x,hx⟩)
 simp only [OrderIso.symm_apply_apply] at h;exact h
theorem cU {a b:Od} (ha:a<W2) (hb:b<W2) :
  a+b<W2:=Ordinal.isPrincipal_add_omega 2 ha hb
theorem aN (i:Od) {a:Od} (h:a<Ordinal.omega i) :
  a+1<Ordinal.omega i:=(Cardinal.isSuccLimit_omega i).add_one_lt h
theorem aT (i:Od):∃ a:Od,a<Ordinal.omega i:=
 ⟨0,Ordinal.omega_pos i⟩
theorem eR:W1<W2:=by
 rw [Ordinal.omega_lt_omega,cP];exact aD 1
theorem eC {a:Od} (h:a<W1) :
  ∃ l,l<W1∧a<l∧∀ b,b<l→b+1<l:=by
 refine ⟨a+Ordinal.omega0,Ordinal.isPrincipal_add_omega 1 h Ordinal.omega0_lt_omega_one,?_,?_⟩
 ·have h1:=aE (a:=a) Ordinal.omega0_pos;rwa [add_zero] at h1
 ·intro b hb;rcases lt_or_ge b a with h1|h1
  ·refine lel (bX h1) ?_;have h2:=aE (a:=a) Ordinal.omega0_pos;rwa [add_zero] at h2
  ·obtain ⟨c,hc⟩:=aG h1;rw [hc] at hb ⊢;rw [add_assoc];exact aE (Ordinal.isSuccLimit_omega0.add_one_lt (aF hb))
theorem eK:∃ x:Od→ℕ→Bool,
  ∀ a,a<W1→∀ b,b<W1→x a=x b→a=b:=by
 classical
 have h:Cardinal.mk (W1).ToType≤Cardinal.mk (ℕ→Bool):=by
  have h1:Cardinal.mk (ℕ→Bool)=Cardinal.continuum:=by simp
  rw [h1,Cardinal.mk_toType,Ordinal.card_omega];exact Cardinal.aleph_one_le_continuum
 obtain ⟨e⟩:=(Cardinal.le_def _ _).1 h;refine ⟨fun a=>if ha:a<W1 then e (Ordinal.ToType.mk ⟨a,ha⟩) else fun _=>false,
  fun a ha b hb hab=>?_⟩
 simp only [dif_pos ha,dif_pos hb] at hab;exact Subtype.mk.inj (Ordinal.ToType.mk.injective (e.injective hab))
theorem eL (F:(b:Od)→(Set.Iio b→Bool)→Bool) :
  ∃ s:Od→Bool,∀ b,s b=F b (fun x=>s x.1):=
 ⟨WellFounded.fix (wellFounded_lt (α:=Od)) (fun b ih=>F b (fun x=>ih x.1 x.2)),
  fun b=>WellFounded.fix_eq (wellFounded_lt (α:=Od))
   (fun b ih=>F b (fun x=>ih x.1 x.2)) b⟩
theorem bE {x y:Zs} (h:∀ z,z∈x↔z∈y):x=y:=ZFSet.ext h
theorem aB {x:Zs} {o:Od} :
  x∈ o.toZFSet↔∃ a,a< o∧x=a.toZFSet:=by
 rw [Ordinal.mem_toZFSet_iff];exact ⟨fun ⟨a,h,h'⟩=>⟨a,h,h'.symm⟩,fun ⟨a,h,h'⟩=>⟨a,h,h'.symm⟩⟩
theorem bN {a b:Od} (h:a.toZFSet=b.toZFSet):a=b:=
 Ordinal.toZFSet_injective h
theorem aH {x a b:Zs}:x∈({a,b}:Zs)↔x=a∨x=b:=
 ZFSet.mem_pair
theorem bP (a b:Zs) :
  ZFSet.pair a b={({a,a}:Zs),({a,b}:Zs)}:=by
 have h:({a,a}:Zs)={a}:=by
  refine bE fun z=>?_;rw [aH,ZFSet.mem_singleton,or_self]
 rw [h]
 rfl
theorem bC {a b c d:Zs} (h:ZFSet.pair a b=ZFSet.pair c d) :
  a= c∧b=d:=ZFSet.pair_inj.1 h
theorem eD {x:Zs} (h1:∀ y,y∈x→∀ w,w∈y→w∈x)
  (h2:∀ y,y∈x→∀ w,w∈y→∀ t,t∈w→t∈y) :
  ∃ a:Od,x=a.toZFSet:=by
 have h:x.IsOrdinal:=ZFSet.isOrdinal_iff_forall_mem_isTransitive.2
  ⟨ZFSet.isTransitive_iff_mem_trans.2 fun {w y} hw hy=>h1 y hy w hw,
   fun y hy=>ZFSet.isTransitive_iff_mem_trans.2 fun {t w} ht hw=>h2 y hy w hw t ht⟩
 exact ⟨x.rank,h.toZFSet_rank_eq.symm⟩
theorem aU {x:Zs}:x∈bit true↔∀ y,¬y∈x:=by
 have h:bit true={∅}:=if_pos rfl;rw [h,ZFSet.mem_singleton];exact ZFSet.eq_empty x
theorem aP (x:Zs):¬x∈bit false:=by
 have h:bit false=∅:=if_neg (by decide)
 rw [h];exact ZFSet.notMem_empty x
theorem dT:bit true ≠ bit false:=by
 intro h;have h1:(∅:Zs)∈bit true:=aU.2 fun y=>ZFSet.notMem_empty y;rw [h] at h1;exact aP _ h1
theorem cG (t l:Od):∃ g:Zs,
  ∀ z,z∈ g↔∃ x,x<l∧z=ZFSet.pair x.toZFSet (t+x).toZFSet:=by
 refine ⟨ZFSet.range fun x:Set.Iio l=>ZFSet.pair x.1.toZFSet (t+x.1).toZFSet,fun z=>?_⟩;rw [ZFSet.mem_range];constructor
 ·rintro ⟨x,hx⟩;exact ⟨x.1,x.2,hx.symm⟩
 ·rintro ⟨x,hx,hz⟩;exact ⟨⟨x,hx⟩,hz.symm⟩
def Ufm (n:ℕ) (P:PT n):Prop:=
 ∃ ψ:lang.BoundedFormula Empty n,∀ (A X:Sz) (v:Fin n→X),
  (letI:=str A X
  ψ.Realize (fun e=>e.elim:Empty→X) v)↔P A X v
theorem bR {n:ℕ} {P Q:PT n}
  (h:∀ A X v,P A X v↔Q A X v) (hP:Ufm n P):Ufm n Q:=by
 obtain ⟨ψ,hψ⟩:=hP;exact ⟨ψ,fun A X v=>(hψ A X v).trans (h A X v)⟩
theorem cJ {n:ℕ} (i j:Fin n):Ufm n (fun _ _ v=>(v i).1∈(v j).1):=
 ⟨FirstOrder.Language.BoundedFormula.rel (l:=2) (L:=lang) Rel.mem
  (fun k=>FirstOrder.Language.Term.var (Sum.inr (if k=0 then i else j))),
  fun _ _ _=>Iff.rfl⟩
theorem bZ {n:ℕ} (i:Fin n):Ufm n (fun A _ v=>(v i:Zs)∈A):=
 ⟨FirstOrder.Language.BoundedFormula.rel (l:=1) (L:=lang) Rel.pred
  (fun _=>FirstOrder.Language.Term.var (Sum.inr i)),
  fun _ _ _=>Iff.rfl⟩
theorem cY {n:ℕ} (i j:Fin n):Ufm n (fun _ _ v=>v i=v j):=
 ⟨FirstOrder.Language.BoundedFormula.equal (FirstOrder.Language.Term.var (Sum.inr i))
  (FirstOrder.Language.Term.var (Sum.inr j)),fun _ _ _=>Iff.rfl⟩
theorem bD {n:ℕ} {P:PT n} (h:Ufm n P) :
  Ufm n (fun A X v=>¬P A X v):=by
 obtain ⟨ψ,hψ⟩:=h;exact ⟨ψ.not,fun A X v=>not_congr (hψ A X v)⟩
theorem bF {n:ℕ} {P Q:PT n} (h:Ufm n P)
  (h':Ufm n Q):Ufm n (fun A X v=>P A X v→Q A X v):=by
 obtain ⟨ψ,hψ⟩:=h;obtain ⟨χ,hχ⟩:=h';exact ⟨ψ.imp χ,fun A X v=>imp_congr (hψ A X v) (hχ A X v)⟩
theorem cA {n:ℕ} {P:(A X:Sz)→(Fin n→X)→X→Prop}
  (h:Ufm (n+1) (fun A X v=>P A X (fun i=>v i.castSucc) (v (Fin.last n)))) :
  Ufm n (fun A X v=>∀ x:X,P A X v x):=by
 obtain ⟨ψ,hψ⟩:=h;exact ⟨ψ.all,fun A X v=>forall_congr' fun x=>(hψ A X (Fin.snoc v x)).trans (iff_of_eq
  (c2 (P A X) (funext fun i=>Fin.snoc_castSucc (α:=fun _=>X) x v i)
   (Fin.snoc_last (α:=fun _=>X) x v)))⟩
theorem cB {n:ℕ} {P Q:PT n} (h:Ufm n P)
  (h':Ufm n Q):Ufm n (fun A X v=>P A X v∧Q A X v):=
 bR (fun A X v=>by grind) (bD (bF h (bD h')))
theorem cZ {n:ℕ} {P Q:PT n} (h:Ufm n P)
  (h':Ufm n Q):Ufm n (fun A X v=>P A X v∨Q A X v):=
 bR (fun A X v=>by grind) (bF (bD h) h')
theorem cK {n:ℕ} {P Q:PT n} (h:Ufm n P)
  (h':Ufm n Q):Ufm n (fun A X v=>(P A X v↔Q A X v)):=
 bR (fun _ _ _=>⟨fun k=>⟨k.1,k.2⟩,fun k=>⟨k.1,k.2⟩⟩) (cB (bF h h') (bF h' h))
theorem dA {n:ℕ} {P:(A X:Sz)→(Fin n→X)→X→Prop}
  (h:Ufm (n+1) (fun A X v=>P A X (fun i=>v i.castSucc) (v (Fin.last n)))) :
  Ufm n (fun A X v=>∃ x:X,P A X v x):=
 bR (fun A X v=>by grind)
  (bD (cA (P:=fun A X v x=>¬P A X v x) (bD h)))
def p1 {X:Sz} (o:X):Prop:=∀ x:X,x.1∈ o.1↔∀ y:X,¬y.1∈x.1
def p2 {X:Sz} (u a b:X):Prop:=∀ x:X,x.1∈u.1↔(x=a∨x=b)
def p3 {X:Sz} (z a b:X):Prop:=
 ∃ u w:X,p2 z u w∧p2 u a a∧p2 w a b
def p4 (A:Sz) {X:Sz} (b:X):Prop:=
 ∃ z o:X,z.1∈A∧p1 o∧p3 z b o
def p5 (A:Sz) {X:Sz} (p:X):Prop:=
 ∀ q:X,q.1∈p.1↔∃ z o:X,z.1∈A∧p3 z q o
def p6 {X:Sz} (l:X):Prop:=∀ x:X,x.1∈l.1→∃ y:X,y.1∈l.1∧x.1∈y.1
def p7 {X:Sz} (s l:X):Prop:=∀ x:X,x.1∈ s.1↔(x.1∈l.1∨x=l)
def p8 (A:Sz) {X:Sz} (l:X):Prop:=∃ s:X,p7 s l∧p4 A s
def p9 (A:Sz) {X:Sz} (l:X):Prop:=∃ s:X,p7 s l∧p8 A s
def q1 (A:Sz) {X:Sz} (l:X):Prop:=p6 l∧p4 A l
def q2 (A:Sz) {X:Sz} (l:X):Prop:=p6 l∧p8 A l
def q3 (A:Sz) {X:Sz} (t p:X):Prop:=
 t.1∈p.1∧∀ q:X,q.1∈p.1 →
  (∃ l:X,l.1∈p.1∧q.1∈l.1∧q1 A l)∧∃ l:X,l.1∈p.1∧q.1∈l.1∧q2 A l
def q4 {X:Sz} (f l t p:X):Prop:=
 (∀ a:X,a.1∈l.1→∃ b:X,b.1∈p.1∧¬b.1∈t.1∧∃ z:X,z.1∈f.1∧p3 z a b) ∧
 (∀ b:X,b.1∈p.1→¬b.1∈t.1→∃ a:X,a.1∈l.1∧∃ z:X,z.1∈f.1∧p3 z a b) ∧
 (∀ a b c d z w:X,z.1∈f.1→w.1∈f.1→p3 z a b→p3 w c d→(a.1∈ c.1↔b.1∈d.1))
def q5 {X:Sz} (x:X):Prop:=
 (∀ y:X,y.1∈x.1→∀ w:X,w.1∈y.1→w.1∈x.1) ∧
 ∀ y:X,y.1∈x.1→∀ w:X,w.1∈y.1→∀ t:X,t.1∈w.1→t.1∈y.1
def q6 {X:Sz} (l t z:X):Prop:=
 ∃ a:X,a.1∈l.1∧∃ h q:X,q5 q∧(∀ x:X,x.1∈t.1→x.1∈q.1)∧q4 h a t q∧p3 z a q
def pB (A:Sz) {X:Sz} (t p:X):Prop:=
 q1 A t∧(∀ u:X,u.1∈t.1→¬q1 A u) ∧
  (∀ q:X,q.1∈p.1→¬q3 A t q) ∧
  ((q3 A t p∧∃ l:X,l.1∈t.1∧(∃ f:X,q4 f l t p)∧(p9 A l↔¬p8 A t)) ∨
  ((∃ f:X,q4 f t t p)∧∃ l:X,l.1∈p.1∧t.1∈l.1∧q1 A l ∧
   ∀ m:X,m.1∈p.1→(l= m∨l.1∈ m.1)→¬q2 A m))
def q7 (A X:Sz):Prop:=
 ∃ p:X,p5 A p∧∃ t:X,t.1∈p.1∧pB A t p
theorem eT {n:ℕ} (i:Fin n):Ufm n (fun _ _ v=>q5 (v i)):=by
 unfold q5
 repeat' first|exact cJ _ _|exact bZ _|exact cY _ _|apply bD|apply cB|apply cZ|apply cK|apply dA|apply cA|apply bF
theorem eE {n:ℕ} (i j k:Fin n) :
  Ufm n (fun _ _ v=>q6 (v i) (v j) (v k)):=by
 unfold q6 q5 q4 p3 p2
 repeat' first|exact cJ _ _|exact bZ _|exact cY _ _|apply bD|apply cB|apply cZ|apply cK|apply dA|apply cA|apply bF
theorem eU:Ufm 0 (fun A X _=>q7 A X):=by
 unfold q7 pB p5 q3 q2 q1 p9 p8 p4 p7 p6 p1 q4 p3 p2
 repeat' first|exact cJ _ _|exact bZ _|exact cY _ _|apply bD|apply cB|apply cZ|apply cK|apply dA|apply cA|apply bF
theorem eW {n:ℕ} {Q:(A X:Sz)→(Fin n→X)→X→Prop}
  (h:Ufm (n+1) (fun A X v=>Q A X (fun i=>v i.castSucc) (v (Fin.last n))))
  (A X:Sz) (p:Fin n→X) :
  letI:=str A X
  (Set.univ:Set X).Definable₁ lang {z:X|Q A X p z}:=by
 letI:=str A X
 obtain ⟨ψ,hψ⟩:=h;let g:Empty ⊕ Fin (n+1)→(Set.univ:Set X) ⊕ Fin 1:=
  Sum.elim (fun e=>e.elim) (fun j=>if hj:j.1<n then
   Sum.inl ⟨p ⟨j.1,hj⟩,trivial⟩ else Sum.inr 0)
 have key:∀ x:Fin 1→X,
   (ψ.toFormula.relabel g).Realize (Sum.elim (fun a:(Set.univ:Set X)=>(a:X)) x) ↔
    Q A X p (x 0):=by
  intro x;rw [FirstOrder.Language.Formula.realize_relabel,
   FirstOrder.Language.BoundedFormula.realize_toFormula]
  have e1:((Sum.elim (fun a:(Set.univ:Set X)=>(a:X)) x ∘ g) ∘ Sum.inl) =
    (fun e=>e.elim:Empty→X):=funext fun e=>e.elim
  rw [e1];exact (hψ A X _).trans (iff_of_eq (c2 (Q A X)
   (funext fun i=>congrArg (Sum.elim (fun a:(Set.univ:Set X)=>(a:X)) x) (dif_pos i.2))
   (congrArg (Sum.elim (fun a:(Set.univ:Set X)=>(a:X)) x)
    (dif_neg (Nat.lt_irrefl n)))))
 unfold Set.Definable₁;rw [Set.definable_iff_exists_formula_sum];exact ⟨ψ.toFormula.relabel g,Set.ext fun x=>(key x).symm⟩
theorem dU (A X:Sz) (ψ:lang.BoundedFormula Empty 0) :
  (letI:=str A X
  X ⊨ (ψ:lang.Sentence)) ↔
  (letI:=str A X
  ψ.Realize (fun e=>e.elim:Empty→X) (fun i=>i.elim0)):=by
 letI:=str A X
 have e1:(default:Empty→X)=(fun e=>e.elim):=funext fun e=>e.elim;have e2:(default:Fin 0→X)=(fun i=>i.elim0):=funext fun i=>i.elim0;show FirstOrder.Language.BoundedFormula.Realize ψ (default:Empty→X) (default:Fin 0→X)↔_;rw [e1,e2]
theorem eX (A:Sz) (γ:Od) :
  LStage A γ={x|∃ δ:Od,∃ _h:δ<γ,x∈DefPow A (Ls A δ)}:=by
 rw [LStage]
theorem bT {A:Sz} {γ:Od} {x:Zs} :
  x∈Ls A γ↔∃ δ:Od,∃ _h:δ<γ,x∈DefPow A (Ls A δ):=
 iff_of_eq (congrArg (fun s:Sz=>x∈ s) (eX A γ))
theorem bA {A:Sz} {γ γ':Od} (h:γ≤γ') {x:Zs}
  (hx:x∈Ls A γ):x∈Ls A γ':=by
 obtain ⟨δ,hδ,h1⟩:=bT.1 hx;exact bT.2 ⟨δ,ltl hδ h,h1⟩
theorem aC {A:Sz} {γ:Od} (x:Zs)
  (hx:x∈Ls A γ) (z:Zs) (hz:z∈x):z∈Ls A γ:=by
 obtain ⟨δ,hδ,h1⟩:=bT.1 hx;exact bA (le_of_lt hδ) (h1.1 z hz)
theorem dB {n:ℕ} {Q:(A X:Sz)→(Fin n→X)→X→Prop}
  (h:Ufm (n+1) (fun A X v=>Q A X (fun i=>v i.castSucc) (v (Fin.last n))))
  {A:Sz} {δ:Od} (p:Fin n→Ls A δ) (x:Zs)
  (hx:∀ z,z∈x↔∃ hz:z∈Ls A δ,Q A (Ls A δ) p ⟨z,hz⟩) :
  x∈Ls A (δ+1):=by
 refine bT.2 ⟨δ,aD δ,?_,?_⟩
 ·intro z hz;obtain ⟨h1,_⟩:=(hx z).1 hz;exact h1
 ·have e:{z:Ls A δ|z.1∈x}={z:Ls A δ|Q A (Ls A δ) p z}:=by
   refine Set.ext fun z=>⟨fun h1=>?_,fun h1=>(hx z).2 ⟨z.2,h1⟩⟩;obtain ⟨_,h2⟩:=(hx z).1 h1;exact h2
  have h3:=eW h A (Ls A δ) p;exact e▸h3
theorem dG {A:Sz} {δ:Od} {a b:Zs}
  (ha:a∈Ls A δ) (hb:b∈Ls A δ):({a,b}:Zs)∈Ls A (δ+1):=by
 refine dB (n:=2) (Q:=fun _ _ p z=>z=p 0∨z=p 1) ?_
  (fun i=>if i=0 then ⟨a,ha⟩ else ⟨b,hb⟩) _ ?_
 ·repeat' first|exact cJ _ _|exact bZ _|exact cY _ _|apply bD|apply cB|apply cZ|apply cK|apply dA|apply cA|apply bF
 ·intro z;rw [aH];constructor
  ·rintro (h|h)
   ·exact ⟨h▸ha,il (sx h)⟩
   ·exact ⟨h▸hb,ir (sx h)⟩
  ·rintro ⟨_,h|h⟩
   ·exact il (sv h)
   ·exact ir (sv h)
abbrev N (A:Sz):Sz:=Ls A (W2)
theorem bU {A:Sz} {x:Zs} (hx:x∈N A) :
  ∃ δ,δ<W2∧x∈Ls A δ:=by
 obtain ⟨δ,hδ,h1⟩:=bT.1 hx;exact ⟨δ+1,aN 2 hδ,bT.2 ⟨δ,aD δ,h1⟩⟩
theorem dC {A:Sz} {x:Zs} {δ:Od} (h:δ<W2)
  (hx:x∈Ls A δ):x∈N A:=bA (le_of_lt h) hx
theorem bB {A:Sz} {a b:Zs} (ha:a∈N A) (hb:b∈N A) :
  ({a,b}:Zs)∈N A:=by
 obtain ⟨δ,hδ,h1⟩:=bU ha;obtain ⟨δ',hδ',h2⟩:=bU hb;obtain ⟨c,h3,h4,h5⟩:=bH δ δ';have hc:c<W2:=by
  rcases h5 with h5|h5
  ·rw [h5]; exact hδ
  ·rw [h5]; exact hδ'
 exact dC (aN 2 hc) (dG (bA h3 h1) (bA h4 h2))
theorem dH {A:Sz} {a b:Zs} (ha:a∈N A) (hb:b∈N A) :
  ZFSet.pair a b∈N A:=by
 rw [bP];exact bB (bB ha ha) (bB ha hb)
theorem cH {A:Sz} {l:Od} (hl:l<W2)
  (F:Od→Zs) (hF:∀ x,x<l→F x∈N A) :
  ∃ δ,δ<W2∧∀ x,x<l→F x∈Ls A δ:=by
 classical
 have h:∀ x,∃ d,d<W2∧(x<l→F x∈LStage A d):=by
  intro x;by_cases hx:x<l
  ·obtain ⟨d,h1,h2⟩:=bU (hF x hx);exact ⟨d,h1,fun _=>h2⟩
  ·obtain ⟨d,h1⟩:=aT 2;exact ⟨d,h1,fun h=>absurd h hx⟩
 obtain ⟨δ,h1,h2⟩:=dF l hl (fun x=>cCh (h x))
  (fun x _=>(cSp (h x)).1)
 exact ⟨δ,h1,fun x hx=>bA (h2 x hx) ((cSp (h x)).2 hx)⟩
theorem iN {x:Zs} {a b:Od} (h:x=b.toZFSet) (k:a<b):a.toZFSet∈x:=h▸aB.2 ⟨a,k,rfl⟩
theorem oN {x y:Zs} {b:Od} (h:x=b.toZFSet) (k:y∈x):∃ a,a<b∧y=a.toZFSet:=aB.1 (h▸k)
theorem bV {X:Sz} (hT:∀ x,x∈X→∀ z,z∈x→z∈X) (x:X) :
  q5 x↔∃ a:Od,x.1=a.toZFSet:=by
 constructor
 ·rintro ⟨h1,h2⟩;refine eD (fun y hy w hw=>?_) (fun y hy w hw t ht=>?_)
  ·have hyX:=hT _ x.2 _ hy;exact h1 ⟨y,hyX⟩ hy ⟨w,hT _ hyX _ hw⟩ hw
  ·have hyX:=hT _ x.2 _ hy;have hwX:=hT _ hyX _ hw;exact h2 ⟨y,hyX⟩ hy ⟨w,hwX⟩ hw ⟨t,hT _ hwX _ ht⟩ ht
 ·rintro ⟨a,ha⟩;refine ⟨fun y hy w hw=>?_,fun y hy w hw t ht=>?_⟩
  ·skip;rw [ha] at hy ⊢;obtain ⟨b,hb,hb'⟩:=aB.1 hy;rw [hb'] at hw;obtain ⟨c,hc,hc'⟩:=aB.1 hw;exact aB.2 ⟨c,lt_trans hc hb,hc'⟩
  ·skip;obtain ⟨b,hb,hb'⟩:=oN ha hy;rw [hb'] at hw ⊢;obtain ⟨c,hc,hc'⟩:=aB.1 hw;rw [hc'] at ht;obtain ⟨d,hd,hd'⟩:=aB.1 ht;exact aB.2 ⟨d,lt_trans hd hc,hd'⟩
theorem aA {a b:Od}:a.toZFSet∈b.toZFSet↔a<b:=by
 constructor
 ·intro h;obtain ⟨c,hc,hc'⟩:=aB.1 h;rw [bN hc'];exact hc
 ·intro h;exact aB.2 ⟨a,h,rfl⟩
theorem aR (A:Sz) (b:Od) (hb:b<W2) :
  b.toZFSet∈N A:=by
 revert hb
 refine bY (P:=fun b=>b<W2→b.toZFSet∈N A) ?_ b;intro b ih hb;obtain ⟨δ,hδ,h1⟩:=cH (A:=A) hb (fun x=>x.toZFSet)
  (fun x hx=>ih x hx (lt_trans hx hb))
 by_cases hbd:b.toZFSet∈Ls A δ
 ·exact dC hδ hbd
 ·refine dC (aN 2 hδ) ?_;refine dB (n:=0) (Q:=fun _ _ _ z=>q5 z) ?_ (fun i=>i.elim0) _ ?_
  ·exact eT _
  ·intro z;constructor
   ·intro hz;obtain ⟨c,hc,hc'⟩:=aB.1 hz;have h2:z∈Ls A δ:=by rw [hc']; exact h1 c hc
    exact ⟨h2,(bV aC ⟨z,h2⟩).2 ⟨c,hc'⟩⟩
   ·rintro ⟨h2,h3⟩;obtain ⟨c,hc⟩:=(bV aC ⟨z,h2⟩).1 h3;have hc:z= c.toZFSet:=hc;rw [hc];rcases lt_trichotomy c b with h|h|h
    ·exact aA.2 h
    ·exact absurd (by rw [← h,← hc]; exact h2) hbd
    ·exact absurd (aC z h2 _ (iN hc h)) hbd
section Abs
variable {X:Sz} (hT:∀ x,x∈X→∀ z,z∈x→z∈X)
include hT
theorem bW (u a b:X) :
  p2 u a b↔u.1={a.1,b.1}:=by
 constructor
 ·intro h;refine bE fun x=>?_;rw [aH];constructor
  ·intro hx;rcases (h ⟨x,hT _ u.2 _ hx⟩).1 hx with h1|h1
   ·exact il (sv h1)
   ·exact ir (sv h1)
  ·rintro (h1|h1)
   ·rw [h1]; exact (h a).2 (il rfl)
   ·rw [h1]; exact (h b).2 (ir rfl)
 ·intro h x;rw [h,aH];exact ⟨fun h1=>h1.imp sx sx,
   fun h1=>h1.imp (sv) (sv)⟩
theorem aL (z a b:X):p3 z a b↔z.1=ZFSet.pair a b:=by
 rw [bP];constructor
 ·rintro ⟨u,w,h1,h2,h3⟩;rw [(bW hT _ _ _).1 h1,(bW hT _ _ _).1 h2,(bW hT _ _ _).1 h3]
 ·intro h;have hu:({a.1,a.1}:Zs)∈X:=
   hT _ z.2 _ (by rw [h]; exact aH.2 (il rfl))
  have hw:({a.1,b.1}:Zs)∈X:=
   hT _ z.2 _ (by rw [h]; exact aH.2 (ir rfl))
  exact ⟨⟨_,hu⟩,⟨_,hw⟩,(bW hT _ _ _).2 h,(bW hT _ _ _).2 rfl,(bW hT _ _ _).2 rfl⟩
theorem aV {a b:Zs} (h:ZFSet.pair a b∈X):a∈X∧b∈X:=by
 rw [bP] at h;have hw:=hT _ h {a,b} (aH.2 (ir rfl));exact ⟨hT _ hw _ (aH.2 (il rfl)),hT _ hw _ (aH.2 (ir rfl))⟩
theorem dZ (hb:bit true∈X) (o:X):p1 o↔o.1=bit true:=by
 constructor
 ·intro h;refine bE fun x=>?_;rw [aU];constructor
  ·intro hx y hy;have hxX:=hT _ o.2 _ hx;exact (h ⟨x,hxX⟩).1 hx ⟨y,hT _ hxX _ hy⟩ hy
  ·intro hx;have hxX:=hT _ hb _ (aU.2 hx);exact (h ⟨x,hxX⟩).2 fun y hy=>hx y hy
 ·intro h x;rw [h,aU];exact ⟨fun h1 y=>h1 y,fun h1 y hy=>h1 ⟨y,hT _ x.2 _ hy⟩ hy⟩
theorem eM {x:X} {b:Od} (hx:x.1=b.toZFSet) :
  p6 x↔∀ c,c<b→∃ d,d<b∧c<d:=by
 unfold p6;constructor
 ·intro h c hc;have hcX:c.toZFSet∈X:=hT _ x.2 _ (iN hx hc);obtain ⟨y,h1,h2⟩:=h ⟨_,hcX⟩ (iN hx hc);obtain ⟨d,hd,hd'⟩:=oN hx h1;rw [hd'] at h2;exact ⟨d,hd,aA.1 h2⟩
 ·intro h y hy;obtain ⟨c,hc,hc'⟩:=oN hx hy;obtain ⟨d,hd,hd'⟩:=h c hc;have hdX:d.toZFSet∈X:=hT _ x.2 _ (iN hx hd);refine ⟨⟨_,hdX⟩,?_,?_⟩
  ·rw [hx]; exact aA.2 hd
  ·rw [hc']; exact aA.2 hd'
theorem cC {x s:X} {b:Od} (hx:x.1=b.toZFSet) :
  p7 s x↔s.1=(b+1).toZFSet:=by
 unfold p7;constructor
 ·intro h;refine bE fun z=>?_;constructor
  ·intro hz;rcases (h ⟨z,hT _ s.2 _ hz⟩).1 hz with h1|h1
   ·obtain ⟨c,hc,hc'⟩:=oN hx h1;exact aB.2 ⟨c,lt_trans hc (aD b),hc'⟩
   ·have h1:z=x:=sv h1;rw [h1,hx];exact aA.2 (aD b)
  ·intro hz;obtain ⟨c,hc,hc'⟩:=aB.1 hz;rcases aW (aK hc) with h1|h1
   ·rw [hc',h1,← hx];exact (h x).2 (ir rfl)
   ·have hzx:z∈x.1:=by rw [hc',hx]; exact aA.2 h1
    exact (h ⟨z,hT _ x.2 _ hzx⟩).2 (il hzx)
 ·intro h z;rw [h];constructor
  ·intro hz;obtain ⟨c,hc,hc'⟩:=aB.1 hz;rcases aW (aK hc) with h1|h1
   ·right;refine sx ?_;rw [hc',h1,hx]
   ·left;rw [hc',hx];exact aA.2 h1
  ·rintro (h1|h1)
   ·obtain ⟨c,hc,hc'⟩:=oN hx h1;exact aB.2 ⟨c,lt_trans hc (aD b),hc'⟩
   ·rw [h1,hx];exact aA.2 (aD b)
theorem eF {f l t p:X} {ll θ pp:Od} (hl:l.1=ll.toZFSet)
  (ht:t.1=θ.toZFSet) (hp:p.1=pp.toZFSet) (h:q4 f l t p) :
  ∀ a,a<ll→a<ll∧θ+a<pp∧ZFSet.pair a.toZFSet (θ+a).toZFSet∈f.1 ∧
   ∀ b:Od,ZFSet.pair a.toZFSet b.toZFSet∈f.1→b=θ+a:=by
 obtain ⟨h1,h2,h3⟩:=h;have h1':∀ a,a<ll→∃ b,b<pp∧θ≤b ∧
   ZFSet.pair a.toZFSet b.toZFSet∈f.1:=by
  intro a ha;have haX:a.toZFSet∈X:=hT _ l.2 _ (iN hl ha);obtain ⟨b,hb,hb',z,hz,hz'⟩:=h1 ⟨_,haX⟩ (iN hl ha);obtain ⟨c,hc,hc'⟩:=oN hp hb;refine ⟨c,hc,?_,?_⟩
  ·rcases lt_or_ge c θ with h4|h4
   ·exact absurd (by rw [hc',ht]; exact aA.2 h4) hb'
   ·exact h4
  ·rw [(aL hT _ _ _).1 hz',hc'] at hz;exact hz
 have h2':∀ b,b<pp→θ≤b→∃ a,a<ll ∧
   ZFSet.pair a.toZFSet b.toZFSet∈f.1:=by
  intro b hb hb';have hbX:b.toZFSet∈X:=hT _ p.2 _ (iN hp hb);obtain ⟨a,ha,z,hz,hz'⟩:=h2 ⟨_,hbX⟩ (iN hp hb)
   (by
    rw [ht];intro h4;exact nlt (ltl (aA.1 h4) hb'))
  obtain ⟨c,hc,hc'⟩:=oN hl ha;refine ⟨c,hc,?_⟩;rw [(aL hT _ _ _).1 hz',hc'] at hz;exact hz
 have h3':∀ a b c d:Od,ZFSet.pair a.toZFSet b.toZFSet∈f.1 →
   ZFSet.pair c.toZFSet d.toZFSet∈f.1→(a< c↔b<d):=by
  intro a b c d hz hw;have hzX:=hT _ f.2 _ hz;have hwX:=hT _ f.2 _ hw;have ha:=aV hT hzX;have hc:=aV hT hwX;have h4:=h3 ⟨_,ha.1⟩ ⟨_,ha.2⟩ ⟨_,hc.1⟩ ⟨_,hc.2⟩ ⟨_,hzX⟩ ⟨_,hwX⟩ hz hw
   ((aL hT _ _ _).2 rfl) ((aL hT _ _ _).2 rfl)
  exact ⟨fun h5=>aA.1 (h4.1 (aA.2 h5)),
   fun h5=>aA.1 (h4.2 (aA.2 h5))⟩
 have key:∀ a,a<ll→∀ b:Od,
   ZFSet.pair a.toZFSet b.toZFSet∈f.1→b<pp→θ≤b→b=θ+a:=by
  intro a;refine bY (P:=fun a=>a<ll→∀ b:Od,
   ZFSet.pair a.toZFSet b.toZFSet∈f.1→b<pp→θ≤b→b=θ+a) ?_ a
  intro a ih ha b hab hb hb';obtain ⟨c,hc⟩:=aG hb';rcases lt_trichotomy c a with h4|h4|h4
  ·obtain ⟨b',h5,h6,h7⟩:=h1' c (lt_trans h4 ha);have h8:=ih c h4 (lt_trans h4 ha) b' h7 h5 h6;have h9:=(h3' _ _ _ _ h7 hab).1 h4;rw [h8,hc] at h9;exact nlt h9
  ·rw [hc,h4]
  ·have h5:θ+a<b:=by rw [hc]; exact aE h4
   obtain ⟨a',h6,h7⟩:=h2' (θ+a) (lt_trans h5 hb) (aJ _ _);have h8:=(h3' _ _ _ _ h7 hab).2 h5;have h9:=aQ (ih a' h8 h6 _ h7 (lt_trans h5 hb) (aJ _ _));rw [h9] at h8;exact nlt h8
 intro a ha;obtain ⟨b,h4,h5,h6⟩:=h1' a ha;have h7:=key a ha b h6 h4 h5;rw [h7] at h4 h6;refine ⟨ha,h4,h6,fun b' hb'=>?_⟩;rcases lt_trichotomy b' (θ+a) with h8|h8|h8
 ·exact nlt ((h3' _ _ _ _ hb' h6).2 h8)
 ·exact h8
 ·exact nlt ((h3' _ _ _ _ h6 hb').2 h8)
theorem cV {f l t p:X} {ll θ pp:Od} (hl:l.1=ll.toZFSet)
  (ht:t.1=θ.toZFSet) (hp:p.1=pp.toZFSet) (hθ:θ≤pp)
  (h:q4 f l t p):pp=θ+ll:=by
 have h1:=eF hT hl ht hp h;obtain ⟨c,hc⟩:=aG hθ;rcases lt_trichotomy c ll with h4|h4|h4
 ·have h5:=(h1 c h4).2.1;rw [hc] at h5;exact nlt h5
 ·rw [hc,h4]
 ·have h5:θ+ll<pp:=by rw [hc]; exact aE h4
  have hbX:(θ+ll).toZFSet∈X:=hT _ p.2 _ (iN hp h5);obtain ⟨a,ha,z,hz,hz'⟩:=h.2.1 ⟨_,hbX⟩ (iN hp h5)
   (by
    rw [ht];intro h6;exact nlt (ltl (aA.1 h6) (aJ θ ll)))
  obtain ⟨a',ha',ha''⟩:=oN hl ha;rw [(aL hT _ _ _).1 hz',ha''] at hz;have h7:=aQ ((h1 a' ha').2.2.2 (θ+ll) hz);rw [← h7] at ha';exact nlt ha'
theorem dJ {f l t p:X} {ll θ:Od} (hl:l.1=ll.toZFSet)
  (ht:t.1=θ.toZFSet) (hp:p.1=(θ+ll).toZFSet)
  (hf:∀ z,z∈f.1↔∃ x,x<ll∧z=ZFSet.pair x.toZFSet (θ+x).toZFSet) :
  q4 f l t p:=by
 refine ⟨?_,?_,?_⟩
 ·intro a ha;obtain ⟨c,hc,hc'⟩:=oN hl ha;have hz:=(hf _).2 ⟨c,hc,rfl⟩;have hzX:=hT _ f.2 _ hz;refine ⟨⟨_,(aV hT hzX).2⟩,?_,?_,⟨_,hzX⟩,hz,?_⟩
  ·rw [hp];exact aA.2 (aE hc)
  ·rw [ht];intro h6;exact nlt (ltl (aA.1 h6) (aJ θ c))
  ·refine (aL hT _ _ _).2 ?_;rw [hc']
 ·intro b hb hb';obtain ⟨d,hd,hd'⟩:=oN hp hb;have h1:θ≤d:=by
   rcases lt_or_ge d θ with h4|h4
   ·exact absurd (by rw [hd',ht]; exact aA.2 h4) hb'
   ·exact h4
  obtain ⟨c,hc⟩:=aG h1;rw [hc] at hd;have hz:=(hf _).2 ⟨c,aF hd,rfl⟩;have hzX:=hT _ f.2 _ hz;refine ⟨⟨_,(aV hT hzX).1⟩,?_,⟨_,hzX⟩,hz,?_⟩
  ·rw [hl];exact aA.2 (aF hd)
  ·refine (aL hT _ _ _).2 ?_;rw [hd',hc]
 ·intro a b c d z w hz hw hz' hw';obtain ⟨x,_,hx⟩:=(hf _).1 hz;obtain ⟨y,_,hy⟩:=(hf _).1 hw;rw [(aL hT _ _ _).1 hz'] at hx;rw [(aL hT _ _ _).1 hw'] at hy;obtain ⟨h1,h2⟩:=bC hx;obtain ⟨h3,h4⟩:=bC hy;rw [h1,h2,h3,h4];exact ⟨fun h=>aA.2 (aE (aA.1 h)),
   fun h=>aA.2 (aF (aA.1 h))⟩
end Abs
theorem eG (A:Sz) {θ:Od} (hθ:θ<W2) (l:Od)
  (hl:l<W2) (g:Zs)
  (hg:∀ z,z∈ g↔∃ x,x<l∧z=ZFSet.pair x.toZFSet (θ+x).toZFSet):g∈N A:=by
 revert hl g
 refine bY (P:=fun l=>l<W2→∀ g:Zs,
  (∀ z,z∈ g↔∃ x,x<l∧z=ZFSet.pair x.toZFSet (θ+x).toZFSet)→ g∈N A) ?_ l
 intro l ih hl g hg;let G:Od→Zs:=fun x=>cCh (cG θ x);have hG:∀ x z,z∈G x↔∃ y,y<x∧z=ZFSet.pair y.toZFSet (θ+y).toZFSet:=
  fun x=>cSp (cG θ x)
 obtain ⟨δ₁,h1,h2⟩:=cH (A:=A) hl G
  (fun x hx=>ih x hx (lt_trans hx hl) (G x) (hG x))
 obtain ⟨δ₂,h3,h4⟩:=cH (A:=A) hl (fun x=>ZFSet.pair x.toZFSet (θ+x).toZFSet)
  (fun x hx=>dH (aR A x (lt_trans hx hl))
   (aR A (θ+x) (cU hθ (lt_trans hx hl))))
 obtain ⟨δ₃,h5,h6⟩:=bU (bB (aR A l hl) (aR A θ hθ));obtain ⟨c₁,k1,k2,k3⟩:=bH δ₁ δ₂;obtain ⟨c,k4,k5,k6⟩:=bH c₁ δ₃;have hc₁:c₁<W2:=by
  rcases k3 with k|k
  ·rw [k]; exact h1
  ·rw [k]; exact h3
 have hc:c<W2:=by
  rcases k6 with k|k
  ·rw [k]; exact hc₁
  ·rw [k]; exact h5
 have hlθ:=bA k5 h6;have hlc:l.toZFSet∈Ls A c:=aC _ hlθ _ (aH.2 (il rfl));have hθc:θ.toZFSet∈Ls A c:=aC _ hlθ _ (aH.2 (ir rfl));refine dC (aN 2 hc) ?_;refine dB (n:=2) (Q:=fun _ _ p z=>q6 (p 0) (p 1) z) ?_
  (fun i=>if i=0 then ⟨_,hlc⟩ else ⟨_,hθc⟩) _ ?_
 ·exact eE _ _ _
 ·intro z;constructor
  ·intro hz;obtain ⟨x,hx,hx'⟩:=(hg z).1 hz;have hzc:z∈Ls A c:=by
    rw [hx'];exact bA (le_trans k2 k4) (h4 x hx)
   have hGc:G x∈Ls A c:=bA (le_trans k1 k4) (h2 x hx);have hm:=aV (X:=Ls A c) aC (by rw [← hx']; exact hzc)
   refine ⟨hzc,⟨_,hm.1⟩,?_,⟨_,hGc⟩,⟨_,hm.2⟩,?_,?_,?_,?_⟩
   ·exact aA.2 hx
   ·exact (bV aC _).2 ⟨θ+x,rfl⟩
   ·intro y hy;obtain ⟨b,hb,hb'⟩:=aB.1 (show y.1∈θ.toZFSet from hy);exact aB.2 ⟨b,ltl hb (aJ θ x),hb'⟩
   ·exact dJ aC rfl rfl rfl (hG x)
   ·exact (aL aC _ _ _).2 hx'
  ·rintro ⟨hzc,a,ha,h,q,hq,hq',hi,hz⟩;obtain ⟨x,hx,hx'⟩:=aB.1 (show a.1∈l.toZFSet from ha);obtain ⟨y,hy⟩:=(bV aC _).1 hq;have hθy:θ≤y:=by
    rcases lt_or_ge y θ with k|k
    ·have hyc:y.toZFSet∈Ls A c:=by rw [← hy]; exact q.2
     have h7:(⟨_,hyc⟩:Ls A c).1∈q.1:=hq' ⟨_,hyc⟩ (aA.2 k);rw [hy] at h7;exact nlt (aA.1 h7)
    ·exact k
   have h8:=cV aC (t:=⟨_,hθc⟩) hx' rfl hy hθy hi;refine (hg z).2 ⟨x,hx,?_⟩;have h9:=(aL aC _ _ _).1 hz;rw [hx',hy,h8] at h9;exact h9
def Lm (l:Od):Prop:=∀ c,c<l→∃ d,d<l∧c<d
def mi (P:Od→Prop) (l:Od):Prop:=Lm l∧P l
def mj (P:Od→Prop) (l:Od):Prop:=Lm l∧P (l+1)
def uu (P:Od→Prop) (t p:Od):Prop:=
 t<p∧∀ q,q<p→(∃ l,l<p∧q<l∧mi P l)∧∃ l,l<p∧q<l∧mj P l
def gB (P:Od→Prop) (α t:Od):Prop:=
 mi P t∧(∀ u,u<t→¬mi P u)∧(∀ q,q<α→¬uu P t q) ∧
  ((uu P t α∧∃ l,l<t∧α=t+l∧(P (l+1+1)↔¬P (t+1))) ∨
  (α=t+t∧∃ l,l<α∧t<l∧mi P l∧∀ m,m<α→l≤ m→¬mj P m))
def Gd (P:Od→Prop) (α:Od):Prop:=
 ∃ t,t<α∧gB P α t
def gr (s:Od→Bool) (α:Od):Sz:=
 {p|∃ b:Od,b<α∧p=ZFSet.pair b.toZFSet (bit (s b))}
abbrev Q (s:Od→Bool) (α:Od):=N (gr s α)
abbrev Pp (s:Od→Bool) (α:Od) (b:Od):Prop:=b<α∧s b=true
theorem bJ (A:Sz) (b:Bool):bit b∈N A:=by
 have h1:(0:Od).toZFSet∈N A:=by
  obtain ⟨a,ha⟩:=aT 2;exact aR A 0 (lel (bK a) ha)
 have h0:bit false=(0:Od).toZFSet:=by
  refine bE fun z=>?_;constructor
  ·intro h; exact absurd h (aP z)
  ·intro h;obtain ⟨a,ha,_⟩:=aB.1 h;exact nlt (ltl ha (bK a))
 have h2:bit true={bit false,bit false}:=by
  refine bE fun z=>?_;rw [aU,aH];constructor
  ·intro h;refine il (bE fun y=>?_);exact ⟨fun h'=>absurd h' (h y),fun h'=>absurd h' (aP y)⟩
  ·rintro (h|h)
   ·rw [h]; exact aP
   ·rw [h]; exact aP
 cases b
 ·rw [h0]; exact h1
 ·rw [h2,h0]; exact bB h1 h1
section Translate
variable {s:Od→Bool} {α:Od} (hα:α<W2)
include hα
theorem dK {b:Od} (hb:b<α) :
  ZFSet.pair b.toZFSet (bit (s b))∈Q s α:=
 dH (aR _ b (lt_trans hb hα)) (bJ _ _)
theorem dV {x:Q s α} {b:Od} (hx:x.1=b.toZFSet) :
  p4 (gr s α) x↔(b<α∧s b=true):=by
 constructor
 ·rintro ⟨z,o,⟨c,hc,hz⟩,ho,h⟩;rw [(aL aC _ _ _).1 h,(dZ aC (bJ _ _) _).1 ho,hx] at hz;obtain ⟨h1,h2⟩:=bC hz;have h3:=bN h1;rw [h3];refine ⟨hc,?_⟩
  cases h4:s c
  ·rw [h4] at h2;exact absurd h2 dT
  ·rfl
 ·rintro ⟨h1,h2⟩;have h3:=dK (s:=s) hα h1;rw [h2] at h3;refine ⟨⟨_,h3⟩,⟨_,bJ _ true⟩,⟨b,h1,by rw [h2]⟩,
   (dZ aC (bJ _ _) _).2 rfl,(aL aC _ _ _).2 ?_⟩
  rw [hx]
theorem eA (p:Q s α):p5 (gr s α) p↔p.1=α.toZFSet:=by
 have key:∀ q:Q s α,(∃ z o:Q s α,z.1∈ gr s α∧p3 z q o) ↔
   q.1∈α.toZFSet:=by
  intro q;constructor
  ·rintro ⟨z,o,⟨c,hc,hz⟩,h⟩;rw [(aL aC _ _ _).1 h] at hz;rw [(bC hz).1];exact aA.2 hc
  ·intro h;obtain ⟨c,hc,hc'⟩:=aB.1 h;refine ⟨⟨_,dK (s:=s) hα hc⟩,⟨_,bJ _ (s c)⟩,⟨c,hc,rfl⟩,
    (aL aC _ _ _).2 ?_⟩
   rw [hc']
 constructor
 ·intro h;refine bE fun z=>?_;constructor
  ·intro hz;have hzX:=aC _ p.2 _ hz;exact (key ⟨z,hzX⟩).1 ((h ⟨z,hzX⟩).1 hz)
  ·intro hz;have hzX:=aC _ (aR (gr s α) α hα) _ hz;exact (h ⟨z,hzX⟩).2 ((key ⟨z,hzX⟩).2 hz)
 ·intro h q;rw [key q];rw [h]
theorem dD {x:Q s α} {b:Od} (hx:x.1=b.toZFSet) :
  q1 (gr s α) x↔mi (Pp s α) b:=
 and_congr (eM aC hx) (dV hα hx)
theorem cQ {x:Q s α} {b:Od} (hx:x.1=b.toZFSet) :
  p8 (gr s α) x↔(b+1<α∧s (b+1)=true):=by
 constructor
 ·rintro ⟨y,h1,h2⟩;exact (dV hα ((cC aC hx).1 h1)).1 h2
 ·intro h;have hy:(b+1).toZFSet∈Q s α:=aR _ _ (lt_trans h.1 hα);exact ⟨⟨_,hy⟩,(cC aC hx).2 rfl,(dV hα rfl).2 h⟩
theorem eN {x:Q s α} {b:Od} (hx:x.1=b.toZFSet) :
  p9 (gr s α) x↔(b+1+1<α∧s (b+1+1)=true):=by
 constructor
 ·rintro ⟨y,h1,h2⟩;exact (cQ hα ((cC aC hx).1 h1)).1 h2
 ·intro h;have hy:(b+1).toZFSet∈Q s α:=
   aR _ _ (lt_trans (lt_trans (aD _) h.1) hα)
  exact ⟨⟨_,hy⟩,(cC aC hx).2 rfl,(cQ hα rfl).2 h⟩
theorem eB {x:Q s α} {b:Od} (hx:x.1=b.toZFSet) :
  q2 (gr s α) x↔mj (Pp s α) b:=
 and_congr (eM aC hx) (cQ hα hx)
omit hα in
theorem dW {A:Sz} {p:N A} {b:Od} (hp:p.1=b.toZFSet)
  {R:N A→Prop} {S:Od→Prop}
  (h:∀ (x:N A) (c:Od),x.1= c.toZFSet→(R x↔S c)) :
  (∃ x:N A,x.1∈p.1∧R x)↔∃ c,c<b∧S c:=by
 constructor
 ·rintro ⟨x,h1,h2⟩;obtain ⟨c,hc,hc'⟩:=oN hp h1;exact ⟨c,hc,(h x c hc').1 h2⟩
 ·rintro ⟨c,hc,h2⟩;have hcX:c.toZFSet∈N A:=aC _ p.2 _ (iN hp hc);refine ⟨⟨_,hcX⟩,?_,(h _ c rfl).2 h2⟩;rw [hp];exact aA.2 hc
omit hα in
theorem cL {A:Sz} {p:N A} {b:Od} (hp:p.1=b.toZFSet)
  {R:N A→Prop} {S:Od→Prop}
  (h:∀ (x:N A) (c:Od),x.1= c.toZFSet→(R x↔S c)) :
  (∀ x:N A,x.1∈p.1→R x)↔∀ c,c<b→S c:=by
 constructor
 ·intro h1 c hc;have hcX:c.toZFSet∈N A:=aC _ p.2 _ (iN hp hc);refine (h ⟨_,hcX⟩ c rfl).1 (h1 _ ?_);rw [hp];exact aA.2 hc
 ·intro h1 x hx;obtain ⟨c,hc,hc'⟩:=oN hp hx;exact (h x c hc').2 (h1 c hc)
omit hα in
theorem cR {A:Sz} {x y:N A} {b c:Od}
  (hx:x.1=b.toZFSet) (hy:y.1= c.toZFSet) :
  x.1∈y.1↔b< c:=by
 rw [hx,hy];exact aA
theorem eP {x y:Q s α} {b c:Od} (hx:x.1=b.toZFSet)
  (hy:y.1= c.toZFSet) :
  q3 (gr s α) x y↔uu (Pp s α) b c:=
 and_congr (cR hx hy) (cL hy fun _ _ hq=>and_congr
  (dW hy fun _ _ hl=>and_congr (cR hq hl) (dD hα hl))
  (dW hy fun _ _ hl=>and_congr (cR hq hl) (eB hα hl)))
theorem dE {l t p:Q s α} {a b c:Od} (hl:l.1=a.toZFSet)
  (ht:t.1=b.toZFSet) (hp:p.1= c.toZFSet) (hbc:b≤ c)
  (ha:a<W2) (hb:b<W2) :
  (∃ f:Q s α,q4 f l t p)↔c=b+a:=by
 constructor
 ·rintro ⟨f,hf⟩;exact cV aC hl ht hp hbc hf
 ·intro h;obtain ⟨g,hg⟩:=cG b a;have hgN:=eG (gr s α) hb a ha g hg;rw [h] at hp;exact ⟨⟨g,hgN⟩,dJ aC hl ht hp hg⟩
theorem dL {p t:Q s α} {b:Od} (hp:p.1=α.toZFSet)
  (hb:b<α) (ht:t.1=b.toZFSet) :
  pB (gr s α) t p↔gB (Pp s α) α b:=by
 unfold pB gB;have hb2:=lt_trans hb hα;refine and_congr (dD hα ht) (and_congr (cL ht fun _ _ hu=>not_congr (dD hα hu))
  (and_congr (cL hp fun _ _ hq=>not_congr (eP hα ht hq)) (or_congr (and_congr
   (eP hα ht hp) ?_) (and_congr (dE hα ht ht hp (le_of_lt hb) hb2 hb2) ?_))))
 ·constructor
  ·rintro ⟨l,h1,h2,h3⟩;obtain ⟨c,hc,hc'⟩:=aB.1 (show l.1∈b.toZFSet from ht▸h1);exact ⟨c,hc,(dE hα hc' ht hp (le_of_lt hb) (lt_trans hc hb2) hb2).1 h2,
    (eN hα hc').symm.trans (h3.trans (not_congr (cQ hα ht)))⟩
  ·rintro ⟨c,hc,h2,h3⟩;have hcN:=aR (gr s α) c (lt_trans hc hb2);exact ⟨⟨_,hcN⟩,(cR rfl ht).2 hc,
    (dE hα rfl ht hp (le_of_lt hb) (lt_trans hc hb2) hb2).2 h2,
    (eN hα rfl).trans (h3.trans (not_congr (cQ hα ht)).symm)⟩
 ·refine dW hp fun l c hl=>and_congr (cR ht hl) (and_congr (dD hα hl)
   (cL hp fun m d hm=>?_))
  refine imp_congr ?_ (not_congr (eB hα hm));constructor
  ·rintro (h|h)
   ·have h1:c.toZFSet=d.toZFSet:=by rw [← hl,← hm,h]
    exact le_of_eq (bN h1)
   ·exact le_of_lt ((cR hl hm).1 h)
  ·intro h;rcases aW h with h|h
   ·refine il (sx ?_);rw [hl,hm,h]
   ·exact ir ((cR hl hm).2 h)
theorem eV:q7 (gr s α) (Q s α)↔Gd (Pp s α) α:=by
 constructor
 ·rintro ⟨p,h1,t,h2,h3⟩;have hp:=(eA hα p).1 h1;obtain ⟨b,hb,hb'⟩:=aB.1 (show t.1∈α.toZFSet from hp▸h2);exact ⟨b,hb,(dL hα hp hb hb').1 h3⟩
 ·rintro ⟨b,hb,h⟩;exact ⟨⟨_,aR _ α hα⟩,(eA hα _).2 rfl,⟨_,aR _ b (lt_trans hb hα)⟩,
   aA.2 hb,(dL hα rfl hb rfl).2 h⟩
end Translate
theorem dM {l l':Od} (hl:∀ b,b<l→b+1<l)
  (hl':∀ b,b<l'→b+1<l') {n m:ℕ}
  (h:l+(n:Od)=l'+(m:Od)):n= m:=by
 have key:∀ a b:Od,(∀ c,c<b→ c+1<b)→a<b→∀ k:ℕ,
   a+(k:Od)<b:=by
  intro a b hb hab k
  induction k with
  | zero=>rw [aZ]; exact hab
  | succ k ih=>rw [aY]; exact hb _ ih
 rcases lt_trichotomy l l' with h1|h1|h1
 ·have h2:=ltl (key l l' hl' h1 n) (aJ l' (m:Od));rw [h] at h2;exact nlt h2
 ·rw [h1] at h;exact cX (aQ h)
 ·have h2:=ltl (key l' l hl h1 m) (aJ l (n:Od));rw [h] at h2;exact nlt h2
theorem aM {l b:Od} (hl:Lm l) (hb:b<l):b+1<l:=by
 obtain ⟨d,hd,hd'⟩:=hl b hb;exact lel (bX hd') hd
theorem eH {l:Od} (hl:Lm l):fM l:=by
 refine ⟨l,0,(bG l).2 fun b hb=>aM hl hb,?_⟩;exact (aZ l).symm
theorem eQ {l:Od} (hl:Lm l):fM (l+1+1):=by
 refine ⟨l,1,(bG l).2 fun b hb=>aM hl hb,?_⟩;have h:((2 * 1:ℕ):Od)=((0+1+1:ℕ):Od):=rfl;rw [h,aY,aY,aZ]
theorem dN {l:Od} (hl:Lm l):¬fM (l+1):=by
 rintro ⟨l',n,h1,h2⟩;have h3:l+((0+1:ℕ):Od)=l'+((2 * n:ℕ):Od):=by
  rw [aY,aZ];exact h2
 have h4:=dM (fun b hb=>aM hl hb) ((bG l').1 h1) h3
 omega
abbrev Str:Type 1:=(b:Od)→(Set.Iio b→Bool)→Bool
def Fol (T:Od→Prop) (S:Str) (s:Od→Bool):Prop:=
 ∀ b,T b→ s b=S b (fun x=>s x.1)
theorem bL (T:Od→Prop) (S:Str) (g:Od→Bool) :
  ∃ s:Od→Bool,Fol T S s∧∀ b,¬T b→ s b= g b:=by
 classical
 obtain ⟨s,hs⟩:=eL (fun b h=>if T b then S b h else g b);refine ⟨s,fun b hb=>?_,fun b hb=>?_⟩
 ·rw [hs b,if_pos hb]
 ·rw [hs b,if_neg hb]
theorem bQ {T:Od→Prop} {S:Str} {s s':Od→Bool}
  (h:Fol T S s) (h':Fol T S s') (a:Od)
  (hg:∀ c,c≤a→¬T c→ s c= s' c):∀ c,c≤a→ s c= s' c:=by
 intro c;refine bY (P:=fun c=>c≤a→ s c= s' c) ?_ c;intro c ih hc;by_cases hT:T c
 ·rw [h c hT,h' c hT];exact congrArg (S c) (funext fun x=>ih x.1 x.2 (le_trans (le_of_lt x.2) hc))
 ·exact hg c hc hT
theorem cD (P:Od→Prop) (nx:List Od→Od)
  (h:∀ D:List Od,(∀ d,d∈D→P d)→P (nx D)∧∀ d,d∈D→d<nx D) :
  ∃ (d:ℕ→Od) (D:ℕ→List Od),(∀ n,d n=nx (D n)) ∧
   (∀ n x,x∈D n↔∃ k,k<n∧x=d k)∧(∀ n,P (d n)) ∧
   (∀ m n,m<n→d m<d n)∧(∀ m n,d m<d n→ m<n):=by
 let D:ℕ→List Od:=fun n=>Nat.rec [] (fun _ D=>nx D :: D) n;have hD:∀ n,D (n+1)=nx (D n) :: D n:=fun _=>rfl;have hD0:D 0= []:=rfl;have h1:∀ n,∀ d,d∈D n→P d:=by
  intro n
  induction n with
  | zero=>intro d hd; rw [hD0] at hd; cases hd
  | succ n ih=>
   intro d hd;rw [hD] at hd;rcases List.mem_cons.1 hd with hd|hd
   ·rw [hd]; exact (h _ ih).1
   ·exact ih d hd
 have h2:∀ n x,x∈D n↔∃ k,k<n∧x=nx (D k):=by
  intro n
  induction n with
  | zero=>
   intro x;rw [hD0];exact ⟨fun hd=>(by cases hd),fun ⟨k,hk,_⟩=>absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih=>
   intro x;rw [hD,List.mem_cons,ih];constructor
   ·rintro (hx|⟨k,hk,hx⟩)
    ·exact ⟨n,Nat.lt_succ_self n,hx⟩
    ·exact ⟨k,Nat.lt_succ_of_lt hk,hx⟩
   ·rintro ⟨k,hk,hx⟩;rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3|h3
    ·exact ir ⟨k,h3,hx⟩
    ·rw [h3] at hx; exact il hx
 have h3:∀ m n,m<n→nx (D m)<nx (D n):=fun m n hmn=>
  (h _ (h1 n)).2 _ ((h2 n _).2 ⟨m,hmn,rfl⟩)
 refine ⟨fun n=>nx (D n),D,fun _=>rfl,h2,fun n=>(h _ (h1 n)).1,h3,?_⟩;intro m n hmn;rcases Nat.lt_trichotomy m n with h4|h4|h4
 ·exact h4
 ·rw [h4] at hmn; exact nlt hmn
 ·exact nlt (lt_trans hmn (h3 _ _ h4))
theorem cT (D:List Od) (a:Od) (ha:a∈D) :
  ∃ m,m∈D∧∀ d,d∈D→d≤ m:=by
 induction D generalizing a with
 | nil=>cases ha
 | cons b D ih=>
  by_cases h:∃ c,c∈D
  ·obtain ⟨c,hc⟩:=h;obtain ⟨m,hm,hm'⟩:=ih c hc;obtain ⟨e,h1,h2,h3⟩:=bH b m;exact ⟨e,List.mem_cons.2 (h3.imp id fun (h:e= m)=>h▸hm),fun d hd=>
    (List.mem_cons.1 hd).elim (fun h=>h▸h1) fun h=>le_trans (hm' d h) h2⟩
  ·exact ⟨b,List.mem_cons.2 (il rfl),fun d hd=>
    (List.mem_cons.1 hd).elim le_of_eq fun h'=>absurd ⟨d,h'⟩ h⟩
theorem cM {P:Od→Prop} {t p:Od} {M:Od→Prop}
  (hM:(∀ l,t<l→ mi P l→M l)∨(∀ l,t<l→ mj P l→M l))
  (D:List Od) (hD:∀ l,t<l→l<p→M l→l∈D):¬uu P t p:=by
 classical
 rintro ⟨h1,h2⟩;have h3:∀ q,t≤q→q<p→∃ l,l<p∧q<l∧M l:=by
  intro q hq hqp;obtain ⟨⟨l,k1,k2,k3⟩,⟨m,k4,k5,k6⟩⟩:=h2 q hqp;rcases hM with hM|hM
  ·exact ⟨l,k1,k2,hM l (lel hq k2) k3⟩
  ·exact ⟨m,k4,k5,hM m (lel hq k5) k6⟩
 obtain ⟨l,k1,k2,k3⟩:=h3 t (le_refl _) h1;have h4:∀ x,x∈D.filter (fun x=>decide (t<x∧x<p))↔x∈D∧(t<x∧x<p):=by
  intro x;rw [List.mem_filter,decide_eq_true_iff]
 obtain ⟨m,hm,hm'⟩:=cT _ l ((h4 l).2 ⟨hD l k2 k1 k3,k2,k1⟩);obtain ⟨_,k4,k5⟩:=(h4 m).1 hm;obtain ⟨n,k6,k7,k8⟩:=h3 m (le_of_lt k4) k5;have k9:=lt_trans k4 k7;exact absurd (ltl k7 (hm' n ((h4 n).2 ⟨hD n k9 k6 k8,k9,k6⟩))) (lt_irrefl _)
def oo (s:Od→Bool) (b:Od):Prop:=s b=true
theorem dP {t c:Od} (hc:Lm c) (h0:Lm t):Lm (t+ c):=by
 intro q hq;rcases lt_or_ge q t with h|h
 ·obtain ⟨d,hd,hd'⟩:=h0 q h;exact ⟨d,ltl hd (aJ t c),hd'⟩
 ·obtain ⟨e,he⟩:=aG h;rw [he] at hq ⊢;obtain ⟨d,hd,hd'⟩:=hc e (aF hq);exact ⟨t+d,aE hd,aE hd'⟩
theorem dX (S:Str):∃ s,Fol fM S s∧∀ α,¬Gd (oo s) α:=by
 classical
 refine cBC fun hcon=>?_;have hw:∀ s,Fol fM S s→∃ α,Gd (oo s) α:=by
  intro s hs;refine cBC fun h=>hcon ⟨s,hs,fun α hα=>h ⟨α,hα⟩⟩
 obtain ⟨s₀,hs₀,hg₀⟩:=bL fM S (fun _=>false);obtain ⟨_,t,_,ht,htmin,_⟩:=hw s₀ hs₀;have hLt:Lm t:=ht.1;have hR:∀ (b:Bool) (M:Od→Prop),∃ s,Fol fM S s ∧
   ∀ c,¬fM c→ s c= if c=t+1 then b else decide (∃ d,M d∧c=d+1):=
  fun b M=>bL fM S _
 let R:Bool→(Od→Prop)→Od→Bool:=fun b M=>cCh (hR b M);have R1:∀ b M,Fol fM S (R b M):=fun b M=>(cSp (hR b M)).1;have R2:∀ b M c,¬fM c →
   R b M c= if c=t+1 then b else decide (∃ d,M d∧c=d+1):=
  fun b M=>(cSp (hR b M)).2
 have f1:∀ b M,(∀ d,M d→t<d)→∀ c,c≤t→R b M c= s₀ c:=by
  intro b M hM;refine bQ (R1 b M) hs₀ t fun c hc hc'=>?_;rw [R2 b M c hc',hg₀ c hc',if_neg]
  ·refine decide_eq_false ?_;rintro ⟨d,hd,hd'⟩;rw [hd'] at hc;exact nlt (ltl (lt_trans (hM d hd) (aD d)) hc)
  ·intro h;rw [h] at hc;exact nlt (ltl (aD t) hc)
 have f2:∀ b M,R b M (t+1)=b:=by
  intro b M;rw [R2 b M _ (dN hLt),if_pos rfl]
 have f3:∀ b M l,Lm l→t<l→(R b M (l+1)=true↔M l):=by
  intro b M l hl htl;rw [R2 b M _ (dN hl),if_neg,decide_eq_true_iff]
  ·constructor
   ·rintro ⟨d,hd,hd'⟩;rw [aX hd'];exact hd
   ·intro h;exact ⟨l,h,rfl⟩
  ·intro h;rw [aX h] at htl;exact lt_irrefl _ htl
 have W:∀ b M,(∀ d,M d→t<d)→∃ α,t<α∧(∀ q,q<α→¬uu (oo (R b M)) t q) ∧
   ((uu (oo (R b M)) t α∧∃ l,l<t∧α=t+l∧(s₀ (l+1+1)=true↔¬b=true)) ∨
   (α=t+t∧∃ l,l<α∧t<l∧mi (oo (R b M)) l ∧
    ∀ m,m<α→l≤ m→¬mj (oo (R b M)) m)):=by
  intro b M hM;obtain ⟨α,t',h1,h2,h3,h4,h5⟩:=hw _ (R1 b M);have ht':t'=t:=by
   rcases lt_trichotomy t' t with h|h|h
   ·refine absurd ⟨h2.1,?_⟩ (htmin t' h);have:=h2.2;unfold oo at this;rw [f1 b M hM t' (le_of_lt h)] at this;exact this
   ·exact h
   ·refine absurd ⟨hLt,?_⟩ (h3 t h);unfold oo;rw [f1 b M hM t (le_refl t)];exact ht.2
  rw [ht'] at h1 h4 h5;refine ⟨α,h1,h4,h5.imp (fun h=>⟨h.1,?_⟩) (fun h=>h)⟩;obtain ⟨l,k1,k2,k3⟩:=h.2;refine ⟨l,k1,k2,?_⟩;unfold oo at k3;rw [f2 b M,f1 b M hM _ (le_of_lt (aM hLt (aM hLt k1)))] at k3;exact k3
 have nx:∀ (b:Bool) (D:List Od),(∀ d,d∈D→Lm d∧t<d∧d<t+t) →
   ∃ l,Lm l∧t<l∧l<t+t∧R b (fun x=>x∈D) l=true∧∀ d,d∈D→d<l:=by
  intro b D hD;have hM:∀ d,d∈D→t<d:=fun d hd=>(hD d hd).2.1;obtain ⟨α,_,_,h3⟩:=W b (fun x=>x∈D) hM;rcases h3 with h3|⟨h3,l,h4,h5,h6,h7⟩
  ·refine absurd h3.1 (cM (M:=fun x=>x∈D) (ir fun l hl hl'=>?_) D
    fun l _ _ hl=>hl)
   exact (f3 b _ l hl'.1 hl).1 hl'.2
  ·rw [h3] at h4 h7;refine ⟨l,h6.1,h5,h4,h6.2,fun d hd=>?_⟩;rcases lt_or_ge d l with h8|h8
   ·exact h8
   ·obtain ⟨k1,k2,k3⟩:=hD d hd;exact absurd ⟨k1,(f3 b (fun x=>x∈D) d k1 k2).2 hd⟩ (h7 d k3 h8)
 have nx':∀ D:List Od,∃ e,(∀ d,d∈D→Lm d∧t<d∧d<t+t) →
   (Lm e∧t<e∧e<t+t)∧(∀ d,d∈D→d<e) ∧
   ∀ b,∃ l,Lm l∧t<l∧l≤e∧R b (fun x=>x∈D) l=true∧∀ d,d∈D→d<l:=by
  intro D;by_cases hD:∀ d,d∈D→Lm d∧t<d∧d<t+t
  ·obtain ⟨l₁,a1,a2,a3,a4,a5⟩:=nx true D hD;obtain ⟨l₂,b1,b2,b3,b4,b5⟩:=nx false D hD;obtain ⟨e,c1,c2,c3⟩:=bH l₁ l₂;refine ⟨e,fun _=>⟨?_,fun d hd=>ltl (a5 d hd) c1,fun b=>?_⟩⟩
   ·rcases c3 with c3|c3
    ·rw [c3]; exact ⟨a1,a2,a3⟩
    ·rw [c3]; exact ⟨b1,b2,b3⟩
   ·cases b
    ·exact ⟨l₂,b1,b2,c2,b4,b5⟩
    ·exact ⟨l₁,a1,a2,c1,a4,a5⟩
  ·exact ⟨t,fun h=>absurd h hD⟩
 obtain ⟨d,D,d1,d2,d3,d4,d5⟩:=cD (fun d=>Lm d∧t<d∧d<t+t)
  (fun D=>cCh (nx' D))
  (fun D hD=>⟨(cSp (nx' D) hD).1,(cSp (nx' D) hD).2.1⟩)
 have d6:∀ n b,∃ l,Lm l∧t<l∧l≤d n∧R b (fun x=>x∈D n) l=true ∧
   ∀ x,x∈D n→x<l:=by
  intro n b;rw [d1 n];refine (cSp (nx' (D n)) ?_).2.2 b;intro x hx;obtain ⟨k,_,hk⟩:=(d2 n x).1 hx;rw [hk];exact d3 k
 obtain ⟨p,p1,p2,_⟩:=cN d;have hdp:∀ n,d n<p:=fun n=>ltl (d4 n (n+1) (Nat.lt_succ_self n)) (p1 _);have hp:p≤t+t:=by
  rcases lt_or_ge (t+t) p with h|h
  ·obtain ⟨n,hn⟩:=p2 _ h;exact nlt (lt_trans hn (d3 n).2.2)
  ·exact h
 let M:Od→Prop:=fun x=>∃ n,x=d n;have hM:∀ x,M x→t<x:=by
  rintro x ⟨n,hn⟩;rw [hn];exact (d3 n).2.1
 have ag:∀ b n c,c≤d n→R b M c=R b (fun x=>x∈D n) c:=by
  intro b n;refine bQ (R1 b M) (R1 b _) (d n) fun c hc hc'=>?_;rw [R2 b M c hc',R2 b _ c hc'];have h:(∃ x,M x∧c=x+1)↔∃ x,x∈D n∧c=x+1:=by
   constructor
   ·rintro ⟨x,⟨k,hk⟩,hx⟩;refine ⟨x,(d2 n x).2 ⟨k,d5 _ _ ?_,hk⟩,hx⟩;rw [← hk];exact ltl (aD x) (by rw [← hx]; exact hc)
   ·rintro ⟨x,hx,hx'⟩;obtain ⟨k,_,hk⟩:=(d2 n x).1 hx;exact ⟨x,⟨k,hk⟩,hx'⟩
  rw [decide_eq_decide.2 h]
 have mk:∀ b,uu (oo (R b M)) t p:=by
  intro b;refine ⟨lt_trans (d3 0).2.1 (hdp 0),fun q hq=>?_⟩;obtain ⟨n,hn⟩:=p2 q hq;constructor
  ·obtain ⟨l,h1,_,h3,h4,h5⟩:=d6 (n+1) b;refine ⟨l,lel h3 (hdp _),lt_trans hn (h5 _ ?_),h1,?_⟩
   ·exact (d2 _ _).2 ⟨n,Nat.lt_succ_self n,rfl⟩
   ·unfold oo;rw [ag b (n+1) l h3];exact h4
  ·exact ⟨d n,hdp n,hn,(d3 n).1,(f3 b M (d n) (d3 n).1 (d3 n).2.1).2 ⟨n,rfl⟩⟩
 have nm:∀ b q,q<p→¬uu (oo (R b M)) t q:=by
  intro b q hq;obtain ⟨n,hn⟩:=p2 q hq;refine cM (M:=M) (ir fun l hl hl'=>(f3 b M l hl'.1 hl).1 hl'.2) (D n) ?_;rintro l _ hl ⟨k,hk⟩;refine (d2 n l).2 ⟨k,d5 _ _ ?_,hk⟩;rw [← hk];exact lt_trans hl hn
 have fin:∀ b,∃ l,l<t∧p=t+l∧(s₀ (l+1+1)=true↔¬b=true):=by
  intro b;obtain ⟨α,_,h2,h3⟩:=W b M hM;rcases lt_trichotomy α p with h|h|h
  ·rcases h3 with h3|⟨h3,_⟩
   ·exact absurd h3.1 (nm b α h)
   ·rw [h3] at h;exact nlt (ltl h hp)
  ·rw [h] at h3;rcases h3 with h3|⟨_,l,h4,_,_,h7⟩
   ·exact h3.2
   ·obtain ⟨m,k1,k2,k3⟩:=((mk b).2 l h4).2;exact absurd k3 (h7 m k1 (le_of_lt k2))
  ·exact absurd (mk b) (h2 p h)
 obtain ⟨l₁,_,a2,a3⟩:=fin true;obtain ⟨l₂,_,b2,b3⟩:=fin false;rw [a2] at b2;rw [← aQ b2] at b3;have h1:s₀ (l₁+1+1)=true:=b3.2 (by decide)
 exact a3.1 h1 rfl
theorem dQ (S:Str):∃ s,Fol (fun b=>¬fM b) S s ∧
  ∃ α,α<W2∧Gd (oo s) α:=by
 classical
 refine cBC fun hcon=>?_;have hw:∀ s,Fol (fun b=>¬fM b) S s→∀ α,α<W2 →
   ¬Gd (oo s) α:=fun s hs α hα h=>hcon ⟨s,hs,α,hα,h⟩
 obtain ⟨t,ht⟩:∃ t,t=W1:=⟨_,rfl⟩;have hLt:Lm t:=by
  intro c hc;rw [ht] at hc ⊢;exact ⟨c+1,aN 1 hc,aD c⟩
 have ht2:t<W2:=by rw [ht]; exact eR
 have htt2:t+t<W2:=cU ht2 ht2;obtain ⟨x,hx⟩:=eK;have hR:∀ (n:ℕ) (M:Od→Prop),∃ s,Fol (fun b=>¬fM b) S s ∧
   ∀ c,¬¬fM c→ s c=decide (c=t∨M c ∨
    ∃ l,l<t∧Lm l∧x l n=true∧c=l+1+1):=
  fun n M=>bL (fun b=>¬fM b) S _
 let R:ℕ→(Od→Prop)→Od→Bool:=fun n M=>cCh (hR n M);have R1:∀ n M,Fol (fun b=>¬fM b) S (R n M):=
  fun n M=>(cSp (hR n M)).1
 have R2:∀ n M c,fM c→R n M c=decide (c=t∨M c ∨
    ∃ l,l<t∧Lm l∧x l n=true∧c=l+1+1):=
  fun n M c hc=>(cSp (hR n M)).2 c (fun h=>h hc)
 have hns:∀ l l':Od,Lm l→l ≠ l'+1:=by
  intro l l' hl h;have h1:=aM hl (show l'<l by rw [h]; exact aD l')
  rw [h] at h1;exact lt_irrefl _ h1
 have f1:∀ n M l,Lm l→(R n M l=true↔l=t∨M l):=by
  intro n M l hl;rw [R2 n M l (eH hl),decide_eq_true_iff];constructor
  ·rintro (h|h|⟨l',_,_,_,h⟩)
   ·exact il h
   ·exact ir h
   ·exact absurd h (hns _ _ hl)
  ·rintro (h|h)
   ·exact il h
   ·exact ir (il h)
 have f2:∀ n M l,(∀ d,M d→Lm d)→Lm l→l<t →
   (R n M (l+1+1)=true↔x l n=true):=by
  intro n M l hM hl hlt;rw [R2 n M _ (eQ hl),decide_eq_true_iff];constructor
  ·rintro (h|h|⟨l',_,_,h,h'⟩)
   ·exact absurd h.symm (hns _ _ hLt)
   ·exact absurd rfl (hns _ _ (hM _ h))
   ·rw [aX (aX h')];exact h
  ·intro h;exact ir (ir ⟨l,hlt,hl,h,rfl⟩)
 have f3:∀ n M M' a,(∀ c,c≤a→(M c↔M' c))→R n M a=R n M' a:=by
  intro n M M' a h;refine bQ (R1 n M) (R1 n M') a (fun c hc hc'=>?_) a (le_refl a);have hc'':fM c:=cBC hc';rw [R2 n M c hc'',R2 n M' c hc''];refine decide_eq_decide.2 ?_;rw [h c hc]
 have ba:∀ n M,(∀ d,M d→t<d) →
   mi (oo (R n M)) t∧∀ u,u<t→¬mi (oo (R n M)) u:=by
  intro n M hM;refine ⟨⟨hLt,(f1 n M t hLt).2 (il rfl)⟩,?_⟩;rintro u hu ⟨hu1,hu2⟩;rcases (f1 n M u hu1).1 hu2 with h|h
  ·rw [h] at hu; exact lt_irrefl _ hu
  ·exact nlt (lt_trans hu (hM u h))
 have m1:∀ n M l,t<l→ mi (oo (R n M)) l→M l:=by
  rintro n M l hl ⟨hl1,hl2⟩;rcases (f1 n M l hl1).1 hl2 with h|h
  ·rw [h] at hl; exact nlt hl
  ·exact h
 have nx:∀ (n:ℕ) (D:List Od),(∀ d,d∈D→Lm d∧t<d∧d<t+t) →
   ∃ k,k<t+t∧(D ≠ []→Lm k∧R n (fun x=>x∈D) (k+1)=true) ∧
    ∀ d,d∈D→d≤k:=by
  intro n D hD
  cases D with
  | nil=>exact ⟨t,(by
    rw [ht];obtain ⟨a,ha⟩:=aT 1;have h1:=lel (aJ (W1) a) (aE ha);exact h1),fun h=>absurd rfl h,fun d hd=>(by cases hd)⟩
  | cons e D'=>
   generalize hDD:e :: D'=D at hD
   have heD:e∈D:=by rw [← hDD]; exact List.mem_cons.2 (il rfl)
   have hM:∀ d,d∈D→t<d:=fun d hd=>(hD d hd).2.1;obtain ⟨m,hm,hm'⟩:=cT D e heD;refine cBC fun hno=>hw _ (R1 n (fun x=>x∈D)) (t+t) htt2 ?_;have htm:=hD m hm;refine ⟨t,lt_trans htm.2.1 htm.2.2,(ba n _ hM).1,(ba n _ hM).2,?_,ir ⟨rfl,m,
    htm.2.2,htm.2.1,⟨htm.1,(f1 n _ m htm.1).2 (ir hm)⟩,?_⟩⟩
   ·exact fun q _=>cM (M:=fun x=>x∈D) (il (m1 n _)) D fun l _ _ hl=>hl
   ·rintro k hk hmk ⟨h1,h2⟩;exact hno ⟨k,hk,fun _=>⟨h1,h2⟩,fun d hd=>le_trans (hm' d hd) hmk⟩
 have nx':∀ (μ:Od),μ<t→∀ D:List Od,∃ e,
   (∀ d,d∈D→Lm d∧t<d∧d<t+t) →
   (Lm e∧t<e∧e<t+t)∧(∀ d,d∈D→d<e)∧t+μ<e ∧
   ∀ n,∃ k,k<e∧(D ≠ []→Lm k∧R n (fun x=>x∈D) (k+1)=true) ∧
    ∀ d,d∈D→d≤k:=by
  intro μ hμ D;by_cases hD:∀ d,d∈D→Lm d∧t<d∧d<t+t
  ·have h1:∀ n,∃ c,c<t∧∃ k,k≤t+ c ∧
     (D ≠ []→Lm k∧R n (fun x=>x∈D) (k+1)=true)∧∀ d,d∈D→d≤k:=by
    intro n;obtain ⟨k,k1,k2,k3⟩:=nx n D hD;rcases lt_or_ge k t with h|h
    ·exact ⟨μ,hμ,k,le_trans (le_of_lt h) (aJ _ _),k2,k3⟩
    ·obtain ⟨c,hc⟩:=aG h;rw [hc] at k1;exact ⟨c,aF k1,k,le_of_eq hc,k2,k3⟩
   obtain ⟨c,c1,_,c3⟩:=cN (fun n=>cCh (h1 n));have c4:c<t:=by
    rw [ht];refine c3 fun n=>?_;rw [← ht];exact (cSp (h1 n)).1
   obtain ⟨c',a1,a2,a3⟩:=bH c μ;have c5:c'<W1:=by
    rw [← ht];rcases a3 with a3|a3
    ·rw [a3]; exact c4
    ·rw [a3]; exact hμ
   obtain ⟨l,b1,b2,b3⟩:=eC c5;have hl:Lm l:=fun b hb=>⟨b+1,b3 b hb,aD b⟩;have hk:∀ n,∃ k,k<t+l∧(D ≠ []→Lm k∧R n (fun x=>x∈D) (k+1)=true) ∧
     ∀ d,d∈D→d≤k:=by
    intro n;obtain ⟨_,k,k1,k2,k3⟩:=cSp (h1 n);refine ⟨k,lel k1 (aE (lel ?_ (lel a1 b2))),k2,k3⟩;exact c1 n
   refine ⟨t+l,fun _=>⟨⟨dP hl hLt,?_,aE (by rw [ht]; exact b1)⟩,?_,?_,hk⟩⟩
   ·exact lel (aJ t c') (aE b2)
   ·intro d hd;obtain ⟨k,k1,_,k3⟩:=hk 0;exact lel (k3 d hd) k1
   ·exact aE (lel a2 b2)
  ·exact ⟨t,fun h=>absurd h hD⟩
 have la:∀ μ,μ<t→∃ l,l<t∧μ<l ∧
   ∀ n,(x l n=true↔R n (fun _=>False) (t+1)=true):=by
  intro μ hμ;obtain ⟨d,D,d1,d2,d3,d4,d5⟩:=cD (fun d=>Lm d∧t<d∧d<t+t)
   (fun D=>cCh (nx' μ hμ D))
   (fun D hD=>⟨(cSp (nx' μ hμ D) hD).1,
    (cSp (nx' μ hμ D) hD).2.1⟩)
  have hDn:∀ n x,x∈D n→Lm x∧t<x∧x<t+t:=by
   intro n x hx;obtain ⟨k,_,hk⟩:=(d2 n x).1 hx;rw [hk];exact d3 k
  have d6:∀ j n,∃ k,Lm k∧d j≤k∧k<d (j+1) ∧
    R n (fun x=>x∈D (j+1)) (k+1)=true:=by
   intro j n;rw [d1 (j+1)];obtain ⟨k,k1,k2,k3⟩:=
    (cSp (nx' μ hμ (D (j+1))) (hDn (j+1))).2.2.2 n
   have hj:d j∈D (j+1):=(d2 _ _).2 ⟨j,Nat.lt_succ_self j,rfl⟩;have hne:D (j+1) ≠ []:=by
    intro h;rw [h] at hj
    cases hj
   exact ⟨k,(k2 hne).1,k3 _ hj,k1,(k2 hne).2⟩
  have d7:t+μ<d 0:=by
   rw [d1 0];exact (cSp (nx' μ hμ (D 0)) (hDn 0)).2.2.1
  have ha:∀ n,∃ a,a<t∧d n=t+a:=by
   intro n;obtain ⟨a,ha⟩:=aG (le_of_lt (d3 n).2.1);refine ⟨a,?_,ha⟩;have h:=(d3 n).2.2;rw [ha] at h;exact aF h
  let a:ℕ→Od:=fun n=>cCh (ha n);have a1:∀ n,a n<t:=fun n=>(cSp (ha n)).1;have a2:∀ n,d n=t+a n:=fun n=>(cSp (ha n)).2;obtain ⟨l,l1,l2,l3⟩:=cN a;have hlt:l<t:=by
   rw [ht];refine l3 fun n=>?_;rw [← ht];exact a1 n
  have hdl:∀ n,d n<t+l:=by
   intro n;refine ltl (d4 n (n+1) (Nat.lt_succ_self n)) ?_;rw [a2];exact bM (l1 _)
  have hcof:∀ q,q<t+l→∃ n,q<d n:=by
   intro q hq;rcases lt_or_ge q t with h|h
   ·exact ⟨0,lt_trans h (d3 0).2.1⟩
   ·obtain ⟨c,hc⟩:=aG h;rw [hc] at hq;obtain ⟨n,hn⟩:=l2 c (aF hq);refine ⟨n,?_⟩;rw [hc,a2];exact aE hn
  have hLl:Lm l:=by
   intro c hc;obtain ⟨n,hn⟩:=l2 c hc;refine ⟨a n,?_,hn⟩;have h:=hdl n;rw [a2] at h;exact aF h
  have hμl:μ<l:=aF (lt_trans d7 (hdl 0));refine ⟨l,hlt,hμl,fun n=>?_⟩;let M:Od→Prop:=fun x=>∃ n,x=d n;have hM:∀ x,M x→t<x:=by
   rintro x ⟨n,hn⟩;rw [hn];exact (d3 n).2.1
  have hML:∀ x,M x→Lm x:=by
   rintro x ⟨n,hn⟩;rw [hn];exact (d3 n).1
  have sd:R n M (t+1)=R n (fun _=>False) (t+1):=by
   refine f3 n M _ (t+1) fun c hc=>⟨fun h=>?_,fun h=>h.elim⟩;rcases aW hc with h1|h1
   ·exact hns _ _ (hML c h) h1
   ·exact nlt (ltl (hM c h) (aK h1))
  have hno:=hw _ (R1 n M) (t+l) (lt_trans (aE hlt) htt2);have hyes:(x l n=true↔¬R n (fun _=>False) (t+1)=true) →
    Gd (oo (R n M)) (t+l):=by
   intro hs;have h0:t<t+l:=lt_trans (d3 0).2.1 (hdl 0);refine ⟨t,h0,(ba n M hM).1,(ba n M hM).2,?_,il ⟨⟨h0,?_⟩,l,hlt,rfl,?_⟩⟩
   ·intro q hq;obtain ⟨j,hj⟩:=hcof q hq;refine cM (M:=M) (il (m1 n M)) (D j) ?_;rintro y _ hy ⟨k,hk⟩;refine (d2 j y).2 ⟨k,d5 _ _ ?_,hk⟩;rw [← hk];exact lt_trans hy hj
   ·intro q hq;obtain ⟨j,hj⟩:=hcof q hq;constructor
    ·exact ⟨d j,hdl j,hj,(d3 j).1,(f1 n M _ (d3 j).1).2 (ir ⟨j,rfl⟩)⟩
    ·obtain ⟨k,k1,k2,k3,k4⟩:=d6 j n;refine ⟨k,lt_trans k3 (hdl _),ltl hj k2,k1,?_⟩;unfold oo;rw [f3 n M (fun x=>x∈D (j+1)) (k+1) ?_]
     ·exact k4
     ·intro c hc;have hc1:c<d (j+1):=lel hc (aM (d3 (j+1)).1 k3);constructor
      ·rintro ⟨i,hi⟩;refine (d2 _ _).2 ⟨i,d5 _ _ ?_,hi⟩;rw [← hi];exact hc1
      ·intro h;obtain ⟨i,_,hi⟩:=(d2 _ _).1 h;exact ⟨i,hi⟩
   ·unfold oo;rw [f2 n M l hML hLl hlt,sd];exact hs
  have hs:¬(x l n=true↔¬R n (fun _=>False) (t+1)=true):=
   fun h=>hno (hyes h)
  by_cases h1:x l n=true
  ·by_cases h2:R n (fun _=>False) (t+1)=true
   ·exact ⟨fun _=>h2,fun _=>h1⟩
   ·exact absurd ⟨fun _=>h2,fun _=>h1⟩ hs
  ·by_cases h2:R n (fun _=>False) (t+1)=true
   ·exact absurd ⟨fun h=>absurd h h1,fun h=>absurd h2 h⟩ hs
   ·exact ⟨fun h=>absurd h h1,fun h=>absurd h h2⟩
 obtain ⟨μ,hμ⟩:∃ μ,μ<t:=by
  obtain ⟨a,ha⟩:=aT 1;exact ⟨a,by rw [ht]; exact ha⟩
 obtain ⟨l₁,a1,a2,a3⟩:=la μ hμ;obtain ⟨l₂,b1,b2,b3⟩:=la l₁ a1;have h:x l₁=x l₂:=by
  funext n;have h1:=(a3 n).trans (b3 n).symm
  cases h2:x l₁ n <;> cases h3:x l₂ n
  ·rfl
  ·exact absurd (h1.2 h3) (by rw [h2]; decide)
  ·exact absurd (h1.1 h2) (by rw [h3]; decide)
  ·rfl
 rw [ht] at a1 b1;rw [hx l₁ a1 l₂ b1 h] at b2;exact lt_irrefl _ b2
theorem dR {t:Od} (h:Lm t):Lm (t+t):=dP h h
theorem eJ {P:Od→Prop} {α:Od} (h:Gd P α):Lm α:=by
 obtain ⟨t,_,h2,_,_,h5|h5⟩:=h
 ·intro q hq;obtain ⟨⟨l,k1,k2,_⟩,_⟩:=h5.1.2 q hq;exact ⟨l,k1,k2⟩
 ·rw [h5.1];exact dR h2.1
theorem cW {P Q:Od→Prop} {α t p:Od} (hα:Lm α) (hp:p≤α)
  (h:∀ b,b<α→P b→Q b) (hu:uu P t p):uu Q t p:=by
 refine ⟨hu.1,fun q hq=>?_⟩;obtain ⟨⟨l,k1,k2,k3,k4⟩,m,n1,n2,n3,n4⟩:=hu.2 q hq;exact ⟨⟨l,k1,k2,k3,h l (ltl k1 hp) k4⟩,
  m,n1,n2,n3,h _ (aM hα (ltl n1 hp)) n4⟩
theorem cE {P Q:Od→Prop} {α:Od}
  (h:∀ b,b<α→(P b↔Q b)) (hP:Gd P α):Gd Q α:=by
 have hα:=eJ hP;have h1:∀ b,b<α→P b→Q b:=fun b hb=>(h b hb).1;have h2:∀ b,b<α→Q b→P b:=fun b hb=>(h b hb).2;obtain ⟨t,k1,k2,k3,k4,k5⟩:=hP;refine ⟨t,k1,⟨k2.1,h1 t k1 k2.2⟩,fun u hu hu'=>k3 u hu ⟨hu'.1,h2 u (lt_trans hu k1) hu'.2⟩,
  fun q hq hq'=>k4 q hq (cW hα (le_of_lt hq) h2 hq'),?_⟩
 rcases k5 with ⟨n1,l,n2,n3,n4⟩|⟨n1,l,n2,n3,n4,n5⟩
 ·refine il ⟨cW hα (le_refl α) h1 n1,l,n2,n3,?_⟩;rw [← h _ (aM hα (aM hα (lt_trans n2 k1))),← h _ (aM hα k1)];exact n4
 ·exact ir ⟨n1,l,n2,n3,⟨n4.1,h1 l n2 n4.2⟩,fun m hm hlm hm'=>
   n5 m hm hlm ⟨hm'.1,h2 _ (aM hα hm) hm'.2⟩⟩
theorem dY {κ:Od} (s:Od→Bool) {α:Od} (h:α<κ) :
  restr (fun x:Set.Iio κ=>s x.1) α= gr s α:=by
 refine Set.ext fun p=>⟨?_,?_⟩
 ·rintro ⟨b,hb,hp⟩;exact ⟨b.1,hb,hp⟩
 ·rintro ⟨b,hb,hp⟩;exact ⟨⟨b,lt_trans hb h⟩,hb,hp⟩
def sat (A:Sz) (ψ:lang.Sentence):Prop:=
 letI:=str A (Ls A (W2))
 (Ls A (W2)) ⊨ ψ
theorem cF (ψ:lang.BoundedFormula Empty 0)
  (hψ:∀ (A X:Sz) (v:Fin 0→X),
   (letI:=str A X
   ψ.Realize (fun e=>e.elim:Empty→X) v)↔q7 A X)
  (s:Od→Bool) :
  (fun x:Set.Iio (W2)=>s x.1)∈payoff ψ (W2) ↔
   ∃ α,α<W2∧Gd (oo s) α:=by
 have key:∀ α,α<W2 →
   (sat (restr (fun x:Set.Iio (W2)=>s x.1) α) ψ↔Gd (oo s) α):=by
  intro α hα;rw [dY s hα];refine (dU _ _ ψ).trans ((hψ _ _ _).trans ((eV hα).trans ⟨?_,?_⟩))
  ·exact cE fun b hb=>⟨fun h=>h.2,fun h=>⟨hb,h⟩⟩
  ·exact cE fun b hb=>⟨fun h=>⟨hb,h⟩,fun h=>h.2⟩
 exact exists_congr fun α=>and_congr_right fun h=>key α h
theorem main_proof:∃ φ:lang.Sentence,¬Determined (payoff φ (W2)):=by
 classical
 obtain ⟨ψ,hψ⟩:=eU;refine ⟨ψ,?_⟩;rintro (⟨σ,hσ⟩|⟨τ,hτ⟩)
 ·obtain ⟨s,hs,hs'⟩:=dX
   (fun b h=>if hb:b<W2 then σ ⟨b,hb⟩ h else false)
  have h1:=hσ (fun x=>s x.1) (by
   intro b hb;have e:(if hb:b.1<W2 then σ ⟨b.1,hb⟩ (fun x=>s x.1) else false) =
     σ b (history (fun x:Set.Iio (W2)=>s x.1) b):=
    (dif_pos (Set.mem_Iio.1 b.2)).trans rfl
   exact (hs b.1 hb).trans e)
  obtain ⟨α,_,h2⟩:=(cF ψ hψ s).1 h1;exact hs' α h2
 ·obtain ⟨s,hs,hs'⟩:=dQ
   (fun b h=>if hb:b<W2 then τ ⟨b,hb⟩ h else false)
  have h1:=hτ (fun x=>s x.1) (by
   intro b hb;have e:(if hb:b.1<W2 then τ ⟨b.1,hb⟩ (fun x=>s x.1) else false) =
     τ b (history (fun x:Set.Iio (W2)=>s x.1) b):=
    (dif_pos (Set.mem_Iio.1 b.2)).trans rfl
   exact (hs b.1 hb).trans e)
  exact h1 ((cF ψ hψ s).2 hs')
end OMA.mo_446483_proof
theorem OMA.solution : type_of% @OMA.S_mo_446483.main := @OMA.mo_446483_proof.main_proof
