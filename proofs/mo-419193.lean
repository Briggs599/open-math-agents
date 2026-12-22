import OMAStatements.S_mo_419193
import Mathlib

namespace OMA.Kan
open OMA.S_mo_419193
open OMA.S_mo_419193 renaming SemisimplicialChHom→Bu,SimplicialChHom→Bv,SemisimplicialCh→Bw,SimplicialCh→Bx,BicomplexHom→Bz,BicomplexData→C0,IsLeftKanExtension→C1,normIncl→C2,TotObj→C3,totMap→C4,InFilt→C5,totDiff→C6,altSign→C7,totDiffAll→C8,unnormMap→C9,unnormBicomplex→Ca,normBicomplex→Cb,unnormDh→Cc,SpecRel→Cd,IsInducedSpecMap→Ce
open Quot renaming sound→Cf,mk→Cg
open Fin renaming ext→Ch
open Function renaming Bijective→Ci
open AddMonoidHom renaming mk'→Cj,id→Ck
open Subtype renaming ext→Cl
open Finset renaming sum_congr→Cm,sum_add_distrib→Cn
theorem Co{α β}{a b:α}(f:α→β)(h:a=b):f a=f b:=congrArg f h
section
variable (X:Bw)
inductive Tm:Nat→Nat→Type
 | of {p q}:X.obj p q→Tm p q
 | zero (p q):Tm p q
 | add {p q}:Tm p q→Tm p q→Tm p q
 | neg {p q}:Tm p q→Tm p q
 | dv {p q}:Tm p (q+1)→Tm p q
 | d {p q}:Fin (p+2)→Tm (p+1) q→Tm p q
 | s {p q}:Fin (p+1)→Tm p q→Tm (p+1) q
inductive Rl:∀{p q},Tm X p q→Tm X p q→Prop
 | u {p q}{a a':Tm X p q} (b):Rl a a'→Rl (.add a b) (.add a' b)
 | v {p q}(a:Tm X p q) {b b'}:Rl b b'→Rl (.add a b) (.add a b')
 | neg {p q}{a a':Tm X p q}:Rl a a'→Rl (.neg a) (.neg a')
 | dv {p q}{a a':Tm X p (q+1)}:Rl a a'→Rl (.dv a) (.dv a')
 | d {p q} (i){a a':Tm X (p+1) q}:Rl a a'→Rl (.d i a) (.d i a')
 | s {p q} (j){a a':Tm X p q}:Rl a a'→Rl (.s j a) (.s j a')
 | a {p q}(a b c:Tm X p q):Rl (.add (.add a b) c) (.add a (.add b c))
 | c {p q}(a b:Tm X p q):Rl (.add a b) (.add b a)
 | z {p q}(a:Tm X p q):Rl (.add (.zero p q) a) a
 | n {p q}(a:Tm X p q):Rl (.add (.neg a) a) (.zero p q)
 | o {p q}(x y:X.obj p q):Rl (.of (x+y)) (.add (.of x) (.of y))
 | e {p q} (x):Rl (.of (X.dv p q x)) (.dv (.of x))
 | f {p q} (i x):Rl (.of (X.d p q i x)) (.d i (.of x))
 | g {p q}(a b:Tm X p (q+1)):Rl (.dv (.add a b)) (.add (.dv a) (.dv b))
 | h {p q} (i)(a b:Tm X (p+1) q):Rl (.d i (.add a b)) (.add (.d i a) (.d i b))
 | i {p q} (j)(a b:Tm X p q):Rl (.s j (.add a b)) (.add (.s j a) (.s j b))
 | j {p q}(a:Tm X p (q+2)):Rl (.dv (.dv a)) (.zero p q)
 | k {p q} (i)(a:Tm X (p+1) (q+1)):Rl (.d i (.dv a)) (.dv (.d i a))
 | l {p q}(i:Fin (p+2))(j:Fin (p+3))(h:i.1<j.1)(a:Tm X (p+2) q):
  Rl (.d i (.d j a)) (.d ⟨j.1-1,by omega⟩ (.d ⟨i.1,by omega⟩ a))
 | m {p q} (j)(a:Tm X p (q+1)):Rl (.s j (.dv a)) (.dv (.s j a))
 | ss {p q}(i j:Fin (p+1))(h:i.1≤j.1)(a:Tm X p q):
  Rl (.s ⟨i.1,by omega⟩ (.s j a)) (.s ⟨j.1+1,by omega⟩ (.s i a))
 | p {p q}(i:Fin (p+3))(j:Fin (p+2))(h:i.1<j.1)(a:Tm X (p+1) q):
  Rl (.d i (.s j a)) (.s ⟨j.1-1,by omega⟩ (.d ⟨i.1,by omega⟩ a))
 | q {p q}(j:Fin (p+1))(a:Tm X p q):Rl (.d ⟨j.1,by omega⟩ (.s j a)) a
 | r {p q}(j:Fin (p+1))(a:Tm X p q):Rl (.d ⟨j.1+1,by omega⟩ (.s j a)) a
 | t {p q}(i:Fin (p+3))(j:Fin (p+2))(h:j.1+1 < i.1)(a:Tm X (p+1) q):
  Rl (.d i (.s j a)) (.s ⟨j.1,by omega⟩ (.d ⟨i.1-1,by omega⟩ a))
def Ob(p q:Nat):Type:=Quot (@Rl X p q)
instance (p q):Zero (Ob X p q):=⟨Cg _ (.zero p q)⟩
instance (p q):Neg (Ob X p q):=⟨Quot.map .neg fun _ _ h=>.neg h⟩
instance (p q):Add (Ob X p q):=
 ⟨Quot.map₂ .add (fun a _ _ h=>.v a h) (fun _ _ b h=>.u b h)⟩
instance (p q:Nat):AddCommGroup (Ob X p q) where
 add_assoc:=by rintro⟨a⟩ ⟨b⟩ ⟨c⟩;exact Cf (.a a b c)
 zero_add:=by rintro⟨a⟩;exact Cf (.z a)
 add_zero:=by rintro⟨a⟩;exact(Cf (.c a (.zero p q))).trans (Cf (.z a))
 neg_add_cancel:=by rintro⟨a⟩;exact Cf (.n a)
 add_comm:=by rintro⟨a⟩ ⟨b⟩;exact Cf (.c a b)
 nsmul:=nsmulRec
 zsmul:=zsmulRec
def A0:Bx where
 obj:=Ob X
 inst _ _:=inferInstance
 dv _ _:=Cj (Quot.map .dv fun _ _ h=>.dv h) (by
  rintro⟨a⟩⟨b⟩;exact Cf (.g a b))
 dv_sq:=by rintro p q ⟨a⟩;exact Cf (.j a)
 d _ _ i:=Cj (Quot.map (.d i) fun _ _ h=>.d i h) (by
  rintro⟨a⟩⟨b⟩;exact Cf (.h i a b))
 d_dv:=by rintro p q i ⟨a⟩;exact Cf (.k i a)
 d_d:=by rintro p q i j h ⟨a⟩;exact Cf (.l i j h a)
 s _ _ j:=Cj (Quot.map (.s j) fun _ _ h=>.s j h) (by
  rintro⟨a⟩⟨b⟩;exact Cf (.i j a b))
 s_dv:=by rintro p q j ⟨a⟩;exact Cf (.m j a)
 s_s:=by rintro p q i j h ⟨a⟩;exact Cf (.ss i j h a)
 d_s_lt:=by rintro p q i j h ⟨a⟩;exact Cf (.p i j h a)
 d_s_eq:=by rintro p q j ⟨a⟩;exact Cf (.q j a)
 d_s_succ:=by rintro p q j ⟨a⟩;exact Cf (.r j a)
 d_s_gt:=by rintro p q i j h ⟨a⟩;exact Cf (.t i j h a)
def A1:Bu X (A0 X).1 where
 toFun _ _:=Cj (fun x=>Cg _ (.of x)) fun x y=>Cf (.o x y)
 comm_dv _ _ x:=Cf (.e x)
 comm_d _ _ i x:=Cf (.f i x)
variable {X}{Z:Bx}(g:Bu X Z.1)
def A2:∀{p q},Tm X p q→Z.obj p q
 | _,_,.of x=>g.toFun _ _ x
 | _,_,.zero _ _=>0
 | _,_,.add a b=>A2 a+A2 b
 | _,_,.neg a=>-A2 a
 | _,_,.dv a=>Z.dv _ _ (A2 a)
 | _,_,.d i a=>Z.d _ _ i (A2 a)
 | _,_,.s j a=>Z.s _ _ j (A2 a)
lemma A3{p q}{a b:Tm X p q}(h:Rl X a b):A2 g a=A2 g b:=by
 induction h with
 | u b _ ih=>exact Co (·+A2 g b) ih
 | v a _ ih=>exact Co (A2 g a+·) ih
 | neg _ ih=>exact Co (- ·) ih
 | dv _ ih=>exact Co (Z.dv _ _) ih
 | d i _ ih=>exact Co (Z.d _ _ i) ih
 | s j _ ih=>exact Co (Z.s _ _ j) ih
 | _=>first
  | exact add_assoc _ _ _
  | exact add_comm _ _
  | exact zero_add _
  | exact neg_add_cancel _
  | exact map_add _ _ _
  | exact g.comm_dv _ _ _
  | exact g.comm_d _ _ _ _
  | exact Z.dv_sq _ _ _
  | exact Z.d_dv _ _ _ _
  | exact Z.d_d _ _ _ _ ‹_› _
  | exact Z.s_dv _ _ _ _
  | exact Z.s_s _ _ _ _ ‹_› _
  | exact Z.d_s_lt _ _ _ _ ‹_› _
  | exact Z.d_s_eq _ _ _ _
  | exact Z.d_s_succ _ _ _ _
  | exact Z.d_s_gt _ _ _ _ ‹_› _
def A4:Bv (A0 X) Z where
 toFun _ _:=Cj (Quot.lift (A2 g) fun _ _ h=>A3 g h) (by
  rintro⟨a⟩⟨b⟩;rfl)
 comm_dv:=by rintro p q ⟨a⟩;rfl
 comm_d:=by rintro p q i ⟨a⟩;rfl
 comm_s:=by rintro p q j ⟨a⟩;rfl
lemma A5(f:Bv (A0 X) Z)
 (h:∀p q x,f.toFun p q ((A1 X).toFun p q x)=g.toFun p q x):
 ∀{p q}(t:Tm X p q),f.toFun p q (Cg _ t)=A2 g t:=by
 intro p q t
 induction t with
 | of x=>exact h _ _ x
 | zero p q=>exact map_zero (f.toFun p q)
 | add a b u v=>
  exact((f.toFun _ _).map_add _ _).trans
   (congrArg₂ (HAdd.hAdd (α:=Z.obj _ _)) u v)
 | neg a ih=>
  exact((f.toFun _ _).map_neg _).trans (Co (Neg.neg (α:=Z.obj _ _)) ih)
 | dv a ih=>exact(f.comm_dv _ _ (Cg _ a:Ob X _ _)).trans (Co _ ih)
 | d i a ih=>exact(f.comm_d _ _ i (Cg _ a:Ob X _ _)).trans (Co _ ih)
 | s j a ih=>exact(f.comm_s _ _ j (Cg _ a:Ob X _ _)).trans (Co _ ih)
end
lemma A6(X:Bw):C1 X (A0 X) (A1 X):=fun _ g=>
 ⟨A4 g,fun _ _ _=>rfl,fun f' h p q y=>by
  obtain⟨t⟩:=y
  exact A5 g f' h t⟩
lemma A7{X:Bw}{Y:Bx}
 {o:Bu X Y.1}(hY:C1 X Y o)
 (S:∀p q,Y.obj p q→Prop)(h1:∀p q x,S p q (o.toFun p q x))(h2:∀p q,S p q 0)
 (h3:∀p q a b,S p q a→S p q b→S p q (a+b))(h4:∀p q a,S p q a→S p q (-a))
 (h5:∀p q a,S p (q+1) a→S p q (Y.dv p q a))
 (h6:∀p q i a,S (p+1) q a→S p q (Y.d p q i a))
 (h7:∀p q j a,S p q a→S (p+1) q (Y.s p q j a)) (p q)(y:Y.obj p q):S p q y:=by
 obtain⟨u,hu,-⟩:=hY (A0 X) (A1 X)
 obtain⟨w,-,hw⟩:=hY Y o
 let L:=A4 o
 let c:Bv Y Y:=⟨⟨fun p q=>(L.toFun p q).comp (u.toFun p q),fun p q x=>
  (Co (L.toFun p q) (u.comm_dv p q x)).trans (L.comm_dv p q _),fun p q i x=>
  (Co (L.toFun p q) (u.comm_d p q i x)).trans (L.comm_d p q i _)⟩,fun p q j x=>
  (Co (L.toFun (p+1) q) (u.comm_s p q j x)).trans (L.comm_s p q j _)⟩
 let e:Bv Y Y:=⟨⟨fun _ _=>Ck _,fun _ _ _=>rfl,
  fun _ _ _ _=>rfl⟩,fun _ _ _ _=>rfl⟩
 have hc:∀p q y,c.toFun p q y=e.toFun p q y:=fun p q y=>
  (hw c (fun p q x=>Co (L.toFun p q) (hu p q x)) p q y).trans
   (hw e (fun _ _ _=>rfl) p q y).symm
 have key:∀{p q} (t:Tm X p q),S p q (A2 o t):=by
  intro p q t
  induction t with
  | of x=>exact h1 _ _ x
  | zero p q=>exact h2 p q
  | add a b u v=>exact h3 _ _ _ _ u v
  | neg a ih=>exact h4 _ _ _ ih
  | dv a ih=>exact h5 _ _ _ ih
  | d i a ih=>exact h6 _ _ i _ ih
  | s j a ih=>exact h7 _ _ j _ ih
 have h8:L.toFun p q (u.toFun p q y)=y:=hc p q y
 rw[←h8]
 generalize u.toFun p q y=z
 obtain⟨t⟩:=z
 exact key t
section
variable {B B' A:C0}
def co{n:Nat}(x:C3 B n)(i q:Nat)(h:i+q=n):B.obj i q:=
 cast (Co (B.obj i) (show n-i=q by omega)) (x ⟨i,by omega⟩)
lemma A8{n:Nat}{x y:C3 B n}(h:∀i q hi,co x i q hi=co y i q hi):x=y:=
 funext fun i=>h i.1 (n-i.1) (by omega)
def A9{n:Nat}(F:∀i q,i+q=n→B.obj i q):C3 B n:=
 fun i=>F i.1 (n-i.1) (by omega)
lemma Aa{n:Nat}(F:∀i q,i+q=n→B.obj i q) (i q h):
 co (A9 F) i q h=F i q h:=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Ab{n:Nat}(x y:C3 B n) (i q h):co (x+y) i q h=co x i q h+co y i q h:=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Ac{n:Nat}(x y:C3 B n) (i q h):co (x-y) i q h=co x i q h-co y i q h:=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Ad{n:Nat} (i q h):co (0:C3 B n) i q h=0:=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Ae{n:Nat}(x:C3 B (n+1)) (i q h):co (C6 B n x) i q h =
 B.dh i q (co x (i+1) q (by omega))+C7 i•B.dv i q (co x i (q+1) (by omega)):=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Af(f:Bz B B'){n:Nat}(x:C3 B n) (i q h):
 co (C4 f n x) i q h=f.toFun i q (co x i q h):=by
 obtain rfl:q=n-i:=by omega
 rfl
lemma Ag{n:Nat}{k:Int}{x:C3 B n}:
 C5 B n k x↔∀(i q:Nat)(h:i+q=n),k<(i:Int)→ co x i q h=0:=by
 constructor
 · intro hx i q h hk
   obtain rfl:q=n-i:=by omega
   exact hx ⟨i,by omega⟩ hk
 · exact fun hx i hk=>hx i.1 (n-i.1) (by omega) hk
def dT(B:C0)(n:Nat):C3 B (n+1)→+ C3 B n:=
 Cj (C6 B n) fun x y=>A8 fun i q h=>by
  simp only[Ae,Ab,map_add,smul_add]
  abel
def mT(f:Bz B B')(n:Nat):C3 B n→+ C3 B' n:=
 Cj (C4 f n) fun x y=>A8 fun i q h=>by
  simp only[Af,Ab,map_add]
lemma Ah(f:Bz B B')(n:Nat)(x:C3 B (n+1)):
 C6 B' n (C4 f (n+1) x)=C4 f n (C6 B n x):=A8 fun i q h=>by
 simp only[Ae,Af,map_add,map_zsmul,f.comm_dh,f.comm_dv]
lemma Ai(f:Bz B B'):∀(n:Nat)(x:C3 B n),
 C8 B' n (C4 f n x)=C4 f (n-1) (C8 B n x)
 | 0,_=>(map_zero (mT f 0)).symm
 | n+1,x=>Ah f n x
lemma Aj(f:Bz B B'){n:Nat}{k:Int}{x:C3 B n}
 (h:C5 B n k x):C5 B' n k (C4 f n x):=
 Ag.2 fun i q hi hk=>by rw[Af,Ag.1 h i q hi hk,map_zero]
lemma Ak{n:Nat}{k:Int}{x y:C3 B n}(h:C5 B n k x)
 (h':C5 B n k y):C5 B n k (x+y):=
 Ag.2 fun i q hi hk=>by
  rw[Ab,Ag.1 h i q hi hk,Ag.1 h' i q hi hk,add_zero]
lemma Al{n:Nat}{k:Int}{x:C3 B n}(h:C5 B n k x):
 C5 B n k (-x):=fun i hk=>(Co (- ·) (h i hk)).trans neg_zero
lemma Am(B:C0)(r p q:Nat):Equivalence (Cd B r p q) where
 refl x:=⟨0,0,fun _ _=>rfl,fun _ _=>rfl,by
  rw[sub_self];exact((Co (0+·) (map_zero (dT B _))).trans (add_zero 0)).symm⟩
 symm:=by
  rintro x y ⟨z,w,hz,hw,e⟩
  refine⟨-z,-w,Al hz,Al hw,?_⟩
  rw[←neg_sub,e,neg_add]
  exact Co (-z+·) (map_neg (dT B _) w).symm
 trans:=by
  rintro x y t ⟨z,w,hz,hw,e⟩⟨z',w',hz',hw',e'⟩
  refine⟨z+z',w+w',Ak hz hz',Ak hw hw',?_⟩
  rw[←sub_add_sub_cancel,e,e',show C6 B _ (w+w')=_ from map_add (dT B _) w w']
  exact add_add_add_comm _ _ _ _
lemma An{r p q:Nat}{x y:SpecZ B r p q}:
 Cg (Cd B r p q) x=Cg _ y↔Cd B r p q x y:=
 ⟨fun h=>(Am B r p q).eqvGen_iff.1 (Quot.eqvGen_exact h),Cf⟩
def zm(f:Bz B B')(r p q:Nat)(x:SpecZ B r p q):SpecZ B' r p q:=
 ⟨C4 f _ x.1,Aj f x.2.1,x.2.2.imp id fun h=>by
  rw[Ai];exact Aj f h⟩
def Em(f:Bz B B')(r p q:Nat):SpecE B r p q→SpecE B' r p q:=
 Quot.map (zm f r p q) fun x y ⟨z,w,hz,hw,e⟩=>⟨C4 f _ z,C4 f _ w,Aj f hz,
  Aj f hw,by
   rw[Ah]
   exact((map_sub (mT f _) x.1 y.1).symm.trans (Co _ e)).trans (map_add (mT f _) _ _)⟩
lemma Ao(f:Bz B B')(r p q:Nat):Ce f r p q (Em f r p q):=
 fun x=>⟨zm f r p q x,rfl,rfl⟩
lemma Ap{G H:Type} [AddGroup G] [AddGroup H](f:G→+ H){x:G}(h:x=0):f x=0:=by
 rw[h,map_zero]
def Aq(P:Bz B B)(h:∀p q,B.obj p q→+ B.obj (p+1) q):Prop:=
 (∀q x,P.toFun 0 q x-x=B.dh 0 q (h 0 q x)) ∧
 (∀p q x,P.toFun (p+1) q x-x=B.dh (p+1) q (h (p+1) q x)+h p q (B.dh p q x)) ∧
 ∀p q x,h p q (B.dv p q x)=B.dv (p+1) q (h p (q+1) x)
def up(h:∀p q,B.obj p q→+ B.obj (p+1) q){n:Nat}(y:∀i q,i+1+q=n→B.obj i q):
 ∀i q,i+q=n→B.obj i q
 | 0,_,_=>0
 | i+1,q,e=>h i q (y i q e)
lemma Ar(i:Nat):C7 (i+1)=-C7 i:=by
 unfold C7;split_ifs<;>first | rfl | omega
lemma As{P:Bz B B}{h:∀p q,B.obj p q→+ B.obj (p+1) q}(H:Aq P h)
 {r:Nat}(hr:2 ≤ r){n:Nat}(p:Int)(x:C3 B n)(h1:C5 B n p x)
 (h2:n=0∨C5 B (n-1) (p-r) (C8 B n x)):∃z w,C5 B n (p-1) z ∧
  C5 B (n+1) (p+r-1) w∧C4 P n x-x=z+C6 B n w:=by
 refine⟨A9 (up h fun i j e=>co (C8 B _ x) i j (by omega)),
  A9 (up h fun i j e=>co x i j (by omega)),Ag.2 ?_,Ag.2 ?_,A8 ?_⟩
 · rintro(_ | i) j e hk<;>rw[Aa]
   · rfl
   · rcases h2 with h2 | h2
     · omega
     · exact Ap _ (Ag.1 h2 i j (by omega) (by push_cast at hk;omega))
 · rintro(_ | i) j e hk<;>rw[Aa]
   · rfl
   · exact Ap _ (Ag.1 h1 i j (by omega) (by push_cast at hk;omega))
 · intro i j e
   rw[Ac,Af,Ab,Ae,Aa,Aa,Aa]
   cases i with
   | zero=>
    show _=0+(B.dh 0 j (h 0 j _)+C7 0•B.dv 0 j 0)
    rw[H.1,map_zero,smul_zero,add_zero]
    exact(zero_add _).symm
   | succ i=>
    obtain⟨n,rfl⟩:∃m,n=m+1:=⟨n-1,by omega⟩
    show _=h i j (co (C6 B n x) i j _) +
     (B.dh (i+1) j (h (i+1) j _)+C7 (i+1)•B.dv (i+1) j (h i (j+1) _))
    rw[H.2.1,Ae,map_add,map_zsmul,H.2.2,Ar,neg_smul]
    abel
lemma At{P:Bz B B}{h:∀p q,B.obj p q→+ B.obj (p+1) q}(H:Aq P h)
 {r:Nat}(hr:2 ≤ r)(p q:Nat):∀x,Em P r p q x=x:=by
 rintro⟨x⟩
 exact Cf (As H hr p x.1 x.2.1 x.2.2)
lemma dr{P:Bz B B}{h:∀p q,B.obj p q→+ B.obj (p+1) q}(H:Aq P h)
 (f:Bz A B)(N:Nat)
 (h1:∀p q,p+q≤N→∀a,f.toFun p q a=0→ a=0)
 (h2:∀p q,p+q≤N→∀b,∃a,f.toFun p q a=P.toFun p q b)
 (h3:∀p q,p+q≤N→∀a,P.toFun p q (f.toFun p q a)=f.toFun p q a)
 {r:Nat}(hr:2 ≤ r)(p q:Nat)(hN:p+q+1≤N):Ci (Em f r p q):=by
 have lift:∀n,n≤N→∀y:C3 B n,∃x:C3 A n,C4 f n x=C4 P n y:=by
  intro n hn y
  choose F hF using fun i q (e:i+q=n)=>h2 i q (by omega) (co y i q e)
  exact⟨A9 F,A8 fun i q e=>by rw[Af,Af,Aa,hF]⟩
 have inj:∀n,n≤N→∀x:C3 A n,∀k:Int,C5 B n k (C4 f n x)→
  C5 A n k x:=fun n hn x k hx=>Ag.2 fun i q e hk=>
  h1 i q (by omega) _ (by rw[←Af f x i q e];exact Ag.1 hx i q e hk)
 constructor
 · rintro⟨x⟩⟨y⟩ hxy
   obtain⟨z,w,hz,hw,e⟩:=An.1 hxy
   obtain⟨Z,hZ⟩:=lift _ (by omega) z
   obtain⟨V,hV⟩:=lift _ hN w
   refine Cf ⟨Z,V,inj _ (by omega) _ _ (hZ▸Aj P hz),
    inj _ hN _ _ (hV▸Aj P hw),sub_eq_zero.1 (A8 fun i j hi=>?_)⟩
   rw[Ad]
   refine h1 i j (by omega) _ ?_
   rw[←Af f _ i j hi]
   have e1:C4 f _ (x.1-y.1-(Z+C6 A _ V)) =
    C4 f _ (x.1-y.1)-(C4 f _ Z+C6 B _ (C4 f _ V)):=by
    rw[Ah]
    exact(map_sub (mT f _) _ _).trans (Co _ (map_add (mT f _) _ _))
   have e2:C4 f _ (x.1-y.1)=z+C6 B _ w:=(map_sub (mT f _) _ _).trans e
   have e3:C4 P _ (C4 f _ (x.1-y.1))=C4 f _ (x.1-y.1):=
    A8 fun i j hi=>by rw[Af,Af,h3 i j (by omega)]
   have e4:C4 P _ (z+C6 B _ w)=C4 P _ z+C4 P _ (C6 B _ w):=
    map_add (mT P _) _ _
   rw[e1,hZ,hV,Ah,←e4,←e2,e3,sub_self,Ad]
 · rintro⟨y⟩
   obtain⟨x,hx⟩:=lift _ (by omega) y.1
   have a:=inj _ (by omega) _ _ (hx▸Aj P y.2.1)
   have b:=y.2.2.imp id fun hy=>inj _ (by omega) (C8 A _ x) _ (by
    rw[←Ai,hx,Ai]
    exact Aj P hy)
   refine⟨Cg _ ⟨x,a,b⟩,?_⟩
   · have:zm f r p q ⟨x,a,b⟩=zm P r p q y:=Cl hx
     exact(Co (Cg _) this).trans 
      (Cf (As H hr p y.1 y.2.1 y.2.2))
end
lemma Au{A:Type} [AddCommGroup A](n:Nat)(a:A):
 C7 n•a+C7 (n+1)•a=0:=by
 rw[Ar,neg_smul,add_neg_cancel]
lemma Av{A:Type} [AddCommGroup A](n:Nat)(a:A):
 C7 n•C7 n•a=a:=by
 unfold C7;split_ifs<;>simp
lemma Aw(X:Bw)(p q:Nat)(x:X.obj (p+2) q):
 Cc X p q (Cc X (p+1) q x)=0:=by
 show ∑i:Fin (p+2),C7 i.1•X.d p q i (∑j:Fin (p+3),
  C7 j.1•X.d (p+1) q j x)=0
 simp only[map_sum,map_zsmul,Finset.smul_sum]
 rw[←Finset.sum_product']
 refine Finset.sum_involution (fun a _=>if h:a.1.1 < a.2.1 then
  (⟨a.2.1-1,by omega⟩,⟨a.1.1,by omega⟩)else(⟨a.2.1,by omega⟩,⟨a.1.1+1,by omega⟩))
  ?_ ?_ (fun _ _=>Finset.mem_univ _) ?_
 · rintro⟨i,j⟩ _
   by_cases h:i.1<j.1
   · simp only[dif_pos h]
     rw[X.d_d p q i j h x,show C7 j.1=-C7 (j.1-1) by
      rw[←Ar];congr 1;omega,neg_smul,smul_neg,smul_comm,neg_add_cancel]
   · simp only[dif_neg h]
     rw[X.d_d p q ⟨j.1,by omega⟩ ⟨i.1+1,by omega⟩ (by grind) x]
     simp only[Nat.add_sub_cancel]
     rw[Ar,neg_smul,smul_neg,smul_comm,add_neg_cancel]
 · rintro⟨i,j⟩ _ _ e
   have e:=(Prod.ext_iff.1 e).2
   dsimp only at e
   split_ifs at e<;>(have e:=Co Fin.val e;dsimp only at e;omega)
 · rintro⟨i,j⟩ _
   by_cases h:i.1<j.1
   · have h':¬ j.1-1 < i.1:=by omega
     simp only[dif_pos h,dif_neg h']
     exact Prod.ext rfl (Ch (show j.1-1+1=j.1 by omega))
   · have h':j.1 < i.1+1:=by omega
     simp only[dif_neg h,dif_pos h']
     exact Prod.ext (Ch (show i.1+1-1=i.1 by omega)) rfl
lemma Ax(X:Bw):IsBicomplex (Ca X):=
 ⟨X.dv_sq,Aw X,fun p q x=>by
  show X.dv p q (∑i:Fin (p+2),_)=∑i:Fin (p+2),_
  rw[map_sum]
  exact Cm rfl fun i _=>by rw[map_zsmul];exact Co _ (X.d_dv _ _ _ _).symm⟩
section
variable (X:Bx)
abbrev CC:C0:=Ca X.1
def dd(p q:Nat):X.obj (p+1) q→+ X.obj p q:=Cc X.1 p q
lemma Ay(p q:Nat) (x):dd X p q (dd X (p+1) q x)=0:=Aw X.1 p q x
lemma Az(p q:Nat) (x):X.dv p q (dd X p (q+1) x)=dd X p q (X.dv (p+1) q x):=
 (Ax X.1).2.2 p q x
def hh(j p q:Nat):X.obj p q→+ X.obj (p+1) q:=
 if h:j<p+1 then C7 j•X.s p q ⟨j,h⟩else 0
def tf(j:Nat):∀p q,X.obj p q→+ X.obj p q
 | 0,q=>Ck _-(dd X 0 q).comp (hh X j 0 q)
 | p+1,q=>Ck _ -
  ((dd X (p+1) q).comp (hh X j (p+1) q)+(hh X j p q).comp (dd X p q))
lemma B0(j p q:Nat) (x):hh X j p q (X.dv p q x)=X.dv (p+1) q (hh X j p (q+1) x):=by
 unfold hh
 split_ifs with h
 · show C7 j•X.s p q ⟨j,h⟩ _=X.dv _ _ (C7 j•X.s p (q+1) ⟨j,h⟩ x)
   rw[map_zsmul,X.s_dv]
 · exact(map_zero _).symm
lemma B1(j p q:Nat)(x:X.obj p (q+1)):
 tf X j p q (X.dv p q x)=X.dv p q (tf X j p (q+1) x):=by
 cases p with
 | zero=>
  show X.dv 0 q x-dd X 0 q (hh X j 0 q (X.dv 0 q x)) =
   X.dv 0 q (x-dd X 0 (q+1) (hh X j 0 (q+1) x))
  rw[map_sub,B0,Az]
 | succ p=>
  show X.dv (p+1) q x-(dd X (p+1) q (hh X j (p+1) q (X.dv (p+1) q x)) +
   hh X j p q (dd X p q (X.dv (p+1) q x)))=X.dv (p+1) q (x -
   (dd X (p+1) (q+1) (hh X j (p+1) (q+1) x)+hh X j p (q+1) (dd X p (q+1) x)))
  rw[map_sub,map_add,B0,Az,←B0 X j p q (dd X p (q+1) x),Az]
lemma B2(j p q:Nat)(x:X.obj (p+1) q):
 tf X j p q (dd X p q x)=dd X p q (tf X j (p+1) q x):=by
 cases p with
 | zero=>
  show dd X 0 q x-dd X 0 q (hh X j 0 q (dd X 0 q x)) =
   dd X 0 q (x-(dd X 1 q (hh X j 1 q x)+hh X j 0 q (dd X 0 q x)))
  rw[map_sub,map_add,Ay]
  exact Co (dd X 0 q x-·) (zero_add _).symm
 | succ p=>
  show dd X (p+1) q x-(dd X (p+1) q (hh X j (p+1) q (dd X (p+1) q x)) +
   hh X j p q (dd X p q (dd X (p+1) q x)))=dd X (p+1) q (x -
   (dd X (p+2) q (hh X j (p+2) q x)+hh X j (p+1) q (dd X (p+1) q x)))
  rw[map_sub,map_add,Ay,Ay,map_zero,add_zero]
  exact Co (dd X (p+1) q x-·) (zero_add _).symm
def pf:Nat→∀p q,X.obj p q→+ X.obj p q
 | 0,_,_=>Ck _
 | n+1,p,q=>(tf X n p q).comp (pf n p q)
def PP(n:Nat):Bz (CC X) (CC X) where
 toFun:=pf X n
 comm_dv p q x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact(Co (tf X n p q) ih).trans (B1 X n p q _)
 comm_dh p q x:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact(Co (tf X n p q) ih).trans (B2 X n p q _)
lemma B3(n:Nat):∃h,Aq (PP X n) h:=by
 induction n with
 | zero=>
  refine⟨fun _ _=>0,fun q x=>?_,fun p q x=>?_,fun p q x=>(map_zero _).symm⟩
  · exact(sub_self x).trans (map_zero _).symm
  · exact(sub_self x).trans ((Co (·+_) (map_zero _)).trans (add_zero 0)).symm
 | succ n ih=>
  obtain⟨h,h0,h1,h2⟩:=ih
  let k:∀p q,X.obj p q→+ X.obj (p+1) q:=h
  have a:∀q (x:X.obj 0 q),pf X (n+1) 0 q x-x =
   dd X 0 q (k 0 q x-hh X n 0 q (pf X n 0 q x)):=by
   intro q x
   show pf X n 0 q x-dd X 0 q (hh X n 0 q (pf X n 0 q x))-x=_
   rw[map_sub,sub_right_comm];exact Co (·-_) (h0 q x)
  have b:∀p q (x:X.obj (p+1) q),pf X (n+1) (p+1) q x-x =
   dd X (p+1) q (k (p+1) q x-hh X n (p+1) q (pf X n (p+1) q x)) +
   (k p q (dd X p q x)-hh X n p q (pf X n p q (dd X p q x))):=by
   intro p q x
   show pf X n (p+1) q x-(dd X (p+1) q (hh X n (p+1) q (pf X n (p+1) q x)) +
    hh X n p q (dd X p q (pf X n (p+1) q x)))-x=_
   rw[map_sub,show pf X n p q (dd X p q x)=dd X p q (pf X n (p+1) q x)from
    (PP X n).comm_dh p q x,sub_right_comm,sub_add_sub_comm]
   exact Co (·-_) (h1 p q x)
  have c:∀p q (x:X.obj p (q+1)),k p q (X.dv p q x)-hh X n p q (pf X n p q (X.dv p q x)) =
   X.dv (p+1) q (k p (q+1) x-hh X n p (q+1) (pf X n p (q+1) x)):=by
   intro p q x
   rw[map_sub,show pf X n p q (X.dv p q x)=X.dv p q (pf X n p (q+1) x)from
    (PP X n).comm_dv p q x,B0]
   exact Co (·-_) (h2 p q x)
  exact⟨fun p q=>k p q-(hh X n p q).comp (pf X n p q),a,b,c⟩
def B4(j:Nat):∀p q,X.obj p q→Prop
 | 0,_,_=>True
 | p+1,q,x=>∀i:Fin (p+2),i.1<j→ i.1≤p→X.d p q i x=0
variable {X}
lemma B5{A:Type} [AddCommGroup A]{p q:Nat}(c:X.obj p q→+ A)(j:Fin (p+1)) (z)
 (h:∀i:Fin (p+2),i.1≠j.1→ i.1≠j.1+1→ c (X.d p q i (X.s p q j z))=0):
 c (dd X p q (X.s p q j z))=0:=by
 show c (∑i:Fin (p+2),C7 i.1•X.d p q i _)=0
 rw[map_sum,Fintype.sum_eq_add (⟨j.1,by omega⟩:Fin (p+2)) ⟨j.1+1,by omega⟩
  (by simp[Fin.ext_iff]) fun i hi=>by
   rw[map_zsmul,h i (fun e=>hi.1 (Ch e)) (fun e=>hi.2 (Ch e)),smul_zero]]
 rw[X.d_s_eq,X.d_s_succ,map_zsmul,map_zsmul,Au]
lemma B6{j p q:Nat}(hj:j<p+1){x:X.obj (p+1) q}(hx:B4 X j (p+1) q x):
 tf X j (p+1) q x=x-X.s p q ⟨j,hj⟩ (X.d p q ⟨j,by omega⟩ x):=by
 show x-(dd X (p+1) q (hh X j (p+1) q x)+hh X j p q (dd X p q x))=_
 refine Co (x-·) ?_
 unfold hh
 rw[dif_pos (by omega),dif_pos hj]
 show dd X (p+1) q (C7 j•X.s (p+1) q _ x)+C7 j•X.s p q _ _=_
 rw[map_zsmul,←smul_add]
 refine Eq.trans (Co _ ?_) (Av j _)
 show(∑i:Fin (p+3),C7 i.1•X.d (p+1) q i _) +
  X.s p q _ (∑i:Fin (p+2),C7 i.1•X.d p q i x)=_
 rw[map_sum,Fin.sum_univ_succAbove _ (⟨j+1,by omega⟩:Fin (p+3)),add_assoc,
  ←Cn,Finset.sum_eq_single (⟨j,by omega⟩:Fin (p+2))]
 · have e:(⟨j+1,by omega⟩:Fin (p+3)).succAbove ⟨j,by omega⟩=⟨j,by omega⟩:=by
    simp[Fin.succAbove,Fin.lt_def]
   rw[e,X.d_s_succ (p+1) q ⟨j,by omega⟩,X.d_s_eq (p+1) q ⟨j,by omega⟩,map_zsmul,
    ←add_assoc,add_comm (_•x),Au,zero_add]
 · intro i _ hi
   have hi':i.1≠j:=fun e=>hi (Ch e)
   rcases Nat.lt_or_gt_of_ne hi' with h | h
   · have e:(⟨j+1,by omega⟩:Fin (p+3)).succAbove i=⟨i.1,by omega⟩:=by
      exact Fin.succAbove_of_castSucc_lt _ _ (show i.1<j+1 by omega)
     have h0:=hx i h (by omega)
     rw[e,X.d_s_lt p q ⟨i.1,by omega⟩ ⟨j,by omega⟩ h,map_zsmul]
     erw [h0]
     simp
   · have h1:X.d (p+1) q ((⟨j+1,by omega⟩:Fin (p+3)).succAbove i)
      (X.s (p+1) q ⟨j,by omega⟩ x)=X.s p q ⟨j,hj⟩ (X.d p q i x):=by
      rw[Fin.succAbove_of_le_castSucc _ _ (show j+1 ≤ i.1 by omega)]
      exact X.d_s_gt p q ⟨i.1+1,by omega⟩ ⟨j,by omega⟩ (by grind) x
     rw[h1,Fin.succAbove_of_le_castSucc _ _ (show j+1 ≤ i.1 by omega),map_zsmul]
     exact(add_comm _ _).trans (Au i.1 _)
 · exact fun h=>absurd (Finset.mem_univ _) h
lemma B7{j p q:Nat}(hj:p≤j){x:X.obj p q}(hx:B4 X j p q x):
 tf X j p q x=x:=by
 have e:dd X p q (hh X j p q x)=0:=by
  unfold hh
  split_ifs with h
  · show dd X p q (C7 j•X.s p q ⟨j,h⟩ x)=0
    rw[map_zsmul]
    refine(Co (C7 j•·) (B5 (Ck (X.obj p q)) ⟨j,h⟩ x
     fun i h1 h2=>?_)).trans (smul_zero _)
    simp only at h1 h2
    obtain _ | m:=p;omega
    have h3:i.1<j:=by omega
    exact(X.d_s_lt m q i ⟨j,h⟩ h3 x).trans (Ap _ (hx ⟨i.1,by omega⟩ h3 (by grind)))
  · exact map_zero _
 cases p with
 | zero=>exact(Co (x-·) e).trans (sub_zero x)
 | succ p=>
  show x-(dd X (p+1) q (hh X j (p+1) q x)+hh X j p q (dd X p q x))=x
  rw[e,show hh X j p q=0 from dif_neg (by omega)]
  exact(Co (x-·) (add_zero 0)).trans (sub_zero x)
lemma B8{j p q:Nat}{x:X.obj p q}(hx:B4 X j p q x):
 B4 X (j+1) p q (tf X j p q x):=by
 cases p with
 | zero=>trivial
 | succ p=>
  intro i h1 h2
  by_cases hj:j<p+1
  · rw[B6 hj hx,map_sub,sub_eq_zero]
    rcases Nat.lt_or_ge i.1 j with h | h
    · obtain _ | m:=p;omega
      rw[hx i h h2,X.d_s_lt m q i ⟨j,hj⟩ h,X.d_d m q ⟨i.1,by omega⟩ ⟨j,by omega⟩ h]
      erw [hx i h h2]
      simp
    · rw[show i=⟨j,by omega⟩from Ch (by grind)]
      exact(X.d_s_eq p q ⟨j,hj⟩ _).symm
  · rw[B7 (by omega) hx]
    exact hx i (by omega) h2
lemma B9(n p q:Nat)(x:X.obj p q):B4 X n p q (pf X n p q x):=by
 induction n with
 | zero=>cases p;trivial;exact fun i h=>absurd h (Nat.not_lt_zero _)
 | succ n ih=>exact B8 ih
lemma Ba(n p q:Nat)(x:X.obj p q)(hx:∀j,B4 X j p q x):
 pf X n p q x=x:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show tf X n p q (pf X n p q x)=x
  rw[ih]
  cases p with
  | zero=>exact B7 (Nat.zero_le _) (hx n)
  | succ p=>
   by_cases h:n<p+1
   · rw[B6 h (hx n),hx (n+1) ⟨n,by omega⟩ (Nat.lt_succ_self n) (by grind),
      map_zero,sub_zero]
   · exact B7 (by omega) (hx n)
lemma Bb(n p q:Nat)(j:Fin (p+1))(hn:j.1<n)(z:X.obj p q):
 pf X n (p+1) q (X.s p q j z)=0:=by
 have vs:∀k≤j.1,∀z',B4 X k p q z'→B4 X k (p+1) q (X.s p q j z'):=by
  intro k hk z' h i h1 h2
  obtain _ | m:=p;omega
  rw[X.d_s_lt m q i j (by omega)]
  exact Ap _ (h ⟨i.1,by omega⟩ h1 (by grind))
 have key:∀k≤j.1,∃z',B4 X k p q z' ∧
  pf X k (p+1) q (X.s p q j z)=X.s p q j z':=by
  intro k
  induction k with
  | zero=>exact fun _=>⟨z,B9 0 p q z,rfl⟩
  | succ k ih=>
   intro hk
   obtain⟨z',h1,h2⟩:=ih (by omega)
   refine⟨_,B8 h1,?_⟩
   show tf X k (p+1) q (pf X k (p+1) q _)=_
   rw[h2]
   obtain _ | m:=p;omega
   rw[B6 (by omega) (vs k (by omega) z' h1),B6 (by omega) h1,map_sub,
    X.d_s_lt m q ⟨k,by omega⟩ j hk]
   exact Co _ ((X.s_s m q ⟨k,by omega⟩ ⟨j.1-1,by omega⟩ (by grind) _).trans
    (Co (fun t=>X.s (m+1) q t (X.s m q ⟨k,by omega⟩ (X.d m q ⟨k,by omega⟩ z')))
     (Ch (show j.1-1+1=j.1 by omega))))
 induction n with
 | zero=>omega
 | succ n ih=>
  by_cases h:j.1<n
  · exact Ap (tf X n (p+1) q) (ih h)
  · obtain⟨z',h1,h2⟩:=key j.1 le_rfl
    obtain rfl:n=j.1:=by omega
    show tf X j.1 (p+1) q (pf X j.1 (p+1) q _)=0
    rw[h2,B6 j.2 (vs _ le_rfl z' h1),X.d_s_eq p q j,sub_self]
end
section
variable (X:Bx)
def sg(i k:Nat):Nat:=if k ≤ i then k else k-1
def dl(j k:Nat):Nat:=if k≤j then k else k+1
def ZZ:Bx where
 obj p q:=(Nat→Bool)→X.obj p q
 inst _ _:=inferInstance
 dv p q:=Cj (fun z M=>X.dv p q (z M)) fun _ _=>funext fun _=>map_add _ _ _
 dv_sq _ _ _:=funext fun _=>X.dv_sq _ _ _
 d p q i:=Cj (fun z M=>X.d p q i (z fun k=>M (sg i.1 k))) fun _ _=>
  funext fun _=>map_add _ _ _
 d_dv _ _ _ _:=funext fun _=>X.d_dv _ _ _ _
 d_d p q i j h z:=funext fun M=>(X.d_d p q i j h _).trans (Co (fun N=>
  X.d _ _ _ (X.d _ _ _ (z N))) (funext fun k=>Co M (by grind [sg])))
 s p q j:=Cj (fun z M=>X.s p q j (z fun k=>M (dl j.1 k))) fun _ _=>
  funext fun _=>map_add _ _ _
 s_dv _ _ _ _:=funext fun _=>X.s_dv _ _ _ _
 s_s p q i j h z:=funext fun M=>(X.s_s p q i j h _).trans (Co (fun N=>
  X.s _ _ _ (X.s _ _ _ (z N))) (funext fun k=>Co M (by grind [dl])))
 d_s_lt p q i j h z:=funext fun M=>(X.d_s_lt p q i j h _).trans (Co (fun N=>
  X.s _ _ _ (X.d _ _ _ (z N))) (funext fun k=>Co M (by grind [sg,dl])))
 d_s_eq p q j z:=funext fun M=>(X.d_s_eq p q j _).trans (Co z
  (funext fun k=>Co M (by grind [sg,dl])))
 d_s_succ p q j z:=funext fun M=>(X.d_s_succ p q j _).trans (Co z
  (funext fun k=>Co M (by grind [sg,dl])))
 d_s_gt p q i j h z:=funext fun M=>(X.d_s_gt p q i j h _).trans (Co (fun N=>
  X.s _ _ _ (X.d _ _ _ (z N))) (funext fun k=>Co M (by grind [sg,dl])))
open Classical in
noncomputable def gz:Bu X.1 (ZZ X).1 where
 toFun p q:=Cj (fun x M=>if ∀k,M k=false then x else 0) fun x y=>
  funext fun M=>by
   show(if ∀k,M k=false then x+y else 0)=(if ∀k,M k=false then x else 0) +
    if ∀k,M k=false then y else 0
   split_ifs<;>simp
 comm_dv p q x:=funext fun M=>by
  show(if ∀k,M k=false then X.dv p q x else 0)=X.dv p q (if ∀k,M k=false then x else 0)
  split_ifs<;>simp
 comm_d p q i x:=funext fun M=>by
  show(if ∀k,M k=false then X.d p q i x else 0) =
   X.d p q i (if ∀k,M (sg i.1 k)=false then x else 0)
  have e:(∀k,M (sg i.1 k)=false)↔∀k,M k=false:=by
   refine⟨fun h k=>?_,fun h k=>h _⟩
   have:=h (dl i.1 k)
   rwa[show sg i.1 (dl i.1 k)=k by grind [sg,dl]] at this
  rw[apply_ite (X.d p q i),map_zero]
  exact if_congr e.symm rfl rfl
def cf(p q:Nat):(ZZ X).obj p q→+ X.obj p q:=
 Cj (fun z=>∑S∈(Finset.Icc 1 p).powerset,C7 S.card •
  z fun k=>decide (k∈S)) fun a b=>by
   rw[←Cn]
   exact Cm rfl fun S _=>smul_add _ _ _
lemma Bc(p q:Nat)(j:Fin (p+1)) (z):cf X (p+1) q ((ZZ X).s p q j z)=0:=by
 show ∑S∈(Finset.Icc 1 (p+1)).powerset,C7 S.card •
  X.s p q j (z fun k=>decide (dl j.1 k∈S))=0
 rw[←Finset.insert_erase (show j.1+1∈Finset.Icc 1 (p+1)from
  Finset.mem_Icc.2 ⟨by omega,by omega⟩),Finset.sum_powerset_insert (Finset.notMem_erase _ _),
  ←Cn]
 refine Finset.sum_eq_zero fun S hS=>?_
 have h:j.1+1 ∉ S:=fun h=>Finset.notMem_erase _ _ (Finset.mem_powerset.1 hS h)
 rw[Finset.card_insert_of_notMem h]
 have e:(fun k=>decide (dl j.1 k∈insert (j.1+1) S))=fun k=>decide (dl j.1 k∈S):=by
  funext k
  have:dl j.1 k≠j.1+1:=by grind [dl]
  simp[Finset.mem_insert,this]
 rw[e]
 exact Au _ _
lemma Bd(p q:Nat) (x):cf X p q ((gz X).toFun p q x)=x:=by
 classical
 show ∑S∈(Finset.Icc 1 p).powerset,C7 S.card •
  (if ∀k,decide (k∈S)=false then x else 0)=x
 rw[Finset.sum_eq_single ∅]
 · simp[C7]
 · intro S _ hS
   obtain⟨k,hk⟩:=Finset.nonempty_iff_ne_empty.2 hS
   rw[if_neg fun h=>by simpa [hk] using h k,smul_zero]
 · exact fun h=>absurd (Finset.empty_mem_powerset _) h
lemma Be(n p q:Nat) (z):cf X p q (pf (ZZ X) n p q z)=cf X p q z:=by
 induction n with
 | zero=>rfl
 | succ j ih=>
  refine Eq.trans ?_ ih
  have a:∀p z,cf X (p+1) q (hh (ZZ X) j p q z)=0:=by
   intro p z
   unfold hh
   split_ifs with h
   · show cf X (p+1) q (C7 j•(ZZ X).s p q ⟨j,h⟩ z)=0
     rw[map_zsmul,Bc,smul_zero]
   · exact map_zero _
  have b:∀p z,cf X p q (dd (ZZ X) p q (hh (ZZ X) j p q z))=0:=by
   intro p z
   unfold hh
   split_ifs with h
   · show cf X p q (dd (ZZ X) p q (C7 j•(ZZ X).s p q ⟨j,h⟩ z))=0
     rw[map_zsmul,map_zsmul,B5 (cf X p q) ⟨j,h⟩ z,smul_zero]
     intro i h1 h2
     simp only at h1 h2
     obtain _ | m:=p;omega
     rcases Nat.lt_or_gt_of_ne h1 with h3 | h3
     · rw[(ZZ X).d_s_lt m q i ⟨j,h⟩ h3,Bc]
     · rw[(ZZ X).d_s_gt m q i ⟨j,h⟩ (by grind),Bc]
   · exact Ap (cf X p q) (map_zero (dd (ZZ X) p q))
  show cf X p q (tf (ZZ X) j p q (pf (ZZ X) j p q z))=_
  generalize pf (ZZ X) j p q z=z
  revert z
  cases p with
  | zero=>
   intro z
   show cf X 0 q (z-dd (ZZ X) 0 q (hh (ZZ X) j 0 q z))=_
   rw[map_sub,b,sub_zero]
  | succ p=>
   intro z
   show cf X (p+1) q (z-(dd (ZZ X) (p+1) q (hh (ZZ X) j (p+1) q z) +
    hh (ZZ X) j p q (dd (ZZ X) p q z)))=_
   rw[map_sub,map_add,b,a,add_zero,sub_zero]
variable {X}{Y:Bx}
lemma Bf(f:Bv X Y)(n p q:Nat) (x):
 f.toFun p q (pf X n p q x)=pf Y n p q (f.toFun p q x):=by
 induction n with
 | zero=>rfl
 | succ j ih=>
  show f.toFun p q (tf X j p q _)=tf Y j p q _
  rw[←ih]
  generalize pf X j p q x=x
  have a:∀p x,f.toFun (p+1) q (hh X j p q x)=hh Y j p q (f.toFun p q x):=by
   intro p x
   unfold hh
   split_ifs with h
   · show f.toFun (p+1) q (C7 j•X.s p q ⟨j,h⟩ x)=C7 j•Y.s p q ⟨j,h⟩ _
     rw[map_zsmul,f.comm_s]
   · exact map_zero _
  have b:∀p x,f.toFun p q (dd X p q x)=dd Y p q (f.toFun (p+1) q x):=fun p x=>
   (C9 f.1).comm_dh p q x
  cases p with
  | zero=>
   show f.toFun 0 q (x-dd X 0 q (hh X j 0 q x)) =
    f.toFun 0 q x-dd Y 0 q (hh Y j 0 q (f.toFun 0 q x))
   rw[map_sub,b,a]
  | succ p=>
   show f.toFun (p+1) q (x-(dd X (p+1) q (hh X j (p+1) q x)+hh X j p q (dd X p q x))) =
    f.toFun (p+1) q x-(dd Y (p+1) q (hh Y j (p+1) q (f.toFun (p+1) q x)) +
    hh Y j p q (dd Y p q (f.toFun (p+1) q x)))
   rw[map_sub,map_add,b,a,a,b]
variable {o:Bu X.1 Y.1}
lemma Bg(f:Bv Y (ZZ X))
 (hf:∀p q x,f.toFun p q (o.toFun p q x)=(gz X).toFun p q x)(n p q:Nat) (x):
 cf X p q (f.toFun p q (pf Y n p q (o.toFun p q x)))=x:=
 (Co (cf X p q) ((Bf f n p q _).trans (Co (pf (ZZ X) n p q)
  (hf p q x)))).trans ((Be X n p q _).trans (Bd X p q x))
def SS(o:Bu X.1 Y.1)(N:Nat):
 ∀p q,AddSubgroup (Y.obj p q)
 | 0,q=>⨅ _:0≤N,((pf Y N 0 q).comp (o.toFun 0 q)).range.comap
  (pf Y N 0 q)
 | p+1,q=>(⨅ _:p+1≤N,((pf Y N (p+1) q).comp (o.toFun (p+1) q)).range.comap
  (pf Y N (p+1) q))⊓⨅ i,(SS o N p q).comap (Y.d p q i)
lemma Bh{N p q:Nat}{y:Y.obj (p+1) q}:y∈SS o N (p+1) q ↔
 (p+1≤N→∃x,pf Y N (p+1) q (o.toFun (p+1) q x) =
  pf Y N (p+1) q y)∧∀i,Y.d p q i y∈SS o N p q:=by
 simp only[SS,AddSubgroup.mem_inf,AddSubgroup.mem_iInf,AddSubgroup.mem_comap,
  AddMonoidHom.mem_range]
 rfl
lemma Bi{N q:Nat}{y:Y.obj 0 q}:y∈SS o N 0 q ↔
 ∃x,pf Y N 0 q (o.toFun 0 q x)=pf Y N 0 q y:=by
 simp only[SS,AddSubgroup.mem_iInf,AddSubgroup.mem_comap,AddMonoidHom.mem_range,
  Nat.zero_le,forall_true_left]
 rfl
lemma Bj(hY:C1 X.1 Y o)(N p q:Nat)(hp:p≤N)
 (y:Y.obj p q):∃x,pf Y N p q (o.toFun p q x)=pf Y N p q y:=by
 have h:=A7 hY (fun p q y=>y∈SS o N p q) ?_ (fun p q=>zero_mem _)
  (fun p q a b=>add_mem) (fun p q a=>neg_mem) ?_ (fun p q i a h=>(Bh.1 h).2 i) ?_ p q y
 · cases p with
   | zero=>exact Bi.1 h
   | succ p=>exact(Bh.1 h).1 hp
 · intro p q x
   induction p with
   | zero=>exact Bi.2 ⟨x,rfl⟩
   | succ p ih=>exact Bh.2 ⟨fun _=>⟨x,rfl⟩,fun i=>by rw[←o.comm_d];exact ih _⟩
 · intro p q a
   have e:∀p a x,pf Y N p (q+1) (o.toFun p (q+1) x) =
    pf Y N p (q+1) a→pf Y N p q (o.toFun p q (X.dv p q x)) =
    pf Y N p q (Y.dv p q a):=fun p a x h=>by
    rw[o.comm_dv]
    exact((PP Y N).comm_dv p q _).trans ((Co (Y.dv p q) h).trans
     ((PP Y N).comm_dv p q _).symm)
   induction p with
   | zero=>exact fun h=>(Bi.1 h).elim fun x h=>Bi.2 ⟨_,e _ _ x h⟩
   | succ p ih=>
    exact fun h=>Bh.2 ⟨fun hN=>((Bh.1 h).1 hN).elim fun x h=>⟨_,e _ _ x h⟩,
     fun i=>by rw[Y.d_dv];exact ih _ ((Bh.1 h).2 i)⟩
 · intro p
   induction p using Nat.strong_induction_on with
   | _ p ih=>
    intro q j a h
    refine Bh.2 ⟨fun hN=>⟨0,(Ap _ (map_zero (o.toFun _ q))).trans
     (Bb N p q j (by omega) a).symm⟩,fun i=>?_⟩
    by_cases h1:i.1=j.1
    · rw[show i=⟨j.1,by omega⟩from Ch h1,Y.d_s_eq];exact h
    by_cases h2:i.1=j.1+1
    · rw[show i=⟨j.1+1,by omega⟩from Ch h2,Y.d_s_succ];exact h
    obtain _ | m:=p;omega
    by_cases h3:i.1<j.1
    · rw[Y.d_s_lt m q i j h3];exact ih m (by omega) q _ _ ((Bh.1 h).2 _)
    · rw[Y.d_s_gt m q i j (by omega)];exact ih m (by omega) q _ _ ((Bh.1 h).2 _)
end
def Bk{A B C:C0}(g:Bz B C)(f:Bz A B):
 Bz A C where
 toFun p q:=(g.toFun p q).comp (f.toFun p q)
 comm_dv p q x:=(Co (g.toFun p q) (f.comm_dv p q x)).trans (g.comm_dv p q _)
 comm_dh p q x:=(Co (g.toFun p q) (f.comm_dh p q x)).trans (g.comm_dh p q _)
lemma Bl{A B C:C0}(g:Bz B C)(f:Bz A B)(r p q:Nat):
 Em (Bk g f) r p q=Em g r p q∘Em f r p q:=by
 funext x;obtain⟨x⟩:=x;rfl
lemma Bm{A B:C0}{f g:Bz A B}
 (h:∀p q x,f.toFun p q x=g.toFun p q x)(r p q:Nat):Em f r p q=Em g r p q:=by
 funext x;obtain⟨x⟩:=x
 exact Co (Cg _) (Cl (funext fun i=>h _ _ _))
lemma Bn{A B:C0}{f:Bz A B}{g:Bz B A}
 (h:∀p q x,g.toFun p q (f.toFun p q x)=x)(h':∀p q x,f.toFun p q (g.toFun p q x)=x)
 (r p q:Nat):Ci (Em f r p q):=by
 refine Function.bijective_iff_has_inverse.2 ⟨Em g r p q,?_,?_⟩<;>rintro⟨x⟩
 · exact Co (Cg _) (Cl (funext fun i=>h _ _ _))
 · exact Co (Cg _) (Cl (funext fun i=>h' _ _ _))
lemma Bo(X:Bw)(p q:Nat):
 Function.Injective ((C2 X).toFun p q):=by
 cases p with
 | zero=>exact fun _ _ h=>h
 | succ p=>exact fun _ _ h=>Cl h
lemma Bp(X:Bw):IsBicomplex (Cb X):=by
 have h:=Ax X
 have a:=(C2 X).comm_dv
 have b:=(C2 X).comm_dh
 refine⟨fun p q x=>Bo X p q ?_,fun p q x=>Bo X p q ?_,
  fun p q x=>Bo X p q ?_⟩
 · rw[a,a,h.1,map_zero]
 · rw[b,b,h.2.1,map_zero]
 · rw[a,b,b,a,h.2.2]
section
variable {X Y:Bx}
lemma Bq(N p q:Nat)(hp:p≤N)(x:X.obj p q):
 ∃a,(C2 X.1).toFun p q a=pf X N p q x:=by
 cases p with
 | zero=>exact⟨_,rfl⟩
 | succ p=>exact⟨⟨_,fun i=>B9 N (p+1) q x ⟨i.1,by omega⟩
  (i.2.trans_le hp) i.is_le⟩,rfl⟩
lemma Br(N p q:Nat) (a):pf X N p q
 ((C2 X.1).toFun p q a)=(C2 X.1).toFun p q a:=by
 refine Ba N p q _ fun j=>?_
 cases p with
 | zero=>trivial
 | succ p=>exact fun i _ h=>a.2 ⟨i.1,by omega⟩
lemma nb(X:Bx){r:Nat}(hr:2 ≤ r)(p q:Nat):
 Ci (Em (C2 X.1) r p q):=by
 obtain⟨h,H⟩:=B3 X (p+q+1)
 exact dr H _ (p+q+1) (fun p q _ a e=>Bo _ p q (e.trans (map_zero ((C2 X.1).toFun p q)).symm))
  (fun p q h b=>Bq _ p q (by omega) b) (fun p q _ a=>Br _ p q a) hr p q le_rfl
variable {o:Bu X.1 Y.1}
lemma Bs(hY:C1 X.1 Y o)(c:Bv Y X)
 (he:∀p q x,c.toFun p q (o.toFun p q x)=x){r:Nat}(hr:2 ≤ r)(p q:Nat):
 Ci (Em (normMap c.1) r p q):=by
 obtain⟨N,hN⟩:∃N,p+q+1≤N:=⟨_,le_rfl⟩
 obtain⟨h,H⟩:=B3 Y N
 obtain⟨h',H'⟩:=B3 X N
 obtain⟨f,hf,-⟩:=hY (ZZ X) (gz X)
 have b1:=dr H (Bk (PP Y N) (C9 o)) N
  (fun p q _ x e=>(Bg f hf N p q x).symm.trans (Ap (cf X p q) (Ap (f.toFun p q) e)))
  (fun p q h y=>Bj hY N p q (by omega) y)
  (fun p q h x=>by
   obtain⟨a,ha⟩:=Bq (X:=Y) N p q (by omega) (o.toFun p q x)
   exact((Co (pf Y N p q) ha.symm).trans (Br N p q a)).trans ha) hr p q hN
 have b2:Ci (Em (C9 c.1) r p q):=by
  rw[←Ci.of_comp_iff _ b1,←Bl,Bm (g:=PP X N)
   fun p q x=>(Bf c N p q _).trans (Co (pf X N p q) (he p q x)),
   show Em (PP X N) r p q=id from funext (At H' hr p q)]
  exact Function.bijective_id
 rw[←Ci.of_comp_iff' (nb X hr p q),←Bl,
  Bm (g:=Bk (C9 c.1) (C2 Y.1))
   fun p q x=>by cases p<;>rfl,Bl]
 exact b2.comp (nb Y hr p q)
end
def KZ:Bx where
 obj _ _:=ℤ
 inst _ _:=inferInstance
 dv _ _:=0
 dv_sq _ _ _:=rfl
 d _ _ _:=Ck _
 d_dv _ _ _ _:=rfl
 d_d _ _ _ _ _ _:=rfl
 s _ _ _:=Ck _
 s_dv _ _ _ _:=rfl
 s_s _ _ _ _ _ _:=rfl
 d_s_lt _ _ _ _ _ _:=rfl
 d_s_eq _ _ _ _:=rfl
 d_s_succ _ _ _ _:=rfl
 d_s_gt _ _ _ _ _ _:=rfl
lemma Bt{Y:Bx}{o:Bu KZ.1 Y.1}
 (hY:C1 KZ.1 Y o)(f:Bz
  (Cb Y.1) (Cb KZ.1)){r:Nat}(hr:r≤1)
 (Phi)(hP:Ce f r 1 0 Phi):¬ Ci Phi:=by
 intro hB
 obtain⟨g,hg,-⟩:=hY (ZZ KZ) (gz KZ)
 obtain⟨y,hy⟩:=Bq 1 1 0 le_rfl (o.toFun 1 0 (1:ℤ))
 have ff:∀x:C3 (Cb Y.1) (1+0),
  C5 _ _ (1:Nat) x∧(1+0=0∨C5 _ _ (((1:Nat):Int)-r) (C8 _ _ x)):=
  fun x=>⟨fun i h=>by omega,Or.inr fun i h=>by
   have:=i.2;omega⟩
 let u:C3 (Cb Y.1) (1+0):=
  A9 fun i q _=>match i,q with
   | 1,0=>y
   | _,_=>0
 have e1:Phi (Cg _ ⟨u,ff u⟩)=Phi (Cg _ ⟨0,ff 0⟩):=by
  obtain⟨a,ha,ha'⟩:=hP ⟨u,ff u⟩
  obtain⟨b,hb,hb'⟩:=hP ⟨0,ff 0⟩
  rw[ha',hb']
  refine Co _ (Cl ?_)
  rw[ha,hb]
  refine A8 fun i q h=>?_
  rw[Af,Af,Ad,Aa]
  obtain⟨rfl,rfl⟩ | ⟨rfl,rfl⟩:(i=0∧q=1)∨(i=1∧q=0):=by omega
  · rfl
  · refine Cl ?_
    exact((f.toFun 1 0 y).2 0).trans ((f.toFun 1 0 0).2 0).symm
 obtain⟨z,w,hz,hw,e⟩:=An.1 (hB.1 e1)
 have e2:=Co (fun t=>co t 1 0 rfl) e
 simp only[Ab,Ae,sub_zero] at e2
 rw[Aa,Ag.1 hz 1 0 rfl (by omega),Ag.1 hw 2 0 rfl (by omega),map_zero,
  zero_add,zero_add] at e2
 have e3:=((Co ((C2 Y.1).toFun 1 0) e2).trans (map_zsmul _ _ _)).trans
  (Co (C7 1•·) ((C2 Y.1).comm_dv 1 0 _))
 have e4:=(Co (g.toFun 1 0) (hy.symm.trans e3)).trans (((g.toFun 1 0).map_zsmul _ _).trans
  ((Co (C7 1•·) (g.comm_dv 1 0 _)).trans (smul_zero (C7 1))))
 exact one_ne_zero (α:=ℤ) ((Bg g hg 1 1 0 (1:ℤ)).symm.trans (Ap (cf KZ 1 0) e4))
end OMA.Kan
open OMA.Kan OMA.S_mo_419193 in
theorem OMA.solution:type_of% @OMA.S_mo_419193.main:=
 ⟨fun X=>⟨_,_,A6 X.1⟩,fun X Y o c hY he=>⟨Ax _,Bp _,fun r p q hr=>
  ⟨_,Ao _ r p q,Bs hY c he hr p q⟩,fun r p q hr=>⟨_,Ao _ r p q,
   nb X hr p q⟩⟩,⟨KZ,fun Y o c hY _=>⟨Bt hY _ (Nat.zero_le 1),Bt hY _ le_rfl⟩⟩,
  fun X X' i r p q=>⟨⟨_,Ao _ r p q,Bn (f:=normMap i.hom) (g:=normMap i.inv)
   (by rintro(_ | p) q x;exacts [i.left_inv 0 q x,Subtype.ext (i.left_inv (p+1) q x.1)])
   (by rintro(_ | p) q x;exacts [i.right_inv 0 q x,Subtype.ext (i.right_inv (p+1) q x.1)])
   r p q⟩,⟨_,Ao _ r p q,Bn (f:=unnormMap i.hom) (g:=unnormMap i.inv) i.left_inv
   i.right_inv r p q⟩⟩⟩
