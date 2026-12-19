import OMAStatements.S_mo_512149
open Bool renaming and_eq_true → aI
open Fin renaming cases → aE
open Int renaming add_assoc → aA,add_zero → aB,negSucc → aC,zero_add → aD,add_comm → aG,sub_eq_add_neg → aH
open Nat renaming zero_lt_succ → aF
open OMA.S_mo_512149 renaming evalInD → Qa,CechCochain → Qb,HfpHom → Qc,HfpObj → Qd,cechDiff → Qe,altSum → Qf,zsign → Qg,hfpComp → Qh,DgFunctor → Qi,altIncl1 → Qj,hfpDiff → Qk,descentProj1 → Ql,allTrue → Qm,twoTermDiff → Qn,allFalse → Qo,descentProj0 → Qp,AbGrp → Qq,cechZero → Qr,simplexVU → Qs,hfpZero → Qt,altIncl0 → Qu,AbHom → Qv,hfpPhi → Qy,face → Qz,hfpId → Wa,DgCat → Wb,hfpNeg → Wc,hfpAdd → Wd
open OMA.S_mo_512149.CechCochain renaming valV → Qw,valU → Qx

namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section AB
variable (A:Qq)
lemma Z4 (a:A.1):A.3 a A.2=a:=by rw[A.8];exact A.6 a
lemma Kz (a:A.1):A.3 (A.4 a) a=A.2:=by rw[A.8];exact A.7 a
def Kc:Nat->A.1->A.1
 | 0,_=>A.2
 | n+1,a=>A.3 (Kc n a) a
def Ka:Int->A.1->A.1
 | Int.ofNat n,a=>Kc A n a
 | aC n,a=>A.4 (Kc A (n+1) a)
lemma Mq (a b:A.1):A.4 (A.3 a b)=A.3 (A.4 a) (A.4 b):=by
 have I:A.3 (A.3 (A.4 a) (A.4 b)) (A.3 a b)=A.2:=by
  rw[A.5,<- A.5 (A.4 b) a b,A.8 (A.4 b) a,A.5 a, Kz,Z4,Kz]
 have J:=congrArg (λ t=>A.3 t (A.4 (A.3 a b))) I
 rw[A.5,A.7,Z4,A.6] at J;exact J.symm
lemma Mg (k:Int) (a:A.1):Ka A (k+1) a=A.3 (Ka A k a) a:=by
 match k with
 | Int.ofNat n=>rfl
 | aC 0=>show Kc A 0 a=A.3 (A.4 (A.3 A.2 a)) a;rw[A.6,Kz];rfl
 | aC (m+1)=>show A.4 (Kc A (m+1) a)=A.3 (A.4 (A.3 (Kc A (m+1) a) a)) a;rw[Mq,A.5,Kz,Z4]
lemma Mf (k:Int) (a:A.1):Ka A (k + -1) a=A.3 (Ka A k a) (A.4 a):=by have h:=Mg A (k + -1) a;rw[aA,Int.add_left_neg,aB] at h;rw[h,A.5,A.7,Z4]
lemma Mo (n:Int) (a:A.1):∀ j:Nat, Ka A (n+(j:Int)) a=A.3 (Ka A n a) (Kc A j a)
 | 0=>by show Ka A (n+0) a=A.3 (Ka A n a) A.2;rw[aB,Z4]
 | j+1=>by show Ka A (n+((j:Int)+1)) a=A.3 (Ka A n a) (A.3 (Kc A j a) a);rw[<- aA,Mg,Mo n a j,A.5]
lemma Mp (n:Int) (a:A.1):∀ j:Nat, Ka A (n+aC j) a=A.3 (Ka A n a) (A.4 (Kc A (j+1) a))
 | 0=>by show Ka A (n + -1) a=A.3 (Ka A n a) (A.4 (A.3 A.2 a));rw[Mf,A.6]
 | j+1=>by
  have e:n+aC (j+1)=(n+aC j) + -1:=by omega
  rw[e,Mf,Mp n a j]
  show A.3 (A.3 (Ka A n a) (A.4 (Kc A (j+1) a))) (A.4 a)=A.3 (Ka A n a) (A.4 (A.3 (Kc A (j+1) a) a))
  rw[Mq,A.5]
lemma M0 (n m:Int) (a:A.1):Ka A (n+m) a=A.3 (Ka A n a) (Ka A m a):=by
 cases m with
 | ofNat j=>exact Mo A n a j
 | negSucc j=>exact Mp A n a j
instance instIM:Lean.Grind.IntModule A.1 :=
 letI:Zero A.1:=⟨A.2⟩;letI:Add A.1:=⟨A.3⟩;letI:Neg A.1:=⟨A.4⟩;letI:Sub A.1:=⟨λ a b=>A.3 a (A.4 b)⟩
 letI:Lean.Grind.AddCommMonoid A.1 :=
   { add_zero:=Z4 A,add_comm:=A.8,add_assoc:=A.5 }
 letI:Lean.Grind.AddCommGroup A.1 :=
   { neg_add_cancel:=Kz A,sub_eq_add_neg:=λ _ _=>rfl }
 letI:SMul Nat A.1:=⟨Kc A⟩;letI:SMul Int A.1:=⟨Ka A⟩
 { zero_zsmul:=λ _=>rfl
   one_zsmul:=λ a=>A.6 a
   add_zsmul:=λ n m a=>M0 A n m a
   zsmul_natCast_eq_nsmul:=λ _ _=>rfl }
lemma Ng (a b:A.1):A.3 a b=a+b:=rfl
lemma Nh (a:A.1):A.4 a = -a:=rfl
lemma L6:A.2=(0:A.1):=rfl
end AB
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section TR
variable (D:Wb)
def tr {X Y:D.1} {a b:Int} (h:a=b) (x:(D.2 X Y a).1):(D.2 X Y b).1 :=
 cast (congrArg (λ k=>(D.2 X Y k).1) h) x
variable {D}
lemma K5 {X Y:D.1} {a b:Int} (h:a=b) (x:(D.2 X Y a).1):cast (congrArg (λ k=>(D.2 X Y k).1) h) x=tr D h x:=rfl
lemma Nl {X Y:D.1} {a:Int} (h:a=a) (x:(D.2 X Y a).1):tr D h x=x:=rfl
lemma Kn {X Y:D.1} {a b c:Int} (I:a=b) (J:b=c) (x:(D.2 X Y a).1):tr D J (tr D I x)=tr D (I.trans J) x:=by subst I;subst J;rfl
lemma K4 {X Y:D.1} {a b:Int} (h:a=b) (x y:(D.2 X Y a).1):tr D h (x+y)=tr D h x+tr D h y:=by subst h;rfl
lemma Li {X Y:D.1} {a b:Int} (h:a=b) (x:(D.2 X Y a).1):tr D h (-x) = -tr D h x:=by subst h;rfl
lemma Kw {X Y:D.1} {a b:Int} (h:a=b):tr D h (0:(D.2 X Y a).1)=0:=by subst h;rfl
lemma Nr {X Y:D.1} {a b:Int} (h:a=b) (x:(D.2 X Y a).1) (y:(D.2 X Y b).1):tr D h x=y↔x=tr D h.symm y:=by subst h;exact Iff.rfl
lemma Nk {X Y:D.1} {a b:Int} (h:a=b) (h':a+1=b+1) (x:(D.2 X Y a).1):tr D h' (D.3 a x)=D.3 b (tr D h x):=by subst h;rfl
lemma Nn {X Y Z:D.1} {j j' i:Int} (h:j=j') (h':j+i=j'+i) (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 (tr D h g) f=tr D h' (D.9 g f):=by subst h;rfl
lemma No {X Y Z:D.1} {j i i':Int} (h:i=i') (h':j+i=j+i') (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 g (tr D h f)=tr D h' (D.9 g f):=by subst h;rfl
lemma Nj {B:Wb} (G:Qi B D) {X Y:B.1} {a b:Int} (h:a=b) (x:(B.2 X Y a).1):G.2 (tr B h x)=tr D h (G.2 x):=by subst h;rfl
lemma Z3 {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) j x=if j%2=0 then x else -x:=rfl
lemma Np {X Y:D.1} {a b:Int} (h:a=b) (j:Int) (x:(D.2 X Y a).1):tr D h (Qg (D.2 X Y a) j x)=Qg (D.2 X Y b) j (tr D h x):=by subst h;rfl
lemma L8 {X Y:D.1} {a:Int} (j:Int) (x y:(D.2 X Y a).1):Qg (D.2 X Y a) j (x+y)=Qg (D.2 X Y a) j x+Qg (D.2 X Y a) j y:=by
 rw[Z3,Z3,Z3];split<;>grind
lemma Mt {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) j (-x) = -Qg (D.2 X Y a) j x:=by
 rw[Z3,Z3];split<;>grind
lemma Ma {X Y:D.1} {a:Int} (j:Int):Qg (D.2 X Y a) j 0=0:=by rw[Z3];split<;>grind
lemma Lk {X Y:D.1} {a:Int} (j:Int) (O:j%2=0) (x:(D.2 X Y a).1):Qg (D.2 X Y a) j x=x:=by rw[Z3,if_pos O]
lemma L5 {X Y:D.1} {a:Int} (k j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) k (Qg (D.2 X Y a) j x)=Qg (D.2 X Y a) (k+j) x:=by
 rw[Z3,Z3,Z3];by_cases Q:k%2=0<;>by_cases O:j%2=0
 . rw[if_pos O,if_pos Q,if_pos (by omega)]
 . rw[if_neg O,if_pos Q,if_neg (by omega)]
 . rw[if_pos O,if_neg Q,if_neg (by omega)]
 . rw[if_neg O,if_neg Q,if_pos (by omega)];grind
lemma Lm {X Y:D.1} (i:Int) (x:(D.2 X Y i).1):D.3 i (-x) = -D.3 i x:=by
 have h:=D.5 i (-x) x;have J:(-x+x:(D.2 X Y i).1)=0:=by grind
 rw[show (D.2 X Y i).3 (-x) x = -x+x from rfl,J,show (0:(D.2 X Y i).1)=(D.2 X Y i).2 from rfl, D.4] at h
 have T:(0:(D.2 X Y (i+1)).1)=D.3 i (-x)+D.3 i x:=h
 grind
lemma Lp {X Y:D.1} (i:Int) (x y:(D.2 X Y i).1):D.3 i (x+y)=D.3 i x+D.3 i y:=D.5 i x y
lemma Na {X Y:D.1} (i:Int):D.3 i (0:(D.2 X Y i).1)=0:=D.4 i
lemma Lo {X Y Z:D.1} {j i:Int} (g:(D.2 Y Z j).1) (f₁ f₂:(D.2 X Y i).1):D.9 g (f₁+f₂)=D.9 g f₁+D.9 g f₂:=D.13 g f₁ f₂
lemma Ln {X Y Z:D.1} {j i:Int} (g₁ g₂:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 (g₁+g₂) f=D.9 g₁ f+D.9 g₂ f:=D.12 g₁ g₂ f
lemma Ls {X Y Z:D.1} {j i:Int} (g:(D.2 Y Z j).1):D.9 g (0:(D.2 X Y i).1)=0:=D.11 g
lemma Lr {X Y Z:D.1} {j i:Int} (f:(D.2 X Y i).1):D.9 (0:(D.2 Y Z j).1) f=0:=D.10 f
lemma Mj {X Y Z:D.1} {j i:Int} (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 g (-f) = -D.9 g f:=by
 have h:=Lo g (-f) f;rw[show (-f+f:(D.2 X Y i).1)=0 by grind,Ls] at h
 grind
lemma Mi {X Y Z:D.1} {j i:Int} (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 (-g) f = -D.9 g f:=by
 have h:=Ln (-g) g f;rw[show (-g+g:(D.2 Y Z j).1)=0 by grind,Lr] at h
 grind
lemma M4 {X Y Z:D.1} {j i:Int} (k:Int) (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 g (Qg (D.2 X Y i) k f)=Qg (D.2 X Z (j+i)) k (D.9 g f):=by
 rw[Z3,Z3];split
 . rfl
 . exact Mj g f
lemma M3 {X Y Z:D.1} {j i:Int} (k:Int) (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 (Qg (D.2 Y Z j) k g) f=Qg (D.2 X Z (j+i)) k (D.9 g f):=by
 rw[Z3,Z3];split
 . rfl
 . exact Mi g f
lemma Nm {B:Wb} (G:Qi B D) {X Y:B.1} {i:Int} (x:(B.2 X Y i).1):G.2 (-x) = -G.2 x:=by
 have h:=G.map_add (-x) x
 rw[show (B.2 X Y i).3 (-x) x=(0:(B.2 X Y i).1) by show -x+x=0;grind, show (0:(B.2 X Y i).1)=(B.2 X Y i).2 from rfl,G.map_zero] at h
 have T:(0:(D.2 (G.1 X) (G.1 Y) i).1)=G.2 (-x)+G.2 x:=h
 grind
end TR
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section H
variable {B C D:Wb} {G:Qi B D} {L:Qi C D}
lemma Ku {X Y:D.1} {a b:Int} (h:a=b) (x:(D.2 X Y a).1):D.3 b (tr D h x)=tr D (congrArg (· + 1) h) (D.3 a x):=by subst h;rfl
lemma Mc {X Y Z:D.1} {j j' i:Int} (h:j=j') (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 (tr D h g) f=tr D (congrArg (· + i) h) (D.9 g f):=by subst h;rfl
lemma Md {X Y Z:D.1} {j i i':Int} (h:i=i') (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.9 g (tr D h f)=tr D (congrArg (j + ·) h) (D.9 g f):=by subst h;rfl
lemma L4 {X Y:D.1} {a b:Int} (h:a=b) (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y b) j (tr D h x)=tr D h (Qg (D.2 X Y a) j x):=by subst h;rfl
lemma Km {E₁ E₂:Qd G L} {i:Int} {x y:Qc E₁ E₂ i} (I:x.mu=y.mu) (J:x.nu=y.nu) (T:x.gamma=y.gamma):x=y:=by
 cases x;cases y
 simp only at I J T;subst I J T;rfl
lemma Kx {E₁ E₂:Qd G L} {a b:Int} (h:a=b) (x:Qc E₁ E₂ a):(cast (congrArg (λ k=>Qc E₁ E₂ k) h) x).mu=tr B h x.mu:=by subst h;rfl
lemma Ky {E₁ E₂:Qd G L} {a b:Int} (h:a=b) (x:Qc E₁ E₂ a):(cast (congrArg (λ k=>Qc E₁ E₂ k) h) x).nu=tr C h x.nu:=by subst h;rfl
lemma Z7 {E₁ E₂:Qd G L} {a b:Int} (h:a=b) (x:Qc E₁ E₂ a):(cast (congrArg (λ k=>Qc E₁ E₂ k) h) x).gamma=tr D (congrArg (· - 1) h) x.gamma:=by
 subst h;rfl
lemma K6 (E₁ E₂:Qd G L) (i:Int) (mu:(B.2 E₁.1 E₂.1 i).1) (nu:(C.2 E₁.2 E₂.2 i).1):Qy E₁ E₂ i mu nu=tr D (aD i) (D.9 E₂.3 (G.2 mu)) + -tr D (aB i) (D.9 (L.2 nu) E₁.3):=rfl
lemma Kq {E₁ E₂:Qd G L} (i:Int) (x:Qc E₁ E₂ i):(Qk i x).gamma = -tr D (by omega:i-1+1=i+1-1) (D.3 (i-1) x.gamma) + tr D (by omega:i=i+1-1) (Qy E₁ E₂ i x.mu x.nu):=rfl
lemma Kl {E₁ E₂ E₃:Qd G L} {j i:Int} (y:Qc E₂ E₃ j) (x:Qc E₁ E₂ i):(Qh y x).gamma=tr D (by omega:j-1+i=j+i-1) (D.9 y.gamma (G.2 x.mu)) + Qg (D.2 (G.1 E₁.1) (L.1 E₃.2) (j+i-1)) j (tr D (by omega:j+(i-1)=j+i-1) (D.9 (L.2 y.nu) x.gamma)):=rfl
lemma Ko {X Y Z:D.1} {j i:Int} (g:(D.2 Y Z j).1) (f:(D.2 X Y i).1):D.3 (j+i) (D.9 g f)=tr D (by omega:j+1+i=j+i+1) (D.9 (D.3 j g) f) + Qg (D.2 X Z (j+i+1)) j (tr D (by omega:j+(i+1)=j+i+1) (D.9 g (D.3 i f))) :=
 D.17 g f
lemma phi_diff (E₁ E₂:Qd G L) (i:Int) (mu:(B.2 E₁.1 E₂.1 i).1) (nu:(C.2 E₁.2 E₂.2 i).1):D.3 i (Qy E₁ E₂ i mu nu)=Qy E₁ E₂ (i+1) (B.3 i mu) (C.3 i nu):=by
 rw[K6,K6,Lp,Lm,Ku,Ku,Ko,Ko,E₁.4.1,E₂.4.1, <- G.7,<- L.7]
 simp only[L6,Lr,Ls,K4,Kw,Kn,Ma,Lk 0 (by decide)]
 grind
end H
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section H2
variable {B C D:Wb} {G:Qi B D} {L:Qi C D}
lemma Le {E₁ E₂:Qd G L} (i:Int) (x:Qc E₁ E₂ i):(Qk i x).mu=B.3 i x.mu:=rfl
lemma Ld {E₁ E₂:Qd G L} (i:Int) (x:Qc E₁ E₂ i):(Qk i x).nu=C.3 i x.nu:=rfl
lemma Kf {E₁ E₂ E₃:Qd G L} {j i:Int} (y:Qc E₂ E₃ j) (x:Qc E₁ E₂ i):(Qh y x).mu=B.9 y.mu x.mu:=rfl
lemma Ke {E₁ E₂ E₃:Qd G L} {j i:Int} (y:Qc E₂ E₃ j) (x:Qc E₁ E₂ i):(Qh y x).nu=C.9 y.nu x.nu:=rfl
lemma Kg (E:Qd G L):(Wa E).mu=B.7 E.1:=rfl
lemma Kh (E:Qd G L):(Wa E).nu=C.7 E.2:=rfl
lemma Lg (E:Qd G L):(Wa E).gamma=0:=rfl
lemma Nt (E₁ E₂:Qd G L) (i:Int):(Qt E₁ E₂ i).mu=0:=rfl
lemma Ns (E₁ E₂:Qd G L) (i:Int):(Qt E₁ E₂ i).nu=0:=rfl
lemma Ki (E₁ E₂:Qd G L) (i:Int):(Qt E₁ E₂ i).gamma=0:=rfl
lemma Ms {E₁ E₂:Qd G L} {i:Int} (x y:Qc E₁ E₂ i):(Wd x y).mu=x.mu+y.mu:=rfl
lemma Mr {E₁ E₂:Qd G L} {i:Int} (x y:Qc E₁ E₂ i):(Wd x y).nu=x.nu+y.nu:=rfl
lemma Lu {E₁ E₂:Qd G L} {i:Int} (x y:Qc E₁ E₂ i):(Wd x y).gamma=x.gamma+y.gamma:=rfl
lemma Mb {W X Y Z:D.1} {k j i:Int} (h:(D.2 Y Z k).1) (g:(D.2 X Y j).1) (f:(D.2 W X i).1):D.9 h (D.9 g f)=tr D (aA k j i) (D.9 (D.9 h g) f) :=
 D.16 h g f
lemma Mh {X Y:D.1} {i:Int} (f:(D.2 X Y i).1):D.9 f (D.7 X)=tr D (aB i).symm f:=D.15 f
lemma Ml {X Y:D.1} {i:Int} (f:(D.2 X Y i).1):D.9 (D.7 Y) f=tr D (aD i).symm f:=D.14 f
lemma Mw {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):D.3 a (Qg (D.2 X Y a) j x)=Qg (D.2 X Y (a+1)) j (D.3 a x):=by
 rw[Z3,Z3];split
 . rfl
 . exact Lm a x
lemma Mz {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) (j+1) x = -Qg (D.2 X Y a) j x:=by
 rw[Z3,Z3];by_cases O:j%2=0
 . rw[if_pos O,if_neg (by omega)]
 . rw[if_neg O,if_pos (by omega)];grind
lemma My {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) (j-1) x = -Qg (D.2 X Y a) j x:=by
 rw[Z3,Z3];by_cases O:j%2=0
 . rw[if_pos O,if_neg (by omega)]
 . rw[if_neg O,if_pos (by omega)];grind
lemma M6 {X Y:D.1} {a:Int} (j:Int) (x:(D.2 X Y a).1):Qg (D.2 X Y a) j (Qg (D.2 X Y a) j x)=x:=by
 rw[L5,Lk _ (by omega)]
lemma p1a (E₁ E₂:Qd G L) (i:Int) (x:Qc E₁ E₂ i):Qk (i+1) (Qk i x)=Qt E₁ E₂ (i+1+1):=by
 apply Km
 . exact B.6 i x.mu
 . exact C.6 i x.nu
 . rw[Kq,Kq,Le,Ld,Lp,Lm,Ku,Ku,D.6,phi_diff,Ki];simp only[L6,Kw,Kn,K4,Li]
   grind
lemma Nb (A:Qq) (a:A.1):a + -a=0:=by grind
lemma Nc (A:Qq):-(0:A.1)+0=0:=by grind
lemma L3 (E:Qd G L):Qy E E 0 (B.7 E.1) (C.7 E.2)=0:=by rw[K6,G.5,L.5,Mh,Ml];simp only[Kn];exact Nb _ _
lemma p1b (E:Qd G L):Qk 0 (Wa E)=Qt E E 1:=by
 apply Km
 . exact B.8 E.1
 . exact C.8 E.2
 . rw[Kq,Lg,Kg,Kh,L3,Ki];simp only[Na,Kw,Li];exact Nc _
lemma p1c (E₁ E₂:Qd G L) (i:Int) (x:Qc E₁ E₂ i):Qh (Wa E₂) x=cast (congrArg (λ k=>Qc E₁ E₂ k) (aD i).symm) x:=by
 apply Km
 . rw[Kf,Kg,Kx (aD i).symm,B.14];rfl
 . rw[Ke,Kh,Ky (aD i).symm,C.14];rfl
 . rw[Kl,Lg,Kh,Z7 (aD i).symm,L.5,Ml,Lk 0 (by decide)]
   simp only[Lr,Kw,Kn]
   grind
lemma p1d (E₁ E₂:Qd G L) (i:Int) (x:Qc E₁ E₂ i):Qh x (Wa E₁)=cast (congrArg (λ k=>Qc E₁ E₂ k) (aB i).symm) x:=by
 apply Km
 . rw[Kf,Kg,Kx (aB i).symm,B.15];rfl
 . rw[Ke,Kh,Ky (aB i).symm,C.15];rfl
 . rw[Kl,Lg,Kg,Z7 (aB i).symm,G.5,Mh];simp only[Ls,Kw,Ma,Kn]
   grind
end H2
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section H3
variable {B C D:Wb} {G:Qi B D} {L:Qi C D}
lemma p1e (E₁ E₂ E₃ E₄:Qd G L) (k j i:Int) (z:Qc E₃ E₄ k) (y:Qc E₂ E₃ j) (x:Qc E₁ E₂ i):Qh z (Qh y x)=cast (congrArg (λ m=>Qc E₁ E₄ m) (aA k j i)) (Qh (Qh z y) x):=by
 apply Km
 . rw[Kf,Kf,Kx (aA k j i),Kf,Kf,B.16];rfl
 . rw[Ke,Ke,Ky (aA k j i),Ke,Ke,C.16];rfl
 . rw[Z7 (aA k j i),Kl,Kl,Kl,Kl,Kf,Ke,G.6,L.6]
   simp only[Md,Mc,Lo,Ln,M4,M3,Mb,L4,L8, L5,K4,Kn]
   grind
lemma L1 {E₁ E₂:Qd G L} {i:Int} (j:Int) (t:Qc E₁ E₂ i):(if j%2=0 then t else Wc t).mu=Qg (B.2 E₁.1 E₂.1 i) j t.mu:=by
 rw[Z3];split<;>rfl
lemma L2 {E₁ E₂:Qd G L} {i:Int} (j:Int) (t:Qc E₁ E₂ i):(if j%2=0 then t else Wc t).nu=Qg (C.2 E₁.2 E₂.2 i) j t.nu:=by
 rw[Z3];split<;>rfl
lemma M9 {E₁ E₂:Qd G L} {i:Int} (j:Int) (t:Qc E₁ E₂ i):(if j%2=0 then t else Wc t).gamma=Qg (D.2 (G.1 E₁.1) (L.1 E₂.2) (i-1)) j t.gamma:=by
 rw[Z3];split<;>rfl
lemma Lz {X Y Z:B.1} {j i:Int} (g:(B.2 Y Z j).1) (f:(B.2 X Y i).1):B.3 (j+i) (B.9 g f)=tr B (by omega:j+1+i=j+i+1) (B.9 (B.3 j g) f) + Qg (B.2 X Z (j+i+1)) j (tr B (by omega:j+(i+1)=j+i+1) (B.9 g (B.3 i f))) :=
 B.17 g f
lemma L0 {X Y Z:C.1} {j i:Int} (g:(C.2 Y Z j).1) (f:(C.2 X Y i).1):C.3 (j+i) (C.9 g f)=tr C (by omega:j+1+i=j+i+1) (C.9 (C.3 j g) f) + Qg (C.2 X Z (j+i+1)) j (tr C (by omega:j+(i+1)=j+i+1) (C.9 g (C.3 i f))) :=
 C.17 g f
lemma p1f (E₁ E₂ E₃:Qd G L) (j i:Int) (y:Qc E₂ E₃ j) (x:Qc E₁ E₂ i):Qk (j+i) (Qh y x)=Wd (cast (congrArg (λ m=>Qc E₁ E₃ m) (by rw[aA,aG 1 i,<- aA])) (Qh (Qk j y) x))
       (let Bb:=cast (congrArg (λ m=>Qc E₁ E₃ m) (aA j i 1).symm)
                      (Qh y (Qk i x))
        if j%2=0 then Bb else Wc Bb):=by
 apply Km
 . rw[Ms,L1,Kx (by omega:j+1+i=j+i+1),Kx (aA j i 1).symm]
   simp only[Le,Kf];rw[Lz]
 . rw[Mr,L2,Ky (by omega:j+1+i=j+i+1),Ky (aA j i 1).symm]
   simp only[Ld,Ke];rw[L0]
 . rw[Lu,M9,Z7 (by omega:j+1+i=j+i+1), Z7 (aA j i 1).symm]
   simp only[Kq,Kl,Kf,Ke,Le,Ld,K6]
   simp only[Lp,Ku,Mw,Ko,<- G.7,<- L.7,G.6,L.6, Md,Mc,Lo,Ln,Mj,Mi,Mb, L4,L8,Mt,M6,Mz,My,K4,Li,Kn]
   grind
lemma M1 (A:Qq) (a b:A.1) (h:-a+b=0):b=a:=by grind
lemma Nf (A:Qq) (a:A.1):-a+a=0:=by grind
lemma p2b (E₁ E₂:Qd G L) (i:Int) (x:Qc E₁ E₂ i):Qk i x=Qt E₁ E₂ (i+1) ↔ B.3 i x.mu=(B.2 E₁.1 E₂.1 (i+1)).2 ∧ C.3 i x.nu=(C.2 E₁.2 E₂.2 (i+1)).2 ∧ cast (congrArg (λ m=>(D.2 (G.1 E₁.1) (L.1 E₂.2) m).1) (Int.add_sub_cancel i 1).symm) (Qy E₁ E₂ i x.mu x.nu)=cast (congrArg (λ m=>(D.2 (G.1 E₁.1) (L.1 E₂.2) m).1) (by rw[aH,aH,aA, aG (-1) 1,<- aA])) (D.3 (i-1) x.gamma):=by
 constructor
 . intro h;refine ⟨congrArg HfpHom.mu h,congrArg HfpHom.nu h,?_⟩;have hg:=congrArg HfpHom.gamma h;rw[Kq,Ki] at hg;rw[K5,K5]
   . exact M1 _ _ _ hg
   all_goals omega
 . intro ⟨I,J,T⟩;apply Km
   . exact I
   . exact J
   . rw[Kq,Ki];rw[K5,K5] at T
     . rw[T];exact Nf _ _
     all_goals omega
end H3
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section S
variable (A:Qq)
def Kd {n:Nat} (σ:Fin (n+1)->Bool):Fin n->Bool:=λ i=>σ i.succ
def Kb {n:Nat} (a:Bool) (τ:Fin n->Bool):Fin (n+1)->Bool :=
 λ i=>aE (motive:=λ _=>Bool) a τ i
lemma Mn {n:Nat} (σ:Fin (n+1)->Bool):Kb (σ 0) (Kd σ)=σ:=by
 funext i
 cases i using aE with
 | zero=>rfl
 | succ i=>rfl
lemma Lt {n:Nat} (a:Bool) (τ:Fin n->Bool):Kd (Kb a τ)=τ:=rfl
lemma La {n:Nat} (a:Bool) (τ:Fin n->Bool):Kb a τ 0=a:=rfl
lemma Mk {p:Nat} (σ:Fin (p+2)->Bool):Qz 0 σ=Kd σ:=by funext i;show σ (if i.1<0 then _ else _)=σ i.succ;rw[if_neg (Nat.not_lt_zero _)];rfl
lemma M7 {p:Nat} (k:Fin (p+2)) (σ:Fin (p+3)->Bool):Qz k.succ σ=Kb (σ 0) (Qz k (Kd σ)):=by
 funext i
 cases i using aE with
 | zero=>show σ (if (0:Nat)<k.1+1 then _ else _)=σ 0;rw[if_pos (by omega)];rfl
 | succ i =>
   show σ (if i.1+1<k.1+1 then _ else _)=σ (Fin.succ (if i.1<k.1 then _ else _));by_cases h:i.1<k.1
   . rw[if_pos (by omega),if_pos h];rfl
   . rw[if_neg (by omega),if_neg h];rfl
lemma Z2 (n:Nat) (f:Fin (n+1)->A.1):Qf A (n+1) f=f 0 + -Qf A n (λ i=>f i.succ):=rfl
lemma Nq (f:Fin 0->A.1):Qf A 0 f=0:=rfl
lemma Mu (n:Nat) (f g:Fin n->A.1):Qf A n (λ i=>f i+g i)=Qf A n f+Qf A n g:=by
 induction n with
 | zero=>show (0:A.1)=0+0;grind
 | succ n ih=>rw[Z2,Z2,Z2,ih (λ i=>f i.succ) (λ i=>g i.succ)];grind
lemma Mv (n:Nat) (f:Fin n->A.1):Qf A n (λ i => -f i) = -Qf A n f:=by
 induction n with
 | zero=>show (0:A.1) = -0;grind
 | succ n ih=>rw[Z2,Z2,ih (λ i=>f i.succ)];grind
lemma Z8 (n:Nat) (f g:Fin n->A.1) (h:∀ i,f i=g i):Qf A n f=Qf A n g:=by rw[show f=g from funext h]
lemma M2 (n:Nat):Qf A n (λ _=>0)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Z2,ih];grind
lemma Z1 (n:Nat) (c:A.1):Qf A n (λ _=>c)=if n%2=1 then c else 0:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
   rw[Z2,ih];by_cases h:n%2=1
   . rw[if_pos h,if_neg (by omega)];grind
   . rw[if_neg h,if_pos (by omega)];grind
lemma L9 {A':Qq} (G:Qv A A') (n:Nat) (f:Fin n->A.1):G.1 (Qf A n f)=Qf A' n (λ i=>G.1 (f i)):=by
 have gneg:∀ a:A.1,G.1 (-a) = -G.1 a:=by
  intro a;have h:=G.map_add (-a) a;rw[show A.3 (-a) a=A.2 by show -a+a=0;grind,G.map_zero] at h
  have h':(0:A'.1)=G.1 (-a)+G.1 a:=h
  grind
 induction n with
 | zero=>exact G.map_zero
 | succ n ih=>rw[Z2,Z2,<- ih];show G.1 (A.3 _ (A.4 _))=_;rw[G.map_add];show _+G.1 (-_)=_;rw[gneg]
def dd {p:Nat} (e:(Fin (p+1)->Bool)->A.1) (σ:Fin (p+2)->Bool):A.1 :=
 Qf A (p+2) (λ k=>e (Qz k σ))
lemma Kr {p:Nat} (e:(Fin (p+2)->Bool)->A.1) (σ:Fin (p+3)->Bool):dd A e σ=e (Kd σ) + -dd A (λ τ=>e (Kb (σ 0) τ)) (Kd σ):=by
 unfold dd;rw[Z2,Mk];congr 2;apply Z8;intro k;rw[M7]
lemma Kt {p:Nat} (e f:(Fin (p+1)->Bool)->A.1) (σ:Fin (p+2)->Bool):dd A (λ τ=>e τ+f τ) σ=dd A e σ+dd A f σ:=Mu A _ _ _
lemma K2 {p:Nat} (e:(Fin (p+1)->Bool)->A.1) (σ:Fin (p+2)->Bool):dd A (λ τ => -e τ) σ = -dd A e σ:=Mv A _ _
lemma Ll {p:Nat} (e f:(Fin (p+1)->Bool)->A.1) (h:∀ τ,e τ=f τ) (σ:Fin (p+2)->Bool):dd A e σ=dd A f σ:=by rw[show e=f from funext h]
lemma K1:∀ (p:Nat) (e:(Fin (p+1)->Bool)->A.1) (σ:Fin (p+3)->Bool), dd A (dd A e) σ=0
 | 0,e,σ=>by
  rw[Kr];have I:∀ τ:Fin 2->Bool,dd A e τ=e (Kd τ) + -e (Qz 1 τ):=by intro τ;unfold dd;rw[Z2,Z2,Mk];show _ + -(e _ + -0)=_;grind
  have J:(λ τ=>dd A e (Kb (σ 0) τ))=λ τ=>e τ + -e (λ _=>σ 0):=by
   funext τ;rw[I,Lt]
   have:Qz 1 (Kb (σ 0) τ)=λ _=>σ 0:=by
    funext i;rcases i with ⟨_|_,F⟩
    . rfl
    . omega
   rw[this]
  rw[J,Kt,K2,I];have T:dd A (λ _:Fin 1->Bool=>e (λ _=>σ 0)) (Kd σ)=0:=by unfold dd;rw[Z1,if_neg (by decide)]
  rw[T]
  grind
 | p+1,e,σ=>by
  rw[Kr]
  have h:(λ τ=>dd A e (Kb (σ 0) τ)) =
      λ τ=>e τ + -dd A (λ ρ=>e (Kb (σ 0) ρ)) τ:=by
    funext τ;rw[Kr,Lt,La]
  rw[h,Kt,K2,K1 p (λ ρ=>e (Kb (σ 0) ρ))]
  grind
end S
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section CE
variable {B C D:Qq} (G:Qv B D) (L:Qv C D)
lemma cone {p:Nat} (e:(Fin (p+2)->Bool)->D.1) (σ:Fin (p+2)->Bool):dd D (λ τ=>e (Kb false τ)) σ=e σ + -dd D e (Kb false σ):=by
 rw[Kr D e (Kb false σ),Lt,La];grind
lemma Lb:∀ (n:Nat) (τ:Fin n->Bool),Qo n τ=true↔τ=λ _=>false
  | 0,τ=>⟨λ _=>funext λ i=>i.elim0,λ _=>rfl⟩
  | n+1,τ=>by
   show ((!(τ ⟨0,aF n⟩)) && Qo n (λ i=>τ i.succ))=true↔_
   rw[aI,Lb n];constructor
   . intro ⟨I,J⟩;rw[<- Mn τ];funext i
     cases i using aE with
     | zero =>
       show τ 0=false;have he:τ ⟨0,aF n⟩=false:=by revert I;cases τ ⟨0,aF n⟩<;>simp
       exact he
     | succ i=>exact congrFun J i
   . intro h;subst h;exact ⟨rfl,rfl⟩
lemma Z9:∀ (n:Nat) (τ:Fin n->Bool),Qm n τ=true↔τ=λ _=>true
  | 0,τ=>⟨λ _=>funext λ i=>i.elim0,λ _=>rfl⟩
  | n+1,τ=>by
   show (τ ⟨0,aF n⟩ && Qm n (λ i=>τ i.succ))=true↔_
   rw[aI,Z9 n];constructor
   . intro ⟨I,J⟩;rw[<- Mn τ];funext i
     cases i using aE with
     | zero=>exact I
     | succ i=>exact congrFun J i
   . intro h;subst h;exact ⟨rfl,rfl⟩
lemma Z6 {p:Nat} (k:Fin (p+2)) (b:Bool):Qz k (λ _:Fin (p+2)=>b)=λ _=>b:=rfl
lemma Ne (n:Nat):Qm (n+1) (λ _=>false)=false:=rfl
lemma Nd (n:Nat):Qo (n+1) (λ _=>true)=false:=rfl
lemma Z5 {p:Nat} (x:Qb B C D p):Qa G L x (λ _=>false)=G.1 x.1:=by unfold Qa;rw[if_pos ((Lb _ _).2 rfl)]
lemma Kk {p:Nat} (x:Qb B C D p):Qa G L x (λ _=>true)=L.1 x.2:=by unfold Qa;rw[if_neg (by rw[Nd];decide),if_pos ((Z9 _ _).2 rfl)]
lemma Kj {p:Nat} (x:Qb B C D p) (τ:Fin (p+1)->Bool) (I:τ≠λ _=>false) (J:τ≠λ _=>true):Qa G L x τ=x.3 τ:=by
  unfold Qa;rw[if_neg (λ h=>I ((Lb _ _).1 h)),if_neg (λ h=>J ((Z9 _ _).1 h))]
lemma Lj {p:Nat} (x:Qb B C D p) (τ:Fin (p+2)->Bool):Qa G L (Qe G L p x) τ=dd D (Qa G L x) τ:=by
 by_cases I:τ=λ _=>false
 . subst I;rw[Z5];show G.1 (Qf B (p+2) (λ _=>x.1))=_
   rw[L9];unfold dd;apply Z8;intro k;rw[Z6,Z5]
 . by_cases J:τ=λ _=>true
   . subst J;rw[Kk];show L.1 (Qf C (p+2) (λ _=>x.2))=_
     rw[L9];unfold dd;apply Z8;intro k;rw[Z6,Kk]
   . rw[Kj G L _ τ I J];show (if Qo (p+2) τ || Qm (p+2) τ then D.2 else _)=_;rw[if_neg]
     . rfl
     . intro h
       cases hf:Qo (p+2) τ
       . cases ht:Qm (p+2) τ
         . rw[hf,ht] at h;cases h
         . exact J ((Z9 _ _).1 ht)
       . exact I ((Lb _ _).1 hf)
lemma Kp {p:Nat} {x y:Qb B C D p} (I:x.1=y.1) (J:x.2=y.2) (T:∀ σ,x.3 σ=y.3 σ):x=y:=by
 cases x;cases y
 simp only at I J;subst I J;have:(λ σ=>_)=_:=funext T
 subst this;rfl
lemma Lq {p:Nat} (x:Qb B C D p) (σ:Fin (p+2)->Bool) (I:σ≠λ _=>false) (J:σ≠λ _=>true):(Qe G L p x).3 σ=dd D (Qa G L x) σ:=by
  rw[<- Kj G L _ σ I J,Lj]
lemma p3a (p:Nat) (x:Qb B C D p):Qe G L (p+1) (Qe G L p x)=Qr B C D (p+2):=by
 apply Kp
 . show Qf B (p+3) (λ _=>Qf B (p+2) (λ _=>x.1))=B.2
   rw[Z1,Z1];by_cases h:(p+3)%2=1
   . rw[if_pos h,if_neg (by omega)];rfl
   . rw[if_neg h];rfl
 . show Qf C (p+3) (λ _=>Qf C (p+2) (λ _=>x.2))=C.2
   rw[Z1,Z1];by_cases h:(p+3)%2=1
   . rw[if_pos h,if_neg (by omega)];rfl
   . rw[if_neg h];rfl
 . intro σ;show (if Qo (p+3) σ || Qm (p+3) σ then D.2 else _)=D.2
   split
   . rfl
   . show dd D (Qa G L (Qe G L p x)) σ=0;rw[Ll D _ _ (Lj G L x) σ,K1]
end CE
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section CE2
variable {B C D:Qq} (G:Qv B D) (L:Qv C D)
lemma M5 {p:Nat} (x:Qb B C D p) (τ:Fin (p+1)->Bool):Qa G L x τ=Qa G L ⟨x.1,x.2,λ _=>D.2,rfl,rfl⟩ τ+x.3 τ:=by
 by_cases I:τ=λ _=>false
 . subst I;rw[Z5,Z5,x.4];show _=_+0;grind
 . by_cases J:τ=λ _=>true
   . subst J;rw[Kk,Kk,x.5];show _=_+0;grind
   . rw[Kj G L _ τ I J,Kj G L _ τ I J];show _=0+_;grind
lemma Mx {p:Nat} (τ:Fin (p+1)->Bool):Qa G L (Qr B C D p) τ=0:=by
 unfold Qa
 split
 . exact G.map_zero
 . split
   . exact L.map_zero
   . rfl
lemma K0 {A A':Qq} (H:Qv A A'):H.1 0=0:=H.map_zero
lemma p3e (p:Nat) (x:Qb B C D (p+2)) (q:Qe G L (p+2) x=Qr B C D (p+3)):∃ y:Qb B C D (p+1),Qe G L (p+1) y=x:=by
 have r:Qf B (p+4) (λ _=>x.1)=0:=congrArg Qx q
 have P:Qf C (p+4) (λ _=>x.2)=0:=congrArg Qw q
 rw[Z1] at r P;let y0:Qb B C D (p+1):=⟨x.1,x.2,λ _=>D.2,rfl,rfl⟩
 let e:(Fin (p+3)->Bool)->D.1:=λ σ=>Qa G L x σ + -dd D (Qa G L y0) σ
 have dconst:∀ (b:Bool) (c:D.1) (R:Qa G L y0 (λ _=>b)=c),
     dd D (Qa G L y0) (λ _=>b)=if (p+3)%2=1 then c else 0:=by
   intro b c R;unfold dd;rw[Z8 D _ _ (λ _=>c) (λ k=>by rw[Z6,R]),Z1]
 have E1F:e (λ _=>false)=0:=by
  show Qa G L x _ + -dd D (Qa G L y0) _=0;rw[dconst false (G.1 x.1) (Z5 G L y0),Z5];by_cases h:(p+3)%2=1
  . rw[if_pos h];grind
  . rw[if_neg h];rw[if_pos (by omega)] at r
    rw[show x.1=0 from r,K0];grind
 have E1T:e (λ _=>true)=0:=by
  show Qa G L x _ + -dd D (Qa G L y0) _=0;rw[dconst true (L.1 x.2) (Kk G L y0),Kk];by_cases h:(p+3)%2=1
  . rw[if_pos h];grind
  . rw[if_neg h];rw[if_pos (by omega)] at P
    rw[show x.2=0 from P,K0];grind
 have E2:∀ σ,dd D e σ=0:=by
  intro σ;show dd D (λ τ=>Qa G L x τ + -dd D (Qa G L y0) τ) σ=0
  rw[Kt,K2,K1,<- Lj,q,Mx];grind
 let f0:(Fin (p+2)->Bool)->D.1:=λ τ=>e (Kb false τ)
 have ha:∀ σ,dd D f0 σ=e σ:=by
  intro σ;show dd D (λ τ=>e (Kb false τ)) σ=_
  rw[cone,E2];grind
 let w:=f0 (λ _=>true)
 let k:(Fin (p+1)->Bool)->D.1:=λ ρ=>if Qm (p+1) ρ then w else 0
 let f:(Fin (p+2)->Bool)->D.1:=λ τ=>f0 τ + -dd D k τ
 have kF:∀ c,dd D k (λ _=>false)=c->c=0:=by
  intro c R;rw[<- R];unfold dd;rw[Z8 D _ _ (λ _=>0) (λ j=>by rw[Z6];show (if Qm (p+1) _ then w else 0)=0;rw[Ne];rfl),M2]
 have fF:f (λ _=>false)=D.2:=by
  show f0 _ + -dd D k _=0;rw[kF _ rfl];show e (Kb false λ _=>false) + -0=0
  rw[show Kb false (λ _:Fin (p+2)=>false)=λ _=>false from by funext i;cases i using aE<;>rfl,E1F]
  grind
 have hw:(p+2)%2=0->w=0:=by
  intro hp;have I:=ha (λ _=>true)
  unfold dd at I;rw[Z8 D _ _ (λ _=>w) (λ j=>by rw[Z6]),Z1,if_pos (by omega),E1T] at I
  exact I
 have fT:f (λ _=>true)=D.2:=by
  show f0 _ + -dd D k _=0
  have:dd D k (λ _=>true)=if (p+2)%2=1 then w else 0:=by unfold dd;rw[Z8 D _ _ (λ _=>w) (λ j=>by rw[Z6];show (if Qm (p+1) _ then w else 0)=w;rw[if_pos ((Z9 _ _).2 rfl)]),Z1]
  rw[this];by_cases h:(p+2)%2=1
  . rw[if_pos h];show w + -w=0;grind
  . rw[if_neg h];show w + -0=0;rw[hw (by omega)];grind
 refine ⟨⟨x.1,x.2,f,fF,fT⟩,?_⟩;apply Kp
 . show Qf B (p+3) (λ _=>x.1)=x.1
   rw[Z1];by_cases h:(p+3)%2=1
   . rw[if_pos h]
   . rw[if_neg h];rw[if_pos (by omega)] at r;exact r.symm
 . show Qf C (p+3) (λ _=>x.2)=x.2
   rw[Z1];by_cases h:(p+3)%2=1
   . rw[if_pos h]
   . rw[if_neg h];rw[if_pos (by omega)] at P;exact P.symm
 . intro σ;by_cases I:σ=λ _=>false
   . subst I;rw[(Qe G L (p+1) _).4,x.4]
   . by_cases J:σ=λ _=>true
     . subst J;rw[(Qe G L (p+1) _).5,x.5]
     . rw[Lq G L _ σ I J,Ll D _ _ (M5 G L _) σ,Kt];show dd D (Qa G L y0) σ+dd D (λ τ=>f0 τ + -dd D k τ) σ=x.3 σ
       rw[Kt,K2,K1,ha];show dd D (Qa G L y0) σ+((Qa G L x σ + -dd D (Qa G L y0) σ) + -0)=_;rw[Kj G L x σ I J]
       grind
end CE2
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section SM
variable {B C D:Qq} (G:Qv B D) (L:Qv C D)
def s2 (a b:Bool):Fin 2->Bool:=λ i=>if i.1=0 then a else b
def s3 (a b c:Bool):Fin 3->Bool:=λ i=>if i.1=0 then a else if i.1=1 then b else c
lemma K3 (σ:Fin 2->Bool):σ=s2 (σ 0) (σ 1):=by
 funext i;rcases i with ⟨_|_|_,F⟩
 . rfl
 . rfl
 . omega
lemma Ni (σ:Fin 3->Bool):σ=s3 (σ 0) (σ 1) (σ 2):=by
 funext i;rcases i with ⟨_|_|_|_,F⟩
 . rfl
 . rfl
 . rfl
 . omega
lemma Ks {p:Nat} (x:Qb B C D p) (c:Bool):Qa G L x (λ _=>c)=if c then L.1 x.2 else G.1 x.1:=by
 cases c
 . rw[Z5];rfl
 . rw[Kk];rfl
lemma Lv (a b:Bool):Qz 0 (s2 a b)=λ _=>b:=by
 funext i;rcases i with ⟨_|_,F⟩
 . rfl
 . omega
lemma Lw (a b:Bool):Qz 1 (s2 a b)=λ _=>a:=by
 funext i;rcases i with ⟨_|_,F⟩
 . rfl
 . omega
lemma Lf (e:(Fin 1->Bool)->D.1) (a b:Bool):dd D e (s2 a b)=e (λ _=>b) + -e (λ _=>a):=by
 unfold dd;rw[Z2,Z2];show e (Qz 0 (s2 a b)) + -(e (Qz 1 (s2 a b)) + -0)=_;rw[Lv,Lw];grind
lemma K7 (a b:Bool) (h:a≠b):s2 a b≠λ _=>false:=by intro e;have e0:=congrFun e 0;have e1:=congrFun e 1;apply h;cases a<;>cases b<;>simp_all [s2]
lemma K8 (a b:Bool) (h:a≠b):s2 a b≠λ _=>true:=by intro e;have e0:=congrFun e 0;have e1:=congrFun e 1;apply h;cases a<;>cases b<;>simp_all [s2]
lemma Kv (a:Bool):s2 a a=λ _=>a:=by funext i;show (if i.1=0 then a else a)=a;split<;>rfl
lemma Lh (x:Qb B C D 0) (a b:Bool):(Qe G L 0 x).3 (s2 a b)=if a=b then 0 else Qa G L x (λ _=>b) + -Qa G L x (λ _=>a):=by
 by_cases h:a=b
 . subst h;rw[if_pos rfl,Kv]
   cases a
   . exact (Qe G L 0 x).4
   . exact (Qe G L 0 x).5
 . rw[if_neg h,Lq G L x _ (K7 a b h) (K8 a b h),Lf]
lemma Lx (a b:Bool):s2 a b 0=a:=rfl
lemma Ly (a b:Bool):s2 a b 1=b:=rfl
lemma L7 (a:Bool) (τ:Fin 1->Bool):Kb a τ 1=τ 0:=rfl
lemma Mm (d:D.1) (a b:Bool):(Qj (B:=B) (C:=C) d).3 (s2 a b)=if a=b then 0 else if a then d else -d:=by
 cases a<;>cases b<;>rfl
lemma Lc:Qs=s2 true false:=by
 funext i;rcases i with ⟨_|_|_,F⟩
 . rfl
 . rfl
 . omega
lemma p3b1 (x:Qb B C D 0):Ql (Qe G L 0 x)=Qn G L (Qp x):=by
 show (Qe G L 0 x).3 Qs=_;rw[Lc,Lh,if_neg (by decide),Ks,Ks]
 rfl
lemma K9 (A:Qq) (c:A.1):Qf A 2 (λ _=>c)=A.2:=by rw[Z1,if_neg (by decide)];rfl
lemma p3b2 (bc:B.1 × C.1):Qp (Qu (D:=D) bc)=bc ∧ Qe G L 0 (Qu (D:=D) bc)=Qj (Qn G L bc):=by
 refine ⟨rfl,?_⟩;apply Kp
 . exact K9 B _
 . exact K9 C _
 . intro σ;rw[K3 σ,Lh,Mm,Ks,Ks]
   generalize σ 0=a
   generalize σ 1=b
   have u:(Qu (D:=D) bc).1=bc.1:=rfl;have v:(Qu (D:=D) bc).2=bc.2:=rfl;have t:Qn G L bc=G.1 bc.1 + -L.1 bc.2:=rfl;rw[u,v,t]
   cases a<;>cases b<;>simp<;>grind
lemma M8 (d:D.1) (a b:Bool):Qa G L (Qj (B:=B) (C:=C) d) (s2 a b)=if a=b then 0 else if a then d else -d:=by
 by_cases h:a=b
 . subst h;rw[if_pos rfl,Kv]
   cases a
   . rw[Z5];exact G.map_zero
   . rw[Kk];exact L.map_zero
 . rw[if_neg h,Kj G L _ _ (K7 a b h) (K8 a b h)]
   cases a<;>cases b
   . exact absurd rfl h
   . rfl
   . rfl
   . exact absurd rfl h
lemma p3b3 (d:D.1):Ql (Qj (B:=B) (C:=C) d)=d ∧ Qe G L 1 (Qj (B:=B) (C:=C) d)=Qr B C D 2:=by
 refine ⟨rfl,?_⟩;apply Kp
 . show Qf B 3 (λ _=>B.2)=B.2
   rw[Z1,if_pos (by decide)]
 . show Qf C 3 (λ _=>C.2)=C.2
   rw[Z1,if_pos (by decide)]
 . intro σ;show (if Qo 3 σ || Qm 3 σ then D.2 else _)=D.2
   split
   . rfl
   . show dd D (Qa G L (Qj (B:=B) (C:=C) d)) σ=0;rw[Kr]
     have I:∀ τ:Fin 2->Bool,Qa G L (Qj (B:=B) (C:=C) d) τ =
         if τ 0=τ 1 then 0 else if τ 0 then d else -d:=by
       intro τ;rw[K3 τ,M8];rfl
     rw[Ll D _ _ (λ τ=>I (Kb (σ 0) τ)),I]
     have hs:Kd σ=s2 (σ 1) (σ 2):=by
      funext i;rcases i with ⟨_|_|_,F⟩
      . rfl
      . rfl
      . omega
     rw[hs,Lf,Lx,Ly,La,La,L7,L7]
     generalize σ 0=a
     generalize σ 1=b
     generalize σ 2=c
     cases a<;>cases b<;>cases c<;>simp<;>grind
end SM
end OMA.mo_512149_proof
namespace OMA.mo_512149_proof
open OMA.S_mo_512149
section SM2
variable {B C D:Qq} (G:Qv B D) (L:Qv C D)
lemma p3c (x:Qb B C D 0):Qe G L 0 x=Qr B C D 1↔Qn G L (Qp x)=D.2:=by
 constructor
 . intro h;rw[<- p3b1 G L x,h];rfl
 . intro h;have h':G.1 x.1 + -L.1 x.2=0:=h;apply Kp
   . exact K9 B _
   . exact K9 C _
   . intro σ;rw[K3 σ,Lh,Ks,Ks];show _=(0:D.1)
     generalize σ 0=a
     generalize σ 1=b
     cases a<;>cases b<;>simp<;>grind
lemma Me (a b:Bool):Kb a (λ _:Fin 1=>b)=s2 a b:=by
 funext i;rcases i with ⟨_|_|_,F⟩
 . rfl
 . rfl
 . omega
lemma p3d (x:Qb B C D 1) (q:Qe G L 1 x=Qr B C D 2):x=Qj (Ql x) ∧ ((∃ bc:B.1 × C.1,Qn G L bc=Ql x) ↔ (∃ y:Qb B C D 0,Qe G L 0 y=x)):=by
 have r:Qf B 3 (λ _=>x.1)=B.2:=congrArg Qx q
 have P:Qf C 3 (λ _=>x.2)=C.2:=congrArg Qw q
 rw[Z1,if_pos (by decide)] at r P
 have hm:(Qe G L 1 x).3 (s3 false true false)=D.2:=by rw[q];rfl
 have hb:s3 false true false≠λ _=>false:=λ e=>by have:=congrFun e 1;cases this
 have hd:s3 false true false≠λ _=>true:=λ e=>by have:=congrFun e 0;cases this
 rw[Lq G L x _ hb hd,Kr] at hm
 have hs:Kd (s3 false true false)=s2 true false:=by
  funext i;rcases i with ⟨_|_|_,F⟩
  . rfl
  . rfl
  . omega
 rw[hs,Lf,Me,Me] at hm
 have e1:Qa G L x (s2 true false)=x.3 (s2 true false) :=
   Kj G L x _ (K7 true false (by decide)) (K8 true false (by decide))
 have e2:Qa G L x (s2 false true)=x.3 (s2 false true) :=
   Kj G L x _ (K7 false true (by decide)) (K8 false true (by decide))
 have e3:Qa G L x (s2 false false)=0:=by rw[Kv,Z5,r];exact G.map_zero
 have s3_0:s3 false true false 0=false:=rfl;rw[s3_0,e1,e2,e3] at hm
 have hh:x.3 (s2 false true) = -x.3 (s2 true false):=by
  have:x.3 (s2 true false) + -(0 + -x.3 (s2 false true))=0:=hm
  grind
 have part1:x=Qj (Ql x):=by
  apply Kp
  . exact r
  . exact P
  . intro σ;rw[K3 σ,Mm];show x.3 _=if _ then 0 else if _ then x.3 Qs else _;rw[Lc]
    generalize σ 0=a
    generalize σ 1=b
    cases a<;>cases b
    . rw[Kv];exact x.4
    . rw[hh,if_neg (by decide),if_neg (by decide)]
      show -x.3 (s2 true false) = -x.3 Qs;rw[Lc]
    . rw[if_neg (by decide),if_pos rfl]
      try (show x.3 (s2 true false)=x.3 Qs;rw[Lc])
    . rw[Kv];exact x.5
 refine ⟨part1,⟨?_,?_⟩⟩
 . intro ⟨bc,hl⟩;refine ⟨Qu bc,?_⟩;rw[(p3b2 G L bc).2,hl,<- part1]
 . intro ⟨y,hy⟩;refine ⟨Qp y,?_⟩;rw[<- p3b1 G L y,hy]
end SM2
end OMA.mo_512149_proof
theorem OMA.solution : type_of% @OMA.S_mo_512149.main := ⟨λ _ _ _ _ _=>⟨λ E₁ E₂ i x=>OMA.mo_512149_proof.p1a E₁ E₂ i x, λ E=>OMA.mo_512149_proof.p1b E, λ E₁ E₂ i x=>OMA.mo_512149_proof.p1c E₁ E₂ i x, λ E₁ E₂ i x=>OMA.mo_512149_proof.p1d E₁ E₂ i x, λ E₁ E₂ E₃ E₄ k j i z y x=>OMA.mo_512149_proof.p1e E₁ E₂ E₃ E₄ k j i z y x, λ E₁ E₂ E₃ j i y x=>OMA.mo_512149_proof.p1f E₁ E₂ E₃ j i y x⟩, λ _ _ _ _ _ E₁ E₂ i=>⟨λ mu nu=>OMA.mo_512149_proof.phi_diff E₁ E₂ i mu nu, λ x=>OMA.mo_512149_proof.p2b E₁ E₂ i x⟩, λ _ _ _ G L=>⟨λ p x=>OMA.mo_512149_proof.p3a G L p x, λ x=>OMA.mo_512149_proof.p3b1 G L x, λ bc=>OMA.mo_512149_proof.p3b2 G L bc, λ d=>OMA.mo_512149_proof.p3b3 G L d, λ x=>OMA.mo_512149_proof.p3c G L x, λ x q=>OMA.mo_512149_proof.p3d G L x q, λ p x q=>OMA.mo_512149_proof.p3e G L p x q⟩⟩
