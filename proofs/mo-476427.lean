import OMAStatements.S_mo_476427

noncomputable section
open Classical renaming choose_spec → aC,choose → aF
open Quotient renaming inductionOn → aA,mk → aD,sound → aE,lift → aG,exact → aH
open Subtype renaming ext → aB
open OMA.S_mo_476427 renaming CommRing → Qu,cechCochain → Qa,faceSimplex → Qb,cechDiff → Qc,CoverSheaf → Qd,altSign → Qe,CechCocycle → Qf,StrictMonoFin → Qg,CoverSheafHom → Qh,cechSetoid → Qi,cechH → Qj,AbGroup → Qk,altSum → Ql,AbIso → Qm,PolyNonpos → Qn,PolyNonneg → Qo,cechDiffP1 → Qp,FinSuppInt → Qq,AbHom → Qr

namespace P476
open OMA.S_mo_476427
section R
variable (A:Qu)
lemma Z5 (a:A.1):A.4 a A.2=a:=by rw[A.add_comm,A.zero_add]
lemma Mi (a:A.1):A.4 a (A.5 a)=A.2:=by rw[A.add_comm,A.add_left_neg]
lemma Z7:A.5 A.2=A.2:=by have h:=A.add_left_neg A.2;rw[Z5] at h;exact h
lemma Lz (a b:A.1) (h:A.4 a (A.5 b)=A.2):a=b:=by
 have L:A.4 (A.4 a (A.5 b)) b=A.4 A.2 b:=by rw[h]
 rw[A.add_assoc,A.add_left_neg,Z5,A.zero_add] at L;exact L
lemma Ld (a:A.1):A.5 (A.5 a)=a:=by have h:=Lz A (A.5 (A.5 a)) a;exact h (A.add_left_neg (A.5 a))
lemma Mj (a b:A.1) (h:A.5 a=A.5 b):a=b:=by rw[<- Ld A a,h,Ld]
lemma Lh (a:A.1):A.4 A.2 (A.5 (A.5 a))=a:=by rw[A.zero_add,Ld]
end R
lemma Kl (A:Qu) (d:Int) (f:Qo A) (g:Qn A) (k:Int):(Qp A d f g).1 k=A.4 (g.1.1 (k-d)) (A.5 (f.1.1 k)):=rfl
lemma K2 (A:Qu) (h₁ h₂:Qq A) (h:∀ k,h₁.1 k=h₂.1 k):h₁=h₂:=aB (funext h)
lemma Lm (A:Qu) (f₁ f₂:Qo A) (h:∀ k,f₁.1.1 k=f₂.1.1 k):f₁=f₂:=aB (aB (funext h))
lemma Ln (A:Qu) (f₁ f₂:Qn A) (h:∀ k,f₁.1.1 k=f₂.1.1 k):f₁=f₂:=aB (aB (funext h))
def Ko (A:Qu) (u:Int->A.1) (N:Nat) (S:∀ k:Int,k < -(N:Int)∨(N:Int)<k->u k=A.2):Qo A :=
 ⟨⟨λ k=>if 0<=k then u k else A.2,⟨N,λ k J=>by
    by_cases h:0<=k
    . simp only[if_pos h];exact S k J
    . simp only[if_neg h]⟩⟩,
  λ k J=>by
   have:¬ 0<=k:=by omega
   simp only[if_neg this]⟩
def Kp (A:Qu) (u:Int->A.1) (N:Nat) (S:∀ k:Int,k < -(N:Int)∨(N:Int)<k->u k=A.2):Qn A :=
 ⟨⟨λ k=>if k<=0 then u k else A.2,⟨N,λ k J=>by
    by_cases h:k<=0
    . simp only[if_pos h];exact S k J
    . simp only[if_neg h]⟩⟩,
  λ k J=>by
   have:¬ k<=0:=by omega
   simp only[if_neg this]⟩
lemma Kw (A:Qu) (u:Int->A.1) (N:Nat) S (k:Int):(Ko A u N S).1.1 k=if 0<=k then u k else A.2:=rfl
lemma Kx (A:Qu) (u:Int->A.1) (N:Nat) S (k:Int):(Kp A u N S).1.1 k=if k<=0 then u k else A.2:=rfl
lemma Le (A:Qu) (h:Qq A) (s:Int):∃ N:Nat,∀ k:Int,k < -(N:Int)∨(N:Int)<k->h.1 (k+s)=A.2:=by
 obtain ⟨N,S⟩:=h.2;refine ⟨N+s.natAbs,λ k J=>S _ (by omega)⟩
lemma Lb (A:Qu) (h:Qq A):∃ N:Nat,∀ k:Int,k < -(N:Int)∨(N:Int)<k->A.5 (h.1 k)=A.2:=by
 obtain ⟨N,S⟩:=h.2;exact ⟨N,λ k J=>by rw[S k J,Z7]⟩
lemma Lr (A:Qu) (d:Int) (hd:d<0) (f₁ f₂:Qo A) (g₁ g₂:Qn A) (h:Qp A d f₁ g₁=Qp A d f₂ g₂):f₁=f₂∧g₁=g₂:=by
 have J:∀ k,A.4 (g₁.1.1 (k-d)) (A.5 (f₁.1.1 k)) =
     A.4 (g₂.1.1 (k-d)) (A.5 (f₂.1.1 k)):=λ k=>by
   rw[<- Kl,<- Kl,h]
 constructor
 . apply Lm;intro k;by_cases hk0:0<=k
   . have e:=J k;rw[g₁.2 _ (by omega),g₂.2 _ (by omega),A.zero_add,A.zero_add] at e
     exact Mj A _ _ e
   . rw[f₁.2 _ (by omega),f₂.2 _ (by omega)]
 . apply Ln;intro j;by_cases hj:j<=0
   . have e:=J (j+d)
     rw[show j+d-d=j by omega,f₁.2 _ (by omega),f₂.2 _ (by omega),Z7, Z5,Z5] at e
     exact e
   . rw[g₁.2 _ (by omega),g₂.2 _ (by omega)]
end P476
namespace P476A
variable {n:Nat}
open OMA.S_mo_476427
section G
variable (A:Qk)
lemma Z3 (a:A.1):A.3 a A.2=a:=by rw[A.add_comm,A.zero_add]
lemma Z4 (a:A.1):A.3 a (A.4 a)=A.2:=by rw[A.add_comm,A.add_left_neg]
lemma Kn:A.4 A.2=A.2:=by have h:=A.add_left_neg A.2;rw[Z3] at h;exact h
lemma Ky (a b:A.1) (h:A.3 a (A.4 b)=A.2):a=b:=by
 have L:A.3 (A.3 a (A.4 b)) b=A.3 A.2 b:=by rw[h]
 rw[A.add_assoc,A.add_left_neg,Z3,A.zero_add] at L;exact L
lemma Lc (a:A.1):A.4 (A.4 a)=a :=
 Ky A _ _ (A.add_left_neg (A.4 a))
lemma Ly (a b c:A.1):A.3 a (A.3 b c)=A.3 b (A.3 a c):=by rw[<- A.add_assoc,A.add_comm a b,A.add_assoc]
lemma Mh (a b:A.1):A.4 (A.3 a b)=A.3 (A.4 a) (A.4 b):=by
 symm
 apply Ky
 rw[Lc,A.add_assoc,Ly A (A.4 b),<- A.add_assoc,A.add_left_neg, A.zero_add,A.add_left_neg]
lemma Li (a b:A.1) (h:A.3 a b=A.2):A.4 a=b:=by
 have L:A.3 (A.4 a) (A.3 a b)=A.3 (A.4 a) A.2:=by rw[h]
 rw[<- A.add_assoc,A.add_left_neg,A.zero_add,Z3] at L;exact L.symm
lemma L9 (x:A.1):Qe A 0 x=x:=rfl
lemma Ke (k:Nat) (x:A.1):Qe A (k+1) x=A.4 (Qe A k x):=by
 unfold Qe;by_cases h:k%2=0
 . rw[if_pos h,if_neg (by omega)]
 . rw[if_neg h,if_pos (by omega),Lc]
lemma Ll (k:Nat) (x y:A.1):Qe A k (A.3 x y)=A.3 (Qe A k x) (Qe A k y):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw[Ke,Ke,Ke,ih,Mh]
lemma K8 (k:Nat):Qe A k A.2=A.2:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw[Ke,ih,Kn]
lemma K3 (j k:Nat) (x:A.1):Qe A j (Qe A k x)=Qe A (j+k) x:=by
 induction j with
 | zero=>rw[L9,Nat.zero_add]
 | succ j ih=>rw[Ke,ih,show j+1+k=(j+k)+1 by omega,Ke]
lemma Lv (k:Nat) (x:A.1):A.3 (Qe A k x) (Qe A (k+1) x)=A.2:=by
 rw[Ke,Z4]
def Kb (m:Nat) (g:Nat->A.1):A.1:=Ql A m (λ i=>g i.1)
lemma Lt (g:Nat->A.1):Kb A 0 g=A.2:=rfl
lemma Z8 (m:Nat) (g:Nat->A.1):Kb A (m+1) g=A.3 (Kb A m g) (Qe A m (g m)):=rfl
lemma Ks (m:Nat) (f g:Nat->A.1) (h:∀ i,i < m->f i=g i):Kb A m f=Kb A m g:=by
 induction m with
 | zero=>rfl
 | succ m ih=>rw[Z8,Z8,ih (λ i K=>h i (by omega)),h m (by omega)]
lemma Lo (m:Nat) (f g:Nat->A.1):Kb A m (λ i=>A.3 (f i) (g i))=A.3 (Kb A m f) (Kb A m g):=by
 induction m with
 | zero=>exact (A.zero_add A.2).symm
 | succ m ih=>rw[Z8,Z8,Z8,ih,Ll];rw[A.add_assoc,A.add_assoc,Ly A (Kb A m g)]
lemma Me (m j:Nat) (f:Nat->A.1):Kb A m (λ i=>Qe A j (f i))=Qe A j (Kb A m f):=by
 induction m with
 | zero=>exact (K8 A j).symm
 | succ m ih=>rw[Z8,Z8,ih,Ll,K3 A j m,K3 A m j,Nat.add_comm j m]
end G
lemma Lp {A B:Qk} (φ:Qr A B) (m:Nat) (f:Nat->A.1):φ.1 (Kb A m f)=Kb B m (λ i=>φ.1 (f i)):=by
 have hz:φ.1 A.2=B.2:=by
  have h:B.3 (φ.1 A.2) (φ.1 A.2)=φ.1 A.2:=by rw[<- φ.2,A.zero_add]
  have L:B.3 (B.4 (φ.1 A.2)) (B.3 (φ.1 A.2) (φ.1 A.2)) =
      B.3 (B.4 (φ.1 A.2)) (φ.1 A.2):=by rw[h]
  rw[<- B.add_assoc,B.add_left_neg,B.zero_add] at L;exact L
 have hm:∀ a,φ.1 (A.4 a)=B.4 (φ.1 a):=λ a=>by
  symm
  apply Li;rw[<- φ.2,Z4,hz]
 have hE:∀ k a,φ.1 (Qe A k a)=Qe B k (φ.1 a):=λ k a=>by
  induction k with
  | zero=>rfl
  | succ k ih=>rw[Ke,Ke,hm,ih]
 induction m with
 | zero=>exact hz
 | succ m ih=>rw[Z8,Z8,φ.2,ih,hE]
lemma L1 (A:Qk):∀ (m:Nat) (T:Nat->Nat->A.1), (∀ a b,a<=b->b < m->T (b+1) a=T a b)->Kb A (m+1) (λ k=>Kb A m (T k))=A.2:=by
 intro m
 induction m with
 | zero=>intro T _;rw[Z8,Lt,Lt,K8,A.zero_add]
 | succ m ih =>
   intro T hT
   have hA:=
     λ k=>Z8 A m (T k)
   rw[Ks A (m+2) _ (λ k=>A.3 (Kb A m (T k)) (Qe A m (T k m))) (λ k _=>hA k)]
   rw[Lo]
   rw[Z8 A (m+1) (λ k=>Kb A m (T k)), ih T (λ a b Bb W=>hT a b Bb (by omega)),A.zero_add]
   rw[Ks A m (T (m+1)) (λ l=>T l m) (λ l U=>hT l m (by omega) (by omega))]
   rw[Z8 A (m+1),Z8 A m (λ k=>Qe A m (T k m))]
   rw[hT m m (Nat.le_refl m) (by omega)]
   rw[Me];rw[K3 A m m,K3 A (m+1) m,show m+1+m=(m+m)+1 by omega]
   have h2:=
     Lv A (m+m) (T m m)
   rw[A.add_assoc (Qe A m _),h2,Z3,A.add_comm,Lv]
lemma Km (A:Qk):∀ (m:Nat) (f:Fin m->A.1) (g:Nat->A.1), (∀ i (K:i < m),f ⟨i,K⟩=g i)->Ql A m f=Kb A m g:=by
 intro m
 induction m with
 | zero=>intro f g _;rfl
 | succ m ih =>
   intro f g h
   show A.3 (Ql A m (λ j=>f ⟨j.1,by omega⟩)) (Qe A m (f ⟨m,by omega⟩))=A.3 (Kb A m g) (Qe A m (g m))
   rw[ih _ g (λ i K=>h i (by omega)),h m (by omega)]
lemma L4 {p:Nat} (F:Qd n) (c:(Qa F p).1) (X Y:Qg n p) (h:X=Y):@Eq.rec (Qg n p) X (λ x _=>(F.2 x).1) (c X) Y h=c Y:=by
 subst h;rfl
lemma L0 {p:Nat} (F:Qd n) (c:(Qa F p).1) (τ:Qg n (p+2)) (a b:Nat) (ha:a<p+2) (W:b<p+2) (Bb:a<=b):(F.4 ⟨b+1,by omega⟩ τ).1 ((F.4 ⟨a,by omega⟩ (Qb ⟨b+1,by omega⟩ τ)).1 (c (Qb ⟨a,by omega⟩ (Qb ⟨b+1,by omega⟩ τ))))=(F.4 ⟨a,by omega⟩ τ).1 ((F.4 ⟨b,by omega⟩ (Qb ⟨a,by omega⟩ τ)).1 (c (Qb ⟨b,by omega⟩ (Qb ⟨a,by omega⟩ τ)))):=by
 have h:=F.6 τ a b ha W Bb (c _);rw[h];congr 2;exact L4 F c _ _ _
lemma d2 (F:Qd n) (p:Nat) (c:(Qa F p).1):Qc F (p+1) (Qc F p c)=(Qa F (p+2)).2:=by
 funext τ
 let T:Nat->Nat->(F.2 τ).1:=λ k l =>
   if J:k<p+3 then
     if U:l<p+2 then
       (F.4 ⟨k,J⟩ τ).1 ((F.4 ⟨l,U⟩ (Qb ⟨k,J⟩ τ)).1 (c (Qb ⟨l,U⟩ (Qb ⟨k,J⟩ τ))))
     else (F.2 τ).2
   else (F.2 τ).2
 show Ql (F.2 τ) (p+3) (λ k=>(F.4 k τ).1 (Qc F p c (Qb k τ)))=(F.2 τ).2
 rw[Km (F.2 τ) (p+3) _ (λ k=>Kb (F.2 τ) (p+2) (T k))]
 . apply L1;intro a b Bb W;simp only[T]
   rw[dif_pos (show b+1<p+3 by omega),dif_pos (show a<p+2 by omega), dif_pos (show a<p+3 by omega),dif_pos W]
   exact L0 F c τ a b (by omega) W Bb
 . intro k J
   show (F.4 ⟨k,J⟩ τ).1 (Ql (F.2 (Qb ⟨k,J⟩ τ)) (p+2) (λ l=>(F.4 l (Qb ⟨k,J⟩ τ)).1 (c (Qb l (Qb ⟨k,J⟩ τ)))))=_
   rw[Km _ (p+2) _ (λ l=>if U:l<p+2 then
       (F.4 ⟨l,U⟩ (Qb ⟨k,J⟩ τ)).1 (c (Qb ⟨l,U⟩ (Qb ⟨k,J⟩ τ)))
       else (F.2 (Qb ⟨k,J⟩ τ)).2) (λ l U=>by rw[dif_pos U])]
   rw[Lp];apply Ks;intro l U;simp only[T];rw[dif_pos U,dif_pos J,dif_pos U]
lemma Lq (F:Qd n) (c:Qf F 0) (σ:Qg n 1):(F.4 ⟨0,by decide⟩ σ).1 (c.1 (Qb ⟨0,by decide⟩ σ))=(F.4 ⟨1,by decide⟩ σ).1 (c.1 (Qb ⟨1,by decide⟩ σ)):=by
 have h:=congrFun c.2 σ
 have e:(F.2 σ).3 ((F.2 σ).3 (F.2 σ).2
     ((F.4 ⟨0,by decide⟩ σ).1 (c.1 (Qb ⟨0,by decide⟩ σ))))
     ((F.2 σ).4 ((F.4 ⟨1,by decide⟩ σ).1 (c.1 (Qb ⟨1,by decide⟩ σ)))) =
     (F.2 σ).2:=h
 rw[(F.2 σ).zero_add] at e;exact Ky _ _ _ e
def Kd (F:Qd n) (c:Qf F 0):F.1.1 :=
 aF (F.8 c.1 (Lq F c))
lemma Z6 (F:Qd n) (c:Qf F 0) (σ:Qg n 0):(F.3 σ).1 (Kd F c)=c.1 σ :=
 aC (F.8 c.1 (Lq F c)) σ
def zc (F:Qd n) (x:F.1.1):Qf F 0 :=
 ⟨λ σ=>(F.3 σ).1 x,by
  funext σ
  show (F.2 σ).3 ((F.2 σ).3 (F.2 σ).2 ((F.4 ⟨0,by decide⟩ σ).1 ((F.3 (Qb ⟨0,by decide⟩ σ)).1 x))) ((F.2 σ).4 ((F.4 ⟨1,by decide⟩ σ).1 ((F.3 (Qb ⟨1,by decide⟩ σ)).1 x)))=(F.2 σ).2
  rw[F.5 σ x,(F.2 σ).zero_add,Z4]⟩
def Lj (F:Qd n):Qm (Qj F 0) F.1 where
 toHom:={
   toFun:=aG (s:=Qi F 0) (Kd F) (λ c₁ c₂ h=>by
    have h':(Qa F 0).3 c₁.1 ((Qa F 0).4 c₂.1)=(Qa F 0).2:=h;apply F.7;intro σ;rw[Z6,Z6]
    exact Ky _ _ _ (congrFun h' σ))
   map_add:=λ q₁ q₂=>by
    refine aA q₁ fun c₁=>?_
    refine aA q₂ fun c₂=>?_
    apply F.7;intro σ;refine (Z6 F _ σ).trans ?_;rw[(F.3 σ).2]
    exact congr (congrArg (F.2 σ).3 (Z6 F c₁ σ).symm) (Z6 F c₂ σ).symm }
 invHom:={
   toFun:=λ x=>aD (Qi F 0) (zc F x)
   map_add:=λ x y=>by
    congr 1;apply aB;funext σ
    exact (F.3 σ).2 x y }
 left_inv:=λ q=>by
  refine aA q fun c=>?_
  show aD (Qi F 0) (zc F (Kd F c))=aD (Qi F 0) c;congr 1;apply aB;funext σ;exact Z6 F c σ
 right_inv:=λ x=>by show Kd F (zc F x)=x;apply F.7;intro σ;rw[Z6];rfl
end P476A
namespace P476B
variable {n:Nat}
open OMA.S_mo_476427 P476A
def La {A B C:Qk} (e:Qm A B) (f:Qm B C):Qm A C where
 toHom:=⟨λ x=>f.1.1 (e.1.1 x),λ x y=>by rw[e.1.2,f.1.2]⟩
 invHom:=⟨λ z=>e.2.1 (f.2.1 z),λ x y=>by rw[f.2.2,e.2.2]⟩
 left_inv:=λ x=>by show e.2.1 (f.2.1 (f.1.1 (e.1.1 x)))=x;rw[f.left_inv,e.left_inv]
 right_inv:=λ z=>by show f.1.1 (e.1.1 (e.2.1 (f.2.1 z)))=z;rw[e.right_inv,f.right_inv]
def Md {A B:Qk} (e:Qm A B):Qm B A :=
 ⟨e.2,e.1,e.right_inv,e.left_inv⟩
lemma K9 {A B:Qk} (f:Qr A B):f.1 A.2=B.2:=by
 have h:B.3 (f.1 A.2) (f.1 A.2)=B.3 B.2 (f.1 A.2):=by rw[<- f.2,A.zero_add,B.zero_add]
 have L:B.3 (B.3 (f.1 A.2) (f.1 A.2)) (B.4 (f.1 A.2)) =
     B.3 (B.3 B.2 (f.1 A.2)) (B.4 (f.1 A.2)):=by rw[h]
 rw[B.add_assoc,B.add_assoc,Z4,Z3,Z3] at L;exact L
lemma Kj {A B:Qk} (f:Qr A B) (a:A.1):f.1 (A.4 a)=B.4 (f.1 a):=by
 symm
 apply Li;rw[<- f.2,Z4,K9]
def Lu {A B:Qk} (f:Qr A B) (K:∀ x y,f.1 x=f.1 y->x=y)
   (hs:∀ b,∃ a,f.1 a=b):Qm A B where
 toHom:=f
 invHom:=⟨λ b=>aF (hs b),λ x y=>by
  apply K
  rw[f.2,aC (hs x),aC (hs y), aC (hs (B.3 x y))]⟩
 left_inv:=λ x=>K _ _ (aC (hs (f.1 x)))
 right_inv:=λ b=>aC (hs b)
def Ka {F G:Qd n} (φ:Qh F G) (p:Nat) (c:(Qa F p).1):(Qa G p).1 :=
 λ σ=>(φ.2 σ).1 (c σ)
lemma Z9 {F G:Qd n} (φ:Qh F G) (p:Nat) (c:(Qa F p).1):Qc G p (Ka φ p c)=Ka φ (p+1) (Qc F p c):=by
 funext σ
 show Ql (G.2 σ) (p+2) (λ k=>(G.4 k σ).1 ((φ.2 (Qb k σ)).1 (c (Qb k σ))))=(φ.2 σ).1 (Ql (F.2 σ) (p+2) (λ k=>(F.4 k σ).1 (c (Qb k σ))))
 rw[Km _ (p+2) _ (λ k=>if J:k<p+2 then (G.4 ⟨k,J⟩ σ).1 ((φ.2 (Qb ⟨k,J⟩ σ)).1 (c (Qb ⟨k,J⟩ σ))) else (G.2 σ).2) (λ k J=>by rw[dif_pos J]), Km _ (p+2) _ (λ k=>if J:k<p+2 then (F.4 ⟨k,J⟩ σ).1 (c (Qb ⟨k,J⟩ σ)) else (F.2 σ).2) (λ k J=>by rw[dif_pos J]), Lp]
 apply Ks;intro k J;rw[dif_pos J,dif_pos J];exact φ.4 _ _ _
lemma Kt {F G:Qd n} (φ:Qh F G) (p:Nat):Ka φ p (Qa F p).2=(Qa G p).2:=by
 funext σ;exact K9 (φ.2 σ)
lemma Kf {F G:Qd n} (φ:Qh F G) (p:Nat) (a b):Ka φ p ((Qa F p).3 a b)=(Qa G p).3 (Ka φ p a) (Ka φ p b):=by
 funext σ;exact (φ.2 σ).2 _ _
lemma Ki {F G:Qd n} (φ:Qh F G) (p:Nat) (a):Ka φ p ((Qa F p).4 a)=(Qa G p).4 (Ka φ p a):=by
 funext σ;exact Kj (φ.2 σ) _
lemma Lf (F:Qd n) (p:Nat) (z:Qf F (p+1)) (h:aD (Qi F (p+1)) z=(Qj F (p+1)).2):∃ y,Qc F p y=z.1:=by
 have h':=aH h;obtain ⟨y,M⟩:=h';refine ⟨y,?_⟩;rw[M];funext σ;rw[Kn,Z3]
lemma Kg (F:Qd n) (p:Nat) (a b:(Qa F p).1):Qc F p ((Qa F p).3 a b)=(Qa F (p+1)).3 (Qc F p a) (Qc F p b):=by
 funext σ
 show Ql (F.2 σ) (p+2) (λ k=>(F.4 k σ).1 ((F.2 _).3 (a _) (b _)))=(F.2 σ).3 (Ql (F.2 σ) (p+2) (λ k=>(F.4 k σ).1 (a (Qb k σ)))) (Ql (F.2 σ) (p+2) (λ k=>(F.4 k σ).1 (b (Qb k σ))))
 rw[Km _ (p+2) _ (λ k=>if J:k<p+2 then (F.2 σ).3 ((F.4 ⟨k,J⟩ σ).1 (a (Qb ⟨k,J⟩ σ))) ((F.4 ⟨k,J⟩ σ).1 (b (Qb ⟨k,J⟩ σ))) else (F.2 σ).2) (λ k J=>by rw[dif_pos J];exact (F.4 _ σ).2 _ _), Km _ (p+2) _ (λ k=>if J:k<p+2 then
     (F.4 ⟨k,J⟩ σ).1 (a (Qb ⟨k,J⟩ σ)) else (F.2 σ).2)
     (λ k J=>by rw[dif_pos J]),
   Km _ (p+2) _ (λ k=>if J:k<p+2 then
     (F.4 ⟨k,J⟩ σ).1 (b (Qb ⟨k,J⟩ σ)) else (F.2 σ).2)
     (λ k J=>by rw[dif_pos J]),<- Lo]
 apply Ks;intro k J;rw[dif_pos J,dif_pos J,dif_pos J]
lemma Ku (F:Qd n) (p:Nat):Qc F p (Qa F p).2=(Qa F (p+1)).2:=by
 have h:=Kg F p (Qa F p).2 (Qa F p).2;rw[(Qa F p).zero_add] at h
 have L:(Qa F (p+1)).3 (Qc F p (Qa F p).2)
     ((Qa F (p+1)).4 (Qc F p (Qa F p).2)) =
     (Qa F (p+1)).3 ((Qa F (p+1)).3 (Qc F p (Qa F p).2) (Qc F p (Qa F p).2))
     ((Qa F (p+1)).4 (Qc F p (Qa F p).2)):=by rw[<- h]
 rw[(Qa F (p+1)).add_assoc,Z4,Z3] at L;exact L.symm
lemma Kk (F:Qd n) (p:Nat) (a:(Qa F p).1):Qc F p ((Qa F p).4 a)=(Qa F (p+1)).4 (Qc F p a):=by
 symm
 apply Li;rw[<- Kg,Z4,Ku]
structure K5 (F I Q:Qd n) where
 ι:Qh F I
 π:Qh I Q
 acyc:∀ p,∀ x:(Qj I (p+1)).1,x=(Qj I (p+1)).2
 inj:∀ {p} (σ:Qg n p) x y,(ι.2 σ).1 x=(ι.2 σ).1 y->x=y
 exact:∀ {p} (σ:Qg n p) y, (π.2 σ).1 y=(Q.2 σ).2 ↔ ∃ x,(ι.2 σ).1 x=y
 surj:∀ {p} (σ:Qg n p) z,∃ y,(π.2 σ).1 y=z
section SESlemmas
variable {F I Q:Qd n} (E:K5 F I Q)
lemma Ls (p:Nat) (x:(Qa F p).1):Ka E.π p (Ka E.ι p x)=(Qa Q p).2:=by
 funext σ;exact (E.5 σ _).mpr ⟨x σ,rfl⟩
def K0 (p:Nat) (q:(Qa Q p).1):(Qa I p).1 :=
 λ σ=>aF (E.6 σ (q σ))
lemma Kv (p:Nat) (q:(Qa Q p).1):Ka E.π p (K0 E p q)=q:=by funext σ;exact aC (E.6 σ (q σ))
def back (p:Nat) (y:(Qa I p).1)
   (M:Ka E.π p y=(Qa Q p).2):(Qa F p).1 :=
 λ σ=>aF ((E.5 σ (y σ)).mp (congrFun M σ))
lemma Kq (p:Nat) (y:(Qa I p).1) (M):Ka E.ι p (back E p y M)=y:=by funext σ;exact aC ((E.5 σ (y σ)).mp (congrFun M σ))
lemma K4 (p:Nat) (a b:(Qa F p).1) (h:Ka E.ι p a=Ka E.ι p b):a=b:=by funext σ;exact E.4 σ _ _ (congrFun h σ)
lemma Lx (p:Nat) (x:Qf F p):Qc I p (Ka E.ι p x.1)=(Qa I (p+1)).2:=by
 rw[Z9,x.2,Kt]
def Kc (p:Nat) (x:Qf F (p+1)):(Qa I p).1 :=
 aF (Lf I p ⟨Ka E.ι (p+1) x.1,Lx E (p+1) x⟩ (E.3 p _))
lemma Z2 (p:Nat) (x:Qf F (p+1)):Qc I p (Kc E p x)=Ka E.ι (p+1) x.1 :=
 aC (Lf I p ⟨Ka E.ι (p+1) x.1,Lx E (p+1) x⟩ (E.3 p _))
lemma Z1 (p:Nat) (y:(Qa I p).1) (x:(Qa F (p+1)).1) (M:Qc I p y=Ka E.ι (p+1) x):Qc Q p (Ka E.π p y)=(Qa Q (p+1)).2:=by
 rw[Z9,M,Ls]
end SESlemmas
section SES2
variable {F I Q:Qd n} (E:K5 F I Q)
lemma K7 (p:Nat) (x₁ x₂:(Qa F (p+2)).1) (u:(Qa F (p+1)).1) (Z:(Qa F (p+2)).3 x₁ ((Qa F (p+2)).4 x₂)=Qc F (p+1) u) (y₁ y₂:(Qa I (p+1)).1) (h₁:Qc I (p+1) y₁=Ka E.ι (p+2) x₁) (h₂:Qc I (p+1) y₂=Ka E.ι (p+2) x₂):∃ b,Qc Q p b=(Qa Q (p+1)).3 (Ka E.π (p+1) y₁) ((Qa Q (p+1)).4 (Ka E.π (p+1) y₂)):=by
 let GI:=Qa I (p+1);let r:=GI.3 (GI.3 y₁ (GI.4 y₂)) (GI.4 (Ka E.ι (p+1) u))
 have hr:Qc I (p+1) r=(Qa I (p+2)).2:=by
  rw[Kg,Kg,Kk,Kk,h₁,h₂,Z9,<- Ki,<- Kf,<- Ki, <- Kf,Z,Z4,Kt]
 obtain ⟨w,hw⟩:=Lf I p ⟨r,hr⟩ (E.3 p _);refine ⟨Ka E.π p w,?_⟩;rw[Z9,hw,<- Ki,<- Kf];rw[Kf,Ki,Ls,Kn,Z3]
end SES2
def Kr {F:Qd n} {p:Nat} (x₁ x₂:Qf F p):Qf F p :=
 ⟨(Qa F p).3 x₁.1 x₂.1,by rw[Kg,x₁.2,x₂.2,(Qa F (p+1)).zero_add]⟩
section SES3
variable {F I Q:Qd n} (E:K5 F I Q)
def K6 (p:Nat) (x:Qf F (p+2)):(Qj Q (p+1)).1 :=
 aD (Qi Q (p+1)) ⟨Ka E.π (p+1) (Kc E (p+1) x), Z1 E (p+1) _ _ (Z2 E (p+1) x)⟩
lemma Ma (p:Nat) (x₁ x₂:Qf F (p+2)) (u:(Qa F (p+1)).1) (Z:(Qa F (p+2)).3 x₁.1 ((Qa F (p+2)).4 x₂.1)=Qc F (p+1) u):K6 E p x₁=K6 E p x₂:=by
 apply aE;exact K7 E p x₁.1 x₂.1 u Z _ _ (Z2 E (p+1) x₁) (Z2 E (p+1) x₂)
def K1 (p:Nat):Qr (Qj F (p+2)) (Qj Q (p+1)) where
 toFun:=aG (s:=Qi F (p+2)) (K6 E p) (λ x₁ x₂ h=>by
  have ⟨u,Z⟩:=h
  exact Ma E p x₁ x₂ u Z.symm)
 map_add:=λ q₁ q₂=>by
  refine aA q₁ fun x₁=>?_
  refine aA q₂ fun x₂=>?_
  apply aE
  have M:Qc I (p+1) ((Qa I (p+1)).3 (Kc E (p+1) x₁) (Kc E (p+1) x₂)) =
      Ka E.ι (p+2) ((Qa F (p+2)).3 x₁.1 x₂.1):=by
    rw[Kg,Z2,Z2,Kf]
  have ⟨b,W⟩:=K7 E p ((Qa F (p+2)).3 x₁.1 x₂.1)
    ((Qa F (p+2)).3 x₁.1 x₂.1) (Qa F (p+1)).2
    (by rw[Z4,Ku]) _ _
    (Z2 E (p+1) (Kr x₁ x₂)) M
  refine ⟨b,?_⟩;rw[W,Kf];rfl
lemma Mb (p:Nat) (a b:(Qj F (p+2)).1) (h:(K1 E p).1 a=(K1 E p).1 b):a=b:=by
 induction a using aA with
 | h x₁ =>
 induction b using aA with
 | h x₂ =>
 obtain ⟨c,hc⟩:=aH h;let GI:=Qa I (p+1);let c':=K0 E p c;let y₁:=Kc E (p+1) x₁;let y₂:=Kc E (p+1) x₂
 let r:=GI.3 (GI.3 y₁ (GI.4 y₂)) (GI.4 (Qc I p c'))
 have hr:Ka E.π (p+1) r=(Qa Q (p+1)).2:=by rw[Kf,Kf,Ki,Ki,<- Z9,Kv,hc];exact Z4 _ _
 apply aE;refine ⟨back E (p+1) r hr,?_⟩;apply K4 E;rw[<- Z9,Kq]
 rw[Kg,Kg,Kk,Kk,d2,Z2,Z2,Kn,Z3, Kf,Ki]
lemma Mf (p:Nat) (q:(Qj Q (p+1)).1):∃ a,(K1 E p).1 a=q:=by
 refine aA q fun z=>?_
 let y:=K0 E (p+1) z.1;have M:Ka E.π (p+2) (Qc I (p+1) y)=(Qa Q (p+2)).2:=by rw[<- Z9,Kv,z.2]
 let x:=back E (p+2) _ M;have P:Qc F (p+2) x=(Qa F (p+3)).2:=by apply K4 E;rw[<- Z9,Kq,d2,Kt]
 refine ⟨aD _ ⟨x,P⟩,?_⟩;apply aE;have hB:=(Kq E (p+2) _ M).symm
 have ⟨b,W⟩:=K7 E p x x (Qa F (p+1)).2 (by rw[Z4,Ku]) _ _
   (Z2 E (p+1) ⟨x,P⟩) hB
 refine ⟨b,?_⟩;rw[W,Kv]
def L5 (p:Nat):Qm (Qj F (p+2)) (Qj Q (p+1)) :=
 Lu (K1 E p) (Mb E p) (Mf E p)
lemma Lw {G:Qd n} (c:Qf G 0) (s:G.1.1) (h:∀ σ,(G.3 σ).1 s=c.1 σ):Kd G c=s:=by
 apply G.7;intro σ;rw[Z6,h]
lemma L7 (x₁ x₂:(Qa F 1).1) (u:(Qa F 0).1) (Z:(Qa F 1).3 x₁ ((Qa F 1).4 x₂)=Qc F 0 u) (y₁ y₂:(Qa I 0).1) (h₁:Qc I 0 y₁=Ka E.ι 1 x₁) (h₂:Qc I 0 y₂=Ka E.ι 1 x₂):∃ t:I.1.1,∀ σ,(Q.3 σ).1 (E.π.1.1 t)=(Q.2 σ).3 (Ka E.π 0 y₁ σ) ((Q.2 σ).4 (Ka E.π 0 y₂ σ)):=by
 let GI:=Qa I 0;let r:=GI.3 (GI.3 y₁ (GI.4 y₂)) (GI.4 (Ka E.ι 0 u))
 have hr:Qc I 0 r=(Qa I 1).2:=by
  rw[Kg,Kg,Kk,Kk,h₁,h₂,Z9,<- Ki,<- Kf,<- Ki, <- Kf,Z,Z4,Kt]
 refine ⟨Kd I ⟨r,hr⟩,λ σ => ?_⟩
 rw[E.π.3];refine Eq.trans (congrArg (E.π.2 σ).1 (Z6 I ⟨r,hr⟩ σ)) ?_
 show (E.π.2 σ).1 ((I.2 σ).3 ((I.2 σ).3 (y₁ σ) ((I.2 σ).4 (y₂ σ))) ((I.2 σ).4 ((E.ι.2 σ).1 (u σ))))=_
 rw[(E.π.2 σ).2,(E.π.2 σ).2,Kj,Kj, (E.5 σ _).mpr ⟨u σ,rfl⟩,Kn,Z3]
 rfl
variable {X:Qk} (δ₀:Qr Q.1 X)
lemma Lg (O:∀ y,δ₀.1 y=X.2 ↔ ∃ x,E.π.1.1 x=y) (x₁ x₂:Qf F 1) (u:(Qa F 0).1) (Z:(Qa F 1).3 x₁.1 ((Qa F 1).4 x₂.1)=Qc F 0 u) (y₁ y₂:(Qa I 0).1) (h₁:Qc I 0 y₁=Ka E.ι 1 x₁.1) (h₂:Qc I 0 y₂=Ka E.ι 1 x₂.1):δ₀.1 (Kd Q ⟨Ka E.π 0 y₁,Z1 E 0 _ _ h₁⟩)=δ₀.1 (Kd Q ⟨Ka E.π 0 y₂,Z1 E 0 _ _ h₂⟩):=by
 have ⟨t,ht⟩:=L7 E x₁.1 x₂.1 u Z y₁ y₂ h₁ h₂
 have hz:δ₀.1 (Q.1.3 (Kd Q ⟨Ka E.π 0 y₁,Z1 E 0 _ _ h₁⟩)
     (Q.1.4 (Kd Q ⟨Ka E.π 0 y₂,Z1 E 0 _ _ h₂⟩)))=X.2:=by
   apply (O _).mpr;refine ⟨t,?_⟩;apply Q.7;intro σ;rw[ht,(Q.3 σ).2,Kj]
   exact congr (congrArg (Q.2 σ).3 (Z6 Q ⟨Ka E.π 0 y₁,Z1 E 0 _ _ h₁⟩ σ).symm) (congrArg (Q.2 σ).4 (Z6 Q ⟨Ka E.π 0 y₂,Z1 E 0 _ _ h₂⟩ σ).symm)
 rw[δ₀.2,Kj] at hz;exact Ky _ _ _ hz
def Kh (x:Qf F 1):X.1 :=
 δ₀.1 (Kd Q ⟨Ka E.π 0 (Kc E 0 x),Z1 E 0 _ _ (Z2 E 0 x)⟩)
def Kz (O:∀ y,δ₀.1 y=X.2 ↔ ∃ x,E.π.1.1 x=y):Qr (Qj F 1) X where
 toFun:=aG (s:=Qi F 1) (Kh E δ₀) (λ x₁ x₂ h=>by
  have ⟨u,Z⟩:=h
  exact Lg E δ₀ O x₁ x₂ u Z.symm _ _ (Z2 E 0 x₁) (Z2 E 0 x₂))
 map_add:=λ q₁ q₂=>by
  refine aA q₁ fun x₁=>?_
  refine aA q₂ fun x₂=>?_
  have M:Qc I 0 ((Qa I 0).3 (Kc E 0 x₁) (Kc E 0 x₂)) =
      Ka E.ι 1 ((Qa F 1).3 x₁.1 x₂.1):=by
    rw[Kg,Z2,Z2,Kf]
  have e:=Lg E δ₀ O (Kr x₁ x₂) (Kr x₁ x₂) (Qa F 0).2
    (by rw[Z4,Ku]) _ _ (Z2 E 0 (Kr x₁ x₂)) M
  show Kh E δ₀ (Kr x₁ x₂)=X.3 (Kh E δ₀ x₁) (Kh E δ₀ x₂);unfold Kh;rw[e,<- δ₀.2];congr 1;apply Lw;intro σ
  rw[(Q.3 σ).2];refine Eq.trans (congr (congrArg (Q.2 σ).3 (Z6 Q _ σ)) (Z6 Q _ σ)) ?_;exact ((E.π.2 σ).2 _ _).symm
lemma L6 (O:∀ y,δ₀.1 y=X.2 ↔ ∃ x,E.π.1.1 x=y) (a b:(Qj F 1).1) (h:(Kz E δ₀ O).1 a=(Kz E δ₀ O).1 b):a=b:=by
 induction a using aA with
 | h x₁ =>
 induction b using aA with
 | h x₂ =>
 have h':Kh E δ₀ x₁=Kh E δ₀ x₂:=h;unfold Kh at h';let g₁:=Kd Q ⟨Ka E.π 0 (Kc E 0 x₁),Z1 E 0 _ _ (Z2 E 0 x₁)⟩
 let g₂:=Kd Q ⟨Ka E.π 0 (Kc E 0 x₂),Z1 E 0 _ _ (Z2 E 0 x₂)⟩
 have hz:δ₀.1 (Q.1.3 g₁ (Q.1.4 g₂))=X.2:=by rw[δ₀.2,Kj];rw[h'];exact Z4 _ _
 obtain ⟨t,ht⟩:=(O _).mp hz;let GI:=Qa I 0;let r:=GI.3 (GI.3 (Kc E 0 x₁) (GI.4 (Kc E 0 x₂))) (GI.4 (zc I t).1)
 have hr:Ka E.π 0 r=(Qa Q 0).2:=by
  funext σ
  show (E.π.2 σ).1 ((I.2 σ).3 ((I.2 σ).3 (Kc E 0 x₁ σ) ((I.2 σ).4 (Kc E 0 x₂ σ))) ((I.2 σ).4 ((I.3 σ).1 t)))=(Q.2 σ).2
  rw[(E.π.2 σ).2,(E.π.2 σ).2,Kj,Kj,<- E.π.3,ht, (Q.3 σ).2,Kj]
  have e1:(Q.3 σ).1 g₁=(E.π.2 σ).1 (Kc E 0 x₁ σ):=Z6 Q _ σ
  have e2:(Q.3 σ).1 g₂=(E.π.2 σ).1 (Kc E 0 x₂ σ):=Z6 Q _ σ;rw[e1,e2];exact Z4 _ _
 apply aE;refine ⟨back E 0 r hr,?_⟩;apply K4 E;rw[<- Z9,Kq]
 rw[Kg,Kg,Kk,Kk,Z2,Z2,(zc I t).2,Kn,Z3, Kf,Ki]
lemma Mc (O:∀ y,δ₀.1 y=X.2 ↔ ∃ x,E.π.1.1 x=y) (hn:∀ z,∃ y,δ₀.1 y=z) (z:X.1):∃ a,(Kz E δ₀ O).1 a=z:=by
 obtain ⟨s,hs⟩:=hn z;let q:=(zc Q s).1;let y:=K0 E 0 q;have M:Ka E.π 1 (Qc I 0 y)=(Qa Q 1).2:=by rw[<- Z9,Kv];exact (zc Q s).2
 let x:=back E 1 _ M;have P:Qc F 1 x=(Qa F 2).2:=by apply K4 E;rw[<- Z9,Kq,d2,Kt]
 refine ⟨aD _ ⟨x,P⟩,?_⟩;have hB:Qc I 0 y=Ka E.ι 1 x:=(Kq E 1 _ M).symm;show Kh E δ₀ ⟨x,P⟩=z;unfold Kh
 rw[Lg E δ₀ O ⟨x,P⟩ ⟨x,P⟩ (Qa F 0).2 (by rw[Z4,Ku]) _ _ (Z2 E 0 ⟨x,P⟩) hB,<- hs]
 congr 1;apply Lw;intro σ;exact (congrFun (Kv E 0 q) σ).symm
def L2 (O:∀ y,δ₀.1 y=X.2 ↔ ∃ x,E.π.1.1 x=y) (hn:∀ z,∃ y,δ₀.1 y=z):Qm (Qj F 1) X :=
 Lu (Kz E δ₀ O) (L6 E δ₀ O) (Mc E δ₀ O hn)
end SES3
lemma L8 {p:Nat} (σ:Qg n p):∀ i (K:i<p+1),i<=(σ.1 ⟨i,K⟩).val:=by
 intro i
 induction i with
 | zero=>intro _;exact Nat.zero_le _
 | succ i ih =>
   intro K;have L:=ih (by omega)
   have h2:=σ.2 ⟨i,by omega⟩ ⟨i+1,K⟩ (by show i < i+1;omega)
   omega
lemma Mk {p:Nat} (hp:p>n) (σ:Qg n p):False:=by
 have h:=L8 σ p (by omega)
 have h2:=(σ.1 ⟨p,by omega⟩).isLt
 omega
lemma Mg (F:Qd n) (p:Nat) (hp:p>n) (x:(Qj F p).1):x=(Qj F p).2:=by
 refine aA x fun c=>?_
 apply congrArg (aD (Qi F p));apply aB;funext σ;exact (Mk hp σ).elim
def Lk (T:CohomTheory n) {F I Q:T.1} (ι:Qh (T.2 F) (T.2 I)) (π:Qh (T.2 I) (T.2 Q)) (ho:∀ p,∀ x:(Qj (T.2 I) (p+1)).1,x=(Qj (T.2 I) (p+1)).2) (hh:∀ {p} (σ:Qg n p), (∀ x y,(ι.2 σ).1 x=(ι.2 σ).1 y->x=y) ∧ (∀ y,(π.2 σ).1 y=((T.2 Q).2 σ).2 ↔ ∃ x,(ι.2 σ).1 x=y) ∧ (∀ z,∃ y,(π.2 σ).1 y=z)):K5 (T.2 F) (T.2 I) (T.2 Q) where
 ι:=ι
 π:=π
 acyc:=ho
 inj:=λ σ=>(hh σ).1
 exact:=λ σ=>(hh σ).2.1
 surj:=λ σ=>(hh σ).2.2
lemma L3 (T:CohomTheory n):∀ p,∀ F:T.1,T.5 F->Nonempty (Qm (Qj (T.2 F) (p+1)) (T.H (p+1) F)):=by
 intro p
 induction p with
 | zero=>intro F hF;obtain ⟨I,Q,ι,π,_,ho,hh,⟨δ₀,O,hn⟩,_⟩:=T.6 F hF;exact ⟨L2 (Lk T ι π ho hh) δ₀ O hn⟩
 | succ p ih =>
   intro F hF;obtain ⟨I,Q,ι,π,hQ,ho,hh,_,hG⟩:=T.6 F hF;have ⟨e1⟩:=ih Q hQ;have ⟨e2⟩:=hG p
   exact ⟨La (L5 (Lk T ι π ho hh) p) (La e1 e2)⟩
end P476B
open P476 P476A P476B OMA.S_mo_476427 in
theorem OMA.solution : type_of% @OMA.S_mo_476427.main := by
 refine ⟨λ n F=>⟨λ p c=>d2 F p c,⟨Lj F⟩⟩,?_,λ k n m V p hV=>⟨_,hV,(p.2).choose_spec⟩,?_⟩
 . intro n T F hF
   have hC:∀ p:Nat,Nonempty (Qm (Qj (T.2 F) p) (T.H p F)):=by
    intro p
    cases p with
    | zero=>exact ⟨La (Lj _) (Md (T.4 F))⟩
    | succ p=>exact L3 T p F hF
   refine ⟨hC,λ p hp x => ?_⟩
   obtain ⟨e⟩:=hC p;rw[<- e.right_inv x,Mg _ p hp (e.2.1 x)];exact K9 e.1
 . intro A
   refine ⟨⟨λ f₁ g₁ f₂ g₂ h=>Lr A (-1) (by omega) f₁ f₂ g₁ g₂ h,?_⟩, ⟨?_,?_⟩,⟨λ f₁ g₁ f₂ g₂ h=>Lr A (-2) (by omega) f₁ f₂ g₁ g₂ h,?_⟩⟩
   ·
     intro h;obtain ⟨N1,hq⟩:=Lb A h;obtain ⟨N2,hv⟩:=Le A h (-1);refine ⟨Ko A (λ k=>A.5 (h.1 k)) N1 hq,Kp A (λ k=>h.1 (k + -1)) N2 hv,?_⟩
     apply K2;intro k;rw[Kl,Kw,Kx];by_cases J:0<=k
     . rw[if_neg (show ¬ (k - -1<=0) by omega),if_pos J,Lh]
     . rw[if_pos (show k - -1<=0 by omega),if_neg J,Z7,Z5, show k - -1 + -1=k by omega]
   ·
     intro h;have ⟨N1,hq⟩:=Lb A h;have ⟨N2,hv⟩:=Le A h 0
     refine ⟨Ko A (λ k=>if 0<k then A.5 (h.1 k) else A.2) N1 (λ k J=>by
        split
        . exact hq k J
        . rfl),
      Kp A (λ k=>h.1 (k+0)) N2 hv,?_⟩
     apply K2;intro k;rw[Kl,Kw,Kx,show k-0=k by omega]
     by_cases J:0<k
     . rw[if_neg (show ¬ (k<=0) by omega),if_pos (show 0<=k by omega),if_pos J,Lh]
     . rw[if_pos (show k<=0 by omega),show k+0=k by omega]
       by_cases hk0:0<=k
       . rw[if_pos hk0,if_neg J,Z7,Z5]
       . rw[if_neg hk0,Z7,Z5]
   ·
     have hg:∀ a:A.1,∀ k:Int,k < -((0:Nat):Int)∨((0:Nat):Int)<k ->
         (if k=0 then a else A.2)=A.2:=λ a k J=>by
       rw[if_neg (by omega)]
     refine ⟨λ a=>⟨(Ko A (λ k=>if k=0 then a else A.2) 0 (hg a), Kp A (λ k=>if k=0 then a else A.2) 0 (hg a)),?_⟩, λ x=>x.1.1.1.1 0,?_,?_⟩
     . apply K2;intro k;show A.4 ((Kp A _ 0 (hg a)).1.1 (k-0)) (A.5 ((Ko A _ 0 (hg a)).1.1 k))=A.2;rw[Kw,Kx,show k-0=k by omega]
       by_cases J:k=0
       . subst J;simp only[if_pos (show (0:Int)<=0 by omega)]
         exact Mi A a
       . rw[if_neg J]
         split
         . split
           . rw[Z7,Z5]
           . rw[Z7,Z5]
         . split
           . rw[Z7,Z5]
           . rw[Z7,Z5]
     . intro a;show (if (0:Int)<=0 then (if (0:Int)=0 then a else A.2) else A.2)=a;rw[if_pos (by omega),if_pos rfl]
     . intro x;obtain ⟨⟨f,g⟩,P⟩:=x;have J:∀ k,A.4 (g.1.1 (k-0)) (A.5 (f.1.1 k))=A.2:=λ k=>by rw[<- Kl,P]
       have hD:∀ k,g.1.1 k=f.1.1 k:=λ k=>by
        have:=J k;rw[show k-0=k by omega] at this
        exact Lz A _ _ this
       apply aB;show (_,_)=(f,g);congr 1
       . apply Lm;intro k;rw[Kw];by_cases hk0:k=0
         . subst hk0;rw[if_pos (by omega),if_pos rfl]
         . rw[if_neg hk0];by_cases hpos:0<=k
           . rw[if_pos hpos,<- hD k,g.2 k (by omega)]
           . rw[if_neg hpos,f.2 k (by omega)]
       . apply Ln;intro k;rw[Kx];by_cases hk0:k=0
         . subst hk0;rw[if_pos (by omega),if_pos rfl,hD 0]
         . rw[if_neg hk0];by_cases hm:k<=0
           . rw[if_pos hm,hD k,f.2 k (by omega)]
           . rw[if_neg hm,g.2 k (by omega)]
   ·
     intro h;constructor
     . rintro ⟨f,g,rfl⟩;rw[Kl,g.2 _ (by omega),f.2 _ (by omega),Z7,A.zero_add]
     . intro L;obtain ⟨N1,hq⟩:=Lb A h;obtain ⟨N2,hv⟩:=Le A h (-2);refine ⟨Ko A (λ k=>A.5 (h.1 k)) N1 hq,Kp A (λ k=>h.1 (k + -2)) N2 hv,?_⟩
       apply K2;intro k;rw[Kl,Kw,Kx];by_cases J:0<=k
       . rw[if_neg (show ¬ (k - -2<=0) by omega),if_pos J,Lh]
       . by_cases hk1:k = -1
         . subst hk1;rw[if_neg (by omega),if_neg J,Z7,Z5,L]
         . rw[if_pos (show k - -2<=0 by omega),if_neg J,Z7,Z5, show k - -2 + -2=k by omega]

