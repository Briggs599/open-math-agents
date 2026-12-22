import OMAStatements.S_mo_243786
open Fin renaming last → aA,ext → aB,cast → aC
open Int renaming toNat_sub_toNat_neg → aD
open Nat renaming lt_succ_self → aE,le_add_right → aF,add_comm → aG
open OMA.S_mo_243786 renaming CommSemiringOn → Qa,SemiringHom → Qb,CommRingOn → Qc,finSumSplit → Qd,finProdIndex → Qe,OperadPairAlgOn → Qf,finSum → Qg,DistBialg → Qh,comComPair → Qi,MonadAlg → Qj,EndoFunctor → Qk,natRig → Ql

namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section SR
variable {X:Type} (R:Qa X)
lemma Z4 (a:X):R.add a R.zero=a:=by rw[R.add_comm]; exact R.zero_add a
lemma Z2 (a b c:X):R.add a (R.add b c)=R.add b (R.add a c):=by rw[<- R.add_assoc,R.add_comm a b,R.add_assoc]
lemma Z45 (a b c:X):R.mul a (R.mul b c)=R.mul b (R.mul a c):=by rw[<- R.mul_assoc,R.mul_comm a b,R.mul_assoc]
lemma Z53 (a:X):R.mul a R.one=a:=by rw[R.mul_comm]; exact R.one_mul a
lemma Z18 (a:X):R.mul a R.zero=R.zero:=by rw[R.mul_comm]; exact R.zero_mul a
lemma Z7 (a b c:X):R.mul (R.add a b) c=R.add (R.mul a c) (R.mul b c):=by rw[R.mul_comm,R.left_distrib,R.mul_comm c a,R.mul_comm c b]
variable {X:Type} (S:Qc X)
lemma Z14 {a b c:X} (h:S.add a b=S.add a c):b=c:=by have H:=congrArg (S.add (S.neg a)) h; rwa[<- S.add_assoc,<- S.add_assoc,S.add_left_neg,S.zero_add,S.zero_add] at H
lemma Z64 {a b c:X} (h:S.add b a=S.add c a):b=c:=by rw[S.add_comm b a,S.add_comm c a] at h; exact Z14 S h
lemma Z16 (a:X):S.add a (S.neg a)=S.zero:=by rw[S.add_comm]; exact S.add_left_neg a
lemma Z9 {a b:X} (h:S.add a b=S.zero):S.neg a=b:=by apply Z14 S (a:=a); rw[Z16,h]
lemma Z82 (a b:X):S.neg (S.add a b)=S.add (S.neg a) (S.neg b):=by apply Z9; rw[S.add_assoc,Z2 S.toCommSemiringOn b,Z16,Z4,Z16]
lemma Z54 (a b:X):S.mul (S.neg a) b=S.neg (S.mul a b):=by
 symm; apply Z9
 rw[<- Z7,Z16,S.zero_mul]
lemma Z99 (a b:X):S.mul a (S.neg b)=S.neg (S.mul a b):=by rw[S.mul_comm,Z54,S.mul_comm]
lemma Z81 (a:X):S.neg (S.neg a)=a:=Z9 S (S.add_left_neg a)
lemma Z11:S.neg S.zero=S.zero:=Z9 S (S.zero_add S.zero)
end SR
lemma Z70 {X Y:Type} {R:Qa X} {S:Qa Y} {f g:Qb R S} (h:f.toFun=g.toFun):f=g:=by
 cases f; cases g; cases h; rfl
def Z1 {X:Type} (R:Qa X):Nat->X
 | 0=>R.zero
 | n+1=>R.add (Z1 R n) R.one
lemma Z12 {X:Type} (R:Qa X) (a:Nat):∀ b:Nat, Z1 R (a+b)=R.add (Z1 R a) (Z1 R b)
 | 0=>by show Z1 R a=R.add (Z1 R a) R.zero; rw[Z4]
 | b+1=>by show R.add (Z1 R (a+b)) R.one=R.add (Z1 R a) (R.add (Z1 R b) R.one); rw[Z12 R a b,R.add_assoc]
lemma Z27 {X:Type} (R:Qa X) (a:Nat):∀ b:Nat, Z1 R (a*b)=R.mul (Z1 R a) (Z1 R b)
 | 0=>by show R.zero=R.mul (Z1 R a) R.zero; rw[Z18]
 | b+1=>by show Z1 R (a*b+a)=R.mul (Z1 R a) (R.add (Z1 R b) R.one); rw[Z12,Z27 R a b,R.left_distrib,Z53]
def Z92 {X:Type} (R:Qa X):Qb Ql R where
  toFun:=Z1 R
  map_zero:=rfl
  map_one:=by show R.add R.zero R.one=R.one; rw[R.zero_add]
  map_add a b:=Z12 R a b
  map_mul a b:=Z27 R a b
lemma Z66 {X:Type} (R:Qa X) (f:Qb Ql R) : f=Z92 R:=by
 apply Z70; funext n
 induction n with
 | zero=>exact f.map_zero
 | succ n ih=>show f.toFun (natRig.add n natRig.one)=Z1 R (n+1); rw[f.map_add,f.map_one,ih]; rfl
def Z3 {Y:Type} (S:Qc Y) (z:Int):Y :=
 S.add (Z1 S.toCommSemiringOn z.toNat) (S.neg (Z1 S.toCommSemiringOn (-z).toNat))
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section GR
variable {X:Type} (S:Qc X)
def Z108 (S:Qc X) (a:X):Nat->X
 | 0=>S.one
 | n+1=>S.mul (Z108 S a n) a
lemma Z15:Z1 S.toCommSemiringOn 1=S.one:=by show S.add S.zero S.one=S.one; rw[S.zero_add]
lemma Z43 (i:Int):Z3 S (-i)=S.neg (Z3 S i):=by unfold Z3; rw[Int.neg_neg,Z82,Z81,S.add_comm]
lemma Z44 (n:Nat):Z3 S (n:Int)=Z1 S.toCommSemiringOn n:=by
 unfold Z3; have B:(n:Int).toNat=n:=Int.toNat_natCast n; have H:(-(n:Int)).toNat=0:=by omega
 rw[B,H]; show S.add _ (S.neg S.zero)=_; rw[Z11,Z4]
def Z17 (S:Qc X):Lean.Grind.CommRing X where
  add:=S.add
  mul:=S.mul
  neg:=S.neg
  sub a b:=S.add a (S.neg b)
  natCast:=⟨Z1 S.toCommSemiringOn⟩
  ofNat n:=⟨Z1 S.toCommSemiringOn n⟩
  nsmul:=⟨λ n a=>S.mul (Z1 S.toCommSemiringOn n) a⟩
  npow:=⟨λ a n=>Z108 S a n⟩
  intCast:=⟨Z3 S⟩
  zsmul:=⟨λ i a=>S.mul (Z3 S i) a⟩
  add_zero a:=Z4 S.toCommSemiringOn a
  add_comm:=S.add_comm
  add_assoc:=S.add_assoc
  mul_assoc:=S.mul_assoc
  mul_one a:=by show S.mul a (Z1 S.toCommSemiringOn 1)=a; rw[Z15,Z53]
  one_mul a:=by show S.mul (Z1 S.toCommSemiringOn 1) a=a; rw[Z15,S.one_mul]
  left_distrib:=S.left_distrib
  right_distrib:=Z7 S.toCommSemiringOn
  zero_mul:=S.zero_mul
  mul_zero:=Z18 S.toCommSemiringOn
  pow_zero a:=by show S.one=Z1 S.toCommSemiringOn 1; rw[Z15]
  pow_succ _ _:=rfl
  ofNat_succ n:=by
   show S.add (Z1 S.toCommSemiringOn n) S.one = S.add (Z1 S.toCommSemiringOn n) (Z1 S.toCommSemiringOn 1)
   rw[Z15]
  ofNat_eq_natCast _:=rfl
  nsmul_eq_natCast_mul _ _:=rfl
  neg_add_cancel:=S.add_left_neg
  sub_eq_add_neg _ _:=rfl
  neg_zsmul i a:=by show S.mul (Z3 S (-i)) a=S.neg (S.mul (Z3 S i) a); rw[Z43,Z54]
  zsmul_natCast_eq_nsmul n a:=by show S.mul (Z3 S (n:Int)) a=S.mul (Z1 S.toCommSemiringOn n) a; rw[Z44]
  intCast_ofNat n:=Z44 S n
  intCast_neg i:=Z43 S i
  mul_comm:=S.mul_comm
end GR
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section IntInit
variable {Y:Type} (S:Qc Y)
lemma Z69 (a b:Int) : Z3 S (a+b)=S.add (Z3 S a) (Z3 S b):=by
 have Q:(a+b).toNat+(-a).toNat+(-b).toNat=(-(a+b)).toNat+a.toNat+b.toNat:=by omega
 have hS:=congrArg (Z1 S.toCommSemiringOn) Q; simp only[Z12] at hS; unfold Z3; letI:=Z17 S
 change Z1 S.toCommSemiringOn (a+b).toNat+Z1 S.toCommSemiringOn (-a).toNat + Z1 S.toCommSemiringOn (-b).toNat = Z1 S.toCommSemiringOn (-(a+b)).toNat+Z1 S.toCommSemiringOn a.toNat + Z1 S.toCommSemiringOn b.toNat at hS
 show Z1 S.toCommSemiringOn (a+b).toNat-Z1 S.toCommSemiringOn (-(a+b)).toNat = (Z1 S.toCommSemiringOn a.toNat-Z1 S.toCommSemiringOn (-a).toNat) + (Z1 S.toCommSemiringOn b.toNat-Z1 S.toCommSemiringOn (-b).toNat)
 grind
lemma Z68 (a b:Int) : Z3 S (a*b)=S.mul (Z3 S a) (Z3 S b):=by
 have Q:(a*b).toNat+a.toNat*(-b).toNat+(-a).toNat*b.toNat = (-(a*b)).toNat+a.toNat*b.toNat+(-a).toNat*(-b).toNat:=by
   have hI:((a*b).toNat:Int)+a.toNat*(-b).toNat+(-a).toNat*b.toNat = (-(a*b)).toNat+a.toNat*b.toNat+(-a).toNat*(-b).toNat:=by
     have ea:=aD a; have eb:=aD b; have eab:=aD (a*b)
     grind
   exact_mod_cast hI
 have hS:=congrArg (Z1 S.toCommSemiringOn) Q; simp only[Z12,Z27] at hS; unfold Z3; letI:=Z17 S
 generalize Z1 S.toCommSemiringOn (a*b).toNat=u at *
 generalize Z1 S.toCommSemiringOn (-(a*b)).toNat=v at *
 generalize Z1 S.toCommSemiringOn a.toNat=p at *
 generalize Z1 S.toCommSemiringOn (-a).toNat=q at *
 generalize Z1 S.toCommSemiringOn b.toNat=r at *
 generalize Z1 S.toCommSemiringOn (-b).toNat=t at *
 change u+p*t+q*r=v+p*r+q*t at hS; show u-v=(p-q)*(r-t)
 grind
def Z93:Qb intRing.toCommSemiringOn S.toCommSemiringOn where
  toFun:=Z3 S
  map_zero:=by show S.add S.zero (S.neg S.zero)=S.zero; rw[Z11,S.zero_add]
  map_one:=by show S.add (S.add S.zero S.one) (S.neg S.zero)=S.one; rw[Z11,Z4,S.zero_add]
  map_add a b:=Z69 S a b
  map_mul a b:=Z68 S a b
lemma Z67 (f:Qb intRing.toCommSemiringOn S.toCommSemiringOn) : f=Z93 S:=by
 apply Z70
 have hu:∀ n:Nat,f.toFun (n:Int)=Z1 S.toCommSemiringOn n:=by
  intro n
  induction n with
  | zero=>exact f.map_zero
  | succ n ih =>
    have e:((n+1:Nat):Int)=intRing.add (n:Int) intRing.one:=by show ((n+1:Nat):Int)=(n:Int)+1; omega
    rw[e,f.map_add,f.map_one,ih]; rfl
 funext z; have hz:z+((-z).toNat:Int)=(z.toNat:Int):=by omega
 have B:=congrArg f.toFun hz
 rw[show z+((-z).toNat:Int)=intRing.add z ((-z).toNat:Int) from rfl,f.map_add, hu,hu] at B
 show f.toFun z=Z3 S z; unfold Z3; letI:=Z17 S; change f.toFun z+Z1 S.toCommSemiringOn (-z).toNat=Z1 S.toCommSemiringOn z.toNat at B
 show f.toFun z=Z1 S.toCommSemiringOn z.toNat-Z1 S.toCommSemiringOn (-z).toNat
 grind
lemma Z104 : (∀ (X:Type) (R:Qa X), ∃ f:Qb Ql R,∀ f':Qb Ql R,f'=f) ∧ (∀ (Y:Type) (S:Qc Y), ∃ f:Qb intRing.toCommSemiringOn S.toCommSemiringOn, ∀ f':Qb intRing.toCommSemiringOn S.toCommSemiringOn,f'=f) :=
 ⟨λ _ R=>⟨Z92 R,Z66 R⟩,λ _ S=>⟨Z93 S,Z67 S⟩⟩
end IntInit
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section GC
variable {X:Type} (R:Qa X)
def Z50 (p q:X × X):Prop :=
 ∃ k,R.add (R.add p.1 q.2) k=R.add (R.add q.1 p.2) k
lemma Z49:Equivalence (Z50 R) where
  refl p:=⟨R.zero,by rw[R.add_comm p.1 p.2]⟩
  symm:=by rintro p q ⟨k,I⟩; exact ⟨k,by rw[R.add_comm q.1 p.2,R.add_comm p.1 q.2] at *; exact I.symm⟩
  trans:=by
   rintro p q r ⟨k,I⟩ ⟨l,hl⟩; refine ⟨R.add (R.add q.1 q.2) (R.add k l),?_⟩
   calc R.add (R.add p.1 r.2) (R.add (R.add q.1 q.2) (R.add k l)) = R.add (R.add (R.add p.1 q.2) k) (R.add (R.add q.1 r.2) l):=by simp only[R.add_assoc,R.add_comm,Z2 R]
     _=R.add (R.add (R.add q.1 p.2) k) (R.add (R.add r.1 q.2) l):=by rw[I,hl]
     _=R.add (R.add r.1 p.2) (R.add (R.add q.1 q.2) (R.add k l)):=by simp only[R.add_assoc,R.add_comm,Z2 R]
def Z75:Setoid (X × X):=⟨Z50 R,Z49 R⟩
abbrev GC:=Quotient (Z75 R)
def Z24 (p:X × X):GC R:=Quotient.mk (Z75 R) p
lemma Z46 {p q:X × X} (h:Z50 R p q):Z24 R p=Z24 R q:=Quotient.sound h
lemma Z10 {p q:X × X} (h:p=q):Z24 R p=Z24 R q:=by rw[h]
def Z65 (p q:X × X):X × X:=(R.add p.1 q.1,R.add p.2 q.2)
def Z58 (p q:X × X):X × X :=
 (R.add (R.mul p.1 q.1) (R.mul p.2 q.2),R.add (R.mul p.1 q.2) (R.mul p.2 q.1))
lemma Z96 {a a' b b':X × X} (w:Z50 R a a') (V:Z50 R b b') : Z50 R (Z65 R a b) (Z65 R a' b'):=by
 have ⟨k,I⟩:=w; have ⟨l,hl⟩:=V; refine ⟨R.add k l,?_⟩
 calc R.add (R.add (R.add a.1 b.1) (R.add a'.2 b'.2)) (R.add k l) = R.add (R.add (R.add a.1 a'.2) k) (R.add (R.add b.1 b'.2) l):=by simp only[R.add_assoc,R.add_comm,Z2 R]
   _=R.add (R.add (R.add a'.1 a.2) k) (R.add (R.add b'.1 b.2) l):=by rw[I,hl]
   _=R.add (R.add (R.add a'.1 b'.1) (R.add a.2 b.2)) (R.add k l):=by simp only[R.add_assoc,R.add_comm,Z2 R]
lemma Z47 (a b:X × X):Z58 R a b=Z58 R b a:=by unfold Z58; simp only[R.mul_comm a.1,R.mul_comm a.2]; congr 1; rw[R.add_comm]
lemma Z41 {a a':X × X} (b:X × X) (w:Z50 R a a') : Z50 R (Z58 R a b) (Z58 R a' b):=by
 have ⟨k,I⟩:=w; refine ⟨R.add (R.mul k b.1) (R.mul k b.2),?_⟩
 calc R.add (R.add (R.add (R.mul a.1 b.1) (R.mul a.2 b.2)) (R.add (R.mul a'.1 b.2) (R.mul a'.2 b.1))) (R.add (R.mul k b.1) (R.mul k b.2)) = R.add (R.mul (R.add (R.add a.1 a'.2) k) b.1) (R.mul (R.add (R.add a'.1 a.2) k) b.2):=by simp only[Z7,R.add_assoc,R.add_comm,Z2 R]
   _=R.add (R.mul (R.add (R.add a'.1 a.2) k) b.1) (R.mul (R.add (R.add a.1 a'.2) k) b.2):=by rw[I]
   _=R.add (R.add (R.add (R.mul a'.1 b.1) (R.mul a'.2 b.2)) (R.add (R.mul a.1 b.2) (R.mul a.2 b.1))) (R.add (R.mul k b.1) (R.mul k b.2)):=by
       simp only[Z7,R.add_assoc,R.add_comm,Z2 R]
lemma Z95 {a a' b b':X × X} (w:Z50 R a a') (V:Z50 R b b') : Z50 R (Z58 R a b) (Z58 R a' b'):=by
 apply (Z49 R).trans (Z41 R b w); rw[Z47 R a' b,Z47 R a' b']; exact Z41 R a' V
def Z103:GC R->GC R->GC R :=
 Quotient.lift₂ (λ p q=>Z24 R (Z65 R p q)) (λ _ _ _ _ w V=>Z46 R (Z96 R w V))
def Z102:GC R->GC R->GC R :=
 Quotient.lift₂ (λ p q=>Z24 R (Z58 R p q)) (λ _ _ _ _ w V=>Z46 R (Z95 R w V))
def Z101:GC R->GC R :=
 Quotient.lift (λ p=>Z24 R (p.2,p.1)) (by
  rintro a b ⟨k,I⟩; apply Z46
  exact ⟨k,by
   show R.add (R.add a.2 b.1) k=R.add (R.add b.2 a.1) k
   rw[R.add_comm a.2,R.add_comm b.2]; exact I.symm⟩)
lemma Z34 (p q:X × X):Z103 R (Z24 R p) (Z24 R q)=Z24 R (Z65 R p q):=rfl
lemma Z33 (p q:X × X):Z102 R (Z24 R p) (Z24 R q)=Z24 R (Z58 R p q):=rfl
lemma Z87 (p:X × X):Z101 R (Z24 R p)=Z24 R (p.2,p.1):=rfl
lemma Z8 {P:GC R->Prop} (h:∀ p,P (Z24 R p)) (x:GC R):P x :=
 Quotient.ind h x
def Z32:Qc (GC R) where
  zero:=Z24 R (R.zero,R.zero)
  one:=Z24 R (R.one,R.zero)
  add:=Z103 R
  mul:=Z102 R
  add_assoc a b c:=by
   induction a using Z8 R; induction b using Z8 R; induction c using Z8 R
   simp only[Z34]; apply Z10; unfold Z65; simp only[R.add_assoc]
  zero_add a:=by
   induction a using Z8 R
   simp only[Z34]; apply Z10; unfold Z65; simp only[R.zero_add]
  add_comm a b:=by
   induction a using Z8 R; induction b using Z8 R
   simp only[Z34]; apply Z10; unfold Z65; rw[R.add_comm _ (Prod.fst _),R.add_comm _ (Prod.snd _)]
  mul_assoc a b c:=by
   induction a using Z8 R; induction b using Z8 R; induction c using Z8 R
   simp only[Z33]; apply Z10; unfold Z58
   simp only[R.left_distrib,Z7,R.mul_assoc,R.add_assoc,R.add_comm, Z2 R,R.mul_comm,Z45 R]
  one_mul a:=by
   induction a using Z8 R
   simp only[Z33]; apply Z10; unfold Z58; simp only[R.one_mul,R.zero_mul,Z4]
  mul_comm a b:=by
   induction a using Z8 R; induction b using Z8 R
   simp only[Z33]; apply Z10; exact Z47 R _ _
  zero_mul a:=by
   induction a using Z8 R
   simp only[Z33]; apply Z10; unfold Z58; simp only[R.zero_mul,R.zero_add]
  left_distrib a b c:=by
   induction a using Z8 R; induction b using Z8 R; induction c using Z8 R
   simp only[Z33,Z34]; apply Z10; unfold Z58 Z65; simp only[R.left_distrib,R.add_assoc,R.add_comm,Z2 R]
  neg:=Z101 R
  add_left_neg a:=by
   induction a using Z8 R
   simp only[Z87,Z34]; apply Z46; refine ⟨R.zero,?_⟩; simp only[Z65,R.add_assoc,R.add_comm,Z2 R,R.zero_add,Z4]
def Z76:Qb R (Z32 R).toCommSemiringOn where
  toFun x:=Z24 R (x,R.zero)
  map_zero:=rfl
  map_one:=rfl
  map_add a b:=by show Z24 R (R.add a b,R.zero)=Z24 R (Z65 R (a,R.zero) (b,R.zero)); apply Z10; unfold Z65; simp only[R.zero_add]
  map_mul a b:=by show Z24 R (R.mul a b,R.zero)=Z24 R (Z58 R (a,R.zero) (b,R.zero)); apply Z10; unfold Z58; simp only[R.zero_mul,Z18,Z4]
variable {Y:Type} (S:Qc Y) (f:Qb R S.toCommSemiringOn)
def Z19:GC R->Y :=
 Quotient.lift (λ p=>S.add (f.toFun p.1) (S.neg (f.toFun p.2))) (by
  rintro a b ⟨k,I⟩; have h:=congrArg f.toFun I; simp only[f.map_add] at h; letI:=Z17 S
  change f.toFun a.1+f.toFun b.2+f.toFun k=f.toFun b.1+f.toFun a.2+f.toFun k at h; show f.toFun a.1-f.toFun a.2=f.toFun b.1-f.toFun b.2
  grind)
lemma Z51 (p:X × X) : Z19 R S f (Z24 R p)=S.add (f.toFun p.1) (S.neg (f.toFun p.2)):=rfl
lemma r1 (a b c d:Y):S.add (S.add a b) (S.neg (S.add c d)) = S.add (S.add a (S.neg c)) (S.add b (S.neg d)):=by
 letI:=Z17 S; show (a+b)-(c+d)=(a-c)+(b-d)
 grind
lemma r2 (a b c d:Y) : S.add (S.add (S.mul a c) (S.mul b d)) (S.neg (S.add (S.mul a d) (S.mul b c))) = S.mul (S.add a (S.neg b)) (S.add c (S.neg d)):=by
 letI:=Z17 S; show (a*c+b*d)-(a*d+b*c)=(a-b)*(c-d)
 grind
def Z86:Qb (Z32 R).toCommSemiringOn S.toCommSemiringOn where
  toFun:=Z19 R S f
  map_zero:=by show S.add (f.toFun R.zero) (S.neg (f.toFun R.zero))=S.zero; exact Z16 S _
  map_one:=by show S.add (f.toFun R.one) (S.neg (f.toFun R.zero))=S.one; rw[f.map_one,f.map_zero,Z11,Z4]
  map_add a b:=by
   induction a using Z8 R; induction b using Z8 R
   show Z19 R S f (Z24 R (Z65 R _ _))=_; simp only[Z51,Z65,f.map_add]; exact r1 S _ _ _ _
  map_mul a b:=by
   induction a using Z8 R; induction b using Z8 R
   show Z19 R S f (Z24 R (Z58 R _ _))=_; simp only[Z51,Z58,f.map_add,f.map_mul]; exact r2 S _ _ _ _
lemma Z83 (x:X):(Z86 R S f).toFun ((Z76 R).toFun x)=f.toFun x:=by show S.add (f.toFun x) (S.neg (f.toFun R.zero))=f.toFun x; rw[f.map_zero,Z11,Z4]
lemma Z71 (g':Qb (Z32 R).toCommSemiringOn S.toCommSemiringOn) (hg:∀ x,g'.toFun ((Z76 R).toFun x)=f.toFun x):g'=Z86 R S f:=by
 apply Z70; funext z
 induction z using Z8 R with
 | h p =>
 have e:Z24 R p=(Z32 R).add (Z24 R (p.1,R.zero)) ((Z32 R).neg (Z24 R (p.2,R.zero))):=by show Z24 R p=Z24 R (Z65 R (p.1,R.zero) (R.zero,p.2)); apply Z10; unfold Z65; simp only[R.zero_add,Z4]
 have hy:∀ y,g'.toFun ((Z32 R).neg y)=S.neg (g'.toFun y):=by
  intro y
  symm; apply Z9
  rw[<- g'.map_add,(Z32 R).add_comm,(Z32 R).add_left_neg,g'.map_zero]
 show g'.toFun (Z24 R p)=Z19 R S f (Z24 R p); rw[Z51,e,g'.map_add,hy]; have B:=hg p.1; have H:=hg p.2; simp only[Z76] at B H; rw[B,H]
lemma Z105 : ∃ (K:Type) (KR:Qc K) (ι:Qb R KR.toCommSemiringOn), ∀ (Y:Type) (S:Qc Y) (f:Qb R S.toCommSemiringOn), ∃ (g:Qb KR.toCommSemiringOn S.toCommSemiringOn), (∀ x:X,g.toFun (ι.toFun x)=f.toFun x) ∧ (∀ g':Qb KR.toCommSemiringOn S.toCommSemiringOn, (∀ x:X,g'.toFun (ι.toFun x)=f.toFun x)->g'=g) :=
 ⟨GC R,Z32 R,Z76 R,λ _ S f=>⟨Z86 R S f,Z83 R S f,λ g' hg=>Z71 R S f g' hg⟩⟩
end GC
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section Beck
variable {C:Cat} {A M:Monad C} (L:DistLaw A M)
lemma cc {X Y Z W:C.Obj} {a:C.Hom Y Z} {b:C.Hom X Y} {c:C.Hom Y' Z} {d:C.Hom X Y'} (h:C.comp a b=C.comp c d) (r:C.Hom W X) : C.comp a (C.comp b r)=C.comp c (C.comp d r):=by
 rw[<- C.assoc,h,C.assoc]
def amF:Qk C where
  obj X:=A.F.obj (M.F.obj X)
  map f:=A.F.map (M.F.map f)
  map_id X:=by rw[M.F.map_id,A.F.map_id]
  map_comp g f:=by rw[M.F.map_comp,A.F.map_comp]
def Z98 (X:C.Obj):C.Hom X (A.F.obj (M.F.obj X)):=C.comp (A.eta (M.F.obj X)) (M.eta X)
def Z37 (X:C.Obj):C.Hom (A.F.obj (M.F.obj (A.F.obj (M.F.obj X)))) (A.F.obj (M.F.obj X)) :=
 C.comp (A.mu (M.F.obj X)) (C.comp (A.F.map (A.F.map (M.mu X))) (A.F.map (L.lam (M.F.obj X))))
lemma Z39 (F:Qk C) {X Y Y' Z:C.Obj} {f:C.Hom Y Z} {g:C.Hom X Y} {h:C.Hom Y' Z} {k:C.Hom X Y'} (e:C.comp f g=C.comp h k) : C.comp (F.map f) (F.map g)=C.comp (F.map h) (F.map k):=by
 rw[<- F.map_comp,e,F.map_comp]
lemma Z91 (X:C.Obj) : C.comp (Z37 L X) (Z37 L (A.F.obj (M.F.obj X))) = C.comp (Z37 L X) (A.F.map (M.F.map (Z37 L X))):=by
 unfold Z37; simp only[C.assoc,A.F.map_comp,M.F.map_comp]
 rw[cc (A.mu_nat (L.lam (M.F.obj X))),cc (A.mu_nat (A.F.map (M.mu X))),cc (A.assoc (M.F.obj X))]
 have e4:C.comp (A.F.map (A.F.map (L.lam (M.F.obj X)))) (A.F.map (A.F.map (M.mu (A.F.obj (M.F.obj X))))) = C.comp (A.F.map (A.F.map (A.F.map (M.mu (M.F.obj X))))) (C.comp (A.F.map (A.F.map (L.lam (M.F.obj (M.F.obj X))))) (A.F.map (A.F.map (M.F.map (L.lam (M.F.obj X)))))):=by
   rw[<- A.F.map_comp,<- A.F.map_comp,L.mult_mul,A.F.map_comp,A.F.map_comp,A.F.map_comp, A.F.map_comp]
 rw[cc e4]
 try simp only[C.assoc]
 have r1:C.comp (A.F.map (L.lam (M.F.obj X))) (A.F.map (M.F.map (A.mu (M.F.obj X)))) = C.comp (A.F.map (A.mu (M.F.obj (M.F.obj X)))) (C.comp (A.F.map (A.F.map (L.lam (M.F.obj X)))) (A.F.map (L.lam (A.F.obj (M.F.obj X))))):=by
   rw[<- A.F.map_comp,L.mult_add,A.F.map_comp,A.F.map_comp]
 rw[cc r1]
 try simp only[C.assoc]
 rw[cc (Z39 A.F (A.mu_nat (M.mu X)))]
 try simp only[C.assoc]
 rw[cc (Z39 A.F (L.lam_nat (A.F.map (M.mu X))).symm)]
 try simp only[C.assoc]
 rw[cc (Z39 A.F (Z39 A.F (L.lam_nat (M.mu X))).symm)]
 try simp only[C.assoc]
 rw[cc (Z39 A.F (Z39 A.F (Z39 A.F (M.assoc X)).symm))]
 try simp only[C.assoc]
 rw[Z39 A.F (L.lam_nat (L.lam (M.F.obj X))).symm]
def Z57:Monad C where
  F:=amF (A:=A) (M:=M)
  eta:=Z98
  mu:=Z37 L
  eta_nat f:=by
   show C.comp (A.F.map (M.F.map f)) (C.comp (A.eta _) (M.eta _)) = C.comp (C.comp (A.eta _) (M.eta _)) f
   rw[<- C.assoc,A.eta_nat,C.assoc,M.eta_nat,C.assoc]
  mu_nat f:=by
   show C.comp (A.F.map (M.F.map f)) (Z37 L _)=C.comp (Z37 L _) (A.F.map (M.F.map (A.F.map (M.F.map f)))); unfold Z37; simp only[C.assoc]
   rw[cc (A.mu_nat (M.F.map f))]
   try simp only[C.assoc]
   rw[cc (Z39 A.F (Z39 A.F (M.mu_nat f)))]
   try simp only[C.assoc]
   rw[Z39 A.F (L.lam_nat (M.F.map f))]
  left_unit X:=by
   show C.comp (Z37 L X) (C.comp (A.eta _) (M.eta _))=C.id _; unfold Z37; simp only[C.assoc]; rw[cc (A.eta_nat (L.lam (M.F.obj X)))]
   try simp only[C.assoc]
   rw[cc (A.eta_nat (A.F.map (M.mu X)))]
   try simp only[C.assoc]
   rw[<- C.assoc (A.mu _) (A.eta _),A.left_unit,C.id_comp,L.unit_mul,<- A.F.map_comp, M.left_unit,A.F.map_id]
  right_unit X:=by
   show C.comp (Z37 L X) (A.F.map (M.F.map (C.comp (A.eta _) (M.eta _))))=C.id _; unfold Z37; simp only[C.assoc,A.F.map_comp,M.F.map_comp]
   have e0:∀ {W:C.Obj} (r:C.Hom W _), C.comp (A.F.map (L.lam (M.F.obj X))) (C.comp (A.F.map (M.F.map (A.eta (M.F.obj X)))) r) = C.comp (A.F.map (A.eta (M.F.obj (M.F.obj X)))) r:=by
     intro W r; rw[<- C.assoc,<- A.F.map_comp,L.unit_add]
   rw[e0]
   have e:C.comp (A.F.map (A.F.map (M.mu X))) (A.F.map (A.eta (M.F.obj (M.F.obj X)))) = C.comp (A.F.map (A.eta (M.F.obj X))) (A.F.map (M.mu X)):=Z39 A.F (A.eta_nat (M.mu X))
   rw[cc e,<- C.assoc (A.mu _),A.right_unit,C.id_comp,<- A.F.map_comp,M.right_unit, A.F.map_id]
  assoc X:=Z91 L X
lemma fid (F:Qk C) {X Y:C.Obj} {f:C.Hom Y X} {g:C.Hom X Y} (e:C.comp f g=C.id X):C.comp (F.map f) (F.map g)=C.id (F.obj X):=by
 rw[<- F.map_comp,e,F.map_id]
lemma Z114 {X Y W:C.Obj} {a:C.Hom Y X} {b:C.Hom X Y} (h:C.comp a b=C.id X) (r:C.Hom W X):C.comp a (C.comp b r)=r:=by
 rw[<- C.assoc,h,C.id_comp]
lemma Z111 (Y:C.Obj) : C.comp (Z37 L Y) (C.comp (A.F.map (M.F.map (A.F.map (M.eta Y)))) (A.F.map (M.eta (A.F.obj Y)))) = C.comp (A.mu (M.F.obj Y)) (A.F.map (A.F.map (M.eta Y))):=by
 unfold Z37; simp only[C.assoc]; rw[cc (Z39 A.F (L.lam_nat (M.eta Y)).symm)]
 try simp only[C.assoc]
 rw[<- A.F.map_comp (L.lam Y),L.unit_mul,<- C.assoc (A.F.map (A.F.map (M.mu Y))), fid A.F (fid A.F (M.right_unit Y)),C.id_comp]
lemma Z109 (Y:C.Obj) : C.comp (Z37 L Y) (A.eta (M.F.obj (A.F.obj (M.F.obj Y)))) = C.comp (A.F.map (M.mu Y)) (L.lam (M.F.obj Y)):=by
 unfold Z37; simp only[C.assoc]; rw[A.eta_nat (L.lam (M.F.obj Y))]
 rw[<- C.assoc (A.F.map (A.F.map (M.mu Y))),A.eta_nat (A.F.map (M.mu Y)),C.assoc, <- C.assoc (A.mu _),A.left_unit,C.id_comp]
lemma Z113 (Y:C.Obj) : C.comp (Z37 L Y) (C.comp (A.eta (M.F.obj (A.F.obj (M.F.obj Y)))) (M.F.map (A.eta (M.F.obj Y)))) = C.comp (A.eta (M.F.obj Y)) (M.mu Y):=by
 rw[<- C.assoc,Z109,C.assoc,L.unit_add,A.eta_nat]
lemma Z112 (Y:C.Obj) : C.comp (Z37 L Y) (C.comp (A.F.map (M.F.map (A.F.map (M.eta Y)))) (A.eta (M.F.obj (A.F.obj Y)))) = L.lam Y:=by
 rw[A.eta_nat (M.F.map (A.F.map (M.eta Y))),<- C.assoc,Z109,C.assoc,<- L.lam_nat,<- C.assoc, <- A.F.map_comp,M.right_unit,A.F.map_id,C.id_comp]
lemma Z110 (Y:C.Obj) : C.comp (Z37 L Y) (C.comp (A.F.map (M.eta (A.F.obj (M.F.obj Y)))) (A.F.map (A.eta (M.F.obj Y)))) = C.id _:=by
 unfold Z37; simp only[C.assoc]
 rw[<- C.assoc (A.F.map (L.lam _)),<- A.F.map_comp (L.lam _) (M.eta _),L.unit_mul, <- C.assoc (A.F.map (A.F.map (M.mu Y))),fid A.F (fid A.F (M.left_unit Y)),C.id_comp, A.right_unit]
section TB
variable (Y:C.Obj) (h:C.Hom (A.F.obj (M.F.obj Y)) Y)
 (J:C.comp h (Z37 L Y)=C.comp h (A.F.map (M.F.map h)))
lemma Z80 (he:C.comp h (Z98 Y)=C.id Y) : C.comp (C.comp h (A.F.map (M.eta Y))) (A.eta Y)=C.id Y:=by
 rw[C.assoc,A.eta_nat (M.eta Y)]; exact he
lemma Z78 (he:C.comp h (Z98 Y)=C.id Y) : C.comp (C.comp h (A.eta (M.F.obj Y))) (M.eta Y)=C.id Y:=by
 rw[C.assoc]; exact he
include J in
lemma Z85 : C.comp (C.comp h (A.F.map (M.eta Y))) (A.mu Y) = C.comp (C.comp h (A.F.map (M.eta Y))) (A.F.map (C.comp h (A.F.map (M.eta Y)))):=by
 simp only[C.assoc,A.F.map_comp,M.F.map_comp]; rw[A.mu_nat (M.eta Y),<- Z111 L Y,<- C.assoc h (Z37 L Y),J]
 have e':=congrArg A.F.map (M.eta_nat (C.comp h (A.F.map (M.eta Y)))); simp only[A.F.map_comp,M.F.map_comp,C.assoc] at e' ⊢; rw[e']
include J in
lemma Z84 : C.comp (C.comp h (A.eta (M.F.obj Y))) (M.mu Y) = C.comp (C.comp h (A.eta (M.F.obj Y))) (M.F.map (C.comp h (A.eta (M.F.obj Y)))):=by
 simp only[C.assoc,A.F.map_comp,M.F.map_comp]
 rw[<- Z113 L Y,<- C.assoc h (Z37 L Y),J,C.assoc,<- C.assoc (A.F.map (M.F.map h)), A.eta_nat (M.F.map h),C.assoc]
include J in
lemma Z79 : C.comp (C.comp h (A.eta (M.F.obj Y))) (M.F.map (C.comp h (A.F.map (M.eta Y)))) = C.comp (C.comp h (A.F.map (M.eta Y))) (C.comp (A.F.map (C.comp h (A.eta (M.F.obj Y)))) (L.lam Y)):=by
 simp only[C.assoc,A.F.map_comp,M.F.map_comp]
 have l4':∀ {W:C.Obj} (r:C.Hom W (A.F.obj (M.F.obj Y))), C.comp (Z37 L Y) (C.comp (A.F.map (M.eta (A.F.obj (M.F.obj Y)))) (C.comp (A.F.map (A.eta (M.F.obj Y))) r))=r:=by
   intro W r; rw[<- C.assoc (A.F.map (M.eta _)),<- C.assoc (Z37 L Y),Z110,C.id_comp]
 have eM:=congrArg A.F.map (M.eta_nat h); simp only[A.F.map_comp] at eM
 rw[<- C.assoc (A.F.map (M.eta Y)) (A.F.map h),<- eM,C.assoc, <- C.assoc h (A.F.map (M.F.map h)),<- J,C.assoc,l4']
 rw[cc (A.eta_nat (M.F.map h)).symm,(A.eta_nat (M.F.map (A.F.map (M.eta Y)))).symm, <- C.assoc h (A.F.map (M.F.map h)),<- J,C.assoc,Z112]
include J in
lemma Z72 : C.comp (C.comp h (A.F.map (M.eta Y))) (A.F.map (C.comp h (A.eta (M.F.obj Y))))=h:=by
 simp only[C.assoc,A.F.map_comp,M.F.map_comp]; have eM:=congrArg A.F.map (M.eta_nat h); simp only[A.F.map_comp] at eM
 rw[<- C.assoc (A.F.map (M.eta Y)) (A.F.map h),<- eM,C.assoc,<- C.assoc h,<- J,C.assoc,Z110, C.comp_id]
end TB
def toBialg (a:Qj (Z57 L)):Qh L where
  carrier:=a.carrier
  addAct:=C.comp a.act (A.F.map (M.eta a.carrier))
  mulAct:=C.comp a.act (A.eta (M.F.obj a.carrier))
  add_eta:=Z80 a.carrier a.act a.act_eta
  add_mu:=Z85 L a.carrier a.act a.act_mu
  mul_eta:=Z78 a.carrier a.act a.act_eta
  mul_mu:=Z84 L a.carrier a.act a.act_mu
  distrib:=Z79 L a.carrier a.act a.act_mu
def fromBialg (b:Qh L):Qj (Z57 L) where
  carrier:=b.carrier
  act:=C.comp b.addAct (A.F.map b.mulAct)
  act_eta:=by
   show C.comp (C.comp b.addAct (A.F.map b.mulAct)) (C.comp (A.eta _) (M.eta _))=_
   rw[C.assoc,<- C.assoc (A.F.map b.mulAct),A.eta_nat,C.assoc,b.mul_eta,<- C.assoc, b.add_eta,C.id_comp]
  act_mu:=by
   show C.comp (C.comp b.addAct (A.F.map b.mulAct)) (Z37 L b.carrier) = C.comp (C.comp b.addAct (A.F.map b.mulAct)) (A.F.map (M.F.map (C.comp b.addAct (A.F.map b.mulAct))))
   unfold Z37; simp only[C.assoc,A.F.map_comp,M.F.map_comp]; have e1:=congrArg A.F.map (congrArg A.F.map b.mul_mu)
   simp only[A.F.map_comp,M.F.map_comp] at e1; have e2:=congrArg A.F.map b.distrib; simp only[A.F.map_comp,M.F.map_comp] at e2
   have e3:=congrArg A.F.map (L.lam_nat b.mulAct); simp only[A.F.map_comp,M.F.map_comp] at e3; rw[cc (A.mu_nat b.mulAct),cc b.add_mu,cc e1,cc e2]
   try simp only[C.assoc]
   rw[<- e3]
lemma Z97 (a:Qj (Z57 L)):fromBialg L (toBialg L a)=a:=by
 cases a with
 | mk Y h he J =>
 have key:=Z72 L Y h J; simp only[fromBialg,toBialg]; congr 1
lemma Z94 (b:Qh L):toBialg L (fromBialg L b)=b:=by
 cases b with
 | mk Y α β B H h3 h4 h5 =>
 show DistBialg.mk Y (C.comp (C.comp α (A.F.map β)) (A.F.map (M.eta Y))) (C.comp (C.comp α (A.F.map β)) (A.eta (M.F.obj Y))) _ _ _ _ _=DistBialg.mk Y α β B H h3 h4 h5
 congr 1
 . rw[C.assoc,<- A.F.map_comp,h3,A.F.map_id,C.comp_id]
 . rw[C.assoc,A.eta_nat,<- C.assoc,B,C.id_comp]
lemma Z107:∃ (AM:Monad C), (∀ X,AM.F.obj X=A.F.obj (M.F.obj X)) ∧ (∃ (Bf:Qj AM->Qh L) (Bd:Qh L->Qj AM), (∀ a,Bd (Bf a)=a) ∧ (∀ b,Bf (Bd b)=b)) :=
 ⟨Z57 L,λ _=>rfl,toBialg L,fromBialg L,Z97 L,Z94 L⟩
end Beck
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section P2
variable {X:Type}
def Z13 (op:X->X->X) (e:X):{n:Nat}->(Fin n->X)->X
 | 0,_=>e
 | n+1,f=>op (Z13 op e (λ i=>f i.castSucc)) (f (aA n))
lemma Z23 (op:X->X->X) (e:X) {n:Nat} {f g:Fin n->X} (h:∀ i,f i=g i) : Z13 op e f=Z13 op e g:=by
 rw[funext h]
section Mon
variable (op:X->X->X) (e:X) (O:∀ a b c,op (op a b) c=op a (op b c))
 (U:∀ a b,op a b=op b a) (hn:∀ a,op e a=a)
include O U hn in
lemma Z28 (a:Nat):∀ (b:Nat) (f:Fin (a+b)->X), Z13 op e f=op (Z13 op e (λ i:Fin a=>f ⟨i.1,by omega⟩)) (Z13 op e (λ j:Fin b=>f ⟨a+j.1,by omega⟩))
 | 0,f=>by show Z13 op e f=op (Z13 op e _) e; rw[U,hn]; rfl
 | b+1,f=>by
  show op (Z13 op e (λ i=>f i.castSucc)) (f (aA (a+b))) = op (Z13 op e (λ i:Fin a=>f ⟨i.1,by omega⟩)) (op (Z13 op e (λ j:Fin b=>f ⟨a+j.1,by omega⟩)) (f ⟨a+b,by omega⟩))
  have ih:=congrArg (λ z=>op z (f (aA (a+b)))) (Z28 a b (λ i=>f i.castSucc))
  refine ih.trans ?_; show op (op _ _) _=_; rw[O]; rfl
def Z62 (g:Nat->X):Nat->X
 | 0=>e
 | k+1=>op (Z62 g k) (g k)
lemma Z22:∀ (m:Nat) (f g:Nat->X),(∀ i,i<m->f i=g i) -> Z62 op e f m=Z62 op e g m
 | 0,_,_,_=>rfl
 | m+1,f,g,h=>by show op (Z62 op e f m) (f m)=op (Z62 op e g m) (g m); rw[Z22 m f g (λ i D=>h i (by omega)),h m (by omega)]
def skp (t i:Nat):Nat:=if i<t then i else i+1
include O U in
lemma Z59:∀ (m:Nat) (g:Nat->X) (t:Nat),t<=m -> Z62 op e g (m+1)=op (Z62 op e (λ i=>g (skp t i)) m) (g t)
 | 0,g,t,ht=>by
  have:t=0:=by omega
  subst this; rfl
 | m+1,g,t,ht=>by
  by_cases htm:t=m+1
  . subst htm; show op (Z62 op e g (m+1)) (g (m+1))=_; congr 1; apply Z22; intro i D; simp only[skp,if_pos D]
  . have ih:=Z59 m g t (by omega)
    show op (Z62 op e g (m+1)) (g (m+1)) = op (op (Z62 op e (λ i=>g (skp t i)) m) (g (skp t m))) (g t)
    rw[ih]; have hs:skp t m=m+1:=by simp only[skp]; rw[if_neg (by omega)]
    rw[hs,O,U (g t),<- O]
lemma Z48:∀ (a b:Nat) (σ:Nat->Nat),(∀ i,i<a->σ i<b) -> (∀ i j,i<a->j<a->σ i=σ j->i=j)->a<=b
 | 0,_,_,_,_=>Nat.zero_le _
 | a+1,0,σ,h,_=>absurd (h 0 (by omega)) (by omega)
 | a+1,b+1,σ,h,D=>by
  let m:=σ a; have J:m<b+1:=h a (by omega)
  have hv:∀ i,i<a->σ i≠m:=by
   intro i hr hB; have:=D i a (by omega) (by omega) hB
   omega
  let τ:Nat->Nat:=λ i=>if σ i<m then σ i else σ i-1
  have hτ:∀ i,i<a->τ i<b:=by
   intro i hr; have B:=h i (by omega)
   have H:=hv i hr; simp only[τ]
   split<;>omega
  have hC:∀ i j,i<a->j<a->τ i=τ j->i=j:=by
   intro i j hr hD E; have B:=hv i hr; have H:=hv j hD
   have key:σ i=σ j:=by
    simp only[τ] at E
    split at E<;>split at E<;>omega
   exact D i j (by omega) (by omega) key
  have:=Z48 a b τ hτ hC; omega
include O U in
lemma Z42:∀ (m:Nat) (f:Nat->X) (σ:Nat->Nat),(∀ i,i<m->σ i<m) -> (∀ i j,i<m->j<m->σ i=σ j->i=j) -> Z62 op e (λ i=>f (σ i)) m=Z62 op e f m
 | 0,_,_,_,_=>rfl
 | m+1,f,σ,hw,hp=>by
  have hE:∃ t,t<m+1∧σ t=m:=by
   apply Classical.byContradiction; intro hF
   have hlt:∀ i,i<m+1->σ i<m:=by
    intro i D; have B:=hw i D; have H:σ i≠m:=λ h3=>hF ⟨i,D,h3⟩
    omega
   have:=Z48 (m+1) m σ hlt hp; omega
  have ⟨t,ht,hx⟩:=hE; rw[Z59 op e O U m (λ i=>f (σ i)) t (by omega)]
  show op (Z62 op e (λ i=>f (σ (skp t i))) m) (f (σ t))=op (Z62 op e f m) (f m)
  rw[hx]; congr 1; apply Z42 m f (λ i=>σ (skp t i))
  . intro i D; have B:skp t i<m+1:=by simp only[skp]; split<;>omega
    have H:=hw _ B
    have h3:σ (skp t i)≠m:=by
     intro h4; rw[<- hx] at h4; have:=hp _ _ B ht h4; simp only[skp] at this
     split at this<;>omega
    omega
  . intro i j D hj E; have hG:skp t i<m+1:=by simp only[skp]; split<;>omega
    have hH:skp t j<m+1:=by simp only[skp]; split<;>omega
    have:=hp _ _ hG hH E; simp only[skp] at this
    split at this<;>split at this<;>omega
def Z88 {n:Nat} (f:Fin n->X) (k:Nat):X:=if h:k<n then f ⟨k,h⟩ else e
lemma Z20:∀ {n:Nat} (f:Fin n->X),Z13 op e f=Z62 op e (Z88 e f) n
 | 0,_=>rfl
 | n+1,f=>by
  show op (Z13 op e (λ i=>f i.castSucc)) (f (aA n))=op (Z62 op e (Z88 e f) n) (Z88 e f n)
  rw[Z20 (λ i=>f i.castSucc)]
  congr 1
  . apply Z22; intro i D; simp only[Z88,dif_pos D,dif_pos (Nat.lt_succ_of_lt D)]; rfl
  . simp only[Z88,dif_pos (aE n)]; rfl
include O U in
lemma Z60 {n:Nat} (σ:FinPerm n) (f:Fin n->X) : Z13 op e (λ i=>f (σ.toFun i))=Z13 op e f:=by
 rw[Z20,Z20]; let τ:Nat->Nat:=λ k=>if h:k<n then (σ.toFun ⟨k,h⟩).val else k
 have hJ:∀ k,k<n->Z88 e (λ i=>f (σ.toFun i)) k=Z88 e f (τ k):=by intro k I; simp only[Z88,τ,dif_pos I,dif_pos (σ.toFun ⟨k,I⟩).isLt]
 rw[Z22 op e n _ _ hJ]; apply Z42 op e O U n (Z88 e f) τ
 . intro i D; simp only[τ,dif_pos D]; exact (σ.toFun ⟨i,D⟩).isLt
 . intro i j D hj E
   simp only[τ,dif_pos D,dif_pos hj] at E; have B:=congrArg σ.invFun (aB E); rw[σ.left_inv,σ.left_inv] at B; exact congrArg Fin.val B
include O U hn in
lemma Z38:∀ {k:Nat} (js:Fin k->Nat) (xs:∀ i:Fin k,Fin (js i)->X), Z13 op e (Qd js xs)=Z13 op e (λ i=>Z13 op e (xs i))
 | 0,_,_=>rfl
 | k+1,js,xs=>by
  have B:=Z28 op e O U hn (Qg (λ i:Fin k=>js i.castSucc)) (js ⟨k,aE k⟩) (Qd js xs)
  refine B.trans ?_; show _=op (Z13 op e (λ i:Fin k=>Z13 op e (xs i.castSucc))) (Z13 op e (xs (aA k)))
  congr 1
  . rw[<- Z38 (λ i:Fin k=>js i.castSucc) (λ i=>xs i.castSucc)]
    apply Z23; intro i; simp only[Qd]; rw[dif_pos i.isLt]
  . apply Z23
    intro j; simp only[Qd]; rw[dif_neg (Nat.not_lt.mpr (aF _ _))]; congr 1; apply aB; exact Nat.add_sub_cancel_left _ _
lemma Z61 {N N':Nat} (h:N=N') (f:Fin N'->X) : Z13 op e (λ i:Fin N=>f (aC h i))=Z13 op e f:=by
 subst h; rfl
end Mon
section Dist
variable (R:Qa X)
lemma Z74 (c:X):∀ {m:Nat} (g:Fin m->X), R.mul c (Z13 R.add R.zero g)=Z13 R.add R.zero (λ j=>R.mul c (g j))
 | 0,_=>Z18 R c
 | m+1,g=>by
  show R.mul c (R.add (Z13 R.add R.zero (λ i=>g i.castSucc)) (g (aA m))) = R.add (Z13 R.add R.zero (λ i=>R.mul c (g i.castSucc))) (R.mul c (g (aA m)))
  rw[R.left_distrib,Z74 c (λ i=>g i.castSucc)]
lemma Z55 {P m Bb:Nat} (h:Bb<P*m):Bb/m<P :=
 Nat.div_lt_of_lt_mul (by rw[Nat.mul_comm]; exact h)
lemma Z30 {P m Bb:Nat} (h:Bb<P*m):0<m:=by
 cases m with
 | zero=>rw[Nat.mul_zero] at h; omega
 | succ m=>omega
lemma Z31 {m:Nat} (g:Fin m->X):∀ (P:Nat) (f:Fin P->X), R.mul (Z13 R.add R.zero f) (Z13 R.add R.zero g) = Z13 R.add R.zero (λ Bb:Fin (P*m)=>R.mul (f ⟨Bb.val/m,Z55 Bb.isLt⟩) (g ⟨Bb.val%m,Nat.mod_lt _ (Z30 Bb.isLt)⟩))
 | 0,f=>by show R.mul R.zero _=_; rw[R.zero_mul]; rw[<- Z61 R.add R.zero (Nat.zero_mul m).symm]; rfl
 | P+1,f=>by
  show R.mul (R.add (Z13 R.add R.zero (λ i=>f i.castSucc)) (f (aA P))) _=_
  rw[Z7,Z31 g P (λ i=>f i.castSucc),Z74]
  have ho:P*m+m=(P+1)*m:=by rw[Nat.succ_mul]
  rw[<- Z61 R.add R.zero ho]
  have B:=Z28 R.add R.zero R.add_assoc R.add_comm R.zero_add (P*m) m (λ i:Fin (P*m+m)=>R.mul (f ⟨(aC ho i).val/m, Z55 (aC ho i).isLt⟩) (g ⟨(aC ho i).val%m, Nat.mod_lt _ (Z30 (aC ho i).isLt)⟩))
  refine Eq.trans ?_ B.symm; congr 1; apply Z23; intro j; have J:0<m:=by have:=j.isLt; omega
  congr 2
  . apply aB; show P=(P*m+j.1)/m; rw[aG,Nat.add_mul_div_right _ _ J,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  . apply aB; show j.1=(P*m+j.1)%m; rw[aG,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
lemma Z56:∀ {k:Nat} (js:Fin k->Nat) (xs:∀ i:Fin k,Fin (js i)->X), Z13 R.mul R.one (λ i=>Z13 R.add R.zero (xs i)) = Z13 R.add R.zero (λ Bb:Fin (finProd js)=>Z13 R.mul R.one (λ i=>xs i (Qe js Bb i)))
 | 0,_,_=>by show R.one=R.add R.zero R.one; rw[R.zero_add]
 | k+1,js,xs=>by
  show R.mul (Z13 R.mul R.one (λ i:Fin k=>Z13 R.add R.zero (xs i.castSucc))) (Z13 R.add R.zero (xs (aA k)))=_
  rw[Z56 (λ i:Fin k=>js i.castSucc) (λ i=>xs i.castSucc),Z31]
  apply Z23; intro Bb
  show _=R.mul (Z13 R.mul R.one (λ i:Fin k=>xs i.castSucc (Qe js Bb i.castSucc))) (xs (aA k) (Qe js Bb (aA k)))
  congr 2
  . funext i; simp only[Qe]; rw[dif_pos (show (i.castSucc:Fin (k+1)).val<k from i.isLt)]; rfl
  . simp only[Qe,Fin.val_last,Nat.lt_irrefl,dite_false]; rfl
end Dist
end P2
end OMA.mo_243786_proof
namespace OMA.mo_243786_proof
open OMA.S_mo_243786
section P2b
variable {X:Type}
def fromRig (R:Qa X):Qf Qi X where
  evalAdd _ xs:=Z13 R.add R.zero xs
  evalAdd_id x:=R.zero_add x
  evalAdd_sym σ _ xs:=(Z60 R.add R.zero R.add_assoc R.add_comm σ xs).symm
  evalAdd_comp js _ _ xs:=Z38 R.add R.zero R.add_assoc R.add_comm R.zero_add js xs
  evalMul _ xs:=Z13 R.mul R.one xs
  evalMul_id x:=R.one_mul x
  evalMul_sym σ _ xs:=(Z60 R.mul R.one R.mul_assoc R.mul_comm σ xs).symm
  evalMul_comp js _ _ xs:=Z38 R.mul R.one R.mul_assoc R.mul_comm R.one_mul js xs
  distrib js _ _ xs:=Z56 R js xs
def pair (a b:X):Fin 2->X:=λ i=>if i.1=0 then a else b
def js2 (p q:Nat):Fin 2->Nat:=λ i=>match i with
  | ⟨0,_⟩=>p
  | ⟨_+1,_⟩=>q
def xs2 {p q:Nat} (f:Fin (p+q)->X):∀ i:Fin 2,Fin (js2 p q i)->X:=λ i =>
  match i with
  | ⟨0,_⟩=>λ j=>f ⟨j.1,Nat.lt_of_lt_of_le (show j.1<p from j.isLt) (aF p q)⟩
  | ⟨_+1,_⟩=>λ j=>f ⟨p+j.1,Nat.add_lt_add_left (show j.1<q from j.isLt) p⟩
lemma Z40 (p q:Nat):Qg (js2 p q)=p+q:=by show 0+p+q=p+q; omega
lemma Z21 {p q:Nat} (f:Fin (p+q)->X) (i:Fin (Qg (js2 p q))) : Qd (js2 p q) (xs2 f) i=f ⟨i.1,by have h:=i.isLt; exact Nat.lt_of_lt_of_eq h (Z40 p q)⟩:=by
 have D:i.1<0+p+q:=i.isLt; simp only[Qd]; by_cases h:i.1<0+p
 . rw[dif_pos (show i.1<Qg (λ j:Fin 1=>js2 p q j.castSucc) from h)]
   rw[dif_neg (show ¬ (i.1<Qg (λ j:Fin 0=>(λ j:Fin 1=>js2 p q j.castSucc) j.castSucc)) from
     Nat.not_lt_zero _)]
   show f _=f _; congr 1
 . rw[dif_neg (show ¬ (i.1<Qg (λ j:Fin 1=>js2 p q j.castSucc)) from h)]
   show f _=f _; congr 1; apply aB; show p+(i.1-(0+p))=i.1; omega
variable (A:Qf Qi X)
lemma Z6 {n:Nat} {f g:Fin n->X} (h:∀ i,f i=g i) : A.evalAdd (n:=n) () f=A.evalAdd () g:=by rw[funext h]
lemma Z5 {n:Nat} {f g:Fin n->X} (h:∀ i,f i=g i) : A.evalMul (n:=n) () f=A.evalMul () g:=by rw[funext h]
lemma Z90 {N N':Nat} (h:N=N') (g:Fin N'->X) : A.evalAdd (n:=N) () (λ i=>g (aC h i))=A.evalAdd (n:=N') () g:=by
 subst h; rfl
lemma Z89 {N N':Nat} (h:N=N') (g:Fin N'->X) : A.evalMul (n:=N) () (λ i=>g (aC h i))=A.evalMul (n:=N') () g:=by
 subst h; rfl
lemma Z29 (f:Fin 1->X):A.evalAdd () f=f 0:=by rw[<- A.evalAdd_id (f 0)]; apply Z6; intro i; congr 1; apply aB; have:=i.isLt; show i.1=0; omega
lemma Z52 (f:Fin 1->X):A.evalMul () f=f 0:=by rw[<- A.evalMul_id (f 0)]; apply Z5; intro i; congr 1; apply aB; have:=i.isLt; show i.1=0; omega
lemma Z36 (p q:Nat) (f:Fin (p+q)->X) : A.evalAdd () f=A.evalAdd () (pair (A.evalAdd () (λ i:Fin p=>f ⟨i.1,by omega⟩)) (A.evalAdd () (λ j:Fin q=>f ⟨p+j.1,by omega⟩))):=by
 have hc:=A.evalAdd_comp (js2 p q) () (λ _=>()) (xs2 f)
 have Q:Qg (js2 p q)=p+q:=Z40 p q
 have e1:A.evalAdd (n:=Qg (js2 p q)) () (Qd (js2 p q) (xs2 f))=A.evalAdd () f:=by rw[<- Z90 A Q f]; apply Z6; intro i; rw[Z21]; rfl
 rw[<- e1]; refine hc.trans ?_; apply Z6; intro i
 match i with
 | ⟨0,_⟩=>rfl
 | ⟨1,_⟩=>rfl
lemma Z35 (p q:Nat) (f:Fin (p+q)->X) : A.evalMul () f=A.evalMul () (pair (A.evalMul () (λ i:Fin p=>f ⟨i.1,by omega⟩)) (A.evalMul () (λ j:Fin q=>f ⟨p+j.1,by omega⟩))):=by
 have hc:=A.evalMul_comp (js2 p q) () (λ _=>()) (xs2 f)
 have Q:Qg (js2 p q)=p+q:=Z40 p q
 have e1:A.evalMul (n:=Qg (js2 p q)) () (Qd (js2 p q) (xs2 f))=A.evalMul () f:=by rw[<- Z89 A Q f]; apply Z5; intro i; rw[Z21]; rfl
 rw[<- e1]; refine hc.trans ?_; apply Z5; intro i
 match i with
 | ⟨0,_⟩=>rfl
 | ⟨1,_⟩=>rfl
def Z100:FinPerm 2 where
  toFun i:=⟨1-i.1,by omega⟩
  invFun i:=⟨1-i.1,by omega⟩
  left_inv i:=by apply aB; show 1-(1-i.1)=i.1; have:=i.isLt; omega
  right_inv i:=by apply aB; show 1-(1-i.1)=i.1; have:=i.isLt; omega
def Z77 (a b c:X):Fin 3->X:=λ i=>if i.1=0 then a else if i.1=1 then b else c
def toRig:Qa X where
  zero:=A.evalAdd (n:=0) () (λ i=>i.elim0)
  one:=A.evalMul (n:=0) () (λ i=>i.elim0)
  add a b:=A.evalAdd () (pair a b)
  mul a b:=A.evalMul () (pair a b)
  add_assoc a b c:=by
   have B:=Z36 A 2 1 (Z77 a b c); have H:=Z36 A 1 2 (Z77 a b c)
   have e1:A.evalAdd () (pair (A.evalAdd () (pair a b)) c)=A.evalAdd () (Z77 a b c):=by
    rw[B]; apply Z6; intro i
    match i with
    | ⟨0,_⟩ =>
      show _=A.evalAdd () _; apply Z6; intro j
      match j with
      | ⟨0,_⟩=>rfl
      | ⟨1,_⟩=>rfl
    | ⟨1,_⟩=>show c=_; rw[Z29]; rfl
   have e2:A.evalAdd () (pair a (A.evalAdd () (pair b c)))=A.evalAdd () (Z77 a b c):=by
    rw[H]; apply Z6; intro i
    match i with
    | ⟨0,_⟩=>show a=_; rw[Z29]; rfl
    | ⟨1,_⟩ =>
      show _=A.evalAdd () _; apply Z6; intro j
      match j with
      | ⟨0,_⟩=>rfl
      | ⟨1,_⟩=>rfl
   rw[e1,e2]
  zero_add a:=by
   have h:=Z36 A 0 1 (λ _=>a)
   have e:A.evalAdd () (pair (A.evalAdd (n:=0) () (λ i=>i.elim0)) a) = A.evalAdd () (pair (A.evalAdd () (λ i:Fin 0=>a)) (A.evalAdd () (λ _:Fin 1=>a))):=by
     apply Z6; intro i
     match i with
     | ⟨0,_⟩=>show _=A.evalAdd () _; apply Z6; intro j; exact j.elim0
     | ⟨1,_⟩=>show a=_; rw[Z29]; rfl
   rw[e,<- h,Z29]
  add_comm a b:=by
   have h:=A.evalAdd_sym Z100 () (pair a b); refine h.trans ?_; apply Z6; intro i
   match i with
   | ⟨0,_⟩=>rfl
   | ⟨1,_⟩=>rfl
  mul_assoc a b c:=by
   have B:=Z35 A 2 1 (Z77 a b c); have H:=Z35 A 1 2 (Z77 a b c)
   have e1:A.evalMul () (pair (A.evalMul () (pair a b)) c)=A.evalMul () (Z77 a b c):=by
    rw[B]; apply Z5; intro i
    match i with
    | ⟨0,_⟩ =>
      show _=A.evalMul () _; apply Z5; intro j
      match j with
      | ⟨0,_⟩=>rfl
      | ⟨1,_⟩=>rfl
    | ⟨1,_⟩=>show c=_; rw[Z52]; rfl
   have e2:A.evalMul () (pair a (A.evalMul () (pair b c)))=A.evalMul () (Z77 a b c):=by
    rw[H]; apply Z5; intro i
    match i with
    | ⟨0,_⟩=>show a=_; rw[Z52]; rfl
    | ⟨1,_⟩ =>
      show _=A.evalMul () _; apply Z5; intro j
      match j with
      | ⟨0,_⟩=>rfl
      | ⟨1,_⟩=>rfl
   rw[e1,e2]
  one_mul a:=by
   have h:=Z35 A 0 1 (λ _=>a)
   have e:A.evalMul () (pair (A.evalMul (n:=0) () (λ i=>i.elim0)) a) = A.evalMul () (pair (A.evalMul () (λ i:Fin 0=>a)) (A.evalMul () (λ _:Fin 1=>a))):=by
     apply Z5; intro i
     match i with
     | ⟨0,_⟩=>show _=A.evalMul () _; apply Z5; intro j; exact j.elim0
     | ⟨1,_⟩=>show a=_; rw[Z52]; rfl
   rw[e,<- h,Z52]
  mul_comm a b:=by
   have h:=A.evalMul_sym Z100 () (pair a b); refine h.trans ?_; apply Z5; intro i
   match i with
   | ⟨0,_⟩=>rfl
   | ⟨1,_⟩=>rfl
  zero_mul a:=by
   have h:=A.distrib (js2 0 1) () (λ _=>()) (xs2 (p:=0) (q:=1) (λ _=>a))
   have e1:A.evalMul () (pair (A.evalAdd (n:=0) () (λ i=>i.elim0)) a) = A.evalMul () (λ i=>A.evalAdd () (xs2 (p:=0) (q:=1) (λ _=>a) i)):=by
     apply Z5; intro i
     match i with
     | ⟨0,_⟩=>show _=A.evalAdd () _; apply Z6; intro j; exact j.elim0
     | ⟨1,_⟩=>exact (Z29 A (xs2 (p:=0) (q:=1) (λ _=>a) ⟨1,by decide⟩)).symm
   rw[e1,h]; apply Z6; intro j; exact j.elim0
  left_distrib a b c:=by
   have h:=A.distrib (js2 1 2) () (λ _=>()) (xs2 (p:=1) (q:=2) (Z77 a b c))
   have e1:A.evalMul () (pair a (A.evalAdd () (pair b c))) = A.evalMul () (λ i=>A.evalAdd () (xs2 (p:=1) (q:=2) (Z77 a b c) i)):=by
     apply Z5; intro i
     match i with
     | ⟨0,_⟩=>exact (Z29 A (xs2 (p:=1) (q:=2) (Z77 a b c) ⟨0,by decide⟩)).symm
     | ⟨1,_⟩ =>
       show _=A.evalAdd () _; apply Z6; intro j
       match j with
       | ⟨0,_⟩=>rfl
       | ⟨1,_⟩=>rfl
   rw[e1,h]; apply Z6; intro j
   match j with
   | ⟨0,_⟩ =>
     show A.evalMul () (λ i=>xs2 (p:=1) (q:=2) (Z77 a b c) i (Qe (js2 1 2) ⟨0,by decide⟩ i))=A.evalMul () (pair a b)
     apply Z5; intro i
     match i with
     | ⟨0,_⟩=>rfl
     | ⟨1,_⟩=>rfl
   | ⟨1,_⟩ =>
     show A.evalMul () (λ i=>xs2 (p:=1) (q:=2) (Z77 a b c) i (Qe (js2 1 2) ⟨1,by decide⟩ i))=A.evalMul () (pair a c)
     apply Z5; intro i
     match i with
     | ⟨0,_⟩=>rfl
     | ⟨1,_⟩=>rfl
lemma Z26:∀ {n:Nat} (xs:Fin n->X), Z13 (toRig A).add (toRig A).zero xs=A.evalAdd () xs
 | 0,xs=>by
  show A.evalAdd (n:=0) () (λ i=>i.elim0)=A.evalAdd () xs
  apply Z6; intro i; exact i.elim0
 | n+1,xs=>by
  show A.evalAdd () (pair (Z13 (toRig A).add (toRig A).zero (λ i=>xs i.castSucc)) (xs (aA n))) = A.evalAdd () xs
  rw[Z26 (λ i=>xs i.castSucc),Z36 A n 1 xs,Z29]
  rfl
lemma Z25:∀ {n:Nat} (xs:Fin n->X), Z13 (toRig A).mul (toRig A).one xs=A.evalMul () xs
 | 0,xs=>by
  show A.evalMul (n:=0) () (λ i=>i.elim0)=A.evalMul () xs
  apply Z5; intro i; exact i.elim0
 | n+1,xs=>by
  show A.evalMul () (pair (Z13 (toRig A).mul (toRig A).one (λ i=>xs i.castSucc)) (xs (aA n))) = A.evalMul () xs
  rw[Z25 (λ i=>xs i.castSucc),Z35 A n 1 xs,Z52]
  rfl
lemma Z73:fromRig (toRig A)=A:=by
 have hA:∀ {n:Nat} (xs:Fin n->X),Z13 (toRig A).add (toRig A).zero xs=A.evalAdd () xs :=
   λ xs=>Z26 A xs
 have hM:∀ {n:Nat} (xs:Fin n->X),Z13 (toRig A).mul (toRig A).one xs=A.evalMul () xs :=
   λ xs=>Z25 A xs
 cases A
 simp only[fromRig]; congr 1
 . funext n c xs
   cases c
   exact hA xs
 . funext n c xs
   cases c
   exact hM xs
lemma Z63 (R:Qa X):toRig (fromRig R)=R:=by
 cases R with
 | mk z o ad mu B H h3 h4 h5 h6 h7 h8 =>
 simp only[toRig,fromRig]; congr 1
 . funext a b; show ad (ad z a) b=ad a b; rw[H]
 . funext a b; show mu (mu o a) b=mu a b; rw[h5]
lemma Z106 (X:Type) : ∃ (Be:Qf Qi X->Qa X) (Bc:Qa X->Qf Qi X), (∀ A,Bc (Be A)=A)∧(∀ R,Be (Bc R)=R) :=
 ⟨toRig,fromRig,Z73,Z63⟩
end P2b
end OMA.mo_243786_proof
open OMA.mo_243786_proof in
theorem OMA.solution : type_of% @OMA.S_mo_243786.main :=
 ⟨λ _ _ _ L=>Z107 L,λ X=>Z106 X,λ _ R=>Z105 R,Z104⟩
