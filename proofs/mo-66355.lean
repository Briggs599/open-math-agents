import OMAStatements.S_mo_66355
import Mathlib
open Fin renaming ext_iff → aA,ext → aB,sum_univ_eq_sum_range → aH,prod_univ_eq_prod_range → aJ,val_mk → aK,prod_univ_succ → aL
open Finset renaming sum_insert → aC,prod_range_succ' → aD,prod_range_succ → aE,sum_range_succ' → aF,sum_singleton → aG,sum_range_succ → aI,range → aM
open OMA.S_mo_66355 renaming cartanDrp1_1 → Qa,cartanA2rm1_2 → Qb,cartanDrp1_2 → Qc,cartanA2r_2 → Qd,isAffineCartanData → Qe,cartanA_1 → Qf,twistProd → Qg,dualCoxeter → Qh,twistRatio → Qi
namespace OMA.S_mo_66355.D132
open Finset
lemma Kl {N:ℕ} (f:Fin N->ℤ) (s:Finset (Fin N)) (h:∀ i,i∉s->f i=0):∑ i,f i=∑ i∈s,f i:=
 (Finset.sum_subset (Finset.subset_univ s) (λ x _ W=>h x W)).symm
lemma Ke {N:ℕ} (f:Fin N->ℤ) (a b:Fin N) (q:a.1≠b.1) (w:∀ i:Fin N,i.1≠a.1->i.1≠b.1->f i=0):∑ i,f i=f a+f b:=by
 rw[Kl f {a,b} (λ i S=>w i (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])))]
 rw[aC (by simp[aA,q]),aG]
lemma Z8 {N:ℕ} (f:Fin N->ℤ) (a b c:Fin N) (q:a.1≠b.1) (y:a.1≠c.1) (K:b.1≠c.1) (w:∀ i:Fin N,i.1≠a.1->i.1≠b.1->i.1≠c.1->f i=0):∑ i,f i=f a+f b+f c:=by
 rw[Kl f {a,b,c} (λ i S=>w i (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])))]
 rw[aC (by simp[aA,q,y]), aC (by simp[aA,K]),aG]
 ring
lemma Ko {N:ℕ} (f:Fin N->ℤ) (a b c d:Fin N) (q:a.1≠b.1) (y:a.1≠c.1) (E:a.1≠d.1) (K:b.1≠c.1) (F:b.1≠d.1) (P:c.1≠d.1) (w:∀ i:Fin N,i.1≠a.1->i.1≠b.1->i.1≠c.1->i.1≠d.1->f i=0):∑ i,f i=f a+f b+f c+f d:=by
 rw[Kl f {a,b,c,d} (λ i S=>w i (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])))]
 rw[aC (by simp[aA,q,y,E]), aC (by simp[aA,K,F]), aC (by simp[aA,P]),aG]
 ring
lemma Lc {N:ℕ} (f:Fin N->ℤ) (a b c d e:Fin N) (q:a.1≠b.1) (y:a.1≠c.1) (E:a.1≠d.1) (X:a.1≠e.1) (K:b.1≠c.1) (F:b.1≠d.1) (Y:b.1≠e.1) (P:c.1≠d.1) (C:c.1≠e.1) (hv:d.1≠e.1) (w:∀ i:Fin N,i.1≠a.1->i.1≠b.1->i.1≠c.1->i.1≠d.1->i.1≠e.1->f i=0):∑ i,f i=f a+f b+f c+f d+f e:=by
 rw[Kl f {a,b,c,d,e} (λ i S=>w i (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])) (λ h=>S (by simp[aB h])))]
 rw[aC (by simp[aA,q,y,E,X]), aC (by simp[aA,K,F,Y]), aC (by simp[aA,P,C]), aC (by simp[aA,hv]),aG]
 ring
lemma Km (n c:ℕ) (f:ℕ->ℕ) (h:∀ k<n,f k=c):∑ k∈aM n,f k=n*c:=by
 rw[Finset.sum_congr rfl (λ k T=>h k (Finset.mem_range.mp T))]
 simp
lemma Z9 (n:ℕ) (c:ℚ) (f:ℕ->ℚ) (h:∀ k<n,f k=c):∏ k∈aM n,f k=c^n:=by
 rw[Finset.prod_congr rfl (λ k T=>h k (Finset.mem_range.mp T))]
 simp
lemma Kf {N:ℕ} (A:Fin N->Fin N->ℤ) (D:Fin N->ℤ) (c:ℕ) (ks:Fin N->ℕ) (M:0<c) (B:∀ i,A i i=2) (H:∀ i j,i≠j->A i j<=0) (h3:∀ i,0<D i∧D i<=(c:ℤ)) (h4:∃ i,D i=(c:ℤ)) (h5:∀ i j,D i*A i j=D j*A j i) (h6:∀ i,0<ks i) (h7:∀ j,∑ i:Fin N,(ks i:ℤ)*A i j=0) (h8:∃ i,ks i=1):Qe A (λ i=>((D i:ℤ):ℚ)/((c:ℕ):ℚ)) ks:=by
 have Q:(0:ℚ)<(c:ℚ):=by exact_mod_cast M
 unfold Qe;refine ⟨B,H,λ i=> ?_,?_,λ i j=> ?_,h6,h7,λ g R=> ?_⟩
 . have ⟨p1,p2⟩:=h3 i;have q1:(0:ℚ)<((D i:ℤ):ℚ):=by exact_mod_cast p1
   have q2:((D i:ℤ):ℚ)<=(c:ℚ):=by exact_mod_cast p2
   exact ⟨div_pos q1 Q,(div_le_one Q).mpr q2⟩
 . have ⟨i,S⟩:=h4;refine ⟨i,?_⟩;show ((D i:ℤ):ℚ)/(c:ℚ)=1;rw[S,Int.cast_natCast];exact div_self (ne_of_gt Q)
 . show ((D i:ℤ):ℚ)/(c:ℚ)*((A i j:ℤ):ℚ)=((D j:ℤ):ℚ)/(c:ℚ)*((A j i:ℤ):ℚ)
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div];congr 1;exact_mod_cast h5 i j
 . have ⟨i,S⟩:=h8;have:=R i;rw[S] at this;exact Nat.dvd_one.mp this
lemma K0 (m:ℕ) (i j:Fin (m+1)):Qf m i j=Qf m j i:=by
 have:=i.isLt;have:=j.isLt;simp only[Qf,aA]
 (try split_ifs)<;>omega
def Kc (m:ℕ) (j i:Fin (m+1)):ℤ:=((1:ℕ):ℤ)*Qf m i j
lemma Kz (m:ℕ) (V:2<=m) (j:Fin (m+1)):∑ i,Kc m j i=0:=by
 have I:=j.isLt;rcases (show j.1=0∨j.1=m∨(1<=j.1∧j.1+1<=m) by omega) with h|h|⟨B,H⟩
 . have ⟨a,J⟩:∃ a:Fin (m+1),a.1=m:=⟨⟨m,by omega⟩,rfl⟩
   have ⟨c,M⟩:∃ c:Fin (m+1),c.1=1:=⟨⟨1,by omega⟩,rfl⟩
   rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
   . have e1:Kc m j a = -1:=by
       simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e2:Kc m j j=2:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e3:Kc m j c = -1:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2 q3;have:=i.isLt;simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
 . have ⟨a,J⟩:∃ a:Fin (m+1),a.1=m-1:=⟨⟨m-1,by omega⟩,rfl⟩
   have ⟨c,M⟩:∃ c:Fin (m+1),c.1=0:=⟨⟨0,by omega⟩,rfl⟩
   rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
   . have e1:Kc m j a = -1:=by
       simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e2:Kc m j j=2:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e3:Kc m j c = -1:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2 q3;have:=i.isLt;simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
 . have ⟨a,J⟩:∃ a:Fin (m+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
   have ⟨c,M⟩:∃ c:Fin (m+1),c.1=j.1+1:=⟨⟨j.1+1,by omega⟩,rfl⟩
   rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
   . have e1:Kc m j a = -1:=by
       simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e2:Kc m j j=2:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     have e3:Kc m j c = -1:=by simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2 q3;have:=i.isLt;simp only[Kc,Qf,aA]<;>(try split_ifs)<;>omega
lemma Kn (m:ℕ) (V:2<=m):Qe (Qf m) (λ _=>(1:ℚ)) (λ _=>1):=by
 unfold Qe
 refine ⟨λ i=>by simp[Qf],λ i j h=> ?_,λ i=>by norm_num,⟨0,rfl⟩, λ i j=> ?_,λ i=>by norm_num,λ j=>Kz m V j, λ g R=>Nat.dvd_one.mp (R 0)⟩
 . unfold Qf;rw[if_neg h]
   (try split_ifs)<;>omega
 . show (1:ℚ)*((Qf m i j:ℤ):ℚ)=(1:ℚ)*((Qf m j i:ℤ):ℚ);rw[K0 m i j]
lemma Kg (m:ℕ):Qh (λ _:Fin (m+1)=>1)=m+1:=by simp[Qh]
lemma Kp (m:ℕ):Qi 1 (λ _:Fin (m+1)=>(1:ℚ)) (λ _=>1)=1:=by simp[Qi]
lemma Kh (m:ℕ):Qg (λ _:Fin (m+1)=>(1:ℚ)) (λ _=>1)=1:=by simp[Qg]
def Z6 (r k:ℕ):ℕ:=if k=r then 1 else 2
def Kb (r k:ℕ):ℤ:=if k=0 then 4 else if k=r then 1 else 2
def Kd (r:ℕ) (j i:Fin (r+1)):ℤ:=((Z6 r i.1:ℕ):ℤ)*Qd r i j
lemma Ku (r:ℕ) (p:2<=r) (i j:Fin (r+1)) (Z:j.1=i.1+1):Kb r i.1*Qd r i j=Kb r j.1*Qd r j i:=by
 have:=j.isLt;rcases (show i.1=0∨(1<=i.1∧i.1+2<=r)∨i.1+1=r by omega) with h|h|h
 . simp (disch:=omega) only [Kb,Qd,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Kb,Qd,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Kb,Qd,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ky (r:ℕ) (p:2<=r) (i j:Fin (r+1)):Kb r i.1*Qd r i j=Kb r j.1*Qd r j i:=by
 have:=i.isLt;have:=j.isLt
 rcases (show i.1=j.1∨j.1=i.1+1∨i.1=j.1+1 ∨ (i.1+2<=j.1∨j.1+2<=i.1) by omega) with h | h | h | h
 . have Z:i=j:=aB h;subst Z;rfl
 . exact Ku r p i j h
 . exact (Ku r p j i h).symm
 . simp (disch:=omega) only [Kb,Qd,aA,if_pos,if_neg] <;> first | omega | simp
lemma Kx (r:ℕ) (p:2<=r) (j:Fin (r+1)):∑ i,Kd r j i=0:=by
 have I:=j.isLt;rcases (show j.1=0∨j.1=r∨(1<=j.1∧j.1+1<=r) by omega) with h|h|⟨B,H⟩
 . have ⟨b,O⟩:∃ b:Fin (r+1),b.1=1:=⟨⟨1,by omega⟩,rfl⟩
   rw[Ke _ j b (by omega) ?_]
   . have e1:Kd r j j=4:=by
       simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     have e2:Kd r j b = -4:=by simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2;have:=i.isLt;simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
 . have ⟨a,J⟩:∃ a:Fin (r+1),a.1=r-1:=⟨⟨r-1,by omega⟩,rfl⟩
   rw[Ke _ a j (by omega) ?_]
   . have e1:Kd r j a = -2:=by
       simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     have e2:Kd r j j=2:=by simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2;have:=i.isLt;simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
 . have ⟨a,J⟩:∃ a:Fin (r+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
   have ⟨c,M⟩:∃ c:Fin (r+1),c.1=j.1+1:=⟨⟨j.1+1,by omega⟩,rfl⟩
   rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
   . have e1:Kd r j a = -2:=by
       simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     have e2:Kd r j j=4:=by simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     have e3:Kd r j c = -2:=by simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
     omega
   . intro i q1 q2 q3;have:=i.isLt;simp only[Kd,Z6,Qd,aA]<;>(try split_ifs)<;>omega
lemma K6 (r:ℕ) (p:2<=r):Qe (Qd r) (λ i=>((Kb r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z6 r i.1):=by
 refine Kf (Qd r) (λ i=>Kb r i.1) 4 (λ i=>Z6 r i.1) (by norm_num) (λ i=> ?_) (λ i j h=> ?_) (λ i=> ?_) ⟨⟨0,by omega⟩,?_⟩ (λ i j=>Ky r p i j) (λ i=> ?_) (λ j=>Kx r p j) ⟨⟨r,by omega⟩,?_⟩
 . simp[Qd]
 . unfold Qd;rw[if_neg h]
   (try split_ifs)<;>omega
 . have:=i.isLt;simp only[Kb]<;>(try split_ifs)<;>omega
 . simp only[Kb]<;>(try split_ifs)<;>omega
 . simp only[Z6]<;>(try split_ifs)<;>omega
 . simp only[Z6]<;>(try split_ifs)<;>omega
lemma K7 (r:ℕ) (p:2<=r):Qh (λ i:Fin (r+1)=>Z6 r i.1)=2*r+1:=by
 unfold Qh
 rw[aH (Z6 r) (r+1),aI, Km r 2 (Z6 r) (λ k T=>by unfold Z6;rw[if_neg (by omega)])]
 have:Z6 r r=1:=by unfold Z6;rw[if_pos rfl]
 rw[this];ring
lemma K8 (r:ℕ) (p:2<=r):Qg (λ i:Fin (r+1)=>((Kb r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z6 r i.1)=1:=by
 obtain ⟨s,rfl⟩:∃ s,r=s+2:=⟨r-2,by omega⟩
 unfold Qg
 rw[aJ (λ k=>(((Z6 (s+2) k:ℕ):ℚ) * (((Kb (s+2) k:ℤ):ℚ)/((4:ℕ):ℚ)))^Z6 (s+2) k) (s+2+1)]
 rw[show s+2+1=s+1+1+1 by omega,aE,aD, Z9 (s+1) 1 _ ?_]
 . have k0:Z6 (s+2) 0=2:=by unfold Z6;rw[if_neg (by omega)]
   have d0:Kb (s+2) 0=4:=by unfold Kb;rw[if_pos rfl]
   have k1:Z6 (s+2) (s+1+1)=1:=by unfold Z6;rw[if_pos (by omega)]
   have d1:Kb (s+2) (s+1+1)=1:=by unfold Kb;rw[if_neg (by omega),if_pos (by omega)]
   rw[k0,d0,k1,d1];norm_num
 . intro k T;have k2:Z6 (s+2) (k+1)=2:=by unfold Z6;rw[if_neg (by omega)]
   have d2:Kb (s+2) (k+1)=2:=by unfold Kb;rw[if_neg (by omega),if_neg (by omega)]
   simp only[k2,d2];norm_num
def Z2 (k:ℕ):ℕ:=if k<=1 then 1 else 2
def Z4 (r k:ℕ):ℤ:=if k=r then 4 else 2
def Z1 (r:ℕ) (j i:Fin (r+1)):ℤ:=((Z2 i.1:ℕ):ℤ)*Qb r i j
lemma Kw (r:ℕ) (p:3<=r) (i j:Fin (r+1)) (Z:j.1=i.1+1):Z4 r i.1*Qb r i j=Z4 r j.1*Qb r j i:=by
 have:=j.isLt
 rcases (show i.1=0∨i.1=1∨(2<=i.1∧i.1+2<=r)∨i.1+1=r by omega) with h | h | h | h
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma Le (r:ℕ) (p:3<=r) (i j:Fin (r+1)):Z4 r i.1*Qb r i j=Z4 r j.1*Qb r j i:=by
 have:=i.isLt;have:=j.isLt
 rcases (show i.1=j.1∨j.1=i.1+1∨i.1=j.1+1 ∨ (i.1=0∧j.1=2)∨(i.1=2∧j.1=0) ∨ ((i.1+2<=j.1∨j.1+2<=i.1)∧¬ (i.1=0∧j.1=2) ∧ ¬ (i.1=2∧j.1=0)) by omega) with h | h | h | h | h | h
 . have Z:i=j:=aB h;subst Z;rfl
 . exact Kw r p i j h
 . exact (Kw r p j i h).symm
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Z4,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L3 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=0):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨b,O⟩:∃ b:Fin (r+1),b.1=2:=⟨⟨2,by omega⟩,rfl⟩
 rw[Ke _ j b (by omega) ?_]
 . have e1:Z1 r j j=2:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j b = -2:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L4 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=1):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨b,O⟩:∃ b:Fin (r+1),b.1=2:=⟨⟨2,by omega⟩,rfl⟩
 rw[Ke _ j b (by omega) ?_]
 . have e1:Z1 r j j=2:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j b = -2:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L5 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=2):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=0:=⟨⟨0,by omega⟩,rfl⟩
 have ⟨b,O⟩:∃ b:Fin (r+1),b.1=1:=⟨⟨1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=3:=⟨⟨3,by omega⟩,rfl⟩
 rw[Ko _ a b j c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_]
 . have e1:Z1 r j a = -1:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j b = -1:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z1 r j j=4:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e4:Z1 r j c = -2:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3 q4;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L6 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (B:3<=j.1) (H:j.1+2<=r):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=j.1+1:=⟨⟨j.1+1,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
 . have e1:Z1 r j a = -2:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j j=4:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z1 r j c = -2:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L7 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (B:j.1+1=r) (H:3<=j.1):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=r:=⟨⟨r,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
 . have e1:Z1 r j a = -2:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j j=4:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z1 r j c = -2:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma L8 (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=r):∑ i,Z1 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=r-1:=⟨⟨r-1,by omega⟩,rfl⟩
 rw[Ke _ a j (by omega) ?_]
 . have e1:Z1 r j a = -4:=by
     simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z1 r j j=4:=by
    simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2;have:=i.isLt
   simp (disch:=omega) only [Z1,Z2,Qb,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ld (r:ℕ) (p:3<=r) (j:Fin (r+1)):∑ i,Z1 r j i=0:=by
 have I:=j.isLt
 rcases (show j.1=0∨j.1=1∨j.1=2∨(3<=j.1∧j.1+2<=r) ∨
 (j.1+1=r∧3<=j.1)∨j.1=r by omega) with h | h | h | ⟨B,H⟩ | ⟨B,H⟩ | h
 . exact L3 r p j h
 . exact L4 r p j h
 . exact L5 r p j h
 . exact L6 r p j B H
 . exact L7 r p j B H
 . exact L8 r p j h
lemma Ls (r:ℕ) (p:3<=r):Qe (Qb r) (λ i=>((Z4 r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z2 i.1):=by
 refine Kf (Qb r) (λ i=>Z4 r i.1) 4 (λ i=>Z2 i.1) (by norm_num) (λ i=> ?_) (λ i j h=> ?_) (λ i=> ?_) ⟨⟨r,by omega⟩,?_⟩ (λ i j=>Le r p i j) (λ i=> ?_) (λ j=>Ld r p j) ⟨⟨0,by omega⟩,?_⟩
 . simp[Qb]
 . unfold Qb;rw[if_neg h]
   (try split_ifs)<;>omega
 . simp only[Z4]<;>(try split_ifs)<;>omega
 . simp only[Z4]<;>(try split_ifs)<;>omega
 . simp only[Z2]<;>(try split_ifs)<;>omega
 . simp only[Z2]<;>(try split_ifs)<;>omega
lemma Lt (r:ℕ) (p:3<=r):Qh (λ i:Fin (r+1)=>Z2 i.1)=2*r:=by
 obtain ⟨s,rfl⟩:∃ s,r=s+1:=⟨r-1,by omega⟩
 unfold Qh
 rw[aH Z2 (s+1+1),aF, aF, Km s 2 (λ k=>Z2 (k+1+1)) (λ k T=>by
    show Z2 (k+1+1)=2
    unfold Z2;rw[if_neg (by omega)])]
 have e0:Z2 0=1:=by unfold Z2;rw[if_pos (by omega)]
 have e1:Z2 (0+1)=1:=by unfold Z2;rw[if_pos (by omega)]
 rw[e0,e1];ring
lemma Lu (r:ℕ) (p:3<=r):Qg (λ i:Fin (r+1)=>((Z4 r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z2 i.1)=1:=by
 obtain ⟨s,rfl⟩:∃ s,r=s+3:=⟨r-3,by omega⟩
 unfold Qg
 rw[aJ (λ k=>(((Z2 k:ℕ):ℚ) * (((Z4 (s+3) k:ℤ):ℚ)/((4:ℕ):ℚ)))^Z2 k) (s+3+1)]
 rw[show s+3+1=s+1+1+1+1 by omega,aE,aD,aD, Z9 (s+1) 1 _ ?_]
 . have k0:Z2 0=1:=by unfold Z2;rw[if_pos (by omega)]
   have k1:Z2 (0+1)=1:=by unfold Z2;rw[if_pos (by omega)]
   have k3:Z2 (s+1+1+1)=2:=by unfold Z2;rw[if_neg (by omega)]
   have d0:Z4 (s+3) 0=2:=by unfold Z4;rw[if_neg (by omega)]
   have d1:Z4 (s+3) (0+1)=2:=by unfold Z4;rw[if_neg (by omega)]
   have d3:Z4 (s+3) (s+1+1+1)=4:=by unfold Z4;rw[if_pos (by omega)]
   rw[k0,k1,k3,d0,d1,d3];norm_num
 . intro k T;have k2:Z2 (k+1+1)=2:=by unfold Z2;rw[if_neg (by omega)]
   have d2:Z4 (s+3) (k+1+1)=2:=by unfold Z4;rw[if_neg (by omega)]
   simp only[k2,d2];norm_num
def Z7 (r k:ℕ):ℕ:=if k<=1∨r<=k then 1 else 2
def Z3 (r:ℕ) (j i:Fin (r+2)):ℤ:=((Z7 r i.1:ℕ):ℤ)*Qa r i j
lemma K1 (r:ℕ) (i j:Fin (r+2)):Qa r i j=Qa r j i:=by
 unfold Qa;have c1:(i=j)↔(j=i):=eq_comm
 have c2:((i.1=0∧j.1=2)∨(i.1=2∧j.1=0)) ↔
     ((j.1=0∧i.1=2)∨(j.1=2∧i.1=0)):=by omega
 have c3:((i.1=1∧j.1=2)∨(i.1=2∧j.1=1)) ↔
     ((j.1=1∧i.1=2)∨(j.1=2∧i.1=1)):=by omega
 have c4:((i.1=r∧j.1+1=r)∨(i.1+1=r∧j.1=r)) ↔
     ((j.1=r∧i.1+1=r)∨(j.1+1=r∧i.1=r)):=by omega
 have c5:((i.1=r+1∧j.1+1=r)∨(i.1+1=r∧j.1=r+1)) ↔
     ((j.1=r+1∧i.1+1=r)∨(j.1+1=r∧i.1=r+1)):=by omega
 have c6:((2<=i.1∧2<=j.1∧i.1 < r∧j.1 < r) ∧
     (i.1+1=j.1∨j.1+1=i.1)) ↔
     ((2<=j.1∧2<=i.1∧j.1 < r∧i.1 < r) ∧
     (j.1+1=i.1∨i.1+1=j.1)):=by omega
 simp only[c1,c2,c3,c4,c5,c6]
lemma Kr (r:ℕ) (p:3<=r) (i j:Fin (r+2)):(4:ℤ)*Qa r i j=4*Qa r j i:=by
 rw[K1 r i j]
lemma L9 (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=0):Z3 r j j=2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ma (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=0) (b:Fin (r+2)) (O:b.1=2):Z3 r j b = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lv (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=0) (b:Fin (r+2)) (O:b.1=2) (i:Fin (r+2)) (q1:i.1≠j.1) (q2:i.1≠b.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lf (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=0):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨b,O⟩:∃ b:Fin (r+2),b.1=2:=⟨⟨2,by omega⟩,rfl⟩
 rw[Ke _ j b (by omega) (λ i q1 q2=>Lv r p j h b O i q1 q2), L9 r p j h,Ma r p j h b O]
 all_goals norm_num
lemma Mb (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=1):Z3 r j j=2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mc (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=1) (b:Fin (r+2)) (O:b.1=2):Z3 r j b = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lw (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=1) (b:Fin (r+2)) (O:b.1=2) (i:Fin (r+2)) (q1:i.1≠j.1) (q2:i.1≠b.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lg (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=1):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨b,O⟩:∃ b:Fin (r+2),b.1=2:=⟨⟨2,by omega⟩,rfl⟩
 rw[Ke _ j b (by omega) (λ i q1 q2=>Lw r p j h b O i q1 q2), Mb r p j h,Mc r p j h b O]
 all_goals norm_num
lemma Md (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3) (a:Fin (r+2)) (J:a.1=0):Z3 r j a = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Me (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3) (b:Fin (r+2)) (O:b.1=1):Z3 r j b = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mf (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3):Z3 r j j=4:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mg (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3) (c:Fin (r+2)) (M:c.1=3):Z3 r j c = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mh (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3) (d:Fin (r+2)) (U:d.1=4):Z3 r j d = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lx (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3) (a:Fin (r+2)) (J:a.1=0) (b:Fin (r+2)) (O:b.1=1) (c:Fin (r+2)) (M:c.1=3) (d:Fin (r+2)) (U:d.1=4) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠b.1) (q3:i.1≠j.1) (q4:i.1≠c.1) (q5:i.1≠d.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lh (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:r=3):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=0:=⟨⟨0,by omega⟩,rfl⟩
 have ⟨b,O⟩:∃ b:Fin (r+2),b.1=1:=⟨⟨1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+2),c.1=3:=⟨⟨3,by omega⟩,rfl⟩
 have ⟨d,U⟩:∃ d:Fin (r+2),d.1=4:=⟨⟨4,by omega⟩,rfl⟩
 rw[Lc _ a b j c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (λ i q1 q2 q3 q4 q5=>Lx r p j B H a J b O c M d U i q1 q2 q3 q4 q5), Md r p j B H a J,Me r p j B H b O,Mf r p j B H,Mg r p j B H c M,Mh r p j B H d U]
 all_goals norm_num
lemma Mi (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r) (a:Fin (r+2)) (J:a.1=0):Z3 r j a = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mj (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r) (b:Fin (r+2)) (O:b.1=1):Z3 r j b = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mk (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r):Z3 r j j=4:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ml (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r) (c:Fin (r+2)) (M:c.1=3):Z3 r j c = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ly (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r) (a:Fin (r+2)) (J:a.1=0) (b:Fin (r+2)) (O:b.1=1) (c:Fin (r+2)) (M:c.1=3) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠b.1) (q3:i.1≠j.1) (q4:i.1≠c.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Li (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1=2) (H:4<=r):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=0:=⟨⟨0,by omega⟩,rfl⟩
 have ⟨b,O⟩:∃ b:Fin (r+2),b.1=1:=⟨⟨1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+2),c.1=3:=⟨⟨3,by omega⟩,rfl⟩
 rw[Ko _ a b j c (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (λ i q1 q2 q3 q4=>Ly r p j B H a J b O c M i q1 q2 q3 q4), Mi r p j B H a J,Mj r p j B H b O,Mk r p j B H,Ml r p j B H c M]
 all_goals norm_num
lemma Mm (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:3<=j.1) (H:j.1+2<=r) (a:Fin (r+2)) (J:a.1=j.1-1):Z3 r j a = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mn (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:3<=j.1) (H:j.1+2<=r):Z3 r j j=4:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mo (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:3<=j.1) (H:j.1+2<=r) (c:Fin (r+2)) (M:c.1=j.1+1):Z3 r j c = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lz (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:3<=j.1) (H:j.1+2<=r) (a:Fin (r+2)) (J:a.1=j.1-1) (c:Fin (r+2)) (M:c.1=j.1+1) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠j.1) (q3:i.1≠c.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lj (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:3<=j.1) (H:j.1+2<=r):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+2),c.1=j.1+1:=⟨⟨j.1+1,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) (λ i q1 q2 q3=>Lz r p j B H a J c M i q1 q2 q3), Mm r p j B H a J,Mn r p j B H,Mo r p j B H c M]
 all_goals norm_num
lemma Mp (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1) (a:Fin (r+2)) (J:a.1=r-2):Z3 r j a = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mq (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1):Z3 r j j=4:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mr (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1) (c:Fin (r+2)) (M:c.1=r):Z3 r j c = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ms (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1) (d:Fin (r+2)) (U:d.1=r+1):Z3 r j d = -1:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma L0 (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1) (a:Fin (r+2)) (J:a.1=r-2) (c:Fin (r+2)) (M:c.1=r) (d:Fin (r+2)) (U:d.1=r+1) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠j.1) (q3:i.1≠c.1) (q4:i.1≠d.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lk (r:ℕ) (p:3<=r) (j:Fin (r+2)) (B:j.1+1=r) (H:3<=j.1):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=r-2:=⟨⟨r-2,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+2),c.1=r:=⟨⟨r,by omega⟩,rfl⟩
 have ⟨d,U⟩:∃ d:Fin (r+2),d.1=r+1:=⟨⟨r+1,by omega⟩,rfl⟩
 rw[Ko _ a j c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (λ i q1 q2 q3 q4=>L0 r p j B H a J c M d U i q1 q2 q3 q4), Mp r p j B H a J,Mq r p j B H,Mr r p j B H c M,Ms r p j B H d U]
 all_goals norm_num
lemma Mt (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r) (a:Fin (r+2)) (J:a.1=r-1):Z3 r j a = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mu (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r):Z3 r j j=2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma L1 (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r) (a:Fin (r+2)) (J:a.1=r-1) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠j.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ll (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=r-1:=⟨⟨r-1,by omega⟩,rfl⟩
 rw[Ke _ a j (by omega) (λ i q1 q2=>L1 r p j h a J i q1 q2), Mt r p j h a J,Mu r p j h]
 all_goals norm_num
lemma Mv (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r+1) (a:Fin (r+2)) (J:a.1=r-1):Z3 r j a = -2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Mw (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r+1):Z3 r j j=2:=by
 have I:=j.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma L2 (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r+1) (a:Fin (r+2)) (J:a.1=r-1) (i:Fin (r+2)) (q1:i.1≠a.1) (q2:i.1≠j.1):Z3 r j i=0:=by
 have I:=j.isLt;have:=i.isLt
 simp (disch:=omega) only [Z3,Z7,Qa,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lm (r:ℕ) (p:3<=r) (j:Fin (r+2)) (h:j.1=r+1):∑ i,Z3 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+2),a.1=r-1:=⟨⟨r-1,by omega⟩,rfl⟩
 rw[Ke _ a j (by omega) (λ i q1 q2=>L2 r p j h a J i q1 q2), Mv r p j h a J,Mw r p j h]
 all_goals norm_num
lemma Kq (r:ℕ) (p:3<=r) (j:Fin (r+2)):∑ i,Z3 r j i=0:=by
 have I:=j.isLt
 rcases (show j.1=0∨j.1=1∨(j.1=2∧r=3)∨(j.1=2∧4<=r) ∨
 (3<=j.1∧j.1+2<=r)∨(j.1+1=r∧3<=j.1)∨j.1=r∨j.1=r+1
 by omega) with h | h | ⟨B,H⟩ | ⟨B,H⟩ | ⟨B,H⟩ | ⟨B,H⟩ | h | h
 . exact Lf r p j h
 . exact Lg r p j h
 . exact Lh r p j B H
 . exact Li r p j B H
 . exact Lj r p j B H
 . exact Lk r p j B H
 . exact Ll r p j h
 . exact Lm r p j h
lemma Kv (r:ℕ) (p:3<=r):Qe (Qa r) (λ _:Fin (r+2)=>((4:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z7 r i.1):=by
 refine Kf (Qa r) (λ _=>4) 4 (λ i=>Z7 r i.1) (by norm_num) (λ i=> ?_) (λ i j h=> ?_) (λ i=>by norm_num) ⟨0,by norm_num⟩ (λ i j=>Kr r p i j) (λ i=> ?_) (λ j=>Kq r p j) ⟨⟨0,by omega⟩,?_⟩
 . simp[Qa]
 . unfold Qa;rw[if_neg h]
   (try split_ifs)<;>omega
 . simp only[Z7,aK]<;>(try split_ifs)<;>omega
 . simp only[Z7,aK]<;>(try split_ifs)<;>omega
lemma Kj (r:ℕ) (p:3<=r):Qh (λ i:Fin (r+2)=>Z7 r i.1)=2*r:=by
 obtain ⟨s,rfl⟩:∃ s,r=s+3:=⟨r-3,by omega⟩
 unfold Qh;rw[aH (Z7 (s+3)) (s+3+2)]
 rw[show s+3+2=s+1+1+1+1+1 by omega,aI, aI,aF,aF, Km (s+1) 2 (λ k=>Z7 (s+3) (k+1+1)) (λ k T=>by
    show Z7 (s+3) (k+1+1)=2
    unfold Z7;rw[if_neg (by omega)])]
 have e0:Z7 (s+3) 0=1:=by unfold Z7;rw[if_pos (by omega)]
 have e1:Z7 (s+3) (0+1)=1:=by unfold Z7;rw[if_pos (by omega)]
 have e3:Z7 (s+3) (s+1+1+1)=1:=by unfold Z7;rw[if_pos (by omega)]
 have e4:Z7 (s+3) (s+1+1+1+1)=1:=by unfold Z7;rw[if_pos (by omega)]
 rw[e0,e1,e3,e4];ring
lemma Kk (r:ℕ) (p:3<=r):Qg (λ _:Fin (r+2)=>((4:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Z7 r i.1)=(4:ℚ)^(r-2):=by
 obtain ⟨s,rfl⟩:∃ s,r=s+3:=⟨r-3,by omega⟩
 unfold Qg
 rw[aJ (λ k=>(((Z7 (s+3) k:ℕ):ℚ) * (((4:ℤ):ℚ)/((4:ℕ):ℚ)))^Z7 (s+3) k) (s+3+2)]
 rw[show s+3+2=s+1+1+1+1+1 by omega,aE, aE,aD,aD, Z9 (s+1) 4 _ ?_]
 . have e0:Z7 (s+3) 0=1:=by unfold Z7;rw[if_pos (by omega)]
   have e1:Z7 (s+3) (0+1)=1:=by unfold Z7;rw[if_pos (by omega)]
   have e3:Z7 (s+3) (s+1+1+1)=1:=by unfold Z7;rw[if_pos (by omega)]
   have e4:Z7 (s+3) (s+1+1+1+1)=1:=by unfold Z7;rw[if_pos (by omega)]
   rw[e0,e1,e3,e4,show s+3-2=s+1 by omega]
   norm_num
 . intro k T;have k2:Z7 (s+3) (k+1+1)=2:=by unfold Z7;rw[if_neg (by omega)]
   simp only[k2];norm_num
def Bb (r k:ℕ):ℕ:=if k=0∨k=r then 1 else 2
def Ka (r k:ℕ):ℤ:=if k=0∨k=r then 2 else 4
def Z5 (r:ℕ) (j i:Fin (r+1)):ℤ:=((Bb r i.1:ℕ):ℤ)*Qc r i j
lemma Ki (r:ℕ) (p:3<=r) (i j:Fin (r+1)) (Z:j.1=i.1+1):Ka r i.1*Qc r i j=Ka r j.1*Qc r j i:=by
 have:=j.isLt;rcases (show i.1=0∨(1<=i.1∧i.1+2<=r)∨i.1+1=r by omega) with h|h|h
 . simp (disch:=omega) only [Ka,Qc,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Ka,Qc,aA,if_pos,if_neg] <;> first | omega | simp
 . simp (disch:=omega) only [Ka,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Kt (r:ℕ) (p:3<=r) (i j:Fin (r+1)):Ka r i.1*Qc r i j=Ka r j.1*Qc r j i:=by
 have:=i.isLt;have:=j.isLt
 rcases (show i.1=j.1∨j.1=i.1+1∨i.1=j.1+1 ∨ (i.1+2<=j.1∨j.1+2<=i.1) by omega) with h | h | h | h
 . have Z:i=j:=aB h;subst Z;rfl
 . exact Ki r p i j h
 . exact (Ki r p j i h).symm
 . simp (disch:=omega) only [Ka,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ln (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=0):∑ i,Z5 r j i=0:=by
 have I:=j.isLt;have ⟨b,O⟩:∃ b:Fin (r+1),b.1=1:=⟨⟨1,by omega⟩,rfl⟩
 rw[Ke _ j b (by omega) ?_]
 . have e1:Z5 r j j=2:=by
     simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z5 r j b = -2:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2;have:=i.isLt
   simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lo (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=1):∑ i,Z5 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=0:=⟨⟨0,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=2:=⟨⟨2,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
 . have e1:Z5 r j a = -2:=by
     simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z5 r j j=4:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z5 r j c = -2:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3;have:=i.isLt
   simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lp (r:ℕ) (p:3<=r) (j:Fin (r+1)) (B:2<=j.1) (H:j.1+2<=r):∑ i,Z5 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=j.1+1:=⟨⟨j.1+1,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
 . have e1:Z5 r j a = -2:=by
     simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z5 r j j=4:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z5 r j c = -2:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3;have:=i.isLt
   simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lq (r:ℕ) (p:3<=r) (j:Fin (r+1)) (B:j.1+1=r) (H:2<=j.1):∑ i,Z5 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=j.1-1:=⟨⟨j.1-1,by omega⟩,rfl⟩
 have ⟨c,M⟩:∃ c:Fin (r+1),c.1=r:=⟨⟨r,by omega⟩,rfl⟩
 rw[Z8 _ a j c (by omega) (by omega) (by omega) ?_]
 . have e1:Z5 r j a = -2:=by
     simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z5 r j j=4:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e3:Z5 r j c = -2:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2 q3;have:=i.isLt
   simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Lr (r:ℕ) (p:3<=r) (j:Fin (r+1)) (h:j.1=r):∑ i,Z5 r j i=0:=by
 have I:=j.isLt;have ⟨a,J⟩:∃ a:Fin (r+1),a.1=r-1:=⟨⟨r-1,by omega⟩,rfl⟩
 rw[Ke _ a j (by omega) ?_]
 . have e1:Z5 r j a = -2:=by
     simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   have e2:Z5 r j j=2:=by
    simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
   omega
 . intro i q1 q2;have:=i.isLt
   simp (disch:=omega) only [Z5,Bb,Qc,aA,if_pos,if_neg] <;> first | omega | simp
lemma Ks (r:ℕ) (p:3<=r) (j:Fin (r+1)):∑ i,Z5 r j i=0:=by
 have I:=j.isLt
 rcases (show j.1=0∨j.1=1∨(2<=j.1∧j.1+2<=r) ∨
 (j.1+1=r∧2<=j.1)∨j.1=r by omega) with h | h | ⟨B,H⟩ | ⟨B,H⟩ | h
 . exact Ln r p j h
 . exact Lo r p j h
 . exact Lp r p j B H
 . exact Lq r p j B H
 . exact Lr r p j h
lemma K2 (r:ℕ) (p:3<=r):Qe (Qc r) (λ i=>((Ka r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Bb r i.1):=by
 refine Kf (Qc r) (λ i=>Ka r i.1) 4 (λ i=>Bb r i.1) (by norm_num) (λ i=> ?_) (λ i j h=> ?_) (λ i=> ?_) ⟨⟨1,by omega⟩,?_⟩ (λ i j=>Kt r p i j) (λ i=> ?_) (λ j=>Ks r p j) ⟨⟨0,by omega⟩,?_⟩
 . simp[Qc]
 . unfold Qc;rw[if_neg h]
   (try split_ifs)<;>omega
 . simp only[Ka,aK]<;>(try split_ifs)<;>omega
 . show Ka r 1=((4:ℕ):ℤ);have hw:¬ (1=0∨1=r):=by omega
   simp only[Ka,hw,if_false]<;>norm_num
 . simp only[Bb,aK]<;>(try split_ifs)<;>omega
 . show Bb r 0=1;unfold Bb;split_ifs<;>omega
lemma K3 (r:ℕ) (p:3<=r):Qh (λ i:Fin (r+1)=>Bb r i.1)=2*r:=by
 obtain ⟨s,rfl⟩:∃ s,r=s+2:=⟨r-2,by omega⟩
 unfold Qh
 rw[aH (Bb (s+2)) (s+2+1), show s+2+1=s+1+1+1 by omega,aI, aF, Km (s+1) 2 (λ k=>Bb (s+2) (k+1)) (λ k T=>by
    show Bb (s+2) (k+1)=2
    unfold Bb;rw[if_neg (by omega)])]
 have e0:Bb (s+2) 0=1:=by unfold Bb;rw[if_pos (by omega)]
 have e1:Bb (s+2) (s+1+1)=1:=by unfold Bb;rw[if_pos (by omega)]
 rw[e0,e1];ring
lemma K4 (r:ℕ) (p:3<=r):Qg (λ i:Fin (r+1)=>((Ka r i.1:ℤ):ℚ)/((4:ℕ):ℚ)) (λ i=>Bb r i.1)=(4:ℚ)^(r-2):=by
 obtain ⟨s,rfl⟩:∃ s,r=s+2:=⟨r-2,by omega⟩
 unfold Qg
 rw[aJ (λ k=>(((Bb (s+2) k:ℕ):ℚ) * (((Ka (s+2) k:ℤ):ℚ)/((4:ℕ):ℚ)))^Bb (s+2) k) (s+2+1)]
 rw[show s+2+1=s+1+1+1 by omega,aE,aD, Z9 (s+1) 4 _ ?_]
 . have k0:Bb (s+2) 0=1:=by unfold Bb;rw[if_pos (by omega)]
   have k1:Bb (s+2) (s+1+1)=1:=by unfold Bb;rw[if_pos (by omega)]
   have d0:Ka (s+2) 0=2:=by unfold Ka;rw[if_pos (by omega)]
   have d1:Ka (s+2) (s+1+1)=2:=by unfold Ka;rw[if_pos (by omega)]
   rw[k0,k1,d0,d1,show s+2-2=s by omega]
   push_cast;ring
 . intro k T;have k2:Bb (s+2) (k+1)=2:=by unfold Bb;rw[if_neg (by omega)]
   have d2:Ka (s+2) (k+1)=4:=by unfold Ka;rw[if_neg (by omega)]
   simp only[k2,d2];norm_num
lemma K5:Qe cartanA2_2 (λ i=>((![4,1] i:ℤ):ℚ)/((4:ℕ):ℚ)) ![2,1]:=
 Kf cartanA2_2 ![4,1] 4 ![2,1] (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1,rfl⟩
lemma K9:Qe cartanD4_3 (λ i=>((![1,1,3] i:ℤ):ℚ)/((3:ℕ):ℚ)) ![1,2,3]:=
 Kf cartanD4_3 ![1,1,3] 3 ![1,2,3] (by norm_num) (by decide) (by decide) (by decide) ⟨2,by decide⟩ (by decide) (by decide) (by decide) ⟨0,rfl⟩
lemma La:Qe cartanE6_1 (λ _=>((4:ℤ):ℚ)/((4:ℕ):ℚ)) ![1,2,3,2,1,2,1]:=
 Kf cartanE6_1 (λ _=>4) 4 ![1,2,3,2,1,2,1] (by norm_num) (by decide) (by decide) (by decide) ⟨0,by decide⟩ (by decide) (by decide) (by decide) ⟨0,rfl⟩
lemma Lb:Qe cartanE6_2 (λ i=>((![2,2,2,4,4] i:ℤ):ℚ)/((4:ℕ):ℚ)) ![1,2,3,4,2]:=
 Kf cartanE6_2 ![2,2,2,4,4] 4 ![1,2,3,4,2] (by norm_num) (by decide) (by decide) (by decide) ⟨3,by decide⟩ (by decide) (by decide) (by decide) ⟨0,rfl⟩
lemma main_proof:type_of% @OMA.S_mo_66355.main:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 ·
   refine ⟨λ _=>1,λ _=>1,λ i=>((![4,1] i:ℤ):ℚ)/((4:ℕ):ℚ),![2,1], Kn 2 le_rfl,K5,rfl,?_,?_,Kp 2,?_,?_,Kh 2⟩
   . rw[Kg 2];decide
   . rw[Kg 2]
   . norm_num [Qi]
   . rw[Kh 2];norm_num [Qg,aL]
 ·
   intro r p
   refine ⟨λ _=>1,λ _=>1,λ i=>((Kb r i.1:ℤ):ℚ)/((4:ℕ):ℚ), λ i=>Z6 r i.1,Kn (2*r) (by omega),K6 r p,?_,?_, Kg (2*r),Kp (2*r),?_,?_,Kh (2*r)⟩
   . show Z6 r 0=2;unfold Z6;rw[if_neg (by omega)]
   . rw[Kg (2*r),K7 r p]
   . show ((Z6 r 0:ℕ):ℚ) / (((2:ℕ):ℚ)*(((Kb r 0:ℤ):ℚ)/((4:ℕ):ℚ)))=1
     have k0:Z6 r 0=2:=by unfold Z6;rw[if_neg (by omega)]
     have d0:Kb r 0=4:=by unfold Kb;rw[if_pos rfl]
     rw[k0,d0];norm_num
   . rw[Kh (2*r),K8 r p]
 ·
   intro r p
   refine ⟨λ _=>1,λ _=>1,λ i=>((Z4 r i.1:ℤ):ℚ)/((4:ℕ):ℚ), λ i=>Z2 i.1,Kn (2*r-1) (by omega),Ls r p,?_,?_,?_, Kp (2*r-1),?_,?_,Kh (2*r-1)⟩
   . show Z2 0=1;unfold Z2;rw[if_pos (by omega)]
   . rw[Kg (2*r-1),Lt r p];omega
   . rw[Kg (2*r-1)];omega
   . show ((Z2 0:ℕ):ℚ) / (((2:ℕ):ℚ)*(((Z4 r 0:ℤ):ℚ)/((4:ℕ):ℚ)))=1
     have k0:Z2 0=1:=by unfold Z2;rw[if_pos (by omega)]
     have d0:Z4 r 0=2:=by unfold Z4;rw[if_neg (by omega)]
     rw[k0,d0];norm_num
   . rw[Kh (2*r-1),Lu r p]
 ·
   intro r p
   refine ⟨λ _=>((4:ℤ):ℚ)/((4:ℕ):ℚ),λ i=>Z7 r i.1, λ i=>((Ka r i.1:ℤ):ℚ)/((4:ℕ):ℚ),λ i=>Bb r i.1, Kv r p,K2 r p,?_,?_,Kj r p,?_,?_,?_,Kk r p⟩
   . show Bb r 0=1;unfold Bb;rw[if_pos (by omega)]
   . rw[Kj r p,K3 r p]
   . show ((Z7 r 0:ℕ):ℚ) / (((1:ℕ):ℚ)*(((4:ℤ):ℚ)/((4:ℕ):ℚ)))=1
     have k0:Z7 r 0=1:=by unfold Z7;rw[if_pos (by omega)]
     rw[k0];norm_num
   . show ((Bb r 0:ℕ):ℚ) / (((2:ℕ):ℚ)*(((Ka r 0:ℤ):ℚ)/((4:ℕ):ℚ)))=1
     have k0:Bb r 0=1:=by unfold Bb;rw[if_pos (by omega)]
     have d0:Ka r 0=2:=by unfold Ka;rw[if_pos (by omega)]
     rw[k0,d0];norm_num
   . rw[Kk r p,K4 r p]
 ·
   refine ⟨λ _=>((4:ℤ):ℚ)/((4:ℕ):ℚ),λ i=>Z7 3 i.1, λ i=>((![1,1,3] i:ℤ):ℚ)/((3:ℕ):ℚ),![1,2,3], Kv 3 le_rfl,K9,rfl,?_,?_,?_,?_,?_,?_⟩
   . rw[Kj 3 le_rfl];decide
   . rw[Kj 3 le_rfl]
   . show ((Z7 3 0:ℕ):ℚ) / (((1:ℕ):ℚ)*(((4:ℤ):ℚ)/((4:ℕ):ℚ)))=1
     have k0:Z7 3 0=1:=by unfold Z7;rw[if_pos (by omega)]
     rw[k0];norm_num
   . norm_num [Qi]
   . rw[Kk 3 le_rfl];norm_num [Qg,aL]
   . rw[Kk 3 le_rfl];norm_num
 ·
   refine ⟨λ _=>((4:ℤ):ℚ)/((4:ℕ):ℚ),![1,2,3,2,1,2,1], λ i=>((![2,2,2,4,4] i:ℤ):ℚ)/((4:ℕ):ℚ),![1,2,3,4,2], La,Lb,rfl,by decide,by decide,?_,?_,?_,?_⟩
   . norm_num [Qi]
   . norm_num [Qi]
   . norm_num [Qg,aL]
   . norm_num [Qg,aL]
end OMA.S_mo_66355.D132
theorem OMA.solution : type_of% @OMA.S_mo_66355.main := OMA.S_mo_66355.D132.main_proof
