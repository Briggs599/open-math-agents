import OMAStatements.S_mo_393354
noncomputable section
namespace OMA.S_mo_393354.D
open Classical renaming byContradiction->Fq,choose_spec->Gy,choose->G7
open OMA.S_mo_393354 renaming SimpleAbGroup->Fr,Interval->Fs,SimpleField->Fu,barcodePers->Fv,IsTrivialAb->Fw,activeBarIndices->Fy,findPosFin->Fz,LinMap->F0,IsTrivialGrp->F1,SimpleGroup->F4,prodAbGroup->F5,IsIntervalAb->F6,IsIndecomposableAb->F8,AbPersIso->Gb,zmodAbGroup->Gc,VecPers->Gd,AbPers->Ge,VecPersIso->Gg,LinIso->Gh,AbIso->Gl,intAbGroup->Gn,prodGroup->Gs,s3Group->Hy,ratField->Hz,c2Group->Hw
open Nat renaming lt_of_succ_lt->Ft,zero_lt_one->Gt,not_lt_zero->Gu,le_refl->Gw,zero_le->G5
open Interval renaming contains->Hj
open Fin renaming addCases_left->Hb,addCases_right->He,addCases->Hf,ext_iff->Hg,castAdd->Hh,natAdd->Hi,ext->Fx,cast->F2,val->Gj
open Prod renaming fst->F9,snd->Gk
open List renaming finRange->Ga,length_append->Gm,nodup_finRange->G1,filter_sublist->G2,mem_finRange->G3,filter_congr->G4,getElem_inj->G6,mem_iff_get->G8,mem_filter->G9,get_mem->Hd
open Int renaming natAbs_natCast->Gf,mul_comm->Gq,mul_neg->Gv,natAbs_neg->Gx,natAbs_eq->Hc
variable {K:Type} {F:Fu K} {m n a b c:Nat} {G H P Q:Type}
abbrev V (K:Type) (n):=Fin n->K
instance:CoeFun (F0 F a b) (λ _=>(V K a)->V K b):=⟨λ f=>f.toFun⟩
instance {s:Fr G} {r:Fr H}:CoeFun (AbHom s r) (λ _=>G->H):=⟨λ f=>f.toFun⟩
instance {s:F4 G} {r:F4 H}:CoeFun (GrpHom s r) (λ _=>G->H):=⟨λ f=>f.toFun⟩
abbrev Lb (m):=List (Fs m)
def Ha {E X:Sort _} {a b:E} (f:E->X) (h:a=b):f a=f b:=h▸rfl
abbrev O0:Fin 2:=⟨0,Nat.zero_lt_two⟩
abbrev O1:Fin 2:=⟨1,Nat.one_lt_two⟩
theorem P0:0+1<2:=by decide
abbrev Z4:=Gc 4 (by decide)
def Dx (s:Fr G) (a b c:G) (h:s.add a b=s.add a c):b=c:=by have h2:=Ha (s.add (s.neg a)) h;rwa[<-s.add_assoc,<-s.add_assoc,s.neg_add_cancel,s.zero_add,s.zero_add] at h2
def Ci (s:Fr G) (a:G):s.add a s.zero=a:=by rw[s.add_comm,s.zero_add]
section
variable {sG:Fr G} {sH:Fr H}
def A3 (f:AbHom sG sH):f sG.zero=sH.zero:=by have h:=f.map_add sG.zero sG.zero;rw[sG.zero_add] at h;apply Dx sH (f sG.zero);rw[<-h,Ci]
def Cv (e:Gl sG sH) {a b:G} (h:e.toHom a=e.toHom b):a=b:=by rw[<-e.left_inv a,h,e.left_inv]
def Bi (e:Gl sG sH) (a:G):e.toHom a=sH.zero->a=sG.zero:=by intro h;apply Cv e;rw[h,A3]
def Ck (e:Gl sG sH) (h:Fw sH):Fw sG:=λ x=>Bi e x (h _)
end
def Dw {G H K:Type} {sG:Fr G} {sH:Fr H} {sK:Fr K} (e:Gl sG sH) (f:Gl sH sK):Gl sG sK:=⟨⟨λ x=>f.toHom (e.toHom x),λ a b=>by rw[e.toHom.map_add,f.toHom.map_add]⟩,⟨λ x=>e.invHom (f.invHom x),λ a b=>by rw[f.invHom.map_add,e.invHom.map_add]⟩,λ x=>by simp only[f.left_inv,e.left_inv],λ x=>by simp only[e.right_inv,f.right_inv]⟩
def Cj {M N P:Ge m} (e:Gb M N) (f:Gb N P):Gb M P:=⟨λ i=>Dw (e.iso i) (f.iso i),λ i hi x=>by show (f.iso _).toHom ((e.iso _).toHom _)=_;rw[e.comm,f.comm];rfl⟩
def E9 (N T:Ge m) (hT:T.isTrivial):Gb (AbPers.directSum N T) N:=⟨λ i=>⟨⟨λ x=>x.1,λ _ _=>rfl⟩,⟨λ x=>(x,(T.ab i).zero),λ a b=>Prod.ext rfl ((T.ab i).zero_add _).symm⟩,λ x=>by show (x.1,(T.ab i).zero)=x;rw[<-hT i x.2];rfl,λ _=>rfl⟩,λ _ _ _=>rfl⟩
def Fc (N T:Ge m):Gb (AbPers.directSum N T) (AbPers.directSum T N):=⟨λ _=>⟨⟨λ x=>(x.2,x.1),λ _ _=>rfl⟩,⟨λ x=>(x.2,x.1),λ _ _=>rfl⟩,λ _=>rfl,λ _=>rfl⟩,λ _ _ _=>rfl⟩
def Cs {M N:Ge m} (e:Gb M N) (h:F6 N):F6 M:=by
 have ⟨I,h1,h2⟩:=h;refine ⟨I,λ i hi=>Ck (e.iso i) (h1 i hi),λ i hi hb hd=>⟨?_, ?_⟩⟩
 ·intro x y a2;have hc:=Ha (e.iso ⟨i+1,hi⟩).toHom a2;rw[e.comm,e.comm] at hc;exact Cv _ ((h2 i hi hb hd).1 _ _ hc)
 ·intro y;have ⟨z,hz⟩:=(h2 i hi hb hd).2 ((e.iso ⟨i+1,hi⟩).toHom y);refine ⟨(e.iso ⟨i,Ft hi⟩).invHom z,Cv (e.iso ⟨i+1,hi⟩) ?_⟩;rw[e.comm,(e.iso _).right_inv,hz]
def Bq (M:Ge m) (hI:F8 M) (hN: ¬F6 M):∀L:List (Ge m),(∀N∈L,F6 N)-> ¬Nonempty (Gb M (AbPers.directSumList L)):=by
 intro L;induction L with
 |nil=> intro _ ⟨e⟩;exact hI.1 (λ i=>Ck (e.iso i) (λ _=>rfl))
 |cons N L ih=>
  intro hL ⟨e⟩;rcases hI.2 N (AbPers.directSumList L) ⟨e⟩ with hT|hT
  ·exact ih (λ N' h' =>hL N' (List.mem_cons_of_mem _ h')) ⟨Cj (Cj e (Fc _ _)) (E9 _ _ hT)⟩
  ·exact hN (Cs (Cj e (E9 _ _ hT)) (hL N List.mem_cons_self))
def Az (s:Fr G):Nat->G->G
 |0,_=>s.zero
 |n+1,x=>s.add (Az s n x) x
def Cf {sG:Fr G} {sH:Fr H} (f:AbHom sG sH) (n) (x:G):f (Az sG n x)=Az sH n (f x):=by induction n<;>simp_all[Az,A3,f.map_add]
def Bv (sG:Fr G) (sH:Fr H) (n) (x:G) (y:H):Az (F5 sG sH) n (x,y)=(Az sG n x,Az sH n y):=by induction n<;>simp_all[Az,F5]
def Bo (s:Fr G) (n):Az s n s.zero=s.zero:=by induction n<;>simp_all[Az,s.zero_add]
def Eu (n) (a:Int):Az Gn n a=(n:Int)*a:=by induction n<;>simp_all[Az,Gn,Int.add_mul]
def Eg (a c):(c.natAbs:Int)*a=(a.natAbs:Int)*c\/(c.natAbs:Int)*a+(a.natAbs:Int)*c=0:=by
 rcases Hc a with ha|ha<;>rcases Hc c with hc|hc
 ·left;rw[hc,ha];simp only[Gf];exact Gq _ _
 ·right;rw[hc,ha];simp only[Gx,Gf];rw[Gv,Gq];exact Int.add_right_neg _
 ·right;rw[hc,ha];simp only[Gx,Gf];rw[Gv,Gq];exact Int.add_left_neg _
 ·left;rw[hc,ha];simp only[Gx,Gf];rw[Gv,Gv,Gq]
def B5 (f:G->P×Q) {g:P×Q->G} (r:∀x,f (g x)=x) {z:G} {p:P} {q:Q} (hz:f z=(p,q)) (hn:¬((∀x,x=p)\/∀y,y=q)):∃x y a b,x≠p/\y≠q/\f a=(x,q)/\f b=(p,y)/\a≠z/\b≠z/\a≠b:=by
 have ⟨x,hx⟩:∃x,x≠p:=Fq λ h=>hn (Or.inl λ x=>Fq λ hx=>h ⟨x,hx⟩)
 have ⟨y,hy⟩:∃y,y≠q:=Fq λ h=>hn (Or.inr λ x=>Fq λ hx=>h ⟨x,hx⟩)
 have ha:=r (x,q);have hb:=r (p,y)
 exact ⟨x,y,_,_,hx,hy,ha,hb,λ h=>by rw[h,hz] at ha;exact hx (Ha F9 ha).symm,λ h=>by rw[h,hz] at hb;exact hy (Ha Gk hb).symm,λ h=>by rw[h,hb] at ha;exact hx (Ha F9 ha).symm⟩
def D6 (f:G->P×Q) {g:P×Q->G} (r:∀x,f (g x)=x) {z:G} {p:P} {q:Q} (hz:f z=(p,q)) (k:∀a b:G,a≠z->b≠z->a≠b->False):(∀x,x=p)\/∀y,y=q:=Fq λ hn=>by obtain ⟨_,_,a,b,-,-,-,-,h1,h2,h3⟩:=B5 f r hz hn;exact k a b h1 h2 h3
def C0 (sP:Fr P) (sQ:Fr Q) (e:Gl Gn (F5 sP sQ)):Fw sP\/Fw sQ:=by
 apply Fq;intro hn;obtain ⟨x,y,a,b,hx,hy,ha,hb,c6,b6,-⟩:=B5 _ e.right_inv (A3 e.toHom) hn;have z:e.toHom 0=(F5 sP sQ).zero:=A3 e.toHom;have:b≠0:=b6;have m:∀n:Nat,∀w,e.toHom ((n:Int)*w)=Az _ n (e.toHom w):=λ n w=>by rw[<-Eu,Cf]
 have e1:=m b.natAbs a;have e2:=m a.natAbs b;rw[ha,Bv,Bo] at e1;rw[hb,Bv,Bo] at e2
 have k:Az sP b.natAbs x=sP.zero:=by
  rcases Eg a b with h|h
  ·rw[h,e2] at e1;exact (Ha F9 e1).symm
  ·have h3:=e.toHom.map_add ((b.natAbs:Int)*a) ((a.natAbs:Int)*b);rw[show Gn.add _ _=0 from h,z,e1,e2] at h3;have h5:=Ha F9 h3;simp only[F5] at h5;rw[Ci] at h5;exact h5.symm
 exact Int.mul_ne_zero (show (b.natAbs:Int)≠0 by omega) c6 (Bi e _ (by rw[e1,k];rfl))
def Bj (I:Fs 2):(I.birth=0/\I.death=0)\/(I.birth=0/\I.death=1)\/(I.birth=1/\I.death=1):=by have:=I.hle;have:=I.hlt;omega
def Tw {P:Fin 2->Prop} (a:P O0) (b:P O1):∀i,P i|⟨0,_⟩=>a|⟨1,_⟩=>b
def Ix (s:Fr G):Prop:=∀(P Q:Type) (sP:Fr P) (sQ:Fr Q),Gl s (F5 sP sQ)->Fw sP\/Fw sQ
def Ty (M:Ge 2) (h0:Ix (M.ab O0)) (h1:Ix (M.ab O1)) (x:M.carrier O0) (y:M.carrier O1) (hx:M.trans 0 P0 x≠(M.ab O1).zero) (hs:∀z,M.trans 0 P0 z≠y):F8 M/\¬F6 M/\∀L:List (Ge 2),(∀N∈L,F6 N)->¬Nonempty (Gb M (AbPers.directSumList L)):=by
 have c2:x≠(M.ab O0).zero:=λ h=>hx (by rw[h];exact A3 _)
 have hy:y≠(M.ab O1).zero:=λ h=>hs _ ((A3 _).trans h.symm)
 have hI:F8 M:=by
  refine ⟨λ h=>c2 (h O0 x),λ P Q ⟨e⟩=> ?_⟩;have c: ∀(A:Ge 2) z,Fw (A.ab O0)\/Fw (A.ab O1)->A.trans 0 P0 z=(A.ab O1).zero:=by rintro A z (h|h);exact (Ha _ (h z)).trans (A3 _);exact h _
  have b5:Fw (P.ab O0)\/Fw (P.ab O1)->Fw (Q.ab O0)\/Fw (Q.ab O1)->False:=by intro hA hB;apply hx;apply Bi (e.iso O1);rw[e.comm 0 P0 x];show (_,_)=((P.ab _).zero,(Q.ab _).zero);rw[c P _ hA,c Q _ hB]
  rcases h0 _ _ _ _ (e.iso O0) with a0|a0<;>rcases h1 _ _ _ _ (e.iso O1) with a1|a1<;>first|exact .inl (Tw a0 a1)|exact .inr (Tw a0 a1)|exact (b5 (.inl a0) (.inr a1)).elim|exact (b5 (.inr a1) (.inl a0)).elim
 have hN:¬F6 M:=by
  rintro ⟨I,j1,j2⟩;rcases Bj I with h|h|h
  ·exact hy (j1 O1 (by simp[Hj,h]) y)
  ·exact ((j2 0 P0 (by omega) (by omega)).2 y).elim hs
  ·exact c2 (j1 O0 (by simp[Hj,h]) x)
 exact ⟨hI,hN,Bq _ hI hN⟩
def Fm(p)(hp:2<=p):=Ty (mulNatPers p) (λ _ _=>C0) (λ _ _=>C0) (1:Int) (1:Int) (by show (p:Int)*1≠0;omega) λ z h=>by have:=Int.eq_one_of_dvd_one (by omega) (⟨z,h.symm⟩:(p:Int)∣1);omega
def Ed (sP:Fr P) (sQ:Fr Q) (e:Gl Z4 (F5 sP sQ)):Fw sP\/Fw sQ:=by
 apply Fq;intro hn;have ⟨x,y,a,b,hx,hy,ha,hb,h1,h2,h3⟩:=B5 _ e.right_inv (A3 e.toHom) hn;have z:=A3 e.toHom;have k:∀a b:Fin 4,a≠Z4.zero->b≠Z4.zero->a≠b->Z4.add a b≠Z4.zero->Z4.add a a=b\/Z4.add b b=a:=by decide
 rcases k a b h1 h2 h3 (λ h=>by have:=e.toHom.map_add a b;rw[h,z,ha,hb] at this;exact hy ((Ha Gk this).trans (sQ.zero_add y)).symm) with h|h
 ·have:=e.toHom.map_add a a;rw[h,hb,ha] at this;exact hy ((Ha Gk this).trans (sQ.zero_add _))
 ·have:=e.toHom.map_add b b;rw[h,ha,hb] at this;exact hx ((Ha F9 this).trans (sP.zero_add _))
def Fl:=Ty z2ToZ4Pers (λ _ _ _ _ e=>D6 _ e.right_inv (A3 e.toHom) (by decide:∀a b:Fin 2,a≠0->b≠0->a≠b->False)) (λ _ _=>Ed) (O1:Fin 2) (⟨1,by decide⟩:Fin 4) nofun λ|⟨0,_⟩,h|⟨1,_⟩,h=>nomatch h
def Bx {sG:F4 G} {sH:F4 H} (f:GrpHom sG sH):f sG.one=sH.one:=by have h:=f.map_mul sG.one sG.one;rw[sG.one_mul] at h;have h2:=Ha (sH.mul (sH.inv (f sG.one))) h;rw[<-sH.mul_assoc,sH.inv_mul_cancel,sH.one_mul] at h2;exact h2.symm
def Dh {sG:F4 G} {sH:F4 H} (e:GrpIso sG sH) (a:G) (h:e.toHom a=sH.one):a=sG.one:=by rw[<-e.left_inv a,h,Bx]
def Eq: ∀a c:S3,a≠Hy.one->c≠Hy.one->a≠c-> Hy.mul a c=Hy.mul c a->Hy.mul a c≠Hy.one->False:=by rintro ⟨_|_|_,_|_⟩ ⟨_|_|_,_|_⟩<;>decide
def D4 (sP:F4 P) (sQ:F4 Q) (e:GrpIso Hy (Gs sP sQ)):F1 sP\/F1 sQ:=by
 apply Fq;intro hn;have ⟨x,y,a,b,hx,hy,ha,hb,h1,h2,h3⟩:=B5 _ e.right_inv (Bx e.toHom) hn;have z:=Bx e.toHom
 have m1:=e.toHom.map_mul a b;have m2:=e.toHom.map_mul b a;rw[ha,hb] at m1 m2
 apply Eq a b h1 h2 h3
 ·rw[<-e.left_inv (Hy.mul a b),<-e.left_inv (Hy.mul b a),m1,m2];congr 1;show (sP.mul x sP.one,sQ.mul sQ.one y)=(sP.mul sP.one x,sQ.mul y sQ.one);rw[sP.mul_one,sP.one_mul,sQ.one_mul,sQ.mul_one]
 ·intro h;rw[h,z] at m1;exact hx ((Ha F9 m1).trans (sP.mul_one x)).symm
def Fn:(∃a b:S3,Hy.mul a b≠Hy.mul b a)/\ IsIndecomposableGrp c2ToS3Pers/\ ¬IsIntervalGrp c2ToS3Pers:=by
 refine ⟨⟨⟨.r1,false⟩,⟨.r0,true⟩,by decide⟩,⟨?_, ?_⟩, ?_⟩
 ·exact λ h=>nomatch h O0 true
 ·intro P Q ⟨e⟩
  have c: ∀(A:GrpPers 2) z,F1 (A.grp O0)\/F1 (A.grp O1)->A.trans 0 P0 z=(A.grp O1).one:=by rintro A z (h|h);exact (Ha _ (h z)).trans (Bx _);exact h _
  have a6:F1 (P.grp O0)\/F1 (P.grp O1)->F1 (Q.grp O0)\/F1 (Q.grp O1)->False:=by
   intro hA hB;have:c2ToS3Pers.trans 0 P0 true=Hy.one:=by apply Dh (e.iso O1);rw[e.comm 0 P0 true];show (_,_)=((P.grp _).one,(Q.grp _).one);rw[c P _ hA,c Q _ hB]
   exact nomatch this
  rcases D6 _ (e.iso O0).right_inv (Bx _) (by decide:∀a b:Bool,a≠false->b≠false->a≠b->False) with a0|a0<;>rcases D4 _ _ (e.iso O1) with a1|a1<;>first|exact .inl (Tw a0 a1)|exact .inr (Tw a0 a1)|exact (a6 (.inl a0) (.inr a1)).elim|exact (a6 (.inr a1) (.inl a0)).elim
 ·rintro ⟨I,h1,h2⟩
  rcases Bj I with h|h|h
  ·exact nomatch h1 O1 (by simp[Hj,h]) (⟨.r1,false⟩:S3)
  ·exact ((h2 0 P0 (by omega) (by omega)).2 (⟨.r1,false⟩:S3)).elim nofun
  ·exact nomatch h1 O0 (by simp[Hj,h]) true
section
instance:Std.Associative F.add:=⟨F.add_assoc⟩
instance:Std.Commutative F.add:=⟨F.add_comm⟩
instance:Std.Associative F.mul:=⟨F.mul_assoc⟩
instance:Std.Commutative F.mul:=⟨F.mul_comm⟩
def C3 (a) (h:a≠F.zero):F.mul a (F.inv a)=F.one:=by rw[F.mul_comm];exact F.inv_mul_cancel a h
def Ac (a):F.add a F.zero=a:=by rw[F.add_comm,F.zero_add]
def Aw (a):F.mul a F.one=a:=by rw[F.mul_comm,F.one_mul]
def At (a b c):F.mul (F.add a b) c=F.add (F.mul a c) (F.mul b c):=by rw[F.mul_comm,F.mul_add];ac_rfl
def Cn (a b c) (h:F.add a b=F.add a c):b=c:=by have h2:=Ha (F.add (F.neg a)) h;rwa[<-F.add_assoc,<-F.add_assoc,F.neg_add_cancel,F.zero_add,F.zero_add] at h2
def Ab (a):F.mul a F.zero=F.zero:=by apply Cn (F.mul a F.zero);rw[<-F.mul_add,F.zero_add,Ac]
def Ap (a):F.mul F.zero a=F.zero:=by rw[F.mul_comm,Ab]
def Bg (a b c):F.mul a (F.mul b c)=F.mul b (F.mul a c):=by ac_rfl
def Sm (F:Fu K) (c:K) (d):F0 F d d:=⟨λ u i=>F.mul c (u i),λ _ _ _=>F.mul_add _ _ _,λ _ _ _=>Bg _ _ _⟩
def Db (F:Fu K) (c:K) (hc:c≠F.zero) (d):Gh F d d:=⟨Sm F c d,Sm F (F.inv c) d,λ u=>funext λ i=>by show F.mul (F.inv c) (F.mul c (u i))=u i;rw[<-F.mul_assoc,F.inv_mul_cancel c hc,F.one_mul],λ u=>funext λ i=>by show F.mul c (F.mul (F.inv c) (u i))=u i;rw[<-F.mul_assoc,C3 c hc,F.one_mul]⟩
def Fj: ∀p:Nat,2<=p-> Nonempty (Gg (ratMulNatPers p) (Fv Hz 2 [⟨0,1,G5 1,by decide⟩])):=by
 intro p hp;have c8:(p:Rat)≠Hz.zero:=by show (p:Rat)≠0;intro h;have:=Rat.natCast_eq_zero_iff.1 h;omega
 refine ⟨⟨λ|⟨0,_⟩=>Db Hz (p:Rat) c8 1|⟨1,_⟩=>Db Hz 1 (by decide) 1,λ i hi u=> ?_⟩⟩
 match i,hi with
 |0,_=> funext q;have hq:q=⟨0,Gt⟩:=Fx (by show q.val=0;have:q.val<1:=q.isLt;omega);subst hq;show Hz.mul 1 ((p:Rat)*u ⟨0,Gt⟩)=Hz.mul (p:Rat) (u ⟨0,Gt⟩);exact Hz.one_mul _
def Dc (f:F0 F a b):f (λ _=>F.zero)=λ _=>F.zero:=by funext j;have h:=f.map_smul F.zero (λ _=>F.zero) j;simp only[Ab] at h;rw[h,Ap]
def A7 (f:F0 F a b) (u v:V K a):f (λ i=>F.add (u i) (v i))=λ j=>F.add (f u j) (f v j):=
 funext λ j=>f.map_add u v j
def A1 (f:F0 F a b) (c:K) (u:V K a):f (λ i=>F.mul c (u i))=λ j=>F.mul c (f u j):=
 funext λ j=>f.map_smul c u j
def A9 (g:F0 F b c) (f:F0 F a b):F0 F a c:=⟨λ u=>g (f u),λ u v j=>by rw[A7 f,g.map_add],λ c u j=>by rw[A1 f,g.map_smul]⟩
def Ct (a):F0 F a a:=⟨id,λ _ _ _=>rfl,λ _ _ _=>rfl⟩
def Ao (e:a=b) (x:V K a):V K b:=λ i=>x (F2 e.symm i)
def Cc {a a' b b' } (e1:a=a') (e2:b=b') (f:F0 F a b):F0 F a' b':=⟨λ u=>Ao e2 (f (Ao e1.symm u)),λ _ _ _=>f.map_add _ _ _,λ _ _ _=>f.map_smul _ _ _⟩
def Be (e:Gh F a b) (f:Gh F b c):Gh F a c:=⟨A9 f.toMap e.toMap,A9 e.invMap f.invMap,λ u=>by show e.invMap (f.invMap (f.toMap _))=u;rw[f.left_inv,e.left_inv],λ u=>by show f.toMap (e.toMap (e.invMap _))=u;rw[e.right_inv,f.right_inv]⟩
def A5 (e:a=b):Gh F a b:=⟨Cc rfl e (Ct a),Cc rfl e.symm (Ct b),λ _=>rfl,λ _=>rfl⟩
def Cu (e:Gh F a b) {u v:V K a} (h:e.toMap u=e.toMap v):u=v:=by rw[<-e.left_inv u,h,e.left_inv]
end
structure Aa (F:Fu K) where
 D:Nat->Nat
 T: ∀j,F0 F (D j) (D (j+1))
structure Ar (A B:Aa F) where
 iso: ∀j,Gh F (A.D j) (B.D j)
 comm: ∀j (u:V K (A.D j)), (iso (j+1)).toMap (A.T j u)=B.T j ((iso j).toMap u)
def Ar.trans {A B C:Aa F} (e:Ar A B) (f:Ar B C):Ar A C:=⟨λ j=>Be (e.iso j) (f.iso j),λ j u=>by show (f.iso (j+1)).toMap ((e.iso (j+1)).toMap _)=_;rw[e.comm,f.comm];rfl⟩
def Ar.symm {A B:Aa F} (e:Ar A B):Ar B A:=⟨λ j=>⟨(e.iso j).invMap,(e.iso j).toMap,(e.iso j).right_inv,(e.iso j).left_inv⟩,λ j u=>by show (e.iso (j+1)).invMap _=A.T j ((e.iso j).invMap u);apply Cu (e.iso (j+1));rw[(e.iso (j+1)).right_inv,e.comm,(e.iso j).right_inv]⟩
def Ar.refl (A:Aa F):Ar A A:=⟨λ _=>A5 rfl,λ _ _=>rfl⟩
section
def dN (M:Gd F m) (j:Nat):Nat:=if h:j<m then M.dim ⟨j,h⟩ else 0
def Af (M:Gd F m) (j:Nat) (h:j<m):dN M j=M.dim ⟨j,h⟩:=dif_pos h
def Bb (M:Gd F m) (j:Nat) (h: ¬j<m):dN M j=0:=dif_neg h
def tN (M:Gd F m) (j:Nat):F0 F (dN M j) (dN M (j+1)):=
 if h:j+1<m then Cc (Af M j (Ft h)).symm (Af M (j+1) h).symm (M.trans j h)
 else ⟨λ _ _=>F.zero,λ _ _ _=>(F.zero_add F.zero).symm,λ c _ _=>(Ab c).symm⟩
def Ce (M:Gd F m) (j:Nat) (h:j+1<m):tN M j=Cc (Af M j (Ft h)).symm (Af M (j+1) h).symm (M.trans j h):=
 dif_pos h
def Cl (M:Gd F m):Aa F:=⟨dN M,tN M⟩
def Ey {M N:Gd F m} (e:Ar (Cl M) (Cl N)):Gg M N:=⟨λ i=>Be (A5 (Af M i.val i.isLt).symm) (Be (e.iso i.val) (A5 (Af N i.val i.isLt))),λ i hi u=>by have:=e.comm i (Ao (Af M i (Ft hi)).symm u);simp only[Cl,Ce M i hi,Ce N i hi] at this;exact Ha (Ao (Af N (i+1) hi)) this⟩
def Cw {E:Type} [DecidableEq E]: ∀(l:List E) (x:E) (p:Fin l.length),Fz l x=some p->l.get p=x
 |[],x,p,h=>by simp[Fz] at h
 |a::as,x,p,h=>by
  unfold Fz at h;split at h
  ·cases h;assumption
  ·cases hq:Fz as x<;>simp[hq] at h;subst h;exact Cw as x _ hq
def Dl {E} [DecidableEq E]: ∀(l) (x:E),Fz l x=none->x∉l
 |[],x,_=>List.not_mem_nil
 |a::as,x,h=>by
  unfold Fz at h;split at h
  ·cases h
  ·rename_i hn;cases hq:Fz as x<;>simp[hq] at h;simp[Ne.symm hn,Dl as x hq]
def Df {E:Type} [DecidableEq E] (l:List E) (hl:l.Nodup) (p:Fin l.length):Fz l (l.get p)=some p:=by
 cases hq:Fz l (l.get p) with
 |none=>exact absurd (Hd l p) (Dl l _ hq)
 |some p' => have h1:=Cw l _ p' hq;have:p'.val=p.val:=(G6 hl).1 h1;rw[Fx this]
def D0 (I:Fs m) (j:Nat):Prop:=I.birth<=j/\j<=I.death
structure A2 (B:Lb m) (N:Aa F) where
 lab: ∀j,Fin (N.D j)->Fin B.length
 inj: ∀j p q,lab j p=lab j q->p=q
 img: ∀j (k:Fin B.length),D0 (B.get k) j↔ ∃p,lab j p=k
 tr1: ∀j u q p,lab j p=lab (j+1) q->N.T j u q=u p
 tr0: ∀j u q,(∀p,lab j p≠lab (j+1) q)->N.T j u q=F.zero
section
variable {B:Lb m} {N1 N2:Aa F} (b1:A2 B N1) (b2:A2 B N2)
def Ek (j) (q:Fin (N2.D j)): ∃p,b1.lab j p=b2.lab j q:=
 (b1.img j _).1 ((b2.img j _).2 ⟨q,rfl⟩)
def Aq (j) (q:Fin (N2.D j)):Fin (N1.D j):=G7 (Ek b1 b2 j q)
def An (j) (q:Fin (N2.D j)):b1.lab j (Aq b1 b2 j q)=b2.lab j q:=
 Gy (Ek b1 b2 j q)
def Dv (j):F0 F (N1.D j) (N2.D j):=⟨λ u q=>u (Aq b1 b2 j q),λ _ _ _=>rfl,λ _ _ _=>rfl⟩
def Fa:Ar N1 N2:=⟨λ j=>⟨Dv b1 b2 j,Dv b2 b1 j,λ u=>funext λ p=>Ha u (b1.inj j _ p (by rw[An,An])),λ u=>funext λ q=>Ha u (b2.inj j _ q (by rw[An,An]))⟩,λ j u=>by
  funext q;show N1.T j u (Aq b1 b2 (j+1) q)=N2.T j (λ q' =>u (Aq b1 b2 j q')) q;by_cases h: ∃p,b1.lab j p=b1.lab (j+1) (Aq b1 b2 (j+1) q)
  ·have ⟨p,hp⟩:=h;rw[b1.tr1 j u _ p hp,b2.tr1 j _ q _ (show b2.lab j (Aq b2 b1 j p)=b2.lab (j+1) q by rw[An,hp,An])];exact Ha u (b1.inj j _ p (by rw[An,An])).symm
  ·rw[b1.tr0 j u _ (λ p hp=>h ⟨p,hp⟩)];rw[b2.tr0 j _ q (λ p hp=>h ⟨Aq b1 b2 j p,by rw[An,hp,An]⟩)]⟩
end
def Cz (B:Lb m) (i:Fin m):(Fy B i).Nodup:=
 (G1 _).sublist G2
def Eo (B:Lb m) (i:Fin m) (k:Fin B.length):k∈Fy B i↔D0 (B.get k) i.val:=by unfold Fy D0;rw[G9];simp[Hj,G3]
def En (B:Lb m) (j) (p:Fin ((Cl (Fv F m B)).D j)):Fin B.length:=
 if h:j<m then (Fy B ⟨j,h⟩).get (F2 (Af _ j h) p)
 else Fin.elim0 (F2 (Bb _ j h) p)
def Ax (B:Lb m) (j) (h:j<m) (p:Fin ((Cl (Fv F m B)).D j)):En B j p=(Fy B ⟨j,h⟩).get (F2 (Af _ j h) p):=dif_pos h
def Cq (h:n=0) (p:Fin n):False:=by have:=p.isLt;omega
def As (F:Fu K) (B:Lb m):A2 B (Cl (Fv F m B)):=⟨En B,λ j p q h=>if hj:j<m then by simp only[Ax B j hj] at h;exact Fx ((G6 (Cz B ⟨j,hj⟩)).1 h) else (Cq (Bb _ j hj) p).elim,λ j k=>by
  by_cases hj:j<m
  ·rw[<-Eo B ⟨j,hj⟩ k,G8]
   constructor
   ·rintro ⟨n,hn⟩;exact ⟨F2 (Af _ j hj).symm n,by rw[Ax B j hj];exact hn⟩
   ·rintro ⟨p,hp⟩;rw[Ax B j hj] at hp;exact ⟨_,hp⟩
  ·constructor
   ·intro ⟨_,h2⟩;have:=(B.get k).hlt;omega
   ·rintro ⟨p,_⟩;exact (Cq (Bb _ j hj) p).elim,λ j u q p h=>by
  by_cases hj:j+1<m
  ·rw[Ax B j (Ft hj),Ax B (j+1) hj] at h;show tN (Fv F m B) j u q=u p;rw[Ce _ j hj];show ((Fv F m B).trans j hj) _ (F2 _ q)=_;unfold Fv;simp only;have:=Df _ (Cz B ⟨j,Ft hj⟩) (F2 (Af _ j (Ft hj)) p);rw[h] at this;split<;>rename_i hf<;>erw[this] at hf<;>cases hf;rfl
  ·exact (Cq (Bb _ (j+1) hj) q).elim,λ j u q h=>by
  by_cases hj:j+1<m
  ·show tN (Fv F m B) j u q=F.zero;rw[Ce _ j hj];show ((Fv F m B).trans j hj) _ (F2 _ q)=_;unfold Fv;simp only;split
   ·rename_i p' hf;exfalso;apply h (F2 (Af _ j (Ft hj)).symm p');rw[Ax B j (Ft hj),Ax B (j+1) hj];exact Cw _ _ _ hf
   ·rfl
  ·exact (Cq (Bb _ (j+1) hj) q).elim⟩
def Ad (y:V K a) (z:V K b):V K (a+b):=λ i=>Hf (motive:=λ _=>K) y z i
def vL (u:V K (a+b)):V K a:=λ i=>u (Hh b i)
def vR (u:V K (a+b)):V K b:=λ i=>u (Hi a i)
def Bd (y:V K a) (z:V K b):vL (Ad y z)=y:=by funext i;simp[vL,Ad]
def Bh (y:V K a) (z:V K b):vR (Ad y z)=z:=by funext i;simp[vR,Ad]
def Cb (u:V K (a+b)):Ad (vL u) (vR u)=u:=by funext i;induction i using Hf<;>simp[Ad,vL,vR]
def C8 (u v:V K (a+b)) (h1:vL u=vL v) (h2:vR u=vR v):u=v:=by rw[<-Cb u,<-Cb v,h1,h2]
def Ls {a b c d} (f:F0 F a b) (g:F0 F c d):F0 F (a+c) (b+d):=⟨λ u=>Ad (f (vL u)) (g (vR u)),λ u v i=>by induction i using Hf<;>simp only[Ad,Hb,He]<;>first|exact f.map_add _ _ _|exact g.map_add _ _ _,λ c u i=>by induction i using Hf<;>simp only[Ad,Hb,He]<;>first|exact f.map_smul _ _ _|exact g.map_smul _ _ _⟩
def Bf (A C:Aa F):Aa F:=⟨λ j=>A.D j+C.D j,λ j=>Ls (A.T j) (C.T j)⟩
def D1 {A A' :Aa F} (C:Aa F) (e:Ar A A'):Ar (Bf A C) (Bf A' C):=⟨λ j=>⟨Ls (e.iso j).toMap (Ct _),Ls (e.iso j).invMap (Ct _),λ u=>by simp only[Ls,Ct,Bd,Bh,(e.iso j).left_inv,id_eq];exact Cb u,λ u=>by simp only[Ls,Ct,Bd,Bh,(e.iso j).right_inv,id_eq];exact Cb u⟩,λ j u=>by simp only[Bf,Ls,Ct,Bd,Bh,id_eq,e.comm]⟩
def Da (B1 B2:Lb m) (k) (h:k<B1.length) (h' :k<(B1++B2).length):(B1++B2).get ⟨k,h'⟩=B1.get ⟨k,h⟩:=List.getElem_append_left h
def C4 (B1 B2:Lb m) (k) (h:k<B2.length) (h' :B1.length+k<(B1++B2).length):(B1++B2).get ⟨B1.length+k,h'⟩=B2.get ⟨k,h⟩:=by show (B1++B2)[B1.length+k]=B2[k];rw[List.getElem_append_right (by omega)];congr 1;omega
def Di {B1 B2:Lb m} {A C:Aa F} (b1:A2 B1 A) (b2:A2 B2 C) (j) (i:Fin (A.D j+C.D j)):Fin (B1++B2).length:=
 F2 Gm.symm (Hf (motive:=λ _=>Fin (B1.length+B2.length)) (λ p=>Hh _ (b1.lab j p)) (λ q=>Hi _ (b2.lab j q)) i)
def Dt {B1 B2:Lb m} {A C:Aa F} (b1:A2 B1 A) (b2:A2 B2 C):A2 (B1++B2) (Bf A C):=⟨Di b1 b2,λ j p q h=>by
  replace h:=Ha Gj h;induction p using Hf<;>induction q using Hf<;>rename_i a b<;>simp[Di] at h<;>first|omega|rw[b1.inj j a b (Fx (by simpa using h))]|rw[b2.inj j a b (Fx (by simpa using h))],λ j k=>by
  obtain ⟨k,rfl⟩:∃k',k=F2 Gm.symm k':=⟨F2 Gm k,rfl⟩;induction k using Hf<;>rename_i k
  ·show D0 ((B1++B2).get ⟨k.1,_⟩) j↔_;rw[Da B1 B2 k.1 k.2,b1.img j];constructor
   ·rintro ⟨p,hp⟩;exact ⟨Hh _ p,by simp[Di,hp]⟩
   ·rintro ⟨p,hp⟩;replace hp:=Ha Gj hp;induction p using Hf<;>rename_i p<;>simp[Di] at hp<;>first|omega|exact ⟨p,Fx (by simpa using hp)⟩
  ·show D0 ((B1++B2).get ⟨B1.length+k.1,_⟩) j↔_;rw[C4 B1 B2 k.1 k.2,b2.img j];constructor
   ·rintro ⟨p,hp⟩;exact ⟨Hi _ p,by simp[Di,hp]⟩
   ·rintro ⟨p,hp⟩;replace hp:=Ha Gj hp;induction p using Hf<;>rename_i p<;>simp[Di] at hp<;>first|omega|exact ⟨p,Fx (by simpa using hp)⟩,λ j u q p h=>by
  replace h:=Ha Gj h;induction q using Hf<;>induction p using Hf<;>rename_i q p<;>simp[Di] at h<;>simp only[Bf,Ls,Ad,Hb,He]<;>first|omega|exact b1.tr1 j _ q p (Fx (by simpa using h))|exact b2.tr1 j _ q p (Fx (by simpa using h)),λ j u q h=>by
  induction q using Hf<;>rename_i q<;>simp only[Bf,Ls,Ad,Hb,He]
  ·exact b1.tr0 j _ q λ p hp=>h (Hh _ p) (by simp[Di,hp])
  ·exact b2.tr0 j _ q λ p hp=>h (Hi _ p) (by simp[Di,hp])⟩
def Ez (F:Fu K) (e:Nat->Nat):Aa F:=⟨e,λ j=>⟨λ u _=>if h:0<e j then u ⟨0,h⟩ else F.zero,λ u v q=>by split<;>simp[*,F.zero_add],λ c u q=>by split<;>simp[*,Ab]⟩⟩
def E2 (e:Nat->Nat) (I:Fs m) (he: ∀j,e j=0\/e j=1) (c4: ∀j,e j=1↔D0 I j):A2 [I] (Ez F e):=⟨λ _ _=>⟨0,by simp⟩,λ j p q _=>Fx (by have hp:p.val<e j:=p.isLt;have hq:q.val<e j:=q.isLt;have:=he j;show p.val=q.val;omega),λ j k=>by rw[show k=⟨0,by simp⟩ from Fx (by have:k.val<1:=k.isLt;show k.val=0;omega)];show D0 I j↔_;rw[<-c4 j];have:=he j;exact ⟨λ h=>⟨⟨0,by show 0<e j;omega⟩,rfl⟩,λ ⟨p,_⟩=>by have hp:p.val<e j:=p.isLt;omega⟩,λ j u q p _=>by
  show (if h:0<e j then u ⟨0,h⟩ else F.zero)=u p
  have hp:=p.isLt;change p.val<e j at hp;rw[dif_pos (by omega)];congr 1;apply Fx;show 0=p.val;have:=he j;omega,λ j u q h=>by show (if h:0<e j then u ⟨0,h⟩ else F.zero)=F.zero;split;exact absurd rfl (h ⟨0,‹_›⟩);rfl⟩
def Du (N:Aa F) (hz: ∀j,N.D j=0):A2 ([]:Lb m) N:=⟨λ j p=>(Cq (hz j) p).elim,λ j p _ _=>(Cq (hz j) p).elim,λ j k=>absurd k.isLt (by simp),λ j _ _ p _=>(Cq (hz j) p).elim,λ j _ q _=>(Cq (hz _) q).elim⟩
end
section
def Ba (a):F.add a (F.neg a)=F.zero:=by rw[F.add_comm];exact F.neg_add_cancel a
def Bc (a b) (h:F.add a b=F.zero):a=F.neg b:=by apply Cn b;rw[F.add_comm,h,Ba]
def Dy (a):F.neg (F.neg a)=a:=by apply Cn (F.neg a);rw[Ba,F.neg_add_cancel]
def C2 (a b):F.mul (F.neg a) b=F.neg (F.mul a b):=by apply Bc;rw[<-At,F.neg_add_cancel,Ap]
def Nm (a x):F.neg (F.mul a x)=F.mul a (F.neg x):=by rw[F.mul_comm a,<-C2,F.mul_comm]
def Do:F.neg F.zero=F.zero:=by have:=F.neg_add_cancel F.zero;rwa[Ac] at this
def Ca (a b):F.neg (F.add a b)=F.add (F.neg a) (F.neg b):=by
 symm;apply Bc;rw[F.add_assoc,<-F.add_assoc (F.neg b),F.add_comm (F.neg b) a,F.add_assoc a,F.neg_add_cancel,Ac,F.neg_add_cancel]
def Bp:F.one≠F.zero:=λ h=>F.zero_ne_one h.symm
variable (F)
structure A6 (n:Nat) where
 f:(V K n)->K
 map_add: ∀u v,f (λ i=>F.add (u i) (v i))=F.add (f u) (f v)
 map_smul: ∀c u,f (λ i=>F.mul c (u i))=F.mul c (f u)
instance:CoeFun (A6 F n) (λ _=>(V K n)->K):=⟨A6.f⟩
variable {F}
def Cy (o:A6 F n):o (λ _=>F.zero)=F.zero:=by have h:=o.map_smul F.zero (λ _=>F.zero);simp only[Ap] at h;exact h
def Al (F:Fu K) (n) (s:Fin n):V K n:=λ i=>if i=s then F.one else F.zero
def B0 (o:A6 F n) (w:V K n) (hw:o w=F.one):∃s,o (Al F n s)≠F.zero:=by
 apply Fq;intro hn;have hz: ∀s,o (Al F n s)=F.zero:=λ s=> Fq λ h=>hn ⟨s,h⟩
 have a6: ∀k,o (λ i=>if i.val<k then w i else F.zero)=F.zero:=by
  intro k;induction k with
  |zero=>simp only[Gu,if_false];exact Cy o
  |succ k ih=>
   by_cases hk:k<n
   ·have e:(λ i:Fin n=>if i.val<k+1 then w i else F.zero)=
      λ i=>F.add (if i.val<k then w i else F.zero) (F.mul (w ⟨k,hk⟩) (Al F n ⟨k,hk⟩ i)):=by
     funext i;unfold Al;by_cases h2:i.val=k
     ·obtain rfl:i=⟨k,hk⟩:=Fx h2;simp[Aw,F.zero_add]
     ·by_cases h1:i.val<k<;>simp[h1,h2,Hg,Ab,Ac,F.zero_add,show i.val<k+1↔i.val<k by omega]
    rw[e,o.map_add,ih,o.map_smul,hz,Ab,F.zero_add]
   ·simp only[show ∀i:Fin n,i.val<k+1↔i.val<k from λ i=>by omega];exact ih
 exact Bp (by simpa[hw] using a6 n)
def Ei (g:F0 F b a) (f:(V K a)->(V K b)) (h1: ∀x,g (f x)=x) (h2: ∀y,f (g y)=y):F0 F a b:=⟨f,λ u v j=>by rw[show (λ i=>F.add (u i) (v i))=g (λ i=>F.add (f u i) (f v i)) by rw[A7 g,h1,h1],h2],λ c u j=>by rw[show (λ i=>F.mul c (u i))=g (λ i=>F.mul c (f u i)) by rw[A1 g,h1],h2]⟩
structure A8 (F:Fu K) (n:Nat) where
 e:Nat
 n' :Nat
 hn:n' +e=n
 he:e=0\/e=1
 w:V K n
 o:A6 F n
 U:F0 F n' n
 R:F0 F n n'
 RU: ∀y,R (U y)=y
 UR: ∀z,o z=F.zero->U (R z)=z
 oU: ∀y,o (U y)=F.zero
 ow1:e=1->o w=F.one
 e0o:e=0-> ∀x,o x=F.zero
 e0w:e=0->w=λ _=>F.zero
def E0 (n):A8 F n:=⟨0,n,rfl,.inl rfl,λ _=>F.zero,⟨λ _=>F.zero,λ _ _=>(F.zero_add F.zero).symm,λ c _=>(Ab c).symm⟩,Ct n,Ct n,λ _=>rfl,λ _ _=>rfl,λ _=>rfl,nofun,λ _ _=>rfl,λ _=>rfl⟩
variable {n:Nat} (S:A8 F n)
def Bm:F0 F (S.n' +S.e) n:=⟨λ z i=>F.add (S.U (vL z) i) (F.mul (if h:0<S.e then vR z ⟨0,h⟩ else F.zero) (S.w i)),λ u v i=>by
  have hk:=S.U.map_add (vL u) (vL v) i;have e1:(vL (λ i=>F.add (u i) (v i)):Fin S.n' ->K)=λ j=>F.add (vL u j) (vL v j):=rfl;rw[e1,hk]
  split<;>simp[*,vR,At,F.zero_add,Ap,Ac]<;>ac_rfl,λ c u i=>by
  have hk:=S.U.map_smul c (vL u) i;have e1:(vL (λ i=>F.mul c (u i)):Fin S.n' ->K)=λ j=>F.mul c (vL u j):=rfl;rw[e1,hk]
  split<;>simp[*,vR,F.mul_add,F.mul_assoc,Ab,Ap]⟩
def Av:F0 F n n:=⟨λ x i=>F.add (x i) (F.mul (F.neg (S.o x)) (S.w i)),λ u v i=>by simp only[S.o.map_add,Ca,At];ac_rfl,λ c u i=>by simp only[S.o.map_smul,Nm,F.mul_add,F.mul_assoc]⟩
def Ay (x:V K n):V K (S.n' +S.e):=Ad (S.R (Av S x)) (λ _=>S.o x)
def B3 (x):S.o (Av S x)=F.zero:=by rcases S.he with h|h;exact S.e0o h _;exact (S.o.map_add _ _).trans (by rw[S.o.map_smul,S.ow1 h,Aw,Ba])
def Cp (x:V K n):Bm S (Ay S x)=x:=by
 funext i;show F.add (S.U (vL (Ad _ _)) i) (F.mul (if h:0<S.e then vR (Ad _ (λ _=>S.o x)) ⟨0,h⟩ else F.zero) (S.w i))=x i;rw[Bd,S.UR _ (B3 S x)];dsimp only[Av];rcases S.he with h|h
 ·rw[dif_neg (by omega),Ap,Ac,S.e0o h,Do];show F.add (x i) (F.mul F.zero (S.w i))=x i;rw[Ap,Ac]
 ·rw[dif_pos (by omega),Bh,F.add_assoc,<-At,F.neg_add_cancel,Ap,Ac]
def Hp (z:V K (S.n' +S.e)):S.o (Bm S z)=(if h:0<S.e then vR z ⟨0,h⟩ else F.zero):=by
 show S.o (λ i=>F.add (S.U (vL z) i) (F.mul _ (S.w i)))=_;rw[S.o.map_add,S.o.map_smul,S.oU,F.zero_add];rcases S.he with h|h
 ·rw[dif_neg (by omega),Ap]
 ·rw[S.ow1 h,Aw]
def Cm (z:V K (S.n' +S.e)):Ay S (Bm S z)=z:=by
 apply C8
 ·unfold Ay;rw[Bd,show Av S (Bm S z)=S.U (vL z) from funext λ i=>by show F.add (F.add (S.U (vL z) i) (F.mul _ (S.w i))) (F.mul (F.neg (S.o (Bm S z))) (S.w i))=_;rw[Hp,F.add_assoc,<-At,Ba,Ap,Ac],S.RU]
 ·unfold Ay;rw[Bh];funext q;have hq:=q.isLt;have:=S.he;rw[show q=⟨0,by omega⟩ from Fx (by show q.val=0;omega),Hp,dif_pos (by omega)]
def Ak (F:Fu K) (s:Fin n) (y:V K (n-1)):V K n:=λ i=>
 if h:i.val<s.val then y ⟨i.val,by omega⟩
 else if h2:i.val=s.val then F.zero
 else y ⟨i.val-1,by omega⟩
def Aj (s:Fin n) (x:V K n):V K (n-1):=λ i=> if h:i.val<s.val then x ⟨i.val,by omega⟩ else x ⟨i.val+1,by omega⟩
def Ec (s) (u v:V K (n-1)):Ak F s (λ i=>F.add (u i) (v i))=λ i=>F.add (Ak F s u i) (Ak F s v i):=by funext i;unfold Ak;split<;>(try split)<;>simp[*,F.zero_add]
def D2 (s) (c) (u:V K (n-1)):Ak F s (λ i=>F.mul c (u i))=λ i=>F.mul c (Ak F s u i):=by funext i;unfold Ak;split<;>(try split)<;>simp[*,Ab]
def D8 (s:Fin n) (z:V K n):z=λ i=>F.add (Ak F s (Aj s z) i) (F.mul (z s) (Al F n s i)):=by
 funext i;unfold Ak Aj Al;by_cases h:i.val<s.val
 ·simp[h,Hg,Nat.ne_of_lt h,Ab,Ac]
 ·by_cases h':i.val=s.val
  ·have:i=s:=Fx h';subst this;simp[Aw,F.zero_add]
  ·have h1:¬i.val-1<s.val:=by omega
   simp[h,h',h1,Hg,Ab,Ac]<;>congr 1<;>apply Fx<;>show i.val=i.val-1+1<;>omega
def Dr (n) (o:A6 F n) (w:V K n) (hw:o w=F.one):A8 F n:=
 let s:=G7 (B0 o w hw);have hs:o (Al F n s)≠F.zero:=Gy (B0 o w hw);let c:=o (Al F n s);let a7:(V K (n-1))->K:=λ y=>F.mul (F.neg (o (Ak F s y))) (F.inv c)
 ⟨1,n-1,by have:=s.isLt;omega,.inr rfl,w,o,⟨λ y i=>F.add (Ak F s y i) (F.mul (a7 y) (Al F n s i)),λ u v i=>by simp only[a7,Ec,o.map_add,Ca,At];ac_rfl,λ a u i=>by simp only[a7,D2,o.map_smul,F.mul_add,Nm];ac_rfl⟩,⟨Aj s,λ u v i=>by unfold Aj;split<;>simp[*],λ a u i=>by unfold Aj;split<;>simp[*]⟩,λ y=>by
   funext i;unfold Aj Ak Al;by_cases h:i.val<s.val
   ·simp[h,Hg,Nat.ne_of_lt h,Ab,Ac]
   ·have h1:¬i.val+1<s.val:=by omega
    have h2:i.val+1≠s.val:=by omega
    simp[h,h1,h2,Hg,Ab,Ac],λ z hz=>by
   have e1:=D8 (F:=F) s z
   have h2:o z=F.add (o (Ak F s (Aj s z))) (F.mul (z s) c):=by
    conv=>lhs;rw[e1]
    rw[o.map_add,o.map_smul]
   rw[hz] at h2;have h3:o (Ak F s (Aj s z))=F.neg (F.mul (z s) c):=Bc _ _ h2.symm;have h4:a7 (Aj s z)=z s:=by show F.mul (F.neg (o (Ak F s (Aj s z)))) (F.inv c)=z s;rw[h3,Dy,F.mul_assoc,C3 c hs,Aw]
   show (λ i=>F.add (Ak F s (Aj s z) i) (F.mul (a7 (Aj s z)) (Al F n s i)))=z;rw[h4];exact e1.symm,λ y=>by show o (λ i=>F.add (Ak _ s y i) (F.mul (a7 y) (Al _ n s i)))=F.zero;rw[o.map_add,o.map_smul];show F.add _ (F.mul (F.mul (F.neg (o (Ak _ s y))) (F.inv c)) c)=F.zero;rw[F.mul_assoc,F.inv_mul_cancel c hs,Aw,Ba],λ _=>hw,nofun,nofun⟩
abbrev Au (b d j:Nat):Prop:=b<=j/\j<=d
variable {N:Aa F} {b d:Nat} {Y: ∀j,A6 F (N.D j)} {W: ∀j,V K (N.D j)}
variable (P1: ∀j,Au b d j->Y j (W j)=F.one)
def Ai (j):A8 F (N.D j):=
 if h:Au b d j then Dr (N.D j) (Y j) (W j) (P1 j h) else E0 (N.D j)
def Bt (j) (h:Au b d j):let A:=Ai P1 j;A.e=1/\A.o=Y j/\A.w=W j:=by unfold Ai;rw[dif_pos h];exact ⟨rfl,rfl,rfl⟩
def Cd (j) (h: ¬Au b d j):let A:=Ai P1 j;A.e=0/\(∀x,A.o x=F.zero)/\
   A.w=λ _=>F.zero:=by
 unfold Ai;rw[dif_neg h];exact ⟨rfl,λ _=>rfl,rfl⟩
def Dn:Aa F:=let A:=Ai P1;⟨λ j=>(A j).n',λ j=>A9 (A (j+1)).R (A9 (Av (A (j+1))) (A9 (N.T j) (A j).U))⟩
def Ef:Aa F:=Ez F (λ j=>(Ai P1 j).e)
def Cx (y) (c) (h1:S.e=1):Av S (λ i=>F.add (y i) (F.mul c (S.w i)))=Av S y:=by
 funext i;show F.add (F.add (y i) (F.mul c (S.w i))) (F.mul (F.neg (S.o (λ i=>F.add (y i) (F.mul c (S.w i))))) (S.w i))= F.add (y i) (F.mul (F.neg (S.o y)) (S.w i));rw[S.o.map_add,S.o.map_smul,S.ow1 h1,Aw,Ca,At,F.add_assoc];congr 1;rw[F.add_comm (F.mul (F.neg (S.o y)) (S.w i)),<-F.add_assoc,<-At,Ba,Ap,F.zero_add]
variable (P2: ∀j x,Au b d j->Au b d (j+1)->Y (j+1) (N.T j x)=Y j x)
variable (P2' : ∀j,Au b d j->Au b d (j+1)->N.T j (W j)=W (j+1))
variable (P3: ∀j,Au b d j-> ¬Au b d (j+1)->N.T j (W j)=λ _=>F.zero)
variable (P4: ∀j x,¬Au b d j->Au b d (j+1)->Y (j+1) (N.T j x)=F.zero)
def Dz:Ar N (Bf (Dn P1) (Ef P1)):=⟨λ j=>let S:=Ai P1 j;⟨Ei (Bm S) (Ay S) (Cp S) (Cm S),Bm S,Cp S,Cm S⟩,λ j x=>by
  let A:=Ai P1
  show Ay (A (j+1)) (N.T j x)=
   Ad ((Dn P1).T j (vL (Ay (A j) x))) ((Ef P1).T j (vR (Ay (A j) x)))
  unfold Ay;erw [Bd,Bh];apply C8
  ·erw [Bd,Bd]
   show (A (j+1)).R (Av (A (j+1)) (N.T j x))=
    (A (j+1)).R (Av (A (j+1)) (N.T j ((A j).U ((A j).R (Av (A j) x)))))
   rw[(A j).UR _ (B3 _ x)];congr 1;by_cases hj:Au b d j
   ·have ⟨_,ho,hw⟩:=Bt P1 j hj
    have e1:Av (A j) x=
      λ i=>F.add (x i) (F.mul (F.neg (Y j x)) (W j i)):=by
     funext i;show F.add (x i) (F.mul (F.neg ((A j).o x)) ((A j).w i))=_;rw[ho,hw]
    rw[e1,A7 (N.T j),A1 (N.T j)];by_cases a3:Au b d (j+1)
    ·have ⟨b7,_,c9⟩:=Bt P1 (j+1) a3;rw[P2' j hj a3,<-c9];exact (Cx _ _ _ b7).symm
    ·rw[P3 j hj a3];congr 1;funext i;show N.T j x i=F.add (N.T j x i) (F.mul (F.neg (Y j x)) F.zero);rw[Ab,Ac]
   ·have ⟨_,ho,hw⟩:=Cd P1 j hj;congr 1;congr 1;funext i;show x i=F.add (x i) (F.mul (F.neg ((A j).o x)) ((A j).w i));rw[hw,Ab,Ac]
  ·erw [Bh,Bh]
   funext q;by_cases a3:Au b d (j+1)
   ·have ⟨_,ho1,_⟩:=Bt P1 (j+1) a3
    show (Ai P1 (j+1)).o (N.T j x)= (if 0<(Ai P1 j).e then (Ai P1 j).o x else F.zero);rw[ho1];by_cases hj:Au b d j
    ·have ⟨he,ho,_⟩:=Bt P1 j hj;rw[if_pos (by omega),ho,P2 j x hj a3]
    ·have ⟨he,_,_⟩:=Cd P1 j hj;rw[if_neg (by omega),P4 j x hj a3]
   ·have ⟨b7,_,_⟩:=Cd P1 (j+1) a3;exact (Cq b7 q).elim⟩
end
def E5 (P:Nat->Prop) (h: ∃j,P j): ∃b,P b/\ ∀j,j<b-> ¬P j:=by
 have ⟨j,hj⟩:=h;induction j using Nat.strongRecOn with
 |_ j ih=>
  by_cases h: ∃k<j,P k
  ·have ⟨k,hk,pk⟩:=h;exact ih k hk pk
  ·exact ⟨j,hj,λ k hk pk=>h ⟨k,hk,pk⟩⟩
def E8 (P:Nat->Prop) (m b) (hb:P b) (b0: ∀j,P j->j<m):∃d,P d/\ ∀j,P j->j<=d:=by
 have:=b0 b hb;have ⟨j,hj,c5⟩:=E5 (λ j=>P (m-j)) ⟨m-b,by rwa[show m-(m-b)=b by omega]⟩
 refine ⟨m-j,hj,λ x hx=>Fq λ h=>?_⟩;have:=b0 x hx;exact c5 (m-x) (by omega) (by rwa[show m-(m-x)=x by omega])
def A0 (D:Nat->Nat):Nat->Nat
 |0=>0
 |k+1=>A0 D k+D k
def C9 (a c:Nat->Nat): ∀k,A0 (λ j=>a j+c j) k=A0 a k+A0 c k
 |0=>rfl
 |k+1=>by simp only[A0,C9 a c k];omega
def Dk (c:Nat->Nat) (b): ∀k,b<k->c b<=A0 c k
 |0,h=>absurd h (Gu _)
 |k+1,h=>by show c b<=A0 c k+c k;by_cases hb:b<k;have:=Dk c b k hb;omega;rw[show b=k by omega];omega
section
variable (N:Aa F)
def Bw (j):V K (N.D j):=λ i=>if i.val=0 then F.one else F.zero
def Wv (b:Nat):(j:Nat)->V K (N.D j)
 |0=>if b=0 then Bw N 0 else λ _=>F.zero
 |j+1=>if j+1=b then Bw N (j+1) else if b<=j then (N.T j) (Wv b j) else λ _=>F.zero
def Fg (b:Nat):Wv N b b=Bw N b:=by cases b<;>simp[Wv]
def Cg (b j:Nat) (h:b<=j):Wv N b (j+1)=N.T j (Wv N b j):=by simp[Wv,h,show j+1≠b by omega]
def Fh (t:Nat) (c:K) (j):A6 F (N.D j):=⟨λ x=>if h:t<N.D j then F.mul c (x ⟨t,h⟩) else F.zero,λ u v=>by split<;>simp[*,F.mul_add,F.zero_add],λ a u=>by split<;>simp[*,Bg,Ab]⟩
def Lc (o:A6 F b) (f:F0 F a b):A6 F a:=⟨λ x=>o (f x),λ u v=>by rw[A7 f,o.map_add],λ c u=>by rw[A1 f,o.map_smul]⟩
def Fb (d:Nat) (Z: ∀j,A6 F (N.D j)) (j:Nat):A6 F (N.D j):=
 if j<d then Lc (Fb d Z (j+1)) (N.T j) else Z j
termination_by d-j
def Bu (h:n=0) (u v:V K n):u=v:=by funext i;exact (Cq h i).elim
def Et (m): ∀n (N),A0 N.D m=n->(∀j,m<=j->N.D j=0)-> ∃(B:Lb m) (N2:Aa F),Nonempty (A2 B N2)/\Nonempty (Ar N N2):=by
 intro n;induction n using Nat.strongRecOn with|_ n ih=>?_
 intro N hn hm;by_cases a9:∃j,0<N.D j;rotate_left;exact ⟨[],N,⟨Du N λ j=>Fq λ h=>a9 ⟨j,by omega⟩⟩,⟨Ar.refl N⟩⟩
 have ⟨b,b6,b9⟩:=E5 (λ j=>0<N.D j) a9;have d0:b<m:=Fq λ h=>by have:=hm b (by omega);omega
 have d1:Wv N b b≠λ _=>F.zero:=λ h=>Bp (by simpa[Fg,Bw] using congrFun h ⟨0,b6⟩)
 have ⟨d,⟨b0,c3⟩,c0⟩:=E8 (λ j=>b<=j/\Wv N b j≠λ _=>F.zero) m b ⟨Gw _,d1⟩ (λ j ⟨_,hj⟩=>Fq λ h=>hj (Bu (hm j (by omega)) _ _));have d2:d<m:=Fq λ h=>c3 (Bu (hm d (by omega)) _ _)
 have c1: ∀j,d<j->Wv N b j=λ _=>F.zero:=by intro j hj;apply Fq;intro b8;have:=c0 j ⟨by omega,b8⟩;omega
 have ⟨t,ht⟩: ∃t,Wv N b d t≠F.zero:=Fq λ h=> c3 (funext λ i=>Fq λ hi=>h ⟨i,hi⟩)
 let c:=F.inv (Wv N b d t);let Z:=Fh N t.val c;let Y:=Fb N d Z;let W:=Wv N b
 have P1: ∀j,Au b d j->Y j (W j)=F.one:=by
  have a6: ∀k j,d-j=k->Au b d j->Y j (Wv N b j)=F.one:=by
   intro k;induction k with
   |zero=>intro j hj a8;obtain rfl:j=d:=(by omega);show Fb N j Z j _=_;rw[Fb,if_neg (by omega)];show (if h:t.val<N.D j then _ else _)=_;rw[dif_pos t.isLt];exact F.inv_mul_cancel _ ht
   |succ k ih=>intro j hj a8;show Fb N d Z j _=_;rw[Fb,if_pos (by omega)];show Y (j+1) _=_;rw[<-Cg N b j a8.1];exact ih (j+1) (by omega) (by omega)
  exact λ j a8=>a6 _ j rfl a8
 let A:=Ai P1
 have ⟨B',N2',⟨b'⟩,⟨e'⟩⟩:=ih (A0 (Dn P1).D m) (by have d7:A0 N.D m=A0 (Dn P1).D m+A0 (λ j=>(A j).e) m:=(by rw[<-C9];congr 1;funext j;exact ((A j).hn).symm);have:=Dk (λ j=>(A j).e) b m d0;rw[(Bt P1 b ⟨Gw _,b0⟩).1] at this;omega) _ rfl λ j hj=>by have:=(A j).hn;have:=hm j hj;show (A j).n' =0;omega
 exact ⟨B' ++[⟨b,d,b0,d2⟩],_,⟨Dt b' (E2 _ _ (λ j=>(A j).he) λ j=>if h:Au b d j then by rw[(Bt P1 j h).1];exact ⟨λ _=>h,λ _=>rfl⟩ else by rw[(Cd P1 j h).1];exact ⟨nofun,λ h' =>absurd h' h⟩)⟩,⟨(Dz P1 (λ j x _ h2=>by show _=Fb N d Z j x;rw[Fb,if_pos (by omega)];rfl) (λ j h1 _=>(Cg N b j h1.1).symm) (λ j h1 h2=>by show N.T j (Wv N b j)=_;rw[<-Cg N b j h1.1];exact c1 (j+1) (by omega)) λ j x h1 h2=>by have d3:j<b:=(by omega);rw[Bu (by have:=b9 j d3;omega) x (λ _=>F.zero),Dc];exact Cy _).trans (D1 _ e')⟩⟩
def Fk: ∀{K:Type} (F:Fu K) (m) (M:Gd F m), ∃B:Lb m,Nonempty (Gg M (Fv F m B)):=by intro K F m M;have ⟨B,N2,⟨bm⟩,⟨e⟩⟩:=Et m _ (Cl M) rfl (λ j hj=>Bb M j (by omega));exact ⟨B,⟨Ey (e.trans (Fa bm (As _ B)))⟩⟩
variable {m:Nat} {B:Lb m} {N:Aa F} (bm:A2 B N)
def E7: ∀(c r) (f:F0 F r c),(∀x y,f x=f y->x=y)->r<=c:=by
 intro c;induction c with
 |zero=>intro r f hf;apply Fq;intro hr;exact Bp (congrFun (hf (λ _=>F.one) (λ _=>F.zero) (Bu rfl _ _)) ⟨0,by omega⟩)
 |succ c ih=>
  intro r f hf;let a4:A6 F r:=⟨λ x=>f x (Fin.last c),λ u v=>f.map_add u v _,λ a u=>f.map_smul a u _⟩;have b4: ∀v v' :V K (c+1),v∘Fin.castSucc=v'∘Fin.castSucc->v (Fin.last c)=v' (Fin.last c)->v=v' :=λ v v' h1 h2=>funext λ i=>Fin.lastCases (motive:=λ i=>v i=v' i) h2 (λ j=>congrFun h1 j) i
  have ⟨S,hS⟩: ∃S:A8 F r,∀y,a4 (S.U y)=F.zero:=by
   by_cases hz: ∀x,a4 x=F.zero
   ·exact ⟨E0 r,λ y=>hz _⟩
   have ⟨x0,d5⟩: ∃x0,a4 x0≠F.zero:=Fq λ h=>hz (λ x=>Fq λ hx=>h ⟨x,hx⟩)
   have hw:a4 (λ i=>F.mul (F.inv (a4 x0)) (x0 i))=F.one:=by rw[a4.map_smul];exact F.inv_mul_cancel _ d5
   exact ⟨Dr r a4 _ hw,(Dr r a4 _ hw).oU⟩
  have:=ih S.n' ⟨λ y=>f (S.U y)∘Fin.castSucc,λ u v i=>by rw[A7 S.U];exact f.map_add _ _ _,λ a u i=>by rw[A1 S.U];exact f.map_smul _ _ _⟩ (λ y y' d6=>by
    rw[<-S.RU y,<-S.RU y',hf _ _ (b4 _ _ d6 ((hS y).trans (hS y').symm))])
  have:=S.hn;have:=S.he;omega
def De {M N:Gd F m} (e:Gg M N) (j:Nat):Gh F (dN M j) (dN N j):=
 if h:j<m then Be (A5 (Af M j h)) (Be (e.iso ⟨j,h⟩) (A5 (Af N j h).symm))
 else A5 (by simp only[Bb _ j h])
def C5 {M N:Gd F m} (e:Gg M N) (j:Nat) (h:j<m) (u:V K (dN M j)):(De e j).toMap u=Ao (Af N j h).symm ((e.iso ⟨j,h⟩).toMap (Ao (Af M j h) u)):=by unfold De;rw[dif_pos h];rfl
def E4 {M N:Gd F m} (e:Gg M N):Ar (Cl M) (Cl N):=⟨De e,λ j u=>by
  by_cases h:j+1<m
  ·show (De e (j+1)).toMap (tN M j u)=tN N j ((De e j).toMap u);rw[C5 e (j+1) h];erw [C5 e j (Ft h)];simp only[Ce _ j h];exact Ha (Ao (Af N (j+1) h).symm) (e.comm j h _)
  ·exact Bu (Bb N (j+1) h) _ _⟩
def A4 (N:Aa F) (b:Nat):(k:Nat)->F0 F (N.D b) (N.D (b+k))
 |0=>Ct (N.D b)
 |k+1=>A9 (N.T (b+k)) (A4 N b k)
def B8 {A B:Aa F} (e:Ar A B) (b): ∀k u, (e.iso (b+k)).toMap (A4 A b k u)=A4 B b k ((e.iso b).toMap u)
 |0,u=>rfl
 |k+1,u=>(e.comm (b+k) _).trans (Ha (B.T (b+k)) (B8 e b k u))
def El {a c:Nat} (g:F0 F a c) (r:Nat):Prop:=
 ∃L:F0 F r a,∀x y,g (L x)=g (L y)->x=y
def B9 {A B:Aa F} (e:Ar A B) (b k r:Nat) (h:El (A4 A b k) r):El (A4 B b k) r:=by have ⟨L,hL⟩:=h;refine ⟨A9 (e.iso b).toMap L,λ x y a2=>hL x y ?_⟩;apply Cu (e.iso (b+k));rw[B8,B8];exact a2
def Bk (b): ∀k u q, (∀p,bm.lab b p=bm.lab (b+k) q->A4 N b k u q=u p)/\ ((∀p,bm.lab b p≠bm.lab (b+k) q)->A4 N b k u q=F.zero)
 |0,u,q=>by refine ⟨λ p hp=> ?_,λ h=>absurd rfl (h q)⟩;show u q=u p;rw[bm.inj b p q hp]
 |k+1,u,q=>by
  have ih:=Bk b k u;refine ⟨λ p hp=> ?_,λ h=> ?_⟩
  ·have ⟨p',a5⟩:=(bm.img (b+k) _).1 ⟨Nat.le_trans ((bm.img b _).2 ⟨p,hp⟩).1 (Nat.le_add_right _ _),Nat.le_trans (Nat.le_succ _) ((bm.img (b+k+1) _).2 ⟨q,rfl⟩).2⟩;show N.T (b+k) (A4 N b k u) q=u p;rw[bm.tr1 (b+k) _ q p' a5];exact (ih p').1 p (hp.trans a5.symm)
  ·show N.T (b+k) (A4 N b k u) q=F.zero
   by_cases b3: ∃p',bm.lab (b+k) p' =bm.lab (b+k+1) q
   ·have ⟨p',a5⟩:=b3;rw[bm.tr1 (b+k) _ q p' a5];exact (ih p').2 (λ p hp=>h p (hp.trans a5))
   ·exact bm.tr0 (b+k) _ q (λ p' a5 =>b3 ⟨p',a5⟩)
def Ah (b k:Nat):List (Fin (N.D b)):=(Ga _).filter λ p=>decide (b+k<=(B.get (bm.lab b p)).death)
def C1 (b k) (p:Fin (N.D b)):p∈Ah bm b k↔∃q,bm.lab b p=bm.lab (b+k) q:=by
 have:=((bm.img b _).2 ⟨p,rfl⟩).1;unfold Ah;rw[G9];simp only[G3,true_and,decide_eq_true_eq];constructor
 ·intro h;have ⟨q,hq⟩:=(bm.img (b+k) _).1 ⟨by omega,h⟩;exact ⟨q,hq.symm⟩
 ·rintro ⟨q,hq⟩;exact ((bm.img (b+k) _).2 ⟨q,hq.symm⟩).2
def Dg (F:Fu K) (l:List (Fin a)):F0 F l.length a:=⟨λ y p=>(Fz l p).elim F.zero y,λ u v p=>by cases Fz l p with|some i=>rfl|none=>exact (F.zero_add F.zero).symm,λ c u p=>by cases Fz l p with|some i=>rfl|none=>exact (Ab c).symm⟩
def Co (b k):El (A4 N b k) (Ah bm b k).length:=by
 refine ⟨Dg _ (Ah bm b k),λ x y a2=>funext λ i=> ?_⟩;have ⟨q,hq⟩:=(C1 bm b k ((Ah bm b k).get i)).1 (Hd _ _);have e:∀z,Dg F (Ah bm b k) z ((Ah bm b k).get i)=z i:=λ z=>by show (Fz _ _).elim F.zero z=_;rw[Df (Ah bm b k) ((G1 _).sublist G2)];rfl
 exact (e x).symm.trans (((Bk bm b k _ q).1 _ hq).symm.trans ((congrFun a2 q).trans (((Bk bm b k _ q).1 _ hq).trans (e y))))
def Cr (b k r) (h:El (A4 N b k) r):r<=(Ah bm b k).length:=by
 have ⟨L,hL⟩:=h;apply E7 _ r (A9 ⟨λ v i=>v ((Ah bm b k).get i),λ _ _ _=>rfl,λ _ _ _=>rfl⟩ L);intro x y a2;apply hL;funext q;by_cases b3: ∃p,bm.lab b p=bm.lab (b+k) q
 ·have ⟨p,hp⟩:=b3;simp only[(Bk bm b k _ q).1 p hp];have ⟨i,hi⟩:=G8.1 ((C1 bm b k p).2 ⟨q,hp⟩);rw[<-hi];exact congrFun a2 i
 ·simp only[(Bk bm b k _ q).2 (λ p hp=>b3 ⟨p,hp⟩)]
def Ep {B1 B2:Lb m} {N1 N2:Aa F} (bm1:A2 B1 N1) (bm2:A2 B2 N2) (e:Ar N1 N2) (b k:Nat):(Ah bm1 b k).length=(Ah bm2 b k).length:=Nat.le_antisymm (Cr bm2 b k _ (B9 e b k _ (Co bm1 b k))) (Cr bm1 b k _ (B9 e.symm b k _ (Co bm2 b k)))
def Eh {E:Type} (Q:E->Bool) (l:List E) (n) (e:l.length=n):((Ga n).filter (λ p=>Q (l.get (F2 e.symm p)))).length=(l.filter Q).length:=by
 subst e;conv=>rhs;rw[show l=(Ga l.length).map l.get from List.ext_getElem (by simp) (by simp)]
 rw[List.filter_map,List.length_map];rfl
def Jb (B:Lb m) (x y:Nat):Nat:=(B.filter (λ J=>decide (J.birth<x/\y<=J.death))).length
def C6 (B:Lb m) (b k:Nat) (d9:b+k<m):(Ah (As F B) b k).length=Jb B (b+1) (b+k):=by
 have hb:b<m:=by omega
 let Q:Fin B.length->Bool:=λ k' =>decide (b+k<=(B.get k').death)
 rw[show Ah (As F B) b k=(Ga _).filter (λ p=>Q ((Fy B ⟨b,hb⟩).get (F2 (Af _ b hb) p))) from G4 λ p _=>by rw[show (As F B).lab b p=_ from Ax B b hb p]];refine (Eh Q (Fy B ⟨b,hb⟩) _ (Af (Fv F m B) b hb).symm).trans ?_;rw[Fy,List.filter_filter,G4 (q:=λ J=>decide ((B.get J).birth<b+1/\b+k<=(B.get J).death)) λ x _=>Bool.eq_iff_iff.2 (by simp only[Q,Hj,Bool.and_eq_true,decide_eq_true_eq];constructor<;>intro h<;>omega)];exact Eh (λ J=>decide (J.birth<b+1/\b+k<=J.death)) B _ rfl
def Dj (B:Lb m) (x y) (h:x=0\/m<=y):Jb B x y=0:=by unfold Jb;rw[List.filter_eq_nil_iff.2 λ J _=>by have:=J.hlt;simp<;>omega];rfl
def Bn (I:Fs m): ∀B:Lb m,B.count I+Jb B (I.birth+1) (I.death+1)+Jb B I.birth I.death=Jb B (I.birth+1) I.death+Jb B I.birth (I.death+1)
 |[]=>rfl
 |J::B=>by
  have:=Bn I B;cases J;cases I;simp only[Jb,List.filter_cons,List.count_cons,apply_ite List.length,List.length_cons,decide_eq_true_eq,beq_iff_eq,Interval.mk.injEq] at*;split<;>split<;>split<;>split<;>split<;>omega
def Fp: ∀{K:Type} (F:Fu K) (m) (B1 B2:Lb m), Nonempty (Gg (Fv F m B1) (Fv F m B2))-> ∀I:Fs m,B1.count I=B2.count I:=by
 intro K F m B1 B2 ⟨e⟩ I;have cg: ∀x y,x<=y+1->Jb B1 x y=Jb B2 x y:=by
  intro x y a2;rcases x with _|x
  ·simp only[Dj _ _ y (.inl rfl)]
  by_cases hy:y<m
  ·rw[show y=x+(y-x) by omega,<-C6 (F:=F) B1 x _ (by omega),<-C6 (F:=F) B2 x _ (by omega)];exact Ep (As _ B1) (As _ B2) (E4 e) x _
  ·rw[Dj B1 _ y (.inr (by omega)),Dj B2 _ y (.inr (by omega))]
 have:=Bn I B1;have:=Bn I B2;have:=I.hle;have:=cg (I.birth+1) (I.death+1) (by omega);have:=cg I.birth I.death (by omega);have:=cg (I.birth+1) I.death (by omega);have:=cg I.birth (I.death+1) (by omega);omega
end
end OMA.S_mo_393354.D
open OMA.S_mo_393354.D in
theorem OMA.solution:type_of% @OMA.S_mo_393354.main:=⟨Fk,Fp,Fm,Fl,Fj,Fn⟩
