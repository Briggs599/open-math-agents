import OMAStatements.S_mo_356334
open Classical renaming byContradiction → aE,choose_spec → aJ,choose → aM
open Fin renaming ext → aK
open Int renaming natCast_mul → aD,emod_nonneg → aL,ofNat_eq_natCast → aN,ne_of_gt → aO,natCast_add → aR,toNat_of_nonneg → aY,negSucc → bB,mul_one → bC,mul_assoc → bD,emod_lt_of_pos → bN,one_mul → bO,mul_emod → bP,mul_ediv_add_emod → bX
open List renaming mem_flatMap → bV,mem_map → bW
open Nat renaming gcd → aA,mul_comm → aB,mul_assoc → aC,max → aF,pow_add → aG,eq_zero_or_pos → aH,mul_zero → aI,strongRecOn → aP,mul_le_mul_left → aQ,mod_add_mod → aS,pow_succ → aT,pow_pos → aU,add_comm → aV,one_mul → aW,mod_add_div → aX,le_max_left → aZ,le_max_right → bA,add_mod_mod → bE,add_assoc → bF,mod_eq_of_lt → bG,le_of_lt → bH,mod_self → bI,mul_mod → bJ,Coprime → bK,dvd_of_mod_eq_zero → bL,gcd_zero_left → bM,gcd_dvd_left → bQ,gcd_dvd_right → bR,pow_zero → bS,add_sub_cancel' → bT,not_lt_zero → bU
open OMA.S_mo_356334 renaming fgNsmul → Qa,fgMulSub → Qb,IsCoboundary → Qc,inflateMod → Qd,fgNeg → Qe,fgAdd → Qf,fgZero → Qg,CohomEq → Qh,InCongLevel → Qi,IsCocycle → Qj,inflateCocycle → Qk,KummerSystem → Ql,IsFiniteIndex → Qm,FGSubgroup → Qn,FGAb → Qo,IsEllAdicElem → Qp,GrpQuot → Qq,H1MonodromyTorsion → Qr,mapNsmul → Qs,abNsmul → Qt,IsEllTors → Qu,mapAdd → Qv,GMod → Qw,AbGrp → Qx,IsPrime → Qy,Grp → Qz,mapNeg → Wa,GModHom → Wb,abZsmul → Wc,VanishesOnKer → Wd,EllAdicEq → We,mapZsmul → Wf
namespace OMA.S_mo_356334
theorem Z3 (M:Qx) (a:M.Carrier):M.add a M.zero=a:=by rw[M.add_comm,M.zero_add]
theorem Z5 (M:Qx) (a:M.Carrier):M.add a (M.neg a)=M.zero:=by rw[M.add_comm,M.neg_add]
theorem Kf (M:Qx) (a b c:M.Carrier) (h:M.add a b=M.add a c):b=c:=by have:=congrArg (M.add (M.neg a)) h;rwa[<- M.add_assoc,<- M.add_assoc,M.neg_add,M.zero_add,M.zero_add] at this
theorem Mj (M:Qx) (a b c:M.Carrier) (h:M.add b a=M.add c a):b=c:=by rw[M.add_comm b,M.add_comm c] at h;exact Kf M a b c h
theorem Z4 (M:Qx) (a b:M.Carrier) (h:M.add a b=M.zero):b=M.neg a:=by apply Kf M a;rw[h,Z5]
theorem Ld (M:Qx):M.neg M.zero=M.zero:=
 (Z4 M M.zero M.zero (M.zero_add _)).symm
theorem Kp (M:Qx) (a:M.Carrier):M.neg (M.neg a)=a:=
 (Z4 M (M.neg a) a (M.neg_add a)).symm
theorem Kn (M:Qx) (a b c d:M.Carrier):M.add (M.add a b) (M.add c d)=M.add (M.add a c) (M.add b d):=by
 rw[M.add_assoc,<- M.add_assoc b,M.add_comm b c,M.add_assoc c,<- M.add_assoc]
theorem Z7 (M:Qx) (a b:M.Carrier):M.neg (M.add a b)=M.add (M.neg a) (M.neg b):=by
 symm;apply Z4
 rw[Kn,Z5,Z5,M.zero_add]
theorem Kv {G:Qz} (M:Qw G) (g:G.Carrier):M.act g M.ab.zero=M.ab.zero:=by
 have h:=M.act_add g M.ab.zero M.ab.zero;rw[M.ab.zero_add] at h
 have H:M.ab.add (M.act g M.ab.zero) M.ab.zero=M.ab.add (M.act g M.ab.zero) (M.act g M.ab.zero):=by rw[Z3];exact h
 exact (Kf _ _ _ _ H).symm
theorem Lv {G:Qz} (M:Qw G) (g:G.Carrier) (x:M.ab.Carrier):M.act g (M.ab.neg x)=M.ab.neg (M.act g x):=by
 apply Z4;rw[<- M.act_add,Z5,Kv]
theorem Me {G:Qz} (M:Qw G) (c:G.Carrier->M.ab.Carrier) (O:Qj M c):c G.one=M.ab.zero:=by
 have h:=O G.one G.one;rw[G.one_mul,M.act_one] at h;have H:M.ab.add (c G.one) M.ab.zero=M.ab.add (c G.one) (c G.one):=by rw[Z3];exact h
 exact (Kf _ _ _ _ H).symm
theorem K4 {G:Qz} (M:Qw G) (a b:G.Carrier->M.ab.Carrier) (T:Qc M a) (hb:Qc M b):Qc M (Qv M a b):=by
 obtain ⟨m,J⟩:=T;obtain ⟨n,hn⟩:=hb;refine ⟨M.ab.add m n,λ g=> ?_⟩
 unfold Qv;rw[J,hn,M.act_add,Z7,Kn]
theorem Lw {G:Qz} (M:Qw G) (a:G.Carrier->M.ab.Carrier) (T:Qc M a):Qc M (Wa M a):=by
 obtain ⟨m,J⟩:=T;refine ⟨M.ab.neg m,λ g=> ?_⟩
 unfold Wa;rw[J,Z7,Lv]
theorem Ko {G:Qz} (M:Qw G) (a b:G.Carrier->M.ab.Carrier) (h:∀ g,a g=b g) (T:Qc M a):Qc M b:=by
 have:a=b:=funext h;rw[<- this];exact T
theorem Z2 {G:Qz} (M:Qw G) (a b c:G.Carrier->M.ab.Carrier) (A:Qh M a b) (H:Qh M b c):Qh M a c:=by
 unfold Qh at *
 apply Ko M _ _ _ (K4 M _ _ A H);intro g;unfold Qv Wa;rw[M.ab.add_assoc,<- M.ab.add_assoc (M.ab.neg (b g)),M.ab.neg_add,M.ab.zero_add]
theorem La {G:Qz} (M:Qw G) (a b:G.Carrier->M.ab.Carrier) (A:Qh M a b):Qh M b a:=by
 unfold Qh at *
 apply Ko M _ _ _ (Lw M _ A);intro g;unfold Qv Wa;rw[Z7,Kp,M.ab.add_comm]
theorem Kq {G:Qz} (M:Qw G) (a:G.Carrier->M.ab.Carrier):Qh M a a:=by
 refine ⟨M.ab.zero,λ g=> ?_⟩
 unfold Qv Wa;rw[Z5,Kv,Z5]
theorem Kw {G:Qz} (M:Qw G) (a a' b b':G.Carrier->M.ab.Carrier) (A:Qh M a a') (H:Qh M b b'):Qh M (Qv M a b) (Qv M a' b'):=by
 unfold Qh at *
 apply Ko M _ _ _ (K4 M _ _ A H);intro g;unfold Qv Wa;rw[Z7,Kn]
theorem Mf {G:Qz} (M:Qw G) (a b:G.Carrier->M.ab.Carrier) (h:a=b):Qh M a b:=by rw[h];exact Kq M b
theorem L4 {G Q:Qz} (π:Qq G Q):π.toFun G.one=Q.one:=by
 have J:=π.map_mul G.one G.one;rw[G.one_mul] at J;have hmul:=congrArg (Q.mul (Q.inv (π.toFun G.one))) J
 rw[Q.inv_mul,<- Q.mul_assoc,Q.inv_mul,Q.one_mul] at hmul;exact hmul.symm
theorem Km:∀ (G Q:Qz) (π:Qq G Q) (MQ:Qw Q), (∀ c₁ c₂,Qj MQ c₁->Qj MQ c₂->Qh (Qd π MQ) (Qk π MQ c₁) (Qk π MQ c₂)->Qh MQ c₁ c₂) ∧ (∀ c,Qj (Qd π MQ) c->(Wd π MQ c ↔ ∃ cQ,Qj MQ cQ∧c=Qk π MQ cQ)):=by
 intro G Q π MQ;refine ⟨?_,?_⟩
 . intro c₁ c₂ _ _ h;obtain ⟨m,J⟩:=h;refine ⟨m,λ q=> ?_⟩
   obtain ⟨g,rfl⟩:=π.surj q;exact J g
 . intro c O;constructor
   . intro W
     have wd:∀ g g',π.toFun g=π.toFun g'->c g=c g':=by
      intro g g' h;have hk:π.toFun (G.mul (G.inv g) g')=Q.one:=by rw[π.map_mul,<- h,<- π.map_mul,G.inv_mul,L4]
      have e:g'=G.mul g (G.mul (G.inv g) g'):=by rw[<- G.mul_assoc,G.mul_inv,G.one_mul]
      rw[e,O,W _ hk];show c g=MQ.ab.add (c g) (MQ.act (π.toFun g) MQ.ab.zero);rw[Kv];exact (Z3 MQ.ab (c g)).symm
     let pick:Q.Carrier->G.Carrier:=λ q=>aM (π.surj q)
     have ht:∀ q,π.toFun (pick q)=q:=λ q=>aJ (π.surj q)
     refine ⟨λ q=>c (pick q),?_,?_⟩
     . intro q₁ q₂;show c (pick (Q.mul q₁ q₂))=MQ.ab.add (c (pick q₁)) (MQ.act q₁ (c (pick q₂)))
       have A:c (pick (Q.mul q₁ q₂))=c (G.mul (pick q₁) (pick q₂)):=
         wd _ _ (by rw[ht,π.map_mul,ht,ht])
       rw[A,O];show MQ.ab.add (c (pick q₁)) (MQ.act (π.toFun (pick q₁)) (c (pick q₂)))=_;rw[ht]
     . funext g;exact wd _ _ (by rw[ht])
   . rintro ⟨cQ,hG,rfl⟩ h hh;show cQ (π.toFun h)=MQ.ab.zero;rw[hh];exact Me MQ cQ hG
theorem Mc (M:Qx) (Bd:Int) (x:M.Carrier):M.add (Wc M (Bd-1) x) x=Wc M Bd x:=by
 rcases Bd with n|n
 . cases n with
   | zero=>show M.add (M.neg (Qt M 1 x)) x=M.zero;show M.add (M.neg (M.add M.zero x)) x=M.zero;rw[M.zero_add,M.neg_add]
   | succ n=>
     have:(Int.ofNat (n+1)-1:Int)=Int.ofNat n:=by rw[aN,aN];omega
     rw[this];rfl
 . have:(bB n-1:Int)=bB (n+1):=by omega
   rw[this];show M.add (M.neg (M.add (Qt M (n+1) x) x)) x=M.neg (Qt M (n+1) x);rw[Z7,M.add_assoc,M.neg_add,Z3]
theorem Lm:∀ (G:Qz) (M:Qw G) (z:G.Carrier) (Bd:Int), (∀ g,G.mul z g=G.mul g z)->(∀ x,M.act z x=Wc M.ab Bd x)->∀ c,Qj M c->Qc M (Wf M (Bd-1) c):=by
 intro G M z Bd F hl c O;refine ⟨c z,λ g=> ?_⟩
 have A:=O z g;have H:=O g z;rw[F g,H,hl] at A;unfold Wf;rw[<- Mc] at A
 have L:M.ab.add (M.act g (c z)) (c g)
     = M.ab.add (M.ab.add (Wc M.ab (Bd-1) (c g)) (c z)) (c g):=by
   rw[M.ab.add_comm (M.act g (c z)) (c g),A,<- M.ab.add_assoc,M.ab.add_comm (c z)]
 have h4:=Mj M.ab (c g) _ _ L;rw[h4,M.ab.add_assoc,Z5,Z3]
theorem Kz {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (n:Nat) (x:Qo r ds):Qa hpos (n+1) x=Qf hpos (Qa hpos n x) x:=by
 unfold Qa Qf;congr 1
 . funext i;simp only;rw[aR,Int.add_mul];simp
 . funext j;apply aK;simp only;rw[aS,Nat.succ_mul]
theorem K0 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (x:Qo r ds):Qa hpos 0 x=Qg hpos:=by
 unfold Qa Qg;congr 1
 . funext i;simp
 . funext j;apply aK;simp
theorem K1 {r:Nat} {ds:List Nat} {hpos:∀ j:Fin ds.length,0<ds.get j} {ell:Nat} {Gk Gl:Qz} {π:Qq Gk Gl} (K:Ql r hpos ell Gk Gl π) (N:Nat) (x:Qo r ds):∀ n, Qh (Qd π (K.torsMod N)) (K.kummer N (Qa hpos n x)) (Qs (Qd π (K.torsMod N)) n (K.kummer N x)):=by
 intro n
 induction n with
 | zero=>rw[K0];exact K.kummer_zero N
 | succ n ih=>rw[Kz];apply Z2 _ _ _ _ (K.kummer_add N _ _);exact Kw _ _ _ _ _ ih (Kq _ _)
theorem Z6 {G:Qz} (M:Qw G) (a:G.Carrier->M.ab.Carrier) (h:Qc M a):Qh M a (λ _=>M.ab.zero):=by
 unfold Qh;apply Ko M a _ _ h;intro g;unfold Qv Wa;rw[Ld,Z3]
theorem Ln:∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat),2<=ell->∀ (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π), (∀ seq,Qp hpos ell seq->∃ e:Nat,∀ N,Qc (Qd π (K.torsMod N)) (Qs (Qd π (K.torsMod N)) (ell^e) (K.kummer N (seq N))))->r=0:=by
 intro r ds hpos ell ho Gk Gl π K hyp
 cases r with
 | zero=>rfl
 | succ r'=>
   exfalso;let x0:Qo (r'+1) ds:=(λ i=>if i.1=0 then 1 else 0,λ j=>⟨0,hpos j⟩)
   have hr:Qp hpos ell (λ _=>x0):=by
    intro N;refine ⟨Qg hpos,?_⟩;unfold Qf Qe Qa Qg;congr 1
    . funext i;simp only;rw[Int.add_right_neg];simp
    . funext j;apply aK;simp
   have ⟨e,he⟩:=hyp _ hr
   have A:=Z2 _ _ _ _ (K1 K (e+1) x0 (ell^e))
     (Z6 _ _ (he (e+1)))
   have H:=(K.kummer_ker (e+1) _).1 A;obtain ⟨y,R⟩:=H;have L:=congrArg (λ p:Qo (r'+1) ds=>p.1 ⟨0,by omega⟩) R
   simp only[Qa,x0,if_true,bC] at L;rw[aT,aD,bD] at L
   have hB:((ell^e:Nat):Int)≠0:=by
    have:0<ell^e:=aU (by omega)
    omega
   have h4:(1:Int)=(ell:Int)*y.1 ⟨0,by omega⟩:=by apply Int.eq_of_mul_eq_mul_left hB;rw[bC];exact L
   have h5:(ell:Int)∣1:=⟨_,h4⟩;have:=Int.eq_one_of_dvd_one (by omega) h5
   omega
theorem Kc {r:Nat} {ds:List Nat} (x y:Qo r ds) (A:∀ i,x.1 i=y.1 i) (H:∀ j,(x.2 j).val=(y.2 j).val):x=y:=by
 obtain ⟨x1,x2⟩:=x;obtain ⟨y1,y2⟩:=y;have e1:x1=y1:=funext A;have e2:x2=y2:=funext λ j=>aK (H j)
 rw[e1,e2]
theorem Kd {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a b c:Qo r ds):Qf hpos (Qf hpos a b) c=Qf hpos a (Qf hpos b c):=by
 apply Kc
 . intro i;show a.1 i+b.1 i+c.1 i=a.1 i+(b.1 i+c.1 i);rw[Int.add_assoc]
 . intro j
   show (((a.2 j).val+(b.2 j).val)%ds.get j+(c.2 j).val)%ds.get j=((a.2 j).val+((b.2 j).val+(c.2 j).val)%ds.get j)%ds.get j
   rw[aS,bE,bF]
theorem Kh {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a b:Qo r ds):Qf hpos a b=Qf hpos b a:=by
 apply Kc
 . intro i;show a.1 i+b.1 i=b.1 i+a.1 i;rw[Int.add_comm]
 . intro j;show ((a.2 j).val+(b.2 j).val)%ds.get j=((b.2 j).val+(a.2 j).val)%ds.get j;rw[aV]
theorem Z9 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a:Qo r ds):Qf hpos (Qg hpos) a=a:=by
 apply Kc
 . intro i;show 0+a.1 i=a.1 i;rw[Int.zero_add]
 . intro j;show (0+(a.2 j).val)%ds.get j=(a.2 j).val;rw[Nat.zero_add,bG (a.2 j).isLt]
theorem Kr {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a:Qo r ds):Qf hpos (Qe hpos a) a=Qg hpos:=by
 apply Kc
 . intro i;show -a.1 i+a.1 i=0;rw[Int.add_left_neg]
 . intro j;show ((ds.get j-(a.2 j).val)%ds.get j+(a.2 j).val)%ds.get j=0
   rw[aS,Nat.sub_add_cancel (bH (a.2 j).isLt),bI]
def Kb {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j):Qx where
  Carrier:=Qo r ds
  zero:=Qg hpos
  add:=Qf hpos
  neg:=Qe hpos
  add_assoc:=Kd hpos
  add_comm:=Kh hpos
  zero_add:=Z9 hpos
  neg_add:=Kr hpos
theorem Z8 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (n:Nat) (x:Qo r ds):Qa hpos n x=Qt (Kb hpos) n x:=by
 induction n with
 | zero=>exact K0 hpos x
 | succ n ih=>rw[Kz,ih];rfl
theorem Z1 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a b:Nat) (x:Qo r ds):Qa hpos a (Qa hpos b x)=Qa hpos (a*b) x:=by
 apply Kc
 . intro i;show (a:Int)*((b:Int)*x.1 i)=((a*b:Nat):Int)*x.1 i;rw[aD,bD]
 . intro j;show (a*((b*(x.2 j).val)%ds.get j))%ds.get j=(a*b*(x.2 j).val)%ds.get j;rw[bJ,Nat.mod_mod,<- bJ,aC]
theorem Lc (M:Qx) (n:Nat) (a b:M.Carrier):Qt M n (M.add a b)=M.add (Qt M n a) (Qt M n b):=by
 induction n with
 | zero=>show M.zero=M.add M.zero M.zero;rw[M.zero_add]
 | succ n ih=>show M.add (Qt M n (M.add a b)) (M.add a b)=M.add (M.add _ a) (M.add _ b);rw[ih,Kn]
theorem Lj (M:Qx) (n:Nat):Qt M n M.zero=M.zero:=by
 induction n with
 | zero=>rfl
 | succ n ih=>show M.add (Qt M n M.zero) M.zero=M.zero;rw[ih,M.zero_add]
theorem Md (M:Qx) (n:Nat) (a:M.Carrier):Qt M n (M.neg a)=M.neg (Qt M n a):=by
 apply Z4;rw[<- Lc,Z5,Lj]
theorem Lk {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (x z:Qo r ds) (h:Qf hpos x (Qe hpos z)=Qg hpos):x=z:=by
 have h':Qf hpos (Qe hpos z) x=Qg hpos:=by rw[Kh];exact h
 have:=Z4 (Kb hpos) (Qe hpos z) x h';rw[this];exact Kp (Kb hpos) z
theorem Ll {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (d e:Nat) (V:1<=d) (O:bK d e) (t:Qo r ds) (A:Qa hpos d t=Qg hpos) (H:Qa hpos e t=Qg hpos):t=Qg hpos:=by
 apply Kc
 . intro i;have:=congrArg (λ p:Qo r ds=>p.1 i) A
   simp only[Qa,Qg] at this;rcases Int.mul_eq_zero.1 this with h|h
   . omega
   . exact h
 . intro j;have a1:=congrArg (λ p:Qo r ds=>(p.2 j).val) A
   have a2:=congrArg (λ p:Qo r ds=>(p.2 j).val) H
   simp only[Qa,Qg] at a1 a2;have b1:=bL a1;have b2:=bL a2;have b3:=Nat.dvd_gcd b1 b2
   rw[Nat.gcd_mul_right,O,aW] at b3;exact Nat.eq_zero_of_dvd_of_lt b3 (t.2 j).isLt
theorem Lf {r:Nat} {ds:List Nat} {hpos:∀ j:Fin ds.length,0<ds.get j} (C:Qn r hpos) (n:Nat) (x:Qo r ds) (I:C.mem x):C.mem (Qa hpos n x):=by
 induction n with
 | zero=>rw[K0];exact C.zero_mem
 | succ n ih=>rw[Kz];exact C.add_mem ih I
theorem Kk {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (n:Nat) (a b:Qo r ds):Qa hpos n (Qf hpos a b)=Qf hpos (Qa hpos n a) (Qa hpos n b):=by
 rw[Z8,Z8,Z8];exact Lc (Kb hpos) n a b
theorem Kl {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (n:Nat) (a:Qo r ds):Qa hpos n (Qe hpos a)=Qe hpos (Qa hpos n a):=by
 rw[Z8,Z8];exact Md (Kb hpos) n a
theorem K2 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (n:Nat):Qa hpos n (Qg hpos:Qo r ds)=Qg hpos:=by
 rw[Z8];exact Lj (Kb hpos) n
theorem Kj {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a:Qo r ds):Qf hpos a (Qe hpos a)=Qg hpos:=by
 rw[Kh];exact Kr hpos a
theorem Le {G:Qz} (M:Qw G) (a b:G.Carrier->M.ab.Carrier) (h:Qh M a b):∀ n,Qh M (Qs M n a) (Qs M n b):=by
 intro n
 induction n with
 | zero=>exact Kq M _
 | succ n ih=>exact Kw M _ _ _ _ ih h
theorem Lt (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat) (ho:2<=ell) (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π) (Bb:Qn r hpos) (hi:∀ x,Qu hpos ell x->Bb.mem x->x=Qg hpos):∀ (c b d:Nat),aA d ell=1->(∀ x,Qb hpos (ell^b*d) x->Bb.mem x)->(∀ N f,Qj (K.torsMod N) f->Qc (K.torsMod N) (Qs (K.torsMod N) (ell^c) f))->∀ m x,Qi K (m+b+c) x->Bb.mem x->Qb hpos (ell^m) x:=by
 intro c b d V haf hL m x I hC;obtain ⟨cc,hcc,W,hH⟩:=I;obtain ⟨cQ,hG,rfl⟩:=((Km Gk Gl π (K.torsMod (m+b+c))).2 cc hcc).1 W
 have h7:Qc (Qd π (K.torsMod (m+b+c)))
     (Qs (Qd π (K.torsMod (m+b+c))) (ell^c) (Qk π _ cQ)):=by
   obtain ⟨m0,h8⟩:=hL (m+b+c) cQ hG;exact ⟨m0,λ g=>h8 (π.toFun g)⟩
 have T:=Z2 _ _ _ _ (K1 K (m+b+c) x (ell^c))
   (Z2 _ _ _ _ (Le _ _ _ hH (ell^c)) (Z6 _ _ h7))
 have ⟨y,R⟩:=(K.kummer_ker (m+b+c) _).1 T
 have F:Qa hpos (ell^c) (Qa hpos (ell^(m+b)) y)=Qa hpos (ell^(m+b+c)) y:=by rw[Z1,<- aG,aV c]
 have hI:Qa hpos (ell^c) (Qf hpos x (Qe hpos (Qa hpos (ell^(m+b)) y)))=Qg hpos:=by rw[Kk,Kl,F,R,Kj]
 have h9:Qa hpos d (Qa hpos (ell^(m+b)) y)
     = Qa hpos (ell^b*d) (Qa hpos (ell^m) y):=by
   rw[Z1,Z1,aG];congr 1;rw[aB (ell^m) (ell^b),aB d,aC,aC,aB d]
 have hN:Bb.mem (Qa hpos d (Qf hpos x (Qe hpos (Qa hpos (ell^(m+b)) y)))):=by rw[Kk,Kl,h9];exact Bb.add_mem (Lf Bb d x hC) (Bb.neg_mem (haf _ ⟨_,rfl⟩))
 have hO:Qu hpos ell (Qa hpos d (Qf hpos x (Qe hpos (Qa hpos (ell^(m+b)) y)))):=by refine ⟨c,?_⟩;rw[Z1,aB,<- Z1,hI,K2]
 have hR:=hi _ hO hN
 have hd1:1<=d:=by
  rcases aH d with E|E
  . rw[E,bM] at V;omega
  . exact E
 have ht0:=Ll hpos d (ell^c) hd1 (Nat.Coprime.pow_right c V) _ hR hI;have hxz:=Lk hpos _ _ ht0;refine ⟨Qa hpos (ell^b) y,?_⟩
 rw[hxz,Z1,<- aG]
theorem Mb (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (Bc:Qn r hpos->Prop) (Bg:∀ C,Bc C->Qm hpos C) (U:Qn r hpos) (h:∃ C,Bc C ∧ ∀ x,C.mem x->U.mem x):Qm hpos U:=by
 obtain ⟨C,hC,hCU⟩:=h;obtain ⟨m,J,hmC⟩:=Bg C hC;exact ⟨m,J,λ x I=>hCU x (hmC x I)⟩
theorem Lr (a b:Nat):∃ s t:Int,s*a+t*b=(aA a b:Int):=by
 induction a,b using Nat.gcd.induction with
 | H0 n=>exact ⟨0,1,by rw[bM];simp⟩
 | H1 m n J ih=>
   obtain ⟨s,t,h⟩:=ih;rw[<- Nat.gcd_rec] at h;have hmd:=aX n m;refine ⟨t-s*((n/m:Nat):Int),s,?_⟩;rw[<- h]
   have:((n%m:Nat):Int)=(n:Int)-(m:Int)*((n/m:Nat):Int):=by
    have:=congrArg (λ k:Nat=>(k:Int)) hmd
    simp only[aR,aD] at this;omega
   rw[this]
   grind
theorem Ls {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (a b:Nat) (hw:aA a b=1) (x y z:Qo r ds) (R:x=Qa hpos a y) (F:x=Qa hpos b z):Qb hpos (a*b) x:=by
 obtain ⟨s,t,hst⟩:=Lr a b;rw[hw] at hst;have haa:s*a+t*b=1:=by rw[hst];rfl
 have hD:∀ j,(0:Int)<(ds.get j:Int):=λ j=>by have:=hpos j;omega
 refine ⟨(λ i=>s*z.1 i+t*y.1 i, λ j=>⟨((s*((z.2 j).val:Int)+t*((y.2 j).val:Int))%(ds.get j:Int)).toNat,?_⟩),?_⟩
 . have A:=bN (s*((z.2 j).val:Int)+t*((y.2 j).val:Int)) (hD j)
   have E:=aL (s*((z.2 j).val:Int)+t*((y.2 j).val:Int)) (aO (hD j));omega
 . apply Kc
   . intro i;have e1:=congrArg (λ p:Qo r ds=>p.1 i) R
     have e2:=congrArg (λ p:Qo r ds=>p.1 i) F
     simp only[Qa] at e1 e2 ⊢;rw[aD];have:x.1 i=(s*a+t*b)*x.1 i:=by rw[haa,bO]
     rw[this]
     grind
   . intro j;have e1:=congrArg (λ p:Qo r ds=>(p.2 j).val) R
     have e2:=congrArg (λ p:Qo r ds=>(p.2 j).val) F
     simp only[Qa] at e1 e2 ⊢
     generalize hX:(x.2 j).val=X at e1 e2 ⊢
     generalize hY:(y.2 j).val=Y at e1 e2 ⊢
     generalize hZ:(z.2 j).val=Z at e1 e2 ⊢
     generalize hDD:ds.get j=D at e1 e2 hD ⊢
     have hDp:(0:Int)<(D:Int):=by rw[<- hDD];exact hD j
     have hao:X<D:=by rw[<- hX,<- hDD];exact (x.2 j).isLt
     have q1:=aX (a*Y) D;have q2:=aX (b*Z) D;rw[<- e1] at q1;rw[<- e2] at q2
     have E:=aL (s*(Z:Int)+t*(Y:Int)) (aO hDp);apply Int.ofNat.inj
     rw[aN,aN,Int.natCast_emod,aD, aY E,aD]
     rw[bP,Int.emod_emod_of_dvd _ (Int.dvd_refl _),<- bP];have cq1:=congrArg (λ k:Nat=>(k:Int)) q1
     have cq2:=congrArg (λ k:Nat=>(k:Int)) q2
     simp only[aR,aD] at cq1 cq2
     have Bf:(a:Int)*(b:Int)*(s*(Z:Int)+t*(Y:Int))
         = (X:Int)+(D:Int)*(s*(a:Int)*((b*Z/D:Nat):Int)+t*(b:Int)*((a*Y/D:Nat):Int)):=by
       have hb:(b:Int)*(Z:Int)=(X:Int)+(D:Int)*((b*Z/D:Nat):Int):=by omega
       have T:(a:Int)*(Y:Int)=(X:Int)+(D:Int)*((a*Y/D:Nat):Int):=by omega
       have:(X:Int)=(s*a+t*b)*X:=by rw[haa,bO]
       grind
     rw[Bf,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
theorem Mk:∀ n,2<=n->∃ p,Qy p∧p∣n:=by
 intro n
 induction n using aP with
 | ind n ih=>
   intro H;by_cases w:Qy n
   . exact ⟨n,w,Nat.dvd_refl n⟩
   . have hex:∃ a b,n=a*b∧a≠1∧b≠1:=by
       apply aE;intro hB;apply w;refine ⟨H,λ a b hw=> ?_⟩
       apply aE;intro hor;apply hB;exact ⟨a,b,hw,λ h=>hor (Or.inl h),λ h=>hor (Or.inr h)⟩
     obtain ⟨a,b,hw,T,hb⟩:=hex;have ha0:a≠0:=by intro h;rw[h,Nat.zero_mul] at hw;omega
     have hb0:b≠0:=by intro h;rw[h,aI] at hw;omega
     have hJ:a<n:=by
      have:a*2<=a*b:=aQ a (by omega)
      omega
     have ⟨p,hpp,hpa⟩:=ih a hJ (by omega)
     exact ⟨p,hpp,Nat.dvd_trans hpa ⟨b,hw⟩⟩
theorem Lq (p:Nat) (w:2<=p):∀ m,1<=m->∃ k q,m=p^k*q∧¬ p∣q:=by
 intro m
 induction m using aP with
 | ind m ih=>
   intro J;by_cases V:p∣m
   . obtain ⟨m',rfl⟩:=V
     have hK:1<=m':=by
      rcases aH m' with h|h
      . rw[h,aI] at J;omega
      . exact h
     have hJ:m'<p*m':=by have:m'*2<=m'*p:=aQ m' w;rw[aB p];omega
     obtain ⟨k,q,hE,hq⟩:=ih m' hJ hK;refine ⟨k+1,q,?_,hq⟩
     rw[hE,aT,aC,aB p,<- aC,aC,aB q p, <- aC]
   . exact ⟨0,m,by simp,V⟩
theorem Mh (p q k:Nat) (w:Qy p) (hq:¬ p∣q):bK (p^k) q:=by
 apply Nat.Coprime.pow_left;have hg:p=aA p q*(p/aA p q):=(Nat.mul_div_cancel' (bQ p q)).symm;rcases w.2 _ _ hg with h|h
 . exact h
 . exfalso;apply hq;have:aA p q=p:=by have:=hg;rw[h,Nat.mul_one] at this;exact this.symm
   rw[<- this];exact bR p q
theorem L9:Qy 2:=by
 refine ⟨Nat.le_refl 2,λ a b hw=> ?_⟩
 have T:a∣2:=⟨b,hw⟩;have hle:=Nat.le_of_dvd (by decide) T
 match a,hle with
 | 0,_=>omega
 | 1,_=>left;rfl
 | 2,_=>right;omega
theorem K3 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (x:Qo r ds):Qb hpos 1 x:=by
 refine ⟨x,?_⟩;apply Kc
 . intro i;show x.1 i=((1:Nat):Int)*x.1 i;simp
 . intro j;show (x.2 j).val=(1*(x.2 j).val)%ds.get j;rw[aW,bG (x.2 j).isLt]
theorem Lz (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (Bc:Qn r hpos->Prop) (Be:∀ C₁ C₂,Bc C₁->Bc C₂->∃ C₃,Bc C₃ ∧ ∀ x,C₃.mem x->C₁.mem x∧C₂.mem x) (hU:∀ (ell e:Nat),Qy ell->∃ C,Bc C ∧ ∀ x,C.mem x->Qb hpos (ell^e) x):∀ m,1<=m->∃ C,Bc C ∧ ∀ x,C.mem x->Qb hpos m x:=by
 intro m
 induction m using aP with
 | ind m ih=>
   intro J;by_cases A:m=1
   . subst A;obtain ⟨C,hC,_⟩:=hU 2 0 L9;exact ⟨C,hC,λ x _=>K3 hpos x⟩
   . have ⟨p,w,hpm⟩:=Mk m (by omega)
     have ⟨k,q,hE,hq⟩:=Lq p w.1 m J
     have hq1:1<=q:=by
      rcases aH q with h|h
      . rw[h,aI] at hE;omega
      . exact h
     have hk:1<=k:=by
      rcases aH k with h|h
      . rw[h,bS,aW] at hE;rw[hE] at hpm;exact absurd hpm hq
      . exact h
     have hpk:2<=p^k:=by
      have:p^1<=p^k:=Nat.pow_le_pow_right (by have:=w.1;omega) hk
      have:=w.1;rw[Nat.pow_one] at *;omega
     have hag:q < m:=by have:q*2<=q*p^k:=aQ q hpk;rw[hE,aB (p^k)];omega
     obtain ⟨C1,hC1,h1'⟩:=ih q hag hq1;obtain ⟨C2,hC2,h2'⟩:=hU p k w;obtain ⟨C3,hC3,L⟩:=Be C1 C2 hC1 hC2;refine ⟨C3,hC3,λ x I=> ?_⟩
     obtain ⟨y,R⟩:=h2' x (L x I).2;obtain ⟨z,F⟩:=h1' x (L x I).1;rw[hE];exact Ls hpos (p^k) q (Mh p q k w hq) x y z R F
theorem Lp:∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (Bc:Qn r hpos->Prop), (∀ C,Bc C->Qm hpos C)->(∀ C₁ C₂,Bc C₁->Bc C₂->∃ C₃,Bc C₃ ∧ ∀ x,C₃.mem x->C₁.mem x∧C₂.mem x)->(∀ (ell e:Nat),Qy ell->∃ C,Bc C ∧ ∀ x,C.mem x->Qb hpos (ell^e) x)->∀ U:Qn r hpos, Qm hpos U ↔ ∃ C,Bc C ∧ ∀ x,C.mem x->U.mem x:=by
 intro r ds hpos Bc Bg Be hU U;constructor
 . rintro ⟨m,J,hmU⟩;obtain ⟨C,hC,hCm⟩:=Lz r ds hpos Bc Be hU m J;exact ⟨C,hC,λ x I=>hmU x (hCm x I)⟩
 . exact Mb r ds hpos Bc Bg U
theorem K5 {G:Qz} {M N:Qw G} (φ:Wb M N) (x:M.ab.Carrier):φ.toFun (M.ab.neg x)=N.ab.neg (φ.toFun x):=by
 apply Z4;rw[<- φ.map_add,Z5];have h:=φ.map_add M.ab.zero M.ab.zero;rw[M.ab.zero_add] at h
 have H:N.ab.add (φ.toFun M.ab.zero) N.ab.zero=N.ab.add (φ.toFun M.ab.zero) (φ.toFun M.ab.zero):=by rw[Z3];exact h
 exact (Kf _ _ _ _ H).symm
theorem K9 {G:Qz} {M N:Qw G} (φ:Wb M N) (a b:G.Carrier->M.ab.Carrier) (h:Qh M a b):Qh N (λ g=>φ.toFun (a g)) (λ g=>φ.toFun (b g)):=by
 obtain ⟨m,J⟩:=h;refine ⟨φ.toFun m,λ g=> ?_⟩
 have:=congrArg φ.toFun (J g);unfold Qv Wa at *
 rw[φ.map_add,φ.map_add,K5,K5,φ.map_act] at this;exact this
theorem Li {G:Qz} {M N:Qw G} (φ:Wb M N) (a:G.Carrier->M.ab.Carrier) (h:Qj M a):Qj N (λ g=>φ.toFun (a g)):=by
 intro g g';show φ.toFun (a (G.mul g g'))=_;rw[h,φ.map_add,φ.map_act]
theorem Mg {r:Nat} {ds:List Nat} {hpos:∀ j:Fin ds.length,0<ds.get j} {ell:Nat} {Gk Gl:Qz} {π:Qq Gk Gl} (K:Ql r hpos ell Gk Gl π) (N:Nat) (u v:Qo r ds) (h:Qb hpos (ell^N) (Qf hpos u (Qe hpos v))):Qh (Qd π (K.torsMod N)) (K.kummer N u) (K.kummer N v):=by
 have e:u=Qf hpos v (Qf hpos u (Qe hpos v)):=by rw[Kh hpos u,<- Kd,Kj,Z9]
 have A:=K.kummer_add N v (Qf hpos u (Qe hpos v));rw[<- e] at A;have H:=(K.kummer_ker N _).2 h
 have L:=Kw _ _ _ _ _ (Kq _ (K.kummer N v)) H;apply Z2 _ _ _ _ A (Z2 _ _ _ _ L (Mf _ _ _ ?_));funext g;unfold Qv;exact Z3 _ _
theorem Kx {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (k:Nat) (u v:Qo r ds) (hu:Qb hpos k u) (W:Qb hpos k v):Qb hpos k (Qf hpos u v):=by
 obtain ⟨a,rfl⟩:=hu;obtain ⟨b,rfl⟩:=W;exact ⟨Qf hpos a b,(Kk hpos k a b).symm⟩
theorem Lb {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (k:Nat) (u:Qo r ds) (hu:Qb hpos k u):Qb hpos k (Qe hpos u):=by
 obtain ⟨a,rfl⟩:=hu;exact ⟨Qe hpos a,(Kl hpos k a).symm⟩
theorem Ky {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell N K:Nat) (h:N<=K) (u:Qo r ds) (hu:Qb hpos (ell^K) u):Qb hpos (ell^N) u:=by
 obtain ⟨a,rfl⟩:=hu;refine ⟨Qa hpos (ell^(K-N)) a,?_⟩;rw[Z1,<- aG,bT h]
theorem L5 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat) (seq:Nat->Qo r ds) (hs:Qp hpos ell seq) (N:Nat):∀ k,Qb hpos (ell^N) (Qf hpos (seq (N+k)) (Qe hpos (seq N))):=by
 intro k
 induction k with
 | zero=>rw[Nat.add_zero,Kj];exact ⟨Qg hpos,(K2 hpos _).symm⟩
 | succ k ih=>
   have e:Qf hpos (seq (N+(k+1))) (Qe hpos (seq N))
       = Qf hpos (Qf hpos (seq (N+k+1)) (Qe hpos (seq (N+k)))) (Qf hpos (seq (N+k)) (Qe hpos (seq N))):=by
     rw[Kd,<- Kd hpos (Qe hpos _),Kr,Z9];rfl
   rw[e];exact Kx hpos _ _ _ (Ky hpos ell N (N+k) (by omega) _ (hs (N+k))) ih
theorem L6 (ell:Nat):∀ m,1<=m->∃ g d a,m=g*d∧g∣ell^a∧aA d ell=1:=by
 intro m
 induction m using aP with
 | ind m ih=>
   intro J;by_cases A:aA m ell=1
   . exact ⟨1,m,0,by simp,Nat.one_dvd _,A⟩
   . have hg:=bQ m ell;have ⟨m',hK⟩:=hg;have hac:2<=aA m ell:=by have:0<aA m ell:=Nat.gcd_pos_of_pos_left _ J;omega
     have hah:1<=m':=by
      rcases aH m' with h|h
      . rw[h,aI] at hK;omega
      . exact h
     have hJ:m' < m:=by have:m'*2<=m'*aA m ell:=aQ m' hac;rw[hK,aB (aA m ell)];omega
     obtain ⟨g,d,a,hV,hga,V⟩:=ih m' hJ hah;refine ⟨aA m ell*g,d,a+1,?_,?_,V⟩
     . rw[aC,<- hV];exact hK
     . rw[aT,aB (ell^a)];exact Nat.mul_dvd_mul (bR m ell) hga
def Kt {G Q:Qz} (π:Qq G Q) {M N:Qw Q} (φ:Wb M N):Wb (Qd π M) (Qd π N) where
 toFun:=φ.toFun
 map_add:=φ.map_add
 map_act:=λ g x=>φ.map_act (π.toFun g) x
theorem Lh {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j):Qe hpos (Qg hpos:Qo r ds)=Qg hpos:=Ld (Kb hpos)
theorem Lg {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (x:Qo r ds):Qf hpos x (Qg hpos)=x:=Z3 (Kb hpos) x
theorem Ma {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (u v:Qo r ds):Qf hpos u (Qe hpos (Qf hpos u (Qe hpos v)))=v:=by
 have A:Qe hpos (Qf hpos u (Qe hpos v))=Qf hpos (Qe hpos u) v:=by
  have L:=Z7 (Kb hpos) u (Qe hpos v);have H:Qe hpos (Qe hpos v)=v:=Kp (Kb hpos) v;exact L.trans (congrArg (Qf hpos (Qe hpos u)) H)
 rw[A,<- Kd,Kj,Z9]
theorem K7 (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat) (_hell:2<=ell) (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π) (Bb:Qn r hpos) (hA:Qm hpos Bb) (hi:∀ x,Qu hpos ell x->Bb.mem x->x=Qg hpos) (hF:Qr K):∀ seq,Qp hpos ell seq->(∀ N,Qi K N (seq N)∧Bb.mem (seq N))->We hpos ell seq (λ _=>Qg hpos):=by
 intro seq hs O
 have hQ:∀ N,∃ cQ,Qj (K.torsMod N) cQ ∧
     Qh (Qd π (K.torsMod N)) (K.kummer N (seq N)) (Qk π _ cQ):=by
   intro N;obtain ⟨c,h7,W,hH⟩:=(O N).1;obtain ⟨cQ,hG,rfl⟩:=((Km Gk Gl π (K.torsMod N)).2 c h7).1 W;exact ⟨cQ,hG,hH⟩
 let f:=λ N=>aM (hQ N)
 have hf:∀ N,Qj (K.torsMod N) (f N) ∧
     Qh (Qd π (K.torsMod N)) (K.kummer N (seq N)) (Qk π _ (f N)):=
   λ N=>aJ (hQ N)
 have compat:∀ N,Qh (K.torsMod N) (λ q=>(K.proj N).toFun (f (N+1) q)) (f N):=by
  intro N;apply (Km Gk Gl π (K.torsMod N)).1 _ _ (Li _ _ (hf (N+1)).1) (hf N).1;have s1:=K9 (Kt π (K.proj N)) _ _ (La _ _ _ (hf (N+1)).2)
  have s2:=K.kummer_compat N (seq (N+1));have s3:=Mg K N (seq (N+1)) (seq N) (hs N);exact Z2 _ _ _ _ s1 (Z2 _ _ _ _ s2 (Z2 _ _ _ _ s3 (hf N).2))
 have ⟨e,he⟩:=hF f (λ N=>(hf N).1) compat
 obtain ⟨m0,h8,hai⟩:=hA;obtain ⟨g,d,a,hV,hga,V⟩:=L6 ell m0 h8;have ⟨hh,haj⟩:=hga;intro N
 have hL:Qc (Qd π (K.torsMod (N+a+e)))
     (Qs (Qd π (K.torsMod (N+a+e))) (ell^e) (Qk π _ (f (N+a+e)))):=by
   obtain ⟨m1,hm1⟩:=he (N+a+e);exact ⟨m1,λ g'=>hm1 (π.toFun g')⟩
 have T:=Z2 _ _ _ _ (K1 K (N+a+e) (seq (N+a+e)) (ell^e))
   (Z2 _ _ _ _ (Le _ _ _ (hf (N+a+e)).2 (ell^e)) (Z6 _ _ hL))
 have ⟨y,R⟩:=(K.kummer_ker (N+a+e) _).1 T
 have F:Qa hpos (ell^e) (Qa hpos (ell^(N+a)) y)=Qa hpos (ell^(N+a+e)) y:=by rw[Z1,<- aG,aV e]
 have hI:Qa hpos (ell^e)
     (Qf hpos (seq (N+a+e)) (Qe hpos (Qa hpos (ell^(N+a)) y)))=Qg hpos:=by
   rw[Kk,Kl,F,R,Kj]
 have h9:Qa hpos d (Qa hpos (ell^(N+a)) y)
     = Qa hpos m0 (Qa hpos (hh*ell^N) y):=by
   rw[Z1,Z1,hV,aG,haj];congr 1
   grind
 have hN:Bb.mem (Qa hpos d
     (Qf hpos (seq (N+a+e)) (Qe hpos (Qa hpos (ell^(N+a)) y)))):=by
   rw[Kk,Kl,h9];exact Bb.add_mem (Lf Bb d _ (O _).2) (Bb.neg_mem (hai _ ⟨_,rfl⟩))
 have hO:Qu hpos ell (Qa hpos d
     (Qf hpos (seq (N+a+e)) (Qe hpos (Qa hpos (ell^(N+a)) y)))):=by
   refine ⟨e,?_⟩;rw[Z1,aB,<- Z1,hI,K2]
 have hR:=hi _ hO hN
 have hd1:1<=d:=by
  rcases aH d with E|E
  . rw[E,aI] at hV;omega
  . exact E
 have ht0:=Ll hpos d (ell^e) hd1 (Nat.Coprime.pow_right e V) _ hR hI;have hxz:=Lk hpos _ _ ht0
 have hM:Qb hpos (ell^N) (seq (N+a+e)):=by rw[hxz];exact Ky hpos ell N (N+a) (by omega) _ ⟨y,rfl⟩
 have hW:=L5 hpos ell seq hs N (a+e);rw[<- bF] at hW;have:=Kx hpos _ _ _ hM (Lb hpos _ _ hW);rw[Ma] at this
 show Qb hpos (ell^N) (Qf hpos (seq N) (Qe hpos (Qg hpos)));rw[Lh,Lg];exact this
theorem L7 {G:Qz} {M N:Qw G} (φ:Wb M N):φ.toFun M.ab.zero=N.ab.zero:=by
 have h:=φ.map_add M.ab.zero M.ab.zero;rw[M.ab.zero_add] at h
 have H:N.ab.add (φ.toFun M.ab.zero) N.ab.zero=N.ab.add (φ.toFun M.ab.zero) (φ.toFun M.ab.zero):=by rw[Z3];exact h
 exact (Kf _ _ _ _ H).symm
theorem L3 {r:Nat} {ds:List Nat} {hpos:∀ j:Fin ds.length,0<ds.get j} {ell:Nat} {Gk Gl:Qz} {π:Qq Gk Gl} (K:Ql r hpos ell Gk Gl π) (N:Nat) (x:Qo r ds) (h:Qi K (N+1) x):Qi K N x:=by
 obtain ⟨c,O,W,hH⟩:=h;refine ⟨λ g=>(K.proj N).toFun (c g),Li (Kt π (K.proj N)) c O,?_,?_⟩
 . intro h hh;show (K.proj N).toFun (c h)=_;rw[W h hh];exact L7 (K.proj N)
 . exact Z2 _ _ _ _ (La _ _ _ (K.kummer_compat N x)) (K9 (Kt π (K.proj N)) _ _ hH)
theorem L2 {r:Nat} {ds:List Nat} {hpos:∀ j:Fin ds.length,0<ds.get j} {ell:Nat} {Gk Gl:Qz} {π:Qq Gk Gl} (K:Ql r hpos ell Gk Gl π) (N:Nat) (x:Qo r ds):∀ d,Qi K (N+d) x->Qi K N x:=by
 intro d
 induction d with
 | zero=>exact id
 | succ d ih=>intro h;exact ih (L3 K (N+d) x h)
def Ka {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell k:Nat) (x y:Qo r ds):Prop:=
 Qb hpos (ell^k) (Qf hpos x (Qe hpos y))
theorem L1 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell k:Nat) (x y:Qo r ds) (h:Ka hpos ell k x y):Ka hpos ell k y x:=by
 have:=Lb hpos _ _ h;unfold Ka
 have e:Qe hpos (Qf hpos x (Qe hpos y))=Qf hpos y (Qe hpos x):=by
  have L:=Z7 (Kb hpos) x (Qe hpos y);have H:Qe hpos (Qe hpos y)=y:=Kp (Kb hpos) y;rw[Kh hpos y (Qe hpos x)]
  exact L.trans (congrArg (Qf hpos (Qe hpos x)) H)
 rw[<- e];exact this
theorem K8 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell k:Nat) (x y z:Qo r ds) (A:Ka hpos ell k x y) (H:Ka hpos ell k y z):Ka hpos ell k x z:=by
 have:=Kx hpos _ _ _ A H;unfold Ka
 have e:Qf hpos (Qf hpos x (Qe hpos y)) (Qf hpos y (Qe hpos z))=Qf hpos x (Qe hpos z):=by rw[Kd,<- Kd hpos (Qe hpos y),Kr,Z9]
 rw[<- e];exact this
theorem L0 {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell k:Nat) (x y:Qo r ds) (h:Ka hpos ell (k+1) x y):Ka hpos ell k x y:=
 Ky hpos ell k (k+1) (by omega) _ h
def Ke (B:Nat):(n:Nat)->List (Fin n->Nat)
 | 0=>[λ _=>0]
 | n+1=>(Ke B n).flatMap (λ f=>(List.range B).map (λ v=>λ i:Fin (n+1)=>if h:i.1<n then f ⟨i.1,h⟩ else v))
theorem K6 (B:Nat):∀ (n:Nat) (g:Fin n->Nat),(∀ i,g i<B)->g∈Ke B n:=by
 intro n
 induction n with
 | zero=>
   intro g _;have:g=λ _=>0:=funext λ i=>absurd i.isLt (bU _)
   rw[this];simp[Ke]
 | succ n ih=>
   intro g hg;simp only[Ke,bV,bW,List.mem_range]
   refine ⟨λ i:Fin n=>g ⟨i.1,by omega⟩,ih _ (λ i=>hg _),g ⟨n,by omega⟩,hg _,?_⟩
   funext i;by_cases h:i.1<n
   . rw[dif_pos h]
   . rw[dif_neg h];congr 1;apply aK;simp;omega
def Ki:List Nat->Nat
 | []=>0
 | a::l=>aF a (Ki l)
theorem Mi:∀ (l:List Nat) (j:Fin l.length),l.get j<=Ki l:=by
 intro l
 induction l with
 | nil=>intro j;exact absurd j.isLt (bU _)
 | cons a l ih=>
   intro j
   match j with
   | ⟨0,_⟩=>show a<=aF a (Ki l);exact aZ _ _
   | ⟨j+1,hj⟩=>show l.get ⟨j,_⟩<=aF a (Ki l);exact Nat.le_trans (ih ⟨j,by simp at hj;omega⟩) (bA _ _)
def Kg {r:Nat} {ds:List Nat} (M:Nat) (x:Qo r ds):(Fin r->Nat) × (Fin ds.length->Nat):=
 (λ i=>(x.1 i%(M:Int)).toNat,λ j=>(x.2 j).val)
def Ku (r:Nat) (ds:List Nat) (M:Nat):List ((Fin r->Nat) × (Fin ds.length->Nat)):=
 (Ke M r).flatMap (λ g=>(Ke (Ki ds) ds.length).map (λ h=>(g,h)))
theorem Ly {r:Nat} {ds:List Nat} (M:Nat) (hM:0<M) (x:Qo r ds):Kg M x∈Ku r ds M:=by
 simp only[Ku,bV,bW];refine ⟨_,K6 M r _ (λ i=> ?_),_,K6 _ _ _ (λ j=> ?_),rfl⟩
 . have A:=bN (x.1 i) (show (0:Int)<M by omega)
   have E:=aL (x.1 i) (show (M:Int)≠0 by omega)
   omega
 . exact Nat.lt_of_lt_of_le (x.2 j).isLt (Mi ds j)
theorem Lx {r:Nat} {ds:List Nat} (hpos:∀ j:Fin ds.length,0<ds.get j) (ell k:Nat) (ho:1<=ell) (x y:Qo r ds) (h:Kg (ell^k) x=Kg (ell^k) y):Ka hpos ell k x y:=by
 have hM:(0:Int)<((ell^k:Nat):Int):=by have:=aU (n:=k) (show 0<ell by omega);omega
 have A:∀ i,x.1 i%((ell^k:Nat):Int)=y.1 i%((ell^k:Nat):Int):=by
  intro i;have:=congrFun (congrArg Prod.fst h) i;simp only[Kg] at this;have a0:=aL (x.1 i) (aO hM)
  have b0:=aL (y.1 i) (aO hM);rw[<- aY a0,<- aY b0,this]
 have H:∀ j,(x.2 j).val=(y.2 j).val:=λ j=>congrFun (congrArg Prod.snd h) j
 refine ⟨(λ i=>x.1 i/((ell^k:Nat):Int)-y.1 i/((ell^k:Nat):Int),λ j=>⟨0,hpos j⟩),?_⟩
 apply Kc
 . intro i;show x.1 i + -y.1 i=((ell^k:Nat):Int)*(x.1 i/((ell^k:Nat):Int)-y.1 i/((ell^k:Nat):Int))
   have ex:=bX (x.1 i) ((ell^k:Nat):Int);have ey:=bX (y.1 i) ((ell^k:Nat):Int);rw[A i] at ex
   rw[Int.mul_sub];omega
 . intro j;show ((x.2 j).val+(ds.get j-(y.2 j).val)%ds.get j)%ds.get j=(ell^k*0)%ds.get j
   rw[H j,aI,Nat.zero_mod,bE,bT (bH (y.2 j).isLt), bI]
theorem Lu {α β:Type} (S:Nat->α->Prop) (hS:∀ N N' x,N<=N'->S N' x->S N x) (Bf:α->β):∀ (Ks:List β),(∀ N,∃ x,S N x∧Bf x∈Ks)->∃ κ,κ∈Ks ∧ ∀ N,∃ x,S N x∧Bf x=κ:=by
 intro Ks
 induction Ks with
 | nil=>intro h;obtain ⟨x,_,I⟩:=h 0;simp at I
 | cons κ Ks ih=>
   intro h;by_cases hk:∀ N,∃ x,S N x∧Bf x=κ
   . exact ⟨κ,by simp,hk⟩
   . have hN0:∃ N0,∀ x,S N0 x->Bf x≠κ:=by
       apply aE;intro hB;apply hk;intro N
       apply aE;intro I;apply hB;refine ⟨N,λ x hS' hkx=>I ⟨x,hS',hkx⟩⟩
     obtain ⟨N0,hN0⟩:=hN0
     have ⟨κ',hκ',hT⟩:=ih (λ N=>by
      obtain ⟨x,I,h6⟩:=h (aF N N0);refine ⟨x,hS N _ x (aZ _ _) I,?_⟩
      have hB:=hN0 x (hS N0 _ x (bA _ _) I);simp only[List.mem_cons] at h6;rcases h6 with e|e
      . exact absurd e hB
      . exact e)
     exact ⟨κ',by simp[hκ'],hT⟩
theorem L8 (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat) (ho:2<=ell) (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π) (Bb:Qn r hpos) (hA:Qm hpos Bb) (hi:∀ x,Qu hpos ell x->Bb.mem x->x=Qg hpos) (hF:Qr K):∀ m:Nat,∃ N:Nat,m<=N ∧ ∀ x,Qi K N x->Bb.mem x->Qb hpos (ell^m) x:=by
 intro m;apply aE;intro hak;let S:Nat->Qo r ds->Prop:=λ N x=>Qi K N x∧Bb.mem x∧¬ Qb hpos (ell^m) x
 have hS:∀ N N' x,N<=N'->S N' x->S N x:=by
  intro N N' x hap I;obtain ⟨d,rfl⟩:∃ d,N'=N+d:=⟨N'-N,by omega⟩
  exact ⟨L2 K N x d I.1,I.2.1,I.2.2⟩
 have hT:∀ N,∃ x,S N x:=by
  intro N
  have hal:¬ ∀ x,Qi K (aF N m) x->Bb.mem x->Qb hpos (ell^m) x:=
    λ h=>hak ⟨aF N m,bA _ _,h⟩
  have hex:∃ x,S (aF N m) x:=by apply aE;intro I;apply hal;intro x A H;apply aE;intro L;exact I ⟨x,A,H,L⟩
  obtain ⟨x,I⟩:=hex;exact ⟨x,hS N _ x (aZ _ _) I⟩
 let P:Nat->Qo r ds->Prop:=λ k c=>∀ N,∃ x,S N x∧Ka hpos ell k x c
 have base:P 0 (Qg hpos):=by intro N;obtain ⟨x,I⟩:=hT N;refine ⟨x,I,?_⟩;unfold Ka;rw[bS];exact K3 hpos _
 have step:∀ k c,P k c->∃ c',P (k+1) c'∧Ka hpos ell k c' c:=by
  intro k c hP;have had:0<ell^(k+1):=aU (by omega)
  have ⟨κ,_,hκ⟩:=Lu (λ N x=>S N x∧Ka hpos ell k x c)
    (λ N N' x h I=>⟨hS N N' x h I.1,I.2⟩) (Kg (ell^(k+1)))
    (Ku r ds (ell^(k+1)))
    (λ N=>by
     have ⟨x,I,he⟩:=hP N
     exact ⟨x,⟨I,he⟩,Ly _ had x⟩)
  obtain ⟨x0,⟨_,ham⟩,hx0k⟩:=hκ 0;refine ⟨x0,λ N=> ?_,ham⟩
  obtain ⟨x,⟨hxS,_⟩,h6⟩:=hκ N;exact ⟨x,hxS,Lx hpos ell (k+1) (by omega) x x0 (h6.trans hx0k.symm)⟩
 let tw:(k:Nat)->{c:Qo r ds // P k c}:=λ k=>
   Nat.rec (motive:=λ k=> {c:Qo r ds // P k c}) ⟨Qg hpos,base⟩ (λ k ih=>⟨aM (step k ih.1 ih.2),(aJ (step k ih.1 ih.2)).1⟩) k
 have htw:∀ k,Ka hpos ell k (tw (k+1)).1 (tw k).1:=
   λ k=>(aJ (step k (tw k).1 (tw k).2)).2
 let seq:Nat->Qo r ds:=λ k=>aM ((tw k).2 k)
 have hr:∀ k,S k (seq k)∧Ka hpos ell k (seq k) (tw k).1:=
   λ k=>aJ ((tw k).2 k)
 have hae:Qp hpos ell seq:=by
  intro k
  exact K8 hpos ell k _ _ _ (L0 hpos ell k _ _ (hr (k+1)).2) (K8 hpos ell k _ _ _ (htw k) (L1 hpos ell k _ _ (hr k).2))
 have han:=K7 r ds hpos ell ho Gk Gl π K Bb hA hi hF seq hae
   (λ N=>⟨(hr N).1.1,(hr N).1.2.1⟩) m
 have:Qb hpos (ell^m) (seq m):=by
  have e:Qf hpos (seq m) (Qe hpos (Qg hpos))=seq m:=by rw[Lh,Lg]
  have:=han;simp only at this;rw[e] at this;exact this
 exact (hr m).1.2.2 this
theorem Lo:∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat),2<=ell->∀ (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π) (Bb:Qn r hpos), Qm hpos Bb->(∀ x,Qu hpos ell x->Bb.mem x->x=Qg hpos)->(Qr K->(∀ seq,Qp hpos ell seq->(∀ N,Qi K N (seq N)∧Bb.mem (seq N))->We hpos ell seq (λ _=>Qg hpos)) ∧ (∀ m:Nat,∃ N:Nat,m<=N ∧ ∀ x,Qi K N x->Bb.mem x->Qb hpos (ell^m) x)) ∧ (∀ (c b d:Nat),aA d ell=1->(∀ x,Qb hpos (ell^b*d) x->Bb.mem x)->(∀ N f,Qj (K.torsMod N) f->Qc (K.torsMod N) (Qs (K.torsMod N) (ell^c) f))->∀ m x,Qi K (m+b+c) x->Bb.mem x->Qb hpos (ell^m) x):=by
 intro r ds hpos ell ho Gk Gl π K Bb hA hi
 refine ⟨λ hF=>⟨K7 r ds hpos ell ho Gk Gl π K Bb hA hi hF, L8 r ds hpos ell ho Gk Gl π K Bb hA hi hF⟩,?_⟩
 exact Lt r ds hpos ell ho Gk Gl π K Bb hi
theorem mainProof:(∀ (G Q:Qz) (π:Qq G Q) (MQ:Qw Q), (∀ c₁ c₂,Qj MQ c₁->Qj MQ c₂->Qh (Qd π MQ) (Qk π MQ c₁) (Qk π MQ c₂)->Qh MQ c₁ c₂) ∧ (∀ c,Qj (Qd π MQ) c->(Wd π MQ c ↔ ∃ cQ,Qj MQ cQ∧c=Qk π MQ cQ))) ∧ (∀ (G:Qz) (M:Qw G) (z:G.Carrier) (Bd:Int), (∀ g,G.mul z g=G.mul g z)->(∀ x,M.act z x=Wc M.ab Bd x)->∀ c,Qj M c->Qc M (Wf M (Bd-1) c)) ∧ (∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat),2<=ell->∀ (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π), (∀ seq,Qp hpos ell seq->∃ e:Nat,∀ N,Qc (Qd π (K.torsMod N)) (Qs (Qd π (K.torsMod N)) (ell^e) (K.kummer N (seq N))))->r=0) ∧ (∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (ell:Nat),2<=ell->∀ (Gk Gl:Qz) (π:Qq Gk Gl) (K:Ql r hpos ell Gk Gl π) (Bb:Qn r hpos), Qm hpos Bb->(∀ x,Qu hpos ell x->Bb.mem x->x=Qg hpos)->(Qr K->(∀ seq,Qp hpos ell seq->(∀ N,Qi K N (seq N)∧Bb.mem (seq N))->We hpos ell seq (λ _=>Qg hpos)) ∧ (∀ m:Nat,∃ N:Nat,m<=N ∧ ∀ x,Qi K N x->Bb.mem x->Qb hpos (ell^m) x)) ∧ (∀ (c b d:Nat),aA d ell=1->(∀ x,Qb hpos (ell^b*d) x->Bb.mem x)->(∀ N f,Qj (K.torsMod N) f->Qc (K.torsMod N) (Qs (K.torsMod N) (ell^c) f))->∀ m x,Qi K (m+b+c) x->Bb.mem x->Qb hpos (ell^m) x)) ∧ (∀ (r:Nat) (ds:List Nat) (hpos:∀ j:Fin ds.length,0<ds.get j) (Bc:Qn r hpos->Prop), (∀ C,Bc C->Qm hpos C)->(∀ C₁ C₂,Bc C₁->Bc C₂->∃ C₃,Bc C₃ ∧ ∀ x,C₃.mem x->C₁.mem x∧C₂.mem x)->(∀ (ell e:Nat),Qy ell->∃ C,Bc C ∧ ∀ x,C.mem x->Qb hpos (ell^e) x)->∀ U:Qn r hpos, Qm hpos U ↔ ∃ C,Bc C ∧ ∀ x,C.mem x->U.mem x):=
 ⟨Km,Lm,Ln,Lo,Lp⟩
end OMA.S_mo_356334
theorem OMA.solution : type_of% @OMA.S_mo_356334.main := OMA.S_mo_356334.mainProof
