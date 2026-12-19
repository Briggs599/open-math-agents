import OMAStatements.S_mo_152982
open Int renaming pow_add → aD,pow_one → aF,mul_ne_zero → aG
open List renaming filter_cons_of_neg → aA,filter_cons_of_pos → aB,length_append → aC
open Nat renaming mul_one → aE
open OMA.S_mo_152982 renaming bindLin → Qa,LinComb → Qb,basis → Qc,scaleComb → Qd,braidedBracket → Qe,LinEq → Qf,compLin → Qg,tensorPair → Qh,LinMap → Qi,mulComb → Qj,binOnRight → Qk,coeffAt → Ql,binOnLeft → Qm,subLin → Qn,onLeft → Qo,LinMapEq → Qp,idLin → Qq,antisymDefect → Qr,onRight → Qs,jacobiDefect → Qt,IsSkewPrimitive → Qu,HopfAlg → Qv,IsGroupLike → Qw,zeroLin → Qx,subComb → Qy,BraidedAlg → Qz,psi1 → Wa

namespace OMA.mo_152982_proof
open OMA.S_mo_152982
def ev {I:Type} (φ:I->Int) (v:Qb I):Int :=
 v.foldr (λ p acc=>p.1*φ p.2+acc) 0
lemma Mf {I:Type} (φ:I->Int):ev φ ([]:Qb I)=0:=rfl
lemma K8 {I:Type} (φ:I->Int) (p:Int × I) (v:Qb I):ev φ (p::v)=p.1*φ p.2+ev φ v:=rfl
lemma Kf {I:Type} (φ:I->Int):∀ v w:Qb I,ev φ (v++w)=ev φ v+ev φ w
 | [],w=>by rw[List.nil_append,Mf];grind
 | p::v,w=>by rw[List.cons_append,K8,K8,Kf φ v w];grind
lemma Z4 {I:Type} (φ:I->Int) (c:Int):∀ v:Qb I, ev φ (Qd c v)=c*ev φ v
 | []=>by show (0:Int)=c*0;grind
 | p::v=>by show c*p.1*φ p.2+ev φ (Qd c v)=c*(p.1*φ p.2+ev φ v);rw[Z4 φ c v];grind
lemma Z7 {I:Type} (φ:I->Int) (i:I):ev φ (Qc i)=φ i:=by show 1*φ i+0=φ i;grind
lemma Z1 {I J:Type} (φ:J->Int) (f:Qi I J):∀ v:Qb I, ev φ (Qa v f)=ev (λ k=>ev φ (f k)) v
 | []=>rfl
 | p::v=>by
  show ev φ (Qd p.1 (f p.2)++Qa v f)=p.1*ev φ (f p.2)+ev (λ k=>ev φ (f k)) v
  rw[Kf,Z4,Z1 φ f v]
lemma Lj {I:Type} (a:Int) (φ ψ:I->Int):∀ v:Qb I, ev (λ j=>a*φ j+ψ j) v=a*ev φ v+ev ψ v
 | []=>by show (0:Int)=a*0+0;grind
 | p::v=>by
  show p.1*(a*φ p.2+ψ p.2)+ev (λ j=>a*φ j+ψ j) v=a*(p.1*φ p.2+ev φ v)+(p.1*ψ p.2+ev ψ v)
  rw[Lj a φ ψ v];grind
lemma Z2 {I:Type} (φ ψ:I->Int) (h:∀ j,φ j=ψ j) (v:Qb I):ev φ v=ev ψ v:=by
 have:φ=ψ:=funext h;rw[this]
lemma Kz {I:Type} [DecidableEq I] (i:I):∀ v:Qb I, Ql v i=ev (λ j=>if j=i then 1 else 0) v
 | []=>rfl
 | p::v=>by
  show (if p.2=i then p.1+Ql v i else Ql v i)=p.1*(if p.2=i then 1 else 0)+ev (λ j=>if j=i then 1 else 0) v
  rw[Kz i v]
  split<;>grind
lemma Mu {I:Type} [DecidableEq I] (φ:I->Int) (k:I):∀ u:Qb I, ev φ u=Ql u k*φ k+ev φ (u.filter (λ p => !decide (p.2=k)))
 | []=>by show (0:Int)=0*φ k+0;grind
 | p::u=>by
  rw[K8,Mu φ k u];show _=(if p.2=k then p.1+Ql u k else Ql u k)*φ k+_;by_cases h:p.2=k
  . rw[if_pos h,aA (by simp[h])]
    rw[h];grind
  . rw[if_neg h,aB (by simp[h]),K8];grind
lemma Lw {I:Type} [DecidableEq I] (k i:I):∀ u:Qb I, Ql (u.filter (λ p => !decide (p.2=k))) i=if i=k then 0 else Ql u i
 | []=>by show (0:Int)=if i=k then 0 else 0;split<;>rfl
 | p::u=>by
  by_cases h:p.2=k
  . rw[aA (by simp[h]),Lw k i u]
    show _=if i=k then 0 else (if p.2=i then p.1+Ql u i else Ql u i);by_cases N:i=k
    . rw[if_pos N,if_pos N]
    . rw[if_neg N,if_neg N,if_neg (λ (e:p.2=i)=>N (e ▸ h))]
  . rw[aB (by simp[h])]
    show (if p.2=i then p.1+Ql _ i else Ql _ i)=_;rw[Lw k i u];by_cases N:i=k
    . rw[if_pos N,if_pos N,if_neg (λ e=>h (e.trans N))]
    . rw[if_neg N,if_neg N];rfl
lemma M3 {I:Type} [DecidableEq I] (φ:I->Int):∀ (n:Nat) (u:Qb I),u.length<=n->(∀ i,Ql u i=0)->ev φ u=0
 | 0,u,hl,_=>by
  have:u=[]:=List.eq_nil_of_length_eq_zero (by omega)
  rw[this];rfl
 | n+1,[],_,_=>rfl
 | n+1,p::u,hl,h=>by
  rw[Mu φ p.2,h p.2]
  have hf:((p::u).filter (λ q => !decide (q.2=p.2))).length<=n:=by
   rw[aA (by simp)]
   have:=List.length_filter_le (λ q => !decide (q.2=p.2)) u
   simp only[List.length_cons] at hl;omega
  rw[M3 φ n _ hf (λ i=>by rw[Lw,h i];split<;>rfl)]
  grind
lemma Z8 {I:Type} [DecidableEq I] {v w:Qb I} (h:Qf v w) (φ:I->Int):ev φ v=ev φ w:=by
 have hz:=M3 φ _ (Qy v w) (Nat.le_refl _) (λ i=>by
  rw[Kz,show Qy v w=v++Qd (-1) w from rfl,Kf,Z4, <- Kz,<- Kz,h i];grind)
 rw[show Qy v w=v++Qd (-1) w from rfl,Kf,Z4] at hz
 grind
lemma Kc {I:Type} [DecidableEq I] {v w:Qb I} (h:∀ φ:I->Int,ev φ v=ev φ w):Qf v w:=by
 intro i;rw[Kz,Kz,h]
lemma Nx {I:Type} [DecidableEq I] (v w:Qb I):Qf v w ↔ ∀ φ:I->Int,ev φ v=ev φ w :=
 ⟨λ h φ=>Z8 h φ,Kc⟩
def du {I J:Type} (f:Qi I J) (φ:J->Int):I->Int:=λ i=>ev φ (f i)
lemma Z5 {I J:Type} [DecidableEq J] (f g:Qi I J):Qp f g ↔ ∀ (φ:J->Int) (i:I),du f φ i=du g φ i :=
 ⟨λ h φ i=>Z8 (h i) φ,λ h i=>Kc (λ φ=>h φ i)⟩
lemma Z6 {I J K:Type} (f:Qi J K) (g:Qi I J) (φ:K->Int) (i:I):du (Qg f g) φ i=du g (du f φ) i:=Z1 φ f (g i)
lemma Km {I:Type} (φ:I->Int) (i:I):du (Qq:Qi I I) φ i=φ i:=Z7 φ i
lemma Le {I J:Type} (φ:J->Int) (i:I):du (Qx:Qi I J) φ i=0:=rfl
lemma Mc {I J:Type} (f g:Qi I J) (φ:J->Int) (i:I):du (addLin f g) φ i=du f φ i+du g φ i:=Kf φ (f i) (g i)
lemma Ko {I J:Type} (f g:Qi I J) (φ:J->Int) (i:I):du (Qn f g) φ i=du f φ i-du g φ i:=by
 show ev φ (f i++Qd (-1) (g i))=ev φ (f i)-ev φ (g i);rw[Kf,Z4];grind
lemma Md {I J:Type} (f:Qi I J) (a:Int) (φ ψ:J->Int) (i:I):du f (λ j=>a*φ j+ψ j) i=a*du f φ i+du f ψ i:=Lj a φ ψ (f i)
lemma Ln {I J:Type} (f:Qi I J) (φ ψ:J->Int) (h:∀ j,φ j=ψ j) (i:I):du f φ i=du f ψ i:=Z2 φ ψ h (f i)
lemma Kl {I:Type} (f:Qi (I × I) (I × I)) (φ:(I × I) × I->Int) (t:(I × I) × I):du (Qo f) φ t=du f (λ p=>φ (p,t.2)) t.1:=by
 show ev φ (Qa (f t.1) (λ p=>Qc (p,t.2)))=_
 rw[Z1];exact Z2 _ _ (λ p=>Z7 φ _) _
lemma Kt {I:Type} (f:Qi (I × I) (I × I)) (φ:(I × I) × I->Int) (t:(I × I) × I):du (Qs f) φ t=du f (λ p=>φ ((t.1.1,p.1),p.2)) (t.1.2,t.2):=by
 show ev φ (Qa (f (t.1.2,t.2)) (λ p=>Qc ((t.1.1,p.1),p.2)))=_
 rw[Z1];exact Z2 _ _ (λ p=>Z7 φ _) _
lemma Kq {I:Type} (f:Qi (I × I) I) (φ:I × I->Int) (t:(I × I) × I):du (Qm f) φ t=du f (λ m=>φ (m,t.2)) t.1:=by
 show ev φ (Qa (f t.1) (λ m=>Qc (m,t.2)))=_
 rw[Z1];exact Z2 _ _ (λ p=>Z7 φ _) _
lemma Kx {I:Type} (f:Qi (I × I) I) (φ:I × I->Int) (t:(I × I) × I):du (Qk f) φ t=du f (λ m=>φ (t.1.1,m)) (t.1.2,t.2):=by
 show ev φ (Qa (f (t.1.2,t.2)) (λ m=>Qc (t.1.1,m)))=_
 rw[Z1];exact Z2 _ _ (λ p=>Z7 φ _) _
lemma Kp {I J:Type} (f:Qi I J) (φ ψ:J->Int) (i:I):du f (λ j=>φ j-ψ j) i=du f φ i-du f ψ i:=by
 have:=Md f (-1) ψ φ i;have e:(λ j => -1*ψ j+φ j)=(λ j=>φ j-ψ j):=by funext j;grind
 rw[e] at this
 grind
lemma M9 {I J:Type} (f:Qi I J) (φ ψ:J->Int):du f (λ j=>φ j-ψ j)=λ i=>du f φ i-du f ψ i:=funext (Kp f φ ψ)
lemma Nv {I J:Type} (f:Qi I J) {φ ψ:J->Int} (h:∀ j,φ j=ψ j):du f φ=du f ψ:=funext (Ln f φ ψ h)
section Br
variable {I:Type} [DecidableEq I] (A:Qz I)
def d1 (ψ:(I × I) × I->Int):(I × I) × I->Int:=du (Qo A.2) ψ
def d2 (ψ:(I × I) × I->Int):(I × I) × I->Int:=du (Qs A.2) ψ
def BL (θ:I × I->Int):(I × I) × I->Int:=du (Qm A.mul) θ
def BR (θ:I × I->Int):(I × I) × I->Int:=du (Qk A.mul) θ
lemma Mt (φ:I->Int) (t:(I × I) × I):BL A (du A.mul φ) t=BR A (du A.mul φ) t:=by have:=(Z5 _ _).mp A.mul_assoc φ t;rw[Z6,Z6] at this;exact this
lemma Mk (θ:I × I->Int) (t:(I × I) × I):BL A (du A.2 θ) t=d2 A (d1 A (BR A θ)) t:=by
 have:=(Z5 _ _).mp A.5 θ t;rw[Z6,Z6,Z6] at this;exact this
lemma Ml (θ:I × I->Int) (t:(I × I) × I):BR A (du A.2 θ) t=d1 A (d2 A (BL A θ)) t:=by
 have:=(Z5 _ _).mp A.6 θ t;rw[Z6,Z6,Z6] at this;exact this
lemma Mo (ψ:(I × I) × I->Int) (t:(I × I) × I):d1 A (d2 A (d1 A ψ)) t=d2 A (d1 A (d2 A ψ)) t:=by
 have:=(Z5 _ _).mp A.4 ψ t;rw[Z6,Z6,Z6,Z6] at this;exact this
lemma Kv (φ:I->Int):du (Qe A) φ=λ s=>du A.mul φ s-du A.2 (du A.mul φ) s:=by
 funext s;show du (Qg A.mul (Qn Qq A.2)) φ s=_;rw[Z6,Ko,Km]
lemma Ne (g:Qi (I × I) (I × I)) (θ:I × I->Int) (t:(I × I) × I):du (Qk (Qg A.mul g)) θ t=du (Qs g) (BR A θ) t:=by
 rw[Kx,Z6,Kt];apply Ln;intro p;show du A.mul (λ m=>θ (t.1.1,m)) p=du (Qk A.mul) θ ((t.1.1,p.1),p.2)
 rw[Kx]
lemma Nd (g:Qi (I × I) (I × I)) (θ:I × I->Int) (t:(I × I) × I):du (Qm (Qg A.mul g)) θ t=du (Qo g) (BL A θ) t:=by
 rw[Kq,Z6,Kl];apply Ln;intro p;show du A.mul (λ m=>θ (m,t.2)) p=du (Qm A.mul) θ (p,t.2)
 rw[Kq]
lemma M6 (ψ:(I × I) × I->Int) (t:(I × I) × I):du (Qs (Qn Qq A.2)) ψ t=ψ t-d2 A ψ t:=by
 rw[Kt,Ko,Km];show _-_=_-du (Qs A.2) ψ t;rw[Kt]
lemma M5 (ψ:(I × I) × I->Int) (t:(I × I) × I):du (Qo (Qn Qq A.2)) ψ t=ψ t-d1 A ψ t:=by
 rw[Kl,Ko,Km];show _-_=_-du (Qo A.2) ψ t;rw[Kl]
lemma Ll (φ:I->Int) (i:I × I):du (Qr A) φ i=du A.mul φ i-du A.2 (du A.2 (du A.mul φ)) i:=by
 show du (Qg (Qe A) (addLin Qq A.2)) φ i=_;rw[Z6,Mc,Km,Kv,Kp]
 grind
lemma Nb (φ:I->Int) (i:I × I):du (Qg A.mul (Qn Qq (Qg A.2 A.2))) φ i=du A.mul φ i-du A.2 (du A.2 (du A.mul φ)) i:=by
 rw[Z6,Ko,Km,Z6]
def Kb (φ:I->Int):(I × I) × I->Int:=BL A (du A.mul φ)
lemma Lz (φ:I->Int) (t:(I × I) × I):BR A (du (Qe A) φ) t=Kb A φ t-d1 A (d2 A (Kb A φ)) t:=by
 rw[Kv];show du (Qk A.mul) _ t=_;rw[Kp];show BR A (du A.mul φ) t-BR A (du A.2 (du A.mul φ)) t=_;rw[Ml,<- Mt];rfl
lemma Ly (φ:I->Int) (t:(I × I) × I):BL A (du (Qe A) φ) t=Kb A φ t-d2 A (d1 A (Kb A φ)) t:=by
 rw[Kv];show du (Qm A.mul) _ t=_;rw[Kp];show BL A (du A.mul φ) t-BL A (du A.2 (du A.mul φ)) t=_;rw[Mk]
 have:BR A (du A.mul φ)=Kb A φ:=funext (λ s=>(Mt A φ s).symm)
 rw[this];rfl
lemma Mm (φ:I->Int) (t:(I × I) × I):du (Qg (Qe A) (Qk (Qe A))) φ t=(Kb A φ t-d1 A (d2 A (Kb A φ)) t) - (d2 A (Kb A φ) t-d2 A (d1 A (d2 A (Kb A φ))) t):=by
 rw[Z6];show du (Qk (Qg A.mul (Qn Qq A.2))) _ t=_;rw[Ne,M6]
 have h:BR A (du (Qe A) φ)=λ s=>Kb A φ s-d1 A (d2 A (Kb A φ)) s:=funext (Lz A φ)
 rw[h];show _-du (Qs A.2) _ t=_;rw[Kp];rfl
lemma M4 (φ:I->Int) (t:(I × I) × I):du (Qg (Qe A) (Qm (Qe A))) φ t=(Kb A φ t-d2 A (d1 A (Kb A φ)) t) - (d1 A (Kb A φ) t-d1 A (d2 A (d1 A (Kb A φ))) t):=by
 rw[Z6];show du (Qm (Qg A.mul (Qn Qq A.2))) _ t=_;rw[Nd,M5]
 have h:BL A (du (Qe A) φ)=λ s=>Kb A φ s-d2 A (d1 A (Kb A φ)) s:=funext (Ly A φ)
 rw[h];show _-du (Qo A.2) _ t=_;rw[Kp];rfl
lemma Kw (φ:I->Int) (t:(I × I) × I):du (Qt A) φ t=d1 A (d1 A (d2 A (Kb A φ))) t-d1 A (d1 A (d2 A (d1 A (Kb A φ)))) t - d2 A (Kb A φ) t+d2 A (d1 A (Kb A φ)) t:=by
 show du (Qn (Qn (Qg (Qe A) (Qk (Qe A))) (Qg (Qe A) (Qm (Qe A)))) (Qg (Qg (Qe A) (Qk (Qe A))) (Wa A))) φ t=_
 rw[Ko,Ko,Mm,M4,Z6]
 have hX:du (Qg (Qe A) (Qk (Qe A))) φ=λ s=>(Kb A φ s-d1 A (d2 A (Kb A φ)) s) - (d2 A (Kb A φ) s-d2 A (d1 A (d2 A (Kb A φ))) s):=funext (Mm A φ)
 rw[hX];show _-du (Qo A.2) _ t=_;simp only[Kp];have y1:=Mo A (Kb A φ) t
 have y2:d2 A (d1 A (d2 A (Kb A φ)))=d1 A (d2 A (d1 A (Kb A φ))) :=
   funext (λ s=>(Mo A (Kb A φ) s).symm)
 have y3:d1 A (d2 A (d1 A (d2 A (Kb A φ)))) t=d1 A (d1 A (d2 A (d1 A (Kb A φ)))) t:=by rw[y2]
 show _=_-_-_+_;unfold d1 d2 at y1 y3 ⊢
 grind
lemma L3 (φ:I->Int) (t:(I × I) × I):du (Qg (mul3 A) (Qg (Qn Qq (Wa A)) (Qg (psi2 A) (Qn (Qg (Wa A) (Wa A)) Qq)))) φ t=d1 A (d1 A (d2 A (Kb A φ))) t-d1 A (d1 A (d2 A (d1 A (Kb A φ)))) t - d2 A (Kb A φ) t+d2 A (d1 A (Kb A φ)) t:=by
 rw[Z6,Z6,Z6,Ko,Z6,Km];have U:du (mul3 A) φ=Kb A φ:=by funext s;show du (Qg A.mul (Qm A.mul)) φ s=_;rw[Z6];rfl
 have T:du (Qn Qq (Wa A)) (Kb A φ)=λ s=>Kb A φ s-d1 A (Kb A φ) s:=by funext s;rw[Ko,Km];rfl
 rw[U,T];show du (Qo A.2) (du (Qo A.2) (du (Qs A.2) _)) t-du (Qs A.2) _ t=_;simp only[M9,Kp];unfold d1 d2
 grind
lemma L4:Qp (Qr A) (Qg A.mul (Qn Qq (Qg A.2 A.2))) ∧ Qp (Qt A) (Qg (mul3 A) (Qg (Qn Qq (Wa A)) (Qg (psi2 A) (Qn (Qg (Wa A) (Wa A)) Qq)))):=by
 constructor
 . rw[Z5];intro φ i;rw[Ll,Nb]
 . rw[Z5];intro φ t;rw[Kw,L3]
lemma L5 (h:Qp (Qg A.2 A.2) Qq):Qp (Qr A) Qx∧Qp (Qt A) Qx:=by
 have hP:∀ (θ:I × I->Int) (s:I × I),du A.2 (du A.2 θ) s=θ s:=by intro θ s;have:=(Z5 _ _).mp h θ s;rw[Z6,Km] at this;exact this
 have hD:∀ (ψ:(I × I) × I->Int) (t:(I × I) × I),d1 A (d1 A ψ) t=ψ t:=by
  intro ψ t;show du (Qo A.2) (du (Qo A.2) ψ) t=ψ t;rw[Kl]
  have:(λ p=>du (Qo A.2) ψ (p,t.2))=du A.2 (λ p=>ψ (p,t.2)):=by funext p;rw[Kl]
  rw[this,hP]
 constructor
 . rw[Z5];intro φ i;rw[Ll,hP,Le];grind
 . rw[Z5];intro φ t;rw[Kw,hD,hD,Le];grind
end Br
abbrev Wd:=List (Fin 3)
def Kg:Qi (Wd × Wd) Wd:=λ p=>Qc (p.1++p.2)
def Kh (q:Int):Qi (Wd × Wd) (Wd × Wd) :=
 λ p=>Qd (q^(p.1.length*p.2.length)) (Qc (p.2,p.1))
lemma K6 (φ:Wd->Int) (p:Wd × Wd):du Kg φ p=φ (p.1++p.2):=Z7 φ _
lemma K5 (q:Int) (φ:Wd × Wd->Int) (p:Wd × Wd):du (Kh q) φ p=q^(p.1.length*p.2.length)*φ (p.2,p.1):=by
 show ev φ (Qd _ (Qc (p.2,p.1)))=_;rw[Z4,Z7]
def Ku (q:Int):Qz Wd where
  mul:=Kg
  psi:=Kh q
  mul_assoc:=by rw[Z5];rintro φ ⟨⟨a,b⟩,c⟩;simp only[Z6,Kq,Kx,K6,List.append_assoc]
  ybe:=by
   rw[Z5];rintro φ ⟨⟨a,b⟩,c⟩;simp only[Z6,Kl,Kt,K5]
   grind
  nat_left:=by
   rw[Z5];rintro φ ⟨⟨a,b⟩,c⟩
   simp only[Z6,Kl,Kt,Kq,Kx,K5,K6, aC,Nat.add_mul,aD]
   grind
  nat_right:=by
   rw[Z5];rintro φ ⟨⟨a,b⟩,c⟩
   simp only[Z6,Kl,Kt,Kq,Kx,K5,K6, aC,Nat.mul_add,aD]
   grind
lemma L6 (q:Int) (hq:q≠0) (V:q*q≠1):∃ A:Qz (List (Fin 3)), (∀ u v:List (Fin 3),Qf (A.mul (u,v)) (Qc (u++v))) ∧ (∀ u v:List (Fin 3),Qf (A.2 (u,v)) (Qd (q^(u.length*v.length)) (Qc (v,u)))) ∧ ¬ Qp (Qr A) Qx ∧ ¬ Qp (Qt A) Qx:=by
 refine ⟨Ku q,λ u v i=>rfl,λ u v i=>rfl,?_,?_⟩
 . intro h;have e:=(Z5 _ _).mp h (λ w=>if w=[0,0] then 1 else 0) ([0],[0])
   rw[Ll,Le] at e;change du Kg _ _-du (Kh q) (du (Kh q) (du Kg _)) _=0 at e;simp only[K5,K6] at e
   have l:([0]:List (Fin 3)).length=1:=rfl;have a:([0]:List (Fin 3))++[0]=[0,0]:=rfl
   rw[l,a,if_pos rfl,aE,aF] at e;apply V;grind
 . intro h;have e:=(Z5 _ _).mp h (λ w=>if w=[0,0,0] then 1 else 0) (([0],[0]),[0])
   rw[Kw,Le] at e;unfold d1 d2 Kb BL at e;have r1:(Ku q).2=Kh q:=rfl;have r2:(Ku q).mul=Kg:=rfl
   simp only[r1,r2,Kl,Kt,Kq,K5,K6] at e;have l:([0]:List (Fin 3)).length=1:=rfl
   have a:([0]:List (Fin 3))++[0]++[0]=[0,0,0]:=rfl;simp only[l,a,if_pos,aE,aF] at e
   have k:q*((q-1)*(q*q-1))≠0 :=
     aG hq (aG (λ L=>V (by grind)) (λ L=>V (by grind)))
   apply k;grind
lemma K3 {I:Type} (c:Int) (f:I->Int):∀ v:Qb I, ev (λ x=>c*f x) v=c*ev f v
 | []=>by show (0:Int)=c*0;grind
 | p::v=>by
  show p.1*(c*f p.2)+ev (λ x=>c*f x) v=c*(p.1*f p.2+ev f v)
  rw[K3 c f v];grind
lemma Nj {I:Type} (f g:I->Int) (v:Qb I):ev (λ x=>f x+g x) v=ev f v+ev g v:=by
 have:=Lj 1 f g v;have e:(λ j=>1*f j+g j)=(λ x=>f x+g x):=by funext j;grind
 rw[e] at this;grind
lemma Nk {I:Type} (c:Int) (f:I->Int) (v:Qb I):ev (λ x=>f x*c) v=ev f v*c:=by
 have e:(λ x=>f x*c)=(λ x=>c*f x):=by funext x;grind
 rw[e,K3];grind
lemma K2 {I J:Type} (F:I->J->Int) (v:Qb I):∀ w:Qb J, ev (λ i=>ev (λ j=>F i j) w) v=ev (λ j=>ev (λ i=>F i j) v) w
 | []=>by
  show ev (λ i=>(0:Int)) v=0
  have:=K3 0 (λ _=>(0:Int)) v
  grind
 | q::w=>by
  show ev (λ i=>q.1*F i q.2+ev (λ j=>F i j) w) v=q.1*ev (λ i=>F i q.2) v+ev (λ j=>ev (λ i=>F i j) v) w
  rw[Nj,K3 (q.1) (λ i=>F i q.2),K2 F v w]
lemma My {I J:Type} (ψ:I × J->Int) (v:Qb I):∀ w:Qb J, ev ψ (Qh v w)=ev (λ i=>ev (λ j=>ψ (i,j)) w) v:=by
 intro w
 induction v with
 | nil=>rfl
 | cons p v ih =>
   show ev ψ (w.map (λ q=>(p.1*q.1,(p.2,q.2)))++Qh v w)=_
   rw[Kf,ih,K8];congr 1;clear ih
   induction w with
   | nil=>show (0:Int)=p.1*0;grind
   | cons r w ih2 =>
     show p.1*r.1*ψ (p.2,r.2)+ev ψ (w.map (λ q=>(p.1*q.1,(p.2,q.2))))=p.1*(r.1*ψ (p.2,r.2)+ev (λ j=>ψ (p.2,j)) w)
     rw[ih2];grind
section H
variable {I:Type} [DecidableEq I] (H:Qv I)
def M (φ:I->Int) (a b:I):Int:=ev φ (H.mul (a,b))
lemma Nc (φ:I->Int) (a b c:I):ev (λ x=>M H φ x c) (H.mul (a,b))=ev (λ x=>M H φ a x) (H.mul (b,c)):=by
 have:=(Z5 _ _).mp H.mul_assoc φ ((a,b),c);rw[Z6,Z6,Kq,Kx] at this;exact this
lemma M7 (φ:I->Int) (a:I):ev (λ u=>M H φ u a) H.2=φ a:=by have:=Z8 (H.7 a) φ;rw[Z1,Z7] at this;exact this
lemma M8 (φ:I->Int) (a:I):ev (λ u=>M H φ a u) H.2=φ a:=by have:=Z8 (H.8 a) φ;rw[Z1,Z7] at this;exact this
lemma Nh (θ:I->Int) (a:I):ev (λ p=>H.4 p.1*θ p.2) (H.3 a)=θ a:=by
 have:=Z8 (H.10 a) θ;rw[Z1,Z7] at this;rw[<- this];exact Z2 _ _ (λ p=>by show _=ev θ (Qd _ (Qc p.2));rw[Z4,Z7]) _
lemma Ni (θ:I->Int) (a:I):ev (λ p=>H.4 p.2*θ p.1) (H.3 a)=θ a:=by
 have:=Z8 (H.11 a) θ;rw[Z1,Z7] at this;rw[<- this];exact Z2 _ _ (λ p=>by show _=ev θ (Qd _ (Qc p.1));rw[Z4,Z7]) _
lemma Ng (ψ:(I × I) × I->Int) (a:I):ev (λ p=>ev (λ r=>ψ ((r.1,r.2),p.2)) (H.3 p.1)) (H.3 a)=ev (λ p=>ev (λ r=>ψ ((p.1,r.1),r.2)) (H.3 p.2)) (H.3 a):=by
 have:=Z8 (H.9 a) ψ;rw[Z1,Z1] at this
 have e1:∀ p:I × I,ev ψ (Qa (H.3 p.1) (λ q=>Qc ((q.1,q.2),p.2)))=ev (λ r=>ψ ((r.1,r.2),p.2)) (H.3 p.1):=λ p=>by
   rw[Z1];exact Z2 _ _ (λ r=>Z7 _ _) _
 have e2:∀ p:I × I,ev ψ (Qa (H.3 p.2) (λ q=>Qc ((p.1,q.1),q.2)))=ev (λ r=>ψ ((p.1,r.1),r.2)) (H.3 p.2):=λ p=>by
   rw[Z1];exact Z2 _ _ (λ r=>Z7 _ _) _
 rw[Z2 _ _ e1,Z2 _ _ e2] at this;exact this
lemma Np (ψ:I × I->Int) (a b:I):ev (λ c=>ev ψ (H.3 c)) (H.mul (a,b))=ev (λ p=>ev (λ r =>
       ev (λ j=>ev (λ l=>ψ (j,l)) (H.mul (p.2,r.2))) (H.mul (p.1,r.1)))
       (H.3 b)) (H.3 a):=by
 have:=Z8 (H.12 a b) ψ;rw[Z1,Z1] at this;rw[this];exact Z2 _ _ (λ p=>by rw[Z1];exact Z2 _ _ (λ r=>My _ _ _) _) _
lemma Nr (a b:I):ev H.4 (H.mul (a,b))=H.4 a*H.4 b :=
 H.14 a b
lemma L1 (φ:I->Int) (a:I):ev (λ p=>ev (λ s=>M H φ s p.2) (H.5 p.1)) (H.3 a)=H.4 a*ev φ H.2:=by
 have:=Z8 (H.16 a) φ;rw[Z1,Z4] at this;rw[<- this];exact Z2 _ _ (λ p=>by rw[Z1];rfl) _
lemma L2 (φ:I->Int) (a:I):ev (λ p=>ev (λ s=>M H φ p.1 s) (H.5 p.2)) (H.3 a)=H.4 a*ev φ H.2:=by
 have:=Z8 (H.17 a) φ;rw[Z1,Z4] at this;rw[<- this];exact Z2 _ _ (λ p=>by rw[Z1];rfl) _
variable {I J K:Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
lemma lR (v:Qb I):Qf v v:=λ _=>rfl
lemma lS {v w:Qb I} (h:Qf v w):Qf w v:=λ i=>(h i).symm
lemma lT {u v w:Qb I} (L:Qf u v) (O:Qf v w):Qf u w :=
 λ i=>(L i).trans (O i)
instance:@Trans (Qb I) (Qb I) (Qb I) Qf Qf Qf:=⟨lT⟩
instance (priority:=high) instEqvLC:HasEquiv (Qb I):=⟨Qf⟩
instance:@Trans (Qb I) (Qb I) (Qb I) HasEquiv.Equiv HasEquiv.Equiv HasEquiv.Equiv :=
 ⟨λ L O=>lT L O⟩
lemma Kk {v w:Qb I} (h:Qf v w) (φ:I->Int):ev φ v=ev φ w:=Z8 h φ
lemma Kd (v:Qb I) {f g:Qi I J} (h:∀ k,Qf (f k) (g k)):Qf (Qa v f) (Qa v g) :=
 Kc (λ φ=>by rw[Z1,Z1];exact Z2 _ _ (λ k=>Kk (h k) φ) _)
lemma Kj {v v':Qb I} (f:Qi I J) (h:Qf v v'):Qf (Qa v f) (Qa v' f) :=
 Kc (λ φ=>by rw[Z1,Z1];exact Kk h _)
lemma Ls (k:I) (f:Qi I J):Qf (Qa (Qc k) f) (f k) :=
 Kc (λ φ=>by rw[Z1,Z7])
lemma Lh (v:Qb I) (f:Qi I J) (g:Qi J K):Qf (Qa (Qa v f) g) (Qa v (λ k=>Qa (f k) g)) :=
 Kc (λ φ=>by
  rw[Z1,Z1,Z1]
  exact Z2 _ _ (λ k=>(Z1 _ _ _).symm) _)
lemma Lp (v:Qb I) (w:Qb J) (F:I->J->Qb K):Qf (Qa v (λ i=>Qa w (λ j=>F i j))) (Qa w (λ j=>Qa v (λ i=>F i j))) :=
 Kc (λ φ=>by
  rw[Z1,Z1]
  rw[Z2 _ (λ i=>ev (λ j=>ev φ (F i j)) w) (λ i=>Z1 _ _ _) v, Z2 _ (λ j=>ev (λ i=>ev φ (F i j)) v) (λ j=>Z1 _ _ _) w]
  exact K2 (λ i j=>ev φ (F i j)) v w)
lemma Nl (c:Int) (v:Qb I) (f:Qi I J):Qf (Qd c (Qa v f)) (Qa v (λ k=>Qd c (f k))) :=
 Kc (λ φ=>by
  rw[Z4,Z1,Z1,<- K3]
  exact Z2 _ _ (λ k=>(Z4 _ _ _).symm) _)
lemma K4 (c:Int) {v w:Qb I} (h:Qf v w):Qf (Qd c v) (Qd c w) :=
 Kc (λ φ=>by rw[Z4,Z4,Kk h])
lemma Nm (c d:Int) (v:Qb I):Qf (Qd c (Qd d v)) (Qd (c*d) v) :=
 Kc (λ φ=>by rw[Z4,Z4,Z4];grind)
lemma M2 (v:Qb I) (c:I->Int) (w:Qb J):Qf (Qa v (λ k=>Qd (c k) w)) (Qd (ev c v) w) :=
 Kc (λ φ=>by
  rw[Z1,Z4,<- Nk]
  exact Z2 _ _ (λ k=>by rw[Z4]) _)
end H
abbrev ad {I:Type} [DecidableEq I] (H:Qv I) (h x:Qb I):Qb I :=
 hopfAdComb H h x
section HC
variable {I:Type} [DecidableEq I] (H:Qv I)
def mC (v w:Qb I):Qb I:=Qj H v w
def Sv (v:Qb I):Qb I:=Qa v H.5
def sw {J:Type} (x:I) (F:I->I->Qb J):Qb J :=
 Qa (H.3 x) (λ p=>F p.1 p.2)
lemma Z9 (φ:I->Int) (v w:Qb I):ev φ (mC H v w)=ev (λ a=>ev (λ b=>M H φ a b) w) v:=by
 show ev φ (Qa v (λ a=>Qa w (λ b=>H.mul (a,b))))=_
 rw[Z1];exact Z2 _ _ (λ a=>by rw[Z1];rfl) _
lemma Z3 {v v' w w':Qb I} (L:Qf v v') (O:Qf w w'):Qf (mC H v w) (mC H v' w') :=
 Kc (λ φ=>by
  rw[Z9,Z9,Kk L]
  exact Z2 _ _ (λ a=>Kk O _) _)
lemma Ki (u v w:Qb I):Qf (mC H (mC H u v) w) (mC H u (mC H v w)) :=
 Kc (λ φ=>by
  rw[Z9 H φ (mC H u v) w,Z9 H _ u v,Z9 H φ u (mC H v w)];apply Z2;intro a;rw[Z9];apply Z2;intro b
  show ev (λ x=>ev (λ c=>M H φ x c) w) (H.mul (a,b))=ev (λ c=>ev (λ y=>M H φ a y) (H.mul (b,c))) w
  rw[K2]
  exact Z2 _ _ (λ c=>Nc H φ a b c) _)
lemma K1 (v:Qb I):Qf (mC H v H.2) v :=
 Kc (λ φ=>by rw[Z9];exact Z2 _ _ (λ a=>M8 H φ a) _)
lemma Lo (v:Qb I):Qf (mC H H.2 v) v :=
 Kc (λ φ=>by rw[Z9,K2];exact Z2 _ _ (λ b=>M7 H φ b) _)
lemma K0 {J:Type} (v:Qb J) (f:J->Qb I) (w:Qb I):Qf (mC H (Qa v f) w) (Qa v (λ k=>mC H (f k) w)) :=
 Kc (λ φ=>by
  rw[Z9,Z1,Z1]
  exact Z2 _ _ (λ k=>(Z9 H φ _ _).symm) _)
lemma Ks {J:Type} (u:Qb I) (v:Qb J) (f:J->Qb I):Qf (mC H u (Qa v f)) (Qa v (λ k=>mC H u (f k))) :=
 Kc (λ φ=>by
  rw[Z9,Z1];rw[Z2 _ (λ a=>ev (λ k=>ev (λ b=>M H φ a b) (f k)) v) (λ a=>Z1 _ _ _) u]
  rw[K2]
  exact Z2 _ _ (λ k=>(Z9 H φ u (f k)).symm) _)
lemma Lq (c:Int) (v w:Qb I):Qf (mC H (Qd c v) w) (Qd c (mC H v w)) :=
 Kc (λ φ=>by rw[Z9,Z4,Z4,Z9])
lemma La (c:Int) (v w:Qb I):Qf (mC H v (Qd c w)) (Qd c (mC H v w)) :=
 Kc (λ φ=>by
  rw[Z9,Z4,Z9,<- K3]
  exact Z2 _ _ (λ a=>Z4 _ _ _) _)
lemma Mv (a b:I):Qf (mC H (Qc a) (Qc b)) (H.mul (a,b)) :=
 Kc (λ φ=>by rw[Z9,Z7,Z7];rfl)
lemma Nw (a:I):Qf (Sv H (Qc a)) (H.5 a):=Ls a _
lemma Ka {J:Type} [DecidableEq J] (x:I) {F G:I->I->Qb J} (h:∀ a b,Qf (F a b) (G a b)):Qf (sw H x F) (sw H x G) :=
 Kd _ (λ p=>h p.1 p.2)
lemma Lu {J:Type} [DecidableEq J] (x:I) (G:I->Qb J):Qf (sw H x (λ a b=>Qd (H.4 b) (G a))) (G x) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 x) (λ p=>Qd (H.4 p.2) (G p.1)))=_
  rw[Z1,<- Ni H (λ a=>ev φ (G a)) x]
  exact Z2 _ _ (λ p=>Z4 _ _ _) _)
lemma Mz {J:Type} [DecidableEq J] (x:I) (G:I->Qb J):Qf (sw H x (λ a b=>Qd (H.4 a) (G b))) (G x) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 x) (λ p=>Qd (H.4 p.1) (G p.2)))=_
  rw[Z1,<- Nh H (λ a=>ev φ (G a)) x]
  exact Z2 _ _ (λ p=>Z4 _ _ _) _)
lemma Lt {J:Type} [DecidableEq J] (x:I) (F:I->I->I->Qb J):Qf (sw H x (λ a b=>sw H a (λ c d=>F c d b))) (sw H x (λ a b=>sw H b (λ c d=>F a c d))) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 x) (λ p=>Qa (H.3 p.1) (λ r=>F r.1 r.2 p.2)))=ev φ (Qa (H.3 x) (λ p=>Qa (H.3 p.2) (λ r=>F p.1 r.1 r.2)))
  rw[Z1,Z1];have:=Ng H (λ t=>ev φ (F t.1.1 t.1.2 t.2)) x
  rw[Z2 _ (λ p=>ev (λ r=>ev φ (F r.1 r.2 p.2)) (H.3 p.1)) (λ p=>Z1 _ _ _) (H.3 x), Z2 _ (λ p=>ev (λ r=>ev φ (F p.1 r.1 r.2)) (H.3 p.2)) (λ p=>Z1 _ _ _) (H.3 x)]
  exact this)
lemma Lb (x:I):Qf (sw H x (λ a b=>mC H (H.5 a) (Qc b))) (Qd (H.4 x) H.2) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 x) (λ p=>mC H (H.5 p.1) (Qc p.2)))=_
  rw[Z1,Z4,<- L1 H φ x]
  exact Z2 _ _ (λ p=>by rw[Z9];exact Z2 _ _ (λ s=>Z7 _ _) _) _)
lemma L0 (x:I):Qf (sw H x (λ a b=>mC H (Qc a) (H.5 b))) (Qd (H.4 x) H.2) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 x) (λ p=>mC H (Qc p.1) (H.5 p.2)))=_
  rw[Z1,Z4,<- L2 H φ x]
  exact Z2 _ _ (λ p=>by rw[Z9,Z7]) _)
lemma M1 {J:Type} [DecidableEq J] (a b:I) (G:I->I->Qb J):Qf (Qa (H.mul (a,b)) (λ c=>sw H c G)) (sw H a (λ a1 a2=>sw H b (λ b1 b2=>Qa (H.mul (a1,b1)) (λ j=>Qa (H.mul (a2,b2)) (λ l=>G j l))))) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.mul (a,b)) (λ c=>Qa (H.3 c) (λ p=>G p.1 p.2)))=ev φ (Qa (H.3 a) (λ p=>Qa (H.3 b) (λ r=>Qa (H.mul (p.1,r.1)) (λ j=>Qa (H.mul (p.2,r.2)) (λ l=>G j l)))))
  rw[Z1,Z2 _ _ (λ c=>Z1 φ _ (H.3 c))]
  rw[Np H (λ t=>ev φ (G t.1 t.2)) a b]
  rw[Z1];apply Z2;intro p;rw[Z1];apply Z2;intro r;rw[Z1];apply Z2;intro j
  rw[Z1])
lemma Nt {J:Type} [DecidableEq J] (a b:I) (Y:Qb J):Qf (Qd (H.4 a*H.4 b) Y) (Qa (H.mul (a,b)) (λ c=>Qd (H.4 c) Y)):=by
 rw[<- Nr];exact lS (M2 _ _ _)
lemma M0 (v w:Qb I):Qf (mC H v w) (Qa v (λ j=>mC H (Qc j) w)) :=
 Kc (λ φ=>by
  rw[Z9,Z1]
  exact Z2 _ _ (λ j=>by rw[Z9,Z7]) _)
lemma Mh (x:I) (P Q:Qb I) (F:I->I->Qb I):Qf (sw H x (λ c d=>mC H P (mC H (F c d) Q))) (mC H P (mC H (sw H x F) Q)):=by
 apply lS
 calc mC H P (mC H (sw H x F) Q)
     _=mC H P (mC H (Qa (H.3 x) (λ p=>F p.1 p.2)) Q):=rfl
     _ ≈ mC H P (Qa (H.3 x) (λ p=>mC H (F p.1 p.2) Q)) :=
         Z3 H (lR _) (K0 H _ _ _)
     _ ≈ Qa (H.3 x) (λ p=>mC H P (mC H (F p.1 p.2) Q)):=Ks H _ _ _
     _=sw H x (λ c d=>mC H P (mC H (F c d) Q)):=rfl
lemma Lf {J:Type} [DecidableEq J] (x y:I) (F:I->I->I->I->Qb J):(sw H x (λ a1 a2=>sw H y (λ b1 b2=>F a1 a2 b1 b2))) ≈ (sw H y (λ b1 b2=>sw H x (λ a1 a2=>F a1 a2 b1 b2))) :=
 Lp (H.3 x) (H.3 y) (λ p r=>F p.1 p.2 r.1 r.2)
lemma Mw {J:Type} [DecidableEq J] (c:Int) (x:I) (F:I->I->Qb J):(Qd c (sw H x F)) ≈ (sw H x (λ a b=>Qd c (F a b))) :=
 Nl c (H.3 x) (λ p=>F p.1 p.2)
lemma K7 (Y:Qb I) (x:I) (F:I->I->Qb I):(mC H Y (sw H x F)) ≈ (sw H x (λ a b=>mC H Y (F a b))) :=
 Ks H Y (H.3 x) (λ p=>F p.1 p.2)
lemma Lc (Y:Qb I) (x:I) (F:I->I->Qb I):(mC H (sw H x F) Y) ≈ (sw H x (λ a b=>mC H (F a b) Y)) :=
 K0 H (H.3 x) (λ p=>F p.1 p.2) Y
lemma Me (c:I) (Y:Qb I):(Qd (H.4 c) Y) ≈ (mC H Y (sw H c (λ c1 c2=>mC H (Qc c1) (H.5 c2)))):=by
 apply lS
 calc mC H Y (sw H c (λ c1 c2=>mC H (Qc c1) (H.5 c2)))
     _ ≈ mC H Y (Qd (H.4 c) H.2):=Z3 H (lR _) (L0 H c)
     _ ≈ Qd (H.4 c) (mC H Y H.2):=La H _ _ _
     _ ≈ Qd (H.4 c) Y:=K4 _ (K1 H Y)
lemma Nq (x1 y1 x2 y2:I):(mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))) ≈ (Qa (H.mul (x1,y1)) (λ j=>Qa (H.mul (x2,y2)) (λ l=>mC H (Qc j) (H.5 l)))) :=
 calc mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))
     _ ≈ mC H (H.mul (x1,y1)) (Sv H (H.mul (x2,y2))) :=
         Z3 H (Mv H x1 y1) (lR _)
     _ ≈ Qa (H.mul (x1,y1)) (λ j=>mC H (Qc j) (Sv H (H.mul (x2,y2)))) :=
         M0 H _ _
     _ ≈ _:=Kd _ (λ j=>Ks H _ _ _)
lemma Lx (a2 b2:I) (Y:Qb I):(Qd (H.4 a2*H.4 b2) Y) ≈ (sw H a2 (λ x1 x2=>sw H b2 (λ y1 y2=>mC H Y (mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2))))))) :=
 calc Qd (H.4 a2*H.4 b2) Y
     _ ≈ Qa (H.mul (a2,b2)) (λ c=>Qd (H.4 c) Y):=Nt H a2 b2 Y
     _ ≈ Qa (H.mul (a2,b2)) (λ c =>
           mC H Y (sw H c (λ c1 c2=>mC H (Qc c1) (H.5 c2)))) :=
         Kd _ (λ c=>Me H c Y)
     _ ≈ mC H Y (Qa (H.mul (a2,b2)) (λ c =>
           sw H c (λ c1 c2=>mC H (Qc c1) (H.5 c2)))) :=
         lS (Ks H _ _ _)
     _ ≈ mC H Y (sw H a2 (λ x1 x2=>sw H b2 (λ y1 y2 =>
           Qa (H.mul (x1,y1)) (λ j=>Qa (H.mul (x2,y2)) (λ l=>mC H (Qc j) (H.5 l)))))) :=
         Z3 H (lR _) (M1 H a2 b2 _)
     _ ≈ mC H Y (sw H a2 (λ x1 x2=>sw H b2 (λ y1 y2 =>
           mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))))) :=
         Z3 H (lR _) (Ka H _ (λ x1 x2=>Ka H _ (λ y1 y2=>lS (Nq H x1 y1 x2 y2))))
     _ ≈ sw H a2 (λ x1 x2=>mC H Y (sw H b2 (λ y1 y2=>mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))))):=K7 H _ _ _
     _ ≈ _:=Ka H _ (λ x1 x2=>K7 H _ _ _)
lemma Mb (A B C D E:Qb I):(mC H (mC H A B) (mC H (mC H C D) E)) ≈ (mC H A (mC H (mC H B C) (mC H D E))) :=
 calc mC H (mC H A B) (mC H (mC H C D) E)
     _ ≈ mC H A (mC H B (mC H (mC H C D) E)):=Ki H _ _ _
     _ ≈ mC H A (mC H B (mC H C (mC H D E))) :=
         Z3 H (lR _) (Z3 H (lR _) (Ki H _ _ _))
     _ ≈ mC H A (mC H (mC H B C) (mC H D E)) :=
         Z3 H (lR _) (lS (Ki H _ _ _))
lemma L8 (x:I) (P Q:Qb I):(sw H x (λ c d=>mC H P (mC H (mC H (H.5 c) (Qc d)) Q))) ≈ (Qd (H.4 x) (mC H P Q)) :=
 calc sw H x (λ c d=>mC H P (mC H (mC H (H.5 c) (Qc d)) Q))
     _ ≈ mC H P (mC H (sw H x (λ c d=>mC H (H.5 c) (Qc d))) Q) :=
         Mh H x P Q _
     _ ≈ mC H P (mC H (Qd (H.4 x) H.2) Q) :=
         Z3 H (lR _) (Z3 H (Lb H x) (lR _))
     _ ≈ mC H P (Qd (H.4 x) (mC H H.2 Q)) :=
         Z3 H (lR _) (Lq H _ _ _)
     _ ≈ mC H P (Qd (H.4 x) Q) :=
         Z3 H (lR _) (K4 _ (Lo H Q))
     _ ≈ _:=La H _ _ _
lemma Mi (x:I) (R:Qb I):(sw H x (λ e f=>mC H (H.5 e) (mC H (Qc f) R))) ≈ (Qd (H.4 x) R) :=
 calc sw H x (λ e f=>mC H (H.5 e) (mC H (Qc f) R))
     _ ≈ sw H x (λ e f=>mC H (mC H (H.5 e) (Qc f)) R) :=
         Ka H _ (λ e f=>lS (Ki H _ _ _))
     _ ≈ mC H (sw H x (λ e f=>mC H (H.5 e) (Qc f))) R :=
         lS (Lc H _ _ _)
     _ ≈ mC H (Qd (H.4 x) H.2) R:=Z3 H (Lb H x) (lR _)
     _ ≈ Qd (H.4 x) (mC H H.2 R):=Lq H _ _ _
     _ ≈ _:=K4 _ (Lo H R)
lemma Na (a b:I):(mC H (H.5 b) (H.5 a)) ≈ (Sv H (H.mul (a,b))) :=
 calc mC H (H.5 b) (H.5 a)
     _ ≈ mC H (sw H b (λ b1 b2=>Qd (H.4 b2) (H.5 b1))) (sw H a (λ a1 a2=>Qd (H.4 a2) (H.5 a1))) :=
         Z3 H (lS (Lu H b H.5)) (lS (Lu H a H.5))
     _ ≈ sw H b (λ b1 b2=>mC H (Qd (H.4 b2) (H.5 b1)) (sw H a (λ a1 a2=>Qd (H.4 a2) (H.5 a1)))):=Lc H _ _ _
     _ ≈ sw H b (λ b1 b2=>sw H a (λ a1 a2=>mC H (Qd (H.4 b2) (H.5 b1)) (Qd (H.4 a2) (H.5 a1)))) :=
         Ka H _ (λ b1 b2=>K7 H _ _ _)
     _ ≈ sw H b (λ b1 b2=>sw H a (λ a1 a2 =>
           Qd (H.4 a2*H.4 b2) (mC H (H.5 b1) (H.5 a1)))) :=
         Ka H _ (λ b1 b2=>Ka H _ (λ a1 a2 =>
           lT (Lq H _ _ _) (lT (K4 _ (La H _ _ _)) (lT (Nm _ _ _) (by rw[Int.mul_comm];exact lR _)))))
     _ ≈ sw H a (λ a1 a2=>sw H b (λ b1 b2 =>
           Qd (H.4 a2*H.4 b2) (mC H (H.5 b1) (H.5 a1)))) :=
         Lf H b a _
     _ ≈ sw H a (λ a1 a2=>sw H b (λ b1 b2 =>
           sw H a2 (λ x1 x2=>sw H b2 (λ y1 y2 =>
             mC H (mC H (H.5 b1) (H.5 a1)) (mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))))))) :=
         Ka H _ (λ a1 a2=>Ka H _ (λ b1 b2=>Lx H a2 b2 _))
     _ ≈ sw H a (λ a1 a2=>sw H a2 (λ x1 x2=>sw H b (λ b1 b2 =>
           sw H b2 (λ y1 y2 =>
             mC H (mC H (H.5 b1) (H.5 a1)) (mC H (mC H (Qc x1) (Qc y1)) (Sv H (H.mul (x2,y2)))))))) :=
         Ka H _ (λ a1 a2=>Lf H b a2 _)
     _ ≈ sw H a (λ u1 u2=>sw H u1 (λ c d=>sw H b (λ b1 b2 =>
           sw H b2 (λ y1 y2 =>
             mC H (mC H (H.5 b1) (H.5 c)) (mC H (mC H (Qc d) (Qc y1)) (Sv H (H.mul (u2,y2)))))))) :=
         lS (Lt H a (λ c d u2=>sw H b (λ b1 b2=>sw H b2 (λ y1 y2 =>
             mC H (mC H (H.5 b1) (H.5 c)) (mC H (mC H (Qc d) (Qc y1)) (Sv H (H.mul (u2,y2))))))))
     _ ≈ sw H a (λ u1 u2=>sw H u1 (λ c d=>sw H b (λ w1 w2 =>
           sw H w1 (λ e f =>
             mC H (mC H (H.5 e) (H.5 c)) (mC H (mC H (Qc d) (Qc f)) (Sv H (H.mul (u2,w2)))))))) :=
         Ka H _ (λ u1 u2=>Ka H _ (λ c d =>
           lS (Lt H b (λ e f w2 =>
             mC H (mC H (H.5 e) (H.5 c)) (mC H (mC H (Qc d) (Qc f)) (Sv H (H.mul (u2,w2))))))))
     _ ≈ sw H a (λ u1 u2=>sw H u1 (λ c d=>sw H b (λ w1 w2 =>
           sw H w1 (λ e f =>
             mC H (H.5 e) (mC H (mC H (H.5 c) (Qc d)) (mC H (Qc f) (Sv H (H.mul (u2,w2))))))))) :=
         Ka H _ (λ u1 u2=>Ka H _ (λ c d=>Ka H _ (λ w1 w2=>Ka H _ (λ e f=>Mb H _ _ _ _ _))))
     _ ≈ sw H a (λ u1 u2=>sw H b (λ w1 w2=>sw H u1 (λ c d =>
           sw H w1 (λ e f =>
             mC H (H.5 e) (mC H (mC H (H.5 c) (Qc d)) (mC H (Qc f) (Sv H (H.mul (u2,w2))))))))) :=
         Ka H _ (λ u1 u2=>Lf H u1 b _)
     _ ≈ sw H a (λ u1 u2=>sw H b (λ w1 w2=>sw H w1 (λ e f =>
           sw H u1 (λ c d =>
             mC H (H.5 e) (mC H (mC H (H.5 c) (Qc d)) (mC H (Qc f) (Sv H (H.mul (u2,w2))))))))) :=
         Ka H _ (λ u1 u2=>Ka H _ (λ w1 w2=>Lf H u1 w1 _))
     _ ≈ sw H a (λ u1 u2=>sw H b (λ w1 w2=>sw H w1 (λ e f =>
           Qd (H.4 u1) (mC H (H.5 e) (mC H (Qc f) (Sv H (H.mul (u2,w2)))))))) :=
         Ka H _ (λ u1 u2=>Ka H _ (λ w1 w2=>Ka H _ (λ e f=>L8 H u1 _ _)))
     _ ≈ sw H a (λ u1 u2=>Qd (H.4 u1) (sw H b (λ w1 w2=>sw H w1 (λ e f =>
           mC H (H.5 e) (mC H (Qc f) (Sv H (H.mul (u2,w2)))))))) :=
         Ka H _ (λ u1 u2=>lS (lT (Mw H _ _ _) (Ka H _ (λ w1 w2=>Mw H _ _ _))))
     _ ≈ sw H b (λ w1 w2=>sw H w1 (λ e f =>
           mC H (H.5 e) (mC H (Qc f) (Sv H (H.mul (a,w2)))))) :=
         Mz H a (λ u2=>sw H b (λ w1 w2=>sw H w1 (λ e f=>mC H (H.5 e) (mC H (Qc f) (Sv H (H.mul (u2,w2)))))))
     _ ≈ sw H b (λ w1 w2=>Qd (H.4 w1) (Sv H (H.mul (a,w2)))) :=
         Ka H _ (λ w1 w2=>Mi H w1 _)
     _ ≈ Sv H (H.mul (a,b)):=Mz H b (λ w2=>Sv H (H.mul (a,w2)))
def Ke (x:Qb I) (p:I × I):Qb I:=mC H (mC H (Qc p.1) x) (H.5 p.2)
lemma Nf (a b:I):(hopfAd H (a,b)) ≈ (sw H a (λ c1 c2=>mC H (H.mul (c1,b)) (H.5 c2))) :=
 Kc (λ φ=>by
  show ev φ (Qa (H.3 a) (λ c=>Qa (H.5 c.2) (λ s =>
    Qa (H.mul (c.1,b)) (λ m=>H.mul (m,s))))) =
    ev φ (Qa (H.3 a) (λ p=>mC H (H.mul (p.1,b)) (H.5 p.2)))
  rw[Z1,Z1];apply Z2;intro c;rw[Z1,Z9,K2];apply Z2;intro s
  rw[Z1];rfl)
lemma Nu (c:I) (x:Qb I):(mC H (Qc c) x) ≈ (Qa x (λ b=>H.mul (c,b))) :=
 Kc (λ φ=>by rw[Z9,Z7,Z1];rfl)
lemma Kn (h x:Qb I):(ad H h x) ≈ (Qa (Qa h H.3) (Ke H x)):=by
 apply lS
 calc Qa (Qa h H.3) (Ke H x)
     _ ≈ Qa h (λ a=>Qa (H.3 a) (Ke H x)):=Lh _ _ _
     _ ≈ Qa h (λ a=>sw H a (λ c1 c2=>Qa x (λ b =>
           mC H (H.mul (c1,b)) (H.5 c2)))) :=
         Kd _ (λ a=>Kd _ (λ p =>
           calc Ke H x p
             _=mC H (mC H (Qc p.1) x) (H.5 p.2):=rfl
             _ ≈ mC H (Qa x (λ b=>H.mul (p.1,b))) (H.5 p.2) :=
                 Z3 H (Nu H _ _) (lR _)
             _ ≈ _:=K0 H _ _ _))
     _ ≈ Qa h (λ a=>Qa x (λ b=>sw H a (λ c1 c2 =>
           mC H (H.mul (c1,b)) (H.5 c2)))) :=
         Kd _ (λ a=>Lp _ _ _)
     _ ≈ Qa h (λ a=>Qa x (λ b=>hopfAd H (a,b))) :=
         Kd _ (λ a=>Kd _ (λ b=>lS (Nf H a b)))
     _=ad H h x:=rfl
lemma Lg (a:I) (x:Qb I):(ad H (Qc a) x) ≈ (sw H a (λ a1 a2=>mC H (mC H (Qc a1) x) (H.5 a2))) :=
 lT (Kn H _ _) (lT (Kj _ (Ls a H.3)) (lR _))
lemma Kr {h h' x x':Qb I} (hh:h ≈ h') (hx:x ≈ x'):(ad H h x) ≈ (ad H h' x') :=
 lT (Kn H _ _) (lT (Kj _ (Kj _ hh)) (lT (Kd _ (λ p=>Z3 H (Z3 H (lR _) hx) (lR _))) (lS (Kn H _ _))))
lemma Ld {J:Type} [DecidableEq J] (w:Qb J) (F:J->Qb I) (x:Qb I):(ad H (Qa w F) x) ≈ (Qa w (λ i=>ad H (F i) x)) :=
 Lh _ _ _
lemma Ky (h x:Qb I):(ad H h x) ≈ (Qa h (λ a=>ad H (Qc a) x)) :=
 Kd _ (λ a=>lS (Ls a _))
lemma Mr {J:Type} [DecidableEq J] (h:Qb I) (w:Qb J) (G:J->Qb I):(ad H h (Qa w G)) ≈ (Qa w (λ j=>ad H h (G j))) :=
 calc ad H h (Qa w G)
     _ ≈ Qa (Qa h H.3) (Ke H (Qa w G)):=Kn H _ _
     _ ≈ Qa (Qa h H.3) (λ p=>Qa w (λ j=>Ke H (G j) p)) :=
         Kd _ (λ p =>
           calc Ke H (Qa w G) p
             _=mC H (mC H (Qc p.1) (Qa w G)) (H.5 p.2):=rfl
             _ ≈ mC H (Qa w (λ j=>mC H (Qc p.1) (G j))) (H.5 p.2) :=
                 Z3 H (Ks H _ _ _) (lR _)
             _ ≈ _:=K0 H _ _ _)
     _ ≈ Qa w (λ j=>Qa (Qa h H.3) (Ke H (G j))):=Lp _ _ _
     _ ≈ _:=Kd _ (λ j=>lS (Kn H _ _))
lemma Ms (v w x:Qb I):(mC H (mC H v x) (Sv H w)) ≈ (Qa v (λ j=>Qa w (λ l=>mC H (mC H (Qc j) x) (H.5 l)))) :=
 calc mC H (mC H v x) (Sv H w)
     _ ≈ mC H (Qa v (λ j=>mC H (Qc j) x)) (Sv H w) :=
         Z3 H (lT (M0 H _ _) (lR _)) (lR _)
     _ ≈ Qa v (λ j=>mC H (mC H (Qc j) x) (Sv H w)):=K0 H _ _ _
     _ ≈ _:=Kd _ (λ j=>Ks H _ _ _)
lemma Ma (A B X C D:Qb I):(mC H (mC H A (mC H (mC H B X) C)) D) ≈ (mC H (mC H (mC H A B) X) (mC H C D)) :=
 calc mC H (mC H A (mC H (mC H B X) C)) D
     _ ≈ mC H A (mC H (mC H (mC H B X) C) D):=Ki H _ _ _
     _ ≈ mC H A (mC H (mC H B X) (mC H C D)) :=
         Z3 H (lR _) (Ki H _ _ _)
     _ ≈ mC H (mC H A (mC H B X)) (mC H C D):=lS (Ki H _ _ _)
     _ ≈ _:=Z3 H (lS (Ki H _ _ _)) (lR _)
lemma No (a b:I) (x:Qb I):(ad H (Qc a) (ad H (Qc b) x)) ≈ (ad H (H.mul (a,b)) x):=by
 have rhs:(ad H (H.mul (a,b)) x) ≈ (sw H a (λ a1 a2=>sw H b (λ b1 b2=>mC H (mC H (H.mul (a1,b1)) x) (Sv H (H.mul (a2,b2)))))) :=
   calc ad H (H.mul (a,b)) x
       _ ≈ Qa (H.mul (a,b)) (λ c=>ad H (Qc c) x):=Ky H _ _
       _ ≈ Qa (H.mul (a,b)) (λ c=>sw H c (λ c1 c2 =>
             mC H (mC H (Qc c1) x) (H.5 c2))) :=
           Kd _ (λ c=>Lg H c x)
       _ ≈ _:=M1 H a b _
       _ ≈ _:=Ka H _ (λ a1 a2=>Ka H _ (λ b1 b2=>lS (Ms H _ _ _)))
 refine lT ?_ (lS rhs)
 calc ad H (Qc a) (ad H (Qc b) x)
     _ ≈ ad H (Qc a) (sw H b (λ b1 b2=>mC H (mC H (Qc b1) x) (H.5 b2))) :=
         Kr H (lR _) (Lg H b x)
     _ ≈ sw H a (λ a1 a2=>mC H (mC H (Qc a1) (sw H b (λ b1 b2=>mC H (mC H (Qc b1) x) (H.5 b2)))) (H.5 a2)) :=
         Lg H a _
     _ ≈ sw H a (λ a1 a2=>sw H b (λ b1 b2=>mC H (mC H (Qc a1) (mC H (mC H (Qc b1) x) (H.5 b2))) (H.5 a2))) :=
         Ka H _ (λ a1 a2=>lT (Z3 H (K7 H _ _ _) (lR _)) (Lc H _ _ _))
     _ ≈ sw H a (λ a1 a2=>sw H b (λ b1 b2 =>
           mC H (mC H (mC H (Qc a1) (Qc b1)) x) (mC H (H.5 b2) (H.5 a2)))) :=
         Ka H _ (λ a1 a2=>Ka H _ (λ b1 b2=>Ma H _ _ _ _ _))
     _ ≈ _:=Ka H _ (λ a1 a2=>Ka H _ (λ b1 b2=>Z3 H (Z3 H (Mv H a1 b1) (lR _)) (Na H a2 b2)))
lemma Lk (h k x:Qb I):(ad H h (ad H k x)) ≈ (ad H (Qj H h k) x) :=
 calc ad H h (ad H k x)
     _ ≈ Qa h (λ a=>ad H (Qc a) (ad H k x)):=Ky H _ _
     _ ≈ Qa h (λ a=>ad H (Qc a) (Qa k (λ b=>ad H (Qc b) x))) :=
         Kd _ (λ a=>Kr H (lR _) (Ky H _ _))
     _ ≈ Qa h (λ a=>Qa k (λ b=>ad H (Qc a) (ad H (Qc b) x))) :=
         Kd _ (λ a=>Mr H _ _ _)
     _ ≈ Qa h (λ a=>Qa k (λ b=>ad H (H.mul (a,b)) x)) :=
         Kd _ (λ a=>Kd _ (λ b=>No H a b x))
     _ ≈ Qa h (λ a=>ad H (Qa k (λ b=>H.mul (a,b))) x) :=
         Kd _ (λ a=>lS (Ld H _ _ _))
     _ ≈ ad H (Qa h (λ a=>Qa k (λ b=>H.mul (a,b)))) x :=
         lS (Ld H _ _ _)
     _=ad H (Qj H h k) x:=rfl
lemma KI (a:I) (k:Qb I):(sw H a (λ a1 a2=>mC H (ad H (Qc a1) k) (Qc a2))) ≈ (mC H (Qc a) k) :=
 calc sw H a (λ a1 a2=>mC H (ad H (Qc a1) k) (Qc a2))
     _ ≈ sw H a (λ a1 a2=>mC H (sw H a1 (λ c d =>
           mC H (mC H (Qc c) k) (H.5 d))) (Qc a2)) :=
         Ka H _ (λ a1 a2=>Z3 H (Lg H a1 k) (lR _))
     _ ≈ sw H a (λ a1 a2=>sw H a1 (λ c d =>
           mC H (mC H (mC H (Qc c) k) (H.5 d)) (Qc a2))) :=
         Ka H _ (λ a1 a2=>Lc H _ _ _)
     _ ≈ sw H a (λ u1 u2=>sw H u2 (λ d e =>
           mC H (mC H (mC H (Qc u1) k) (H.5 d)) (Qc e))) :=
         Lt H a (λ c d e=>mC H (mC H (mC H (Qc c) k) (H.5 d)) (Qc e))
     _ ≈ sw H a (λ u1 u2=>sw H u2 (λ d e =>
           mC H (mC H (Qc u1) k) (mC H (H.5 d) (Qc e)))) :=
         Ka H _ (λ u1 u2=>Ka H _ (λ d e=>Ki H _ _ _))
     _ ≈ sw H a (λ u1 u2=>mC H (mC H (Qc u1) k) (sw H u2 (λ d e=>mC H (H.5 d) (Qc e)))) :=
         Ka H _ (λ u1 u2=>lS (K7 H _ _ _))
     _ ≈ sw H a (λ u1 u2=>mC H (mC H (Qc u1) k) (Qd (H.4 u2) H.2)) :=
         Ka H _ (λ u1 u2=>Z3 H (lR _) (Lb H u2))
     _ ≈ sw H a (λ u1 u2=>Qd (H.4 u2) (mC H (Qc u1) k)) :=
         Ka H _ (λ u1 u2=>lT (La H _ _ _) (K4 _ (K1 H _)))
     _ ≈ _:=Lu H a (λ u1=>mC H (Qc u1) k)
lemma Mp (h k x:Qb I):(ad H h (ad H k x)) ≈ (Qa (Qa h H.3) (λ p=>ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x))):=by
 apply lS
 calc Qa (Qa h H.3) (λ p =>
       ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x))
     _ ≈ Qa h (λ a=>sw H a (λ a1 a2=>ad H (ad H (Qc a1) k) (ad H (Qc a2) x))):=Lh _ _ _
     _ ≈ Qa h (λ a=>sw H a (λ a1 a2 =>
           ad H (mC H (ad H (Qc a1) k) (Qc a2)) x)) :=
         Kd _ (λ a=>Ka H _ (λ a1 a2=>Lk H _ _ _))
     _ ≈ Qa h (λ a=>ad H (sw H a (λ a1 a2=>mC H (ad H (Qc a1) k) (Qc a2))) x) :=
         Kd _ (λ a=>lS (Ld H _ _ _))
     _ ≈ Qa h (λ a=>ad H (mC H (Qc a) k) x) :=
         Kd _ (λ a=>Kr H (KI H a k) (lR _))
     _ ≈ Qa h (λ a=>ad H (Qc a) (ad H k x)) :=
         Kd _ (λ a=>lS (Lk H _ _ _))
     _ ≈ _:=lS (Ky H _ _)
lemma K9 {J:Type} [DecidableEq J] {a a' b b':Qb J} (L:a ≈ a') (O:b ≈ b'):(a++b) ≈ (a'++b') :=
 Kc (λ φ=>by rw[Kf,Kf,Kk L,Kk O])
lemma Lm {J:Type} [DecidableEq J] (u v:Qb (I × I)) (F:I × I->Qb J):(Qa (u++v) F) ≈ (Qa u F++Qa v F) :=
 Kc (λ φ=>by rw[Z1,Kf,Kf,Z1,Z1])
lemma Lv {J:Type} [DecidableEq J] (u w:Qb I) (F:I × I->Qb J):(Qa (Qh u w) F) ≈ (Qa u (λ i=>Qa w (λ j=>F (i,j)))) :=
 Kc (λ φ=>by
  rw[Z1,My,Z1]
  exact Z2 _ _ (λ i=>(Z1 _ _ _).symm) _)
lemma Ns (v:Qb I):(Qa v Qc) ≈ v :=
 Kc (λ φ=>by rw[Z1];exact Z2 _ _ (λ i=>Z7 _ _) _)
lemma Li (u w x:Qb I):(Qa (Qh u w) (Ke H x)) ≈ (mC H (mC H u x) (Sv H w)) :=
 lT (Lv u w _) (lS (Ms H u w x))
lemma Lr (u w:Qb I):(Qa (Qh u w) (λ p=>mC H (H.5 p.1) (Qc p.2))) ≈ (mC H (Sv H u) w) :=
 calc Qa (Qh u w) (λ p=>mC H (H.5 p.1) (Qc p.2))
     _ ≈ Qa u (λ i=>Qa w (λ j=>mC H (H.5 i) (Qc j))) :=
         Lv u w _
     _ ≈ Qa u (λ i=>mC H (H.5 i) (Qa w Qc)) :=
         Kd _ (λ i=>lS (Ks H _ _ _))
     _ ≈ Qa u (λ i=>mC H (H.5 i) w) :=
         Kd _ (λ i=>Z3 H (lR _) (Ns w))
     _ ≈ mC H (Qa u H.5) w:=lS (K0 H _ _ _)
lemma Mq (v:Qb I):(Qa (Qa v H.3) (λ p=>mC H (H.5 p.1) (Qc p.2))) ≈ (Qd (ev H.4 v) H.2) :=
 calc Qa (Qa v H.3) (λ p=>mC H (H.5 p.1) (Qc p.2))
     _ ≈ Qa v (λ c=>sw H c (λ a b=>mC H (H.5 a) (Qc b))):=Lh _ _ _
     _ ≈ Qa v (λ c=>Qd (H.4 c) H.2):=Kd _ (λ c=>Lb H c)
     _ ≈ _:=M2 _ _ _
lemma Mn:(Sv H H.2) ≈ H.2:=by
 have L:=Mq H H.2
 have O:(Qa (Qa H.2 H.3) (λ p=>mC H (H.5 p.1) (Qc p.2))) ≈ (mC H (Sv H H.2) H.2) :=
   lT (Kj _ H.13) (Lr H _ _)
 have U:ev H.4 H.2=1:=H.15;rw[U] at L;refine lT (lS (K1 H _)) (lT (lS O) (lT L ?_));exact Kc (λ φ=>by rw[Z4];grind)
lemma L9 (g h:Qb I) (T:Qu H g h):(Sv H h) ≈ (Qd (-1) (mC H (Sv H g) h)):=by
 have L:=Mq H h;have h0:ev H.4 h=0:=T.2;rw[h0] at L
 have O:(Qa (Qa h H.3) (λ p=>mC H (H.5 p.1) (Qc p.2))) ≈ (mC H (Sv H h) H.2++mC H (Sv H g) h) :=
   lT (Kj _ T.1) (lT (Lm _ _ _) (K9 (Lr H _ _) (Lr H _ _)))
 have U:=lT (lS O) L
 exact Kc (λ φ=>by
  have e:=Kk U φ;rw[Kf,Z4,Kk (K1 H _)] at e
  rw[Z4];grind)
lemma Mj (x:Qb I):(ad H H.2 x) ≈ x :=
 calc ad H H.2 x
     _ ≈ Qa (Qa H.2 H.3) (Ke H x):=Kn H _ _
     _ ≈ Qa (Qh H.2 H.2) (Ke H x):=Kj _ H.13
     _ ≈ mC H (mC H H.2 x) (Sv H H.2):=Li H _ _ _
     _ ≈ mC H x H.2:=Z3 H (Lo H x) (Mn H)
     _ ≈ x:=K1 H x
lemma Nn (g k:Qb I) (W:Qw H g):(ad H g k) ≈ (mC H (mC H g k) (Sv H g)) :=
 lT (Kn H _ _) (lT (Kj _ W.1) (Li H _ _ _))
lemma Mx (u w k x:Qb I):(Qa (Qh u w) (λ p =>
     ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x))) ≈
     (ad H (ad H u k) (ad H w x)) :=
 calc Qa (Qh u w) (λ p =>
       ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x))
     _ ≈ Qa u (λ i=>Qa w (λ j=>ad H (ad H (Qc i) k) (ad H (Qc j) x))):=Lv _ _ _
     _ ≈ Qa u (λ i=>ad H (ad H (Qc i) k) (Qa w (λ j=>ad H (Qc j) x))) :=
         Kd _ (λ i=>lS (Mr H _ _ _))
     _ ≈ Qa u (λ i=>ad H (ad H (Qc i) k) (ad H w x)) :=
         Kd _ (λ i=>Kr H (lR _) (lS (Ky H _ _)))
     _ ≈ ad H (Qa u (λ i=>ad H (Qc i) k)) (ad H w x) :=
         lS (Ld H _ _ _)
     _ ≈ _:=Kr H (lS (Ky H _ _)) (lR _)
lemma Mg (g h:Qb I) (W:Qw H g) (T:Qu H g h) (k x:Qb I):Qf (ad H h x) (Qy (Qj H h x) (Qj H (Qj H (Qj H g x) (Qa g H.5)) h)) ∧ Qf (ad H h (ad H k x)) (addComb (ad H (ad H h k) x) (ad H (Qj H (Qj H g k) (Qa g H.5)) (ad H h x))):=by
 constructor
 . calc ad H h x
       _ ≈ Qa (Qa h H.3) (Ke H x):=Kn H _ _
       _ ≈ Qa (Qh h H.2++Qh g h) (Ke H x):=Kj _ T.1
       _ ≈ Qa (Qh h H.2) (Ke H x)++Qa (Qh g h) (Ke H x) :=
           Lm _ _ _
       _ ≈ mC H (mC H h x) (Sv H H.2)++mC H (mC H g x) (Sv H h) :=
           K9 (Li H _ _ _) (Li H _ _ _)
       _ ≈ mC H h x++Qd (-1) (mC H (mC H (mC H g x) (Sv H g)) h) :=
           K9 (lT (Z3 H (lR _) (Mn H)) (K1 H _)) (lT (Z3 H (lR _) (L9 H g h T)) (lT (La H _ _ _) (K4 _ (lS (Ki H _ _ _)))))
       _=_:=rfl
 . calc ad H h (ad H k x)
       _ ≈ Qa (Qa h H.3) (λ p=>ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x)):=Mp H _ _ _
       _ ≈ Qa (Qh h H.2++Qh g h) (λ p =>
             ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x)) :=
           Kj _ T.1
       _ ≈ Qa (Qh h H.2) (λ p =>
             ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x)) ++
           Qa (Qh g h) (λ p=>ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x)) :=
           Lm _ _ _
       _ ≈ ad H (ad H h k) (ad H H.2 x) ++ ad H (ad H g k) (ad H h x) :=
           K9 (Mx H _ _ _ _) (Mx H _ _ _ _)
       _ ≈ ad H (ad H h k) x ++ ad H (mC H (mC H g k) (Sv H g)) (ad H h x) :=
           K9 (Kr H (lR _) (Mj H x)) (Kr H (Nn H g k W) (lR _))
       _=_:=rfl
lemma L7:(∀ h k x:Qb I, Qf (ad H h (ad H k x)) (ad H (Qj H h k) x)) ∧ (∀ h k x:Qb I, Qf (ad H h (ad H k x)) (Qa (Qa h H.3) (λ p=>ad H (ad H (Qc p.1) k) (ad H (Qc p.2) x)))) ∧ (∀ g h:Qb I,Qw H g->Qu H g h->∀ k x:Qb I, Qf (ad H h x) (Qy (Qj H h x) (Qj H (Qj H (Qj H g x) (Qa g H.5)) h)) ∧ Qf (ad H h (ad H k x)) (addComb (ad H (ad H h k) x) (ad H (Qj H (Qj H g k) (Qa g H.5)) (ad H h x)))) :=
 ⟨Lk H,Mp H,λ g h W T k x=>Mg H g h W T k x⟩
end HC
lemma main_proof:type_of% @OMA.S_mo_152982.main :=
 ⟨λ I _ A=>L4 A,λ I _ A h=>L5 A h,λ q hq V=>L6 q hq V, λ I _ H=>L7 H⟩
end OMA.mo_152982_proof
theorem OMA.solution : type_of% @OMA.S_mo_152982.main := OMA.mo_152982_proof.main_proof
