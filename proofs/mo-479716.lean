import OMAStatements.S_mo_479716
open Classical renaming choose → aI,choose_spec → aJ
open Fin renaming ext → aA,val → aE
open Nat renaming le_of_lt → aB,le_refl → aC,zero_le → aD,add_zero → aF,le_of_eq → aG,le_of_lt_succ → aH
open OMA.S_mo_479716 renaming cofaceInj → Qa,nerve → Qb,NerveSimplex → Qc,forgetDeg → Qd,castHom2 → Qe,forgetDegMap → Qf,MonoMap → Qg,Pseudofunctor → Qh,monoComp → Qi,SemiSimpMap → Qj,IsWeaklyUnitalNerveMap → Qk,SmallCat → Ql,degenEdge → Qm,IsStrictlyUnital → Qn,SimpMap → Qo,IsFreeDegReplacement → Qp,SimpSet → Qq,semiSimpComp → Qr,monoId → Qs,GpdCat → Qt,HasUniqueInnerHornFillers → Qu,SemiSimpSet → Qv,monoInjId → Qw,GpdNatIso → Qx,MonoInj → Qy,simpComp → Qz,codegen0 → Wa
namespace OMA.S_mo_479716
def K3:Qt where
  Obj:=Unit
  Hom _ _:=Bool
  id _:=false
  comp g f:=g || f
  id_comp f:=by cases f<;>rfl
  comp_id f:=by cases f<;>rfl
  comp_assoc h g f:=by cases h<;>cases g<;>cases f<;>rfl
  Hom2 _ _:=Unit
  id2 _:=()
  vcomp _ _:=()
  inv2 _:=()
  vcomp_id _:=rfl
  id_vcomp _:=rfl
  vcomp_assoc _ _ _:=rfl
  vcomp_inv _:=rfl
  inv_vcomp _:=rfl
  hcomp _ _:=()
  hcomp_id _ _:=rfl
  interchange _ _ _ _:=rfl
  hcomp_id_left _:=rfl
  hcomp_id_right _:=rfl
  hcomp_assoc _ _ _:=rfl
def K8 (b:Bool):Qh K3 K3 where
  obj x:=x
  map _:=b
  map2 _:=()
  map2_id _:=rfl
  map2_vcomp _ _:=rfl
  unitIso _:=()
  compIso _ _:=()
  compIso_nat _ _:=rfl
  compIso_assoc _ _ _:=rfl
  unit_left _:=rfl
  unit_right _:=rfl
def Lu:Qx (K8 false) (K8 true) where
  comp1 _:=false
  inv1 _:=false
  left_inv _:=rfl
  right_inv _:=rfl
  nat2 _:=()
  nat2_mod _:=rfl
  nat2_id _:=rfl
  nat2_comp _ _:=rfl
def Ka:Ql where
  Obj:=Unit
  Hom _ _:=Bool
  id _:=false
  comp g f:=g || f
  id_comp f:=by cases f<;>rfl
  comp_id f:=by cases f<;>rfl
  comp_assoc h g f:=by cases h<;>cases g<;>cases f<;>rfl
def Kp (n:Nat):Qc Ka n where
  vtx _:=()
  edge i j _:=decide (i.1<j.1)
  edge_id i:=by simp;rfl
  edge_comp i j k hij hjk:=by
   show (decide (j.1<k.1) || decide (i.1<j.1))=decide (i.1<k.1);by_cases R:i.1<j.1
   . simp[R];omega
   . by_cases S:j.1<k.1
     . simp[R,S];omega
     . simp[R,S];omega
theorem Kv {C:Ql} {n:Nat} (x y:Qc C n) (U:∀ i,x.vtx i=y.vtx i) (he:∀ i j h,HEq (x.edge i j h) (y.edge i j h)):x=y:=by
 cases x with
 | mk v1 e1 i1 c1=>
   cases y with
   | mk v2 e2 i2 c2=>
     have:v1=v2:=funext U;subst this;have:e1=e2:=funext λ i=>funext λ j=>funext λ h=>eq_of_heq (he i j h)
     subst this;rfl
def Lp:Qj (Qd (Qb Ka)) (Qd (Qb Ka)) where
  map n _:=Kp n
  natural f _:=by
   apply Kv
   . intro i;rfl
   . intro i j h;apply heq_of_eq;show decide (i.1<j.1)=decide ((f.toMono.toFun i).val<(f.toMono.toFun j).val);by_cases hij:i.1<j.1
     . have:=f.strictMono i j hij;simp[hij,this]
     . have hC:i.1=j.1:=by omega
       have:i=j:=aA hC;subst this;simp
theorem L1:(∃ (C0 D0:Qt) (P:Qh C0 D0), ¬ Qn P ∧ ∃ Q:Qh C0 D0,Qn Q∧Nonempty (Qx Q P)) ∧ (∃ (C1:Ql) (E:Qj (Qd (Qb C1)) (Qd (Qb C1))), ¬ Qk C1 C1 E ∧ ¬ ∃ G:Qo (Qb C1) (Qb C1),Qf G=E):=by
 refine ⟨⟨K3,K3,K8 true,?_,K8 false,?_,⟨Lu⟩⟩, ⟨Ka,Lp,?_,?_⟩⟩
 . intro h;obtain ⟨e,_⟩:=h ();have e':true=false:=e;exact absurd e' (by decide)
 . intro x;exact ⟨rfl,rfl⟩
 . intro h;obtain ⟨g,R,_⟩:=h (Kp 0);have:(g || true)=false:=R
   cases g<;>exact absurd this (by decide)
 . intro ⟨G,hG⟩
   have:=congrArg (λ F:Qj (Qd (Qb Ka)) (Qd (Qb Ka))=>
     (F.map 1 (Qm (Qb Ka) (Kp 0)):Qc Ka 1).edge
     ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)) hG
   have e1:((Qf G).map 1 (Qm (Qb Ka) (Kp 0)):Qc Ka 1).edge
       ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)=false:=by
     exact (congrArg (λ z:Qc Ka 1=>z.edge ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)) (G.natural Wa (Kp 0))).trans ((G.map 0 (Kp 0)).edge_id _)
   rw[e1] at this;have h':false=true:=this;exact absurd h' (by decide)
def Kr (n:Nat) (a:Fin (n+1)):Qy 0 n where
  toMono:={ toFun:=λ _=>a,mono:=λ _ _ _=>aC _ }
  strictMono:=λ i j h=>absurd h (by have:=i.isLt;have:=j.isLt;omega)
def Kf (n:Nat) (a b:Fin (n+1)) (h:a.1<b.1):Qy 1 n where
  toMono:={ toFun:=λ i=>if i.1=0 then a else b,
              mono:=λ i j hij=>by split<;>split<;>omega }
  strictMono:=λ i j hij=>by
   have:=i.isLt;have:=j.isLt;show (if i.1=0 then a else b).val<(if j.1=0 then a else b).val
   split<;>split<;>omega
def Lq (m n:Nat) (a:Fin (n+1)):Qg m n where
  toFun _:=a
  mono _ _ _:=aC _
theorem Z3 {C:Ql} {n:Nat} (x:Qc C n) {i i' j j':Fin (n+1)} (N:i=i') (I:j=j') (h:i.1<=j.1) (h':i'.1<=j'.1):HEq (x.edge i j h) (x.edge i' j' h'):=by
 subst N;subst I;rfl
theorem Z9 {C:Ql} {n:Nat} {x y:Qc C n} (e:x=y) (i j:Fin (n+1)) (h:i.1<=j.1):HEq (x.edge i j h) (y.edge i j h):=by
 subst e;rfl
theorem Ml {D:Ql} {v:D.Obj} (e:D.Hom v v) (he:D.comp e e=e) (N:IsCatIso D e):e=D.id v:=by
 have ⟨g,O,_⟩:=N
 calc e=D.comp (D.comp g e) e:=by rw[O,D.id_comp]
   _=D.comp g (D.comp e e):=(D.comp_assoc _ _ _).symm
   _=D.id v:=by rw[he,O]
section wu
variable {C D:Ql} (F:Qj (Qd (Qb C)) (Qd (Qb D)))
theorem K1 {n:Nat} (σ:(Qb C).obj n) (i:Fin (n+1)):(F.map n σ).vtx i=(F.map 0 ((Qb C).act (Kr n i).toMono σ)).vtx ⟨0,by decide⟩:=
 (congrArg (λ z:Qc D 0=>z.vtx ⟨0,by decide⟩) (F.natural (Kr n i) σ)).symm
theorem K0 {n:Nat} (σ:(Qb C).obj n) (a b:Fin (n+1)) (h:a.1<b.1):HEq ((F.map n σ).edge a b (aB h)) ((F.map 1 ((Qb C).act (Kf n a b h).toMono σ)).edge ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)):=
 (Z9 (F.natural (Kf n a b h) σ) ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).symm
theorem Mt {D:Ql} {v0 v1 v2 a b:D.Obj} (Bm:D.Hom v0 v1) (Bj:D.Hom v1 v2) (Bk:D.Hom v0 v2) (hc:D.comp Bj Bm=Bk) (e:D.Hom a b) (L:v0=a) (R:v1=a) (hP:v1=b) (S:v2=b) (Br:HEq Bm e) (Bn:HEq Bj e) (Bp:HEq Bk e) (hO:IsCatIso D e):HEq e (D.id a):=by
 subst L;subst R;subst hP;subst S;have a1:=eq_of_heq Br;have a2:=eq_of_heq Bn;have a3:=eq_of_heq Bp;subst a1;subst a3
 rw[a2] at hc;exact heq_of_eq (Ml _ hc hO)
theorem Ls (hw:Qk C D F) (x:(Qb C).obj 0):HEq ((F.map 1 (Qm (Qb C) x)).edge ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)) (D.id ((F.map 1 (Qm (Qb C) x)).vtx ⟨0,by decide⟩)):=by
 let s:(Qb C).obj 2:=(Qb C).act (Lq 2 0 ⟨0,by decide⟩) x
 have I:∀ j:Fin 3,(Qb C).act (Qa j).toMono s=Qm (Qb C) x:=
   λ j=>Kv _ _ (λ _=>rfl) (λ _ _ _=>HEq.rfl)
 have n0:F.map 1 (Qm (Qb C) x)=(Qb D).act (Qa ⟨0,by decide⟩).toMono (F.map 2 s):=
   (congrArg (F.map 1) (I ⟨0,by decide⟩)).symm.trans (F.natural (Qa ⟨0,by decide⟩) s)
 have n1:F.map 1 (Qm (Qb C) x)=(Qb D).act (Qa ⟨1,by decide⟩).toMono (F.map 2 s):=
   (congrArg (F.map 1) (I ⟨1,by decide⟩)).symm.trans (F.natural (Qa ⟨1,by decide⟩) s)
 have n2:F.map 1 (Qm (Qb C) x)=(Qb D).act (Qa ⟨2,by decide⟩).toMono (F.map 2 s):=
   (congrArg (F.map 1) (I ⟨2,by decide⟩)).symm.trans (F.natural (Qa ⟨2,by decide⟩) s)
 let T:Qc D 2:=F.map 2 s
 have v0:T.vtx ⟨0,by decide⟩=(F.map 1 (Qm (Qb C) x)).vtx ⟨0,by decide⟩:=
   (congrArg (λ z:Qc D 1=>z.vtx ⟨0,by decide⟩) n2).symm
 have v1:T.vtx ⟨1,by decide⟩=(F.map 1 (Qm (Qb C) x)).vtx ⟨0,by decide⟩:=
   (congrArg (λ z:Qc D 1=>z.vtx ⟨0,by decide⟩) n0).symm
 have v1':T.vtx ⟨1,by decide⟩=(F.map 1 (Qm (Qb C) x)).vtx ⟨1,by decide⟩:=
   (congrArg (λ z:Qc D 1=>z.vtx ⟨1,by decide⟩) n2).symm
 have v2:T.vtx ⟨2,by decide⟩=(F.map 1 (Qm (Qb C) x)).vtx ⟨1,by decide⟩:=
   (congrArg (λ z:Qc D 1=>z.vtx ⟨1,by decide⟩) n0).symm
 exact Mt (T.edge ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)) (T.edge ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide)) (T.edge ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide)) (T.edge_comp _ _ _ _ _) _ v0 v1 v1' v2 (Z9 n2 ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).symm (Z9 n0 ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).symm (Z9 n1 ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).symm (hw x)
theorem Lg {D:Ql} {a b:D.Obj} (h:a=b):HEq (D.id a) (D.id b):=by subst h;rfl
theorem L9 {C:Ql} {m n:Nat} (σ:(Qb C).obj n) (g g':Qg m n) (h:∀ k,g.toFun k=g'.toFun k):(Qb C).act g σ=(Qb C).act g' σ:=
 Kv _ _ (λ k=>congrArg σ.vtx (h k)) (λ i j _=>Z3 σ (h i) (h j) _ _)
theorem K9 {m n:Nat} (f:Qg m n) (σ:(Qb C).obj n) (i:Fin (m+1)):(F.map m ((Qb C).act f σ)).vtx i=(F.map n σ).vtx (f.toFun i):=
 (K1 F _ i).trans (K1 F σ (f.toFun i)).symm
theorem Mh (hw:Qk C D F) {m n:Nat} (f:Qg m n) (σ:(Qb C).obj n):F.map m ((Qb C).act f σ)=(Qb D).act f (F.map n σ):=by
 apply Kv
 . intro i;exact K9 F f σ i
 . intro i j hij;by_cases e:i.1=j.1
   . have:i=j:=aA e;subst this;rw[(F.map m ((Qb C).act f σ)).edge_id];refine HEq.trans ?_ (heq_of_eq ((F.map n σ).edge_id (f.toFun i)).symm)
     exact Lg (K9 F f σ i)
   . have hu:i.1<j.1:=by omega
     refine (K0 F _ i j hu).trans ?_;by_cases e2:(f.toFun i).val<(f.toFun j).val
     . have hc:(Qb C).act (Kf m i j hu).toMono ((Qb C).act f σ) =
           (Qb C).act (Kf n (f.toFun i) (f.toFun j) e2).toMono σ:=
         L9 σ (Qi f (Kf m i j hu).toMono) (Kf n (f.toFun i) (f.toFun j) e2).toMono (λ k=>by
           show f.toFun (if k.1=0 then i else j)=(if k.1=0 then f.toFun i else f.toFun j)
           split<;>rfl)
       refine (Z9 (congrArg (F.map 1) hc) ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).trans ?_
       exact (K0 F σ _ _ e2).symm
     . have hI:f.toFun i=f.toFun j:=aA (by have:=f.mono i j (aB hu);omega)
       let y:(Qb C).obj 0:=(Qb C).act (Kr n (f.toFun i)).toMono σ
       have hc:(Qb C).act (Kf m i j hu).toMono ((Qb C).act f σ)=Qm (Qb C) y:=
         L9 σ (Qi f (Kf m i j hu).toMono) (Qi (Kr n (f.toFun i)).toMono Wa) (λ k=>by
           show f.toFun (if k.1=0 then i else j)=f.toFun i
           split
           . rfl
           . exact hI.symm)
       refine (Z9 (congrArg (F.map 1) hc) ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)).trans ?_
       refine (Ls F hw y).trans ?_
       have U:(F.map 1 (Qm (Qb C) y)).vtx ⟨0,by decide⟩=(F.map n σ).vtx (f.toFun i):=
         (K9 F Wa y ⟨0,by decide⟩).trans (K9 F (Kr n (f.toFun i)).toMono σ ⟨0,by decide⟩)
       refine (Lg U).trans ?_;refine (heq_of_eq ((F.map n σ).edge_id (f.toFun i)).symm).trans ?_;exact Z3 (F.map n σ) rfl hI _ _
theorem Mg (hw:Qk C D F):∃ G:Qo (Qb C) (Qb D), Qf G=F ∧ ∀ G':Qo (Qb C) (Qb D),Qf G'=F->G'=G:=by
 refine ⟨⟨F.map,λ f σ=>Mh F hw f σ⟩,rfl,λ G' hQ=> ?_⟩
 cases G' with
 | mk mp nt=>
   cases hQ
   rfl
variable {C:Ql}
theorem Ma {x x' y y' z z':C.Obj} (hx:x=x') (hy:y=y') (hz:z=z') (f:C.Hom x y) (f':C.Hom x' y') (g:C.Hom y z) (g':C.Hom y' z') (J:HEq f f') (O:HEq g g'):HEq (C.comp g f) (C.comp g' f'):=by
 subst hx;subst hy;subst hz;rw[eq_of_heq J,eq_of_heq O]
theorem Lo {n:Nat} (x y:Qc C n) (U:∀ i,x.vtx i=y.vtx i) (hs:∀ (a:Nat) (h:a+1<n+1), HEq (x.edge ⟨a,by omega⟩ ⟨a+1,h⟩ (by simp)) (y.edge ⟨a,by omega⟩ ⟨a+1,h⟩ (by simp))):x=y:=by
 apply Kv x y U
 have key:∀ (d:Nat) (i j:Fin (n+1)) (h:i.1<=j.1),j.1=i.1+d ->
     HEq (x.edge i j h) (y.edge i j h):=by
   intro d
   induction d with
   | zero=>
     intro i j h I;have:j=i:=aA (by omega)
     subst this;rw[x.edge_id,y.edge_id];exact Lg (U _)
   | succ d ih=>
     intro i j h I;let m:Fin (n+1):=⟨i.1+d,by omega⟩
     have R:i.1<=m.1:=by simp[m]
     have S:m.1<=j.1:=by simp[m];omega
     rw[<- x.edge_comp i m j R S,<- y.edge_comp i m j R S];have e1:=ih i m R rfl
     have e2:HEq (x.edge m j S) (y.edge m j S):=by
      have hB:j=⟨i.1+d+1,by omega⟩:=aA (by simp;omega)
      exact (Z3 x rfl hB _ _).trans ((hs (i.1+d) (by omega)).trans (Z3 y rfl hB.symm _ _))
     exact Ma (U i) (U m) (U j) _ _ _ _ e1 e2
 intro i j h;exact key (j.1-i.1) i j h (by omega)
def Lc {m:Nat} (x:Qc C m) (v:C.Obj):Fin (m+2)->C.Obj
 | ⟨0,_⟩=>v
 | ⟨a+1,h⟩=>x.vtx ⟨a,by omega⟩
def Lr {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)):(i j:Fin (m+2))->i.1<=j.1->C.Hom (Lc x v i) (Lc x v j)
  | ⟨0,_⟩,⟨0,_⟩,_=>C.id v
  | ⟨0,_⟩,⟨b+1,hb⟩,_=>C.comp (x.edge ⟨0,by omega⟩ ⟨b,by omega⟩ (aD _)) c
  | ⟨_+1,_⟩,⟨0,_⟩,h=>absurd h (Nat.not_succ_le_zero _)
  | ⟨a+1,ha⟩,⟨b+1,hb⟩,h=>x.edge ⟨a,by omega⟩ ⟨b,by omega⟩ (by simp at h;exact h)
def Kt {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)):Qc C (m+1) where
  vtx:=Lc x v
  edge:=Lr x v c
  edge_id i:=by
   rcases i with ⟨_|a,ha⟩
   . rfl
   . exact x.edge_id _
  edge_comp i j k hij hjk:=by
   rcases i with ⟨_|a,ha⟩<;>rcases j with ⟨_|b,hb⟩<;>rcases k with ⟨_|c',hc⟩
   . exact C.id_comp _
   . exact C.comp_id _
   . simp at hjk
   . show C.comp (x.edge _ _ _) (C.comp (x.edge _ _ _) c)=C.comp (x.edge _ _ _) c;rw[C.comp_assoc,x.edge_comp]
   . simp at hij
   . simp at hij
   . simp at hjk
   . exact x.edge_comp _ _ _ _ _
theorem Z6 {n:Nat} (j:Fin (n+2)) (i:Fin (n+1)):((Qa j).toMono.toFun i).val=if i.1<j.1 then i.1 else i.1+1:=by
 show (if h:i.1<j.1 then (⟨i.1,_⟩:Fin (n+2)) else ⟨i.1+1,_⟩).val=_
 split<;>rfl
theorem L3 {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)) (i:Fin (m+2)) (p:Nat) (V:i.1=p+1) :
    (Kt x v c).vtx i=x.vtx ⟨p,by have:=i.isLt;omega⟩:=by
  rcases i with ⟨iv,hD⟩;simp only at V;subst V;rfl
theorem Mk {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)) (i:Fin (m+2)) (V:i.1=0):(Kt x v c).vtx i=v:=by
  rcases i with ⟨iv,hD⟩;simp only at V;subst V;rfl
theorem L7 {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)) (i j:Fin (m+2)) (h:i.1<=j.1) (p q:Nat) (V:i.1=p+1) (hq:j.1=q+1):HEq ((Kt x v c).edge i j h)
      (x.edge ⟨p,by have:=i.isLt;omega⟩ ⟨q,by have:=j.isLt;omega⟩
        (by show p<=q;omega)):=by
  rcases i with ⟨iv,hD⟩;rcases j with ⟨jv,hB⟩;simp only at V hq;subst V;subst hq;rfl
theorem L6 {m:Nat} (x:Qc C m) (v:C.Obj) (c:C.Hom v (x.vtx ⟨0,by omega⟩)) (i j:Fin (m+2)) (h:i.1<=j.1) (q:Nat) (V:i.1=0) (hq:j.1=q+1):HEq ((Kt x v c).edge i j h)
      (C.comp (x.edge ⟨0,by omega⟩ ⟨q,by have:=j.isLt;omega⟩ (aD _)) c):=by
  rcases i with ⟨iv,hD⟩;rcases j with ⟨jv,hB⟩;simp only at V hq;subst V;subst hq;rfl
theorem Mx {n:Nat} (τ τ':(Qb C).obj (n+2)) (L:(Qb C).act (Qa ⟨0,by omega⟩).toMono τ=(Qb C).act (Qa ⟨0,by omega⟩).toMono τ') (W:(Qb C).act (Qa ⟨n+2,by omega⟩).toMono τ=(Qb C).act (Qa ⟨n+2,by omega⟩).toMono τ'):τ=τ':=by
 have vN:∀ a:Fin (n+2),τ.vtx ((Qa ⟨n+2,by omega⟩).toMono.toFun a) =
     τ'.vtx ((Qa ⟨n+2,by omega⟩).toMono.toFun a):=
   λ a=>congrArg (λ z:Qc C (n+1)=>z.vtx a) W
 have v0:∀ a:Fin (n+2),τ.vtx ((Qa ⟨0,by omega⟩).toMono.toFun a) =
     τ'.vtx ((Qa ⟨0,by omega⟩).toMono.toFun a):=
   λ a=>congrArg (λ z:Qc C (n+1)=>z.vtx a) L
 apply Lo
 . intro i;by_cases N:i.1=0
   . have:=vN ⟨i.1,by omega⟩
     have e:(Qa ⟨n+2,by omega⟩).toMono.toFun ⟨i.1,by omega⟩=i:=
       aA (by rw[Z6];simp<;>omega)
     rw[e] at this;exact this
   . have:=v0 ⟨i.1-1,by omega⟩
     have e:(Qa ⟨0,by omega⟩).toMono.toFun ⟨i.1-1,by omega⟩=i:=
       aA (by rw[Z6];simp<;>omega)
     rw[e] at this;exact this
 . intro a ha;by_cases h:a=0
   . subst h;have:=Z9 W ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
     exact (Z3 τ (aA (by rw[Z6];simp)) (aA (by rw[Z6];simp<;>omega)) _ _).trans (this.trans (Z3 τ' (aA (by rw[Z6];simp)) (aA (by rw[Z6];simp<;>omega)) _ _).symm)
   . have:=Z9 L ⟨a-1,by omega⟩ ⟨a,by omega⟩ (by simp<;>omega)
     exact (Z3 τ (aA (by rw[Z6];simp<;>omega)) (aA (by rw[Z6];simp)) _ _).trans (this.trans (Z3 τ' (aA (by rw[Z6];simp<;>omega)) (aA (by rw[Z6];simp)) _ _).symm)
def Lv {x x' y y':C.Obj} (hx:x=x') (hy:y=y') (f:C.Hom x y):C.Hom x' y':=by subst hx;subst hy;exact f
theorem L5 {x x' y y':C.Obj} (hx:x=x') (hy:y=y') (f:C.Hom x y):HEq (Lv hx hy f) f:=by
 subst hx;subst hy;rfl
theorem K4 {n:Nat} {X Y:(Qb C).obj (n+1)} {a b:Fin (n+2)} (e:(Qb C).act (Qa a).toMono X=(Qb C).act (Qa b).toMono Y) (i:Fin (n+1)) (p q:Fin (n+2)) (V:(Qa a).toMono.toFun i=p) (hq:(Qa b).toMono.toFun i=q):X.vtx p=Y.vtx q:=by
 have:=congrArg (λ z:Qc C n=>z.vtx i) e
 rw[<- V,<- hq];exact this
theorem K5 {n:Nat} {X Y:(Qb C).obj (n+1)} {a b:Fin (n+2)} (e:(Qb C).act (Qa a).toMono X=(Qb C).act (Qa b).toMono Y) (i j:Fin (n+1)) (h:i.1<=j.1) (p q p' q':Fin (n+2)) (V:(Qa a).toMono.toFun i=p) (hq:(Qa a).toMono.toFun j=q) (hR:(Qa b).toMono.toFun i=p') (hS:(Qa b).toMono.toFun j=q') (R:p.1<=q.1) (S:p'.1<=q'.1):HEq (X.edge p q R) (Y.edge p' q' S):=
 (Z3 X V.symm hq.symm _ _).trans ((Z9 e i j h).trans (Z3 Y hR hS _ _))
end wu
theorem Z5 {n:Nat} (j:Fin (n+2)) (i:Fin (n+1)) (q:Fin (n+2)) (h:(if i.1<j.1 then i.1 else i.1+1)=q.1):(Qa j).toMono.toFun i=q:=
 aA ((Z6 j i).trans h)
theorem Mf (C:Ql):Qu (Qb C):=by
 intro n k hU hV horn compat;have ne0:(⟨0,by omega⟩:Fin (n+3))≠k:=λ e=>by have:=congrArg aE e;simp at this;omega
 have neN:(⟨n+2,by omega⟩:Fin (n+3))≠k:=λ e=>by have:=congrArg aE e;simp at this;omega
 let L:(Qb C).obj (n+1):=horn ⟨0,by omega⟩ ne0
 let W:(Qb C).obj (n+1):=horn ⟨n+2,by omega⟩ neN
 have hn:∀ (j j':Fin (n+3)) (e:j=j') (I:j≠k) (hJ:j'≠k),horn j I=horn j' hJ:=by intro j j' e I hJ;subst e;rfl
 have cN:(Qb C).act (Qa (⟨0,by omega⟩:Fin (n+2))).toMono W =
     (Qb C).act (Qa (⟨n+1,by omega⟩:Fin (n+2))).toMono L:=
   compat ⟨0,by omega⟩ ⟨n+2,by omega⟩ ne0 neN (by simp)
 have hK:W.vtx ⟨1,by omega⟩=L.vtx ⟨0,by omega⟩:=
   K4 cN ⟨0,by omega⟩ _ _ (Z5 _ _ _ (by split<;>(try simp_all)<;>omega)) (Z5 _ _ _ (by split<;>(try simp_all)<;>omega))
 let v:=W.vtx ⟨0,by omega⟩
 let c:C.Hom v (L.vtx ⟨0,by omega⟩):=Lv rfl hK (W.edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp))
 let τ:Qc C (n+2):=Kt L v c
 have faces:∀ (j:Fin (n+3)) (I:j≠k),(Qb C).act (Qa j).toMono τ=horn j I:=by
  intro j I;by_cases j0:j.1=0
  . rw[hn j ⟨0,by omega⟩ (aA j0) I ne0]
    apply Lo
    . intro i;have h:=Z6 j i;exact L3 L v c _ i.1 (by split at h<;>omega)
    . intro a ha;have R:=Z6 j ⟨a,by omega⟩
      have S:=Z6 j ⟨a+1,ha⟩
      exact L7 L v c _ _ _ a (a+1) (by split at R<;>simp at R<;>omega) (by split at S<;>simp at S<;>omega)
  . have jpos:1<=j.1:=by omega
    have c0j:(Qb C).act (Qa (⟨0,by omega⟩:Fin (n+2))).toMono (horn j I) =
        (Qb C).act (Qa (⟨j.1-1,by omega⟩:Fin (n+2))).toMono L:=
      compat ⟨0,by omega⟩ j ne0 I (by simp<;>omega)
    have hT:(horn j I).vtx ⟨0,by omega⟩=v:=by
     by_cases jN:j.1=n+2
     . rw[hn j ⟨n+2,by omega⟩ (aA jN) I neN]
     . have cjN:(Qb C).act (Qa (⟨j.1,by omega⟩:Fin (n+2))).toMono W =
           (Qb C).act (Qa (⟨n+1,by omega⟩:Fin (n+2))).toMono (horn j I):=
         compat j ⟨n+2,by omega⟩ I neN (by simp<;>omega)
       exact (K4 cjN ⟨0,by omega⟩ (⟨0,by omega⟩:Fin (n+2)) (⟨0,by omega⟩:Fin (n+2)) (Z5 _ _ _ (by split<;>(try simp_all)<;>omega)) (Z5 _ _ _ (by split<;>(try simp_all)<;>omega))).symm
    apply Lo
    . intro i;have hE:=Z6 j i;by_cases i0:i.1=0
      . refine (Mk L v c _ (by split at hE<;>omega)).trans ?_
        rw[<- hT];exact congrArg (horn j I).vtx (aA i0.symm)
      . refine (L3 L v c _ (((Qa j).toMono.toFun i).val-1) (by split at hE<;>omega)).trans ?_
        have e:=K4 c0j ⟨i.1-1,by omega⟩ i
          ((Qa (⟨j.1-1,by omega⟩:Fin (n+2))).toMono.toFun ⟨i.1-1,by omega⟩)
          (Z5 _ _ _ (by
           show (if i.1-1<0 then i.1-1 else i.1-1+1)=i.1
           rw[if_neg (by omega)];omega)) rfl
        rw[e];have ho:=Z6 (⟨j.1-1,by omega⟩:Fin (n+2)) ⟨i.1-1,by omega⟩
        exact congrArg L.vtx (aA (by simp only at ho ⊢;split at hE<;>split at ho<;>omega))
    . intro a ha;by_cases a0:a=0
      . subst a0;have hW:=Z6 j ⟨0,by omega⟩
        have hA:=Z6 j ⟨1,by omega⟩
        by_cases j1:j.1=1
        . have n1:1<=n:=by
            have:k.1≠1:=λ e=>I (aA (by omega))
            omega
          have hF:(⟨1,by omega⟩:Fin (n+3))≠k:=
            λ e=>I (aA (by have:=congrArg aE e;simp at this;omega))
          have c1N:(Qb C).act (Qa (⟨1,by omega⟩:Fin (n+2))).toMono W =
              (Qb C).act (Qa (⟨n+1,by omega⟩:Fin (n+2))).toMono (horn ⟨1,by omega⟩ hF):=
            compat ⟨1,by omega⟩ ⟨n+2,by omega⟩ hF neN (by simp<;>omega)
          refine (L6 L v c _ _ _ 1 (by rw[Z6];split<;>rename_i hh<;>(try simp only at hh ⊢)<;>omega) (by rw[Z6];split<;>rename_i hh<;>(try simp only at hh ⊢)<;>omega)).trans ?_
          have hz:L.vtx ⟨1,by omega⟩=W.vtx ⟨2,by omega⟩:=
            (K4 cN ⟨1,by omega⟩ (⟨2,by omega⟩:Fin (n+2)) (⟨1,by omega⟩:Fin (n+2)) (Z5 _ _ _ (by show (if 1<0 then 1 else 1+1)=2;rfl)) (Z5 _ _ _ (by show (if 1<n+1 then 1 else 1+1)=1;rw[if_pos (by omega)]))).symm
          have g12:HEq (L.edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)) (W.edge ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp)):=
            (K5 cN ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) (⟨1,by omega⟩:Fin (n+2)) (⟨2,by omega⟩:Fin (n+2)) (⟨0,by omega⟩:Fin (n+2)) (⟨1,by omega⟩:Fin (n+2)) (Z5 _ _ _ (by show (if 0<0 then 0 else 0+1)=1;rfl)) (Z5 _ _ _ (by show (if 1<0 then 1 else 1+1)=2;rfl)) (Z5 _ _ _ (by show (if 0<n+1 then 0 else 0+1)=0;rw[if_pos (by omega)])) (Z5 _ _ _ (by show (if 1<n+1 then 1 else 1+1)=1;rw[if_pos (by omega)])) (by simp) (by simp)).symm
          refine (Ma rfl hK.symm hz c (W.edge ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)) _ _ (L5 _ _ _) g12).trans ?_
          rw[W.edge_comp]
          refine (K5 c1N ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) (⟨0,by omega⟩:Fin (n+2)) (⟨2,by omega⟩:Fin (n+2)) (⟨0,by omega⟩:Fin (n+2)) (⟨1,by omega⟩:Fin (n+2)) (Z5 _ _ _ (by show (if 0<1 then 0 else 0+1)=0;rfl)) (Z5 _ _ _ (by show (if 1<1 then 1 else 1+1)=2;rfl)) (Z5 _ _ _ (by show (if 0<n+1 then 0 else 0+1)=0;rw[if_pos (by omega)])) (Z5 _ _ _ (by show (if 1<n+1 then 1 else 1+1)=1;rw[if_pos (by omega)])) (by simp) (by simp)).trans ?_
          exact Z9 (hn _ j (aA j1.symm) hF I) _ _ _
        . have j2:2<=j.1:=by omega
          refine (L6 L v c _ _ _ 0 (by rw[Z6];split<;>rename_i hh<;>(try simp only at hh ⊢)<;>omega) (by rw[Z6];split<;>rename_i hh<;>(try simp only at hh ⊢)<;>omega)).trans ?_
          refine (heq_of_eq (show C.comp (L.edge ⟨0,by omega⟩ ⟨0,by omega⟩ (aD _)) c=c by rw[L.edge_id,C.id_comp])).trans ?_
          refine (L5 _ _ _).trans ?_;by_cases jN:j.1=n+2
          . exact Z9 (hn ⟨n+2,by omega⟩ j (aA jN.symm) neN I) _ _ _
          . have cjN:(Qb C).act (Qa (⟨j.1,by omega⟩:Fin (n+2))).toMono W =
                (Qb C).act (Qa (⟨n+1,by omega⟩:Fin (n+2))).toMono (horn j I):=
              compat j ⟨n+2,by omega⟩ I neN (by simp<;>omega)
            exact K5 cjN ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp) (⟨0,by omega⟩:Fin (n+2)) (⟨1,by omega⟩:Fin (n+2)) (⟨0,by omega⟩:Fin (n+2)) (⟨1,by omega⟩:Fin (n+2)) (Z5 _ _ _ (by show (if 0<j.1 then 0 else 0+1)=0;rw[if_pos (by omega)])) (Z5 _ _ _ (by show (if 1<j.1 then 1 else 1+1)=1;rw[if_pos (by omega)])) (Z5 _ _ _ (by show (if 0<n+1 then 0 else 0+1)=0;rw[if_pos (by omega)])) (Z5 _ _ _ (by show (if 1<n+1 then 1 else 1+1)=1;rw[if_pos (by omega)])) (by simp) (by simp)
      . have hA:=Z6 j ⟨a,by omega⟩
        have ho:=Z6 j ⟨a+1,ha⟩
        refine (L7 L v c _ _ _ (((Qa j).toMono.toFun ⟨a,by omega⟩).val-1) (((Qa j).toMono.toFun ⟨a+1,ha⟩).val-1) (by split at hA<;>simp at hA<;>omega) (by split at ho<;>simp at ho<;>omega)).trans ?_
        have e:=K5 c0j ⟨a-1,by omega⟩ ⟨a,by omega⟩ (by simp<;>omega) ⟨a,by omega⟩ ⟨a+1,by omega⟩
          ((Qa (⟨j.1-1,by omega⟩:Fin (n+2))).toMono.toFun ⟨a-1,by omega⟩)
          ((Qa (⟨j.1-1,by omega⟩:Fin (n+2))).toMono.toFun ⟨a,by omega⟩)
          (Z5 _ _ _ (by
           show (if a-1<0 then a-1 else a-1+1)=a
           rw[if_neg (by omega)];omega))
          (Z5 _ _ _ (by
           show (if a<0 then a else a+1)=a+1
           rw[if_neg (by omega)])) rfl rfl (by simp)
          ((Qa (⟨j.1-1,by omega⟩:Fin (n+2))).toMono.mono _ _ (by simp<;>omega))
        refine HEq.trans ?_ e.symm;have hL:=Z6 (⟨j.1-1,by omega⟩:Fin (n+2)) ⟨a-1,by omega⟩
        have hM:=Z6 (⟨j.1-1,by omega⟩:Fin (n+2)) ⟨a,by omega⟩
        exact Z3 L (aA (by simp only at hA hL ⊢;split at hA<;>split at hL<;>omega)) (aA (by simp only at ho hM ⊢;split at ho<;>split at hM<;>omega)) _ _
 refine ⟨τ,faces,λ τ' h'=>Mx τ' τ ?_ ?_⟩
 . rw[h' _ ne0,faces _ ne0]
 . rw[h' _ neN,faces _ neN]
section fact
def Z2 {m k:Nat} (g:Qg m k) (i:Nat):Nat:=
 if h:i < m+1 then (g.toFun ⟨i,h⟩).val else 0
theorem Ki {m k:Nat} (g:Qg m k) (i:Fin (m+1)):Z2 g i.1=(g.toFun i).val:=by unfold Z2;rw[dif_pos i.isLt]
theorem Li {m k:Nat} (g:Qg m k) (i i':Nat) (h:i<=i') (ht:i' < m+1):Z2 g i<=Z2 g i':=by
 unfold Z2;rw[dif_pos (by omega),dif_pos ht]
 exact g.mono _ _ h
def Z1 {m k:Nat} (g:Qg m k):Nat->Nat
 | 0=>0
 | i+1=>Z1 g i+(if Z2 g i<Z2 g (i+1) then 1 else 0)
theorem Lj {m k:Nat} (g:Qg m k) (i:Nat):Z1 g (i+1)=Z1 g i+(if Z2 g i<Z2 g (i+1) then 1 else 0):=rfl
theorem L2 {m k:Nat} (g:Qg m k) (i:Nat):∀ (d:Nat),i+d < m+1->(Z1 g (i+d)=Z1 g i↔Z2 g i=Z2 g (i+d)) ∧ (Z1 g i<Z1 g (i+d)↔Z2 g i<Z2 g (i+d)):=by
 intro d
 induction d with
 | zero=>intro _;simp only[aF];simp
 | succ d ih=>
   intro h;have ⟨ih1,ih2⟩:=ih (by omega)
   rw[show i+(d+1)=(i+d)+1 by omega,Lj]
   have m1:=Li g i (i+d) (by omega) (by omega)
   have m2:=Li g (i+d) (i+d+1) (by omega) (by omega)
   by_cases I:Z2 g (i+d)<Z2 g (i+d+1)
   . rw[if_pos I];by_cases e:Z1 g (i+d)=Z1 g i
     . have:=ih1.1 e;omega
     . have:=ih2.2 (by have:=mt ih1.2 e;omega);omega
   . rw[if_neg I,aF];by_cases e:Z1 g (i+d)=Z1 g i
     . have:=ih1.1 e;omega
     . have:=ih2.1 (by
         have:Z1 g i<=Z1 g (i+d):=by
          by_cases q:Z2 g i<Z2 g (i+d)
          . exact aB (ih2.2 q)
          . have:=ih1.2 (by omega);omega
         omega)
       omega
theorem Ln {m k:Nat} (g:Qg m k) (i i':Nat) (h:i<=i') (ht:i' < m+1):Z1 g i=Z1 g i'↔Z2 g i=Z2 g i':=by
 have:=(L2 g i (i'-i) (by omega)).1
 rw[show i+(i'-i)=i' by omega] at this
 exact ⟨λ e=>this.1 e.symm,λ e=>(this.2 e).symm⟩
theorem Mb {m k:Nat} (g:Qg m k) (i i':Nat) (h:i<=i') (ht:i' < m+1):Z1 g i<Z1 g i'↔Z2 g i<Z2 g i':=by
 have:=(L2 g i (i'-i) (by omega)).2
 rw[show i+(i'-i)=i' by omega] at this
 exact this
theorem Ll {m k:Nat} (g:Qg m k) (i i':Nat) (h:i<=i') (ht:i' < m+1):Z1 g i<=Z1 g i':=by
 by_cases q:Z2 g i<Z2 g i'
 . exact aB ((Mb g i i' h ht).2 q)
 . have:=Li g i i' h ht;exact aG ((Ln g i i' h ht).2 (by omega))
theorem Mn {m k:Nat} (g:Qg m k) (i:Nat):Z1 g (i+1)<=Z1 g i+1:=by rw[Lj];split<;>omega
theorem L4 {m k:Nat} (g:Qg m k):Z1 g 0=0:=rfl
theorem Me {m k:Nat} (g:Qg m k):∀ (i r:Nat),r<=Z1 g i->∃ i'≤i,Z1 g i'=r:=by
 intro i
 induction i with
 | zero=>intro r hr;exact ⟨0,aC _,by rw[L4] at hr ⊢;omega⟩
 | succ i ih=>
   intro r hr;by_cases h:r<=Z1 g i
   . obtain ⟨i',R,S⟩:=ih r h;exact ⟨i',by omega,S⟩
   . have:=Mn g i;exact ⟨i+1,aC _,by omega⟩
def Kl {m k:Nat} (g:Qg m k):Nat:=Z1 g m
def Kb {m k:Nat} (g:Qg m k):Qg m (Kl g) where
  toFun i:=⟨Z1 g i.1,Nat.lt_succ_of_le (Ll g i.1 m (aH i.isLt) (Nat.lt_succ_self m))⟩
  mono i j h:=Ll g i.1 j.1 h j.isLt
def Kg {m l:Nat} (e:Qg m l):Prop:=∀ r:Fin (l+1),∃ i,e.toFun i=r
theorem Kw {m k:Nat} (g:Qg m k):Kg (Kb g):=by intro r;obtain ⟨i,N,hr⟩:=Me g m r.1 (aH r.isLt);exact ⟨⟨i,by omega⟩,aA hr⟩
noncomputable def Ku {m k:Nat} (g:Qg m k) (r:Fin (Kl g+1)):Fin (m+1):=
 aI (Kw g r)
theorem Z7 {m k:Nat} (g:Qg m k) (r:Fin (Kl g+1)):Z1 g (Ku g r).val=r.1:=
 congrArg aE (aJ (Kw g r))
theorem K7 {m k:Nat} (g:Qg m k) (a b:Fin (m+1)):(Z1 g a.1=Z1 g b.1->Z2 g a.1=Z2 g b.1) ∧ (Z1 g a.1<Z1 g b.1->Z2 g a.1<Z2 g b.1):=by
 constructor
 . intro e;by_cases h:a.1<=b.1
   . exact (Ln g _ _ h b.isLt).1 e
   . exact ((Ln g _ _ (by omega) a.isLt).1 e.symm).symm
 . intro e;by_cases h:a.1<=b.1
   . exact (Mb g _ _ h b.isLt).1 e
   . have:=Ll g b.1 a.1 (by omega) a.isLt
     omega
noncomputable def Kc {m k:Nat} (g:Qg m k):Qy (Kl g) k where
  toMono:={ toFun:=λ r=>g.toFun (Ku g r),
              mono:=λ r r' h=>by
               rw[<- Ki,<- Ki];by_cases e:r.1=r'.1
               . exact aG ((K7 g _ _).1 (by rw[Z7,Z7];exact e))
               . exact aB ((K7 g _ _).2 (by rw[Z7,Z7];omega)) }
  strictMono r r' h:=by show (g.toFun _).val<(g.toFun _).val;rw[<- Ki,<- Ki];exact (K7 g _ _).2 (by rw[Z7,Z7];exact h)
theorem Ld {m k:Nat} (g:Qg m k) (i:Fin (m+1)):(Kc g).toMono.toFun ((Kb g).toFun i)=g.toFun i:=by
 apply aA;show (g.toFun (Ku g _)).val=_;rw[<- Ki,<- Ki];apply (K7 g _ _).1;rw[Z7];rfl
theorem Kx {m k l':Nat} (g:Qg m k) (e:Qg m l') (he:Kg e) (d:Qy l' k) (h:∀ i,d.toMono.toFun (e.toFun i)=g.toFun i):(∀ i,(e.toFun i).val=Z1 g i.1)∧l'=Kl g:=by
 have step:∀ (i:Nat) (N:i+1 < m+1),
     (e.toFun ⟨i+1,N⟩).val=(e.toFun ⟨i,by omega⟩).val + (if Z2 g i<Z2 g (i+1) then 1 else 0):=by
   intro i N;have m1:=e.mono ⟨i,by omega⟩ ⟨i+1,N⟩ (by simp)
   have le1:(e.toFun ⟨i+1,N⟩).val<=(e.toFun ⟨i,by omega⟩).val+1:=by
    apply Classical.byContradiction;intro hc;have ⟨j,I⟩:=he ⟨(e.toFun ⟨i,by omega⟩).val+1,by have:=(e.toFun ⟨i+1,N⟩).isLt;omega⟩
    by_cases hC:j.1<=i
    . have:=e.mono j ⟨i,by omega⟩ hC
      rw[I] at this;simp at this;omega
    . have:=e.mono ⟨i+1,N⟩ j (by simp;omega)
      rw[I] at this;simp at this;omega
   have g1:=Ki g ⟨i,by omega⟩
   have g2:=Ki g ⟨i+1,N⟩;simp only at g1 g2;rw[g1,g2,<- h,<- h];by_cases q:(e.toFun ⟨i,by omega⟩).val<(e.toFun ⟨i+1,N⟩).val
   . rw[if_pos (d.strictMono _ _ q)];omega
   . have eq:e.toFun ⟨i,by omega⟩=e.toFun ⟨i+1,N⟩:=aA (by omega)
     rw[eq,if_neg (Nat.lt_irrefl _)];omega
 have ev:∀ (i:Nat) (N:i < m+1),(e.toFun ⟨i,N⟩).val=Z1 g i:=by
  intro i
  induction i with
  | zero=>
    intro N;have ⟨j,I⟩:=he ⟨0,by omega⟩
    have S:=e.mono ⟨0,N⟩ j (aD _);rw[I] at S;rw[L4];exact Nat.le_zero.mp S
  | succ i ih=>intro N;rw[step i N,ih (by omega),Lj]
 refine ⟨λ i=>ev i.1 i.isLt,?_⟩
 have ⟨j,I⟩:=he ⟨l',by omega⟩
 have:=e.mono j ⟨m,by omega⟩ (by simp;omega)
 rw[I] at this;have hm:=ev m (by omega)
 have:=(e.toFun ⟨m,by omega⟩).isLt
 unfold Kl;simp at *
 omega
variable (A:Qv)
abbrev Ko (n:Nat):Type:=Σ k:Nat,{σ:Qg n k // Kg σ} × A.obj k
theorem K6 {n k k':Nat} (σ:{σ:Qg n k // Kg σ}) (σ':{σ:Qg n k' // Kg σ}) (a:A.obj k) (a':A.obj k') (hk:k=k') (hσ:∀ i,(σ.1.toFun i).val=(σ'.1.toFun i).val) (ha:HEq a a'):(⟨k,σ,a⟩:Ko A n)=⟨k',σ',a'⟩:=by
 subst hk
 have:σ=σ':=by
  obtain ⟨⟨f,fm⟩,fs⟩:=σ;obtain ⟨⟨f',fm'⟩,fs'⟩:=σ';have:f=f':=funext λ i=>aA (hσ i)
  subst this;rfl
 subst this;rw[eq_of_heq ha]
theorem Mm {l l' k:Nat} (hl:l=l') (d:Qy l k) (d':Qy l' k) (hd:∀ r:Fin (l+1),(d.toMono.toFun r).val=(d'.toMono.toFun ⟨r.1,by omega⟩).val) (a:A.obj k):HEq (A.actInj d a) (A.actInj d' a):=by
 subst hl
 have:d=d':=by
  obtain ⟨⟨f,fm⟩,fs⟩:=d;obtain ⟨⟨f',fm'⟩,fs'⟩:=d';have:f=f':=funext λ r=>aA (hd r)
  subst this;rfl
 rw[this]
theorem La {m k l':Nat} (g:Qg m k) (e:Qg m l') (he:Kg e) (d:Qy l' k) (h:∀ i,d.toMono.toFun (e.toFun i)=g.toFun i) (a:A.obj k):HEq (A.actInj (Kc g) a) (A.actInj d a):=by
 obtain ⟨U,hl⟩:=Kx g e he d h;apply Mm A hl.symm;intro r
 have ei:e.toFun (Ku g r)=⟨r.1,by omega⟩:=
   aA (by rw[U,Z7])
 show (g.toFun (Ku g r)).val=_;rw[<- ei,h]
noncomputable def Ks {n m:Nat} (f:Qg m n) (x:Ko A n):Ko A m:=
 ⟨Kl (Qi x.2.1.1 f),⟨Kb _,Kw _⟩,A.actInj (Kc (Qi x.2.1.1 f)) x.2.2⟩
theorem Mi {n:Nat} (x:Ko A n):Ks A (Qs n) x=x:=by
 obtain ⟨k,σ,a⟩:=x;have J:∀ i,(Qw k).toMono.toFun (σ.1.toFun i)=(Qi σ.1 (Qs n)).toFun i:=λ _=>rfl
 obtain ⟨U,hl⟩:=Kx (Qi σ.1 (Qs n)) σ.1 σ.2 (Qw k) J;apply K6 A _ _ _ _ hl.symm
 . intro i;exact (U i).symm
 . refine (La A _ σ.1 σ.2 (Qw k) J a).trans ?_;rw[A.actInj_id]
theorem Mv {l m n:Nat} (g:Qg m n) (f:Qg l m) (x:Ko A n):Ks A (Qi g f) x=Ks A f (Ks A g x):=by
 obtain ⟨k,σ,a⟩:=x;let G:=Qi σ.1 (Qi g f);let H:=Qi σ.1 g;let K:=Qi (Kb H) f
 have J:∀ i,(monoInjComp (Kc H) (Kc K)).toMono.toFun ((Kb K).toFun i)=G.toFun i:=by
  intro i;show (Kc H).toMono.toFun ((Kc K).toMono.toFun ((Kb K).toFun i))=_;rw[Ld K i];exact Ld H (f.toFun i)
 obtain ⟨U,hl⟩:=Kx G (Kb K) (Kw K) _ J;apply K6 A _ _ _ _ hl.symm
 . intro i;exact (U i).symm
 . refine (La A G (Kb K) (Kw K) _ J a).trans ?_;rw[A.actInj_comp];rfl
noncomputable def Kk:Qq where
  obj:=Ko A
  act f x:=Ks A f x
  act_id _ x:=Mi A x
  act_comp g f x:=Mv A g f x
theorem Lk (n:Nat):Kg (Qs n):=λ r=>⟨r,rfl⟩
def Ke:Qj A (Qd (Kk A)) where
  map n a:=⟨n,⟨Qs n,Lk n⟩,a⟩
  natural {m n} f a:=by
   have J:∀ i,f.toMono.toFun ((Qs m).toFun i)=(Qi (Qs n) f.toMono).toFun i:=λ _=>rfl
   obtain ⟨U,hl⟩:=Kx (Qi (Qs n) f.toMono) (Qs m) (Lk m) f J;refine (K6 A _ _ _ _ hl (λ i=>(U i)) ?_)
   exact (La A _ (Qs m) (Lk m) f J a).symm
theorem L8 {X Y:Qq} (f g:Qo X Y) (h:∀ n x,f.map n x=g.map n x):f=g:=by
 cases f with
 | mk a na=>
   cases g with
   | mk b nb=>
     have:a=b:=funext λ n=>funext λ x=>h n x
     subst this;rfl
theorem Lm {X Y:Qv} (f g:Qj X Y) (h:∀ n x,f.map n x=g.map n x):f=g:=by
 cases f with
 | mk a na=>
   cases g with
   | mk b nb=>
     have:a=b:=funext λ n=>funext λ x=>h n x
     subst this;rfl
theorem Mu {m n:Nat} (f g:Qg m n) (h:∀ i,f.toFun i=g.toFun i):f=g:=by
 cases f with
 | mk a ma=>
   cases g with
   | mk b mb=>have:a=b:=funext h;subst this;rfl
noncomputable def Lz (Y:Qq) (g:Qj A (Qd Y)):Qo (Kk A) Y where
  map n x:=Y.act x.2.1.1 (g.map x.1 x.2.2)
  natural {m n} f x:=by
   have ⟨k,σ,a⟩:=x
   show Y.act (Kb (Qi σ.1 f)) (g.map _ (A.actInj (Kc (Qi σ.1 f)) a))=Y.act f (Y.act σ.1 (g.map k a))
   have hm:Qi (Kc (Qi σ.1 f)).toMono (Kb (Qi σ.1 f))=Qi σ.1 f:=
     Mu _ _ (λ i=>Ld (Qi σ.1 f) i)
   exact (congrArg (Y.act (Kb (Qi σ.1 f))) (g.natural (Kc (Qi σ.1 f)) a)).trans ((Y.act_comp _ _ _).symm.trans ((congrArg (λ F=>Y.act F (g.map k a)) hm).trans (Y.act_comp _ _ _)))
theorem Mp {n k:Nat} (σ:{σ:Qg n k // Kg σ}) (a:A.obj k):(Kk A).act σ.1 ((Ke A).map k a)=⟨k,σ,a⟩:=by
 have J:∀ i,(Qw k).toMono.toFun (σ.1.toFun i)=(Qi (Qs k) σ.1).toFun i:=λ _=>rfl
 obtain ⟨U,hl⟩:=Kx (Qi (Qs k) σ.1) σ.1 σ.2 (Qw k) J;apply K6 A _ _ _ _ hl.symm
 . intro i;exact (U i).symm
 . refine (La A _ σ.1 σ.2 (Qw k) J a).trans ?_;rw[A.actInj_id]
theorem Lw:Qp A (Kk A) (Ke A):=by
 intro Y;refine ⟨λ f=>Qr (Qf f) (Ke A),Lz A Y,λ _=>rfl,?_,?_⟩
 . intro h;apply L8;intro n x;obtain ⟨k,σ,a⟩:=x;exact (h.natural σ.1 ((Ke A).map k a)).symm.trans (congrArg (h.map n) (Mp A σ a))
 . intro g;apply Lm;intro n a;exact Y.act_id n (g.map n a)
end fact
theorem L0:(∀ A:Qv,∃ (FA:Qq) (Bd:Qj A (Qd FA)), Qp A FA Bd) ∧ (∀ X:Qq,∃ (FX:Qq) (Bc:Qj (Qd X) (Qd FX)) (Bb:Qo FX X), Qp (Qd X) FX Bc ∧ (∀ n x,(Qr (Qf Bb) Bc).map n x=x) ∧ (∀ (Y:Qq) (f1 f2:Qo X Y), Qf f1=Qf f2->f1=f2) ∧ (∀ (Y:Qq) (g:Qj (Qd X) (Qd Y)), (∃ f:Qo X Y,Qf f=g) ↔ ∃ h:Qo FX Y,Qr (Qf h) Bc=g ∧ ∃ f:Qo X Y,Qz f Bb=h)):=by
 refine ⟨λ A=>⟨Kk A,Ke A,Lw A⟩,λ X=> ?_⟩
 let ε:Qo (Kk (Qd X)) X:=
   Lz (Qd X) X ⟨λ _ x=>x,λ _ _=>rfl⟩
 have hH:∀ n x,(Qr (Qf ε) (Ke (Qd X))).map n x=x:=
   λ n x=>X.act_id n x
 refine ⟨Kk (Qd X),Ke (Qd X),ε,Lw (Qd X),hH,?_,?_⟩
 . intro Y f1 f2 h;apply L8;intro n x;exact congrFun (congrFun (congrArg SemiSimpMap.map h) n) x
 . intro Y g;constructor
   . intro ⟨f,J⟩;refine ⟨Qz f ε,?_,f,rfl⟩;rw[<- J];apply Lm;intro n x;show f.map n (ε.map n _)=f.map n x
     rw[show ε.map n ((Ke (Qd X)).map n x)=x from hH n x]
   . intro ⟨h,hh,f,J⟩;refine ⟨f,?_⟩;rw[<- hh,<- J];apply Lm;intro n x;show f.map n x=f.map n (ε.map n _)
     rw[show ε.map n ((Ke (Qd X)).map n x)=x from hH n x]
section gpd
variable (D:Qt)
theorem M2 {x y:D.Obj} {f g:D.Hom x y} (α:D.Hom2 f g):D.inv2 (D.inv2 α)=α:=by
 calc D.inv2 (D.inv2 α)=D.vcomp (D.inv2 (D.inv2 α)) (D.id2 f):=(D.vcomp_id _).symm
   _=D.vcomp (D.inv2 (D.inv2 α)) (D.vcomp (D.inv2 α) α):=by rw[D.vcomp_inv]
   _=D.vcomp (D.vcomp (D.inv2 (D.inv2 α)) (D.inv2 α)) α:=D.vcomp_assoc _ _ _
   _=α:=by rw[D.vcomp_inv,D.id_vcomp]
theorem M3 {x y:D.Obj} {f g h:D.Hom x y} (α:D.Hom2 f g) (β:D.Hom2 h f):D.vcomp (D.inv2 α) (D.vcomp α β)=β:=by
 rw[D.vcomp_assoc,D.vcomp_inv,D.id_vcomp]
theorem Kj {x y:D.Obj} {f g h:D.Hom x y} (α:D.Hom2 g f) (β:D.Hom2 h f):D.vcomp α (D.vcomp (D.inv2 α) β)=β:=by
 rw[D.vcomp_assoc,D.inv_vcomp,D.id_vcomp]
theorem M7 {x y:D.Obj} {f1 f2 m g1 g2:D.Hom x y} (J:f1=f2) (O:g1=g2) (β:D.Hom2 m g1) (α:D.Hom2 f1 m):Qe D J O (D.vcomp β α)=D.vcomp (Qe D rfl O β) (Qe D J rfl α):=by
 subst J;subst O;rfl
theorem Lb {x y:D.Obj} {f1 f2 f3 g1 g2 g3:D.Hom x y} (a1:f1=f2) (a2:f2=f3) (b1:g1=g2) (b2:g2=g3) (α:D.Hom2 f1 g1):Qe D a2 b2 (Qe D a1 b1 α)=Qe D (a1.trans a2) (b1.trans b2) α:=by
 subst a1;subst a2;subst b1;subst b2;rfl
theorem Mq {x y:D.Obj} {f g:D.Hom x y} (a:f=f) (b:g=g) (α:D.Hom2 f g):Qe D a b α=α:=rfl
theorem Ky {x y:D.Obj} {f1 f2 g1 g2:D.Hom x y} (J:f1=f2) (O:g1=g2) (α:D.Hom2 f1 g1):Eq.ndrec (motive:=λ v=>D.Hom2 f2 v) (Eq.ndrec (motive:=λ u=>D.Hom2 u g1) α J) O=Qe D J O α:=by
 subst J;subst O;rfl
theorem M4 {x y:D.Obj} {f1 f2 g1 g2:D.Hom x y} (J:f1=f2) (O:g1=g2) (α:D.Hom2 f1 g1):Qe D O J (D.inv2 α)=D.inv2 (Qe D J O α):=by
 subst J;subst O;rfl
theorem M6 {x y z:D.Obj} {g1 Bf g2 Be:D.Hom y z} {f1 Bh f2 Bg:D.Hom x y} (a:g1=Bf) (b:g2=Be) (c:f1=Bh) (d:f2=Bg) (β:D.Hom2 g1 g2) (α:D.Hom2 f1 f2):Qe D (by rw[a,c]) (by rw[b,d]) (D.hcomp β α)=D.hcomp (Qe D a b β) (Qe D c d α):=by
 subst a;subst b;subst c;subst d;rfl
end gpd
theorem Kq (D:Qt) {x y:D.Obj} {f1 f2 m1 m2 g1 g2:D.Hom x y} (J:f1=f2) (hm:m1=m2) (O:g1=g2) (β:D.Hom2 m1 g1) (α:D.Hom2 f1 m1):Qe D J O (D.vcomp β α)=D.vcomp (Qe D hm O β) (Qe D J hm α):=by
 subst J;subst O;subst hm;rfl
section conj
variable {C D:Qt} (P:Qh C D) (M:∀ {x y:C.Obj},C.Hom x y->D.Hom (P.obj x) (P.obj y))
 (u:∀ {x y:C.Obj} (f:C.Hom x y),D.Hom2 (M f) (P.map f))
theorem Lh {x y:C.Obj} {a b:C.Hom x y} (e:a=b):Qe D (congrArg P.map e) (congrArg M e) (D.inv2 (u a))=D.inv2 (u b):=by
 subst e;rfl
def Z8 {x y:C.Obj} {f g:C.Hom x y} (α:C.Hom2 f g):D.Hom2 (M f) (M g):=
 D.vcomp (D.inv2 (u g)) (D.vcomp (P.map2 α) (u f))
def Z4 {x y z:C.Obj} (g:C.Hom y z) (f:C.Hom x y):D.Hom2 (D.comp (M g) (M f)) (M (C.comp g f)):=
 D.vcomp (D.inv2 (u (C.comp g f))) (D.vcomp (P.compIso g f) (D.hcomp (u g) (u f)))
theorem Mr {x y:C.Obj} (f:C.Hom x y):Z8 P M u (C.id2 f)=D.id2 (M f):=by unfold Z8;rw[P.map2_id,D.id_vcomp,D.vcomp_inv]
theorem M0 {x y:C.Obj} {f g h:C.Hom x y} (β:C.Hom2 g h) (α:C.Hom2 f g):Z8 P M u (C.vcomp β α)=D.vcomp (Z8 P M u β) (Z8 P M u α):=by
 unfold Z8;rw[P.map2_vcomp];simp only[<- D.vcomp_assoc];rw[Kj]
theorem Mj {x y z:C.Obj} {g1 g2:C.Hom y z} {f1 f2:C.Hom x y} (β:C.Hom2 g1 g2) (α:C.Hom2 f1 f2):D.vcomp (Z8 P M u (C.hcomp β α)) (Z4 P M u g1 f1)=D.vcomp (Z4 P M u g2 f2) (D.hcomp (Z8 P M u β) (Z8 P M u α)):=by
 unfold Z8 Z4;simp only[<- D.vcomp_assoc];rw[Kj,D.interchange,Kj,Kj,<- D.interchange]
 rw[D.vcomp_assoc (P.map2 (C.hcomp β α)),P.compIso_nat];simp only[<- D.vcomp_assoc]
def Kh (x:C.Obj):D.Hom2 (D.id (P.obj x)) (M (C.id x)):=
 D.vcomp (D.inv2 (u (C.id x))) (P.unitIso x)
theorem My {x y:C.Obj} (f:C.Hom x y):Qe D (D.id_comp (M f)) (congrArg M (C.id_comp f)) (D.vcomp (Z4 P M u (C.id y) f) (D.hcomp (Kh P M u y) (D.id2 (M f))))=D.id2 (M f):=by
 have eE:D.vcomp (Z4 P M u (C.id y) f) (D.hcomp (Kh P M u y) (D.id2 (M f))) =
     D.vcomp (D.inv2 (u (C.comp (C.id y) f))) (D.vcomp (D.vcomp (P.compIso (C.id y) f) (D.hcomp (P.unitIso y) (D.id2 (P.map f)))) (D.hcomp (D.id2 (D.id (P.obj y))) (u f))):=by
   unfold Z4 Kh;simp only[<- D.vcomp_assoc];rw[D.interchange,D.interchange,Kj,D.vcomp_id,D.vcomp_id,D.id_vcomp]
 rw[eE,Kq D _ (congrArg P.map (C.id_comp f)) _, Kq D _ (D.id_comp (P.map f)) _,Lh P M u (C.id_comp f),P.unit_left, <- Ky,D.hcomp_id_left,D.id_vcomp,D.vcomp_inv]
theorem M1 {x y:C.Obj} (f:C.Hom x y):Qe D (D.comp_id (M f)) (congrArg M (C.comp_id f)) (D.vcomp (Z4 P M u f (C.id x)) (D.hcomp (D.id2 (M f)) (Kh P M u x)))=D.id2 (M f):=by
 have eE:D.vcomp (Z4 P M u f (C.id x)) (D.hcomp (D.id2 (M f)) (Kh P M u x)) =
     D.vcomp (D.inv2 (u (C.comp f (C.id x)))) (D.vcomp (D.vcomp (P.compIso f (C.id x)) (D.hcomp (D.id2 (P.map f)) (P.unitIso x))) (D.hcomp (u f) (D.id2 (D.id (P.obj x))))):=by
   unfold Z4 Kh;simp only[<- D.vcomp_assoc];rw[D.interchange,D.interchange,Kj,D.vcomp_id,D.vcomp_id,D.id_vcomp]
 rw[eE,Kq D _ (congrArg P.map (C.comp_id f)) _, Kq D _ (D.comp_id (P.map f)) _,Lh P M u (C.comp_id f),P.unit_right, <- Ky,D.hcomp_id_right,D.id_vcomp,D.vcomp_inv]
theorem Mw {w x y z:C.Obj} (h:C.Hom y z) (g:C.Hom x y) (f:C.Hom w x):Qe D (D.comp_assoc (M h) (M g) (M f)) (congrArg M (C.comp_assoc h g f)) (D.vcomp (Z4 P M u h (C.comp g f)) (D.hcomp (D.id2 (M h)) (Z4 P M u g f)))=D.vcomp (Z4 P M u (C.comp h g) f) (D.hcomp (Z4 P M u h g) (D.id2 (M f))):=by
 have e1:D.vcomp (Z4 P M u h (C.comp g f)) (D.hcomp (D.id2 (M h)) (Z4 P M u g f)) =
     D.vcomp (D.inv2 (u (C.comp h (C.comp g f)))) (D.vcomp (D.vcomp (P.compIso h (C.comp g f)) (D.hcomp (D.id2 (P.map h)) (P.compIso g f))) (D.hcomp (u h) (D.hcomp (u g) (u f)))):=by
   unfold Z4;simp only[<- D.vcomp_assoc];rw[D.interchange,D.interchange,Kj,D.vcomp_id,D.id_vcomp]
 have e2:D.vcomp (Z4 P M u (C.comp h g) f) (D.hcomp (Z4 P M u h g) (D.id2 (M f))) =
     D.vcomp (D.inv2 (u (C.comp (C.comp h g) f))) (D.vcomp (D.vcomp (P.compIso (C.comp h g) f) (D.hcomp (P.compIso h g) (D.id2 (P.map f)))) (D.hcomp (D.hcomp (u h) (u g)) (u f))):=by
   unfold Z4;simp only[<- D.vcomp_assoc];rw[D.interchange,D.interchange,Kj,D.vcomp_id,D.id_vcomp]
 rw[e1,e2,Kq D _ (congrArg P.map (C.comp_assoc h g f)) _, Kq D _ (D.comp_assoc (P.map h) (P.map g) (P.map f)) _, Lh P M u (C.comp_assoc h g f),P.compIso_assoc,<- Ky,D.hcomp_assoc]
section
variable {D:Qt}
theorem Le {x y:D.Obj} {a b:D.Hom x y} (X:D.Hom2 a b):D.hcomp (D.id2 (D.id y)) X=Qe D (D.id_comp a).symm (D.id_comp b).symm X:=by
 have h:=D.hcomp_id_left X;rw[Ky] at h
 conv=>rhs;rw[<- h]
 rw[Lb];rfl
theorem Lf {x y:D.Obj} {a b:D.Hom x y} (X:D.Hom2 a b):D.hcomp X (D.id2 (D.id x))=Qe D (D.comp_id a).symm (D.comp_id b).symm X:=by
 have h:=D.hcomp_id_right X;rw[Ky] at h
 conv=>rhs;rw[<- h]
 rw[Lb];rfl
theorem Kn {x y:D.Obj} {A A' B B' C C':D.Hom x y} (a:A=A') (a':A=A') (b:B=B') (c:C=C') (X:D.Hom2 A B) (Y:D.Hom2 C A):D.vcomp (Qe D a b X) (Qe D c a' Y)=Qe D c b (D.vcomp X Y):=by
 subst a;subst b;subst c;rfl
theorem Ly {x y z:D.Obj} {g1 Bf g2 Be:D.Hom y z} {f1 Bh f2 Bg:D.Hom x y} (a:g1=Bf) (b:g2=Be) (c:f1=Bh) (d:f2=Bg) (e1:D.comp g1 f1=D.comp Bf Bh) (e2:D.comp g2 f2=D.comp Be Bg) (β:D.Hom2 g1 g2) (α:D.Hom2 f1 f2):D.hcomp (Qe D a b β) (Qe D c d α)=Qe D e1 e2 (D.hcomp β α):=by
 subst a;subst b;subst c;subst d;rfl
theorem M5 {x y:D.Obj} {A A' B B':D.Hom x y} (a a':A=A') (b b':B=B') (X:D.Hom2 A B):Qe D a b X=Qe D a' b' X:=rfl
end
def K2:Qh C D where
  obj:=P.obj
  map:=M
  map2:=Z8 P M u
  map2_id:=Mr P M u
  map2_vcomp:=M0 P M u
  unitIso:=Kh P M u
  compIso:=Z4 P M u
  compIso_nat:=Mj P M u
  compIso_assoc:=Mw P M u
  unit_left:=My P M u
  unit_right:=M1 P M u
def Kd {x y:C.Obj} (f:C.Hom x y):D.Hom2 (D.comp (P.map f) (D.id (P.obj x))) (D.comp (D.id (P.obj y)) (M f)):=
 Qe D (D.comp_id (P.map f)).symm (D.id_comp (M f)).symm (D.inv2 (u f))
def Lt:Qx (K2 P M u) P where
  comp1 x:=D.id (P.obj x)
  inv1 x:=D.id (P.obj x)
  left_inv x:=D.id_comp _
  right_inv x:=D.id_comp _
  nat2 f:=Kd P M u f
  nat2_mod {x y f g} α:=by
   show D.vcomp (D.hcomp (D.id2 (D.id (P.obj y))) (Z8 P M u α)) (Kd P M u f)=D.vcomp (Kd P M u g) (D.hcomp (P.map2 α) (D.id2 (D.id (P.obj x))))
   unfold Kd;rw[Le,Lf,Kn,Kn];congr 1;unfold Z8;simp only[<- D.vcomp_assoc];rw[D.inv_vcomp,D.vcomp_id]
  nat2_id x:=by
   show D.vcomp (D.hcomp (D.id2 (D.id (P.obj x))) (Kh P M u x)) (Qe D (D.id_comp (D.id (P.obj x))).symm (D.comp_id (D.id (P.obj x))).symm (D.id2 (D.id (P.obj x))))=D.vcomp (Kd P M u (C.id x)) (D.hcomp (P.unitIso x) (D.id2 (D.id (P.obj x))))
   unfold Kd;rw[Le,Lf,Kn,Kn,D.vcomp_id];rfl
  nat2_comp {x y z} g f:=by
   show D.vcomp (D.hcomp (D.id2 (D.id (P.obj z))) (Z4 P M u g f)) (D.vcomp (Qe D rfl (D.comp_assoc (D.id (P.obj z)) (M g) (M f)).symm (D.hcomp (Kd P M u g) (D.id2 (M f)))) (Qe D (D.comp_assoc (P.map g) (P.map f) (D.id (P.obj x))) (D.comp_assoc (P.map g) (D.id (P.obj y)) (M f)) (D.hcomp (D.id2 (P.map g)) (Kd P M u f))))=D.vcomp (Kd P M u (C.comp g f)) (D.hcomp (P.compIso g f) (D.id2 (D.id (P.obj x))))
   unfold Kd;rw[Le,Lf,Kn]
   have e3:D.hcomp (D.id2 (P.map g))
       (Qe D (D.comp_id (P.map f)).symm (D.id_comp (M f)).symm (D.inv2 (u f))) =
       Qe D (by rw[D.comp_id]) (by rw[D.id_comp]) (D.hcomp (D.id2 (P.map g)) (D.inv2 (u f))):=
     (Mq D rfl rfl (D.id2 (P.map g))).symm ▸ Ly rfl rfl _ _ _ _ _ _
   have e2:D.hcomp (Qe D (D.comp_id (P.map g)).symm (D.id_comp (M g)).symm (D.inv2 (u g))) (D.id2 (M f)) =
       Qe D (by rw[D.comp_id]) (by rw[D.id_comp]) (D.hcomp (D.inv2 (u g)) (D.id2 (M f))):=
     Ly _ _ rfl rfl _ _ _ _
   rw[e3,e2,Lb,Lb,Kn,Kn];congr 1;unfold Z4;rw[D.interchange,D.vcomp_id,D.id_vcomp];simp only[<- D.vcomp_assoc]
   rw[ D.interchange,D.inv_vcomp,D.inv_vcomp,D.hcomp_id,D.vcomp_id]
variable {C D:Qt} (P:Qh C D)
def Lx {x y:C.Obj} {f:C.Hom x y} (h:x=y) (J:HEq f (C.id x)):(m:D.Hom (P.obj x) (P.obj y)) ×' D.Hom2 m (P.map f):=by
 subst h;have e:=eq_of_heq J;subst e;exact ⟨D.id (P.obj x),P.unitIso x⟩
noncomputable def Km {x y:C.Obj} (f:C.Hom x y) :
   (m:D.Hom (P.obj x) (P.obj y)) ×' D.Hom2 m (P.map f):=
 @dite _ (∃ h:x=y,HEq f (C.id x)) (Classical.propDecidable _) (λ h=>Lx P (aI h) (aJ h)) (λ _=>⟨P.map f,D.id2 (P.map f)⟩)
theorem Ms (x:C.Obj) (h:x=x) (J:HEq (C.id x) (C.id x)):Lx P h J=⟨D.id (P.obj x),P.unitIso x⟩:=rfl
theorem Md (x:C.Obj):Km P (C.id x)=⟨D.id (P.obj x),P.unitIso x⟩:=by unfold Km;rw[dif_pos ⟨rfl,HEq.rfl⟩];exact Ms P x _ _
theorem Mz (x:C.Obj) (p:(m:D.Hom (P.obj x) (P.obj x)) ×' D.Hom2 m (P.map (C.id x))) (V:p=⟨D.id (P.obj x),P.unitIso x⟩):∃ h:p.1=D.id (P.obj x), Qe D rfl h (D.vcomp (D.inv2 p.2) (P.unitIso x))=D.id2 (D.id (P.obj x)):=by
 subst V;exact ⟨rfl,D.vcomp_inv _⟩
noncomputable def Kz:Qh C D:=
 K2 P (λ f=>(Km P f).1) (λ f=>(Km P f).2)
theorem Mo:Qn (Kz P):=by intro x;exact Mz P x (Km P (C.id x)) (Md P x)
end conj
theorem Mc:∀ (C D:Qt), (∀ x y:C.Obj,Decidable (x=y))->(∀ (x:C.Obj) (f:C.Hom x x),Decidable (f=C.id x))->∀ P:Qh C D, ∃ Q:Qh C D,Qn Q∧Nonempty (Qx Q P):=
 λ _ _ _ _ P=>⟨Kz P,Mo P, ⟨Lt P (λ f=>(Km P f).1) (λ f=>(Km P f).2)⟩⟩
theorem d207_all:(∀ A:Qv,∃ (FA:Qq) (Bd:Qj A (Qd FA)), Qp A FA Bd) ∧ (∀ X:Qq,∃ (FX:Qq) (Bc:Qj (Qd X) (Qd FX)) (Bb:Qo FX X), Qp (Qd X) FX Bc ∧ (∀ n x,(Qr (Qf Bb) Bc).map n x=x) ∧ (∀ (Y:Qq) (f1 f2:Qo X Y), Qf f1=Qf f2->f1=f2) ∧ (∀ (Y:Qq) (g:Qj (Qd X) (Qd Y)), (∃ f:Qo X Y,Qf f=g) ↔ ∃ h:Qo FX Y,Qr (Qf h) Bc=g ∧ ∃ f:Qo X Y,Qz f Bb=h)) ∧ (∀ C:Ql,Qu (Qb C)) ∧ (∀ (C D:Ql) (F:Qj (Qd (Qb C)) (Qd (Qb D))), Qk C D F->∃ G:Qo (Qb C) (Qb D), Qf G=F ∧ ∀ G':Qo (Qb C) (Qb D),Qf G'=F->G'=G) ∧ (∀ (C D:Qt), (∀ x y:C.Obj,Decidable (x=y))->(∀ (x:C.Obj) (f:C.Hom x x),Decidable (f=C.id x))->∀ P:Qh C D, ∃ Q:Qh C D,Qn Q∧Nonempty (Qx Q P)) ∧ (∃ (C0 D0:Qt) (P:Qh C0 D0), ¬ Qn P ∧ ∃ Q:Qh C0 D0,Qn Q∧Nonempty (Qx Q P)) ∧ (∃ (C1:Ql) (E:Qj (Qd (Qb C1)) (Qd (Qb C1))), ¬ Qk C1 C1 E ∧ ¬ ∃ G:Qo (Qb C1) (Qb C1),Qf G=E):=
 ⟨L0.1,L0.2,Mf,λ _ _ F hw=>Mg F hw,Mc, L1.1,L1.2⟩
end OMA.S_mo_479716
theorem OMA.solution : type_of% @OMA.S_mo_479716.main := OMA.S_mo_479716.d207_all
