import OMAStatements.S_mo_217707
open Classical renaming choose_spec → aD,choose → aH
open List renaming eq_nil_of_length_eq_zero → aP
open Nat renaming le_refl → aA,le_max_left → aB,le_max_right → aC,dvd_trans → aE,le_trans → aF,lt_succ_self → aG,mul_comm → aJ,dvd_mul_left → aK,Coprime → aL,mul_assoc → aM,mul_add → aO,lt_or_ge → aQ,lt_or_gt_of_ne → aR,sub_mod_eq_zero_of_mod_eq → aS,sub_mul → aT,dvd_of_mod_eq_zero → aU,le_of_dvd → aV,dvd_mul_right → aW,mul_one → aX,dvd_sub → aY
open Or renaming inr → aI,inl → aN
open OMA.S_mo_217707 renaming natPair → Qa,evalTerm → Qb,HechlerCond → Qc,prefixOf → Qd,truncTree → Qe,TreeFamilyCode → Qf,HechlerLe → Qg,StrictlyDominates → Qh,evalFormula → Qi,charFn → Qj,betaList → Qk,ArithIn → Ql,ArithFormula → Qm,godelBeta → Qn,IsIllFounded → Qo,ArithTerm → Qp,IsTree → Qq,BoundedBy → Qr,boundDense → Qs,HasAllLevels → Qt,pushEnv → Qu,domDense → Qv,IsPath → Qw,patch → Qx

namespace OMA.mo_217707_proof
open OMA.S_mo_217707
open Classical
lemma hle_refl (c:Qc):Qg c c :=
 ⟨λ _ _ h=>h,λ _=>aA _,λ k v I J=>by rw[I] at J;cases J⟩
lemma hle_trans (c₁ c₂ c₃:Qc) (h₁:Qg c₁ c₂) (h₂:Qg c₂ c₃):Qg c₁ c₃:=by
 refine ⟨λ k v h=>h₁.1 k v (h₂.1 k v h),λ n=>aF (h₂.2.1 n) (h₁.2.1 n),?_⟩
 intro k v I V
 cases J:c₂.p k with
 | none=>have:=h₁.2.2 k v I J;have:=h₂.2.1 k;omega
 | some w =>
   have e:=h₁.1 k w J;rw[I] at e
   cases e
   exact h₂.2.2 k v J V
def K7 (cs:List Qc) (n:Nat):Nat :=
 cs.foldr (λ c acc=>max (c.f n) acc) 0
lemma Ly:∀ (cs:List Qc) (c:Qc),c∈cs->∀ n,c.f n<=K7 cs n:=by
 intro cs
 induction cs with
 | nil=>intro c h;cases h
 | cons d cs ih =>
   intro c h n;show c.f n<=max (d.f n) (K7 cs n);rcases List.mem_cons.1 h with h|h
   . subst h;exact aB _ _
   . exact aF (ih c h n) (aC _ _)
lemma centered (p:Nat->Option Nat) (B:Nat) (hB:∀ k,B<=k->p k=none) (cs:List Qc) (hY:∀ c,c∈cs->c.p=p):∃ cStar:Qc,cStar.p=p ∧ ∀ c,c∈cs->Qg cStar c:=by
 refine ⟨⟨p,B,hB,K7 cs⟩,rfl,λ c Y=>⟨?_,?_,?_⟩⟩
 . intro k v h;rw[hY c Y] at h;exact h
 . exact Ly cs c Y
 . intro k v I J;rw[hY c Y] at J;have:p k=some v:=I;rw[this] at J
   cases J
def Kl (k:Nat) (c:Qc):Qc :=
 match hk:c.p k with
 | some _=>c
 | none =>
   { p:=λ j=>if j=k then some (c.f k+1) else c.p j
     domBound:=max c.2 (k+1)
     hFin:=λ j C=>by
      have I:j≠k:=by have:=aC c.2 (k+1);omega
      rw[if_neg I];exact c.3 j (aF (aB _ _) C)
     f:=c.f }
lemma extK_spec (k:Nat) (c:Qc):Qg (Kl k c) c∧Qv k (Kl k c):=by
 unfold Kl
 split
 . rename_i v hk
   exact ⟨hle_refl c,⟨v,hk⟩⟩
 . rename_i hk
   refine ⟨⟨?_,λ n=>aA _,?_⟩,⟨c.f k+1,by simp⟩⟩
   . intro j v h;show (if j=k then some (c.f k+1) else c.p j)=some v;by_cases C:j=k
     . subst C;rw[hk] at h;cases h
     . rw[if_neg C];exact h
   . intro j v I J;have hG:(if j=k then some (c.f k+1) else c.p j)=some v:=I;by_cases C:j=k
     . subst C;rw[if_pos rfl] at hG
       cases hG
       exact aG _
     . rw[if_neg C,J] at hG
       cases hG
def Kq (g:Nat->Nat) (c:Qc):Qc :=
 { p:=c.p,domBound:=c.2,hFin:=c.3,f:=λ n=>max (c.f n) (g n) }
lemma bndG_spec (g:Nat->Nat) (c:Qc):Qg (Kq g c) c∧Qs g (Kq g c):=by
 refine ⟨⟨λ _ _ h=>h,λ n=>aB _ _,?_⟩,λ n=>aC _ _⟩
 intro k v I J;have:c.p k=some v:=I;rw[this] at J
 cases J
def c0:Qc:=⟨λ _=>none,0,λ _ _=>rfl,λ _=>0⟩
def Z8 (G:Nat->Nat->Nat):Nat->Qc
 | 0=>c0
 | n+1=>if n%2=0 then Kl (n/2) (Z8 G n) else Kq (G (n/2)) (Z8 G n)
lemma Ma (G:Nat->Nat->Nat) (n:Nat):Qg (Z8 G (n+1)) (Z8 G n):=by
 show Qg (if n%2=0 then Kl (n/2) (Z8 G n) else Kq (G (n/2)) (Z8 G n)) _;by_cases h:n%2=0
 . rw[if_pos h];exact (extK_spec _ _).1
 . rw[if_neg h];exact (bndG_spec _ _).1
lemma L9 (G:Nat->Nat->Nat) (n:Nat):∀ j,Qg (Z8 G (n+j)) (Z8 G n):=by
 intro j
 induction j with
 | zero=>exact hle_refl _
 | succ j ih=>exact hle_trans _ _ _ (Ma G (n+j)) ih
lemma Ks (G:Nat->Nat->Nat) (n m:Nat) (h:n<=m):Qg (Z8 G m) (Z8 G n):=by
 obtain ⟨j,rfl⟩:∃ j,m=n+j:=⟨m-n,by omega⟩
 exact L9 G n j
lemma Ll (G:Nat->Nat->Nat) (k:Nat):Qv k (Z8 G (2*k+1)):=by
 show Qv k (if (2*k)%2=0 then Kl ((2*k)/2) (Z8 G (2*k)) else Kq (G ((2*k)/2)) (Z8 G (2*k)))
 rw[if_pos (by omega),show 2*k/2=k by omega]
 exact (extK_spec _ _).2
lemma Lk (G:Nat->Nat->Nat) (i:Nat):Qs (G i) (Z8 G (2*i+2)):=by
 show Qs (G i) (if (2*i+1)%2=0 then Kl ((2*i+1)/2) (Z8 G (2*i+1)) else Kq (G ((2*i+1)/2)) (Z8 G (2*i+1)))
 rw[if_neg (by omega),show (2*i+1)/2=i by omega]
 exact (bndG_spec _ _).2
noncomputable def K6 (G:Nat->Nat->Nat) (k:Nat):Nat :=
 match (Z8 G (2*k+1)).p k with
 | some v=>v
 | none=>0
lemma Lm (G:Nat->Nat->Nat) (k:Nat):(Z8 G (2*k+1)).p k=some (K6 G k):=by obtain ⟨v,E⟩:=Ll G k;unfold K6;rw[E]
lemma generic (G:Nat->(Nat->Nat)):∃ (H:Qc->Prop) (r:Nat->Nat), IsFilter H ∧ (∀ k,∃ c,H c∧Qv k c) ∧ (∀ i,∃ c,H c∧Qs (G i) c) ∧ (∀ c k v,H c->c.p k=some v->r k=v) ∧ (∀ i,Qh r (G i)):=by
 refine ⟨λ c=>∃ n,Qg (Z8 G n) c,K6 G,⟨⟨c0,0,hle_refl _⟩,?_,?_⟩, λ k=>⟨_,⟨_,hle_refl _⟩,Ll G k⟩, λ i=>⟨_,⟨_,hle_refl _⟩,Lk G i⟩,?_,?_⟩
 . rintro c₁ c₂ ⟨n,Z⟩ h;exact ⟨n,hle_trans _ _ _ Z h⟩
 . rintro c₁ c₂ ⟨n,Z⟩ ⟨m,hm⟩;refine ⟨Z8 G (max n m),⟨_,hle_refl _⟩,?_,?_⟩
   . exact hle_trans _ _ _ (Ks G n _ (aB _ _)) Z
   . exact hle_trans _ _ _ (Ks G m _ (aC _ _)) hm
 . rintro c k v ⟨n,Z⟩ E;have I:=(Ks G n (max n (2*k+1)) (aB _ _)).1 k v (Z.1 k v E)
   have J:=(Ks G (2*k+1) (max n (2*k+1)) (aC _ _)).1 k _
     (Lm G k)
   rw[I] at J
   cases J
   rfl
 . intro i;refine ⟨(Z8 G (2*i+2)).2,λ k hk => ?_⟩
   have hV:=(Z8 G (2*i+2)).3 k hk;have hM:=Ks G (2*i+2) (max (2*i+2) (2*k+1)) (aB _ _)
   have J:=(Ks G (2*k+1) (max (2*i+2) (2*k+1)) (aC _ _)).1 k _
     (Lm G k)
   have V:=hM.2.2 k _ J hV;have h4:=Lk G i k;omega
lemma Lq (T:List Nat->Prop) (O:Qq T):∀ (τ σ:List Nat),T (σ++τ)->T σ:=by
 intro τ
 suffices H:∀ n (τ σ:List Nat),τ.length=n->T (σ++τ)->T σ from λ σ=>H _ τ σ rfl
 intro n
 induction n with
 | zero=>intro τ σ hl h;have:τ=[]:=aP hl;subst this;rw[List.append_nil] at h;exact h
 | succ n ih =>
   intro τ σ hl h;have hu:τ≠[]:=by intro e;subst e;simp at hl
   have e:=List.dropLast_concat_getLast hu;rw[<- e,<- List.append_assoc] at h;exact ih τ.dropLast σ (by simp[hl]) (O _ _ h)
lemma Ls (b:Nat->Nat) (σ τ:List Nat) (h:Qr b (σ++τ)):Qr b σ:=by
 intro i v E
 have U:i<σ.length:=by
  rcases aQ i σ.length with I|I
  . exact I
  . rw[List.getElem?_eq_none I] at E;cases E
 apply h i v;rw[List.getElem?_append_left U];exact E
lemma Mp (T:List Nat->Prop) (O:Qq T) (b:Nat->Nat):Qq (Qe T b) :=
 λ σ a h=>⟨O σ a h.1,Ls b σ [a] h.2⟩
def Kt (S:List Nat->Prop) (σ:List Nat):Prop :=
 ∀ m,∃ τ:List Nat,τ.length=m∧S (σ++τ)
def Kr (g:Nat->Nat):Nat->Nat
 | 0=>0
 | n+1=>max (Kr g n) (g n)
lemma Lo (g:Nat->Nat):∀ n a,a<n->g a<=Kr g n:=by
 intro n
 induction n with
 | zero=>intro a h;omega
 | succ n ih =>
   intro a h;show g a<=max (Kr g n) (g n);by_cases J:a=n
   . subst J;exact aC _ _
   . exact aF (ih a (by omega)) (aB _ _)
lemma L7 (T:List Nat->Prop) (O:Qq T) (b:Nat->Nat) (σ:List Nat) (hg:Kt (Qe T b) σ):∃ a,Kt (Qe T b) (σ++[a]):=by
 apply byContradiction;intro Z
 have hm:∀ a,∃ m,∀ τ:List Nat,τ.length=m->¬ Qe T b (σ++[a]++τ):=by
  intro a;apply byContradiction;intro J;apply Z;refine ⟨a,λ m => ?_⟩
  apply byContradiction;intro V;apply J;exact ⟨m,λ τ hτ hS=>V ⟨τ,hτ,hS⟩⟩
 have key:∃ g:Nat->Nat,∀ a (τ:List Nat),τ.length=g a->¬ Qe T b (σ++[a]++τ) :=
   ⟨λ a=>aH (hm a),λ a=>aD (hm a)⟩
 obtain ⟨g,hgs⟩:=key;have ⟨τ,hτ,hS⟩:=hg (Kr g (b σ.length)+1)
 cases τ with
 | nil=>simp at hτ
 | cons a τ' =>
   have hac:τ'.length=Kr g (b σ.length):=by simp at hτ;omega
   have hab:a<b σ.length:=by apply hS.2 σ.length a;simp
   have hga:=Lo g _ a hab
   have hS':Qe T b (σ++[a]++τ'.take (g a)):=by
    have e:σ++a::τ'=(σ++[a]++τ'.take (g a))++τ'.drop (g a):=by simp
    rw[e] at hS;exact ⟨Lq T O _ _ hS.1,Ls b _ _ hS.2⟩
   exact hgs a (τ'.take (g a)) (by simp;omega) hS'
noncomputable def Kv (S:List Nat->Prop) (σ:List Nat):Nat :=
 if h:∃ a,Kt S (σ++[a]) then aH h else 0
noncomputable def Kj (S:List Nat->Prop):Nat->List Nat
 | 0=>[]
 | n+1=>Kj S n++[Kv S (Kj S n)]
lemma Mm (S:List Nat->Prop):∀ n,Qd (λ k=>Kv S (Kj S k)) n=Kj S n:=by
 intro n
 induction n with
 | zero=>rfl
 | succ n ih=>show Qd _ n++[_]=Kj S n++[_];rw[ih]
lemma Z3 (p:Nat->Nat):∀ n,(Qd p n).length=n:=by
 intro n
 induction n with
 | zero=>rfl
 | succ n ih=>show (Qd p n++[p n]).length=n+1;simp[ih]
lemma konig (T:List Nat->Prop) (b:Nat->Nat) (O:Qq T):Qo (Qe T b)↔Qt (Qe T b):=by
 constructor
 . rintro ⟨p,hp⟩ n;exact ⟨Qd p n,Z3 p n,hp n⟩
 . intro hC
   have hW:∀ n,Kt (Qe T b) (Kj (Qe T b) n):=by
    intro n
    induction n with
    | zero=>intro m;obtain ⟨σ,hσ,hS⟩:=hC m;refine ⟨σ,hσ,?_⟩;show Qe T b ([]++σ);rw[List.nil_append];exact hS
    | succ n ih=>show Kt _ (Kj _ n++[Kv _ (Kj _ n)]);have h:=L7 T O b _ ih;unfold Kv;rw[dif_pos h];exact aD h
   refine ⟨λ k=>Kv (Qe T b) (Kj (Qe T b) k),λ n => ?_⟩
   rw[Mm];obtain ⟨τ,hτ,hS⟩:=hW n 0;have:τ=[]:=aP hτ;subst this;simpa using hS
lemma Lr (p:Nat->Nat):∀ n i,i<n->(Qd p n)[i]?=some (p i):=by
 intro n
 induction n with
 | zero=>intro i h;omega
 | succ n ih =>
   intro i h;show (Qd p n++[p n])[i]?=some (p i);by_cases U:i<n
   . rw[List.getElem?_append_left (by rw[Z3];exact U)]
     exact ih i U
   . have:i=n:=by omega
     subst this;rw[List.getElem?_append_right (by rw[Z3];omega),Z3]
     simp
lemma Mo (p b:Nat->Nat) (hb:∀ i,p i<b i) (n:Nat):Qr b (Qd p n):=by
 intro i v E
 have U:i<n:=by
  rcases aQ i n with I|I
  . exact I
  . rw[List.getElem?_eq_none (by rw[Z3];exact I)] at E;cases E
 rw[Lr p n i U] at E
 cases E
 exact hb i
lemma bounding (T:List Nat->Prop) (r:Nat->Nat) (O:Qq T) (hh:Qo T->∃ p,Qw T p∧Qh r p):S_mo_217707.IsWellFounded T ↔ ∀ u:List Nat,∃ n:Nat,∀ σ:List Nat, σ.length=n->Qr (Qx u r) σ->¬ T σ:=by
 constructor
 . intro hD u;have I:¬ Qt (Qe T (Qx u r)):=by intro hC;obtain ⟨p,hp⟩:=(konig T (Qx u r) O).2 hC;exact hD ⟨p,λ n=>(hp n).1⟩
   apply byContradiction;intro J;apply I;intro n;apply byContradiction;intro V;apply J;exact ⟨n,λ σ hσ hb hTσ=>V ⟨σ,hσ,hTσ,hb⟩⟩
 . intro h hE;obtain ⟨p,hp,N,hN⟩:=hh hE;let u:List Nat:=(List.range N).map (λ k=>p k+1)
   have hpu:∀ i,p i<Qx u r i:=by
    intro i;unfold Qx;by_cases U:i<N
    . have e:u[i]?=some (p i+1):=by simp[u,U]
      rw[e];exact aG _
    . have e:u[i]?=none:=by simp[u];omega
      rw[e];exact hN i (by omega)
   obtain ⟨n,Z⟩:=h u;exact Z (Qd p n) (Z3 p n) (Mo p _ hpu n) (hp n)
end OMA.mo_217707_proof
namespace OMA.mo_217707_proof
open OMA.S_mo_217707
open Classical
lemma L8:∀ (σ:List Nat) (a:Nat),kbLt (σ++[a]) σ:=by
 intro σ
 induction σ with
 | nil=>intro a;exact trivial
 | cons x σ ih=>intro a;exact aI ⟨rfl,ih a⟩
lemma Mc {α:Type} {R:α->α->Prop} (x:α) (hx:Acc R x):∀ f:Nat->α,f 0=x->¬ ∀ n,R (f (n+1)) (f n):=by
 induction hx with
 | intro x _ ih=>intro f X hd;have I:R (f 1) x:=X ▸ hd 0;exact ih (f 1) I (λ n=>f (n+1)) rfl (λ n=>hd (n+1))
noncomputable def K1 {α:Type} (R:α->α->Prop) (x:α):α :=
 if h:∃ y,R y x∧¬ Acc R y then aH h else x
lemma Ml {α:Type} (R:α->α->Prop) (h:∀ f:Nat->α,¬ ∀ n,R (f (n+1)) (f n)):WellFounded R:=by
 constructor;intro a;apply byContradiction;intro ha
 have key:∀ x,¬ Acc R x->R (K1 R x) x∧¬ Acc R (K1 R x):=by
  intro x hx
  have hH:∃ y,R y x∧¬ Acc R y:=by apply byContradiction;intro Z;apply hx;constructor;intro y hy;apply byContradiction;intro hy2;exact Z ⟨y,hy,hy2⟩
  unfold K1;rw[dif_pos hH];exact aD hH
 let f:Nat->α:=λ n=>Nat.rec (motive:=λ _=>α) a (λ _ y=>K1 R y) n
 have hf:∀ n,¬ Acc R (f n):=by
  intro n
  induction n with
  | zero=>exact ha
  | succ n ih=>exact (key _ ih).2
 exact h f (λ n=>(key _ (hf n)).1)
def Kh:Type:={s:Nat->List Nat // ∀ n,kbLt (s (n+1)) (s n)}
lemma Lh (s:Kh) (n:Nat):s.1 (n+1)≠[]:=by intro h;have:=s.2 n;rw[h] at this;exact this
lemma Mj:∀ (v:Nat) (g:Nat->Nat),(∀ n,g (n+1)<=g n)->g 0<=v->∃ N,∀ n,N<=n->g n=g N:=by
 intro v
 induction v with
 | zero =>
   intro g hg X
   have hz:∀ n,g n=0:=by
    intro n
    induction n with
    | zero=>omega
    | succ n ih=>have:=hg n;omega
   exact ⟨0,λ n _=>by rw[hz n,hz 0]⟩
 | succ v ih =>
   intro g hg X;by_cases Y:∀ n,g n=g 0
   . exact ⟨0,λ n _=>Y n⟩
   . have hH:∃ m,g m≠g 0:=byContradiction λ Z =>
       Y λ n=>byContradiction λ h=>Z ⟨n,h⟩
     have ⟨m,hm⟩:=hH
     have hle:∀ n,g n<=g 0:=by
      intro n
      induction n with
      | zero=>exact aA _
      | succ n ihn=>exact aF (hg n) ihn
     have hZ:g m<g 0:=by have:=hle m;omega
     have ⟨N,hN⟩:=ih (λ n=>g (m+n)) (λ n=>hg (m+n)) (by show g (m+0)<=v;simp;omega)
     refine ⟨m+N,λ n Z => ?_⟩
     have:=hN (n-m) (by omega)
     rw[show m+(n-m)=n by omega] at this
     exact this
lemma Lb (s:Kh):∃ c N,∀ n,N<=n->∃ t,s.1 n=c::t:=by
 let g:Nat->Nat:=λ n=>(s.1 (n+1)).headD 0
 have hg:∀ n,g (n+1)<=g n:=by
  intro n;have h:=s.2 (n+1);show (s.1 (n+1+1)).headD 0<=(s.1 (n+1)).headD 0
  revert h
  cases s.1 (n+1+1) with
  | nil=>intro h;exact absurd h id
  | cons a σ =>
    cases hx:s.1 (n+1) with
    | nil=>intro _;exact absurd hx (Lh s n)
    | cons b τ =>
      intro h;show a<=b;rcases h with h|⟨h,_⟩
      . omega
      . omega
 obtain ⟨N,hN⟩:=Mj (g 0) g hg (aA _);refine ⟨g N,N+1,λ n Z => ?_⟩
 have hu:=Lh s (n-1);rw[show n-1+1=n by omega] at hu
 have hK:=hN (n-1) (by omega)
 have e:g (n-1)=(s.1 n).headD 0:=by show (s.1 (n-1+1)).headD 0=_;rw[show n-1+1=n by omega]
 revert hu hK e
 cases s.1 n with
 | nil=>intro h;exact absurd rfl h
 | cons a t=>intro _ hK e;refine ⟨t,?_⟩;simp only[List.headD] at e;rw[<- e,hK]
noncomputable def Ky (s:Kh):Nat:=aH (Lb s)
noncomputable def Kg (s:Kh):Nat:=aH (aD (Lb s))
lemma Lc (s:Kh):∀ n,Kg s<=n->∃ t,s.1 n=Ky s::t :=
 aD (aD (Lb s))
noncomputable def Kz (s:Kh):Kh :=
 ⟨λ n=>(s.1 (Kg s+n)).tail,λ n=>by
  have ⟨t1,I⟩:=Lc s (Kg s+(n+1)) (by omega)
  have ⟨t0,X⟩:=Lc s (Kg s+n) (by omega)
  have h:=s.2 (Kg s+n);rw[show Kg s+n+1=Kg s+(n+1) by omega,I,X] at h
  show kbLt (s.1 (Kg s+(n+1))).tail (s.1 (Kg s+n)).tail;rw[I,X];rcases h with h|⟨_,h⟩
  . omega
  . exact h⟩
noncomputable def Kw:Nat->Kh->Nat
 | 0,s=>Ky s
 | k+1,s=>Kw k (Kz s)
lemma Mk (p:Nat->Nat):∀ k,Qd p (k+1)=p 0::Qd (λ i=>p (i+1)) k:=by
 intro k
 induction k with
 | zero=>rfl
 | succ k ih =>
   show Qd p (k+1)++[p (k+1)]=p 0::(Qd (λ i=>p (i+1)) k++[p (k+1)])
   rw[ih];rfl
lemma Me:∀ (k:Nat) (s:Kh),∃ n rest,s.1 n=Qd (λ i=>Kw i s) k++rest:=by
 intro k
 induction k with
 | zero=>intro s;exact ⟨0,s.1 0,rfl⟩
 | succ k ih =>
   intro s;obtain ⟨n,rest,h⟩:=ih (Kz s);have ⟨t,ht⟩:=Lc s (Kg s+n) (by omega)
   refine ⟨Kg s+n,rest,?_⟩;rw[Mk,ht];have h':(s.1 (Kg s+n)).tail=Qd (λ i=>Kw i (Kz s)) k++rest:=h
   rw[ht] at h';show Ky s::t=Ky s::(Qd (λ i=>Kw i (Kz s)) k++rest)
   rw[<- h'];rfl
lemma kb_equiv (T:List Nat->Prop) (O:Qq T):S_mo_217707.IsWellFounded T↔WellFounded (kbLtOn T):=by
 constructor
 . intro hD;apply Ml;intro f hf;let s:Kh:=⟨λ n=>(f n).1,hf⟩
   apply hD;refine ⟨λ i=>Kw i s,λ k => ?_⟩
   obtain ⟨n,rest,h⟩:=Me k s;have h7:T (s.1 n):=(f n).2;rw[h] at h7;exact Lq T O rest _ h7
 . intro hD ⟨p,hp⟩
   exact Mc _ (hD.apply ⟨Qd p 0,hp 0⟩) (λ n=>⟨Qd p n,hp n⟩) rfl (λ n=>L8 (Qd p n) (p n))
def Ko (s:Nat):Nat:=s*(s+1)/2
lemma La (s:Nat):Ko (s+1)=Ko s+s+1:=by
 unfold Ko;have e:(s+1)*(s+1+1)=s*(s+1)+2*(s+1):=by rw[aO,Nat.add_mul,aJ s (s+1)];omega
 rw[e];omega
lemma Lj:∀ s t,s<=t->Ko s<=Ko t:=by
 intro s t h
 induction t with
 | zero =>
   have:s=0:=by omega
   subst this;exact aA _
 | succ t ih =>
   by_cases hs:s=t+1
   . subst hs;exact aA _
   . have:=ih (by omega);rw[La];omega
lemma Lp (a b:Nat):Qa a b=Ko (a+b)+b:=rfl
lemma K5 {a b a' b':Nat} (h:Qa a b=Qa a' b'):a=a'∧b=b':=by
 rw[Lp,Lp] at h
 have hs:a+b=a'+b':=by
  apply byContradiction;intro hu;rcases aR hu with hl|hl
  . have I:=Lj (a+b+1) (a'+b') hl;rw[La] at I;omega
  . have I:=Lj (a'+b'+1) (a+b) hl;rw[La] at I;omega
 rw[hs] at h;omega
lemma Z4 (a b a' b':Nat):Qa a b=Qa a' b'↔a=a'∧b=b' :=
 ⟨K5,λ ⟨I,J⟩=>by rw[I,J]⟩
def Kc:Qp->Nat
 | .var i=>Qa 0 i
 | .zero=>Qa 1 0
 | .succ t=>Qa 2 (Kc t)
 | .add t₁ t₂=>Qa 3 (Qa (Kc t₁) (Kc t₂))
 | .mul t₁ t₂=>Qa 4 (Qa (Kc t₁) (Kc t₂))
 | .oracle t=>Qa 5 (Kc t)
lemma K3:∀ t₁ t₂:Qp,Kc t₁=Kc t₂->t₁=t₂:=by
 intro t₁
 induction t₁ with
 | var i=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h<;>first | omega | (rw[h.2])
 | zero=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h<;>first | omega | rfl
 | succ t ih=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h <;> first | omega | rw[ih _ h.2]
 | add a b iha ihb=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h <;> first | omega | rw[iha _ h.2.1,ihb _ h.2.2]
 | mul a b iha ihb=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h <;> first | omega | rw[iha _ h.2.1,ihb _ h.2.2]
 | oracle t ih=>intro t₂ h;cases t₂<;>simp only[Kc,Z4] at h <;> first | omega | rw[ih _ h.2]
def Kf:Qm->Nat
 | .eq t₁ t₂=>Qa 0 (Qa (Kc t₁) (Kc t₂))
 | .lt t₁ t₂=>Qa 1 (Qa (Kc t₁) (Kc t₂))
 | .not φ=>Qa 2 (Kf φ)
 | .and φ ψ=>Qa 3 (Qa (Kf φ) (Kf ψ))
 | .ex φ=>Qa 4 (Kf φ)
lemma L5:∀ φ₁ φ₂:Qm,Kf φ₁=Kf φ₂->φ₁=φ₂:=by
 intro φ₁
 induction φ₁ with
 | eq a b=>intro φ₂ h;cases φ₂<;>simp only[Kf,Z4] at h <;> first | omega | rw[K3 _ _ h.2.1,K3 _ _ h.2.2]
 | lt a b=>intro φ₂ h;cases φ₂<;>simp only[Kf,Z4] at h <;> first | omega | rw[K3 _ _ h.2.1,K3 _ _ h.2.2]
 | not φ ih=>intro φ₂ h;cases φ₂<;>simp only[Kf,Z4] at h <;> first | omega | rw[ih _ h.2]
 | and φ ψ ih1 ih2=>intro φ₂ h;cases φ₂<;>simp only[Kf,Z4] at h <;> first | omega | rw[ih1 _ h.2.1,ih2 _ h.2.2]
 | ex φ ih=>intro φ₂ h;cases φ₂<;>simp only[Kf,Z4] at h <;> first | omega | rw[ih _ h.2]
lemma tarski (r:Nat->Nat):∃ P:Nat->Prop,¬ Ql r P:=by
 refine ⟨λ x=>¬ ∃ φ,Kf φ=x∧Qi r (λ _=>x) φ,?_⟩
 rintro ⟨ψ,hψ⟩;have h:=hψ (Kf ψ);by_cases he:Qi r (λ _=>Kf ψ) ψ
 . exact (h.2 he) ⟨ψ,rfl,he⟩
 . apply he;apply h.1;rintro ⟨φ,hφ,h8⟩;rw[L5 _ _ hφ] at h8;exact he h8
end OMA.mo_217707_proof
namespace OMA.mo_217707_proof
open OMA.S_mo_217707
open Classical
lemma Mf:∀ (m:Nat) (f:Nat->Nat),(∀ i,i < m->f i < m)->(∀ i j,i < m->j < m->f i=f j->i=j)->∀ t,t < m->∃ i,i < m∧f i=t:=by
 intro m
 induction m with
 | zero=>intro f _ _ t ht;omega
 | succ m ih =>
   intro f hL hr t ht;let w:=f m;have hw:w < m+1:=hL m (aG m);let g:Nat->Nat:=λ i=>if f i=m then w else f i
   have hI:∀ i,i < m->g i < m:=by
    intro i U;show (if f i=m then w else f i) < m;by_cases h:f i=m
    . rw[if_pos h]
      have:w≠m:=by
       intro hO;have:=hr i m (by omega) (by omega) (by rw[h];exact hO.symm)
       omega
      omega
    . rw[if_neg h];have:=hL i (by omega)
      omega
   have hJ:∀ i j,i < m->j < m->g i=g j->i=j:=by
    intro i j U C h;change (if f i=m then w else f i)=(if f j=m then w else f j) at h;by_cases hi':f i=m
    . by_cases hj':f j=m
      . exact hr i j (by omega) (by omega) (by rw[hi',hj'])
      . rw[if_pos hi',if_neg hj'] at h;have:=hr j m (by omega) (by omega) h.symm
        omega
    . by_cases hj':f j=m
      . rw[if_neg hi',if_pos hj'] at h;have:=hr i m (by omega) (by omega) h
        omega
      . rw[if_neg hi',if_neg hj'] at h;exact hr i j (by omega) (by omega) h
   by_cases htm:t < m
   . obtain ⟨i,U,ho⟩:=ih g hI hJ t htm;change (if f i=m then w else f i)=t at ho;by_cases h:f i=m
     . rw[if_pos h] at ho;exact ⟨m,aG m,ho⟩
     . rw[if_neg h] at ho;exact ⟨i,by omega,ho⟩
   . have h9:t=m:=by omega
     subst h9;by_cases hO:w=t
     . exact ⟨t,aG t,hO⟩
     . have ⟨i,U,ho⟩:=ih g hI hJ w (by omega)
       change (if f i=t then w else f i)=w at ho;by_cases h:f i=t
       . exact ⟨i,by omega,h⟩
       . rw[if_neg h] at ho;have:=hr i t (by omega) (by omega) ho
         omega
lemma L1 (c L m t:Nat) (hm:0 < m) (hQ:aL m L) (ht:t < m):∃ j,(c+j*L)%m=t:=by
 obtain ⟨j,_,C⟩:=Mf m (λ j=>(c+j*L)%m) (λ i _=>Nat.mod_lt _ hm) (λ i j U C h=>by
    apply byContradiction;intro hu;rcases aR hu with hl|hl
    . have I:=aS h.symm;have e:c+j*L-(c+i*L)=(j-i)*L:=by rw[aT];omega
      rw[e] at I;have J:=hQ.dvd_of_dvd_mul_right (aU I);have V:=aV (by omega) J
      omega
    . have I:=aS h;have e:c+i*L-(c+j*L)=(i-j)*L:=by rw[aT];omega
      rw[e] at I;have J:=hQ.dvd_of_dvd_mul_right (aU I);have V:=aV (by omega) J
      omega) t ht
 exact ⟨j,C⟩
def Ke:Nat->Nat
 | 0=>1
 | n+1=>(n+1)*Ke n
lemma Lx:∀ n,0<Ke n:=by
 intro n
 induction n with
 | zero=>exact Nat.one_pos
 | succ n ih=>exact Nat.mul_pos (Nat.succ_pos n) ih
lemma Lw:∀ M k,1<=k->k<=M->k∣Ke M:=by
 intro M
 induction M with
 | zero=>intro k I J;omega
 | succ M ih =>
   intro k I J;by_cases hk:k=M+1
   . subst hk;exact aW _ _
   . exact aE (ih k I (by omega)) (aK _ _)
lemma Lt:∀ M,M<=Ke M:=by
 intro M
 induction M with
 | zero=>exact Nat.zero_le _
 | succ M _=>show M+1<=(M+1)*Ke M;have:=Lx M;have:(M+1)*1<=(M+1)*Ke M:=Nat.mul_le_mul_left _ this;omega
def md (d i:Nat):Nat:=1+(i+1)*d
def Km (d:Nat):Nat->Nat
 | 0=>1
 | k+1=>Km d k*md d k
lemma Mb (M i j:Nat) (Bb:i<j) (C:j<=M):aL (md (Ke M) j) (md (Ke M) i):=by
 let d:=Ke M;let g:=Nat.gcd (md d j) (md d i);have hgj:g∣md d j:=Nat.gcd_dvd_left _ _;have ho:g∣md d i:=Nat.gcd_dvd_right _ _
 have I:g∣(i+1)*md d j:=aE hgj (aK _ _);have J:g∣(j+1)*md d i:=aE ho (aK _ _)
 have e:(j+1)*md d i-(i+1)*md d j=j-i:=by
  unfold md
  rw[aO,aO,aX,aX,<- aM,<- aM, aJ (j+1) (i+1)]
  omega
 have V:g∣j-i:=by rw[<- e];exact aY J I
 have h4:g∣d:=aE V (Lw M (j-i) (by omega) (by omega))
 have h5:g∣(i+1)*d:=aE h4 (aK _ _);have h6:g∣md d i-(i+1)*d:=aY ho h5
 have e2:md d i-(i+1)*d=1:=by unfold md;omega
 rw[e2] at h6;exact Nat.eq_one_of_dvd_one h6
lemma Mi (M k:Nat) (hk:k<=M):aL (md (Ke M) k) (Km (Ke M) k):=by
 have:∀ k',k'<=k->aL (md (Ke M) k) (Km (Ke M) k'):=by
  intro k'
  induction k' with
  | zero=>intro _;exact Nat.coprime_one_right _
  | succ k' ih=>intro hk';exact Nat.Coprime.mul_right (ih (by omega)) (Mb M k' k (by omega) hk)
 exact this k (aA _)
lemma Md (d:Nat):∀ k i,i<k->md d i∣Km d k:=by
 intro k
 induction k with
 | zero=>intro i h;omega
 | succ k ih =>
   intro i h;show md d i∣Km d k*md d k;by_cases U:i=k
   . subst U;exact aK _ _
   . exact aE (ih i (by omega)) (aW _ _)
def Ku:List Nat->Nat
 | []=>0
 | a::l=>max a (Ku l)
lemma Mh:∀ (σ:List Nat) (i:Nat),σ.getD i 0<=Ku σ:=by
 intro σ
 induction σ with
 | nil=>intro i;simp
 | cons a l ih =>
   intro i
   cases i with
   | zero=>simp[Ku];omega
   | succ i=>have:=ih i;simp[Ku] at this ⊢;omega
lemma L6 (σ:List Nat):∃ c d,Qk σ.length c d=σ:=by
 let n:=σ.length;let M:=n+Ku σ+1;let d:=Ke M
 have haa:∀ k,k<=n->∃ c,∀ i,i<k->c%md d i=σ.getD i 0:=by
  intro k
  induction k with
  | zero=>intro _;exact ⟨0,λ i h=>by omega⟩
  | succ k ih =>
    intro hk;have ⟨c,Y⟩:=ih (by omega)
    have hZ:σ.getD k 0 < md d k:=by
     have I:=Mh σ k;have J:=Lt M
     have V:d<=(k+1)*d:=by
      have:=Nat.mul_le_mul_right d (show 1<=k+1 by omega)
      omega
     show σ.getD k 0<1+(k+1)*d;omega
    have ⟨j,C⟩:=L1 c (Km d k) (md d k) (σ.getD k 0) (by unfold md;omega)
      (Mi M k (by omega)) hZ
    refine ⟨c+j*Km d k,λ i U => ?_⟩
    by_cases hik:i=k
    . subst hik;exact C
    . have ⟨R,hR⟩:=Md d k i (by omega)
      rw[hR,show j*(md d i*R)=md d i*(j*R) by rw[<- aM,aJ j,aM],Nat.add_mul_mod_self_left]
      exact Y i (by omega)
 obtain ⟨c,Y⟩:=haa n (aA _);refine ⟨c,d,?_⟩;apply List.ext_getElem
 . simp[Qk]
 . intro i I J
   simp only[Qk,List.getElem_map,List.getElem_range];have:=Y i J;rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem J] at this;exact this
end OMA.mo_217707_proof
namespace OMA.mo_217707_proof
open OMA.S_mo_217707
open Classical
def Kb (r:Nat->Nat) (Q:(Nat->Nat)->Prop):Prop :=
 ∃ φ:Qm,∀ env,Q env↔Qi r env φ
def Kd (ρ:Nat->Nat):Qp->Qp
 | .var i => .var (ρ i)
 | .zero => .zero
 | .succ t => .succ (Kd ρ t)
 | .add t₁ t₂ => .add (Kd ρ t₁) (Kd ρ t₂)
 | .mul t₁ t₂ => .mul (Kd ρ t₁) (Kd ρ t₂)
 | .oracle t => .oracle (Kd ρ t)
lemma K4 (r:Nat->Nat) (ρ:Nat->Nat) (env:Nat->Nat):∀ t,Qb r env (Kd ρ t)=Qb r (λ i=>env (ρ i)) t:=by
 intro t
 induction t with
 | var i=>rfl
 | zero=>rfl
 | succ t ih=>show Qb r env (Kd ρ t)+1=_;rw[ih];rfl
 | add a b iha ihb=>show Qb r env (Kd ρ a)+Qb r env (Kd ρ b)=_;rw[iha,ihb];rfl
 | mul a b iha ihb=>show Qb r env (Kd ρ a)*Qb r env (Kd ρ b)=_;rw[iha,ihb];rfl
 | oracle t ih=>show r (Qb r env (Kd ρ t))=_;rw[ih];rfl
def K8 (ρ:Nat->Nat):Nat->Nat
 | 0=>0
 | n+1=>ρ n+1
def Kk:(Nat->Nat)->Qm->Qm
 | ρ,.eq t₁ t₂ => .eq (Kd ρ t₁) (Kd ρ t₂)
 | ρ,.lt t₁ t₂ => .lt (Kd ρ t₁) (Kd ρ t₂)
 | ρ,.not φ => .not (Kk ρ φ)
 | ρ,.and φ ψ => .and (Kk ρ φ) (Kk ρ ψ)
 | ρ,.ex φ => .ex (Kk (K8 ρ) φ)
lemma Ln (r:Nat->Nat):∀ (φ:Qm) (ρ:Nat->Nat) (env:Nat->Nat), Qi r env (Kk ρ φ)↔Qi r (λ i=>env (ρ i)) φ:=by
 intro φ
 induction φ with
 | eq a b=>intro ρ env;show _=_↔_=_;rw[K4,K4]
 | lt a b=>intro ρ env;show _<_↔_<_;rw[K4,K4]
 | not φ ih=>intro ρ env;exact not_congr (ih ρ env)
 | and φ ψ ih1 ih2=>intro ρ env;exact and_congr (ih1 ρ env) (ih2 ρ env)
 | ex φ ih =>
   intro ρ env
   show (∃ a,Qi r (Qu a env) (Kk (K8 ρ) φ)) ↔ ∃ a,Qi r (Qu a (λ i=>env (ρ i))) φ
   have e:∀ a,(λ i=>Qu a env (K8 ρ i))=Qu a (λ i=>env (ρ i)):=by
    intro a;funext i
    cases i<;>rfl
   constructor
   . rintro ⟨a,ha⟩;refine ⟨a,?_⟩;rw[<- e a];exact (ih _ _).1 ha
   . rintro ⟨a,ha⟩;refine ⟨a,(ih _ _).2 ?_⟩;rw[e a];exact ha
section Calc
variable {r:Nat->Nat}
lemma Ka {Q:(Nat->Nat)->Prop}:∀ env,Q env↔Q env:=λ _=>Iff.rfl
lemma Z1 {Q Q':(Nat->Nat)->Prop} (h:Kb r Q) (e:∀ env,Q' env↔Q env):Kb r Q':=by obtain ⟨φ,hφ⟩:=h;exact ⟨φ,λ env=>(e env).trans (hφ env)⟩
lemma Z5 {Q:(Nat->Nat)->Prop} (h:Kb r Q) (ρ:Nat->Nat):Kb r (λ env=>Q (λ i=>env (ρ i))):=by
 obtain ⟨φ,hφ⟩:=h;exact ⟨Kk ρ φ,λ env=>(hφ _).trans (Ln r φ ρ env).symm⟩
lemma Z9 {Q:(Nat->Nat)->Prop} (h:Kb r Q):Kb r (λ env=>¬ Q env):=by obtain ⟨φ,hφ⟩:=h;exact ⟨.not φ,λ env=>not_congr (hφ env)⟩
lemma Z2 {Q₁ Q₂:(Nat->Nat)->Prop} (h₁:Kb r Q₁) (h₂:Kb r Q₂):Kb r (λ env=>Q₁ env∧Q₂ env):=by
 obtain ⟨φ,hφ⟩:=h₁;obtain ⟨ψ,hψ⟩:=h₂;exact ⟨.and φ ψ,λ env=>and_congr (hφ env) (hψ env)⟩
lemma K0 {Q₁ Q₂:(Nat->Nat)->Prop} (h₁:Kb r Q₁) (h₂:Kb r Q₂):Kb r (λ env=>Q₁ env∨Q₂ env):=by
 refine Z1 (Z9 (Z2 (Z9 h₁) (Z9 h₂))) (λ env => ?_)
 constructor
 . rintro (h|h) ⟨I,J⟩
   . exact I h
   . exact J h
 . intro h;apply byContradiction;intro Z;exact h ⟨λ I=>Z (aN I),λ J=>Z (aI J)⟩
lemma Lg {Q₁ Q₂:(Nat->Nat)->Prop} (h₁:Kb r Q₁) (h₂:Kb r Q₂):Kb r (λ env=>Q₁ env->Q₂ env):=by
 refine Z1 (K0 (Z9 h₁) h₂) (λ env => ?_)
 constructor
 . intro h;by_cases hq:Q₁ env
   . exact aI (h hq)
   . exact aN hq
 . rintro (h|h) hq
   . exact absurd hq h
   . exact h
lemma Lf {Q:(Nat->Nat)->Prop} (h:Kb r Q):Kb r (λ env=>∃ a,Q (Qu a env)):=by obtain ⟨φ,hφ⟩:=h;exact ⟨.ex φ,λ env=>exists_congr λ a=>hφ _⟩
lemma Z6 {Q:Nat->(Nat->Nat)->Prop} (h:Kb r (λ env=>Q (env 0) (λ i=>env (i+1)))):Kb r (λ env=>∃ a,Q a env) :=
  Z1 (Lf h) Ka
lemma Kx {Q:Nat->(Nat->Nat)->Prop} (h:Kb r (λ env=>Q (env 0) (λ i=>env (i+1)))):Kb r (λ env=>∀ a,Q a env):=by
  refine Z1 (Z9 (Z6 (Q:=λ a env=>¬ Q a env) (Z9 h))) (λ env => ?_)
  constructor
  . rintro h ⟨a,ha⟩;exact ha (h a)
  . intro h a;apply byContradiction;intro ha;exact h ⟨a,ha⟩
lemma Z7 (t₁ t₂:Qp) {Q:(Nat->Nat)->Prop} (h:∀ env,Q env↔Qb r env t₁=Qb r env t₂):Kb r Q :=
 ⟨.eq t₁ t₂,h⟩
lemma Kn (t₁ t₂:Qp) {Q:(Nat->Nat)->Prop} (h:∀ env,Q env↔Qb r env t₁<Qb r env t₂):Kb r Q :=
 ⟨.lt t₁ t₂,h⟩
lemma Le {P:Nat->Prop} (h:Ql r P) (j:Nat):Kb r (λ env=>P (env j)):=by obtain ⟨φ,hφ⟩:=h;exact ⟨Kk (λ _=>j) φ,λ env=>(hφ (env j)).trans (Ln r φ _ env).symm⟩
lemma Mg {P:Nat->Prop} (h:Kb r (λ env=>P (env 0))):Ql r P:=by obtain ⟨φ,hφ⟩:=h;exact ⟨φ,λ x=>hφ (λ _=>x)⟩
lemma K9 (z a b:Nat):Kb r (λ env=>env z=Qa (env a) (env b)):=by
 refine Z1 (Q:=λ env=>∃ q,∃ w,w=(env a+env b)*(env a+env b+1) ∧ env z=q+env b∧(q+q=w∨q+q+1=w)) ?_ ?_
 . apply Z6;apply Z6
   refine Z2 (Z7 (.var 0) (.mul (.add (.var (a+2)) (.var (b+2))) (.succ (.add (.var (a+2)) (.var (b+2))))) Ka) (Z2 ?_ ?_)
   . exact Z7 (.var (z+2)) (.add (.var 1) (.var (b+2))) Ka
   . exact K0 (Z7 (.add (.var 1) (.var 1)) (.var 0) Ka) (Z7 (.succ (.add (.var 1) (.var 1))) (.var 0) Ka)
 . intro env;unfold Qa
   generalize (env a+env b)*(env a+env b+1)=W
   constructor
   . intro h;refine ⟨W/2,W,rfl,by omega,by omega⟩
   . rintro ⟨q,w,hw,hz,hq⟩;subst hw;omega
lemma Lz (v c m:Nat) (hm:0 < m):v=c%m↔v < m ∧ ∃ q,c=q*m+v:=by
 constructor
 . intro h;subst h;refine ⟨Nat.mod_lt _ hm,c/m,?_⟩;have:=Nat.div_add_mod c m;rw[aJ] at this;omega
 . rintro ⟨E,q,hq⟩;subst hq;rw[aJ,Nat.mul_add_mod,Nat.mod_eq_of_lt E]
lemma L2 (v c d i:Nat):Kb r (λ env=>env v=Qn (env c) (env d) (env i)):=by
 refine Z1 (Q:=λ env=>∃ m,m=1+(env i+1)*env d∧env v < m ∧ ∃ q,env c=q*m+env v) ?_ ?_
 . apply Z6
   refine Z2 (Z7 (.var 0) (.succ (.mul (.succ (.var (i+1))) (.var (d+1)))) (λ env=>by
      show env 0=1+(env (i+1)+1)*env (d+1)↔env 0=(env (i+1)+1)*env (d+1)+1
      omega)) (Z2 ?_ ?_)
   . exact Kn (.var (v+1)) (.var 0) Ka
   . apply Z6;exact Z7 (.var (c+2)) (.add (.mul (.var 0) (.var 1)) (.var (v+2))) Ka
 . intro env;unfold Qn;rw[Lz _ _ _ (by omega)]
   constructor
   . rintro ⟨I,q,J⟩;exact ⟨_,rfl,I,q,J⟩
   . rintro ⟨m,hm,I,q,J⟩;subst hm;exact ⟨I,q,J⟩
end Calc
end OMA.mo_217707_proof
namespace OMA.mo_217707_proof
open OMA.S_mo_217707
open Classical
lemma Li (F:Nat->(List Nat->Prop)) (e n c d:Nat):Qf F (Qa e (Qa n (Qa c d)))↔F e (Qk n c d):=by
 constructor
 . rintro ⟨e',n',c',d',h,hF⟩;obtain ⟨I,J⟩:=K5 h;obtain ⟨V,h4⟩:=K5 J;obtain ⟨h5,h6⟩:=K5 h4;subst I V h5 h6;exact hF
 . intro h;exact ⟨e,n,c,d,rfl,h⟩
lemma Ld (n c d i:Nat):(Qk n c d)[i]?=if i<n then some (Qn c d i) else none:=by
 by_cases h:i<n
 . rw[if_pos h];simp[Qk,h]
 . rw[if_neg h];simp[Qk];omega
lemma Mn (n c d:Nat):(Qk n c d).length=n:=by simp[Qk]
lemma Lu (b:Nat->Nat) (n c d:Nat):Qr b (Qk n c d) ↔ ∀ i,i<n->Qn c d i<b i:=by
 constructor
 . intro h i U;apply h i;rw[Ld,if_pos U]
 . intro h i v E;rw[Ld] at E;by_cases U:i<n
   . rw[if_pos U] at E
     cases E
     exact h i U
   . rw[if_neg U] at E
     cases E
def Kp (r:Nat->Nat) (N K:Nat) (i:Nat):Nat:=if i<N then K else r i
lemma L0 (F:Nat->(List Nat->Prop)) (r:Nat->Nat) (e:Nat) (O:Qq (F e)) (hh:Qo (F e)->∃ p,Qw (F e) p∧Qh r p):S_mo_217707.IsWellFounded (F e) ↔ ∀ N K,∃ n,∀ c d, (∀ i,i<n->Qn c d i<Kp r N K i)->¬ F e (Qk n c d):=by
 constructor
 . intro hD N K;have I:¬ Qt (Qe (F e) (Kp r N K)):=by intro hC;obtain ⟨p,hp⟩:=(konig (F e) (Kp r N K) O).2 hC;exact hD ⟨p,λ n=>(hp n).1⟩
   apply byContradiction;intro J;apply I;intro n;apply byContradiction;intro V;apply J;refine ⟨n,λ c d hb hF=>V ⟨Qk n c d,Mn n c d,hF,?_⟩⟩
   exact (Lu _ _ _ _).2 hb
 . intro h hE;obtain ⟨p,hp,N,hN⟩:=hh hE;obtain ⟨n,Z⟩:=h N (Kr p N+1);obtain ⟨c,d,hU⟩:=L6 (Qd p n);rw[Z3] at hU;apply Z c d
   . intro i U;have I:=congrArg (λ l=>l[i]?) hU
     rw[Ld,if_pos U,Lr p n i U] at I;rw[Option.some.inj I];unfold Kp;by_cases hiN:i<N
     . rw[if_pos hiN];have:=Lo p N i hiN;omega
     . rw[if_neg hiN];exact hN i (by omega)
   . rw[hU];exact hp n
section Collapse
variable {r:Nat->Nat}
lemma Lv (n c d N K:Nat):Kb r (λ env=>∀ i,i<env n->Qn (env c) (env d) i<Kp r (env N) (env K) i):=by
 apply Kx;apply Lg (Kn (.var 0) (.var (n+1)) Ka)
 refine Z1 (Q:=λ env=>∃ v,v=Qn (env (c+1)) (env (d+1)) (env 0) ∧ ((env 0<env (N+1)∧v<env (K+1))∨(¬ env 0<env (N+1)∧v < r (env 0)))) ?_ ?_
 . apply Z6;refine Z2 (L2 0 (c+2) (d+2) 1) (K0 (Z2 ?_ ?_) (Z2 ?_ ?_))
   . exact Kn (.var 1) (.var (N+2)) Ka
   . exact Kn (.var 0) (.var (K+2)) Ka
   . exact Z9 (Kn (.var 1) (.var (N+2)) Ka)
   . exact Kn (.var 0) (.oracle (.var 1)) Ka
 . intro env;show _<(if env 0<env (N+1) then env (K+1) else r (env 0))↔_;constructor
   . intro h;refine ⟨_,rfl,?_⟩;by_cases X:env 0<env (N+1)
     . rw[if_pos X] at h;exact aN ⟨X,h⟩
     . rw[if_neg X] at h;exact aI ⟨X,h⟩
   . rintro ⟨v,E,(⟨X,I⟩|⟨X,I⟩)⟩
     . rw[if_pos X,<- E];exact I
     . rw[if_neg X,<- E];exact I
lemma L3 (F:Nat->(List Nat->Prop)) (Y:Ql r (Qf F)) (e n c d:Nat):Kb r (λ env=>Qf F (Qa (env e) (Qa (env n) (Qa (env c) (env d))))):=by
 refine Z1 (Q:=λ env=>∃ z₁,z₁=Qa (env c) (env d) ∧ ∃ z₂,z₂=Qa (env n) z₁ ∧ ∃ z₃,z₃=Qa (env e) z₂∧Qf F z₃) ?_ ?_
 . apply Z6;refine Z2 (K9 0 (c+1) (d+1)) ?_;apply Z6;refine Z2 (K9 0 (n+2) 1) ?_;apply Z6;exact Z2 (K9 0 (e+3) 1) (Le Y 0)
 . intro env;constructor
   . intro h;exact ⟨_,rfl,_,rfl,_,rfl,h⟩
   . rintro ⟨z₁,I,z₂,J,z₃,V,h⟩;subst I J V;exact h
lemma collapse (F:Nat->(List Nat->Prop)) (O:∀ e,Qq (F e)) (Y:Ql r (Qf F)) (hh:∀ e,Qo (F e)->∃ p,Qw (F e) p∧Qh r p):Ql r (λ e=>S_mo_217707.IsWellFounded (F e)):=by
 apply Mg
 refine Z1 (Q:=λ env=>∀ N K,∃ n,∀ c d, (∀ i,i<n->Qn c d i<Kp r N K i)->¬ Qf F (Qa (env 0) (Qa n (Qa c d)))) ?_ ?_
 . apply Kx;apply Kx;apply Z6;apply Kx;apply Kx;exact Lg (Lv 2 1 0 4 3) (Z9 (L3 F Y 5 2 1 0))
 . intro env;rw[L0 F r (env 0) (O _) (hh _)];constructor
   . intro h N K;obtain ⟨n,Z⟩:=h N K;exact ⟨n,λ c d hb hF=>Z c d hb ((Li F _ _ _ _).1 hF)⟩
   . intro h N K;obtain ⟨n,Z⟩:=h N K;exact ⟨n,λ c d hb hF=>Z c d hb ((Li F _ _ _ _).2 hF)⟩
def Ki (a s:Nat):Nat->Nat
 | 0=>a
 | i+1=>i+s
lemma K2 (A:Nat->Prop) (hA:Ql r A):∀ t,Kb r (λ env=>env 0=Qb (Qj A) (λ i=>env (i+1)) t):=by
 intro t
 induction t with
 | var i=>exact Z7 (.var 0) (.var (i+1)) Ka
 | zero=>exact Z7 (.var 0) .zero Ka
 | succ t ih =>
   refine Z1 (Q:=λ env=>∃ z,z=Qb (Qj A) (λ i=>env (i+1)) t ∧ env 0=z+1) ?_ ?_
   . apply Z6;refine Z2 (Z1 (Z5 ih (Ki 0 2)) Ka) ?_;exact Z7 (.var 1) (.succ (.var 0)) Ka
   . intro env;constructor
     . intro h;exact ⟨_,rfl,h⟩
     . rintro ⟨z,hz,h⟩;subst hz;exact h
 | add a b iha ihb =>
   refine Z1 (Q:=λ env=>∃ z₁ z₂,z₁=Qb (Qj A) (λ i=>env (i+1)) a ∧ z₂=Qb (Qj A) (λ i=>env (i+1)) b∧env 0=z₁+z₂) ?_ ?_
   . apply Z6;apply Z6
     refine Z2 (Z1 (Z5 iha (Ki 1 3)) Ka) (Z2 (Z1 (Z5 ihb (Ki 0 3)) Ka) ?_)
     exact Z7 (.var 2) (.add (.var 1) (.var 0)) Ka
   . intro env;constructor
     . intro h;exact ⟨_,_,rfl,rfl,h⟩
     . rintro ⟨z₁,z₂,I,J,h⟩;subst I J;exact h
 | mul a b iha ihb =>
   refine Z1 (Q:=λ env=>∃ z₁ z₂,z₁=Qb (Qj A) (λ i=>env (i+1)) a ∧ z₂=Qb (Qj A) (λ i=>env (i+1)) b∧env 0=z₁*z₂) ?_ ?_
   . apply Z6;apply Z6
     refine Z2 (Z1 (Z5 iha (Ki 1 3)) Ka) (Z2 (Z1 (Z5 ihb (Ki 0 3)) Ka) ?_)
     exact Z7 (.var 2) (.mul (.var 1) (.var 0)) Ka
   . intro env;constructor
     . intro h;exact ⟨_,_,rfl,rfl,h⟩
     . rintro ⟨z₁,z₂,I,J,h⟩;subst I J;exact h
 | oracle t ih =>
   refine Z1 (Q:=λ env=>∃ z,z=Qb (Qj A) (λ i=>env (i+1)) t ∧ ((A z∧env 0=1)∨(¬ A z∧env 0=0))) ?_ ?_
   . apply Z6;refine Z2 (Z1 (Z5 ih (Ki 0 2)) Ka) (K0 ?_ ?_)
     . exact Z2 (Le hA 0) (Z7 (.var 1) (.succ .zero) Ka)
     . exact Z2 (Z9 (Le hA 0)) (Z7 (.var 1) .zero Ka)
   . intro env;show env 0=Qj A (Qb (Qj A) (λ i=>env (i+1)) t)↔_
     generalize Qb (Qj A) (λ i=>env (i+1)) t=z
     unfold Qj;constructor
     . intro h;refine ⟨_,rfl,?_⟩;by_cases hz:A z
       . rw[if_pos hz] at h;exact aN ⟨hz,h⟩
       . rw[if_neg hz] at h;exact aI ⟨hz,h⟩
     . rintro ⟨z',hz,(⟨I,J⟩|⟨I,J⟩)⟩
       . subst hz;rw[if_pos I];exact J
       . subst hz;rw[if_neg I];exact J
lemma L4 (A:Nat->Prop) (hA:Ql r A):∀ ψ,Kb r (λ env=>Qi (Qj A) env ψ):=by
 intro ψ
 induction ψ with
 | eq a b =>
   refine Z1 (Q:=λ env=>∃ y₁ y₂,y₁=Qb (Qj A) env a ∧ y₂=Qb (Qj A) env b∧y₁=y₂) ?_ ?_
   . apply Z6;apply Z6
     refine Z2 (Z1 (Z5 (K2 A hA a) (Ki 1 2)) Ka) (Z2 (Z1 (Z5 (K2 A hA b) (Ki 0 2)) Ka) ?_)
     exact Z7 (.var 1) (.var 0) Ka
   . intro env;constructor
     . intro h;exact ⟨_,_,rfl,rfl,h⟩
     . rintro ⟨y₁,y₂,I,J,h⟩;subst I J;exact h
 | lt a b =>
   refine Z1 (Q:=λ env=>∃ y₁ y₂,y₁=Qb (Qj A) env a ∧ y₂=Qb (Qj A) env b∧y₁<y₂) ?_ ?_
   . apply Z6;apply Z6
     refine Z2 (Z1 (Z5 (K2 A hA a) (Ki 1 2)) Ka) (Z2 (Z1 (Z5 (K2 A hA b) (Ki 0 2)) Ka) ?_)
     exact Kn (.var 1) (.var 0) Ka
   . intro env;constructor
     . intro h;exact ⟨_,_,rfl,rfl,h⟩
     . rintro ⟨y₁,y₂,I,J,h⟩;subst I J;exact h
 | not φ ih=>exact Z1 (Z9 ih) Ka
 | and φ ψ ih1 ih2=>exact Z1 (Z2 ih1 ih2) Ka
 | ex φ ih=>exact Z1 (Lf ih) Ka
lemma arith_trans (A P:Nat->Prop) (hA:Ql r A) (hP:Ql (Qj A) P):Ql r P:=by
 obtain ⟨ψ,hψ⟩:=hP;obtain ⟨φ,hφ⟩:=L4 A hA ψ;exact ⟨φ,λ x=>(hψ x).trans (hφ _)⟩
end Collapse
lemma iterated (r:Nat->Nat) (F:Nat->Nat->(List Nat->Prop)) (O:∀ k e,Qq (F k e)) (X:Ql r (Qf (F 0))) (hX:∀ k,Ql (Qj (λ e=>S_mo_217707.IsWellFounded (F k e))) (Qf (F (k+1)))) (hh:∀ k e,Qo (F k e)->∃ p,Qw (F k e) p∧Qh r p):∀ k:Nat,Ql r (λ e=>S_mo_217707.IsWellFounded (F k e)):=by
 intro k
 induction k with
 | zero=>exact collapse (F 0) (O 0) X (hh 0)
 | succ k ih=>exact collapse (F (k+1)) (O (k+1)) (arith_trans _ _ ih (hX k)) (hh (k+1))
end OMA.mo_217707_proof
theorem OMA.solution : type_of% @OMA.S_mo_217707.main := ⟨⟨OMA.mo_217707_proof.hle_refl,OMA.mo_217707_proof.hle_trans,OMA.mo_217707_proof.centered, λ k c=>⟨_,OMA.mo_217707_proof.extK_spec k c⟩, λ g c=>⟨_,OMA.mo_217707_proof.bndG_spec g c⟩, OMA.mo_217707_proof.generic⟩, ⟨λ T b O=>OMA.mo_217707_proof.konig T b O, λ T r O hh=>OMA.mo_217707_proof.bounding T r O hh⟩, λ T O=>OMA.mo_217707_proof.kb_equiv T O, ⟨λ _ F O Y hh=>OMA.mo_217707_proof.collapse F O Y hh, λ _ A P hA hP=>OMA.mo_217707_proof.arith_trans A P hA hP, OMA.mo_217707_proof.iterated⟩, OMA.mo_217707_proof.tarski⟩
