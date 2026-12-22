import OMAStatements.S_mo_91414
import Mathlib
open Bool renaming false_eq_true → bK
open Equiv renaming Perm → aA,swap → aI,swap_apply_left → aJ,ext → aK,swap_apply_def → aN,swap_apply_self → aW,swap_apply_right → aX,swap_apply_of_ne_of_ne → bJ
open Fin renaming ext → aC,lt_iff_val_lt_val → aF,le_iff_val_le_val → aO,ext_iff → aV
open Finset renaming mem_filter → aD,mem_univ → aE,univ → aM,mem_coe → aQ,sum_eq_zero → aS,sum_congr → aY,mem_range → bA,card_nbij' → bD,sum_sub_distrib → bG,sum_eq_single → bL,range → bN
open Equiv.Perm renaming mul_apply → bR,one_apply → bS
open List renaming getD_cons_succ → bC,all_eq_true → bP
open Nat renaming eq_or_lt_of_le → aL,lt_or_ge → aT,strong_induction_on → bI,sub_self → bO
open Or renaming inr → aP
open Polynomial renaming X → aB,coeff_zero → aG,C_1 → aH,finsetSum_coeff → aR,C_neg → aU,C_0 → aZ,C → bB,coeff_C_mul_X_pow → bE,coeff_sub → bH,coeff_one → bM
open OMA.S_mo_91414 renaming IsMinCosetRep → Qa,coxeterLen → Qb,simpleRefl → Qc,gr24Parabolic → Qd,projParabolic → Qe,BruhatLe → Qf,IsParabolicBarBasis → Qg,IsParabolicKL → Qh,polyRev → Qi,heckeT → Qj,heckeTilde → Qk
namespace OMA.mo_91414_proof
open OMA.S_mo_91414
abbrev Pm (n:ℕ):=aA (Fin n)
abbrev FS (n:ℕ):=Finset (Fin (n-1))
abbrev PZ:=Polynomial ℤ
abbrev TB:=List (ℕ×ℕ×List ℤ)
section Perm
variable {n:ℕ} (s:Fin (n-1))
def lo:Fin n:=⟨s.1,by have:=s.isLt;omega⟩
def U:Fin n:=⟨s.1+1,by have:=s.isLt;omega⟩
@[simp] lemma K3:(lo s).val=s.1:=rfl
@[simp] lemma K2:(U s).val=s.1+1:=rfl
lemma Kl:Qc s=aI (lo s) (U s):=rfl
lemma Lm (f:Pm n) (x:Fin n):f⁻¹ (f x)=x:=f.symm_apply_apply x
lemma Ll (f:Pm n) (x:Fin n):f (f⁻¹ x)=x:=f.apply_symm_apply x
lemma M0:Qc s*Qc s=1:=by rw[Kl];exact Equiv.swap_mul_self _ _
lemma Nk:(Qc s)⁻¹=Qc s:=by rw[Kl];exact Equiv.swap_inv _ _
lemma Kx (y:Pm n):Qc s*(Qc s*y)=y:=by
 rw[<- mul_assoc,M0,one_mul]
lemma Ly:lo s≠U s:=by intro h;have:=congrArg Fin.val h;simp at this
lemma Lk:lo s<U s:=by rw[aF];simp
lemma Oe {p q:Fin n} (h9:p<q) (Y:¬ (p=lo s∧q=U s)):aI (lo s) (U s) p<aI (lo s) (U s) q:=by
 have hT:¬ (p.1=s.1∧q.1=s.1+1):=λ h=>Y ⟨aC (by rw[h.1];rfl),aC (by rw[h.2];rfl)⟩
 rw[aF] at h9 ⊢;rw[aN,aN]
 split_ifs with I O h3 h4 h3 h4 <;> simp only[aV,K3,K2] at *<;>omega
def Kb (w:Pm n):Finset (Fin n × Fin n):=aM.filter (λ p:Fin n × Fin n=>p.1<p.2∧w p.2<w p.1)
lemma Lt (w:Pm n):Qb w=(Kb w).card:=rfl
lemma Lz {w:Pm n} {p:Fin n × Fin n}:p∈Kb w↔p.1<p.2∧w p.2<w p.1:=by
 simp[Kb]
lemma Ob (v:Pm n) (p:Fin n × Fin n) (hp:p∈(Kb (v*Qc s)).erase (lo s,U s)):(Qc s p.1,Qc s p.2)∈(Kb v).erase (lo s,U s):=by
 rw[Finset.mem_erase,Lz] at hp ⊢;obtain ⟨Y,ht,hU⟩:=hp;have hT:¬ (p.1=lo s∧p.2=U s):=λ h=>Y (Prod.ext h.1 h.2)
 rw[Kl] at hU ⊢;refine ⟨?_,Oe s ht hT,hU⟩;intro he;have e1:aI (lo s) (U s) p.1=lo s:=congrArg Prod.fst he
 have e2:aI (lo s) (U s) p.2=U s:=congrArg Prod.snd he
 have f1:p.1=U s:=by rw[<- aW (lo s) (U s) p.1,e1,aJ]
 have f2:p.2=lo s:=by rw[<- aW (lo s) (U s) p.2,e2,aX]
 rw[f1,f2,aF] at ht;simp at ht
lemma Ot (w:Pm n):((Kb (w*Qc s)).erase (lo s,U s)).card=((Kb w).erase (lo s,U s)).card:=by
 have hw:w=w*Qc s*Qc s:=by rw[mul_assoc,M0,mul_one]
 have tt:∀ x:Fin n,Qc s (Qc s x)=x:=λ x=>by rw[Kl];exact aW _ _ _
 apply bD (λ p=>(Qc s p.1,Qc s p.2)) (λ p=>(Qc s p.1,Qc s p.2))
 . intro p hp;exact Ob s w p hp
 . intro p hp;have hp':p∈(Kb (w*Qc s*Qc s)).erase (lo s,U s):=by rw[<- hw];exact hp
   exact Ob s (w*Qc s) p hp'
 . intro p _;simp only[tt,Prod.mk.eta]
 . intro p _;simp only[tt,Prod.mk.eta]
lemma Li (w:Pm n) (s:Fin (n-1)) (h:w (lo s)<w (U s)):Qb (w*Qc s)=Qb w+1:=by
 have hB:(lo s,U s)∈Kb (w*Qc s):=by rw[Lz];refine ⟨Lk s,?_⟩;simp only[bR,Kl,aJ,aX];exact h
 have haa:(lo s,U s)∉Kb w:=by rw[Lz];rintro ⟨-,O⟩;exact absurd h (not_lt.mpr O.le)
 rw[Lt,Lt,<- Finset.card_erase_add_one hB,Ot, Finset.erase_eq_of_notMem haa]
lemma Mx (w:Pm n) (s:Fin (n-1)) (h:w (U s)<w (lo s)):Qb (w*Qc s)+1=Qb w:=by
 have h':(w*Qc s) (lo s)<(w*Qc s) (U s):=by simp only[bR,Kl,aJ,aX];exact h
 have:=Li (w*Qc s) s h';rw[mul_assoc,M0,mul_one] at this;exact this.symm
lemma Nu (w:Pm n) (s:Fin (n-1)):Qb (w*Qc s)=Qb w+1 ∨ Qb (w*Qc s)+1=Qb w:=by
 rcases lt_or_gt_of_ne (λ e=>Ly s (w.injective e)) with h|h
 . exact Or.inl (Li w s h)
 . exact aP (Mx w s h)
lemma Mw (x:Pm n) (s:Fin (n-1)):Qb x<Qb (x*Qc s)↔x (lo s)<x (U s):=by
 constructor
 . intro h;rcases lt_or_gt_of_ne (λ e=>Ly s (x.injective e)) with h'|h'
   . exact h'
   . have:=Mx x s h';omega
 . intro h;have:=Li x s h;omega
lemma Lw (w:Pm n):Qb w⁻¹=Qb w:=by
 rw[Lt,Lt];apply bD (λ p=>(w⁻¹ p.2,w⁻¹ p.1)) (λ p=>(w p.2,w p.1))
 . intro p hp;rw[aQ,Lz] at hp ⊢;refine ⟨hp.2,?_⟩;simp only[Ll];exact hp.1
 . intro p hp;rw[aQ,Lz] at hp ⊢;refine ⟨hp.2,?_⟩;simp only[Lm];exact hp.1
 . intro p _;simp only[Ll,Prod.mk.eta]
 . intro p _;simp only[Lm,Prod.mk.eta]
lemma Mm (y:Pm n):Qb (Qc s*y)=Qb (y⁻¹*Qc s):=by
 rw[<- Lw (Qc s*y),mul_inv_rev,Nk]
lemma Nq (y:Pm n):Qb (Qc s*y)=Qb y+1 ∨ Qb (Qc s*y)+1=Qb y:=by
 rw[Mm,<- Lw y];exact Nu y⁻¹ s
lemma Oo (y:Pm n):Qb (Qc s*y)≠Qb y:=by
 rcases Nq s y with h|h<;>omega
lemma Oq (y:Pm n) (h:y⁻¹ (U s)<y⁻¹ (lo s)):Qb (Qc s*y)<Qb y:=by
 have:=Mx y⁻¹ s h;rw[Mm,<- Lw y];omega
lemma Of (y:Pm n) (h:Qb (Qc s*y)<Qb y):¬ y⁻¹ (lo s)<y⁻¹ (U s):=by
 intro h';have:=Li y⁻¹ s h';rw[Mm,<- Lw y] at h;omega
lemma Lc (J:FS n) (x:Pm n):Qa J x ↔ ∀ r∈J,x (lo r)<x (U r):=by
 unfold Qa;constructor
 . intro h r hr;exact (Mw x r).mp (h r hr)
 . intro h r hr;exact (Mw x r).mpr (h r hr)
lemma L9 (J:FS n) (s:Fin (n-1)) (y:Pm n) (H:Qa J y) (K:Qb (Qc s*y)<Qb y):Qa J (Qc s*y):=by
 rw[Lc] at H ⊢;intro r hr;have I:=H r hr;have V:=Of s y K;simp only[bR,Kl];apply Oe s I;rintro ⟨e1,e2⟩
 apply V;rw[<- e1,<- e2,Lm,Lm];exact Lk r
lemma Lx:Qb (1:Pm n)=0:=by
 rw[Lt,Finset.card_eq_zero];unfold Kb;rw[Finset.filter_eq_empty_iff];intro p _ h;simp only[bS] at h;exact lt_asymm h.1 h.2
lemma L4:Qb (Qc s)=1:=by
 have:=Li 1 s (by simpa using Lk s)
 rw[one_mul,Lx] at this;exact this
lemma Ok (f:Pm n) (h:∀ i j:Fin n,j.1=i.1+1->f i<f j):f=1:=by
 have hm:StrictMono f:=by
  intro i j hV
  have key:∀ k:ℕ,∀ j:Fin n,j.1=i.1+k+1->f i<f j:=by
   intro k
   induction k with
   | zero=>intro j hj;exact h i j (by omega)
   | succ k ih=>
     intro j hj;have hW:i.1+k+1<n:=by have:=j.isLt;omega
     exact (ih ⟨i.1+k+1,hW⟩ rfl).trans (h ⟨i.1+k+1,hW⟩ j (by show j.1=i.1+k+1+1;omega))
  rw[aF] at hV;exact key (j.1-i.1-1) j (by omega)
 ext x;have I:x<=f x:=hm.le_apply;have O:f x<=x:=hm.apply_le;simp[le_antisymm O I]
lemma O1 (y:Pm n) (H:y≠1):∃ s:Fin (n-1),Qb (Qc s*y)<Qb y:=by
 by_contra Q
 push_neg at Q
 apply H
 have:y⁻¹=1:=by
  apply Ok;intro i j hV;let s:Fin (n-1):=⟨i.1,by have:=j.isLt;omega⟩
  have K:lo s=i:=aC rfl;have hh:U s=j:=aC (by show i.1+1=j.1;omega)
  rcases lt_or_gt_of_ne (λ e=>Ly s (y⁻¹.injective e)) with h'|h'
  . rw[K,hh] at h';exact h'
  . exact absurd (Oq s y h') (not_lt.mpr (Q s))
 exact inv_eq_one.mp this
lemma Mk (w:Pm n) (a j:Fin n):(aM.filter (λ b:Fin n=>b<=a∧w b<=j)).card=(aM.filter (λ b:Fin n=>b<a∧w b<=j)).card + (if w a<=j then 1 else 0):=by
 by_cases hP:w a<=j
 . rw[if_pos hP]
   have:aM.filter (λ b:Fin n=>b<=a∧w b<=j) = insert a (aM.filter (λ b:Fin n=>b<a∧w b<=j)):=by
     ext b;simp only[aD,aE,true_and,Finset.mem_insert];constructor
     . rintro ⟨I,O⟩;rcases I.lt_or_eq with h|h
       . exact aP ⟨h,O⟩
       . exact Or.inl h
     . rintro (h|⟨I,O⟩)
       . subst h;exact ⟨le_rfl,hP⟩
       . exact ⟨I.le,O⟩
   rw[this,Finset.card_insert_of_notMem];simp
 . rw[if_neg hP,add_zero];congr 1;ext b;simp only[aD,aE,true_and];constructor
   . rintro ⟨I,O⟩;refine ⟨lt_of_le_of_ne I ?_,O⟩;rintro rfl;exact hP O
   . rintro ⟨I,O⟩;exact ⟨I.le,O⟩
lemma Mz (x:Pm n):Qf x x:=λ _ _=>le_rfl
lemma Mq {x y z:Pm n} (I:Qf x y) (O:Qf y z):Qf x z:=λ i j=>(O i j).trans (I i j)
lemma Oh {x y:Pm n} (I:Qf x y) (O:Qf y x):x=y:=by
 classical
 by_contra Y;have hex:∃ a,x a≠y a:=by by_contra h;push_neg at h;exact Y (aK h)
 obtain ⟨a,ha,hX⟩:∃ a,x a≠y a ∧ ∀ b,b<a->x b=y b:=by
  let S:=aM.filter (λ a=>x a≠y a)
  have hS:S.Nonempty:=by obtain ⟨a,ha⟩:=hex;exact ⟨a,by simp[S,ha]⟩
  refine ⟨S.min' hS,?_,?_⟩
  . have:=S.min'_mem hS;simpa [S] using this
  . intro b hb;by_contra hb';exact absurd (S.min'_le b (by simp[S,hb'])) (not_le.mpr hb)
 have hC:∀ j,aM.filter (λ b:Fin n=>b<a∧x b<=j) = aM.filter (λ b:Fin n=>b<a∧y b<=j):=by
   intro j;ext b;simp only[aD,aE,true_and];constructor
   . rintro ⟨hb,h⟩;exact ⟨hb,by rw[<- hX b hb];exact h⟩
   . rintro ⟨hb,h⟩;exact ⟨hb,by rw[hX b hb];exact h⟩
 rcases lt_or_gt_of_ne ha with h|h
 . have k:=O a (x a);rw[Mk,Mk,hC,if_pos le_rfl,if_neg (not_le.mpr h)] at k;omega
 . have k:=I a (y a);rw[Mk,Mk,hC,if_pos le_rfl,if_neg (not_le.mpr h)] at k;omega
end Perm
section Hecke
variable {n:ℕ} (J:FS n) (u:Bool) (s:Fin (n-1))
 (v:Pm n->PZ)
lemma L3 {y:Pm n} (H:¬ Qa J y):Qj J u s v y=0:=by
 simp only[Qj];rw[if_neg H]
lemma Mc {y:Pm n} (H:Qa J y) (E:¬ Qa J (Qc s*y)):Qj J u s v y=(if u then aB else -1)*v y:=by
 simp only[Qj];rw[if_pos H,if_neg E]
lemma Lv {y:Pm n} (H:Qa J y) (E:Qa J (Qc s*y)) (K:Qb (Qc s*y)<Qb y):Qj J u s v y=(aB-1)*v y+v (Qc s*y):=by
 simp only[Qj];rw[if_pos H,if_pos E,if_pos K]
lemma Kq {y:Pm n} (H:Qa J y) (E:Qa J (Qc s*y)) (K:¬ Qb (Qc s*y)<Qb y):Qj J u s v y=aB*v (Qc s*y):=by
 simp only[Qj];rw[if_pos H,if_pos E,if_neg K]
lemma K7 (y:Pm n):Qk J u s v y=Qj J u s v y-(aB-1)*v y:=rfl
lemma Nx (y:Pm n) (H:Qa J y):Qk J u s (Qj J u s v) y=aB*v y:=by
 rw[K7];by_cases E:Qa J (Qc s*y)
 . by_cases K:Qb (Qc s*y)<Qb y
   . have e1:=Lv J u s v H E K
     have hN:¬ Qb (Qc s*(Qc s*y)) < Qb (Qc s*y):=by rw[Kx];omega
     have e2:=Kq J u s v E (by rw[Kx];exact H) hN
     rw[Kx] at e2;rw[Lv J u s _ H E K,e1,e2];ring
   . have hY:Qb y<Qb (Qc s*y):=by
       have:=Oo s y;omega
     have e1:=Kq J u s v H E K
     have hN:Qb (Qc s*(Qc s*y)) < Qb (Qc s*y):=by rw[Kx];exact hY
     have e2:=Lv J u s v E (by rw[Kx];exact H) hN
     rw[Kx] at e2;rw[Kq J u s _ H E K,e1,e2];ring
 . rw[Mc J u s _ H E,Mc J u s v H E]
   cases u<;>simp<;>ring
end Hecke
lemma Oi (d e:ℕ) (p:PZ) (h:∀ k,k<=d->d-k=e->p.coeff k=0):(Qi d p).coeff e=0:=by
 unfold Qi;rw[aR];apply aS;intro k hk;rw[bE];split_ifs with he
 . exact h k (by simp at hk;omega) he.symm
 . rfl
lemma Op (d:ℕ) (p q:PZ):Qi d (p-q)=Qi d p-Qi d q:=by
 unfold Qi;rw[<- bG];apply aY rfl;intro k _;rw[bH,Polynomial.C_sub,sub_mul]
lemma Ms (d:ℕ):Qi d 0=0:=by unfold Qi;simp
lemma Ol (p q:PZ) (d:ℕ) (h:∀ e,e<=d->p.coeff e=0):(p*q).coeff d=0:=by
 rw[Polynomial.coeff_mul];apply aS;intro x G;rw[h x.1 (by have:=Finset.HasAntidiagonal.mem_antidiagonal.mp G;omega),zero_mul]
section KL
variable {n:ℕ} (J:FS n)
lemma Ny (u:Bool) (B₁ B₂:Pm n->Pm n->PZ) (I:Qg J u B₁) (O:Qg J u B₂):∀ y,Qa J y->∀ x,B₁ y x=B₂ y x:=by
 intro y
 induction hk:Qb y using bI generalizing y with
 | _ k ih=>
   intro H x;by_cases h1y:y=1
   . subst h1y;rw[I.1 x,O.1 x]
   . obtain ⟨s,hs⟩:=O1 y h1y;have E:=L9 J s y H hs;rw[I.2.2 y H s E hs x,O.2.2 y H s E hs x]
     have:B₁ (Qc s*y)=B₂ (Qc s*y):=by funext x';exact ih _ (by rw[<- hk];exact hs) _ rfl E x'
     rw[this]
lemma Nt (B P₁ P₂:Pm n->Pm n->PZ) (hI:∀ x,Qa J x->B x x=1) (hG:∀ z x,Qa J z->Qa J x->Qb z<Qb x->B z x=0) (I:Qh J B P₁) (O:Qh J B P₂):∀ x y,Qa J x->Qa J y->P₁ x y=P₂ x y:=by
 classical
 intro x y G H;have ⟨a1,b1,c1,d1⟩:=I y H;have ⟨a2,b2,c2,d2⟩:=O y H
 obtain ⟨D,hD⟩:∃ D:Pm n->PZ,∀ z,D z=P₁ z y-P₂ z y:=⟨λ z=>P₁ z y-P₂ z y,λ z=>rfl⟩
 suffices hsuf:D x=0 by rw[hD] at hsuf;exact sub_eq_zero.mp hsuf
 have h7:∀ z,(¬ Qa J z∨(z≠y∧Qb y<=Qb z))->D z=0:=λ z hz=>by simp only[hD,b1 z hz,b2 z hz,sub_zero]
 have hDy:D y=0:=by simp only[hD,a1,a2,sub_self]
 have hC:∀ z,Qa J z->Qb z<Qb y -> ∀ d,Qb y-Qb z<=2*d->(D z).coeff d=0:=by
   intro z hz hzl d V;simp only[hD,bH,c1 z hz hzl d V,c2 z hz hzl d V,sub_zero]
 have heq:∀ x,Qa J x -> ∑ z∈aM.filter (Qa J), Qi (Qb y-Qb z) (D z)*B z x=D x:=by
   intro x G;simp only[hD,Op,sub_mul,bG];rw[d1 x G,d2 x G]
 have main:∀ m:ℕ,∀ x,Qa J x->Qb y-Qb x=m->D x=0:=by
  intro m
  induction m using bI with
  | _ m ih=>
    intro x G hm;by_cases hA:x=y
    . rw[hA];exact hDy
    by_cases ho:Qb y<=Qb x
    . exact h7 x (aP ⟨hA,ho⟩)
    push_neg at ho
    ext d;rw[aG];by_cases V:Qb y-Qb x<=2*d
    . exact hC x G ho d V
    push_neg at V
    rw[<- heq x G,aR];apply aS;intro z hz;rw[aD] at hz
    rcases lt_trichotomy (Qb z) (Qb x) with hJ|hJ|hJ
    . rw[hG z x hz.2 G hJ,mul_zero,aG]
    . apply Ol;intro e he;apply Oi;intro k hk hke;exact hC z hz.2 (by omega) k (by omega)
    . have:D z=0:=ih (Qb y-Qb z) (by omega) z hz.2 rfl
      rw[this,Ms,zero_mul,aG]
 exact main _ x G rfl
lemma Om (B P:Pm n->Pm n->PZ) (hI:∀ x,Qa J x->B x x=1) (hG:∀ z x,Qa J z->Qa J x->B z x≠0->Qf x z) (hP:Qh J B P):∀ x y,Qa J x->Qa J y->P x y≠0->Qf x y:=by
 classical
 intro x y G H;have ⟨a1,b1,c1,d1⟩:=hP y H;let R:Pm n->Pm n->Prop:=λ z x=>Qf x z∧x≠z
 haveI:IsTrans (Pm n) R:=⟨λ a b c hZ h5=>⟨Mq h5.1 hZ.1,
   λ e=>h5.2 (Oh h5.1 (by subst e;exact hZ.1))⟩⟩
 haveI:Std.Irrefl R:=⟨λ a h=>h.2 rfl⟩
 have hwf:WellFounded R:=Finite.wellFounded_of_trans_of_irrefl R
 revert G
 refine hwf.induction (C:=λ x=>Qa J x->P x y≠0->Qf x y) x ?_
 intro x ih G Y;by_cases hA:x=y
 . rw[hA];exact Mz y
 by_cases ho:Qb y<=Qb x
 . exact absurd (b1 x (aP ⟨hA,ho⟩)) Y
 push_neg at ho
 obtain ⟨d,V⟩:∃ d,(P x y).coeff d≠0:=by by_contra h;push_neg at h;exact Y (Polynomial.ext (by simpa using h))
 have hd2:2*d<Qb y-Qb x:=by by_contra h;push_neg at h;exact V (c1 x G ho d h)
 rw[<- d1 x G,aR] at V;obtain ⟨z,hz,hM⟩:=Finset.exists_ne_zero_of_sum_ne_zero V;rw[aD] at hz
 have hJ:z≠x:=by intro e;apply hM;rw[e];apply Ol;intro e he;apply Oi;intro k hk hke;exact c1 x G ho k (by omega)
 have hBz:B z x≠0:=by intro Z;apply hM;rw[Z,mul_zero,aG]
 have hPz:P z y≠0:=by intro Z;apply hM;rw[Z,Ms,zero_mul,aG]
 have hxz:Qf x z:=hG z x hz.2 G hBz;exact Mq hxz (ih z ⟨hxz,λ e=>hJ e.symm⟩ hz.2 hPz)
end KL
section Chain
variable {n:ℕ} {x y:Pm n} (u:Bool)
def Ka (h:0<n):Fin n:=⟨n-1,by omega⟩
@[simp] lemma Mj (h:0<n):(Ka h).val=n-1:=rfl
def Z1 (x:Pm n):ℕ:=if h:0<n then (x (Ka h)).val else 0
lemma Z7 (h:0<n) (x:Pm n):Z1 x=(x (Ka h)).val:=by unfold Z1;rw[dif_pos h]
lemma La (h:0<n) (x:Pm n):Z1 x<n:=by rw[Z7 h];exact (x (Ka h)).isLt
def wf (c:Fin n) (p:Fin n):Fin n:=⟨if p.1=n-1 then c.1 else if p.1<c.1 then p.1 else p.1+1,by have:=c.isLt;have:=p.isLt;split_ifs<;>omega⟩
lemma Nl (c:Fin n):Function.Injective (wf c):=by
 intro p q h;have h':=congrArg Fin.val h;simp only[wf] at h';have:=c.isLt;have:=p.isLt;have:=q.isLt;apply aC;split_ifs at h'<;>omega
noncomputable def wc (c:Fin n):Pm n:=Equiv.ofBijective (wf c) (Finite.injective_iff_bijective.mp (Nl c))
lemma Ko (c p:Fin n):(wc c p).val=if p.1=n-1 then c.1 else if p.1<c.1 then p.1 else p.1+1:=rfl
lemma N5 (r:Fin (n-1)):r∈Qe n↔r.1+1<n-1:=by simp[Qe]
lemma Lf (c:Fin n):Qa (Qe n) (wc c):=by rw[Lc];intro r hr;rw[N5] at hr;rw[aF,Ko,Ko,K3,K2];have:=c.isLt;split_ifs<;>omega
lemma Ma (h:0<n) (c:Fin n):wc c (Ka h)=c:=by apply aC;rw[Ko,Mj,if_pos rfl]
lemma K5 (h:0<n) (c:Fin n):Z1 (wc c)=c.1:=by rw[Z7 h,Ma]
lemma L6 (c:Fin n) (Q:c.1=n-1):wc c=1:=by
 refine aK (λ p=>aC ?_)
 rw[Ko,bS];have:=p.isLt;split_ifs<;>omega
lemma Mr:Qa (Qe n) (1:Pm n):=by rw[Lc];intro r _;exact Lk r
lemma Nw (G:Qa (Qe n) x):∀ p q:Fin n,q.1=p.1+1->q.1<n-1->(x p).val<(x q).val:=by
 rw[Lc] at G;intro p q h9 hq;let r:Fin (n-1):=⟨p.1,by omega⟩
 have e1:lo r=p:=aC rfl;have e2:U r=q:=aC (by show p.1+1=q.1;omega)
 have:=G r (by rw[N5];show p.1+1<n-1;omega)
 rw[e1,e2,aF] at this;exact this
lemma Nv (G:Qa (Qe n) x):∀ k:ℕ,∀ p q:Fin n,q.1=p.1+k->q.1<n-1->(x p).val+k<=(x q).val:=by
 intro k
 induction k with
 | zero=>
   intro p q h _;have:p=q:=aC (by omega)
   subst this;simp
 | succ k ih=>
   intro p q h hq;have:=q.isLt;let m:Fin n:=⟨p.1+k,by omega⟩
   have I:=ih p m rfl (by show p.1+k<n-1;omega)
   have O:=Nw G m q (by show q.1=p.1+k+1;omega) hq
   omega
lemma K4 (h:0<n) (G:Qa (Qe n) x):x=wc (x (Ka h)):=by
 obtain ⟨c,Q⟩:∃ c,x (Ka h)=c:=⟨_,rfl⟩;rw[Q];have mono:=Nv G
 have xinj:∀ q:Fin n,(x q).val=c.1->q.1=n-1:=by
  intro q hq;have I:x q=x (Ka h):=by rw[Q];exact aC hq
  rw[x.injective I];rfl
 have lowb:∀ q:Fin n,q.1<n-1->q.1<=(x q).val:=by
  intro q hq;have:=mono q.1 ⟨0,h⟩ q (by simp) hq
  omega
 have upb:∀ q:Fin n,q.1<n-1->(x q).val<=q.1+1:=by
  intro q hq;let t:Fin n:=⟨n-2,by omega⟩
  have htv:t.1=n-2:=rfl;have:=mono (n-2-q.1) q t (by omega) (by omega)
  have:=(x t).isLt;omega
 refine aK (λ p=>aC ?_)
 rw[Ko];have hp:=p.isLt;have hcl:=c.isLt;split_ifs with I O
 . have:p=Ka h:=aC I;rw[this,Q]
 . have hC:=lowb p (by omega)
   by_contra Y;let q:Fin n:=⟨c.1-1,by omega⟩
   have hqv:q.1=c.1-1:=rfl;have hq1:q.1<n-1:=by omega
   have m1:=mono (c.1-1-p.1) p q (by omega) hq1
   have m2:=upb q hq1;have:=xinj q (by omega)
   omega
 . have hup:=upb p (by omega)
   by_contra Y;have hcn:c.1<n-1:=by omega
   have m1:=mono (p.1-c.1) c p (by omega) (by omega)
   have m2:=lowb c hcn;have:=xinj c (by omega)
   omega
lemma No (h:0<n) (G:Qa (Qe n) x) (ho:∀ c:Fin n,Qb (wc c)=n-1-c.1):Qb x=n-1-Z1 x:=by
 rw[K4 h G,ho,K5 h]
lemma L2 (h:0<n) (G:Qa (Qe n) x) (H:Qa (Qe n) y) (e:Z1 x=Z1 y):x=y:=by
 rw[K4 h G,K4 h H];rw[Z7 h,Z7 h] at e;rw[aC e]
lemma Nn (s:Fin (n-1)) (y:Pm n) (h:y⁻¹ (lo s)<y⁻¹ (U s)):Qb (Qc s*y)=Qb y+1:=by
 rw[Mm,<- Lw y];exact Li y⁻¹ s h
lemma L1 (s:Fin (n-1)) (c c':Fin n) (hs:s.1=c.1) (hH:c'.1=c.1+1):Qc s*wc c'=wc c:=by
 refine aK (λ p=>aC ?_)
 rw[bR,Kl,aN];have hp:=p.isLt;have hcl:=c'.isLt
 split_ifs with I O<;>simp only[aV,Ko,K3,K2] at * <;> split_ifs at *<;>omega
lemma Oa (s:Fin (n-1)) (c c':Fin n) (hs:s.1=c.1) (hH:c'.1=c.1+1):(wc c')⁻¹ (lo s)=c:=by
 rw[Equiv.Perm.inv_eq_iff_eq];apply aC;rw[Ko,K3];have:=c'.isLt;split_ifs<;>omega
lemma N9 (h:0<n) (s:Fin (n-1)) (c c':Fin n) (hs:s.1=c.1) (hH:c'.1=c.1+1):(wc c')⁻¹ (U s)=Ka h:=by
 rw[Equiv.Perm.inv_eq_iff_eq];apply aC;rw[Ko,K2,Mj,if_pos rfl];omega
lemma L5 (c:Fin n):Qb (wc c)=n-1-c.1:=by
 have key:∀ k:ℕ,∀ c:Fin n,c.1+k=n-1->Qb (wc c)=k:=by
  intro k
  induction k with
  | zero=>intro c Q;rw[L6 c (by omega),Lx]
  | succ k ih=>
    intro c Q;have hc1:c.1+1<n:=by omega
    let c':Fin n:=⟨c.1+1,hc1⟩;let s:Fin (n-1):=⟨c.1,by omega⟩
    have e:=L1 s c c' rfl rfl;have hh:0<n:=by omega
    have ht:(wc c')⁻¹ (lo s)<(wc c')⁻¹ (U s):=by
     rw[Oa s c c' rfl rfl,N9 hh s c c' rfl rfl,aF, Mj]
     omega
    have:=Nn s (wc c') ht;rw[e,ih c' (by show c.1+1+k=n-1;omega)] at this
    exact this
 exact key (n-1-c.1) c (by have:=c.isLt;omega)
lemma Mi (h:0<n) (G:Qa (Qe n) x):Qb x=n-1-Z1 x:=No h G L5
lemma Ox (s:Fin (n-1)) (y:Pm n) (h:y⁻¹ (lo s)<y⁻¹ (U s)):Qf y (Qc s*y):=by
 intro i j;by_cases hj:j=lo s
 . subst hj;apply Finset.card_le_card_of_injOn (aI (y⁻¹ (lo s)) (y⁻¹ (U s)))
   . intro a ha
     rw[aQ,aD] at ha;rw[aQ,aD];refine ⟨aE _,?_⟩;obtain ⟨-,h6,hK⟩:=ha
     rw[bR,Kl] at hK;rw[aN];split_ifs with I O
     . exfalso;rw[I,Ll,aJ] at hK;exact absurd hK (not_le.mpr (Lk s))
     . rw[O] at h6;exact ⟨h.le.trans h6,(Ll y (lo s)).le⟩
     . refine ⟨h6,?_⟩;have n1:y a≠lo s:=λ e=>I (by rw[<- e,Lm])
       have n2:y a≠U s:=λ e=>O (by rw[<- e,Lm])
       rw[bJ n1 n2] at hK;exact hK
   . exact (Equiv.injective _).injOn
 . apply Finset.card_le_card;intro a ha;simp only[aD,aE,true_and] at ha ⊢;refine ⟨ha.1,?_⟩;have O:=ha.2
   rw[bR,Kl,aN] at O;have hW:j.1≠s.1:=λ e=>hj (aC e)
   rw[aO]
   split_ifs at O with I h3 <;> simp only[aV,aO,K3,K2] at *<;>omega
lemma Oz (c c':Fin n) (hH:c'.1=c.1+1):Qf (wc c') (wc c):=by
 have hh:0<n:=by have:=c'.isLt;omega
 let s:Fin (n-1):=⟨c.1,by have:=c'.isLt;omega⟩
 have e:=L1 s c c' rfl hH
 have ht:(wc c')⁻¹ (lo s)<(wc c')⁻¹ (U s):=by rw[Oa s c c' rfl hH,N9 hh s c c' rfl hH,aF,Mj];have:=c'.isLt;omega
 have:=Ox s (wc c') ht;rw[e] at this;exact this
lemma N8 (a b:Fin n) (hZ:b.1<=a.1):Qf (wc a) (wc b):=by
 have key:∀ k:ℕ,∀ a b:Fin n,a.1=b.1+k->Qf (wc a) (wc b):=by
  intro k
  induction k with
  | zero=>
    intro a b h;have:a=b:=aC (by omega)
    rw[this];exact Mz _
  | succ k ih=>
    intro a b h;have:=a.isLt;let m:Fin n:=⟨b.1+k,by omega⟩
    exact Mq (Oz m a (by show a.1=b.1+k+1;omega)) (ih m b rfl)
 exact key (a.1-b.1) a b (by omega)
lemma Ow (a b:Fin n) (h:Qf (wc a) (wc b)):b.1<=a.1:=by
 by_contra ht
 push_neg at ht
 have hb:=b.isLt;let i:Fin n:=⟨n-2,by omega⟩
 have hiv:i.1=n-2:=rfl;have k:=h i a
 have hac:aM.filter (λ p:Fin n=>p<=i∧wc a p<=a) ⊆
     aM.filter (λ p:Fin n=>p<=i∧wc b p<=a):=by
   intro p hp
   simp only[aD,aE,true_and,aO, Ko] at hp ⊢
   have:=p.isLt;refine ⟨hp.1,?_⟩;have O:=hp.2;split_ifs at O ⊢<;>omega
 have hss:aM.filter (λ p:Fin n=>p<=i∧wc a p<=a) ⊂
     aM.filter (λ p:Fin n=>p<=i∧wc b p<=a):=by
   rw[Finset.ssubset_iff_of_subset hac];refine ⟨a,?_,?_⟩
   . simp only[aD,aE,true_and,aO,Ko];split_ifs<;>omega
   . simp only[aD,aE,true_and,aO,Ko];split_ifs<;>omega
 have:=Finset.card_lt_card hss;omega
lemma Ov (a b:Fin n):Qf (wc a) (wc b)↔b.1<=a.1:=⟨Ow a b,N8 a b⟩
noncomputable def bF:Bool->ℕ->ℕ->PZ
 | true,c,d=>if d=c then 1 else if c<d then 1-aB else 0
 | false,c,d=>if d=c then 1 else if c<d then
     (-aB)^(d-c-1)*(1-aB) else 0
noncomputable def pF:Bool->ℕ->ℕ->PZ
 | true,a,b=>if b<=a then 1 else 0
 | false,a,b=>if a=b∨a=b+1 then 1 else 0
lemma Lj (c:ℕ):bF u c c=1:=by cases u<;>simp[bF]
lemma Kr (c d:ℕ) (h:d<c):bF u c d=0:=by
 cases u<;>simp only[bF] <;> rw[if_neg (show ¬ (d=c) by omega),if_neg (show ¬ (c<d) by omega)]
lemma L8 (c:ℕ):bF u c (c+1)=1-aB:=by
 cases u
 . simp only[bF]
   rw[if_neg (show ¬ (c+1=c) by omega),if_pos (show c<c+1 by omega), show c+1-c-1=0 by omega,pow_zero,one_mul]
 . simp only[bF];rw[if_neg (show ¬ (c+1=c) by omega),if_pos (show c<c+1 by omega)]
lemma My (c d:ℕ) (h:c<d):bF true c d=1-aB:=by simp only[bF];rw[if_neg (show ¬ (d=c) by omega),if_pos h]
lemma Ml (c d:ℕ) (h:c<d):bF false c d=(-aB)^(d-c-1)*(1-aB):=by
 simp only[bF];rw[if_neg (show ¬ (d=c) by omega),if_pos h]
lemma L0 (a b:ℕ) (h:a<b):pF u a b=0:=by
 cases u
 . simp only[pF];rw[if_neg (show ¬ (a=b∨a=b+1) by omega)]
 . simp only[pF];rw[if_neg (show ¬ (b<=a) by omega)]
lemma M1 (a b:ℕ) (I:a≠b) (O:a≠b+1):pF false a b=0:=by simp only[pF];rw[if_neg (show ¬ (a=b∨a=b+1) by omega)]
lemma M2 (b:ℕ):pF false b b=1:=by simp[pF]
lemma Og (b:ℕ):pF false (b+1) b=1:=by simp[pF]
lemma Np (b:ℕ):pF u b b=1:=by
 cases u
 . exact M2 b
 . simp[pF]
open Classical in
noncomputable def K0 (n:ℕ) (u:Bool) (y x:Pm n):PZ:=if Qa (Qe n) x then bF u (Z1 y) (Z1 x) else 0
open Classical in
noncomputable def Ku (n:ℕ) (u:Bool) (x y:Pm n):PZ:=if Qa (Qe n) x then pF u (Z1 x) (Z1 y) else 0
lemma Ks (G:Qa (Qe n) x):K0 n u y x=bF u (Z1 y) (Z1 x):=by
 unfold K0;rw[if_pos G]
lemma Md (G:¬ Qa (Qe n) x):K0 n u y x=0:=by
 unfold K0;rw[if_neg G]
lemma K1 (G:Qa (Qe n) x):Ku n u x y=pF u (Z1 x) (Z1 y):=by
 unfold Ku;rw[if_pos G]
lemma L7 (G:¬ Qa (Qe n) x):Ku n u x y=0:=by
 unfold Ku;rw[if_neg G]
lemma Nm (c d:ℕ) (I:d≠c) (O:d≠c+1):bF u c d=(if u then aB else -1)*bF u (c+1) d - (aB-1)*bF u (c+1) d:=by
 rcases aT d c with h|h
 . rw[Kr u c d h,Kr u (c+1) d (by omega)];ring
 . have h3:c+1<d:=by omega
   cases u
   . rw[Ml c d (by omega),Ml (c+1) d h3, show d-c-1=(d-(c+1)-1)+1 by omega,pow_succ]
     simp only[bK,if_false];ring
   . rw[My c d (by omega),My (c+1) d h3]
     simp only[eq_self_iff_true,if_true];ring
lemma N6 (hn:2<=n) (u:Bool):Qg (Qe n) u (K0 n u):=by
 have Z:0<n:=by omega
 refine ⟨?_,?_,?_⟩
 . intro x;have l1:Z1 (1:Pm n)=n-1:=by rw[Z7 Z];rfl
   by_cases G:Qa (Qe n) x
   . rw[Ks u G,l1];have K:=La Z x;by_cases hu:x=1
     . rw[if_pos hu,hu,l1,Lj]
     . rw[if_neg hu];have Y:Z1 x≠n-1:=by intro e;exact hu (L2 Z G Mr (by rw[e,l1]))
       exact Kr u (n-1) (Z1 x) (by omega)
   . have hu:x≠1:=by
       intro e;rw[e] at G;exact G Mr
     rw[Md u G,if_neg hu]
 . intro y x G;exact Md u G
 . intro y H s E K x;obtain ⟨c,Q⟩:∃ c,y (Ka Z)=c:=⟨_,rfl⟩;have hy':=K4 Z H;rw[Q] at hy'
   have hyv:∀ p,(y p).val = if p.1=n-1 then c.1 else if p.1<c.1 then p.1 else p.1+1:=by
     intro p;rw[hy'];exact Ko c p
   have hcl:=c.isLt
   have hs:s.1=c.1:=by
    have V:=Of s y K;have hP:=Ll y (lo s);have hQ:=Ll y (U s);have Y:y⁻¹ (lo s)≠y⁻¹ (U s):=λ e=>Ly s (y⁻¹.injective e)
    have ht:(y⁻¹ (U s)).val<(y⁻¹ (lo s)).val:=by
     rw[aF] at V;have:(y⁻¹ (lo s)).val≠(y⁻¹ (U s)).val:=λ e=>Y (aC e)
     omega
    have v1:=hyv (y⁻¹ (lo s));have v2:=hyv (y⁻¹ (U s));rw[hP,K3] at v1;rw[hQ,K2] at v2;have:=(y⁻¹ (lo s)).isLt;split_ifs at v1 v2<;>omega
   have hc1:c.1+1<n:=by have:=s.isLt;omega
   have lvy:Z1 y=c.1:=by rw[Z7 Z,Q]
   have lvsy:Z1 (Qc s*y)=c.1+1:=by rw[Z7 Z,bR,Q,Kl];have:c=lo s:=aC hs.symm;rw[this,aJ,K2,K3]
   by_cases G:Qa (Qe n) x
   . have hN:=La Z x;by_cases hdc:Z1 x=c.1
     . have hA:x=y:=L2 Z G H (by rw[hdc,lvy])
       subst hA
       rw[K7,Lv _ u s _ G E K,Ks u G,Ks u G,Ks u E, lvy,lvsy,Kr u (c.1+1) c.1 (by omega)]
       simp only[Lj];ring
     by_cases hdc1:Z1 x=c.1+1
     . have hA:x=Qc s*y:=L2 Z G E (by rw[hdc1,lvsy])
       subst hA;have hv:Qa (Qe n) (Qc s*(Qc s*y)):=by rw[Kx];exact H
       have hY:¬ Qb (Qc s*(Qc s*y)) < Qb (Qc s*y):=by rw[Kx];omega
       rw[K7,Kq _ u s _ G hv hY,Kx,Ks u G,Ks u H, Ks u G,lvy,lvsy,L8,Kr u (c.1+1) c.1 (by omega),Lj]
       ring
     . have hv:¬ Qa (Qe n) (Qc s*x):=by
         intro hv
         have e1:Z1 (Qc s*x)=Z1 x:=by
          rw[Z7 Z,Z7 Z,bR,Kl];rw[Z7 Z] at hdc hdc1;rw[bJ]
          . intro e;apply hdc;rw[e,K3,hs]
          . intro e;apply hdc1;rw[e,K2,hs]
         have e2:Qc s*x=x:=L2 Z hv G e1;have e3:Qc s=1:=by have:=congrArg (· * x⁻¹) e2;simpa using this
         have e4:=congrArg (λ f:Pm n=>f (lo s)) e3
         simp only[Kl,aJ,bS] at e4;exact Ly s e4.symm
       rw[K7,Mc _ u s _ G hv,Ks u G,Ks u G,lvy,lvsy];exact Nm u c.1 (Z1 x) hdc hdc1
   . rw[K7,L3 _ u s _ G,Md u G,Md u G];ring
lemma Nr (h:0<n) {_inst:DecidablePred (Qa (Qe n))} (F:Pm n->PZ):∑ z∈aM.filter (Qa (Qe n)),F z=∑ e:Fin n,F (wc e):=by
 apply Finset.sum_nbij' (λ z=>z (Ka h)) wc
 . intro a _;exact aE _
 . intro a _;rw[aD];exact ⟨aE _,Lf a⟩
 . intro a ha;rw[aD] at ha;exact (K4 h ha.2).symm
 . intro a _;exact Ma h a
 . intro a ha;rw[aD] at ha;exact congrArg F (K4 h ha.2)
lemma Mn (d:ℕ):Qi d 1=aB^d:=by
 unfold Qi;rw[bL 0]
 . simp
 . intro k _ hk;rw[bM,if_neg hk,aZ,zero_mul]
 . intro h;simp at h
lemma Oc (p:Prop) [Decidable p] (d:ℕ) (V:d≠0):(if p then (1:PZ) else 0).coeff d=0:=by
 split_ifs
 . rw[bM,if_neg V]
 . rw[aG]
lemma Ns (a b:ℕ):∀ N:ℕ,∑ i∈bN N, (if b<=i then aB^(i-b)*bF true i a else 0)=(if N<=b then 0 else if N<=a then 1-aB^(N-b) else (if b<=a then 1 else 0)):=by
 intro N
 induction N with
 | zero=>simp
 | succ N ih=>
   rw[Finset.sum_range_succ,ih];rcases aT N b with I|I
   . rw[if_neg (show ¬ (b<=N) by omega),if_pos (show N<=b by omega), if_pos (show N+1<=b by omega),add_zero]
   rw[if_pos (show b<=N by omega),if_neg (show ¬ (N+1<=b) by omega)]
   rcases aT N a with O|O
   . rw[My N a O,if_pos (show N+1<=a by omega)]
     rcases aL I with h3|h3
     . rw[if_pos (show N<=b by omega),show N-b=0 by omega, show N+1-b=1 by omega]
       ring
     . rw[if_neg (show ¬ (N<=b) by omega),if_pos (show N<=a by omega), show N+1-b=(N-b)+1 by omega,pow_succ]
       ring
   . rcases aL O with h3|h3
     . rw[<- h3,Lj,if_neg (show ¬ (a+1<=a) by omega),if_pos (show b<=a by omega)]
       rcases aL I with h4|h4
       . rw[if_pos (show a<=b by omega),show a-b=0 by omega]
         ring
       . rw[if_neg (show ¬ (a<=b) by omega),if_pos (show a<=a by omega)]
         ring
     . rw[Kr true N a h3,mul_zero,add_zero,if_neg (show ¬ (N+1<=a) by omega)]
       rcases aL I with h4|h4
       . rw[if_pos (show N<=b by omega),if_neg (show ¬ (b<=a) by omega)]
       . rw[if_neg (show ¬ (N<=b) by omega),if_neg (show ¬ (N<=a) by omega)]
lemma N4 (hn:2<=n) (u:Bool):Qh (Qe n) (K0 n u) (Ku n u):=by
 have Z:0<n:=by omega
 intro y H;have hb:=La Z y;have lenY:=Mi Z H;refine ⟨?_,?_,?_,?_⟩
 . rw[K1 u H];exact Np u _
 . intro x G;rcases G with G|⟨hA,ho⟩
   . exact L7 u G
   . by_cases hm:Qa (Qe n) x
     . rw[K1 u hm];have ha:=La Z x;rw[Mi Z hm,lenY] at ho;have Y:Z1 x≠Z1 y:=λ e=>hA (L2 Z hm H e)
       exact L0 u _ _ (by omega)
     . exact L7 u hm
 . intro x G ho d V;rw[K1 u G];have hd0:d≠0:=by omega
   cases u
   . simp only[pF];exact Oc _ d hd0
   . simp only[pF];exact Oc _ d hd0
 . intro x G;rw[Nr Z];have ha:=La Z x
   have h8:∀ e:Fin n,
       Qi (Qb y-Qb (wc e)) (Ku n u (wc e) y)*K0 n u (wc e) x = Qi (e.1-Z1 y) (pF u e.1 (Z1 y))*bF u e.1 (Z1 x):=by
     intro e;rw[K1 u (Lf e),Ks u G,K5 Z,L5,lenY];have:=e.isLt;rw[show n-1-Z1 y-(n-1-e.1)=e.1-Z1 y by omega]
   rw[aY rfl (λ e _=>h8 e)]
   rw[Fin.sum_univ_eq_sum_range (λ i=>Qi (i-Z1 y) (pF u i (Z1 y))*bF u i (Z1 x)) n]
   rw[K1 u G]
   generalize Z1 x=a at ha ⊢
   generalize Z1 y=b at hb ⊢
   cases u
   . rw[Finset.sum_eq_add b (b+1) (by omega)]
     . rw[show b+1-b=1 by omega,bO,M2,Og, Mn,Mn,pow_zero,pow_one,one_mul]
       rcases aT a b with I|I
       . rw[Kr false b a I,Kr false (b+1) a (by omega),L0 false a b I]
         ring
       rcases aL I with O|O
       . rw[<- O,Lj,Kr false (b+1) b (by omega),M2]
         ring
       rcases aL (show b+1<=a by omega) with h3|h3
       . rw[<- h3,L8,Lj,Og];ring
       . rw[Ml b a (by omega),Ml (b+1) a h3, M1 a b (by omega) (by omega), show a-b-1=(a-(b+1)-1)+1 by omega,pow_succ]
         ring
     . intro i _ U;rw[M1 i b U.1 U.2,Ms,zero_mul]
     . intro h;exact absurd (Finset.mem_range.mpr hb) h
     . intro h;rw[bA] at h;rw[Kr false (b+1) a (by omega),mul_zero]
   . have:∀ i∈bN n,
         Qi (i-b) (pF true i b)*bF true i a = (if b<=i then aB^(i-b)*bF true i a else 0):=by
       intro i _;by_cases U:b<=i
       . rw[if_pos U];simp only[pF];rw[if_pos U,Mn]
       . rw[if_neg U];simp only[pF];rw[if_neg U,Ms,zero_mul]
     rw[aY rfl this,Ns a b n,if_neg (show ¬ (n<=b) by omega), if_neg (show ¬ (n<=a) by omega)]
     simp only[pF]
end Chain
noncomputable def Z2:List ℤ->PZ
 | []=>0
 | a::l=>bB a+aB*Z2 l
def Kc:List ℤ->List ℤ->List ℤ
 | [],m=>m
 | a::l,[]=>a::l
 | a::l,b::m=>(a+b)::Kc l m
def K6 (c:ℤ):List ℤ->List ℤ
 | []=>[]
 | a::l=>(c*a)::K6 c l
def Kd:List ℤ->List ℤ->List ℤ
 | [],_=>[]
 | a::l,m=>Kc (K6 a m) (0::Kd l m)
def Kw:List (List ℤ)->List ℤ
 | []=>[]
 | a::t=>Kc a (Kw t)
def Km (f:ℕ->ℤ):ℕ->ℕ->List ℤ
 | 0,_=>[]
 | k+1,i=>f i::Km f k (i+1)
def Kv (d:ℕ) (l:List ℤ):List ℤ:=Km (λ i=>l.getD (d-i) 0) (d+1) 0
def Ke (l m:List ℤ):Bool:=(List.range (max l.length m.length)).all (λ d=>l.getD d 0 == m.getD d 0)
lemma Mo (a:ℤ) (l:List ℤ):Z2 (a::l)=bB a+aB*Z2 l:=rfl
lemma Kz:∀ l m:List ℤ,Z2 (Kc l m)=Z2 l+Z2 m
 | [],m=>by simp only[Kc,Z2,zero_add]
 | a::l,[]=>by simp only[Kc,Z2,add_zero]
 | a::l,b::m=>by simp only[Kc,Mo,Kz l m,Polynomial.C_add];ring
lemma Mp (c:ℤ):∀ l:List ℤ,Z2 (K6 c l)=bB c*Z2 l
 | []=>by simp only[K6,Z2,mul_zero]
 | a::l=>by simp only[K6,Mo,Mp c l,Polynomial.C_mul];ring
lemma Z9:∀ l m:List ℤ,Z2 (Kd l m)=Z2 l*Z2 m
 | [],m=>by simp only[Kd,Z2,zero_mul]
 | a::l,m=>by simp only[Kd,Kz,Mp,Mo,Z9 l m,aZ];ring
lemma Od:∀ L:List (List ℤ),Z2 (Kw L)=(L.map Z2).sum
 | []=>rfl
 | a::t=>by simp only[Kw,Kz,Od t,List.map_cons,List.sum_cons]
lemma Z5:∀ (l:List ℤ) (d:ℕ),(Z2 l).coeff d=l.getD d 0
 | [],d=>by simp[Z2]
 | a::l,0=>by simp[Z2]
 | a::l,d+1=>by
  rw[Mo,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul, Z5 l d,bC,if_neg (Nat.succ_ne_zero d),zero_add]
lemma Me:∀ (l:List ℤ) (d:ℕ),l.length<=d->l.getD d 0=0
 | [],_,_=>rfl
 | a::l,0,h=>absurd h (by simp)
 | a::l,d+1,h=>by rw[bC];exact Me l d (by simp at h;omega)
lemma Z3 (l m:List ℤ) (h:Ke l m=true):Z2 l=Z2 m:=by
 ext d;rw[Z5,Z5];by_cases V:d < max l.length m.length
 . unfold Ke at h;rw[bP] at h;have:=h d (List.mem_range.mpr V);simpa using this
 . push_neg at V
   rw[Me l d (by omega),Me m d (by omega)]
lemma N7 (f:ℕ->ℤ):∀ (k i e:ℕ), (Km f k i).getD e 0=if e<k then f (i+e) else 0
 | 0,i,e=>by simp[Km]
 | k+1,i,0=>by simp[Km]
 | k+1,i,e+1=>by
  simp only[Km,bC];rw[N7 f k (i+1) e];by_cases h:e<k
  . rw[if_pos h,if_pos (show e+1<k+1 by omega),show i+1+e=i+(e+1) by omega]
  . rw[if_neg h,if_neg (show ¬ (e+1<k+1) by omega)]
lemma Ou (d e:ℕ) (p:PZ):(Qi d p).coeff e=if e<=d then p.coeff (d-e) else 0:=by
 unfold Qi;rw[aR];simp only[bE];by_cases he:e<=d
 . rw[if_pos he,bL (d-e)]
   . rw[if_pos (show e=d-(d-e) by omega)]
   . intro k hk Y;rw[if_neg];intro h;apply Y;rw[bA] at hk;omega
   . intro h;exact absurd (Finset.mem_range.mpr (show d-e<d+1 by omega)) h
 . rw[if_neg he];apply aS;intro k hk;rw[if_neg];intro h;rw[bA] at hk;omega
lemma Oy (d:ℕ) (l:List ℤ):Qi d (Z2 l)=Z2 (Kv d l):=by
 ext e;rw[Ou,Z5,Z5,Kv,N7];by_cases h:e<=d
 . rw[if_pos h,if_pos (show e<d+1 by omega),zero_add]
 . rw[if_neg h,if_neg (show ¬ (e<d+1) by omega)]
lemma Nh:Z2 [-1,1]=aB-1:=by simp only[Z2,aU,aH,mul_zero,add_zero,mul_one]<;>ring
lemma Lb:Z2 [0,1]=aB:=by simp only[Z2,aZ,aH,mul_zero,add_zero,mul_one,zero_add]<;>ring
lemma Ky:Z2 [1,-1]=1-aB:=by simp only[Z2,aU,aH,mul_zero,add_zero,mul_neg,mul_one]<;>ring
lemma Le:Z2 [1]=1:=by simp only[Z2,aH,mul_zero,add_zero]
lemma Lu:Z2 []=0:=rfl
section Cert
variable {n:ℕ}
instance decMin (J:FS n):DecidablePred (Qa J):=λ x=>inferInstanceAs (Decidable (∀ s∈J,Qb x<Qb (x*Qc s)))
instance decBru (x y:Pm n):Decidable (Qf x y):=inferInstanceAs (Decidable (∀ i j:Fin n, (aM.filter (λ a:Fin n=>a<=i∧y a<=j)).card <= (aM.filter (λ a:Fin n=>a<=i∧x a<=j)).card))
lemma Mg (J:FS n):Qa J (1:Pm n):=by rw[Lc];intro r _;exact Lk r
variable (J:FS n) (u:Bool) (s:Fin (n-1))
def TL (f:Pm n->List ℤ) (x:Pm n):List ℤ:=if Qa J (Qc s*x) then
   (if Qb (Qc s*x)<Qb x then
     Kc (Kd [-1,1] (f x)) (f (Qc s*x))
   else Kd [0,1] (f (Qc s*x)))
 else (if u then Kd [0,1] (f x) else K6 (-1) (f x))
def Ld (f:Pm n->List ℤ) (x:Pm n):List ℤ:=Kc (TL J u s f x) (Kd [1,-1] (f x))
noncomputable def Z6 (f:Pm n->List ℤ) (x:Pm n) :
   PZ:=if Qa J x then Z2 (f x) else 0
lemma Z4 (f:Pm n->List ℤ) {x:Pm n} (G:Qa J x):Z6 J f x=Z2 (f x):=by
 unfold Z6;rw[if_pos G]
lemma Ln (f:Pm n->List ℤ) {x:Pm n} (G:¬ Qa J x):Z6 J f x=0:=by
 unfold Z6;rw[if_neg G]
lemma Os (f:Pm n->List ℤ) (x:Pm n) (G:Qa J x):Qk J u s (Z6 J f) x=Z2 (Ld J u s f x):=by
 rw[K7];unfold Ld TL;have lx:=Z4 J f G;by_cases hv:Qa J (Qc s*x)
 . have lsx:=Z4 J f hv;rw[if_pos hv];by_cases K:Qb (Qc s*x)<Qb x
   . rw[if_pos K,Lv J u s _ G hv K,lx,lsx,Kz,Kz,Z9, Z9,Nh,Ky]
     ring
   . rw[if_neg K,Kq J u s _ G hv K,lx,lsx,Kz,Z9,Z9, Lb,Ky]
     ring
 . rw[if_neg hv,Mc J u s _ G hv,lx]
   cases u
   . simp only[bK,if_false];rw[Kz,Mp,Z9,Ky,aU,aH];ring
   . simp only[eq_self_iff_true,if_true];rw[Kz,Z9,Z9,Lb,Ky];ring
lemma Mh (R:List (Pm n)) (Bt:Pm n->Pm n->List ℤ) (hR:∀ x,Qa J x↔x∈R) (hI:(∀ x∈R,Ke (Bt 1 x) (if x=1 then [1] else [])=true)∧(∀ y∈R,∀ s:Fin (n-1),Qa J (Qc s*y)->Qb (Qc s*y)<Qb y->∀ x∈R,Ke (Bt y x) (Ld J u s (Bt (Qc s*y)) x)=true)):Qg J u (λ y=>Z6 J (Bt y)):=by
 have ⟨I,h3⟩:=hI
 refine ⟨?_,?_,?_⟩
 . intro x;show Z6 J (Bt 1) x=_;by_cases G:Qa J x
   . rw[Z4 J _ G,Z3 _ _ (I x ((hR x).mp G))];by_cases hu:x=1
     . rw[if_pos hu,if_pos hu,Le]
     . rw[if_neg hu,if_neg hu,Lu]
   . have hu:x≠1:=by
       intro e;rw[e] at G;exact G (Mg J)
     rw[Ln J _ G,if_neg hu]
 . intro y x G;show Z6 J (Bt y) x=0;exact Ln J _ G
 . intro y H s E K x;show Z6 J (Bt y) x=Qk J u s (Z6 J (Bt (Qc s*y))) x;by_cases G:Qa J x
   . rw[Os J u s _ x G,Z4 J _ G];exact Z3 _ _ (h3 y ((hR y).mp H) s E K x ((hR x).mp G))
   . rw[K7,L3 J u s _ G,Ln J _ G,Ln J _ G];ring
lemma O2 (R:List (Pm n)) (hR:∀ x,Qa J x↔x∈R) {Bc:DecidablePred (Qa J)}:aM.filter (Qa J)=R.toFinset:=by
 ext z;rw[aD,List.mem_toFinset,hR z];simp
lemma Mf (R:List (Pm n)) (Bt Pt:Pm n->Pm n->List ℤ) (hR:∀ x,Qa J x↔x∈R) (hL:R.Nodup) (hk:(∀ y∈R,Ke (Pt y y) [1]=true)∧(∀ y∈R,∀ x∈R,x≠y->Qb y<=Qb x->Ke (Pt x y) []=true)∧(∀ y∈R,∀ x∈R,Qb x<Qb y->∀ d<(Pt x y).length, Qb y-Qb x<=2*d->(Pt x y).getD d 0=0)∧(∀ y∈R,∀ x∈R,Ke (Kw (R.map λ z=>Kd (Kv (Qb y-Qb z) (Pt z y)) (Bt z x))) (Pt x y)=true)):Qh J (λ y=>Z6 J (Bt y)) (λ x y=>Z6 J (Pt · y) x):=by
 have ⟨k1,k2,k3,k4⟩:=hk
 intro y H;have hO:=(hR y).mp H;refine ⟨?_,?_,?_,?_⟩
 . show Z6 J (Pt · y) y=1
   rw[Z4 J _ H,Z3 _ _ (k1 y hO),Le]
 . intro x G;show Z6 J (Pt · y) x=0
   rcases G with G|⟨Y,hle⟩
   . exact Ln J _ G
   . by_cases hm:Qa J x
     . rw[Z4 J _ hm,Z3 _ _ (k2 y hO x ((hR x).mp hm) Y hle),Lu]
     . exact Ln J _ hm
 . intro x G ht d V;show (Z6 J (Pt · y) x).coeff d=0
   rw[Z4 J _ G,Z5];by_cases hdl:d<(Pt x y).length
   . exact k3 y hO x ((hR x).mp G) ht d hdl V
   . exact Me _ _ (by omega)
 . intro x G
   beta_reduce
   rw[O2 J R hR,List.sum_toFinset _ hL]
   have had:∀ z∈R,Qi (Qb y-Qb z) (Z6 J (Pt · y) z) * Z6 J (Bt z) x = Z2 (Kd (Kv (Qb y-Qb z) (Pt z y)) (Bt z x)):=by
     intro z hz;have hzm:=(hR z).mpr hz;rw[Z4 J _ hzm,Z4 J _ G,Oy,Z9]
   rw[List.map_congr_left had,Z4 J _ G];have:=Z3 _ _ (k4 y hO x ((hR x).mp G));rw[Od,List.map_map] at this;exact this
lemma Z8 {n:ℕ} (x:Pm n):Qa (aM:FS n) x↔x=1:=by
 constructor
 . intro G;rw[Lc] at G;apply Ok;intro i j hV;let r:Fin (n-1):=⟨i.1,by have:=j.isLt;omega⟩
   have e1:lo r=i:=aC rfl;have e2:U r=j:=aC (by show i.1+1=j.1;omega)
   have:=G r (aE _);rw[e1,e2] at this;exact this
 . rintro rfl;exact Mg _
lemma O0 {n:ℕ} {Bc:DecidablePred (Qa (aM:FS n))}:aM.filter (Qa (aM:FS n))=({1}:Finset (Pm n)):=by
 ext z;rw[aD,Finset.mem_singleton,Z8];simp
def Lr (f g:Fin 3->Fin 3) (I:∀ i,g (f i)=i:=by decide) (O:∀ i,f (g i)=i:=by decide):Pm 3:=⟨f,g,I,O⟩
def Mv:Pm 3:=Lr ![0,2,1] ![0,2,1]
def N3:Pm 3:=Lr ![1,0,2] ![1,0,2]
def Mu:Pm 3:=Lr ![1,2,0] ![2,0,1]
def N2:Pm 3:=Lr ![2,0,1] ![1,2,0]
def N1:Pm 3:=Lr ![2,1,0] ![2,1,0]
def Lg:List (Pm 3):=[1,Mv,N3,Mu,N2,N1]
def Lh:List (Pm 3):=[1,Mv,Mu]
def Kh (x:Pm 3):ℕ:=(x 0).val+3*(x 1).val+9*(x 2).val
def Kj (T:TB) (a b:ℕ):List ℤ:=match T.find? (λ e=>e.1 == a && e.2.1 == b) with
 | some e=>e.2.2
 | none=>[]
def J3 (T:TB) (a b:Pm 3):List ℤ:=Kj T (Kh a) (Kh b)
def M4:TB:=[(21,21,[1]),(15,21,[1,-1]),(15,15,[1]),(19,21,[1,-1]),(19,19,[1]), (7,21,[1,-2,1]),(7,15,[1,-1]),(7,19,[1,-1]),(7,7,[1]),(11,21,[1,-2,1]), (11,15,[1,-1]),(11,19,[1,-1]),(11,11,[1]),(5,21,[1,-2,2,-1]), (5,15,[1,-2,1]),(5,19,[1,-2,1]),(5,7,[1,-1]),(5,11,[1,-1]),(5,5,[1])]
def M8:TB:=[(21,21,[1]),(21,15,[1]),(21,19,[1]),(21,7,[1]),(21,11,[1]),(21,5,[1]), (15,15,[1]),(15,7,[1]),(15,11,[1]),(15,5,[1]),(19,19,[1]),(19,7,[1]), (19,11,[1]),(19,5,[1]),(7,7,[1]),(7,5,[1]),(11,11,[1]),(11,5,[1]), (5,5,[1])]
def M3:TB:=[(21,21,[1]),(15,21,[1,-1]),(15,15,[1]),(7,21,[0,-1,1]),(7,15,[1,-1]), (7,7,[1])]
def M7:TB:=[(21,21,[1]),(21,15,[1]),(15,15,[1]),(15,7,[1]),(7,7,[1])]
def Nz:=J3 M4
def Kt:=J3 M8
def N0:=J3 M3
def Mt:=J3 M7
def JE:Finset (Fin (3-1)):=∅
def JA:Finset (Fin (3-1)):={⟨0,by omega⟩}
lemma Lo {x y:Pm 3} (Z:x 0=y 0) (I:x 1=y 1) (O:x 2=y 2):x=y:=aK λ i=>by rcases i with ⟨_|_|_|k,hk⟩<;>first|assumption|exact absurd hk (by omega)
lemma Kk (x:Pm 3):x∈Lg:=by
 have k:∀ a b c:Fin 3,a≠b->a≠c->b≠c->∃ y∈Lg,a=y 0∧b=y 1∧c=y 2:=by decide +kernel
 have i:∀ i j:Fin 3,i≠j->x i≠x j:=λ i j h e=>h (x.injective e)
 obtain ⟨y,hy,a,b,c⟩:=k _ _ _ (i 0 1 (by decide)) (i 0 2 (by decide)) (i 1 2 (by decide))
 rw[Lo a b c];exact hy
lemma Ls (x:Pm 3):Qa JE x↔x∈Lg:=by
 constructor
 . intro _;exact Kk x
 . intro _ s hs;exact absurd hs (Finset.notMem_empty s)
lemma Mb (x:Pm 3):Qa JA x↔x∈Lh:=by
 constructor
 . intro G;have hB:∀ y∈Lg,Qa JA y->y∈Lh:=by decide +kernel
   exact hB x (Kk x) G
 . intro G;have hB:∀ y∈Lh,Qa JA y:=by decide +kernel
   exact hB x G
lemma O3 (l:List ℤ) (h:Z2 l=0):Ke l []=true:=by unfold Ke;rw[bP];intro d _;have:=Z5 l d;rw[h,aG] at this;rw[<- this];rfl
lemma Oj (l:List ℤ):Z2 l≠0↔Ke l []=false:=by
 constructor
 . intro h
   cases hb:Ke l []
   . rfl
   . exact absurd ((Z3 _ _ hb).trans Lu) h
 . intro h Z;rw[O3 l Z] at h;exact absurd h (by decide)
def Lq (f g:Fin 4->Fin 4) (I:∀ i,g (f i)=i:=by decide) (O:∀ i,f (g i)=i:=by decide):Pm 4:=⟨f,g,I,O⟩
def q1:Pm 4:=Lq ![0,2,1,3] ![0,2,1,3]
def q2:Pm 4:=Lq ![0,3,1,2] ![0,2,3,1]
def q3:Pm 4:=Lq ![1,2,0,3] ![2,0,1,3]
def q4:Pm 4:=Lq ![1,3,0,2] ![2,0,3,1]
def q5:Pm 4:=Lq ![2,3,0,1] ![2,3,0,1]
def RG:List (Pm 4):=[1,q1,q2,q3,q4,q5]
def Ki (x:Pm 4):ℕ:=(x 0).val+4*(x 1).val+16*(x 2).val+64*(x 3).val
def J4 (T:TB) (a b:Pm 4):List ℤ:=Kj T (Ki a) (Ki b)
def M5:TB:=[(228,228,[1]),(216,228,[1,-1]),(216,216,[1]),(156,228,[0,-1,1]), (156,216,[1,-1]),(156,156,[1]),(201,228,[0,-1,1]),(201,216,[1,-1]), (201,201,[1]),(141,228,[0,0,1,-1]),(141,216,[1,-2,1]),(141,156,[1,-1]), (141,201,[1,-1]),(141,141,[1]),(78,228,[0,1,-1,-1,1]),(78,216,[0,0,1,-1]), (78,156,[0,-1,1]),(78,201,[0,-1,1]),(78,141,[1,-1]),(78,78,[1])]
def M9:TB:=[(228,228,[1]),(228,216,[1]),(228,78,[0,1]),(216,216,[1]),(216,156,[1]), (216,201,[1]),(216,141,[1]),(216,78,[0,1]),(156,156,[1]),(156,141,[1]), (201,201,[1]),(201,141,[1]),(141,141,[1]),(141,78,[1]),(78,78,[1])]
def M6:TB:=[(228,228,[1]),(216,228,[1,-1]),(216,216,[1]),(156,228,[1,-1]), (156,216,[1,-1]),(156,156,[1]),(201,228,[1,-1]),(201,216,[1,-1]), (201,201,[1]),(141,228,[1,-1]),(141,216,[1,-2,1]),(141,156,[1,-1]), (141,201,[1,-1]),(141,141,[1]),(78,228,[1,-1,-1,1]),(78,216,[1,-1]), (78,156,[1,-1]),(78,201,[1,-1]),(78,141,[1,-1]),(78,78,[1])]
def Na:TB:=[(228,228,[1]),(228,216,[1]),(228,156,[1]),(228,201,[1]),(228,141,[1,1]), (228,78,[1]),(216,216,[1]),(216,156,[1]),(216,201,[1]),(216,141,[1]), (216,78,[1]),(156,156,[1]),(156,141,[1]),(156,78,[1]),(201,201,[1]), (201,141,[1]),(201,78,[1]),(141,141,[1]),(141,78,[1]),(78,78,[1])]
def K8:=J4 M5
def Kf:=J4 M9
def K9:=J4 M6
def Kg:=J4 Na
lemma Lp {x y:Pm 4} (Z:x 0=y 0) (I:x 1=y 1) (O:x 2=y 2) (h3:x 3=y 3):x=y:=aK λ i=>by rcases i with ⟨_|_|_|_|k,hk⟩<;>first|assumption|exact absurd hk (by omega)
lemma Kp (x:Pm 4):Qa Qd x↔x∈RG:=by
 constructor
 . intro G;rw[Lc] at G;have h01:x 0<x 1:=G ⟨0,by decide⟩ (by decide);have hE:x 2<x 3:=G ⟨2,by decide⟩ (by decide)
   have k:∀ a b c d:Fin 4,a<b->c<d->a≠c->a≠d->b≠c->b≠d->∃ y∈RG,a=y 0∧b=y 1∧c=y 2∧d=y 3:=by decide +kernel
   have i:∀ i j:Fin 4,i≠j->x i≠x j:=λ i j h e=>h (x.injective e)
   obtain ⟨y,hy,a,b,c,d⟩:=k _ _ _ _ h01 hE (i 0 2 (by decide)) (i 0 3 (by decide)) (i 1 2 (by decide)) (i 1 3 (by decide))
   rw[Lp a b c d];exact hy
 . intro G;have hB:∀ y∈RG,Qa Qd y:=by decide +kernel
   exact hB x G
end Cert
end OMA.mo_91414_proof
open OMA.S_mo_91414 OMA.mo_91414_proof in
theorem OMA.solution : type_of% @OMA.S_mo_91414.main := by
 have hL:RG.Nodup:=by decide +kernel
 have hF:Qa Qd (1:Pm 4):=Mg _
 refine ⟨λ n J x y z=>⟨Mz x,Mq,Oh,Lx,L4, λ s=>Mw x s,λ s H K=>L9 J s y H K⟩,λ n J u=>⟨λ s v _ y H=>Nx J u s v y H, λ B₁ B₂ I O=>Ny J u B₁ B₂ I O, λ B P₁ P₂ hI hG I O=>Nt J B P₁ P₂ hI hG I O, λ B P hI hG hP=>Om J B P hI hG hP⟩,?_,?_,?_,?_,λ n Bb=>?_,?_⟩
 . intro n hn;have Z:0<n:=by omega
   refine ⟨K0 n false,Ku n false,N6 hn false,N4 hn false,?_,?_⟩
   . intro x y G H;have ha:=La Z x;have hb:=La Z y
     have e:Ku n false x y = (if Qb y=Qb x∨Qb y=Qb x+1 then 1 else 0):=by
       rw[K1 false G,Mi Z G,Mi Z H];simp only[pF];by_cases Q:Z1 x=Z1 y∨Z1 x=Z1 y+1
       . rw[if_pos Q,if_pos (show n-1-Z1 y=n-1-Z1 x ∨ n-1-Z1 y=n-1-Z1 x+1 by omega)]
       . rw[if_neg Q,if_neg (show ¬ (n-1-Z1 y=n-1-Z1 x ∨ n-1-Z1 y=n-1-Z1 x+1) by omega)]
     refine ⟨e,?_⟩;rw[e];split_ifs with Q
     . exact ⟨λ _=>Q,λ _=>one_ne_zero⟩
     . exact ⟨λ h=>absurd rfl h,λ h=>absurd h Q⟩
   . intro hn3;let a:Fin n:=⟨n-1,by omega⟩
     let b:Fin n:=⟨n-3,by omega⟩
     have I:wc a=1:=L6 a rfl;refine ⟨1,wc b,Mr,Lf b,?_,?_,?_⟩
     . rw[<- I];exact N8 a b (by show n-3<=n-1;omega)
     . intro e;have:=congrArg Z1 e;rw[<- I,K5 Z,K5 Z] at this;have hav:a.1=n-1:=rfl;have hbv:b.1=n-3:=rfl;omega
     . have hav:a.1=n-1:=rfl;have hbv:b.1=n-3:=rfl;rw[K1 false Mr,<- I,K5 Z,K5 Z];exact M1 _ _ (by omega) (by omega)
 . intro n hn;have Z:0<n:=by omega
   refine ⟨K0 n true,Ku n true,N6 hn true,N4 hn true,?_⟩;intro x y G H
   have hbr:Qf x y↔Z1 y<=Z1 x:=by rw[K4 Z G,K4 Z H,Ov,K5 Z,K5 Z]
   have e:Ku n true x y=if Z1 y<=Z1 x then 1 else 0:=by rw[K1 true G];simp only[pF]
   rw[e,hbr];refine ⟨λ h=>if_pos h,λ h=>if_neg h,?_⟩
   split_ifs with Q
   . exact ⟨λ _=>Q,λ _=>one_ne_zero⟩
   . exact ⟨λ h=>absurd rfl h,λ h=>absurd h Q⟩
 . refine ⟨λ y=>Z6 Qd (K8 y), λ x y=>Z6 Qd (Kf · y) x, Mh Qd false RG K8 Kp (by constructor<;>decide +kernel), Mf Qd RG K8 Kf Kp hL (by refine ⟨?_,?_,?_,?_⟩<;>decide +kernel),?_,?_,?_⟩
   . intro x y G H;show Z6 Qd (Kf · y) x≠0↔_
     rw[Z4 Qd _ G,Oj]
     have chk:∀ x∈RG,∀ y∈RG,(Ke (Kf x y) []=false ↔ Qf x y∧¬ (Qb x=0∧(Qb y=2∨Qb y=3)) ∧ ¬ (Qb x=2∧Qb y=4)):=by decide +kernel
     exact chk x ((Kp x).mp G) y ((Kp y).mp H)
   . refine ⟨q4,(Kp q4).mpr (by decide),by decide +kernel,by decide +kernel,?_⟩
     show Z6 Qd (Kf · q4) 1=0
     rw[Z4 Qd _ hF];exact (Z3 _ _ (by decide +kernel)).trans Lu
   . have hP:Z6 Qd (Kf · q5) 1=aB:=by
       rw[Z4 Qd _ hF];exact (Z3 _ _ (by decide +kernel)).trans Lb
     refine ⟨q5,(Kp q5).mpr (by decide),by decide +kernel,hP,?_,?_⟩
     . show Z6 Qd (Kf · q5) 1≠0
       rw[hP];exact Polynomial.X_ne_zero
     . show (Z6 Qd (Kf · q5) 1).coeff 0=0
       rw[hP,Polynomial.coeff_X_zero]
 . refine ⟨λ y=>Z6 Qd (K9 y), λ x y=>Z6 Qd (Kg · y) x, Mh Qd true RG K9 Kp (by constructor<;>decide +kernel), Mf Qd RG K9 Kg Kp hL (by refine ⟨?_,?_,?_,?_⟩<;>decide +kernel),?_,?_⟩
   . intro x y G H
     show (Z6 Qd (Kg · y) x≠0↔Qf x y) ∧ (Qf x y->(Z6 Qd (Kg · y) x).coeff 0=1)
     rw[Z4 Qd _ G,Oj,Z5]
     have chk:∀ x∈RG,∀ y∈RG,(Ke (Kg x y) []=false↔Qf x y) ∧ (Qf x y->(Kg x y).getD 0 0=1):=by decide +kernel
     exact chk x ((Kp x).mp G) y ((Kp y).mp H)
   . refine ⟨q4,(Kp q4).mpr (by decide),by decide +kernel,?_⟩
     show Z6 Qd (Kg · q4) 1=aB+1
     rw[Z4 Qd _ hF,Z3 _ _ (show Ke (Kg 1 q4) [1,1]=true by decide +kernel)]
     simp only[Z2,aH,mul_zero,add_zero,mul_one];ring
 . refine ⟨λ _ x=>if x=1 then 1 else 0,λ x _=>if x=1 then 1 else 0,?_,?_, Z8,if_pos rfl⟩
   . refine ⟨λ x=>rfl,?_,?_⟩
     . intro y x G;have:x≠1:=λ e=>G ((Z8 x).mpr e)
       show (if x=1 then (1:PZ) else 0)=0;rw[if_neg this]
     . intro y H s _ K;rw[(Z8 y).mp H,mul_one,L4,Lx] at K;exact absurd K (by omega)
   . intro y H;have hy1:=(Z8 y).mp H;subst hy1;refine ⟨if_pos rfl,?_,?_,?_⟩
     . intro x G;show (if x=1 then (1:PZ) else 0)=0;rcases G with G|⟨Y,_⟩
       . rw[if_neg (λ e=>G ((Z8 x).mpr e))]
       . rw[if_neg Y]
     . intro x G ht;rw[Lx] at ht;exact absurd ht (by omega)
     . intro x G;have hu:=(Z8 x).mp G;subst hu
       beta_reduce
       rw[O0,Finset.sum_singleton,if_pos rfl,bO, Mn,pow_zero,mul_one]
 . refine ⟨λ y=>Z6 JE (Nz y),λ x y=>Z6 JE (Kt · y) x, λ y=>Z6 JA (N0 y),λ x y=>Z6 JA (Mt · y) x,?_,?_,?_,?_,?_,?_⟩
   . exact Mh JE false Lg Nz Ls (by constructor<;>decide +kernel)
   . exact Mf JE Lg Nz Kt Ls (by decide +kernel) (by refine ⟨?_,?_,?_,?_⟩<;>decide +kernel)
   . exact Mh JA false Lh N0 Mb (by constructor<;>decide +kernel)
   . exact Mf JA Lh N0 Mt Mb (by decide +kernel) (by refine ⟨?_,?_,?_,?_⟩<;>decide +kernel)
   . intro x y;have G:=(Ls x).mpr (Kk x)
     show (Qf x y->Z6 JE (Kt · y) x=1) ∧ (¬ Qf x y->Z6 JE (Kt · y) x=0)
     rw[Z4 JE _ G]
     have chk:∀ x∈Lg,∀ y∈Lg,(Qf x y->Ke (Kt x y) [1]=true) ∧ (¬ Qf x y->Ke (Kt x y) []=true):=by decide +kernel
     have ⟨c1,c2⟩:=chk x (Kk x) y (Kk y)
     exact ⟨λ h=>(Z3 _ _ (c1 h)).trans Le, λ h=>(Z3 _ _ (c2 h)).trans Lu⟩
   . intro x y G H
     show Z6 JA (Mt · y) x=Z6 JE (Kt · y) x - Z6 JE (Kt · y) (x*Qc ⟨0,by omega⟩)
     rw[Z4 JA _ G,Z4 JE _ ((Ls x).mpr (Kk x)), Z4 JE _ ((Ls _).mpr (Kk _))]
     have chk:∀ x∈Lh,∀ y∈Lh,Ke (Mt x y)
         (Kc (Kt x y) (K6 (-1) (Kt (x*Qc ⟨0,by omega⟩) y)))=true:=by
       decide +kernel
     rw[Z3 _ _ (chk x ((Mb x).mp G) y ((Mb y).mp H)),Kz,Mp, aU,aH]
     ring
