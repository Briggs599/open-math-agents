import OMAStatements.S_mo_433966
import Mathlib

namespace OMA.mo_433966_proof
open Matrix OMA.S_mo_433966
universe u v
noncomputable section P6_T
alias qd0:=MonoidAlgebra.single_mul_single
alias qd1:=Finset.mem_univ
alias qd2:=YoungDiagram.mem_iff_lt_colLen
alias qd3:=YoungDiagram.mem_cells
alias qd4:=Matrix.mul_apply
alias qd5:=MonoidAlgebra.coeff_single_mul_apply
alias qd6:=MvPolynomial.eval_X
alias qd7:=MonoidAlgebra.coeff_single
alias qd8:=LinearMap.smul_apply
alias qd9:=MvPolynomial.eval_C
alias qea:=Fintype.card_fin
alias qeb:=MonoidAlgebra.coeff_mul_single_apply
alias qec:=Matrix.of_apply
alias qed:=Set.infinite_range_of_injective
alias qee:=Finsupp.finsetSum_apply
alias qef:=MonoidAlgebra.coeff_smul_apply
alias qeg:=LinearMap.range_eq_bot
alias qeh:=Finset.mul_sum
alias qei:=Matrix.mulVec_mulVec
alias qej:=Submodule.exists_mem_ne_zero_of_ne_bot
alias qek:=MonoidAlgebra.smul_single
alias qel:=Pi.mul_apply
alias qem:=Submodule.map_injective_of_injective
alias qen:=Finset.sum_mul
alias qeo:=Finset.prod_mul_distrib
alias qep:=MonoidAlgebra.coeff_sum
alias qeq:=MonoidAlgebra.coeff_add
alias qer:=Equiv.apply_symm_apply
alias qes:=Units.val_one
alias qet:=Matrix.map_apply
alias qeu:=Matrix.diagonal_apply
alias qev:=Submodule.subset_span
alias qew:=Finsupp.single_apply
alias qex:=LinearMap.ker_eq_bot
alias qey:=LinearMap.zero_apply
alias qez:=LinearMap.comp_apply
alias qe0:=Matrix.map_one
alias qe1:=Matrix.mul_one
noncomputable section T
variable {ι:Type} [Fintype ι] [DecidableEq ι] {n:ℕ} {L:Type v} [Field L]
lemma qh (g:Matrix (Fin n) (Fin n) L) (t:(ι→ Fin n)→ L) (i:ι→ Fin n) :
 tensorAct ι g t i = ∑ j:ι→ Fin n,(∏ a,g (i a) (j a))* t j:=rfl
lemma qw {ι:Type} (σ:Equiv.Perm ι) (t:(ι→ Fin n)→ L) (i:ι→ Fin n) :
 permAct n L σ t i=t (i∘ σ):=rfl
def qc5 (ι:Type) (n:ℕ) (L:Type v) [Field L] :
 Equiv.Perm ι →* Module.End L ((ι→ Fin n)→ L) where
  toFun σ:=permAct n L σ
  map_one':=rfl
  map_mul' _ _:=rfl
def qk (ι:Type) (n:ℕ) (L:Type v) [Field L] :
 MonoidAlgebra L (Equiv.Perm ι) →ₐ[L] Module.End L ((ι→ Fin n)→ L) :=
  MonoidAlgebra.lift L _ (Equiv.Perm ι) (qc5 ι n L)
lemma qo {ι:Type} (σ:Equiv.Perm ι) (a:L) :
 qk ι n L (MonoidAlgebra.single σ a)=a• permAct n L σ :=
  MonoidAlgebra.lift_single _ _ _
lemma qH:tensorAct ι (1:Matrix (Fin n) (Fin n) L)=LinearMap.id:=by
  refine LinearMap.ext fun t=>funext fun i => ?_
  rw[qh,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    obtain ⟨a,ha⟩:=Function.ne_iff.1 hj
    have h5:(1:Matrix (Fin n) (Fin n) L) (i a) (j a)=0:=Matrix.one_apply_ne (Ne.symm ha)
    rw[Finset.prod_eq_zero (qd1 a) h5,zero_mul]
  · exact fun h=>absurd (qd1 i) h
lemma qI (g h:Matrix (Fin n) (Fin n) L) :
 tensorAct ι (g* h)=tensorAct ι g ∘ₗ tensorAct ι h:=by
  unfold tensorAct
  rw[← Matrix.mulVecLin_mul]
  congr 1
  ext i j
  simp only[qec,qd4,Fintype.prod_sum,qeo]
lemma qJ (g:Matrix (Fin n) (Fin n) L) (σ:Equiv.Perm ι)
 (t:(ι→ Fin n)→ L) :
 tensorAct ι g (permAct n L σ t)=permAct n L σ (tensorAct ι g t):=by
  funext i
  rw[qh,qw,qh]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun j => ?_
  rw[qw, ← Equiv.prod_comp σ]
  rfl
lemma qaa (g:Matrix (Fin n) (Fin n) L) (a:MonoidAlgebra L (Equiv.Perm ι))
 (t:(ι→ Fin n)→ L) :
 tensorAct ι g (qk ι n L a t)=qk ι n L a (tensorAct ι g t):=by
  induction a using MonoidAlgebra.induction_linear with
  | zero=>simp
  | add x y hx hy=>simp only[map_add,LinearMap.add_apply,hx,hy]
  | single σ r=>simp only[qo,qd8,map_smul,qJ]
variable {K:Type u} [Field K] [Algebra K L]
lemma qa5:toL L (1:SpecialLinearGroup (Fin n) K)=1:=by
  show (1:Matrix (Fin n) (Fin n) K).map (algebraMap K L)=1
  exact qe0 _ (map_zero _) (map_one _)
lemma qa6 (g h:SpecialLinearGroup (Fin n) K):toL L (g* h)=toL L g* toL L h:=by
  show (g.1* h.1).map (algebraMap K L)=g.1.map (algebraMap K L)* h.1.map (algebraMap K L)
  exact Matrix.map_mul
end T
end P6_T
noncomputable section P6_P1
section Lift
open Matrix
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L] {n m:ℕ}
noncomputable def qf (x:Matrix (Fin n) (Fin n) L):MvPolynomial (Fin n× Fin n) L →+* L :=
  MvPolynomial.eval fun e=>x e.1 e.2
noncomputable def qa (h:SpecialLinearGroup (Fin n) K) :
 MvPolynomial (Fin n× Fin n) L →ₐ[L] MvPolynomial (Fin n× Fin n) L :=
  MvPolynomial.aeval fun e =>
    ∑ l,MvPolynomial.X (e.1,l)* MvPolynomial.C (toL L h l e.2)
noncomputable def qP (L:Type v) [Field L] (n:ℕ):MvPolynomial (Fin n× Fin n) L :=
  Matrix.det (Matrix.of fun i j:Fin n=>MvPolynomial.X (i,j))
lemma qO (x:Matrix (Fin n) (Fin n) L) (r:L):qf x (MvPolynomial.C r)=r :=
  qd9 r
lemma qA (x:Matrix (Fin n) (Fin n) L) (e:Fin n× Fin n) :
 qf x (MvPolynomial.X e)=x e.1 e.2 :=
  qd6 e
lemma qS (x:Matrix (Fin n) (Fin n) L):qf x (qP L n)=x.det:=by
  rw[qP,RingHom.map_det]
  congr 1
  ext i j
  exact qA x (i,j)
lemma qT (h:SpecialLinearGroup (Fin n) K) (x:Matrix (Fin n) (Fin n) L)
 (p:MvPolynomial (Fin n× Fin n) L) :
 qf x (qa h p)=qf (x* toL L h) p:=by
  have key:(qf x).comp (qa (L:=L) h:MvPolynomial (Fin n× Fin n) L →+* _) =
      qf (x* toL L h):=by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1:qa (L:=L) h (MvPolynomial.C r)=MvPolynomial.C r :=
        MvPolynomial.aeval_C _ r
      change qf x (qa h (MvPolynomial.C r))=_
      rw[h1,qO,qO]
    · intro e
      have h1:qa (L:=L) h (MvPolynomial.X e) =
          ∑ l,MvPolynomial.X (e.1,l)* MvPolynomial.C (toL L h l e.2) :=
        MvPolynomial.aeval_X _ e
      change qf x (qa h (MvPolynomial.X e))=_
      rw[h1,map_sum,qA,qd4]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw[map_mul,qA,qO]
  exact RingHom.congr_fun key p
lemma qb4 (g h:SpecialLinearGroup (Fin n) K) :
 toL L (g* h)=toL L g* toL L h:=by
  change (g.1* h.1).map (algebraMap K L) =
    g.1.map (algebraMap K L)* h.1.map (algebraMap K L)
  exact Matrix.map_mul
lemma qb5:toL L (1:SpecialLinearGroup (Fin n) K)=1:=by
  change (1:Matrix (Fin n) (Fin n) K).map (algebraMap K L)=1
  exact qe0 _ (map_zero _) (map_one _)
lemma qdo [Infinite L] {p q:MvPolynomial (Fin n× Fin n) L}
 (h : ∀ x:Matrix (Fin n) (Fin n) L,qf x p=qf x q):p=q :=
  MvPolynomial.funext fun y=>h fun i j=>y (i,j)
lemma qad [Infinite L] (g h:SpecialLinearGroup (Fin n) K) (hgh:g* h=1)
 (p:MvPolynomial (Fin n× Fin n) L):qa g (qa h p)=p:=by
  refine qdo fun x => ?_
  rw[qT,qT,Matrix.mul_assoc, ← qb4,hgh,qb5,qe1]
lemma qc6 [Infinite K] (p:MvPolynomial (Fin n× Fin n) L)
 (hp : ∀ x:Matrix (Fin n) (Fin n) K,qf (x.map (algebraMap K L)) p=0):p=0:=by
  refine MvPolynomial.funext_set (fun _=>Set.range (algebraMap K L))
    (fun _=>qed (algebraMap K L).injective) fun y hy => ?_
  have hy' : ∀ e, ∃ a,algebraMap K L a=y e:=fun e=>hy e (Set.mem_univ e)
  choose a ha using hy'
  have h:MvPolynomial.eval (fun e:Fin n× Fin n=>algebraMap K L (a (e.1,e.2))) p=0 :=
    hp (Matrix.of fun i j=>a (i,j))
  have e:(fun e:Fin n× Fin n=>algebraMap K L (a (e.1,e.2)))=y:=funext fun e=>ha e
  rw[e] at h
  rw[h,map_zero]
lemma qc7 {R:Type*} {ι:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
 [Fintype ι] (f g:ι→ R) (hf : ∀ d,(∀ i,d ∣ f i)→ IsUnit d)
 (hg : ∀ d,(∀ i,d ∣ g i)→ IsUnit d) (h : ∀ i j,f i* g j=f j* g i) :
 ∃ e,IsUnit e∧ ∀ i,g i=e* f i:=by
  classical
  obtain ⟨inst⟩:Nonempty (NormalizedGCDMonoid R):=inferInstance
  have h0 : ∃ i,f i≠ 0:=by
    by_contra hc
    push Not at hc
    exact not_isUnit_zero (hf 0 fun i=>by rw[hc i])
  obtain ⟨j,hj⟩:=h0
  have h1:IsUnit (Finset.univ.gcd f):=hf _ fun i=>Finset.gcd_dvd (qd1 i)
  have h2:f j ∣ g j:=by
    have h3:f j ∣ Finset.univ.gcd fun i=>g j* f i :=
      Finset.dvd_gcd fun i _=>⟨g i,by rw[mul_comm,h i j]⟩
    have h4:f j ∣ g j* Finset.univ.gcd f:=h3.trans (Finset.gcd_mul_left' _ _ (g j)).dvd
    exact h1.dvd_mul_right.1 h4
  obtain ⟨e,he⟩:=h2
  have h3 : ∀ i,g i=e* f i:=fun i=>by
    apply mul_left_cancel₀ hj
    rw[← h i j,he]
    ring
  exact ⟨e,hg e fun i=>⟨f i,h3 i⟩,h3⟩
lemma qc8 {R:Type*} {ι:Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
 [Fintype ι] (a:ι→ R) (ha : ∃ i,a i≠ 0) :
 ∃ (G:R) (f:ι→ R),(∀ i,a i=G* f i)∧ ∀ d,(∀ i,d ∣ f i)→ IsUnit d:=by
  classical
  obtain ⟨inst⟩:Nonempty (NormalizedGCDMonoid R):=inferInstance
  obtain ⟨i,_⟩:=ha
  obtain ⟨f,h1,h2⟩:=Finset.extract_gcd (s:=Finset.univ) a ⟨i,qd1 i⟩
  refine ⟨_,f,fun i=>h1 i (qd1 i),fun d hd => ?_⟩
  have h3:d ∣ Finset.univ.gcd f:=Finset.dvd_gcd fun i _=>hd i
  rw[h2] at h3
  exact isUnit_of_dvd_one h3
noncomputable def qx {F:Type*} [Field F] (i₀:Fin n) (x:Matrix (Fin n) (Fin n) F) :
 Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j=>(if i=i₀ then x.det⁻¹ else 1)* x i j
lemma qa7 {F:Type*} [Field F] (i₀:Fin n) (x:Matrix (Fin n) (Fin n) F) :
 qx i₀ x=Matrix.diagonal (fun i=>if i=i₀ then x.det⁻¹ else 1)* x:=by
  ext i j
  rw[Matrix.diagonal_mul]
  rfl
lemma qcr {F:Type*} [Field F] (i₀:Fin n) (x:Matrix (Fin n) (Fin n) F)
 (hx:x.det≠ 0):(qx i₀ x).det=1:=by
  rw[qa7,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_ite_eq' Finset.univ i₀,
    if_pos (qd1 i₀),inv_mul_cancel₀ hx]
lemma qcs {F:Type*} [Field F] (i₀:Fin n) (x y:Matrix (Fin n) (Fin n) F)
 (hy:y.det=1):qx i₀ (x* y)=qx i₀ x* y:=by
  rw[qa7,qa7,Matrix.det_mul,hy,mul_one,Matrix.mul_assoc]
lemma qct {F:Type*} [Field F] (i₀:Fin n) (x:Matrix (Fin n) (Fin n) F)
 (hx:x.det=1):qx i₀ x=x:=by
  ext i j
  simp[qx,hx]
lemma qcu (i₀:Fin n) (x:Matrix (Fin n) (Fin n) K) :
 (qx i₀ x).map (algebraMap K L)=qx i₀ (x.map (algebraMap K L)):=by
  have hd:(x.map (algebraMap K L)).det=algebraMap K L x.det :=
    ((algebraMap K L).map_det x).symm
  ext i j
  simp only[qx,qet,qec,map_mul,hd]
  split_ifs
  · rw[map_inv₀]
  · rw[map_one]
lemma qcv (i₀:Fin n) (p:MvPolynomial (Fin n× Fin n) L) :
 ∃ (k:ℕ) (a:MvPolynomial (Fin n× Fin n) L), ∀ x:Matrix (Fin n) (Fin n) L,x.det≠ 0 →
 qf x a=x.det ^ k* qf (qx i₀ x) p:=by
  induction p using MvPolynomial.induction_on with
  | C r=>exact ⟨0,MvPolynomial.C r,fun x _=>by rw[qO,qO,pow_zero,one_mul]⟩
  | add p q hp hq =>
    obtain ⟨k,a,ha⟩:=hp
    obtain ⟨l,b,hb⟩:=hq
    refine ⟨k+ l,qP L n ^ l* a+ qP L n ^ k* b,fun x hx => ?_⟩
    rw[map_add,map_mul,map_mul,map_pow,map_pow,qS,ha x hx,hb x hx,map_add]
    ring
  | mul_X p e hp =>
    obtain ⟨k,a,ha⟩:=hp
    by_cases he:e.1=i₀
    · refine ⟨k+ 1,a* MvPolynomial.X e,fun x hx => ?_⟩
      rw[map_mul,map_mul,ha x hx,qA,qA,qx,qec,if_pos he]
      field_simp
      ring
    · refine ⟨k,a* MvPolynomial.X e,fun x hx => ?_⟩
      rw[map_mul,map_mul,ha x hx,qA,qA,qx,qec,if_neg he]
      ring
lemma qbh (i₀:Fin n) (P:Fin m× Fin m→ MvPolynomial (Fin n× Fin n) L) :
 ∃ (k:ℕ) (A:Fin m× Fin m→ MvPolynomial (Fin n× Fin n) L),
 ∀ x:Matrix (Fin n) (Fin n) L,x.det≠ 0 →
 ∀ e,qf x (A e)=x.det ^ k* qf (qx i₀ x) (P e):=by
  choose k a h using fun e=>qcv i₀ (P e)
  refine ⟨∑ e,k e,fun e=>qP L n ^ ((∑ e,k e)- k e)* a e,fun x hx e => ?_⟩
  have hk:k e≤ ∑ e,k e :=
    Finset.single_le_sum (f:=k) (fun _ _=>Nat.zero_le _) (qd1 e)
  rw[map_mul,map_pow,qS,h e x hx, ← mul_assoc, ← pow_add,Nat.sub_add_cancel hk]
noncomputable def qan (i₀:Fin n) (x:Matrix (Fin n) (Fin n) K) (hx:x.det≠ 0) :
 SpecialLinearGroup (Fin n) K :=
  ⟨qx i₀ x,qcr i₀ x hx⟩
lemma qc9 [Infinite K] [Infinite L] (i₀:Fin n)
 (ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L)
 (hp:IsProjectiveRep ρ) (hr:IsRationalMap ρ) :
 ∃ F:Matrix (Fin m) (Fin m) (MvPolynomial (Fin n× Fin n) L),F≠ 0 ∧
 ∀ h, ∃ r:L,r≠ 0 ∧
 F.map (qa h)=F* (r• (ρ h).1).map MvPolynomial.C:=by
  obtain ⟨P,⟨g₀,hg₀⟩,hP⟩:=hr
  obtain ⟨k,A,hA⟩:=qbh i₀ fun e:Fin m× Fin m=>P e.1 e.2
  have hA0 : ∃ e,A e≠ 0:=by
    by_contra hc
    push Not at hc
    apply hg₀
    ext i j
    have hd:(toL L g₀).det=1:=by
      have h1:(toL L g₀).det=algebraMap K L g₀.1.det :=
        ((algebraMap K L).map_det g₀.1).symm
      rw[h1,g₀.2,map_one]
    have h2:=hA (toL L g₀) (by rw[hd]; exact one_ne_zero) (i,j)
    rw[hc,map_zero,hd,one_pow,one_mul,qct i₀ _ hd] at h2
    exact h2.symm
  obtain ⟨G,f,hGf,hf⟩:=qc8 A hA0
  obtain ⟨e₀,he₀⟩:=hA0
  have hpt : ∀ (x:Matrix (Fin n) (Fin n) K) (hx:x.det≠ 0),
      qf (x.map (algebraMap K L)) (A e₀)≠ 0 →
      ∃ t:L, ∀ e,qf (x.map (algebraMap K L)) (f e) =
        t* (ρ (qan i₀ x hx)).1 e.1 e.2:=by
    intro x hx hne
    have hd:(x.map (algebraMap K L)).det=algebraMap K L x.det :=
      ((algebraMap K L).map_det x).symm
    have hx':(x.map (algebraMap K L)).det≠ 0:=by
      rw[hd]
      exact fun h0=>hx ((map_eq_zero _).1 h0)
    obtain ⟨t,ht⟩:=hP (qan i₀ x hx)
    have hG:qf (x.map (algebraMap K L)) G≠ 0:=by
      intro h0
      apply hne
      rw[hGf,map_mul,h0,zero_mul]
    refine ⟨(qf (x.map (algebraMap K L)) G)⁻¹* ((x.map (algebraMap K L)).det ^ k* t),
      fun e => ?_⟩
    have h1:=hA _ hx' e
    have h2:qf (qx i₀ (x.map (algebraMap K L))) (P e.1 e.2) =
        t* (ρ (qan i₀ x hx)).1 e.1 e.2:=by
      rw[← qcu]
      exact congrFun (congrFun ht e.1) e.2
    rw[hGf,map_mul,h2] at h1
    rw[mul_assoc,eq_inv_mul_iff_mul_eq₀ hG,h1]
    ring
  refine ⟨Matrix.of fun i j=>f (i,j),fun h0 => ?_,fun h => ?_⟩
  · refine not_isUnit_zero (hf 0 fun e => ?_)
    have h1:f (e.1,e.2)=0:=congrFun (congrFun h0 e.1) e.2
    rw[show f e=0 from h1]
  let a:Fin m× Fin m→ MvPolynomial (Fin n× Fin n) L:=fun e =>
    ∑ l,f (e.1,l)* MvPolynomial.C ((ρ h).1 l e.2)
  let b:Fin m× Fin m→ MvPolynomial (Fin n× Fin n) L:=fun e=>qa h (f e)
  have ha : ∀ d,(∀ e,d ∣ a e)→ IsUnit d:=by
    intro d hd
    refine hf d fun e => ?_
    have h1:f e = ∑ l,a (e.1,l)* MvPolynomial.C ((ρ h)⁻¹.1 l e.2):=by
      have h2 : ∀ q, ∑ l,(ρ h).1 q l* (ρ h)⁻¹.1 l e.2=if q=e.2 then 1 else 0:=by
        intro q
        have h3:(ρ h).1* (ρ h)⁻¹.1=1:=(ρ h).mul_inv
        have h4:=congrFun (congrFun h3 q) e.2
        rw[qd4,Matrix.one_apply] at h4
        exact h4
      calc f e = ∑ q,f (e.1,q)* MvPolynomial.C (if q=e.2 then 1 else 0):=by
            simp[apply_ite]
        _ = ∑ q, ∑ l,f (e.1,q)* MvPolynomial.C ((ρ h).1 q l) *
              MvPolynomial.C ((ρ h)⁻¹.1 l e.2):=by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw[← h2 q,map_sum,qeh]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw[MvPolynomial.C_mul,mul_assoc]
        _=_:=by
            rw[Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw[qen]
    rw[h1]
    exact Finset.dvd_sum fun l _=>(hd (e.1,l)).mul_right _
  have hb : ∀ d,(∀ e,d ∣ b e)→ IsUnit d:=by
    intro d hd
    have h1:IsUnit (qa h⁻¹ d):=by
      refine hf _ fun e => ?_
      have h2:=map_dvd (qa (L:=L) h⁻¹) (hd e)
      rwa[show qa h⁻¹ (b e)=f e from qad _ _ (inv_mul_cancel h) _] at h2
    have h2:=h1.map (qa (L:=L) h)
    rwa[qad _ _ (mul_inv_cancel h)] at h2
  have hab : ∀ e e',a e* b e'=a e'* b e:=by
    intro e e'
    have hdet:qP L n≠ 0:=by
      intro h0
      have h1:=qS (1:Matrix (Fin n) (Fin n) L)
      rw[h0,map_zero,Matrix.det_one] at h1
      exact zero_ne_one h1
    have hs:qa h (A e₀)≠ 0:=by
      intro h0
      apply he₀
      rw[← qad _ _ (inv_mul_cancel h) (A e₀),h0,map_zero]
    have key:(a e* b e'- a e'* b e)* (qP L n* (A e₀* qa h (A e₀)))=0:=by
      refine qc6 (K:=K) _ fun x => ?_
      by_cases hx:x.det=0
      · have hd:(x.map (algebraMap K L)).det=0:=by
          have h1:=(algebraMap K L).map_det x
          rw[hx,map_zero] at h1
          exact h1.symm
        rw[map_mul,map_mul,qS,hd,zero_mul,mul_zero]
      by_cases h1:qf (x.map (algebraMap K L)) (A e₀)=0
      · rw[map_mul,map_mul,map_mul,h1,zero_mul,mul_zero,mul_zero]
      by_cases h2:qf (x.map (algebraMap K L)) (qa h (A e₀))=0
      · rw[map_mul,map_mul,map_mul,h2,mul_zero,mul_zero,mul_zero]
      have hxh:x.map (algebraMap K L)* toL L h=(x* h.1).map (algebraMap K L):=by
        rw[Matrix.map_mul]
        rfl
      have hx2:(x* h.1).det≠ 0:=by rwa[Matrix.det_mul,h.2,mul_one]
      rw[qT,hxh] at h2
      obtain ⟨t,ht⟩:=hpt x hx h1
      obtain ⟨t',ht'⟩:=hpt (x* h.1) hx2 h2
      have hg:qan i₀ (x* h.1) hx2=qan i₀ x hx* h :=
        Subtype.ext (qcs i₀ x h.1 h.2)
      obtain ⟨c,_,hc⟩:=hp (qan i₀ x hx) h
      have hae : ∀ e,qf (x.map (algebraMap K L)) (a e) =
          t* ((ρ (qan i₀ x hx)).1* (ρ h).1) e.1 e.2:=by
        intro e
        rw[map_sum,qd4,qeh]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw[map_mul,qO,ht,mul_assoc]
      have hbe : ∀ e,qf (x.map (algebraMap K L)) (b e) =
          t'* (c* ((ρ (qan i₀ x hx)).1* (ρ h).1) e.1 e.2):=by
        intro e
        rw[show b e=qa h (f e) from rfl,qT,hxh,ht',hg,hc]
        rfl
      rw[map_mul,map_sub,map_mul,map_mul,hae,hae,hbe,hbe]
      ring
    rcases mul_eq_zero.1 key with h1 | h1
    · exact sub_eq_zero.1 h1
    · exact absurd h1 (mul_ne_zero hdet (mul_ne_zero he₀ hs))
  obtain ⟨w,hw,hwe⟩:=qc7 a b ha hb hab
  obtain ⟨r,hr,rfl⟩:=MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hw
  refine ⟨r,hr.ne_zero, ?_⟩
  ext1 i j
  rw[qd4]
  change b (i,j)=_
  rw[hwe,qeh]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw[qet,Matrix.smul_apply,smul_eq_mul,MvPolynomial.C_mul,qec]
  ring
lemma qda [CharZero K] {ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L} (hm:0 < m)
 (hp:IsProjectiveRep ρ) (hr:IsRationalMap ρ) :
 ∃ (F:Matrix (Fin m) (Fin m) (MvPolynomial (Fin n× Fin n) L))
 (χ:SpecialLinearGroup (Fin n) K→ L),F≠ 0∧ (∀ h,χ h≠ 0) ∧
 ∀ h,F.map (qa h)=F* (χ h• (ρ h).1).map MvPolynomial.C:=by
  have hK:Infinite K:=Infinite.of_injective ((↑):ℕ→ K) Nat.cast_injective
  have hL:Infinite L:=Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c,hc,h1⟩:=hp 1 1
    have h2:c• (ρ 1).1=1:=by
      rw[mul_one] at h1
      have h3:(ρ 1).1* (ρ 1)⁻¹.1=1:=(ρ 1).mul_inv
      calc c• (ρ 1).1=c• ((ρ 1).1* (ρ 1).1)* (ρ 1)⁻¹.1:=by
            rw[Matrix.smul_mul,Matrix.mul_assoc,h3,qe1]
        _=1:=by rw[← h1,h3]
    refine ⟨1,fun _=>c,fun h0 => ?_,fun _=>hc,fun h => ?_⟩
    · have h3:=congrFun (congrFun h0 ⟨0,hm⟩) ⟨0,hm⟩
      rw[Matrix.one_apply_eq] at h3
      exact one_ne_zero h3
    · have h3:h=1:=Subsingleton.elim _ _
      rw[h3,h2,qe0 _ (map_zero _) (map_one _),
        qe0 _ (map_zero _) (map_one _),qe1]
  · obtain ⟨F,hF,h⟩:=qc9 ⟨0,hn⟩ ρ hp hr
    choose χ h1 h2 using h
    exact ⟨F,χ,hF,h1,h2⟩
lemma qb6 (i j:Fin n) (c:K) (M:Matrix (Fin n) (Fin n) K) (a b:Fin n) :
 (Matrix.transvection i j c* M) a b=M a b+ if a=i then c* M j b else 0:=by
  by_cases h:a=i
  · subst h
    rw[Matrix.transvection_mul_apply_same,if_pos rfl]
  · rw[Matrix.transvection_mul_apply_of_ne _ _ _ _ h,if_neg h,add_zero]
lemma qdp (i j:Fin n) (c:K) (a b:Fin n) :
 Matrix.transvection i j c a b =
 (if a=b then 1 else 0)+ if a=i then c* (if j=b then 1 else 0) else 0:=by
  have h:=qb6 i j c (1:Matrix (Fin n) (Fin n) K) a b
  rw[qe1] at h
  rw[h,Matrix.one_apply,Matrix.one_apply]
lemma qdb [CharZero K] {i j:Fin n} (hij:i≠ j) (b:K) :
 SpecialLinearGroup.diag2n hij (2:K) two_ne_zero* SpecialLinearGroup.transvection hij b =
 SpecialLinearGroup.transvection hij (4* b) *
 SpecialLinearGroup.diag2n hij (2:K) two_ne_zero:=by
  apply Subtype.ext
  change (SpecialLinearGroup.diag2n hij (2:K) two_ne_zero).1* Matrix.transvection i j b =
    Matrix.transvection i j (4* b)* (SpecialLinearGroup.diag2n hij (2:K) two_ne_zero).1
  rw[SpecialLinearGroup.diag2n_coe]
  ext a c
  rw[qb6,Matrix.diagonal_mul,qdp,qeu,qeu]
  have hji:j≠ i:=hij.symm
  by_cases h1:a=i
  · subst h1
    by_cases h2:c=a
    · subst h2
      simp[hji]
    · by_cases h3:c=j
      · subst h3
        simp[hij,hji]
        ring
      · simp[Ne.symm h2,Ne.symm h3]
  · by_cases h2:a=c
    · subst h2
      simp[h1]
    · simp[h1,h2]
lemma qdc {i j:Fin n} (hij:i≠ j) {c:K} (hc:c≠ 0) :
 SpecialLinearGroup.diag2n hij c hc =
 SpecialLinearGroup.transvection hij c *
 (SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
 (SpecialLinearGroup.transvection hij c *
 (SpecialLinearGroup.transvection hij (-1) *
 (SpecialLinearGroup.transvection hij.symm 1 *
 SpecialLinearGroup.transvection hij (-1))))):=by
  apply Subtype.ext
  change (SpecialLinearGroup.diag2n hij c hc).1 =
    Matrix.transvection i j c* (Matrix.transvection j i (-c⁻¹)* (Matrix.transvection i j c *
      (Matrix.transvection i j (-1)* (Matrix.transvection j i 1 *
        Matrix.transvection i j (-1)))))
  rw[SpecialLinearGroup.diag2n_coe]
  ext a b
  have hji:j≠ i:=hij.symm
  simp only[qb6,qdp,qeu,if_neg hij,if_neg hji,if_true]
  by_cases h1:a=i
  · subst h1
    by_cases h2:b=a
    · subst h2
      simp[hij,hji,hc]
    · by_cases h3:b=j
      · subst h3
        simp[hij,hji,hc]
      · simp[hij,hji,hc,Ne.symm h2,Ne.symm h3]
  · by_cases h4:a=j
    · subst h4
      by_cases h2:b=i
      · subst h2
        simp[hij,hji,hc]
      · by_cases h3:b=a
        · subst h3
          simp[hij,hji,hc]
        · simp[hij,hji,hc,Ne.symm h2,Ne.symm h3]
    · simp[h1,h4]
omit [Algebra K L] in
lemma qb7 [CharZero K] (f:SpecialLinearGroup (Fin n) K→ L) (h1:f 1=1)
 (hf : ∀ g h,f (g* h)=f g* f h) : ∀ g,f g=1:=by
  intro g
  rcases subsingleton_or_nontrivial (Fin n) with hn | hn
  · rw[Subsingleton.elim g 1,h1]
  have h0 : ∀ g,f g≠ 0:=by
    intro g hg
    have h2:=hf g g⁻¹
    rw[mul_inv_cancel,h1,hg,zero_mul] at h2
    exact one_ne_zero h2
  have ht : ∀ (i j:Fin n) (hij:i≠ j) (a:K),
      f (SpecialLinearGroup.transvection hij a)=1:=by
    intro i j hij a
    have h2:=congrArg f (qdb hij (a / 3))
    rw[hf,hf,mul_comm] at h2
    have h3:=mul_right_cancel₀ (h0 _) h2
    have h4:4* (a / 3)=a+ a / 3:=by ring
    rw[h4,SpecialLinearGroup.transvection_add,hf] at h3
    have h5:(1:L)* f (SpecialLinearGroup.transvection hij (a / 3)) =
        f (SpecialLinearGroup.transvection hij a) *
          f (SpecialLinearGroup.transvection hij (a / 3)):=by
      rw[one_mul]
      exact h3
    exact (mul_right_cancel₀ (h0 _) h5).symm
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun g=>f g=1) g ?_ ht ?_
  · intro i j hij c hc
    simp only[qdc hij hc,hf,ht,mul_one]
  · intro A B hA hB
    simp only[hf,hA,hB,mul_one]
end Lift
end P6_P1
noncomputable section P6_P3
section P3
open Matrix
open MvPolynomial (X C eval bind₁ monomial coeff)
lemma qcj {σ ι:Type*} [Fintype ι] (w w':ι→ σ)
 (h : ∑ i,Finsupp.single (w i) (1:ℕ) = ∑ i,Finsupp.single (w' i) (1:ℕ)) :
 ∃ e:Equiv.Perm ι,w'=w∘ e:=by
  classical
  have hc : ∀ s,Fintype.card {i // w' i=s}=Fintype.card {i // w i=s}:=by
    intro s
    have h1:=DFunLike.congr_fun h s
    simp only[qee,qew,Finset.sum_boole,Nat.cast_id] at h1
    rw[Fintype.card_subtype,Fintype.card_subtype]
    exact h1.symm
  refine ⟨Equiv.ofFiberEquiv fun s=>Fintype.equivOfCardEq (hc s), ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map (fun s=>Fintype.equivOfCardEq (hc s)) i).symm
lemma qbi {α β ι:Type*} [Fintype ι] (a:ι→ α) (b:ι→ β) (a':ι→ α) (b':ι→ β)
 (h:(∑ i,Finsupp.single (a i,b i) 1:(α× β) →₀ ℕ) =
 ∑ i,Finsupp.single (a' i,b' i) 1) :
 ∃ σ:Equiv.Perm ι,a'=a∘ σ∧ b'=b∘ σ:=by
  obtain ⟨e,he⟩:=qcj (fun i=>(a i,b i)) (fun i=>(a' i,b' i)) h
  exact ⟨e,funext fun i=>congrArg Prod.fst (congrFun he i),
    funext fun i=>congrArg Prod.snd (congrFun he i)⟩
lemma qb0 {σ R:Type*} [CommRing R] {d:ℕ} {p:MvPolynomial σ R}
 (hp:p.IsHomogeneous d) (t:R) (x:σ→ R) :
 eval (fun s=>t* x s) p=t ^ d* eval x p:=by
  rw[MvPolynomial.eval_eq,MvPolynomial.eval_eq,qeh]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ i∈ m.support,m i=d:=(hp.degree_eq_sum_deg_support hm).symm
  have h1 : ∏ i∈ m.support,(t* x i) ^ m i=t ^ d* ∏ i∈ m.support,x i ^ m i:=by
    rw[← hd, ← Finset.prod_pow_eq_pow_sum, ← qeo]
    exact Finset.prod_congr rfl fun i _=>mul_pow _ _ _
  rw[h1]
  ring
lemma qbu {σ τ R:Type*} [CommRing R] (x:τ→ R) (g:σ→ MvPolynomial τ R)
 (p:MvPolynomial σ R):eval x (bind₁ g p)=eval (fun e=>eval x (g e)) p:=by
  induction p using MvPolynomial.induction_on with
  | C a=>rw[MvPolynomial.bind₁_C_right,qd9,qd9]
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw[map_mul,map_mul,map_mul,hp,MvPolynomial.bind₁_X_right,qd6]
lemma qb8 {σ ι R:Type*} [Fintype ι] [CommRing R] (w:ι→ σ) (r:R) (x:σ→ R) :
 eval x (monomial (∑ i,Finsupp.single (w i) (1:ℕ)) r)=r* ∏ i,x (w i):=by
  have h2:(monomial (∑ i,Finsupp.single (w i) (1:ℕ)) 1:MvPolynomial σ R) =
      ∏ i,X (w i) :=
    MvPolynomial.monomial_sum_one (R:=R) Finset.univ fun i=>Finsupp.single (w i) (1:ℕ)
  have h:(monomial (∑ i,Finsupp.single (w i) (1:ℕ)) r:MvPolynomial σ R) =
      C r* ∏ i,X (w i):=by
    rw[← h2,MvPolynomial.C_mul_monomial,mul_one]
  rw[h,map_mul,qd9,map_prod]
  exact congrArg (r* ·) (Finset.prod_congr rfl fun i _=>qd6 _)
section Dense
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L]
lemma qbv {k d:ℕ} {p:MvPolynomial (Fin (k+ 1)× Fin (k+ 1)) L}
 (hp:p.IsHomogeneous d)
 (hz : ∀ g:SpecialLinearGroup (Fin (k+ 1)) K,eval (fun e=>toL L g e.1 e.2) p=0)
 (x:Matrix (Fin (k+ 1)) (Fin (k+ 1)) K) (hx:x.det≠ 0) :
 eval (fun e=>algebraMap K L (if e.1=0 then x e.1 e.2 else x.det* x e.1 e.2)) p=0:=by
  have hy:(x.updateRow 0 ((x.det)⁻¹• x 0)).det=1:=by
    rw[det_updateRow_smul,updateRow_eq_self,inv_mul_cancel₀ hx]
  have h2:=qb0 hp (algebraMap K L x.det)
    (fun e=>toL L (⟨x.updateRow 0 ((x.det)⁻¹• x 0),hy⟩ :
      SpecialLinearGroup (Fin (k+ 1)) K) e.1 e.2)
  have h3:=h2.trans ((congrArg (algebraMap K L x.det ^ d* ·)
    (hz ⟨x.updateRow 0 ((x.det)⁻¹• x 0),hy⟩)).trans (mul_zero _))
  refine Eq.trans ?_ h3
  refine congrArg (fun y=>eval y p) (funext fun e => ?_)
  obtain ⟨i,j⟩:=e
  change algebraMap K L (if i=0 then x i j else x.det* x i j) =
    algebraMap K L x.det* algebraMap K L (x.updateRow 0 ((x.det)⁻¹• x 0) i j)
  rw[← map_mul]
  refine congrArg (algebraMap K L) ?_
  by_cases h0:i=0
  · subst h0
    rw[updateRow_self,if_pos rfl,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hx]
  · rw[updateRow_ne h0,if_neg h0]
lemma qbw [Infinite K] [IsAlgClosed L] {n d:ℕ} {p:MvPolynomial (Fin n× Fin n) L}
 (hp:p.IsHomogeneous d)
 (hz : ∀ g:SpecialLinearGroup (Fin n) K,eval (fun e=>toL L g e.1 e.2) p=0) :
 p=0:=by
  rcases n with _ | k
  · refine MvPolynomial.funext fun x => ?_
    rw[map_zero]
    exact (congrArg (fun y=>eval y p) (Subsingleton.elim x
      (fun e=>toL L (1:SpecialLinearGroup (Fin 0) K) e.1 e.2))).trans (hz 1)
  · have hD0:det (mvPolynomialX (Fin (k+ 1)) (Fin (k+ 1)) L)≠ 0 :=
      det_mvPolynomialX_ne_zero (Fin (k+ 1)) L
    obtain ⟨g,hg⟩ : ∃ g:Fin (k+ 1)× Fin (k+ 1) →
        MvPolynomial (Fin (k+ 1)× Fin (k+ 1)) L, ∀ e,g e =
          if e.1=0 then X e else det (mvPolynomialX (Fin (k+ 1)) (Fin (k+ 1)) L)* X e :=
      ⟨_,fun _=>rfl⟩
    have hev : ∀ x:Fin (k+ 1)× Fin (k+ 1)→ L,eval x (bind₁ g p) =
        eval (fun e=>if e.1=0 then x e else
          det (Matrix.of fun i j=>x (i,j))* x e) p:=by
      intro x
      rw[qbu]
      refine congrArg (fun y=>eval y p) (funext fun e => ?_)
      rw[hg]
      by_cases h1:e.1=0
      · rw[if_pos h1,if_pos h1,qd6]
      · rw[if_neg h1,if_neg h1,map_mul,qd6,eval_det_mvPolynomialX]
    have hq:bind₁ g p* det (mvPolynomialX (Fin (k+ 1)) (Fin (k+ 1)) L)=0:=by
      refine MvPolynomial.funext_set (fun _=>Set.range (algebraMap K L))
        (fun _=>qed (algebraMap K L).injective) fun x hx => ?_
      have hx' : ∀ e, ∃ c,algebraMap K L c=x e:=fun e=>hx e (Set.mem_univ e)
      choose c hc using hx'
      obtain ⟨M,hM⟩ : ∃ M:Matrix (Fin (k+ 1)) (Fin (k+ 1)) K, ∀ i j,M i j=c (i,j) :=
        ⟨Matrix.of fun i j=>c (i,j),fun _ _=>rfl⟩
      have hMx : ∀ e:Fin (k+ 1)× Fin (k+ 1),algebraMap K L (M e.1 e.2)=x e:=by
        intro e
        rw[hM]
        exact hc e
      have hdet:det (Matrix.of fun i j=>x (i,j))=algebraMap K L M.det:=by
        rw[RingHom.map_det]
        refine congrArg det ?_
        ext i j
        exact (hMx (i,j)).symm
      rw[map_zero,map_mul,eval_det_mvPolynomialX,hev,hdet]
      by_cases h0:M.det=0
      · rw[h0,map_zero,mul_zero]
      · have h:=qbv hp hz M h0
        have he:(fun e:Fin (k+ 1)× Fin (k+ 1) =>
            if e.1=0 then x e else algebraMap K L M.det* x e)=fun e =>
            algebraMap K L (if e.1=0 then M e.1 e.2 else M.det* M e.1 e.2):=by
          funext e
          by_cases h1:e.1=0
          · rw[if_pos h1,if_pos h1,hMx]
          · rw[if_neg h1,if_neg h1,map_mul,hMx]
        rw[he,h,zero_mul]
    have hq0:bind₁ g p=0:=(mul_eq_zero.1 hq).resolve_right hD0
    have hS : ∀ y:Fin (k+ 1)× Fin (k+ 1)→ L,
        det (Matrix.of fun i j=>y (i,j))=1→ eval y p=0:=by
      intro y hy
      have h:=hev y
      rw[hq0,map_zero,hy] at h
      refine Eq.trans ?_ h.symm
      refine congrArg (fun z=>eval z p) (funext fun e => ?_)
      by_cases h1:e.1=0
      · rw[if_pos h1]
      · rw[if_neg h1,one_mul]
    have hD:p* det (mvPolynomialX (Fin (k+ 1)) (Fin (k+ 1)) L)=0:=by
      refine MvPolynomial.funext fun y => ?_
      rw[map_zero,map_mul,eval_det_mvPolynomialX]
      by_cases h0:det (Matrix.of fun i j=>y (i,j))=0
      · rw[h0,mul_zero]
      · obtain ⟨t,ht⟩:=IsAlgClosed.exists_pow_nat_eq (det (Matrix.of fun i j=>y (i,j)))
          (Nat.succ_pos k)
        have ht0:t≠ 0:=by
          intro h
          rw[h,zero_pow (Nat.succ_ne_zero k)] at ht
          exact h0 ht.symm
        have h1:eval (fun e=>t⁻¹* y e) p=0:=by
          refine hS (fun e=>t⁻¹* y e) ?_
          have h3:(Matrix.of fun i j=>t⁻¹* y (i,j)) =
              t⁻¹• (Matrix.of fun i j=>y (i,j)):=by
            ext i j
            rfl
          change det (Matrix.of fun i j=>t⁻¹* y (i,j))=1
          rw[h3,det_smul,qea, ← ht, ← mul_pow,inv_mul_cancel₀ ht0,one_pow]
        have h2:eval (fun e=>t* (t⁻¹* y e)) p=t ^ d* eval (fun e=>t⁻¹* y e) p :=
          qb0 hp t _
        have h3:(fun e=>t* (t⁻¹* y e))=y :=
          funext fun e=>mul_inv_cancel_left₀ ht0 _
        rw[h1,mul_zero,h3] at h2
        rw[h2,zero_mul]
    exact (mul_eq_zero.1 hD).resolve_right hD0
end Dense
noncomputable def qy {n:ℕ} {ι:Type} [Fintype ι] (q:(ι→ Fin n)× (ι→ Fin n)) :
 (Fin n× Fin n) →₀ ℕ :=
  ∑ i,Finsupp.single (q.1 i,q.2 i) 1
lemma qdd (K:Type u) [Field K] [Infinite K] {L:Type v} [Field L] [IsAlgClosed L]
 [Algebra K L] {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
 (c:(ι→ Fin n)× (ι→ Fin n)→ L)
 (h : ∀ g:SpecialLinearGroup (Fin n) K,
 ∑ q:(ι→ Fin n)× (ι→ Fin n),c q* ∏ a,toL L g (q.1 a) (q.2 a)=0)
 (m:(Fin n× Fin n) →₀ ℕ) :
 ∑ q:(ι→ Fin n)× (ι→ Fin n) with qy q=m,c q=0:=by
  have hp:(∑ q:(ι→ Fin n)× (ι→ Fin n),monomial (qy q) (c q)).IsHomogeneous
      (Fintype.card ι):=by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun q _ =>
      MvPolynomial.isHomogeneous_monomial _ ?_
    unfold qy
    rw[map_sum]
    simp only[Finsupp.degree_single,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  have hp0:=qbw (K:=K) hp (by
    intro g
    refine Eq.trans ?_ (h g)
    rw[map_sum]
    exact Finset.sum_congr rfl fun q _ =>
      qb8 (fun i=>(q.1 i,q.2 i)) (c q) fun e=>toL L g e.1 e.2)
  have h1:=congrArg (coeff m) hp0
  rw[MvPolynomial.coeff_sum,MvPolynomial.coeff_zero] at h1
  simp only[MvPolynomial.coeff_monomial] at h1
  rw[Finset.sum_filter]
  exact h1
lemma qde (K:Type u) [Field K] [Infinite K] {L:Type v} [Field L] [IsAlgClosed L]
 [Algebra K L] {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
 (M:Matrix (ι→ Fin n) (ι→ Fin n) L)
 (hM : ∀ (σ:Equiv.Perm ι) (a b:ι→ Fin n),M (a∘ σ) (b∘ σ)=M a b) :
 M∈ Submodule.span L (Set.range fun g:SpecialLinearGroup (Fin n) K =>
 (Matrix.of fun i j:ι→ Fin n => ∏ a,toL L g (i a) (j a))):=by
  by_contra hcon
  obtain ⟨f,hfM,hf⟩:=Submodule.exists_dual_map_eq_bot_of_notMem hcon inferInstance
  obtain ⟨c,hc⟩ : ∃ c:(ι→ Fin n)× (ι→ Fin n)→ L,
      ∀ i j,f (Matrix.single i j 1)=c (i,j) :=
    ⟨fun q=>f (Matrix.single q.1 q.2 1),fun _ _=>rfl⟩
  have hfc : ∀ N:Matrix (ι→ Fin n) (ι→ Fin n) L,f N = ∑ q,c q* N q.1 q.2:=by
    intro N
    refine (congrArg f (matrix_eq_sum_single N)).trans ?_
    rw[map_sum,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw[map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1:Matrix.single i j (N i j)=N i j• Matrix.single i j (1:L):=by
      rw[Matrix.smul_single,smul_eq_mul,mul_one]
    rw[h1,map_smul,smul_eq_mul,hc]
    exact mul_comm _ _
  have hz : ∀ g:SpecialLinearGroup (Fin n) K,
      ∑ q:(ι→ Fin n)× (ι→ Fin n),c q* ∏ a,toL L g (q.1 a) (q.2 a)=0:=by
    intro g
    have h1:f (Matrix.of fun i j:ι→ Fin n => ∏ a,toL L g (i a) (j a))=0:=by
      have h2:=Submodule.mem_map_of_mem (f:=f) (qev (R:=L)
        (Set.mem_range_self (f:=fun g:SpecialLinearGroup (Fin n) K =>
          (Matrix.of fun i j:ι→ Fin n => ∏ a,toL L g (i a) (j a))) g))
      rw[hf] at h2
      exact (Submodule.mem_bot L).1 h2
    rw[hfc] at h1
    exact h1
  apply hfM
  rw[hfc, ← Finset.sum_fiberwise_of_maps_to (t:=Finset.univ.image qy) (g:=qy)
    (fun q hq=>Finset.mem_image_of_mem qy hq)]
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨q0,_,hq0⟩:=Finset.mem_image.1 hm
  have h2 : ∀ q∈ Finset.univ.filter (fun q:(ι→ Fin n)× (ι→ Fin n)=>qy q=m),
      c q* M q.1 q.2=c q* M q0.1 q0.2:=by
    intro q hq
    have h1:qy q0=qy q:=hq0.trans (Finset.mem_filter.1 hq).2.symm
    obtain ⟨σ,ha,hb⟩:=qbi q0.1 q0.2 q.1 q.2 h1
    rw[ha,hb,hM]
  rw[Finset.sum_congr rfl h2, ← qen,qdd K c hz m,zero_mul]
lemma qcw (K:Type u) [Field K] [Infinite K] {L:Type v} [Field L] [IsAlgClosed L]
 [Algebra K L] {n:ℕ} {ι:Type} [Fintype ι] [DecidableEq ι]
 (f:((ι→ Fin n)→ L) →ₗ[L] ((ι→ Fin n)→ L))
 (hf : ∀ (σ:Equiv.Perm ι) (v:(ι→ Fin n)→ L),
 f (permAct n L σ v)=permAct n L σ (f v)) :
 f∈ Submodule.span L (Set.range fun g:SpecialLinearGroup (Fin n) K =>
 tensorAct ι (toL L g)):=by
  have hM : ∀ (σ:Equiv.Perm ι) (a b:ι→ Fin n),
      LinearMap.toMatrix' f (a∘ σ) (b∘ σ)=LinearMap.toMatrix' f a b:=by
    intro σ a b
    have h1:permAct n L σ (Pi.single (b∘ σ) (1:L))=Pi.single b (1:L):=by
      funext i
      change (Pi.single (b∘ σ) (1:L):(ι→ Fin n)→ L) (i∘ σ) =
        (Pi.single b (1:L):(ι→ Fin n)→ L) i
      by_cases h:i=b
      · rw[h,Pi.single_eq_same,Pi.single_eq_same]
      · have h':i∘ σ≠ b∘ σ:=fun e=>h (funext fun x=>by
          have h3:=congrFun e (σ.symm x)
          rwa[Function.comp_apply,Function.comp_apply,qer] at h3)
        rw[Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']
    have h2:=congrFun (hf σ (Pi.single (b∘ σ) (1:L))) a
    rw[h1] at h2
    exact h2.symm
  have h3 : ∀ M∈ Submodule.span L (Set.range fun g:SpecialLinearGroup (Fin n) K =>
      (Matrix.of fun i j:ι→ Fin n => ∏ a,toL L g (i a) (j a))),
      Matrix.toLin' M∈ Submodule.span L (Set.range fun g:SpecialLinearGroup (Fin n) K =>
        tensorAct ι (toL L g)):=by
    intro M h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩:=hx
      exact qev ⟨g,rfl⟩
    | zero =>
      rw[map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw[map_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw[map_smul]
      exact Submodule.smul_mem _ r hx
  have h4:=h3 _ (qde K (LinearMap.toMatrix' f) hM)
  rwa[Matrix.toLin'_toMatrix'] at h4
section Weyl
variable {L:Type v} [Field L]
open Classical in
lemma qbj (μ:YoungDiagram) (n:ℕ) (f:(μ.cells→ Fin n)→ L) (i:μ.cells→ Fin n) :
 youngSymmetrizer μ n L f i = ∑ p:Equiv.Perm μ.cells, ∑ q:Equiv.Perm μ.cells,
 if (∀ a,(p a).1.1=a.1.1)∧ (∀ a,(q a).1.2=a.1.2) then
 ((Equiv.Perm.sign q:ℤ):L)* f (i∘ ⇑(p* q)) else 0:=by
  unfold youngSymmetrizer
  rw[LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw[LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h:(∀ a,(p a).1.1=a.1.1)∧ (∀ a,(q a).1.2=a.1.2)
  · rw[if_pos h,if_pos h]
    rfl
  · rw[if_neg h,if_neg h]
    rfl
open Classical in
lemma qck [CharZero L] (μ:YoungDiagram) {n:ℕ} (h:n < μ.colLen 0)
 (j:μ.cells→ Fin n) (f:(μ.cells→ Fin n)→ L) :
 ∑ q:Equiv.Perm μ.cells,(if ∀ a,(q a).1.2=a.1.2 then
 ((Equiv.Perm.sign q:ℤ):L)* f (j∘ ⇑q) else 0)=0:=by
  obtain ⟨r,s,hrs,hj⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (fun r:Fin (μ.colLen 0) =>
      j ⟨(r.1,0),(qd3 _).2 (qd2.2 r.2)⟩)
    (by rw[qea,qea]; exact h)
  obtain ⟨a,ha⟩ : ∃ a:μ.cells,a=⟨(r.1,0),
    (qd3 _).2 (qd2.2 r.2)⟩:=⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b:μ.cells,b=⟨(s.1,0),
    (qd3 _).2 (qd2.2 s.2)⟩:=⟨_,rfl⟩
  have hab:a≠ b:=by
    intro e
    rw[ha,hb] at e
    exact hrs (Fin.ext (congrArg (fun x:μ.cells=>x.1.1) e))
  have hjab:j a=j b:=by
    rw[ha,hb]
    exact hj
  have hcab:a.1.2=b.1.2:=by rw[ha,hb]
  have htj : ∀ x,j (Equiv.swap a b x)=j x:=by
    intro x
    by_cases h1:x=a
    · rw[h1,Equiv.swap_apply_left,hjab]
    · by_cases h2:x=b
      · rw[h2,Equiv.swap_apply_right,hjab]
      · rw[Equiv.swap_apply_of_ne_of_ne h1 h2]
  have htc : ∀ x,(Equiv.swap a b x).1.2=x.1.2:=by
    intro x
    by_cases h1:x=a
    · rw[h1,Equiv.swap_apply_left,hcab]
    · by_cases h2:x=b
      · rw[h2,Equiv.swap_apply_right,hcab]
      · rw[Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨F,hF⟩ : ∃ F:Equiv.Perm μ.cells→ L, ∀ q,F q =
      if ∀ a,(q a).1.2=a.1.2 then ((Equiv.Perm.sign q:ℤ):L)* f (j∘ ⇑q) else 0 :=
    ⟨_,fun _=>rfl⟩
  have hneg : ∀ q,F (Equiv.swap a b* q) = -F q:=by
    intro q
    have h1:(∀ x,((Equiv.swap a b* q) x).1.2=x.1.2)↔ ∀ x,(q x).1.2=x.1.2 :=
      forall_congr' fun x=>by rw[Equiv.Perm.mul_apply,htc]
    have h2:j∘ ⇑(Equiv.swap a b* q)=j∘ ⇑q:=funext fun x=>htj (q x)
    have h3:((Equiv.Perm.sign (Equiv.swap a b* q):ℤ):L) =
        -((Equiv.Perm.sign q:ℤ):L):=by
      rw[Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hab]
      simp
    rw[hF,hF]
    by_cases h4 : ∀ x,(q x).1.2=x.1.2
    · rw[if_pos (h1.2 h4),if_pos h4,h2,h3,neg_mul]
    · rw[if_neg (mt h1.1 h4),if_neg h4,neg_zero]
  have hS : ∑ q,F q = -∑ q,F q:=by
    rw[← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b)) F).symm.trans ?_
    exact Finset.sum_congr rfl fun q _=>hneg q
  have h2:(2:L)* ∑ q,F q=0:=by linear_combination hS
  have h0:=(mul_eq_zero.1 h2).resolve_left two_ne_zero
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h0
  exact (hF q).symm
lemma qb1 [CharZero L] (μ:YoungDiagram) {n:ℕ} (h:n < μ.colLen 0) :
 weylModule μ n L = ⊥ := by
  classical
  refine qeg.2 (LinearMap.ext fun f=>funext fun i => ?_)
  refine (qbj μ n f i).trans ?_
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : ∀ a,(p a).1.1=a.1.1
  · refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) (qck μ h (i∘ ⇑p) f)
    by_cases hq : ∀ a,(q a).1.2=a.1.2
    · rw[if_pos ⟨hp,hq⟩,if_pos hq]
      rfl
    · rw[if_neg fun h=>hq h.2,if_neg hq]
  · exact Finset.sum_eq_zero fun q _=>if_neg fun h=>hp h.1
lemma qdz [CharZero L] (μ:YoungDiagram) {n:ℕ} (h:μ.colLen 0≤ n) :
 weylModule μ n L≠ ⊥ := by
  classical
  intro hbot
  have hlt : ∀ c:μ.cells,c.1.1 < n:=by
    intro c
    have h1:(c.1.1,c.1.2)∈ μ:=(qd3 _).1 c.2
    exact lt_of_lt_of_le
      (qd2.1 (μ.up_left_mem le_rfl (Nat.zero_le _) h1)) h
  obtain ⟨i0,hi0⟩ : ∃ i0:μ.cells→ Fin n, ∀ c,(i0 c).1=c.1.1 :=
    ⟨fun c=>⟨c.1.1,hlt c⟩,fun _=>rfl⟩
  have hY:youngSymmetrizer μ n L=0:=qeg.1 hbot
  have hy:youngSymmetrizer μ n L (Pi.single i0 1) i0=0:=by
    rw[hY]
    rfl
  rw[qbj] at hy
  have hterm : ∀ p q:Equiv.Perm μ.cells,
      (if (∀ a,(p a).1.1=a.1.1)∧ (∀ a,(q a).1.2=a.1.2) then
        ((Equiv.Perm.sign q:ℤ):L) *
          (Pi.single i0 (1:L):(μ.cells→ Fin n)→ L) (i0∘ ⇑(p* q)) else 0) =
      if q=1 then (if ∀ a,(p a).1.1=a.1.1 then (1:L) else 0) else 0:=by
    intro p q
    by_cases hp : ∀ a,(p a).1.1=a.1.1
    · by_cases hq1:q=1
      · subst hq1
        have h1:i0∘ ⇑(p* 1)=i0:=funext fun a=>Fin.ext (by
          rw[mul_one,Function.comp_apply,hi0,hi0,hp])
        rw[if_pos ⟨hp,fun _=>rfl⟩,if_pos rfl,if_pos hp,h1,Pi.single_eq_same,
          Equiv.Perm.sign_one]
        simp
      · rw[if_neg hq1]
        by_cases hq : ∀ a,(q a).1.2=a.1.2
        · have h1:i0∘ ⇑(p* q)≠ i0:=by
            intro e
            refine hq1 (Equiv.ext fun a=>Subtype.ext (Prod.ext ?_ (hq a)))
            have h2:=congrArg Fin.val (congrFun e a)
            rw[Function.comp_apply,hi0,hi0,Equiv.Perm.mul_apply,hp] at h2
            exact h2
          rw[if_pos ⟨hp,hq⟩,Pi.single_eq_of_ne h1,mul_zero]
        · rw[if_neg fun h=>hq h.2]
    · rw[if_neg fun h=>hp h.1,if_neg hp,ite_self]
  have hsum : ∑ p:Equiv.Perm μ.cells,(if ∀ a,(p a).1.1=a.1.1 then (1:L) else 0)=0:=by
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) hy
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _=>(hterm p q).symm)
    rw[Finset.sum_ite_eq' Finset.univ (1:Equiv.Perm μ.cells)
      (fun _=>if ∀ a,(p a).1.1=a.1.1 then (1:L) else 0),if_pos (qd1 _)]
  rw[Finset.sum_boole,Nat.cast_eq_zero,Finset.card_eq_zero] at hsum
  have h1:(1:Equiv.Perm μ.cells)∈ Finset.univ.filter
      (fun p:Equiv.Perm μ.cells => ∀ a,(p a).1.1=a.1.1) :=
    Finset.mem_filter.2 ⟨qd1 _,fun _=>rfl⟩
  rw[hsum] at h1
  exact Finset.notMem_empty _ h1
end Weyl
end P3
end P6_P3
noncomputable section P6_P5a
section P5a
open Equiv Finset
variable {X:Type*} [Fintype X] [DecidableEq X]
def qe (f:X→ ℕ):Finset (Perm X):=univ.filter fun s => ∀ x,f (s x)=f x
lemma qi {f:X→ ℕ} {s:Perm X}:s∈ qe f↔ ∀ x,f (s x)=f x:=by
  unfold qe
  rw[mem_filter]
  exact ⟨fun h=>h.2,fun h=>⟨mem_univ _,h⟩⟩
lemma qa8 (s:Perm X) (x:X):s (s⁻¹ x)=x:=s.apply_symm_apply x
lemma qB (s:Perm X) (x:X):s⁻¹ (s x)=x:=s.symm_apply_apply x
lemma qav (f:X→ ℕ):(1:Perm X)∈ qe f:=qi.2 fun _=>rfl
lemma qr {f:X→ ℕ} {s t:Perm X} (hs:s∈ qe f) (ht:t∈ qe f) :
 s* t∈ qe f :=
  qi.2 fun x=>(qi.1 hs (t x)).trans (qi.1 ht x)
lemma qC {f:X→ ℕ} {s:Perm X} (hs:s∈ qe f):s⁻¹∈ qe f :=
  qi.2 fun x=>by
    have h:=qi.1 hs (s⁻¹ x)
    rw[qa8] at h
    exact h.symm
lemma ql {f:X→ ℕ} {x y:X} (h:f x=f y):swap x y∈ qe f :=
  qi.2 fun z=>by
    by_cases hx:z=x
    · rw[hx,swap_apply_left,h]
    · by_cases hy:z=y
      · rw[hy,swap_apply_right,h]
      · rw[swap_apply_of_ne_of_ne hx hy]
def qn (r c:X→ ℕ) (i k:ℕ):Finset X :=
  (univ.filter fun x=>c x < k).filter fun x=>r x=i
lemma qj {r c:X→ ℕ} {i k:ℕ} {x:X}:x∈ qn r c i k↔ c x < k∧ r x=i:=by
  unfold qn
  rw[mem_filter,mem_filter]
  exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨mem_univ _,h.1⟩,h.2⟩⟩
lemma qal {r c c':X→ ℕ} (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j)
 (hinj : ∀ x y,r x=r y→ c' x=c' y→ x=y) (i k:ℕ) :
 (qn r c' i k).card≤ (qn r c i k).card:=by
  by_cases h : ∀ j,j < k→ ∃ y,r y=i∧ c y=j
  · have h1:(qn r c' i k).card≤ (range k).card:=by
      refine card_le_card_of_injOn c' ?_ ?_
      · intro x hx
        exact mem_coe.2 (mem_range.2 (qj.1 (mem_coe.1 hx)).1)
      · intro x hx y hy hxy
        exact hinj x y ((qj.1 (mem_coe.1 hx)).2.trans
          (qj.1 (mem_coe.1 hy)).2.symm) hxy
    have h2:range k⊆ (qn r c i k).image c:=by
      intro j hj
      obtain ⟨y,hy,hyj⟩:=h j (mem_range.1 hj)
      exact mem_image.2 ⟨y,qj.2 ⟨by rw[hyj]; exact mem_range.1 hj,hy⟩,hyj⟩
    exact h1.trans ((card_le_card h2).trans card_image_le)
  · push Not at h
    obtain ⟨j,hj,hne⟩:=h
    refine card_le_card fun x hx => ?_
    have hr:=(qj.1 hx).2
    refine qj.2 ⟨?_,hr⟩
    by_contra hk
    obtain ⟨y,hy,hyj⟩:=hrow x j (by omega)
    exact hne y (hy.trans hr) hyj
lemma qU (r c:X→ ℕ) (k:ℕ) :
 ∑ i∈ univ.image r,(qn r c i k).card=(univ.filter fun x=>c x < k).card:=by
  unfold qn
  exact (card_eq_sum_card_fiberwise fun x _ =>
    mem_coe.2 (mem_image_of_mem r (mem_univ x))).symm
lemma qao (c:X→ ℕ) (g:Perm X) (k:ℕ) :
 (univ.filter fun x=>c (g⁻¹ x) < k).card=(univ.filter fun x=>c x < k).card:=by
  refine card_equiv (g⁻¹:Perm X) fun x => ?_
  rw[mem_filter,mem_filter]
  exact ⟨fun h=>⟨mem_univ _,h.2⟩,fun h=>⟨mem_univ _,h.2⟩⟩
lemma qb9 {r c:X→ ℕ} (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j)
 {g:Perm X} (hinj : ∀ x y,r x=r y→ c (g⁻¹ x)=c (g⁻¹ y)→ x=y) (x:X) :
 ∃ y,r y=r x∧ c y=c (g⁻¹ x):=by
  obtain ⟨z,hz,hmax⟩:=exists_max_image (univ.filter fun y=>r y=r x) c
    ⟨x,mem_filter.2 ⟨mem_univ _,rfl⟩⟩
  have hzr:r z=r x:=(mem_filter.1 hz).2
  have hsum : ∑ i∈ univ.image r,(qn r (fun y=>c (g⁻¹ y)) i (c z+ 1)).card
      = ∑ i∈ univ.image r,(qn r c i (c z+ 1)).card:=by
    rw[qU,qU]
    exact qao c g _
  have hcard:=(sum_eq_sum_iff_of_le fun i _ =>
    qal (c':=fun y=>c (g⁻¹ y)) hrow hinj i (c z+ 1)).1 hsum (r x)
      (mem_image_of_mem r (mem_univ x))
  have hsub:qn r (fun y=>c (g⁻¹ y)) (r x) (c z+ 1)⊆ qn r c (r x) (c z+ 1):=by
    intro y hy
    have hyr:=(qj.1 hy).2
    exact qj.2 ⟨Nat.lt_succ_of_le (hmax y (mem_filter.2 ⟨mem_univ _,hyr⟩)),hyr⟩
  have hset:=eq_of_subset_of_card_le hsub hcard.ge
  have hx:x∈ qn r c (r x) (c z+ 1) :=
    qj.2 ⟨Nat.lt_succ_of_le (hmax x (mem_filter.2 ⟨mem_univ _,rfl⟩)),rfl⟩
  rw[← hset] at hx
  have hlt:c (g⁻¹ x) < c z+ 1:=(qj.1 hx).1
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
  · obtain ⟨y,hy,hyc⟩:=hrow z _ h
    exact ⟨y,hy.trans hzr,hyc⟩
  · exact ⟨z,hzr,h.symm⟩
lemma qca {r c:X→ ℕ} (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j)
 (g:Perm X):(∃ p∈ qe r, ∃ q∈ qe c,g=p* q) ∨
 ∃ x y,x≠ y∧ r x=r y∧ c (g⁻¹ x)=c (g⁻¹ y):=by
  by_cases h : ∃ x y,x≠ y∧ r x=r y∧ c (g⁻¹ x)=c (g⁻¹ y)
  · exact Or.inr h
  left
  have hinj : ∀ x y,r x=r y→ c (g⁻¹ x)=c (g⁻¹ y)→ x=y:=by
    intro x y h1 h2
    by_contra hne
    exact h ⟨x,y,hne,h1,h2⟩
  choose s hs1 hs2 using qb9 hrow hinj
  have hs:Function.Injective s:=by
    intro x y hxy
    refine hinj x y ?_ ?_
    · rw[← hs1 x, ← hs1 y,hxy]
    · rw[← hs2 x, ← hs2 y,hxy]
  let e:Perm X:=Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
  have he:e∈ qe r:=qi.2 fun x=>hs1 x
  refine ⟨e⁻¹,qC he,e* g,qi.2 fun x => ?_,(inv_mul_cancel_left e g).symm⟩
  have h1:c (s (g x))=c (g⁻¹ (g x)):=hs2 (g x)
  rw[qB] at h1
  exact h1
section Alg
variable (K:Type*) [Field K]
noncomputable def qc (r:X→ ℕ):MonoidAlgebra K (Perm X) :=
  ∑ p∈ qe r,MonoidAlgebra.single p 1
noncomputable def qd (c:X→ ℕ):MonoidAlgebra K (Perm X) :=
  ∑ q∈ qe c,MonoidAlgebra.single q (((Perm.sign q:ℤˣ):ℤ):K)
noncomputable def qb (r c:X→ ℕ):MonoidAlgebra K (Perm X):=qc K r* qd K c
variable {K}
lemma qb2 (p q:Perm X):(((Perm.sign (p* q):ℤˣ):ℤ):K)
 = ((Perm.sign p:ℤˣ):ℤ)* ((Perm.sign q:ℤˣ):ℤ):=by
  rw[Perm.sign_mul,Units.val_mul,Int.cast_mul]
lemma qbk (p:Perm X) :
 ((((Perm.sign p:ℤˣ):ℤ):K))* ((Perm.sign p:ℤˣ):ℤ)=1:=by
  rw[← Int.cast_mul, ← Units.val_mul,Int.units_mul_self,qes,Int.cast_one]
lemma qK {r:X→ ℕ} {p:Perm X} (hp:p∈ qe r) :
 MonoidAlgebra.single p (1:K)* qc K r=qc K r:=by
  unfold qc
  rw[mul_sum]
  refine sum_equiv (Equiv.mulLeft p) (fun s=>⟨fun h=>qr hp h,fun h => ?_⟩)
    fun s _ => ?_
  · have h1:p⁻¹* (p* s)∈ qe r:=qr (qC hp) h
    rwa[inv_mul_cancel_left] at h1
  · show _=MonoidAlgebra.single (p* s) (1:K)
    rw[qd0,one_mul]
lemma qL {c:X→ ℕ} {q:Perm X} (hq:q∈ qe c) :
 qd K c* MonoidAlgebra.single q (1:K)
 = (((Perm.sign q:ℤˣ):ℤ):K)• qd K c:=by
  unfold qd
  rw[sum_mul,smul_sum]
  refine sum_equiv (Equiv.mulRight q) (fun s=>⟨fun h=>qr h hq,fun h => ?_⟩)
    fun s _ => ?_
  · have h1:s* q* q⁻¹∈ qe c:=qr h (qC hq)
    rwa[mul_inv_cancel_right] at h1
  · show _=(((Perm.sign q:ℤˣ):ℤ):K) •
      MonoidAlgebra.single (s* q) (((Perm.sign (s* q):ℤˣ):ℤ):K)
    rw[qd0,mul_one,qek,
      smul_eq_mul,qb2,mul_left_comm,qbk,mul_one]
lemma qV {r:X→ ℕ} (c:X→ ℕ) {p:Perm X} (hp:p∈ qe r) :
 MonoidAlgebra.single p (1:K)* qb K r c=qb K r c:=by
  unfold qb
  rw[← mul_assoc,qK hp]
lemma qW (r:X→ ℕ) {c:X→ ℕ} {q:Perm X} (hq:q∈ qe c) :
 qb K r c* MonoidAlgebra.single q (1:K)
 = (((Perm.sign q:ℤˣ):ℤ):K)• qb K r c:=by
  unfold qb
  rw[mul_assoc,qL hq,mul_smul_comm]
lemma qaz {a:MonoidAlgebra K (Perm X)} {p:Perm X}
 (h:MonoidAlgebra.single p (1:K)* a=a) (g:Perm X) :
 a.coeff (p* g)=a.coeff g:=by
  have h1:=congrArg (fun b:MonoidAlgebra K (Perm X)=>b.coeff (p* g)) h
  simp only[qd5,one_mul,inv_mul_cancel_left] at h1
  exact h1.symm
lemma qap {a:MonoidAlgebra K (Perm X)} {q:Perm X}
 (h:a* MonoidAlgebra.single q (1:K)=(((Perm.sign q:ℤˣ):ℤ):K)• a) (g:Perm X) :
 a.coeff g=(((Perm.sign q:ℤˣ):ℤ):K)* a.coeff (g* q):=by
  have h1:=congrArg (fun b:MonoidAlgebra K (Perm X)=>b.coeff (g* q)) h
  simp only[qeb,mul_one,mul_inv_cancel_right,
    qef,smul_eq_mul] at h1
  exact h1
lemma qD (r c:X→ ℕ):qb K r c
 = ∑ p∈ qe r, ∑ q∈ qe c,MonoidAlgebra.single (p* q) (((Perm.sign q:ℤˣ):ℤ):K):=by
  unfold qb qc qd
  rw[sum_mul_sum]
  refine sum_congr rfl fun p _=>sum_congr rfl fun q _ => ?_
  rw[qd0,one_mul]
lemma qt {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y) :
 (qb K r c).coeff 1=1:=by
  have key : ∀ p∈ qe r, ∀ q∈ qe c,p* q=1→ p=1∧ q=1:=by
    intro p hp q hq h
    have hpq:p=q⁻¹:=eq_inv_of_mul_eq_one_left h
    have h1:p=1:=by
      refine Equiv.ext fun x => ?_
      refine hinj _ _ (qi.1 hp x) ?_
      rw[hpq]
      exact qi.1 (qC hq) x
    refine ⟨h1, ?_⟩
    rw[h1,one_mul] at h
    exact h
  rw[qD,qep,qee,
    sum_eq_single_of_mem 1 (qav r),qep,qee,
    sum_eq_single_of_mem 1 (qav c)]
  · rw[qd7,mul_one,Finsupp.single_eq_same,Perm.sign_one,qes,
      Int.cast_one]
  · intro q hq hne
    rw[qd7]
    exact Finsupp.single_eq_of_ne' fun h=>hne (key 1 (qav r) q hq h).2
  · intro p hp hne
    rw[qep,qee]
    refine sum_eq_zero fun q hq => ?_
    rw[qd7]
    exact Finsupp.single_eq_of_ne' fun h=>hne (key p hp q hq h).1
lemma qbl {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y) :
 (qb K r c).coeff 1=1:=qt hinj
lemma qE {Y:Type*} [Fintype Y] [DecidableEq Y] (e:Y ≃ X) (f:X→ ℕ)
 (s:Perm Y):s∈ qe (f∘ e)↔ e.permCongr s∈ qe f:=by
  rw[qi,qi]
  constructor
  · intro h x
    have h1:f (e (s (e.symm x)))=f (e (e.symm x)):=h (e.symm x)
    rw[e.apply_symm_apply] at h1
    exact h1
  · intro h y
    have h1:f (e (s (e.symm (e y))))=f (e y):=h (e y)
    rw[e.symm_apply_apply] at h1
    exact h1
lemma qa9 {Y:Type*} [Fintype Y] [DecidableEq Y] (e:Y ≃ X) (r c:X→ ℕ) :
 MonoidAlgebra.mapDomain e.permCongr (qb K (r∘ e) (c∘ e))=qb K r c:=by
  let φ:MonoidAlgebra K (Perm Y) →+ MonoidAlgebra K (Perm X) :=
    { toFun:=MonoidAlgebra.mapDomain e.permCongr
      map_zero':=MonoidAlgebra.mapDomain_zero _
      map_add':=MonoidAlgebra.mapDomain_add _ }
  show φ _=_
  rw[qD,qD,map_sum]
  refine sum_equiv e.permCongr (qE e r) fun p _ => ?_
  rw[map_sum]
  refine sum_equiv e.permCongr (qE e c) fun q _ => ?_
  show MonoidAlgebra.mapDomain e.permCongr (MonoidAlgebra.single (p* q) _)=_
  rw[MonoidAlgebra.mapDomain_single,Equiv.permCongr_mul,Perm.sign_permCongr]
variable [CharZero K]
lemma qae {r c:X→ ℕ}
 (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j) {a:MonoidAlgebra K (Perm X)}
 (hl : ∀ p∈ qe r,MonoidAlgebra.single p (1:K)* a=a)
 (hr : ∀ q∈ qe c,a* MonoidAlgebra.single q (1:K)
 = (((Perm.sign q:ℤˣ):ℤ):K)• a) (h1:a.coeff 1=0):a=0:=by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  show a.coeff g=0
  rcases qca hrow g with ⟨p,hp,q,hq,rfl⟩ | ⟨x,y,hne,hxy,hcxy⟩
  · have h2:=qap (hr q hq) 1
    rw[h1,one_mul] at h2
    rw[qaz (hl p hp)]
    have h3:=congrArg (fun z=>(((Perm.sign q:ℤˣ):ℤ):K)* z) h2
    simp only[mul_zero, ← mul_assoc,qbk,one_mul] at h3
    exact h3.symm
  · have hne':g⁻¹ x≠ g⁻¹ y:=fun h=>hne (g⁻¹.injective h)
    have h2:=qaz (hl _ (ql hxy)) g
    have h3:=qap (hr _ (ql hcxy)) g
    rw[← swap_mul_eq_mul_swap,h2,Perm.sign_swap hne',Units.val_neg,qes,
      Int.cast_neg,Int.cast_one,neg_one_mul] at h3
    exact CharZero.eq_neg_self_iff.1 h3
lemma qbm {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y)
 (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j) {a:MonoidAlgebra K (Perm X)}
 (hl : ∀ p∈ qe r,MonoidAlgebra.single p (1:K)* a=a)
 (hr : ∀ q∈ qe c,a* MonoidAlgebra.single q (1:K)
 = (((Perm.sign q:ℤˣ):ℤ):K)• a):a=a.coeff 1• qb K r c:=by
  refine sub_eq_zero.1 (qae (r:=r) (c:=c) hrow ?_ ?_ ?_)
  · intro p hp
    rw[mul_sub,hl p hp,mul_smul_comm,qV c hp]
  · intro q hq
    rw[sub_mul,hr q hq,smul_mul_assoc,qW r hq,smul_sub,smul_comm]
  · have h2:(a- a.coeff 1• qb K r c).coeff 1
        = a.coeff 1- a.coeff 1* (qb K r c).coeff 1:=rfl
    rw[h2,qt hinj,mul_one,sub_self]
lemma qM {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y)
 (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j) (b:MonoidAlgebra K (Perm X)) :
 qb K r c* b* qb K r c=(qb K r c* b* qb K r c).coeff 1• qb K r c:=by
  refine qbm hinj hrow ?_ ?_
  · intro p hp
    rw[← mul_assoc, ← mul_assoc,qV c hp]
  · intro q hq
    rw[mul_assoc,qW r hq,mul_smul_comm]
lemma qam {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y)
 (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j) (b:MonoidAlgebra K (Perm X)) :
 ∃ k:K,qb K r c* b* qb K r c=k• qb K r c :=
  ⟨_,qM hinj hrow b⟩
lemma qab {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y) :
 qb K r c* qb K r c≠ 0:=by
  intro h
  let N:Matrix (Perm X) (Perm X) K:=fun g k=>(qb K r c).coeff (g⁻¹* k)
  have hN:N* N=0:=by
    ext g k
    have h1:(qb K r c* qb K r c).coeff (g⁻¹* k)
        = ∑ u:Perm X,(qb K r c).coeff u* (qb K r c).coeff (u⁻¹* (g⁻¹* k)):=by
      rw[MonoidAlgebra.coeff_mul_apply_left]
      exact Finsupp.sum_fintype _ _ fun _=>zero_mul _
    rw[h] at h1
    have h2 : ∑ u:Perm X,(qb K r c).coeff u* (qb K r c).coeff (u⁻¹* (g⁻¹* k))
        = ∑ s:Perm X,N g s* N s k:=by
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
      show _=(qb K r c).coeff (g⁻¹* (g* u))* (qb K r c).coeff ((g* u)⁻¹* k)
      rw[inv_mul_cancel_left,_root_.mul_inv_rev,mul_assoc]
    rw[qd4, ← h2, ← h1]
    rfl
  have ht:N.trace=0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent ⟨2,by rw[pow_two,hN]⟩).eq_zero
  have ht2:N.trace=(Fintype.card (Perm X):K):=by
    have h3 : ∀ g:Perm X,N g g=1:=by
      intro g
      show (qb K r c).coeff (g⁻¹* g)=1
      rw[inv_mul_cancel,qt hinj]
    show ∑ g:Perm X,N g g=_
    refine (sum_congr rfl fun g _=>h3 g).trans ?_
    rw[sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw[ht] at ht2
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 ht2.symm)
lemma qb3 {r c:X→ ℕ} (hinj : ∀ x y,r x=r y→ c x=c y→ x=y)
 (hrow : ∀ x j,j < c x→ ∃ y,r y=r x∧ c y=j) :
 ∃ n:K,n≠ 0∧ qb K r c* qb K r c=n• qb K r c:=by
  have h:=qM (K:=K) hinj hrow 1
  rw[mul_one] at h
  refine ⟨(qb K r c* qb K r c).coeff 1,fun h0=>qab (K:=K) hinj ?_,h⟩
  rw[h,h0,zero_smul]
end Alg
lemma qF (μ:YoungDiagram) (x y:μ.cells) (h1:x.1.1=y.1.1) (h2:x.1.2=y.1.2) :
 x=y:=Subtype.ext (Prod.ext h1 h2)
lemma qX (μ:YoungDiagram) (x:μ.cells) (j:ℕ) (hj:j < x.1.2) :
 ∃ y:μ.cells,y.1.1=x.1.1∧ y.1.2=j :=
  ⟨⟨(x.1.1,j),(qd3 _).2
    (μ.up_left_mem le_rfl hj.le ((qd3 _).1 x.2))⟩,rfl,rfl⟩
end P5a
end P6_P5a
noncomputable section P6_P4
noncomputable section P4
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L] {n:ℕ}
lemma qaq {ι:Type} (s t:Equiv.Perm ι) (v:(ι→ Fin n)→ L) :
 permAct n L (s* t) v=permAct n L s (permAct n L t v):=rfl
lemma qcx {ι:Type} (a b:MonoidAlgebra L (Equiv.Perm ι)) :
 (a* b).coeff 1=(b* a).coeff 1:=by
  induction a using MonoidAlgebra.induction_linear with
  | zero=>simp
  | add x y hx hy =>
    rw[add_mul,mul_add,qeq,qeq,Finsupp.add_apply,
      Finsupp.add_apply,hx,hy]
  | single m r =>
    rw[qd5,qeb,mul_one,
      one_mul,mul_comm]
lemma qdf {ι:Type} {c:MonoidAlgebra L (Equiv.Perm ι)} {k kσ:L} (hc:c* c=k• c)
 (h1:c.coeff 1=1) (σ:Equiv.Perm ι)
 (h:c* MonoidAlgebra.single σ 1* c=kσ• c):kσ=k* c.coeff σ⁻¹:=by
  have e1:(c* MonoidAlgebra.single σ 1* c).coeff 1=kσ:=by
    rw[h,qef,h1,smul_eq_mul,mul_one]
  have e2:(c* MonoidAlgebra.single σ 1* c).coeff 1=k* c.coeff σ⁻¹:=by
    rw[mul_assoc,qcx,mul_assoc,hc,qd5,
      qef,mul_one,one_mul,smul_eq_mul]
  rw[← e1,e2]
lemma qbn {ι:Type} [Fintype ι] [DecidableEq ι] (a:MonoidAlgebra L (Equiv.Perm ι))
 (v:(ι→ Fin n)→ L):qk ι n L a v = ∑ σ,a.coeff σ• permAct n L σ v:=by
  induction a using MonoidAlgebra.induction_linear with
  | zero=>simp
  | add a b ha hb =>
    rw[map_add,LinearMap.add_apply,ha,hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw[qeq,Finsupp.add_apply,add_smul]
  | single m r =>
    rw[qo,qd8,Finset.sum_eq_single m]
    · rw[qd7,qew,if_pos rfl]
    · intro b _ hb
      rw[qd7,qew,if_neg (Ne.symm hb),zero_smul]
    · exact fun h=>absurd (qd1 m) h
lemma qdg {ι:Type} [Fintype ι] [DecidableEq ι] (c:MonoidAlgebra L (Equiv.Perm ι)) (k:L)
 (hk:k≠ 0) (hc:c* c=k• c) (h1:c.coeff 1=1)
 (hs : ∀ b, ∃ kb:L,c* b* c=kb• c) {x y:(ι→ Fin n)→ L} (hx0:x≠ 0)
 (hx:x∈ LinearMap.range (qk ι n L c)) (hy:y∈ LinearMap.range (qk ι n L c)) :
 ∃ φ:((ι→ Fin n)→ L) →ₗ[L] ((ι→ Fin n)→ L),
 (∀ (σ:Equiv.Perm ι) (v:(ι→ Fin n)→ L),
 φ (permAct n L σ v)=permAct n L σ (φ v))∧ φ x=k• y:=by
  set Q:=qk ι n L c with hQ
  have hcc : ∀ v∈ LinearMap.range Q,Q v=k• v:=by
    rintro _ ⟨u,rfl⟩
    rw[← Module.End.mul_apply,hQ, ← map_mul,hc,map_smul,qd8]
  have hky : ∀ σ:Equiv.Perm ι,Q (permAct n L σ y)=(k* c.coeff σ⁻¹)• y:=by
    intro σ
    obtain ⟨kσ,hkσ⟩:=hs (MonoidAlgebra.single σ 1)
    obtain ⟨u,rfl⟩:=hy
    have e:=congrArg (fun T=>qk ι n L T u) hkσ
    simp only[map_mul,map_smul,qo,one_smul,Module.End.mul_apply,
      qd8] at e
    rw[hQ,e,qdf hc h1 σ hkσ]
  obtain ⟨a,ha⟩:=Function.ne_iff.1 hx0
  let f:((ι→ Fin n)→ L) →ₗ[L] L :=
    (x a)⁻¹• LinearMap.proj (R:=L) (φ:=fun _:ι→ Fin n=>L) a
  have hf : ∀ v,f v=(x a)⁻¹* v a:=fun v=>rfl
  have hfx:f x=1:=by rw[hf]; exact inv_mul_cancel₀ ha
  let φ:((ι→ Fin n)→ L) →ₗ[L] ((ι→ Fin n)→ L) :=
    { toFun:=fun v => ∑ σ,f (permAct n L σ⁻¹ v)• permAct n L σ y
      map_add':=fun v w=>by simp only[map_add,add_smul,Finset.sum_add_distrib]
      map_smul':=fun r v=>by
        simp only[map_smul,smul_eq_mul,mul_smul,RingHom.id_apply,Finset.smul_sum] }
  have hφ : ∀ v,φ v = ∑ σ,f (permAct n L σ⁻¹ v)• permAct n L σ y:=fun v=>rfl
  have hcom : ∀ (τ:Equiv.Perm ι) (v:(ι→ Fin n)→ L),
      φ (permAct n L τ v)=permAct n L τ (φ v):=by
    intro τ v
    rw[hφ,hφ,map_sum, ← _root_.Equiv.sum_comp (Equiv.mulLeft τ)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    show f (permAct n L (τ* ρ)⁻¹ (permAct n L τ v))• permAct n L (τ* ρ) y =
      permAct n L τ (f (permAct n L ρ⁻¹ v)• permAct n L ρ y)
    rw[map_smul, ← qaq,_root_.mul_inv_rev,inv_mul_cancel_right,qaq]
  have hQφ : ∀ v,Q (φ v)=φ (Q v):=by
    intro v
    rw[hQ,qbn,qbn,map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw[map_smul,hcom]
  have ha':Q (φ x)=k• φ x:=by rw[hQφ,hcc x hx,map_smul]
  have hb':Q (φ x)=(k* k)• y:=by
    rw[hφ,map_sum]
    simp only[map_smul,hky,smul_smul]
    rw[← Finset.sum_smul]
    congr 1
    calc ∑ σ,f (permAct n L σ⁻¹ x)* (k* c.coeff σ⁻¹)
        = k* f (∑ σ,c.coeff σ⁻¹• permAct n L σ⁻¹ x):=by
          rw[map_sum,qeh]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw[map_smul,smul_eq_mul]
          ring
      _=k* f (Q x):=by
          rw[hQ,qbn]
          congr 2
          exact _root_.Equiv.sum_comp (Equiv.inv (Equiv.Perm ι)) (fun σ=>c.coeff σ• permAct n L σ x)
      _=k* k:=by rw[hcc x hx,map_smul,hfx,smul_eq_mul,mul_one]
  refine ⟨φ,hcom, ?_⟩
  have e:φ x=k⁻¹• ((k* k)• y):=by rw[← hb',ha',inv_smul_smul₀ hk]
  rw[e,smul_smul, ← mul_assoc,inv_mul_cancel₀ hk,one_mul]
lemma qbc [CharZero K] [IsAlgClosed L] {ι:Type} [Fintype ι] [DecidableEq ι]
 (c:MonoidAlgebra L (Equiv.Perm ι)) (k:L) (hk:k≠ 0) (hc:c* c=k• c)
 (h1:c.coeff 1=1) (hs : ∀ b, ∃ kb:L,c* b* c=kb• c)
 (W:Submodule L ((ι→ Fin n)→ L)) (hW:W≤ LinearMap.range (qk ι n L c))
 (hinv : ∀ g:SpecialLinearGroup (Fin n) K, ∀ w∈ W,tensorAct ι (toL L g) w∈ W) :
 W = ⊥ ∨ W=LinearMap.range (qk ι n L c):=by
  by_cases hW0:W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨x,hxW,hx0⟩:=qej hW0
  refine le_antisymm hW fun y hy => ?_
  obtain ⟨φ,hcom,hφx⟩:=qdg c k hk hc h1 hs hx0 (hW hxW) hy
  have hmem:=qcw K φ hcom
  let S:Submodule L (((ι→ Fin n)→ L) →ₗ[L] ((ι→ Fin n)→ L)) :=
    { carrier:={T | T x∈ W}
      add_mem':=fun ha hb=>W.add_mem ha hb
      zero_mem':=W.zero_mem
      smul_mem':=fun r _ ha=>W.smul_mem r ha }
  have hle:Submodule.span L (Set.range fun g:SpecialLinearGroup (Fin n) K =>
      tensorAct ι (toL L g))≤ S:=by
    rw[Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    exact hinv g x hxW
  have h2:φ x∈ W:=hle hmem
  rw[hφx] at h2
  have h3:=W.smul_mem k⁻¹ h2
  rwa[inv_smul_smul₀ hk] at h3
end P4
end P6_P4
noncomputable section P6_P5d
section P5d
variable {L:Type v} [Field L]
lemma qba {d:ℕ} {z:MonoidAlgebra L (Equiv.Perm (Fin d))}
 (hz:z∈ Subalgebra.center L (MonoidAlgebra L (Equiv.Perm (Fin d))))
 (h g:Equiv.Perm (Fin d)):z.coeff (h* g* h⁻¹)=z.coeff g:=by
  have h1:=congrArg (fun b:MonoidAlgebra L (Equiv.Perm (Fin d))=>b.coeff (h* g))
    (Subalgebra.mem_center_iff.1 hz (MonoidAlgebra.single h 1))
  simp only[qd5,qeb,one_mul,
    mul_one,inv_mul_cancel_left] at h1
  exact h1.symm
lemma qbe (w:List ℕ):(YoungDiagram.cellsOfRowLens w).card=w.sum:=by
  induction w with
  | nil=>rw[YoungDiagram.cellsOfRowLens,Finset.card_empty,List.sum_nil]
  | cons a w ih =>
    rw[YoungDiagram.cellsOfRowLens,Finset.card_union_of_disjoint,Finset.card_product,
      Finset.card_singleton,Finset.card_range,Finset.card_map,ih,List.sum_cons,one_mul]
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have h0:x.1=0:=Finset.mem_singleton.1 (Finset.mem_product.1 hx).1
    obtain ⟨y,_,hy⟩:=Finset.mem_map.1 hx'
    have h1:y.1+ 1=x.1:=congrArg Prod.fst hy
    omega
def qac {m:ℕ} (p:m.Partition):YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (Multiset.pairwise_sort _ _).sortedGE
lemma qbx {m:ℕ} (p:m.Partition):(qac p).cells.card=m:=by
  have h1:(qac p).cells.card=(p.parts.sort (· ≥ ·)).sum:=qbe _
  rw[h1, ← Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]
lemma qcb {m:ℕ} {p q:m.Partition} (h:qac p=qac q):p=q:=by
  have key : ∀ p:m.Partition,(qac p).rowLens=p.parts.sort (· ≥ ·):=fun p =>
    YoungDiagram.rowLens_ofRowLens_eq_self fun x hx=>p.parts_pos ((Multiset.mem_sort _).1 hx)
  have h1:p.parts.sort (· ≥ ·)=q.parts.sort (· ≥ ·):=by rw[← key p, ← key q,h]
  refine Nat.Partition.ext ?_
  rw[← Multiset.sort_eq p.parts (· ≥ ·),h1,Multiset.sort_eq]
lemma qbo (d:ℕ) : ∃ (κ:Type) (_:Finite κ)
 (g:κ→ {μ:YoungDiagram // μ.cells.card=d})
 (Ψ:Subalgebra.center L (MonoidAlgebra L (Equiv.Perm (Fin d))) →ₗ[L] (κ→ L)),
 Function.Injective g∧ Function.Injective Ψ:=by
  choose rep hrep using fun C:ConjClasses (Equiv.Perm (Fin d))=>C.exists_rep
  refine ⟨ConjClasses (Equiv.Perm (Fin d)),inferInstance,
    fun C=>⟨qac (rep C).partition,(qbx _).trans (qea d)⟩,
    { toFun:=fun z C=>z.1.coeff (rep C)
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }, ?_, ?_⟩
  · intro C D hCD
    have h1:=qcb (congrArg Subtype.val hCD)
    rw[← hrep C, ← hrep D]
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (Equiv.Perm.partition_eq_of_isConj.2 h1)
  · rw[injective_iff_map_eq_zero]
    intro z hz
    refine Subtype.ext (MonoidAlgebra.ext (Finsupp.ext fun g => ?_))
    show z.1.coeff g=0
    have h1:IsConj (rep (ConjClasses.mk g)) g :=
      ConjClasses.mk_eq_mk_iff_isConj.1 (hrep (ConjClasses.mk g))
    obtain ⟨c,hc⟩:=isConj_iff.1 h1
    have h2:z.1.coeff (rep (ConjClasses.mk g))=0:=congrFun hz (ConjClasses.mk g)
    rw[← hc,qba z.2,h2]
end P5d
end P6_P5d
noncomputable section P6_P5e
section P5e
lemma qcc {m:ℕ} {D:Type*} [DivisionRing D] {N N':Matrix (Fin m) (Fin m) D}
 (h:N≠ 0) (h':N'≠ 0) : ∃ w:Matrix (Fin m) (Fin m) D,N* w* N'≠ 0:=by
  obtain ⟨a,b,hab⟩ : ∃ a b,N a b≠ 0:=by
    by_contra! hc
    exact h (Matrix.ext hc)
  obtain ⟨a',b',hab'⟩ : ∃ a b,N' a b≠ 0:=by
    by_contra! hc
    exact h' (Matrix.ext hc)
  refine ⟨Matrix.single b a' (1:D),fun h0 => ?_⟩
  have h1:(N* Matrix.single b a' (1:D)* N':Matrix (Fin m) (Fin m) D) a b' =
      N a b* N' a' b':=by
    rw[qd4,Finset.sum_eq_single a']
    · rw[Matrix.mul_single_apply_same,mul_one]
    · intro k _ hk
      rw[Matrix.mul_single_apply_of_ne (hbj:=hk),zero_mul]
    · exact fun h=>absurd (qd1 _) h
  rw[h0] at h1
  exact mul_ne_zero hab hab' h1.symm
lemma qcd {m:ℕ} {D:Type*} [DivisionRing D] {N:Matrix (Fin m) (Fin m) D}
 {a b:Fin m} (h:N a b≠ 0) :
 ∑ p,Matrix.single p a 1* N* Matrix.single b p (N a b)⁻¹=1:=by
  refine (Finset.sum_congr rfl fun p _ => ?_).trans Matrix.sum_single_one
  rw[Matrix.single_mul_mul_single,one_mul,mul_inv_cancel₀ h]
variable {J:Type*} [DecidableEq J] {R:J→ Type*} [∀ i,Ring (R i)]
lemma qcl (j:J) (u v:R j) (m : ∀ i,R i) :
 (Pi.single j u : ∀ i,R i)* m* Pi.single j v=Pi.single j (u* m j* v):=by
  funext i
  rw[qel,qel]
  by_cases h:i=j
  · subst h
    simp only[Pi.single_eq_same]
  · simp only[Pi.single_eq_of_ne h,zero_mul]
lemma qce (j:J) (m : ∀ i,R i) :
 m* (Pi.single j 1 : ∀ i,R i)=Pi.single j 1* m:=by
  funext i
  rw[qel,qel]
  by_cases h:i=j
  · subst h
    simp only[Pi.single_eq_same,mul_one,one_mul]
  · simp only[Pi.single_eq_of_ne h,zero_mul,mul_zero]
lemma qcm {P:Type*} [Fintype P] (j:J) (s:P→ R j) :
 (Pi.single j (∑ p,s p) : ∀ i,R i) = ∑ p,(Pi.single j (s p) : ∀ i,R i):=by
  funext i
  rw[Finset.sum_apply]
  by_cases h:i=j
  · subst h
    simp only[Pi.single_eq_same]
  · simp only[Pi.single_eq_of_ne h,Finset.sum_const_zero]
lemma qbf {L:Type*} [Field L] {A:Type*} [Ring A] [Algebra L A]
 [IsSemisimpleRing A] {I κ:Type*} [Finite κ] (y:I→ A) (hy : ∀ i,y i≠ 0)
 (hyz : ∀ i j,i≠ j→ ∀ z,y i* z* y j=0) (g:κ→ I) (hg:Function.Injective g)
 (Ψ:Subalgebra.center L A →ₗ[L] (κ→ L)) (hΨ:Function.Injective Ψ) :
 (1:A)∈ Submodule.span L {s | ∃ (i:I) (a b:A),s=a* y i* b}:=by
  obtain ⟨n,D,d,_,_,hd,⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing L A
  have hsep : ∀ i, ∃ j,φ (y i) j≠ 0:=by
    intro i
    by_contra! hc
    exact hy i ((map_eq_zero_iff φ φ.injective).1 (funext hc))
  choose f hf using hsep
  have hfi : ∀ i i',f i=f i'→ i=i':=by
    intro i i' h
    by_contra hne
    have h':φ (y i') (f i)≠ 0:=by
      rw[h]
      exact hf i'
    obtain ⟨w,hw⟩:=qcc (hf i) h'
    have h3:=congrArg φ (hyz i i' hne (φ.symm (Pi.single (f i) w)))
    rw[map_mul,map_mul,map_zero,φ.apply_symm_apply] at h3
    have h4:=congrFun h3 (f i)
    rw[qel,qel,Pi.single_eq_same,Pi.zero_apply] at h4
    exact hw h4
  have hcen : ∀ j:Fin n,φ.symm (Pi.single j 1)∈ Subalgebra.center L A:=by
    intro j
    refine Subalgebra.mem_center_iff.2 fun b=>φ.injective ?_
    rw[map_mul,map_mul,φ.apply_symm_apply]
    exact qce j (φ b)
  have hli:LinearIndependent L
      fun j:Fin n=>(⟨φ.symm (Pi.single j 1),hcen j⟩:Subalgebra.center L A):=by
    refine Fintype.linearIndependent_iff.2 fun t ht j => ?_
    have h1:=congrArg (fun z:Subalgebra.center L A=>φ ((Subalgebra.center L A).val z)) ht
    simp only[map_sum,map_smul,map_zero] at h1
    have h2:=congrFun h1 j
    rw[Finset.sum_apply,Finset.sum_eq_single j] at h2
    · have h3:t j• (1:Matrix (Fin (d j)) (Fin (d j)) (D j))=0:=by
        have h4:φ (φ.symm (Pi.single j 1)) j=1:=by
          rw[φ.apply_symm_apply,Pi.single_eq_same]
        rw[← h4]
        exact h2
      have:=hd j
      exact (smul_eq_zero.1 h3).resolve_right one_ne_zero
    · intro i _ hi
      have h4:φ (φ.symm (Pi.single i 1)) j=0:=by
        rw[φ.apply_symm_apply,Pi.single_eq_of_ne hi.symm]
      show t i• φ (φ.symm (Pi.single i 1)) j=0
      rw[h4,smul_zero]
    · exact fun h=>absurd (qd1 _) h
  have:Fintype κ:=Fintype.ofFinite κ
  have hn:n≤ Fintype.card κ:=by
    have h1:=(hli.map' Ψ (qex.2 hΨ)).fintype_card_le_finrank
    rwa[qea,Module.finrank_pi] at h1
  have hinj:Function.Injective fun k=>f (g k):=fun k k' h=>hg (hfi _ _ h)
  have hn':Fintype.card κ≤ n:=by
    have h1:=Fintype.card_le_of_injective _ hinj
    rwa[qea] at h1
  have hsurj:Function.Surjective fun k=>f (g k) :=
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj,by rw[qea]; exact le_antisymm hn' hn⟩).2
  have h1:(1:A) = ∑ j,φ.symm (Pi.single j 1):=by
    refine φ.injective ?_
    rw[← map_sum,map_one,φ.apply_symm_apply]
    exact (Finset.univ_sum_single (1 : ∀ i,Matrix (Fin (d i)) (Fin (d i)) (D i))).symm
  rw[h1]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨k,hk⟩:=hsurj j
  have hj:φ (y (g k)) j≠ 0:=by
    rw[← hk]
    exact hf (g k)
  obtain ⟨a,b,hab⟩ : ∃ a b,φ (y (g k)) j a b≠ 0:=by
    by_contra! hc
    exact hj (Matrix.ext hc)
  have h2:φ.symm (Pi.single j 1) = ∑ p,φ.symm (Pi.single j (Matrix.single p a 1))* y (g k) *
      φ.symm (Pi.single j (Matrix.single b p (φ (y (g k)) j a b)⁻¹)):=by
    refine φ.injective ?_
    rw[map_sum,φ.apply_symm_apply, ← qcd hab,qcm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw[map_mul,map_mul,φ.apply_symm_apply,φ.apply_symm_apply,qcl]
  rw[h2]
  exact Submodule.sum_mem _ fun p _=>qev ⟨g k,_,_,rfl⟩
end P5e
end P6_P5e
noncomputable section P6_P5b
section P5b
open Equiv Finset
noncomputable def yT (L:Type v) [Field L] {d:ℕ} {μ:YoungDiagram} (e:Fin d ≃ μ.cells) :
 MonoidAlgebra L (Equiv.Perm (Fin d)):=qb L (fun x=>(e x).1.1) (fun x=>(e x).1.2)
section Gen
variable {X:Type*} [Fintype X] [DecidableEq X] {K:Type*} [Field K]
lemma qaf {r:X→ ℕ} {p:Perm X} (hp:p∈ qe r) :
 qc K r* MonoidAlgebra.single p (1:K)=qc K r:=by
  unfold qc
  rw[sum_mul]
  refine sum_equiv (Equiv.mulRight p) (fun s=>⟨fun h=>qr h hp,fun h => ?_⟩)
    fun s _ => ?_
  · have h1:s* p* p⁻¹∈ qe r:=qr h (qC hp)
    rwa[mul_inv_cancel_right] at h1
  · show _=MonoidAlgebra.single (s* p) (1:K)
    rw[qd0,_root_.one_mul]
lemma qag {c:X→ ℕ} {q:Perm X} (hq:q∈ qe c) :
 MonoidAlgebra.single q (1:K)* qd K c
 = (((Perm.sign q:ℤˣ):ℤ):K)• qd K c:=by
  unfold qd
  rw[mul_sum,smul_sum]
  refine sum_equiv (Equiv.mulLeft q) (fun s=>⟨fun h=>qr hq h,fun h => ?_⟩)
    fun s _ => ?_
  · have h1:q⁻¹* (q* s)∈ qe c:=qr (qC hq) h
    rwa[inv_mul_cancel_left] at h1
  · show _=(((Perm.sign q:ℤˣ):ℤ):K) •
      MonoidAlgebra.single (q* s) (((Perm.sign (q* s):ℤˣ):ℤ):K)
    rw[qd0,_root_.one_mul,qek,
      smul_eq_mul,qb2, ← _root_.mul_assoc,qbk,_root_.one_mul]
lemma qar {x y:X} (h:x≠ y) :
 (((Perm.sign (swap x y):ℤˣ):ℤ):K) = -1:=by
  rw[Perm.sign_swap h,Units.val_neg,qes,Int.cast_neg,Int.cast_one]
variable [CharZero K]
lemma qz {M:Type*} [AddCommGroup M] [Module K M] {z:M}
 (h:z = -z):z=0:=by
  have h2:z+ z=0:=by
    calc z+ z=z+ -z:=by rw[← h]
    _=0:=add_neg_cancel z
  have h3:(2:K)≠ 0:=by norm_num
  calc z=((2:K)⁻¹+ (2:K)⁻¹)• z:=by
        rw[← two_mul,mul_inv_cancel₀ h3,one_smul]
  _=(2:K)⁻¹• (z+ z):=by rw[add_smul,smul_add]
  _=0:=by rw[h2,smul_zero]
lemma qQ {r c:X→ ℕ} (g:Perm X) {x y:X} (hne:x≠ y)
 (hr:r x=r y) (hc:c (g⁻¹ x)=c (g⁻¹ y)) :
 qc K r* MonoidAlgebra.single g (1:K)* qd K c=0:=by
  have hne':g⁻¹ x≠ g⁻¹ y:=fun h=>hne (g⁻¹.injective h)
  have h1:qc K r* MonoidAlgebra.single g (1:K)* qd K c
      = qc K r* (MonoidAlgebra.single (swap x y) (1:K)* MonoidAlgebra.single g 1)
        * qd K c:=by
    rw[← _root_.mul_assoc (qc K r),qaf (ql hr)]
  have h2:MonoidAlgebra.single (swap x y) (1:K)* MonoidAlgebra.single g 1
      = MonoidAlgebra.single g 1* MonoidAlgebra.single (swap (g⁻¹ x) (g⁻¹ y)) (1:K):=by
    rw[qd0,qd0,swap_mul_eq_mul_swap]
  have h3:qc K r* (MonoidAlgebra.single g (1:K) *
      MonoidAlgebra.single (swap (g⁻¹ x) (g⁻¹ y)) (1:K))* qd K c
      = -(qc K r* MonoidAlgebra.single g (1:K)* qd K c):=by
    rw[← _root_.mul_assoc (qc K r),
      _root_.mul_assoc _ (MonoidAlgebra.single (swap (g⁻¹ x) (g⁻¹ y)) (1:K)),
      qag (ql hc),mul_smul_comm,qar hne',neg_one_smul]
  refine qz (K:=K) ?_
  rw[← h3, ← h2, ← h1]
lemma qR {r c:X→ ℕ} (g:Perm X) {u v:X} (hne:u≠ v)
 (hc:c u=c v) (hr:r (g⁻¹ u)=r (g⁻¹ v)) :
 qd K c* MonoidAlgebra.single g (1:K)* qc K r=0:=by
  have h1:qd K c* (MonoidAlgebra.single (swap u v) (1:K)* MonoidAlgebra.single g 1)
      * qc K r = -(qd K c* MonoidAlgebra.single g (1:K)* qc K r):=by
    rw[← _root_.mul_assoc (qd K c),qL (ql hc),qar hne,
      neg_one_smul,_root_.neg_mul,_root_.neg_mul]
  have h2:MonoidAlgebra.single (swap u v) (1:K)* MonoidAlgebra.single g 1
      = MonoidAlgebra.single g 1* MonoidAlgebra.single (swap (g⁻¹ u) (g⁻¹ v)) (1:K):=by
    rw[qd0,qd0,swap_mul_eq_mul_swap]
  have h3:qd K c* (MonoidAlgebra.single g (1:K) *
      MonoidAlgebra.single (swap (g⁻¹ u) (g⁻¹ v)) (1:K))* qc K r
      = qd K c* MonoidAlgebra.single g (1:K)* qc K r:=by
    rw[← _root_.mul_assoc (qd K c),
      _root_.mul_assoc _ (MonoidAlgebra.single (swap (g⁻¹ u) (g⁻¹ v)) (1:K)),
      qK (ql hr)]
  refine qz (K:=K) ?_
  rw[← h1,h2,h3]
lemma qN (g:Perm X) (a:K) :
 MonoidAlgebra.single g a=a• MonoidAlgebra.single g (1:K):=by
  rw[qek,smul_eq_mul,_root_.mul_one]
lemma qah {r c:X→ ℕ}
 (h : ∀ g:Perm X, ∃ x y,x≠ y∧ r x=r y∧ c (g⁻¹ x)=c (g⁻¹ y))
 (z:MonoidAlgebra K (Perm X)):qc K r* z* qd K c=0:=by
  induction z using MonoidAlgebra.induction_linear with
  | zero=>rw[mul_zero,zero_mul]
  | add x y hx hy=>rw[_root_.mul_add,_root_.add_mul,hx,hy,add_zero]
  | single g a =>
    obtain ⟨x,y,hne,hr,hc⟩:=h g
    rw[qN,mul_smul_comm,smul_mul_assoc,
      qQ g hne hr hc,smul_zero]
lemma qai {r c:X→ ℕ}
 (h : ∀ g:Perm X, ∃ u v,u≠ v∧ c u=c v∧ r (g⁻¹ u)=r (g⁻¹ v))
 (z:MonoidAlgebra K (Perm X)):qd K c* z* qc K r=0:=by
  induction z using MonoidAlgebra.induction_linear with
  | zero=>rw[mul_zero,zero_mul]
  | add x y hx hy=>rw[_root_.mul_add,_root_.add_mul,hx,hy,add_zero]
  | single g a =>
    obtain ⟨u,v,hne,hc,hr⟩:=h g
    rw[qN,mul_smul_comm,smul_mul_assoc,
      qR g hne hc hr,smul_zero]
end Gen
section Young
variable {d:ℕ}
lemma qdh {μ:YoungDiagram} (e:Fin d ≃ μ.cells) :
 ∀ x y,(e x).1.1=(e y).1.1→ (e x).1.2=(e y).1.2→ x=y :=
  fun x y h1 h2=>e.injective (qF μ _ _ h1 h2)
lemma qdi {μ:YoungDiagram} (e:Fin d ≃ μ.cells) :
 ∀ x j,j < (e x).1.2→ ∃ y,(e y).1.1=(e x).1.1∧ (e y).1.2=j:=by
  intro x j hj
  obtain ⟨y,h1,h2⟩:=qX μ (e x) j hj
  refine ⟨e.symm y, ?_, ?_⟩
  · rw[e.apply_symm_apply]
    exact h1
  · rw[e.apply_symm_apply]
    exact h2
def qv {μ:YoungDiagram} (e:Fin d ≃ μ.cells) (k:ℕ):ℕ :=
  (univ.filter fun x=>(e x).1.2 < k).card
lemma qby {μ:YoungDiagram} (e:Fin d ≃ μ.cells) (k:ℕ) :
 (univ.filter fun x=>(e x).1.2=k).card=μ.colLen k:=by
  rw[YoungDiagram.colLen_eq_card]
  refine card_bij (fun x _=>(e x).1) ?_ ?_ ?_
  · intro x hx
    rw[mem_filter] at hx
    unfold YoungDiagram.col
    exact mem_filter.2 ⟨(e x).2,hx.2⟩
  · intro x _ y _ h
    exact e.injective (Subtype.ext h)
  · intro p hp
    unfold YoungDiagram.col at hp
    rw[mem_filter] at hp
    refine ⟨e.symm ⟨p,hp.1⟩,mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw[e.apply_symm_apply]
      exact hp.2
    · rw[e.apply_symm_apply]
lemma qas {μ:YoungDiagram} (e:Fin d ≃ μ.cells) (k:ℕ) :
 qv e (k+ 1)=qv e k+ μ.colLen k:=by
  unfold qv
  rw[← qby e k, ← card_union_of_disjoint]
  · congr 1
    ext x
    simp only[mem_filter,mem_univ,true_and,mem_union]
    omega
  · rw[disjoint_filter]
    intro x _ h1 h2
    omega
lemma qbz {μ μ':YoungDiagram} (e:Fin d ≃ μ.cells) (e':Fin d ≃ μ'.cells)
 (h : ∀ k,qv e k=qv e' k):μ=μ':=by
  have hc : ∀ k,μ.colLen k=μ'.colLen k:=by
    intro k
    have h1:=qas e k
    have h2:=qas e' k
    rw[h (k+ 1),h k] at h1
    omega
  refine YoungDiagram.ext (Finset.ext fun p => ?_)
  obtain ⟨i,j⟩:=p
  rw[qd3,qd3,qd2,
    qd2,hc j]
lemma qcn {μ μ':YoungDiagram} (e:Fin d ≃ μ.cells) (e':Fin d ≃ μ'.cells)
 (g:Perm (Fin d))
 (hinj : ∀ x y,(e x).1.1=(e y).1.1→ (e' (g⁻¹ x)).1.2=(e' (g⁻¹ y)).1.2→ x=y)
 (k:ℕ):qv e' k≤ qv e k:=by
  unfold qv
  calc (univ.filter fun x=>(e' x).1.2 < k).card
      = (univ.filter fun x=>(e' (g⁻¹ x)).1.2 < k).card :=
        (qao (fun x=>(e' x).1.2) g k).symm
    _ = ∑ i∈ univ.image (fun x=>(e x).1.1),
        (qn (fun x=>(e x).1.1) (fun x=>(e' (g⁻¹ x)).1.2) i k).card :=
        (qU (fun x=>(e x).1.1) (fun x=>(e' (g⁻¹ x)).1.2) k).symm
    _≤ ∑ i∈ univ.image (fun x=>(e x).1.1),
        (qn (fun x=>(e x).1.1) (fun x=>(e x).1.2) i k).card :=
        sum_le_sum fun i _=>qal (qdi e) hinj i k
    _=(univ.filter fun x=>(e x).1.2 < k).card :=
        qU (fun x=>(e x).1.1) (fun x=>(e x).1.2) k
lemma qat {μ μ':YoungDiagram} (e:Fin d ≃ μ.cells) (e':Fin d ≃ μ'.cells) :
 (∀ g:Perm (Fin d), ∃ x y,x≠ y∧ (e x).1.1=(e y).1.1 ∧
 (e' (g⁻¹ x)).1.2=(e' (g⁻¹ y)).1.2) ∨ ∀ k,qv e' k≤ qv e k:=by
  by_cases h : ∀ g:Perm (Fin d), ∃ x y,x≠ y∧ (e x).1.1=(e y).1.1 ∧
      (e' (g⁻¹ x)).1.2=(e' (g⁻¹ y)).1.2
  · exact Or.inl h
  · right
    obtain ⟨g,hg⟩:=not_forall.1 h
    refine qcn e e' g fun x y h1 h2 => ?_
    by_contra hne
    exact hg ⟨x,y,hne,h1,h2⟩
variable {K:Type*} [Field K] [CharZero K]
lemma qau {μ μ':YoungDiagram} (e:Fin d ≃ μ.cells) (e':Fin d ≃ μ'.cells)
 (h : ∀ g:Perm (Fin d), ∃ x y,x≠ y∧ (e x).1.1=(e y).1.1 ∧
 (e' (g⁻¹ x)).1.2=(e' (g⁻¹ y)).1.2) (z:MonoidAlgebra K (Perm (Fin d))) :
 yT K e* z* yT K e'=0∧ yT K e'* z* yT K e=0:=by
  have h1 : ∀ w:MonoidAlgebra K (Perm (Fin d)),
      qc K (fun x=>(e x).1.1)* w* qd K (fun x=>(e' x).1.2)=0 :=
    qah (r:=fun x=>(e x).1.1) (c:=fun x=>(e' x).1.2) h
  have h2 : ∀ w:MonoidAlgebra K (Perm (Fin d)),
      qd K (fun x=>(e' x).1.2)* w* qc K (fun x=>(e x).1.1)=0:=by
    refine qai (r:=fun x=>(e x).1.1) (c:=fun x=>(e' x).1.2) fun g => ?_
    obtain ⟨x,y,hne,hr,hc⟩:=h g⁻¹
    refine ⟨g x,g y,fun hh=>hne (g.injective hh), ?_, ?_⟩
    · rw[inv_inv] at hc
      exact hc
    · show (e (g⁻¹ (g x))).1.1=(e (g⁻¹ (g y))).1.1
      rw[qB,qB]
      exact hr
  constructor
  · have h3:yT K e* z* yT K e'=qc K (fun x=>(e x).1.1) *
        (qd K (fun x=>(e x).1.2)* z* qc K (fun x=>(e' x).1.1)) *
        qd K (fun x=>(e' x).1.2):=by
      unfold yT qb
      simp only[_root_.mul_assoc]
    rw[h3,h1]
  · have h3:yT K e'* z* yT K e=qc K (fun x=>(e' x).1.1) *
        (qd K (fun x=>(e' x).1.2)* z* qc K (fun x=>(e x).1.1)) *
        qd K (fun x=>(e x).1.2):=by
      unfold yT qb
      simp only[_root_.mul_assoc]
    rw[h3,h2,mul_zero,zero_mul]
lemma qdj {μ μ':YoungDiagram} (e:Fin d ≃ μ.cells) (e':Fin d ≃ μ'.cells)
 (hne:μ≠ μ') (z:MonoidAlgebra K (Perm (Fin d))):yT K e* z* yT K e'=0:=by
  rcases qat e e' with h | h
  · exact (qau e e' h z).1
  · rcases qat e' e with h' | h'
    · exact (qau e' e h' z).2
    · exact absurd (qbz e e' fun k=>le_antisymm (h' k) (h k)) hne
lemma qcf {μ:YoungDiagram} (e:Fin d ≃ μ.cells):yT K e≠ 0:=by
  intro h
  have h1:(yT K e).coeff 1=1:=qbl (qdh e)
  rw[h] at h1
  have h2:(0:MonoidAlgebra K (Perm (Fin d))).coeff 1=0:=rfl
  exact one_ne_zero (h1.symm.trans h2)
end Young
variable {L:Type v} [Field L]
lemma qdq [CharZero L] (d:ℕ):(1:MonoidAlgebra L (Equiv.Perm (Fin d))) ∈
 Submodule.span L {s | ∃ (μ:YoungDiagram) (e:Fin d ≃ μ.cells)
 (a b:MonoidAlgebra L (Equiv.Perm (Fin d))),s=a* yT L e* b}:=by
  haveI:NeZero (Nat.card (Equiv.Perm (Fin d)):L) :=
    ⟨by rw[Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.2 Fintype.card_pos.ne'⟩
  obtain ⟨κ,_,g,Ψ,hg,hΨ⟩:=qbo (L:=L) d
  let E : ∀ μ:{μ:YoungDiagram // μ.cells.card=d},Fin d ≃ μ.1.cells:=fun μ =>
    (Fintype.equivFinOfCardEq (by rw[Fintype.card_coe]; exact μ.2)).symm
  have h0 : ∀ μ,yT L (E μ)≠ 0:=fun μ=>qcf (E μ)
  have h2 : ∀ μ μ',μ≠ μ'→ ∀ z,yT L (E μ)* z* yT L (E μ')=0 :=
    fun μ μ' h z=>qdj (E μ) (E μ') (fun h'=>h (Subtype.ext h')) z
  have key:=qbf (L:=L) (A:=MonoidAlgebra L (Equiv.Perm (Fin d)))
    (fun μ=>yT L (E μ)) h0 h2 g hg Ψ hΨ
  refine Submodule.span_mono ?_ key
  rintro s ⟨μ,a,b,rfl⟩
  exact ⟨μ.1,E μ,a,b,rfl⟩
end P5b
end P6_P5b
noncomputable section P6_P5c
noncomputable section P5c
variable {n:ℕ} {L:Type v} [Field L]
lemma qbp (μ:YoungDiagram):youngSymmetrizer μ n L =
 qk μ.cells n L (qb L (fun x=>x.1.1) fun x=>x.1.2):=by
  rw[qD,map_sum]
  simp only[qe]
  rw[Finset.sum_filter]
  unfold youngSymmetrizer
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ a,(p a).1.1=a.1.1
  · rw[if_pos hp,map_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : ∀ a,(q a).1.2=a.1.2
    · rw[if_pos ⟨hp,hq⟩,if_pos hq,qo]
    · rw[if_neg fun h=>hq h.2,if_neg hq]
  · rw[if_neg hp]
    exact Finset.sum_eq_zero fun q _=>if_neg fun h=>hp h.1
def qY {ι κ:Type} (n:ℕ) (L:Type v) [Field L] (e:ι ≃ κ) :
 ((ι→ Fin n)→ L) ≃ₗ[L] ((κ→ Fin n)→ L) :=
  LinearEquiv.funCongrLeft L L (Equiv.arrowCongr e.symm (Equiv.refl (Fin n)))
lemma qZ {ι κ:Type} (e:ι ≃ κ) (t:(ι→ Fin n)→ L) (i:κ→ Fin n) :
 qY n L e t i=t (i∘ e):=rfl
lemma qbg {ι κ:Type} (e:ι ≃ κ) (σ:Equiv.Perm ι) (t:(ι→ Fin n)→ L) :
 qY n L e (permAct n L σ t)=permAct n L (e.permCongr σ) (qY n L e t):=by
  funext i
  rw[qZ,qw,qw,qZ]
  refine congrArg t (funext fun a => ?_)
  show i (e (σ a))=i (e (σ (e.symm (e a))))
  rw[e.symm_apply_apply]
lemma qcg {ι κ:Type} (e:ι ≃ κ) (a:MonoidAlgebra L (Equiv.Perm ι))
 (t:(ι→ Fin n)→ L):qY n L e (qk ι n L a t) =
 qk κ n L (MonoidAlgebra.mapDomain e.permCongr a) (qY n L e t):=by
  induction a using MonoidAlgebra.induction_linear with
  | zero=>simp only[MonoidAlgebra.mapDomain_zero,map_zero,qey]
  | add x y hx hy =>
    simp only[MonoidAlgebra.mapDomain_add,map_add,LinearMap.add_apply,hx,hy]
  | single σ r =>
    rw[MonoidAlgebra.mapDomain_single,qo,qo,qd8,
      qd8,map_smul,qbg]
lemma qa0 {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
 (e:ι ≃ κ) (g:Matrix (Fin n) (Fin n) L) (t:(ι→ Fin n)→ L) :
 qY n L e (tensorAct ι g t)=tensorAct κ g (qY n L e t):=by
  funext i
  rw[qZ,qh,qh]
  refine (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin n))) _ _ fun j => ?_).symm
  show (∏ b,g (i b) (j b))* t (j∘ e)=(∏ a,g (i (e a)) (j (e a)))* t (j∘ e)
  rw[Equiv.prod_comp e fun b=>g (i b) (j b)]
lemma qcy {L:Type v} [Field L] {n d:ℕ} {μ:YoungDiagram} (e:Fin d ≃ μ.cells) :
 ∃ R:((Fin d→ Fin n)→ L) ≃ₗ[L] ((μ.cells→ Fin n)→ L),
 (∀ t,R (qk (Fin d) n L (qb L (fun x=>(e x).1.1) fun x=>(e x).1.2) t) =
 youngSymmetrizer μ n L (R t)) ∧
 ∀ (g:Matrix (Fin n) (Fin n) L) (t:(Fin d→ Fin n)→ L),
 R (tensorAct (Fin d) g t)=tensorAct μ.cells g (R t):=by
  refine ⟨qY n L e,fun t => ?_,fun g t=>qa0 e g t⟩
  have h:MonoidAlgebra.mapDomain e.permCongr
      (qb L (fun x=>(e x).1.1) fun x=>(e x).1.2) =
      qb L (fun x:μ.cells=>x.1.1) fun x=>x.1.2 :=
    qa9 e (fun x:μ.cells=>x.1.1) fun x=>x.1.2
  rw[qcg,h,qbp]
end P5c
end P6_P5c
noncomputable section P6_P2
noncomputable section P2
open MvPolynomial
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L] {n m d:ℕ}
def mon (a b:Fin d→ Fin n):Fin n× Fin n →₀ ℕ := ∑ i,Finsupp.single (a i,b i) 1
lemma qdr (a b:Fin d→ Fin n) :
 ∏ i,(X (a i,b i):MvPolynomial (Fin n× Fin n) L)=monomial (mon a b) 1 :=
  (monomial_sum_one Finset.univ fun i=>Finsupp.single (a i,b i) 1).symm
def qaj (S:(Fin d→ Fin n)→ (Fin d→ Fin n)→ L):MvPolynomial (Fin n× Fin n) L :=
  ∑ a, ∑ b,C (S a b)* ∏ i,X (a i,b i)
lemma qa1 (S:(Fin d→ Fin n)→ (Fin d→ Fin n)→ L) (s:Fin n× Fin n →₀ ℕ) :
 coeff s (qaj S) = ∑ a, ∑ b,if mon a b=s then S a b else 0:=by
  unfold qaj
  rw[coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw[coeff_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw[qdr,coeff_C_mul,coeff_monomial,mul_ite,mul_one,mul_zero]
def cnt (L:Type v) [Field L] (d:ℕ) (s:Fin n× Fin n →₀ ℕ):L :=
  ∑ a:Fin d→ Fin n, ∑ b:Fin d→ Fin n,if mon a b=s then 1 else 0
lemma qco [CharZero L] (a b:Fin d→ Fin n):cnt L d (mon a b)≠ 0:=by
  have h:cnt L d (mon a b)=((∑ a':Fin d→ Fin n, ∑ b':Fin d→ Fin n,
      if mon a' b'=mon a b then 1 else 0:ℕ):L):=by
    unfold cnt
    push_cast
    rfl
  rw[h]
  refine Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 ?_)
  refine Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨a,qd1 a, ?_⟩
  refine Finset.sum_pos' (fun _ _=>Nat.zero_le _) ⟨b,qd1 b, ?_⟩
  rw[if_pos rfl]
  exact Nat.one_pos
def sym (q:MvPolynomial (Fin n× Fin n) L) (a b:Fin d→ Fin n):L :=
  (cnt L d (mon a b))⁻¹* coeff (mon a b) q
lemma qcz (d:ℕ) : ∀ s:Fin n× Fin n →₀ ℕ,s.degree=d →
 ∃ c:Fin d→ Fin n× Fin n, ∑ i,Finsupp.single (c i) 1=s:=by
  induction d with
  | zero =>
    intro s hs
    exact ⟨Fin.elim0,by rw[Finset.univ_eq_empty,Finset.sum_empty,
      (Finsupp.degree_eq_zero_iff s).1 hs]⟩
  | succ d ih =>
    intro s hs
    have hne:s≠ 0:=by
      rintro rfl
      rw[map_zero] at hs
      omega
    obtain ⟨x,hx⟩:=Finsupp.ne_iff.1 hne
    have hle:Finsupp.single x 1≤ s:=by
      rw[Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 hx
    have h1:Finsupp.single x 1+ (s- Finsupp.single x 1)=s:=add_tsub_cancel_of_le hle
    have h2:(s- Finsupp.single x 1).degree=d:=by
      have h:=congrArg Finsupp.degree h1
      rw[map_add,Finsupp.degree_single,hs] at h
      omega
    obtain ⟨c,hc⟩:=ih _ h2
    refine ⟨Fin.cons x c, ?_⟩
    rw[Fin.sum_univ_succ]
    simp only[Fin.cons_zero,Fin.cons_succ]
    rw[hc,h1]
lemma qbq [CharZero L] {q:MvPolynomial (Fin n× Fin n) L} (hq:q.IsHomogeneous d) :
 qaj (sym (d:=d) q)=q:=by
  ext s
  rw[qa1]
  have h : ∀ a b:Fin d→ Fin n,(if mon a b=s then sym q a b else 0) =
      (if mon a b=s then 1 else 0)* ((cnt L d s)⁻¹* coeff s q):=by
    intro a b
    by_cases hs:mon a b=s
    · rw[if_pos hs,if_pos hs,one_mul,sym,hs]
    · rw[if_neg hs,if_neg hs,zero_mul]
  simp only[h, ← qen]
  change cnt L d s* ((cnt L d s)⁻¹* coeff s q)=_
  by_cases hd:s.degree=d
  · obtain ⟨c,hc⟩:=qcz d s hd
    have hs:mon (fun i=>(c i).1) (fun i=>(c i).2)=s:=hc
    rw[mul_inv_cancel_left₀ (hs ▸ qco _ _)]
  · rw[hq.coeff_eq_zero hd,mul_zero,mul_zero]
lemma qc0 [CharZero L] {S:(Fin d→ Fin n)→ (Fin d→ Fin n)→ L}
 (hS : ∀ (σ:Equiv.Perm (Fin d)) a b,S (a∘ σ) (b∘ σ)=S a b):sym (qaj S)=S:=by
  funext a b
  unfold sym
  rw[qa1]
  have h : ∀ a' b':Fin d→ Fin n,(if mon a' b'=mon a b then S a' b' else 0) =
      (if mon a' b'=mon a b then 1 else 0)* S a b:=by
    intro a' b'
    by_cases hs:mon a' b'=mon a b
    · obtain ⟨σ,h1,h2⟩:=qbi a b a' b' hs.symm
      rw[if_pos hs,if_pos hs,one_mul,h1,h2,hS]
    · rw[if_neg hs,if_neg hs,zero_mul]
  simp only[h, ← qen]
  change (cnt L d (mon a b))⁻¹* (cnt L d (mon a b)* S a b)=_
  rw[inv_mul_cancel_left₀ (qco a b)]
lemma qc1 (σ:Equiv.Perm (Fin d)) (a b:Fin d→ Fin n) :
 mon (a∘ σ) (b∘ σ)=mon a b :=
  Equiv.sum_comp σ fun i=>Finsupp.single (a i,b i) 1
lemma qc2 (q:MvPolynomial (Fin n× Fin n) L) (σ:Equiv.Perm (Fin d))
 (a b:Fin d→ Fin n):sym q (a∘ σ) (b∘ σ)=sym q a b:=by
  unfold sym
  rw[qc1]
lemma qc3 (h:SpecialLinearGroup (Fin n) K) (S:(Fin d→ Fin n)→ (Fin d→ Fin n)→ L) :
 qa h (qaj S)=qaj fun a=>tensorAct (Fin d) (toL L h) (S a):=by
  unfold qaj
  rw[map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b:Fin d→ Fin n,qa h (C (S a b)* ∏ i,X (a i,b i)) =
      ∑ l:Fin d→ Fin n,C ((∏ i,toL L h (l i) (b i))* S a b) *
        ∏ i,(X (a i,l i):MvPolynomial (Fin n× Fin n) L):=by
    intro b
    have h2 : ∀ i,qa h (X (a i,b i)) =
        ∑ l,(X (a i,l):MvPolynomial (Fin n× Fin n) L)* C (toL L h l (b i)):=fun i =>
      aeval_X _ _
    have h3:qa h (C (S a b))=C (S a b):=aeval_C _ _
    rw[map_mul,map_prod,h3]
    simp only[h2]
    rw[Fintype.prod_sum,qeh]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw[qeo,C_mul,map_prod]
    ring
  rw[map_sum,Finset.sum_congr rfl fun b _=>h1 b,Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  show _=C (tensorAct (Fin d) (toL L h) (S a) l)* _
  rw[qh,map_sum,qen]
lemma qdk [CharZero L] {q:MvPolynomial (Fin n× Fin n) L} (hq:q.IsHomogeneous d)
 (h:SpecialLinearGroup (Fin n) K) (a:Fin d→ Fin n) :
 sym (qa h q) a=tensorAct (Fin d) (toL L h) (sym q a):=by
  have h1:qa h q=qaj fun a=>tensorAct (Fin d) (toL L h) (sym q a):=by
    rw[← qc3,qbq hq]
  rw[h1,qc0]
  intro σ a b
  have h2:permAct n L σ (sym q (a∘ σ))=sym q a:=funext fun b=>qc2 q σ a b
  change permAct n L σ (tensorAct (Fin d) (toL L h) (sym q (a∘ σ))) b=_
  rw[← qJ,h2]
lemma qdl (h:SpecialLinearGroup (Fin n) K) {e:ℕ} {q:MvPolynomial (Fin n× Fin n) L}
 (hq:q.IsHomogeneous e):(qa h q).IsHomogeneous e:=by
  have h1:=hq.aeval (fun x:Fin n× Fin n => ∑ l,X (x.1,l)* C (toL L h l x.2))
    (n:=1) fun x=>IsHomogeneous.sum _ _ _ fun l _ =>
      (isHomogeneous_X L (x.1,l)).mul (isHomogeneous_C _ (toL L h l x.2))
  rw[one_mul] at h1
  exact h1
lemma qds (h:SpecialLinearGroup (Fin n) K) (d:ℕ) (q:MvPolynomial (Fin n× Fin n) L) :
 qa h (homogeneousComponent d q)=homogeneousComponent d (qa h q):=by
  induction q using MvPolynomial.induction_on' with
  | monomial s r =>
    have h1:(monomial s r:MvPolynomial (Fin n× Fin n) L).IsHomogeneous s.degree :=
      isHomogeneous_monomial r rfl
    rw[homogeneousComponent_of_mem h1,homogeneousComponent_of_mem (qdl h h1)]
    split_ifs
    · rfl
    · exact map_zero _
  | add p q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
lemma emb [CharZero L] {F:Matrix (Fin m) (Fin m) (MvPolynomial (Fin n× Fin n) L)}
 {A:SpecialLinearGroup (Fin n) K→ Matrix (Fin m) (Fin m) L} (hF:F≠ 0)
 (hrel : ∀ h,F.map (qa h)=F* (A h).map C) :
 ∃ (d:ℕ) (Φ:(Fin m→ L) →ₗ[L] ((Fin d→ Fin n)→ L)),Φ≠ 0 ∧
 ∀ h v,Φ ((A h).mulVec v)=tensorAct (Fin d) (toL L h) (Φ v):=by
  obtain ⟨i,j,hij⟩ : ∃ i j,F i j≠ 0:=by
    by_contra hcon
    push Not at hcon
    exact hF (Matrix.ext hcon)
  obtain ⟨d,hd⟩ : ∃ d,homogeneousComponent d (F i j)≠ 0:=by
    by_contra hcon
    push Not at hcon
    refine hij ?_
    rw[← sum_homogeneousComponent (F i j)]
    exact Finset.sum_eq_zero fun d _=>hcon d
  let q:(Fin m→ L) →ₗ[L] MvPolynomial (Fin n× Fin n) L :=
    ∑ k,(LinearMap.proj k).smulRight (homogeneousComponent d (F i k))
  have hq : ∀ v,q v = ∑ k,v k• homogeneousComponent d (F i k):=fun v=>by
    simp only[q,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
  have hhom : ∀ v,(q v).IsHomogeneous d:=fun v=>by
    rw[hq]
    refine (homogeneousSubmodule (Fin n× Fin n) L d).sum_mem fun k _ => ?_
    exact Submodule.smul_mem _ _ (homogeneousComponent_mem d (F i k))
  have hsub : ∀ h k,qa h (homogeneousComponent d (F i k)) =
      ∑ l,A h l k• homogeneousComponent d (F i l):=by
    intro h k
    have h1:qa h (F i k) = ∑ l,A h l k• F i l:=by
      have h2:=congrFun (congrFun (hrel h) i) k
      rw[qet,qd4] at h2
      rw[h2]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw[qet,mul_comm,smul_eq_C_mul]
    rw[qds,h1,map_sum]
    exact Finset.sum_congr rfl fun l _=>map_smul _ _ _
  have hqrel : ∀ h v,q ((A h).mulVec v)=qa h (q v):=by
    intro h v
    rw[hq,hq,map_sum]
    simp only[map_smul,hsub,Finset.smul_sum,smul_smul]
    rw[Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw[← Finset.sum_smul]
    congr 1
    show ∑ k,A h l k* v k = ∑ k,v k* A h l k
    exact Finset.sum_congr rfl fun k _=>mul_comm (_:L) _
  let Φ:(Fin d→ Fin n)→ (Fin m→ L) →ₗ[L] ((Fin d→ Fin n)→ L):=fun a =>
    LinearMap.pi fun b=>(cnt L d (mon a b))⁻¹• (lcoeff L (mon a b) ∘ₗ q)
  have hΦ : ∀ a v,Φ a v=sym (q v) a:=fun a v=>rfl
  have hne : ∃ a,Φ a≠ 0:=by
    by_contra hcon
    push Not at hcon
    have h1:q (Pi.single j 1)=0:=by
      rw[← qbq (hhom (Pi.single j 1))]
      unfold qaj
      refine Finset.sum_eq_zero fun a _=>Finset.sum_eq_zero fun b _ => ?_
      rw[← hΦ,hcon a,qey,Pi.zero_apply,C_0,zero_mul]
    refine hd ?_
    rw[← h1,hq,Finset.sum_eq_single j]
    · rw[Pi.single_eq_same,one_smul]
    · intro k _ hk
      rw[Pi.single_eq_of_ne hk,zero_smul]
    · exact fun h=>absurd (qd1 j) h
  obtain ⟨a,ha⟩:=hne
  refine ⟨d,Φ a,ha,fun h v => ?_⟩
  rw[hΦ,hΦ,hqrel,qdk (hhom v)]
lemma qdm [CharZero K] [CharZero L] [IsAlgClosed L]
 {ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L} {χ:SpecialLinearGroup (Fin n) K→ L}
 (hχ : ∀ h,χ h≠ 0) (hirr:IsIrreducibleRep ρ)
 {Φ:(Fin m→ L) →ₗ[L] ((Fin d→ Fin n)→ L)} (hΦ:Φ≠ 0)
 (heq : ∀ h v,Φ ((χ h• (ρ h).1).mulVec v)=tensorAct (Fin d) (toL L h) (Φ v)) :
 ∃ μ:YoungDiagram,μ.colLen 0≤ n∧ IsWeylUpTo ρ μ fun g=>(χ g)⁻¹:=by
  obtain ⟨μ,e,b,hb⟩ : ∃ (μ:YoungDiagram) (e:Fin d ≃ μ.cells)
      (b:MonoidAlgebra L (Equiv.Perm (Fin d))),qk (Fin d) n L (yT L e* b) ∘ₗ Φ≠ 0:=by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ s∈ Submodule.span L {s | ∃ (μ:YoungDiagram) (e:Fin d ≃ μ.cells)
        (a b:MonoidAlgebra L (Equiv.Perm (Fin d))),s=a* yT L e* b},
        qk (Fin d) n L s ∘ₗ Φ=0:=by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨μ,e,a,b,rfl⟩:=hs
        rw[mul_assoc,map_mul,Module.End.mul_eq_comp,LinearMap.comp_assoc,hcon μ e b,
          LinearMap.comp_zero]
      | zero=>rw[map_zero,LinearMap.zero_comp]
      | add x y _ _ hx hy=>rw[map_add,LinearMap.add_comp,hx,hy,add_zero]
      | smul r x _ hx=>rw[map_smul,LinearMap.smul_comp,hx,smul_zero]
    have h2:=h1 1 (qdq d)
    rw[map_one] at h2
    exact hΦ h2
  obtain ⟨R,hR1,hR2⟩:=qcy (L:=L) (n:=n) e
  let Ψ:(Fin m→ L) →ₗ[L] ((Fin d→ Fin n)→ L):=qk (Fin d) n L (yT L e* b) ∘ₗ Φ
  have hΨ : ∀ h v,Ψ ((ρ h).1.mulVec v)=(χ h)⁻¹• tensorAct (Fin d) (toL L h) (Ψ v):=by
    intro h v
    have h1:Ψ ((χ h• (ρ h).1).mulVec v)=tensorAct (Fin d) (toL L h) (Ψ v):=by
      change qk (Fin d) n L (yT L e* b) (Φ _)=_
      rw[heq, ← qaa]
      rfl
    rw[← h1,Matrix.smul_mulVec,map_smul,inv_smul_smul₀ (hχ h)]
  have hinj:Function.Injective Ψ:=by
    rw[← qex]
    refine (hirr.2 (LinearMap.ker Ψ) fun g w hw => ?_).resolve_right fun h => ?_
    · rw[LinearMap.mem_ker] at hw ⊢
      rw[hΨ,hw,map_zero,smul_zero]
    · exact hb (LinearMap.ker_eq_top.1 h)
  have hsub:LinearMap.range Ψ≤ LinearMap.range (qk (Fin d) n L (yT L e)):=by
    rintro _ ⟨v,rfl⟩
    refine ⟨qk (Fin d) n L b (Φ v), ?_⟩
    change _=qk (Fin d) n L (yT L e* b) (Φ v)
    rw[map_mul]
    rfl
  have hinv : ∀ g:SpecialLinearGroup (Fin n) K, ∀ w∈ LinearMap.range Ψ,
      tensorAct (Fin d) (toL L g) w∈ LinearMap.range Ψ:=by
    rintro g _ ⟨v,rfl⟩
    refine ⟨χ g• (ρ g).1.mulVec v, ?_⟩
    rw[map_smul,hΨ,smul_inv_smul₀ (hχ g)]
  have hi : ∀ x y:Fin d,(e x).1.1=(e y).1.1→ (e x).1.2=(e y).1.2→ x=y :=
    fun x y h1 h2=>e.injective (qF μ _ _ h1 h2)
  have hr : ∀ (x:Fin d) (j:ℕ),j < (e x).1.2 →
      ∃ y,(e y).1.1=(e x).1.1∧ (e y).1.2=j:=by
    intro x j hj
    obtain ⟨y,h1,h2⟩:=qX μ (e x) j hj
    exact ⟨e.symm y,by rw[e.apply_symm_apply]; exact h1,by rw[e.apply_symm_apply]; exact h2⟩
  obtain ⟨k,hk,hk2⟩:=qb3 (K:=L) hi hr
  have hrange:LinearMap.range Ψ=LinearMap.range (qk (Fin d) n L (yT L e)) :=
    (qbc (K:=K) (yT L e) k hk hk2 (qbl hi) (qam hi hr) _ hsub
      hinv).resolve_left fun h=>hb (qeg.1 h)
  have hw:LinearMap.range (R.toLinearMap ∘ₗ Ψ)=weylModule μ n L:=by
    rw[LinearMap.range_comp,hrange]
    ext t
    constructor
    · rintro ⟨_,⟨s,rfl⟩,rfl⟩
      exact ⟨R s,(hR1 s).symm⟩
    · rintro ⟨s,rfl⟩
      refine ⟨_,⟨R.symm s,rfl⟩,(hR1 _).trans ?_⟩
      rw[R.apply_symm_apply]
  refine ⟨μ, ?_,R.toLinearMap ∘ₗ Ψ,R.injective.comp hinj,hw,fun g v => ?_⟩
  · by_contra hcon
    rw[qb1 μ (not_le.1 hcon),qeg] at hw
    refine hb (LinearMap.ext fun v=>R.injective ?_)
    rw[qey,map_zero]
    exact LinearMap.congr_fun hw v
  · change R (Ψ _)=_• tensorAct μ.cells (toL L g) (R (Ψ v))
    rw[hΨ,map_smul,hR2]
lemma qbd [CharZero K] [IsAlgClosure K L] {ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L}
 (hp:IsProjectiveRep ρ) (hr:IsRationalMap ρ) (hirr:IsIrreducibleRep ρ) :
 ∃ (μ:YoungDiagram) (χ:SpecialLinearGroup (Fin n) K→ L),
 μ.colLen 0≤ n∧ (∀ g,χ g≠ 0)∧ IsWeylUpTo ρ μ χ:=by
  haveI:CharZero L:=charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI:IsAlgClosed L:=IsAlgClosure.isAlgClosed K
  obtain ⟨F,χ,hF,hχ,hrel⟩:=qda hirr.1 hp hr
  obtain ⟨d,Φ,hΦ,heq⟩:=emb hF hrel
  obtain ⟨μ,hμ,hw⟩:=qdm hχ hirr hΦ heq
  exact ⟨μ,_,hμ,fun g=>inv_ne_zero (hχ g),hw⟩
end P2
end P6_P2
noncomputable section P6_P7
section P7
open Matrix
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L] {n:ℕ}
  {ι:Type} [Fintype ι] [DecidableEq ι]
lemma qdt (U:Submodule L ((ι→ Fin n)→ L)) (h0:U≠ ⊥)
 (hU : ∀ (g:SpecialLinearGroup (Fin n) K), ∀ v∈ U,tensorAct ι (toL L g) v∈ U)
 (hs : ∀ W≤ U,(∀ (g:SpecialLinearGroup (Fin n) K), ∀ w∈ W,
 tensorAct ι (toL L g) w∈ W)→ W = ⊥ ∨ W=U) :
 ∃ (m:ℕ) (ρ:SpecialLinearGroup (Fin n) K →* GL (Fin m) L),IsPolynomialMap ρ ∧
 IsIrreducibleRep ρ∧ ∃ Φ:(Fin m→ L) →ₗ[L] ((ι→ Fin n)→ L),Function.Injective Φ ∧
 LinearMap.range Φ=U ∧
 ∀ g v,Φ ((ρ g).1.mulVec v)=(1:L)• tensorAct ι (toL L g) (Φ v):=by
  classical
  let b:=Module.finBasis L U
  let R:SpecialLinearGroup (Fin n) K→ U →ₗ[L] U:=fun g =>
    (tensorAct ι (toL L g)).restrict (hU g)
  let f:SpecialLinearGroup (Fin n) K →* Matrix (Fin (Module.finrank L U))
      (Fin (Module.finrank L U)) L :=
    { toFun:=fun g=>LinearMap.toMatrixAlgEquiv b (R g)
      map_one':=by
        have h:R 1=1:=LinearMap.ext fun x=>Subtype.ext (by
          change tensorAct ι (toL L 1) x.1=x.1
          rw[qa5,qH]
          rfl)
        rw[h,map_one]
      map_mul':=fun g h=>by
        have h:R (g* h)=R g* R h:=LinearMap.ext fun x=>Subtype.ext (by
          change tensorAct ι (toL L (g* h)) x.1=tensorAct ι (toL L g) (tensorAct ι (toL L h) x.1)
          rw[qa6,qI]
          rfl)
        rw[h,map_mul] }
  let Φ:(Fin (Module.finrank L U)→ L) →ₗ[L] ((ι→ Fin n)→ L) :=
    U.subtype.comp b.equivFun.symm.toLinearMap
  have hi:Function.Injective Φ:=Subtype.val_injective.comp b.equivFun.symm.injective
  have hr:LinearMap.range Φ=U:=by
    rw[LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have he : ∀ g v,Φ ((f g).mulVec v)=tensorAct ι (toL L g) (Φ v):=by
    intro g v
    obtain ⟨x,rfl⟩:=b.equivFun.surjective v
    have h1:(f g).mulVec (b.equivFun x)=b.equivFun (R g x) :=
      LinearMap.toMatrix_mulVec_repr b b (R g) x
    have h2 : ∀ y:U,Φ (b.equivFun y)=y.1:=fun y =>
      congrArg Subtype.val (b.equivFun.symm_apply_apply y)
    rw[h1,h2,h2]
    rfl
  refine ⟨Module.finrank L U,f.toHomUnits, ?_,⟨?_,fun W hW => ?_⟩,Φ,hi,hr,fun g v => ?_⟩
  · choose ψ hψ using fun i=>((LinearMap.proj i).comp b.equivFun.toLinearMap).exists_extend
    refine ⟨Matrix.of fun i j => ∑ x:ι→ Fin n, ∑ k:ι→ Fin n,
      MvPolynomial.C ((b j).1 k* ψ i fun y=>if x=y then 1 else 0) *
        ∏ a,MvPolynomial.X (x a,k a),fun g => ?_⟩
    ext i j
    have h1:(f g) i j=ψ i (tensorAct ι (toL L g) (b j).1) :=
      (LinearMap.toMatrixAlgEquiv_apply b (R g) i j).trans
        (LinearMap.congr_fun (hψ i) (R g (b j))).symm
    change (f g) i j=MvPolynomial.eval _ _
    rw[h1,LinearMap.pi_apply_eq_sum_univ,qec,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw[map_sum,qh,Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw[map_mul,map_prod,qd9,smul_eq_mul]
    simp only[qd6]
    ring
  · have:Nontrivial U:=(Submodule.nontrivial_iff_ne_bot).2 h0
    exact Module.finrank_pos
  · have h1:W.map Φ≤ U:=LinearMap.map_le_range.trans hr.le
    have h2:=hs (W.map Φ) h1 (by
      rintro g _ ⟨w,hw,rfl⟩
      exact ⟨_,hW g w hw,he g w⟩)
    refine h2.imp (fun h => ?_) fun h => ?_
    · exact qem hi (h.trans (Submodule.map_bot Φ).symm)
    · exact qem hi
        (h.trans (hr.symm.trans (LinearMap.range_eq_map Φ)))
  · rw[one_smul]
    exact he g v
lemma qdu [CharZero K] {m:ℕ} (hm:0 < m) (ρ:SpecialLinearGroup (Fin n) K →* GL (Fin m) L)
 {μ:YoungDiagram} {χ:SpecialLinearGroup (Fin n) K→ L} (h:IsWeylUpTo ρ μ χ) :
 IsWeylUpTo ρ μ fun _=>1:=by
  obtain ⟨Φ,hi,hr,he⟩:=h
  let v:Fin m→ L:=fun _=>1
  have hv:v≠ 0:=fun h=>one_ne_zero (congrFun h ⟨0,hm⟩)
  have h1 : ∀ g:SpecialLinearGroup (Fin n) K,tensorAct μ.cells (toL L g) (Φ v)≠ 0:=by
    intro g h0
    have h2:tensorAct μ.cells (toL L (g⁻¹* g)) (Φ v)=0:=by
      rw[qa6,qI,qez,h0,map_zero]
    rw[inv_mul_cancel,qa5,qH,LinearMap.id_apply] at h2
    exact hv (hi (h2.trans (map_zero Φ).symm))
  have h2 : ∀ g h,χ (g* h)=χ g* χ h:=by
    intro g h
    have h3:Φ ((ρ (g* h)).1.mulVec v)=Φ ((ρ g).1.mulVec ((ρ h).1.mulVec v)):=by
      rw[map_mul,Units.val_mul,qei]
    have h4:tensorAct μ.cells (toL L (g* h)) (Φ v) =
        tensorAct μ.cells (toL L g) (tensorAct μ.cells (toL L h) (Φ v)):=by
      rw[qa6,qI,qez]
    rw[he,he,he,map_smul,smul_smul, ← h4] at h3
    exact smul_left_injective L (h1 (g* h)) h3
  have h3:χ 1=1:=by
    have h4:=he 1 v
    rw[map_one,qes,Matrix.one_mulVec] at h4
    refine smul_left_injective L (h1 1) ?_
    change χ 1• _=(1:L)• _
    rw[← h4,one_smul,qa5,qH,LinearMap.id_apply]
  refine ⟨Φ,hi,hr,fun g w => ?_⟩
  rw[he,qb7 χ h3 h2 g]
lemma qdn [CharZero K] [IsAlgClosed L] (μ:YoungDiagram) (h:μ.colLen 0≤ n) :
 ∃ (m:ℕ) (ρ:SpecialLinearGroup (Fin n) K →* GL (Fin m) L),
 IsPolynomialMap ρ∧ IsIrreducibleRep ρ∧ IsWeylUpTo ρ μ fun _=>1:=by
  have:CharZero L:=charZero_of_injective_algebraMap (algebraMap K L).injective
  have hw:weylModule μ n L =
      LinearMap.range (qk μ.cells n L (qb L (fun x=>x.1.1) fun x=>x.1.2)) :=
    congrArg LinearMap.range (qbp μ)
  obtain ⟨k,hk,hc⟩:=qb3 (K:=L) (qF μ) (qX μ)
  refine qdt (weylModule μ n L) (qdz μ h) (fun g v hv => ?_) fun W hW hinv => ?_
  · rw[hw] at hv ⊢
    obtain ⟨t,rfl⟩:=hv
    exact ⟨tensorAct μ.cells (toL L g) t,(qaa _ _ t).symm⟩
  · rw[hw] at hW ⊢
    exact qbc _ k hk hc (qt (qF μ))
      (qam (qF μ) (qX μ)) W hW hinv
end P7
end P6_P7
section
noncomputable section P6_SQ
open Kronecker
variable {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L]
abbrev qm:Fin 2× Fin 2 ≃ Fin 4:=finProdFinEquiv
def qs (ι₂:K →+* L) (g:SpecialLinearGroup (Fin 2) K):Matrix (Fin 4) (Fin 4) L :=
  reindexAlgEquiv L L qm ((algebraMap K L).mapMatrix g.1 ⊗ₖ ι₂.mapMatrix g.1)
lemma qa2 (ι₂:K →+* L) (g:SpecialLinearGroup (Fin 2) K) (a c:Fin 4) :
 qs ι₂ g a c=algebraMap K L (g.1 (qm.symm a).1 (qm.symm c).1) *
 ι₂ (g.1 (qm.symm a).2 (qm.symm c).2):=by
  rw[qs,reindexAlgEquiv_apply]
  rfl
lemma qak (ι₂:K →+* L):qs ι₂ 1=1:=by
  rw[qs,Matrix.SpecialLinearGroup.coe_one,map_one,map_one,one_kronecker_one,map_one]
lemma qaw (ι₂:K →+* L) (g h:SpecialLinearGroup (Fin 2) K) :
 qs ι₂ (g* h)=qs ι₂ g* qs ι₂ h:=by
  rw[qs,qs,qs,Matrix.SpecialLinearGroup.coe_mul,map_mul,map_mul,mul_kronecker_mul,
    map_mul]
def qG (ι₂:K →+* L):SpecialLinearGroup (Fin 2) K →* GL (Fin 4) L where
  toFun g:=⟨qs ι₂ g,qs ι₂ g⁻¹,by rw[← qaw,mul_inv_cancel,qak],
    by rw[← qaw,inv_mul_cancel,qak]⟩
  map_one':=Units.ext (qak ι₂)
  map_mul' g h:=Units.ext (qaw ι₂ g h)
lemma qa3 (ι₂:K →+* L) (g:SpecialLinearGroup (Fin 2) K) :
 (qG ι₂ g).1=qs ι₂ g:=rfl
section Rat
variable [CharZero K]
lemma qcp {r:ℕ} (b:Module.Basis (Fin r) ℚ K) (φ:K →+* L) (y:K) :
 ∑ k,((b.repr y k:ℚ):L)* φ (b k)=φ y:=by
  conv_rhs=>rw[← b.sum_repr y]
  rw[map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw[Rat.smul_def,map_mul,map_ratCast]
def qa4 {r:ℕ} (b:Module.Basis (Fin r) ℚ K) (φ:K →+* L) (e:Fin 2× Fin 2) :
 MvPolynomial ((Fin 2× Fin 2)× Fin r) L :=
  ∑ k,MvPolynomial.X (e,k)* MvPolynomial.C (φ (b k))
lemma qdv (ι₂:K →+* L) [FiniteDimensional ℚ K]:IsRationalOverQ (qG ι₂):=by
  let b:=Module.finBasis ℚ K
  let P:Matrix (Fin 4) (Fin 4) (MvPolynomial ((Fin 2× Fin 2)× Fin (Module.finrank ℚ K)) L) :=
    fun a c=>qa4 b (algebraMap K L) ((qm.symm a).1,(qm.symm c).1) *
      qa4 b ι₂ ((qm.symm a).2,(qm.symm c).2)
  have hP : ∀ g:SpecialLinearGroup (Fin 2) K,
      P.map (MvPolynomial.eval fun e=>((b.repr (g.1 e.1.1 e.1.2) e.2:ℚ):L))=qs ι₂ g:=by
    intro g
    ext a c
    show MvPolynomial.eval _ (qa4 _ _ _* qa4 _ _ _)=_
    rw[map_mul]
    simp only[qa4,map_sum,map_mul,qd6,qd9]
    rw[qcp,qcp,qa2]
  refine ⟨_,b,P,⟨1, ?_⟩,fun g=>⟨1, ?_⟩⟩
  · rw[hP,qak]
    exact one_ne_zero
  · rw[hP,one_smul,qa3]
end Rat
section Irr
def qg (W:Submodule L (Fin 4→ L)):Submodule L (Matrix (Fin 4) (Fin 4) L) where
  carrier:={M | ∀ w∈ W,M *ᵥ w∈ W}
  add_mem' {M N} hM hN w hw:=by
    rw[Matrix.add_mulVec]
    exact W.add_mem (hM w hw) (hN w hw)
  zero_mem' w _:=by
    rw[Matrix.zero_mulVec]
    exact W.zero_mem
  smul_mem' c M hM w hw:=by
    rw[Matrix.smul_mulVec]
    exact W.smul_mem c (hM w hw)
lemma qax {W:Submodule L (Fin 4→ L)} {M N:Matrix (Fin 4) (Fin 4) L}
 (hM:M∈ qg W) (hN:N∈ qg W):M* N∈ qg W:=fun w hw=>by
  rw[← qei]
  exact hM _ (hN w hw)
lemma qbr (W:Submodule L (Fin 4→ L)):(1:Matrix (Fin 4) (Fin 4) L)∈ qg W :=
  fun w hw=>by
    rw[Matrix.one_mulVec]
    exact hw
abbrev qq (A B:Matrix (Fin 2) (Fin 2) L):Matrix (Fin 4) (Fin 4) L :=
  reindexAlgEquiv L L qm (A ⊗ₖ B)
lemma qay (A B A' B':Matrix (Fin 2) (Fin 2) L) :
 qq A B* qq A' B'=qq (A* A') (B* B'):=by
  rw[qq,qq,qq, ← map_mul,mul_kronecker_mul]
def qbs (i j:Fin 2) (h:i≠ j) (x:K):SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.transvection i j x,Matrix.det_transvection_of_ne i j h x⟩
lemma qbt (ι₂:K →+* L) (i j:Fin 2) (h:i≠ j) (x:K) :
 qs ι₂ (qbs i j h x)=1+ algebraMap K L x• qq (Matrix.single i j 1) 1 +
 ι₂ x• qq 1 (Matrix.single i j 1) +
 (algebraMap K L x* ι₂ x)• qq (Matrix.single i j 1) (Matrix.single i j 1):=by
  have e : ∀ φ:K →+* L,φ.mapMatrix (qbs i j h x).1=1+ φ x• Matrix.single i j 1:=by
    intro φ
    show φ.mapMatrix (1+ Matrix.single i j x)=_
    rw[map_add,map_one,Matrix.smul_single,smul_eq_mul,mul_one]
    congr 1
    exact Matrix.map_single i j x φ
  rw[qs,e,e,add_kronecker,kronecker_add,kronecker_add,one_kronecker_one,smul_kronecker,
    kronecker_smul,kronecker_smul,smul_kronecker,smul_smul,map_add,map_add,map_add,
    map_one,map_smul,map_smul,map_smul,mul_comm (ι₂ x)]
  abel
lemma qdw (ι₂:K →+* L) (h₂:ι₂≠ algebraMap K L) [CharZero L] :
 IsIrreducibleRep (qG ι₂):=by
  obtain ⟨x₀,hx₀⟩ : ∃ x,ι₂ x≠ algebraMap K L x:=by
    by_contra hc
    push_neg at hc
    exact h₂ (RingHom.ext hc)
  refine ⟨by norm_num,fun W hW => ?_⟩
  have hM : ∀ g,qs ι₂ g∈ qg W:=fun g w hw=>hW g w hw
  have h2:(2:L)≠ 0:=two_ne_zero
  have key : ∀ (i j:Fin 2) (h:i≠ j),
      qq (Matrix.single i j 1) 1∈ qg W∧ qq 1 (Matrix.single i j 1)∈ qg W:=by
    intro i j h
    set A:=qq (Matrix.single i j (1:L)) 1
    set B:=qq 1 (Matrix.single i j (1:L))
    set C:=qq (Matrix.single i j (1:L)) (Matrix.single i j 1)
    have m1:=hM (qbs i j h 1)
    have m2:=hM (qbs i j h (-1))
    have m3:=hM (qbs i j h x₀)
    rw[qbt,map_one,map_one,one_smul,one_smul,mul_one,one_smul] at m1
    rw[qbt,map_neg,map_neg,map_one,map_one,neg_mul_neg,mul_one,one_smul] at m2
    rw[qbt] at m3
    set a:=algebraMap K L x₀
    set c:=ι₂ x₀
    have hC:(2:L)• C∈ qg W:=by
      have:=(qg W).sub_mem ((qg W).add_mem m1 m2) ((qg W).smul_mem 2 (qbr W))
      convert this using 1
      module
    have hC':C∈ qg W:=by
      have:=(qg W).smul_mem (2:L)⁻¹ hC
      rwa[inv_smul_smul₀ h2] at this
    have hAB:(2:L)• (A+ B)∈ qg W:=by
      have:=(qg W).sub_mem m1 m2
      convert this using 1
      module
    have hA:((2:L)* (a- c))• A∈ qg W:=by
      have:=(qg W).sub_mem ((qg W).smul_mem 2 ((qg W).sub_mem ((qg W).sub_mem m3
        (qbr W)) ((qg W).smul_mem (a* c) hC'))) ((qg W).smul_mem c hAB)
      convert this using 1
      module
    have hne:(2:L)* (a- c)≠ 0:=mul_ne_zero h2 (sub_ne_zero.2 (Ne.symm hx₀))
    have hA':A∈ qg W:=by
      have:=(qg W).smul_mem ((2:L)* (a- c))⁻¹ hA
      rwa[inv_smul_smul₀ hne] at this
    refine ⟨hA', ?_⟩
    have:=(qg W).sub_mem ((qg W).smul_mem (2:L)⁻¹ hAB) hA'
    rwa[inv_smul_smul₀ h2,add_sub_cancel_left] at this
  have hl : ∀ i j:Fin 2,qq (Matrix.single i j (1:L)) 1∈ qg W ∧
      qq 1 (Matrix.single i j (1:L))∈ qg W:=by
    intro i j
    by_cases hij:i=j
    · subst hij
      obtain ⟨k,hk⟩ : ∃ k,k≠ i:=⟨i+ 1,by fin_cases i <;> decide⟩
      have e1:=key i k (Ne.symm hk)
      have e2:=key k i hk
      have u:Matrix.single i k (1:L)* Matrix.single k i 1=Matrix.single i i 1:=by
        rw[Matrix.single_mul_single_same,mul_one]
      constructor
      · have:=qax e1.1 e2.1
        rwa[qay,u,mul_one] at this
      · have:=qax e1.2 e2.2
        rwa[qay,u,mul_one] at this
    · exact key i j hij
  have hall : ∀ p q:Fin 2× Fin 2,
      qq (Matrix.single p.1 q.1 (1:L)) (Matrix.single p.2 q.2 1)∈ qg W:=fun p q=>by
    have:=qax (hl p.1 q.1).1 (hl p.2 q.2).2
    rwa[qay,mul_one,one_mul] at this
  have hsingle : ∀ a c:Fin 4,Matrix.single a c (1:L)∈ qg W:=by
    intro a c
    have:=hall (qm.symm a) (qm.symm c)
    rwa[qq,single_kronecker_single,mul_one,reindexAlgEquiv_apply,Matrix.reindex_apply,
      Matrix.submatrix_single_equiv,Equiv.symm_symm,Prod.mk.eta,Prod.mk.eta,
      qer,qer] at this
  by_cases hW0:W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨v,hv,hv0⟩:=qej hW0
  obtain ⟨c,hc⟩ : ∃ c,v c≠ 0:=by
    by_contra hcon
    push_neg at hcon
    exact hv0 (funext hcon)
  have hb : ∀ a:Fin 4,Pi.single a (1:L)∈ W:=by
    intro a
    have h1:=hsingle a c v hv
    rw[Matrix.single_mulVec_eq,one_mul] at h1
    have:=W.smul_mem (v c)⁻¹ h1
    rwa[inv_smul_smul₀ hc] at this
  rw[eq_top_iff]
  intro w _
  rw[pi_eq_sum_univ w]
  refine W.sum_mem fun a _=>W.smul_mem _ ?_
  have h:(fun j=>if a=j then (1:L) else 0)=Pi.single a 1:=by
    ext j
    simp[Pi.single_apply,eq_comm]
  exact h ▸ hb a
end Irr
end P6_SQ
end
section
open Matrix
lemma qcq {K L:Type*} [Field K] [Field L] [CharZero K] (ι ψ:K →+* L) (h:ψ≠ ι)
 (p q:Polynomial L) (hpq : ∀ x,p.eval (ι x)=q.eval (ι x)* ψ x)
 (hq : ∀ x,q.eval (ι x)≠ 0):False:=by
  haveI:CharZero L:=charZero_of_injective_ringHom ι.injective
  have h1:p- q* Polynomial.X=0:=by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (qed (Nat.cast_injective (R:=L))).mono
    rintro _ ⟨k,rfl⟩
    have hk:=hpq (k:K)
    simp only[map_natCast] at hk
    simp only[Set.mem_setOf_eq,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_X,hk,sub_self]
  obtain ⟨x₀,hx₀⟩ : ∃ x₀,ψ x₀≠ ι x₀:=by
    by_contra hc
    push_neg at hc
    exact h (RingHom.ext hc)
  have h2:=hpq x₀
  rw[sub_eq_zero.1 h1,Polynomial.eval_mul,Polynomial.eval_X] at h2
  exact hx₀ (mul_left_cancel₀ (hq x₀) h2).symm
lemma qdx {K L:Type*} [Field K] [Field L] {n m:ℕ} {C:Type} [Fintype C] [DecidableEq C]
 (ι:K →+* L) (ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L)
 (χ:SpecialLinearGroup (Fin n) K→ L) (Φ:(Fin m→ L) →ₗ[L] ((C→ Fin n)→ L))
 (hinj:Function.Injective Φ)
 (heq : ∀ g v,Φ ((ρ g).1.mulVec v) =
 χ g• (Matrix.of fun i j:C→ Fin n => ∏ a,(g.1.map ι) (i a) (j a)).mulVecLin (Φ v)) :
 ∃ A:Matrix (Fin m) (C→ Fin n) L, ∃ B:Matrix (C→ Fin n) (Fin m) L, ∀ g,
 (ρ g).1=χ g• (A* Matrix.of (fun i j:C→ Fin n => ∏ a,(g.1.map ι) (i a) (j a))* B):=by
  obtain ⟨Ψ,hΨ⟩:=LinearMap.exists_leftInverse_of_injective Φ (qex.2 hinj)
  refine ⟨LinearMap.toMatrix' Ψ,LinearMap.toMatrix' Φ,fun g => ?_⟩
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  have hv:Ψ (Φ ((ρ g).1 *ᵥ v))=(ρ g).1 *ᵥ v:=by
    rw[← qez,hΨ,LinearMap.id_apply]
  rw[Matrix.toLin'_apply,Matrix.toLin'_apply, ← hv,heq,map_smul,smul_mulVec,
    ← qei, ← qei,LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec,Matrix.mulVecLin_apply]
def qu {K:Type*} [Field K] (x:K):SpecialLinearGroup (Fin 2) K :=
  ⟨!![1,x; 0,1],by simp[Matrix.det_fin_two]⟩
noncomputable def qch (L:Type*) [Field L]:Matrix (Fin 2) (Fin 2) (Polynomial L) :=
  !![1,Polynomial.X; 0,1]
lemma qbb {K L:Type*} [Field K] [Field L] {m:ℕ} {C:Type} [Fintype C] [DecidableEq C]
 (ι:K →+* L) (A:Matrix (Fin m) (C→ Fin 2) L) (B:Matrix (C→ Fin 2) (Fin m) L)
 (a b:Fin m) :
 ∃ p:Polynomial L, ∀ x:K,(A* Matrix.of (fun i j:C→ Fin 2 =>
 ∏ c,((qu x).1.map ι) (i c) (j c))* B) a b=p.eval (ι x):=by
  refine ⟨∑ j,(∑ i,Polynomial.C (A a i)* ∏ c,qch L (i c) (j c))* Polynomial.C (B j b),
    fun x => ?_⟩
  have hM : ∀ r s:Fin 2,((qu x).1.map ι) r s=(qch L r s).eval (ι x):=by
    intro r s
    fin_cases r <;> fin_cases s <;> simp[qu,qch]
  simp only[qd4,qec,Polynomial.eval_finset_sum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_prod,hM]
lemma qci {K L:Type*} [Field K] [Field L] [Algebra K L] [CharZero K] {m:ℕ}
 {C:Type} [Fintype C] [DecidableEq C]
 (ι₂:K →+* L) (h₂:ι₂≠ algebraMap K L) (ρ:SpecialLinearGroup (Fin 2) K→ GL (Fin m) L)
 (a0 a1 a2:Fin m)
 (hρ : ∀ x:K,(ρ (qu x)).1 a0 a0=1∧ (ρ (qu x)).1 a0 a1=algebraMap K L x ∧
 (ρ (qu x)).1 a0 a2=ι₂ x)
 (ι:K →+* L) (χ:SpecialLinearGroup (Fin 2) K→ L) (Φ:(Fin m→ L) →ₗ[L] ((C→ Fin 2)→ L))
 (hinj:Function.Injective Φ)
 (heq : ∀ g v,Φ ((ρ g).1.mulVec v) =
 χ g• (Matrix.of fun i j:C→ Fin 2 => ∏ a,(g.1.map ι) (i a) (j a)).mulVecLin (Φ v)) :
 False:=by
  obtain ⟨A,B,hAB⟩:=qdx ι ρ χ Φ hinj heq
  obtain ⟨p₀,hp₀⟩:=qbb ι A B a0 a0
  obtain ⟨p₁,hp₁⟩:=qbb ι A B a0 a1
  obtain ⟨p₂,hp₂⟩:=qbb ι A B a0 a2
  have he : ∀ (x:K) (b:Fin m),(ρ (qu x)).1 a0 b=χ (qu x)* (A* Matrix.of
      (fun i j:C→ Fin 2 => ∏ c,((qu x).1.map ι) (i c) (j c))* B) a0 b:=by
    intro x b
    rw[hAB,Matrix.smul_apply,smul_eq_mul]
  have h0 : ∀ x,1=χ (qu x)* p₀.eval (ι x):=fun x=>by
    rw[← hp₀ x, ← he x a0,(hρ x).1]
  have hq : ∀ x,p₀.eval (ι x)≠ 0:=fun x hx=>by
    have h:=h0 x
    rw[hx,mul_zero] at h
    exact one_ne_zero h
  by_cases hι:ι=algebraMap K L
  · refine qcq ι ι₂ (by rw[hι]; exact h₂) p₂ p₀ (fun x => ?_) hq
    have h1:ι₂ x=χ (qu x)* p₂.eval (ι x):=by
      rw[← hp₂ x, ← he x a2,(hρ x).2.2]
    linear_combination p₂.eval (ι x)* h0 x- p₀.eval (ι x)* h1
  · refine qcq ι (algebraMap K L) (Ne.symm hι) p₁ p₀ (fun x => ?_) hq
    have h1:algebraMap K L x=χ (qu x)* p₁.eval (ι x):=by
      rw[← hp₁ x, ← he x a1,(hρ x).2.1]
    linear_combination p₁.eval (ι x)* h0 x- p₀.eval (ι x)* h1
end
section
open OMA.S_mo_433966
lemma qc4 {K:Type*} [Field K] [CharZero K] {L:Type*} [Field L] [Algebra K L]
 [IsAlgClosure K L] (hK:1 < Module.finrank ℚ K) :
 ∃ ι₂:K →+* L,ι₂≠ algebraMap K L:=by
  haveI:FiniteDimensional ℚ K:=Module.finite_of_finrank_pos (by omega)
  haveI:NumberField K:=⟨⟩
  haveI:IsAlgClosed L:=by
    first
      | exact IsAlgClosure.isAlgClosed (R:=K)
      | exact IsAlgClosure.isAlgClosed K
      | exact IsAlgClosure.alg_closed K
      | infer_instance
  haveI:CharZero L:=charZero_of_injective_algebraMap (algebraMap K L).injective
  have hc:1 < Fintype.card (K →+* L):=by
    first
      | rw[NumberField.Embeddings.card K L]; exact hK
      | simpa only [NumberField.Embeddings.card K L] using hK
  obtain ⟨a,b,hab⟩:=Fintype.one_lt_card_iff.1 hc
  by_cases ha:a=algebraMap K L
  · exact ⟨b,fun hb=>hab (ha.trans hb.symm)⟩
  · exact ⟨a,ha⟩
end
section
lemma qdy {K:Type u} [Field K] {L:Type v} [Field L] [Algebra K L] (ι₂:K →+* L) (x:K) :
 (qG ι₂ (qu x)).1 (qm (0,0)) (qm (0,0))=1 ∧
 (qG ι₂ (qu x)).1 (qm (0,0)) (qm (1,0))=algebraMap K L x ∧
 (qG ι₂ (qu x)).1 (qm (0,0)) (qm (0,1))=ι₂ x:=by
  simp only[qa3,qa2,Equiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp[qu]
end
noncomputable section P6_main
theorem main_proof:type_of% @OMA.S_mo_433966.main:=by
  intro K _ _ L _ _ _ n
  haveI:CharZero L:=charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI:IsAlgClosed L:=IsAlgClosure.isAlgClosed K
  refine ⟨fun m ρ hp hr hi=>qbd hp hr hi,fun m ρ hr hi => ?_,
    fun μ hμ=>qdn μ hμ,fun μ hμ=>qb1 μ hμ,fun hK => ?_⟩
  · have hp:IsProjectiveRep (ρ:SpecialLinearGroup (Fin n) K→ GL (Fin m) L):=fun g h =>
      ⟨1,one_ne_zero,by rw[map_mul,one_smul,Units.val_mul]⟩
    obtain ⟨μ,χ,hμ, -,hw⟩:=qbd hp hr hi
    exact ⟨μ,hμ,qdu hi.1 ρ hw⟩
  · obtain ⟨ι₂,h₂⟩:=qc4 (L:=L) hK
    haveI:FiniteDimensional ℚ K:=Module.finite_of_finrank_pos (by omega)
    refine ⟨qG ι₂,qdv ι₂,qdw ι₂ h₂,fun ι μ χ h => ?_⟩
    obtain ⟨Φ,hinj, -,heq⟩:=h
    exact qci ι₂ h₂ (qG ι₂) (qm (0,0)) (qm (1,0)) (qm (0,1)) (qdy ι₂) ι χ Φ
      hinj heq
end P6_main
end OMA.mo_433966_proof
theorem OMA.solution : type_of% @OMA.S_mo_433966.main := @OMA.mo_433966_proof.main_proof
