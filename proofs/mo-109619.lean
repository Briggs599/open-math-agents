import OMAStatements.S_mo_109619
import Mathlib

namespace OMA.mo_109619_proof
open CategoryTheory CategoryTheory.Limits Topology OMA.S_mo_109619 OMA.S_mo_109619.FontaineTriple
universe u
alias qi6:=Function.iterate_succ_apply'
alias qi7:=LinearMap.mem_ker
alias qi8:=Function.iterate_succ_apply
alias qi9:=LinearMap.zero_apply
alias qja:=Submodule.Quotient.mk_eq_zero
alias qjb:=Submodule.mem_inf
alias qjc:=Function.iterate_add_apply
alias qjd:=Submodule.mem_top
alias qje:=LinearMap.comp_apply
alias qjf:=Submodule.mkQ_surjective
alias qjg:=Submodule.mkQ_apply
alias qjh:=Function.Semiconj.iterate_right
alias qji:=Submodule.mem_sup_right
alias qjj:=WittVector.frobenius_bijective
alias qjk:=LinearMap.id_apply
alias qjl:=Submodule.smul_mem
alias qjm:=Set.mem_compl_singleton_iff
alias qjn:=Module.free_of_finite_type_torsion_free'
alias qjo:=SetLike.mem_coe
alias qjp:=Ideal.mem_span_singleton'
alias qjq:=Filter.mem_of_superset
alias qjr:=Function.iterate_fixed
alias qjs:=Submodule.mem_sup_left
abbrev Wk (p:ℕ) (k:Type u):Type u:=WittVector p k
section T
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k]
instance qfb (X:FontaineTriple p k):IsTopologicalAddGroup X.M :=
  X.isFontaineModule.topologicalAddGroup
instance qgw (X:FontaineTriple p k):CompactSpace X.M :=
  X.isFontaineModule.compactSpace
instance qim (X:FontaineTriple p k):T2Space X.M :=
  X.isFontaineModule.t2Space
variable {X Y Z:FontaineTriple p k}
def fL (f:X⟶ Y):X.L →ₗ[Wk p k] Y.L:=(f:homs X Y).1.1
def fM (f:X⟶ Y):X.M →ₗ[Wk p k] Y.M:=(f:homs X Y).1.2
lemma qab (f:X⟶ Y):Continuous (fM f):=by
  rcases f with ⟨⟨gL,gM⟩,hc,hF,hr⟩
  exact hc
lemma qD (f:X⟶ Y) (m:X.M):fM f (X.F m)=Y.F (fM f m):=by
  rcases f with ⟨⟨gL,gM⟩,hc,hF,hr⟩
  exact hF m
lemma qM (f:X⟶ Y) (l:X.L):fM f (X.r l)=Y.r (fL f l):=by
  rcases f with ⟨⟨gL,gM⟩,hc,hF,hr⟩
  exact hr l
lemma qcz (f:X⟶ Y) (n:ℕ) (m:X.M):fM f ((X.F)^[n] m)=(Y.F)^[n] (fM f m):=by
  induction n generalizing m with
  | zero=>rfl
  | succ n ih=>rw[qi8,qi8,ih,qD]
def qK (gL:X.L →ₗ[Wk p k] Y.L) (gM:X.M →ₗ[Wk p k] Y.M)
 (hc:Continuous gM) (hF:∀ m,gM (X.F m)=Y.F (gM m))
 (hr:∀ l,gM (X.r l)=Y.r (gL l)):X⟶ Y :=
  (⟨(gL,gM),hc,hF,hr⟩:homs X Y)
lemma qfc (gL:X.L →ₗ[Wk p k] Y.L) (gM:X.M →ₗ[Wk p k] Y.M)
 (hc:Continuous gM) (hF:∀ m,gM (X.F m)=Y.F (gM m))
 (hr:∀ l,gM (X.r l)=Y.r (gL l)):fL (qK gL gM hc hF hr)=gL:=rfl
lemma qh {f g:X⟶ Y} (hL:∀ l,fL f l=fL g l) (hM:∀ m,fM f m=fM g m) :
 f=g:=by
  rcases f with ⟨⟨fl,fm⟩,hf⟩
  rcases g with ⟨⟨gl,gm⟩,hg⟩
  have h1:fl=gl:=LinearMap.ext hL
  have h2:fm=gm:=LinearMap.ext hM
  subst h1
  subst h2
  rfl
lemma qin (f:X⟶ Y) (g:Y⟶ Z):fL (f≫ g)=fL g∘ₗ fL f:=rfl
lemma qio (f:X⟶ Y) (g:Y⟶ Z):fM (f≫ g)=fM g∘ₗ fM f:=rfl
lemma qhm (X:FontaineTriple p k):fL (𝟙 X)=LinearMap.id:=rfl
lemma qhn (X:FontaineTriple p k):fM (𝟙 X)=LinearMap.id:=rfl
lemma qit (f g:X⟶ Y):fL (f+ g)=fL f+ fL g:=rfl
lemma qiu (f g:X⟶ Y):fM (f+ g)=fM f+ fM g:=rfl
lemma qiv (f g:X⟶ Y):fL (f- g)=fL f- fL g:=rfl
lemma qiw (f g:X⟶ Y):fM (f- g)=fM f- fM g:=rfl
lemma qbx:fL (0:X⟶ Y)=0:=rfl
lemma qf2:fM (0:X⟶ Y)=0:=rfl
lemma qi (f:X⟶ Y) (g:Y⟶ Z) (l:X.L):fL (f≫ g) l=fL g (fL f l):=rfl
lemma qak (f:X⟶ Y) (g:Y⟶ Z) (m:X.M):fM (f≫ g) m=fM g (fM f m):=rfl
def qal {M:Type*} [AddCommGroup M] [Module (Wk p k) M] (F:M →+ M)
 (N:Submodule (Wk p k) M) (hF:∀ m∈ N,F m∈ N):N →+ N where
  toFun m:=⟨F (m:M),hF m m.2⟩
  map_zero':=Subtype.ext (map_zero F)
  map_add' a b:=Subtype.ext (map_add F (a:M) (b:M))
structure qJ {M:Type*} [AddCommGroup M] [Module (Wk p k) M] [TopologicalSpace M]
    (F:M →+ M):Prop where
  topologicalAddGroup:IsTopologicalAddGroup M
  compactSpace:CompactSpace M
  t2Space:T2Space M
  exists_open_submodule:∀ U∈ 𝓝 (0:M),
    ∃ N:Submodule (Wk p k) M,IsOpen (N:Set M)∧ (∀ m∈ N,F m∈ N) ∧
      (N:Set M)⊆ U
  map_smul:∀ (a:Wk p k) (m:M),F (a• m)=WittVector.frobenius a• F m
  continuous:Continuous F
  injective:Function.Injective F
lemma IsFontaineModule.pre {M:Type*} [AddCommGroup M] [Module (Wk p k) M]
 [TopologicalSpace M] {F:M →+ M} (h:IsFontaineModule p k F):qJ (p:=p) (k:=k) F :=
  ⟨h.topologicalAddGroup,h.compactSpace,h.t2Space,h.exists_open_submodule,h.map_smul,
    h.continuous,h.injective⟩
lemma qk {M:Type*} [AddCommGroup M] [Module (Wk p k) M]
 [TopologicalSpace M] {F:M →+ M} (h:qJ (p:=p) (k:=k) F)
    (hp:∀ m:M,∃ m':M,F m'=(p:Wk p k)• m):IsFontaineModule p k F :=
  ⟨h.topologicalAddGroup,h.compactSpace,h.t2Space,h.exists_open_submodule,h.map_smul,
    h.continuous,h.injective,hp⟩
lemma qdw {M:Type*} [AddCommGroup M] [Module (Wk p k) M]
 [TopologicalSpace M] {F:M →+ M} (hM:qJ (p:=p) (k:=k) F)
    (N:Submodule (Wk p k) M) (hN:IsClosed (N:Set M)) (hF:∀ m∈ N,F m∈ N) :
    qJ (p:=p) (k:=k) (qal F N hF):=by
  haveI:=hM.topologicalAddGroup
  haveI:=hM.compactSpace
  haveI:=hM.t2Space
  refine
    { topologicalAddGroup:=inferInstance
      compactSpace:=isCompact_iff_compactSpace.mp hN.isCompact
      t2Space:=inferInstance
      exists_open_submodule:=?_
      map_smul:=fun a m=>Subtype.ext (hM.map_smul a m)
      continuous:=(hM.continuous.comp continuous_subtype_val).subtype_mk _
      injective:=fun a b h=>Subtype.ext (hM.injective (congrArg Subtype.val h)) }
  intro U hU
  obtain ⟨V,hV0,hVU⟩:=(mem_nhds_subtype (N:Set M) 0 U).mp hU
  obtain ⟨N',hN'o,hN'F,hN'V⟩:=hM.exists_open_submodule V hV0
  refine ⟨N'.comap N.subtype,hN'o.preimage continuous_subtype_val,fun m hm=>hN'F _ hm,?_⟩
  intro m hm
  exact hVU (hN'V hm)
lemma qE {M:Type*} [AddCommGroup M] [Module (Wk p k) M]
 [TopologicalSpace M] {F:M →+ M} (hM:qJ (p:=p) (k:=k) F)
    (N:Submodule (Wk p k) M) (hN:IsClosed (N:Set M)) (hF:∀ m∈ N,F m∈ N)
    (hV:∀ m∈ N,∃ m'∈ N,F m'=(p:Wk p k)• m) :
    IsFontaineModule p k (qal F N hF):=by
  refine qk (qdw hM N hN hF) fun m=>?_
  obtain ⟨m',hm',h⟩:=hV m m.2
  exact ⟨⟨m',hm'⟩,Subtype.ext h⟩
lemma qbm {M₁ M₂:Type*} [AddCommGroup M₁] [Module (Wk p k) M₁]
 [TopologicalSpace M₁] [AddCommGroup M₂] [Module (Wk p k) M₂] [TopologicalSpace M₂]
 {F₁:M₁ →+ M₁} {F₂:M₂ →+ M₂} (h₁:qJ (p:=p) (k:=k) F₁) (h₂:qJ (p:=p) (k:=k) F₂) :
    qJ (p:=p) (k:=k) (F₁.prodMap F₂):=by
  haveI:=h₁.topologicalAddGroup
  haveI:=h₁.compactSpace
  haveI:=h₁.t2Space
  haveI:=h₂.topologicalAddGroup
  haveI:=h₂.compactSpace
  haveI:=h₂.t2Space
  refine
    { topologicalAddGroup:=inferInstance
      compactSpace:=inferInstance
      t2Space:=inferInstance
      exists_open_submodule:=?_
      map_smul:=fun a m=>Prod.ext (h₁.map_smul a m.1) (h₂.map_smul a m.2)
      continuous:=h₁.continuous.prodMap h₂.continuous
      injective:=h₁.injective.prodMap h₂.injective }
  intro U hU
  have hU':U∈ 𝓝 ((0:M₁),(0:M₂)):=hU
  rw[nhds_prod_eq,Filter.mem_prod_iff] at hU'
  obtain ⟨t₁,ht₁,t₂,ht₂,hsub⟩:=hU'
  obtain ⟨N₁,ho₁,hF₁,hs₁⟩:=h₁.exists_open_submodule t₁ ht₁
  obtain ⟨N₂,ho₂,hF₂,hs₂⟩:=h₂.exists_open_submodule t₂ ht₂
  refine ⟨N₁.prod N₂,?_,fun m hm=>⟨hF₁ _ hm.1,hF₂ _ hm.2⟩,fun m hm=>hsub ⟨hs₁ hm.1,hs₂ hm.2⟩⟩
  rw[Submodule.prod_coe]
  exact ho₁.prod ho₂
lemma qcm [CharP k p]:(p:Wk p k)≠ 0:=WittVector.p_nonzero p k
lemma qj [CharP k p] {L:Type*} [AddCommGroup L] [Module (Wk p k) L]
 [Module.Free (Wk p k) L] {x y:L}
 (h:(p:Wk p k)• x=(p:Wk p k)• y):x=y:=by
  have hb:=Module.Free.chooseBasis (Wk p k) L
  refine hb.repr.injective (Finsupp.ext fun i=>?_)
  have h':=congrArg (fun z=>hb.repr z i) h
  simp only[map_smul,Finsupp.smul_apply,smul_eq_mul] at h'
  exact mul_left_cancel₀ qcm h'
lemma qA [CharP k p] {L:Type*} [AddCommGroup L] [Module (Wk p k) L]
 [Module.Free (Wk p k) L] {x:L} (h:(p:Wk p k)• x=0):x=0 :=
  qj (h.trans (smul_zero _).symm)
lemma qT [Finite k] [CharP k p] (a:Wk p k) :
 ∃ b,WittVector.frobenius b=a :=
  (qjj p k).2 a
end T
noncomputable section B1
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
variable (p k) in
abbrev Ipn (n:ℕ):Ideal (Wk p k):=Ideal.span {(p:Wk p k)^ n}
variable (p k) in
def Qn (n:ℕ):Type u:=Wk p k⧸ Ipn p k n
instance qf3 (n:ℕ):CommRing (Qn p k n) :=
  inferInstanceAs (CommRing (Wk p k⧸ Ipn p k n))
instance qgx (n:ℕ):Module (Wk p k) (Qn p k n) :=
  inferInstanceAs (Module (Wk p k) (Wk p k⧸ Ipn p k n))
instance qh1 (n:ℕ):TopologicalSpace (Qn p k n):=⊥
instance qho (n:ℕ):DiscreteTopology (Qn p k n):=⟨rfl⟩
def qmk (n:ℕ):Wk p k →+* Qn p k n:=Ideal.Quotient.mk (Ipn p k n)
lemma qF (n:ℕ):Function.Surjective (qmk (p:=p) (k:=k) n) :=
  Ideal.Quotient.mk_surjective
lemma qx (n:ℕ) (a:Wk p k) :
 qmk n a=0↔ (p:Wk p k)^ n ∣ a:=by
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
lemma ql (n:ℕ) (a b:Wk p k):a• qmk n b=qmk n (a* b):=rfl
lemma qU (n:ℕ) (a:Wk p k) (x:Qn p k n):a• x=qmk n a* x:=by
  obtain ⟨b,rfl⟩:=qF n x
  rw[ql,map_mul]
instance qgy (n:ℕ):Finite (Qn p k n):=by
  haveI:=Fintype.ofFinite k
  have h:RingHom.ker (WittVector.truncate (p:=p) (R:=k) n)=Ipn p k n:=by
    ext x
    rw[WittVector.mem_ker_truncate,WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
  exact Finite.of_equiv _
    ((RingHom.quotientKerEquivOfSurjective (WittVector.truncate_surjective p n k)).symm.trans
      (Ideal.quotEquivOfEq h)).toEquiv
lemma qf4 (n:ℕ):Ipn p k n≤ (Ipn p k n).comap WittVector.frobenius:=by
  rw[Ideal.span_le,Set.singleton_subset_iff]
  show WittVector.frobenius ((p:Wk p k)^ n)∈ Ipn p k n
  rw[map_pow,map_natCast]
  exact Ideal.subset_span rfl
def sig (n:ℕ):Qn p k n →+* Qn p k n:=Ideal.quotientMap (Ipn p k n) WittVector.frobenius (qf4 n)
lemma qa7 (n:ℕ) (a:Wk p k):sig n (qmk n a)=qmk n (WittVector.frobenius a) :=
  Ideal.quotientMap_mk
lemma qdm (n:ℕ) (a:Wk p k) (x:Qn p k n) :
 sig n (a• x)=WittVector.frobenius a• sig n x:=by
  obtain ⟨b,rfl⟩:=qF n x
  rw[ql,qa7,qa7,ql,map_mul]
lemma qy (n:ℕ):Function.Surjective (sig (p:=p) (k:=k) n):=by
  intro x
  obtain ⟨a,rfl⟩:=qF n x
  obtain ⟨b,rfl⟩:=qT a
  exact ⟨qmk n b,qa7 n b⟩
lemma qc0 (n:ℕ):Function.Injective (sig (p:=p) (k:=k) n):=by
  rw[injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,rfl⟩:=qF n x
  rw[qa7,qx] at hx
  obtain ⟨c,hc⟩:=hx
  obtain ⟨c',rfl⟩:=qT c
  rw[qx]
  refine ⟨c',(qjj p k).1 ?_⟩
  rw[hc,map_mul,map_pow,map_natCast]
lemma qf5 (n:ℕ):sig (p:=p) (k:=k) n 1=1:=map_one _
lemma qeh (n:ℕ):sig n (qmk (p:=p) (k:=k) n p)=qmk n p:=by
  rw[qa7,map_natCast]
lemma qB (x:Qn p k 1):(p:Wk p k)• x=0:=by
  obtain ⟨b,rfl⟩:=qF 1 x
  rw[ql,qx,pow_one]
  exact dvd_mul_right _ _
def shf (n:ℕ) (c:ℕ→ Qn p k n):ℕ→ Qn p k n
  | 0=>0
  | j+ 1=>sig n (c j)
def Fsh (n:ℕ):(ℕ→ Qn p k n) →+ (ℕ→ Qn p k n) where
  toFun:=shf n
  map_zero':=by
    funext i
    cases i with
    | zero=>rfl
    | succ j=>exact map_zero (sig n)
  map_add' a b:=by
    funext i
    cases i with
    | zero=>exact (add_zero 0).symm
    | succ j=>exact map_add (sig n) (a j) (b j)
lemma qac (n:ℕ) (c:ℕ→ Qn p k n):Fsh n c 0=0:=rfl
lemma qbg (n:ℕ) (c:ℕ→ Qn p k n) (j:ℕ):Fsh n c (j+ 1)=sig n (c j):=rfl
lemma qca (n:ℕ) (m:ℕ) (c:ℕ→ Qn p k n) (i:ℕ) (hi:i < m) :
 ((Fsh n)^[m] c) i=0:=by
  induction m generalizing i with
  | zero=>exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    rw[qi6]
    cases i with
    | zero=>rfl
    | succ j=>rw[qbg,ih j (Nat.lt_of_succ_lt_succ hi),map_zero]
def Cyl (n m:ℕ):Submodule (Wk p k) (ℕ→ Qn p k n) where
  carrier:={c | ∀ i < m,c i=0}
  add_mem' {a b} ha hb:=by
    intro i hi
    rw[Pi.add_apply,ha i hi,hb i hi,add_zero]
  zero_mem':=by
    intro i _
    rfl
  smul_mem' a c hc:=by
    intro i hi
    rw[Pi.smul_apply,hc i hi,smul_zero]
lemma qby {n m:ℕ} {c:ℕ→ Qn p k n}:c∈ Cyl n m↔ ∀ i < m,c i=0:=Iff.rfl
lemma qfd (n m:ℕ):IsOpen (Cyl (p:=p) (k:=k) n m:Set (ℕ→ Qn p k n)):=by
  have h:(Cyl (p:=p) (k:=k) n m:Set (ℕ→ Qn p k n)) =
      (fun c (i:Fin m)=>c i) ⁻¹' {0}:=by
    ext c
    simp only[qjo,qby,Set.mem_preimage,Set.mem_singleton_iff,funext_iff,
      Pi.zero_apply]
    exact ⟨fun h i=>h i i.2,fun h i hi=>h ⟨i,hi⟩⟩
  rw[h]
  exact (isOpen_discrete _).preimage (continuous_pi fun i=>continuous_apply _)
lemma qce (n:ℕ) {U:Set (ℕ→ Qn p k n)} (hU:U∈ 𝓝 0) :
 ∃ m,∀ c:ℕ→ Qn p k n,(∀ i < m,c i=0)→ c∈ U:=by
  rw[nhds_pi,Filter.mem_pi'] at hU
  obtain ⟨I,t,ht,hsub⟩:=hU
  refine ⟨I.sup id+ 1,fun c hc=>hsub fun i hi=>?_⟩
  have hi':i < I.sup id+ 1:=Nat.lt_succ_of_le (Finset.le_sup (f:=id) (Finset.mem_coe.mp hi))
  rw[hc i hi']
  have h:=ht i
  rw[nhds_discrete,Filter.mem_pure] at h
  exact h
lemma qbz (n:ℕ):qJ (p:=p) (k:=k) (Fsh (p:=p) (k:=k) n) where
  topologicalAddGroup:=inferInstance
  compactSpace:=inferInstance
  t2Space:=inferInstance
  exists_open_submodule U hU:=by
    obtain ⟨m,hm⟩:=qce n hU
    refine ⟨Cyl n m,qfd n m,fun c hc=>qby.mpr fun i hi=>?_,
      fun c hc=>hm c (qby.mp hc)⟩
    cases i with
    | zero=>rfl
    | succ j=>rw[qbg,qby.mp hc j (Nat.lt_of_succ_lt hi),map_zero]
  map_smul a c:=by
    funext i
    cases i with
    | zero =>
      show (0:Qn p k n)=WittVector.frobenius a• (0:Qn p k n)
      rw[smul_zero]
    | succ j=>exact qdm n a (c j)
  continuous:=continuous_pi fun i=>by
    cases i with
    | zero=>exact (continuous_const (y:=(0:Qn p k n))).congr fun c=>rfl
    | succ j =>
      exact ((continuous_of_discreteTopology (f:=sig (p:=p) (k:=k) n)).comp
        (continuous_apply j)).congr fun c=>rfl
  injective a b h:=funext fun j=>qc0 n (congrFun h (j+ 1))
lemma qgz (n:ℕ):qJ (p:=p) (k:=k) ((sig (p:=p) (k:=k) n).toAddMonoidHom) where
  topologicalAddGroup:=inferInstance
  compactSpace:=inferInstance
  t2Space:=inferInstance
  exists_open_submodule U hU :=
    ⟨⊥,isOpen_discrete _,fun m hm=>by
      rw[Submodule.mem_bot] at hm ⊢
      rw[hm]
      exact map_zero (sig n),fun m hm=>by
      rw[qjo,Submodule.mem_bot] at hm
      rw[hm]
      exact mem_of_mem_nhds hU⟩
  map_smul a x:=qdm n a x
  continuous:=continuous_of_discreteTopology
  injective:=qc0 n
def qam (n:ℕ):ℕ→ Qn p k n:=Pi.single 0 1
lemma qc9 (n:ℕ):qam (p:=p) (k:=k) n 0=1:=Pi.single_eq_same 0 1
lemma qev (n:ℕ) (j:ℕ):qam (p:=p) (k:=k) n (j+ 1)=0 :=
  Pi.single_eq_of_ne (Nat.succ_ne_zero j) 1
lemma qcb {l:Wk p k} (h:qmk 1 l=0) :
 ∃ l',l=(p:Wk p k)• l':=by
  rw[qx,pow_one] at h
  obtain ⟨c,hc⟩:=h
  exact ⟨c,hc⟩
lemma qd5 (l:Wk p k) (m:ℕ→ Qn p k 1) (h:l• qam 1=Fsh 1 m) :
 ∃ l',l=(p:Wk p k)• l':=by
  have h0:=congrFun h 0
  rw[Pi.smul_apply,qc9,qac] at h0
  apply qcb
  rw[← h0,← map_one (qmk (p:=p) (k:=k) 1),ql,mul_one]
lemma qdn (m:ℕ→ Qn p k 1) :
 ∃ (l:Wk p k) (m':ℕ→ Qn p k 1),m=l• qam 1+ Fsh 1 m':=by
  obtain ⟨l,hl⟩:=qF 1 (m 0)
  refine ⟨l,fun j=>Classical.choose (qy 1 (m (j+ 1))),?_⟩
  funext i
  cases i with
  | zero =>
    rw[Pi.add_apply,Pi.smul_apply,qc9,qac,add_zero,← hl,
      ← map_one (qmk (p:=p) (k:=k) 1),ql,mul_one]
  | succ j =>
    rw[Pi.add_apply,Pi.smul_apply,qev,smul_zero,zero_add,qbg]
    exact (Classical.choose_spec (qy 1 (m (j+ 1)))).symm
variable (p k) in
def Ga:FontaineTriple p k where
  L:=Wk p k
  M:=ℕ→ Qn p k 1
  F:=Fsh 1
  isFontaineModule:=qk (qbz 1) fun c =>
    ⟨0,by rw[map_zero]; funext i; exact (qB (c i)).symm⟩
  r:=LinearMap.toSpanSingleton (Wk p k) _ (qam 1)
  r_injective l m h:=qd5 l m h
  r_surjective m:=qdn m
lemma qc1:FontaineTriple.isConnected p k (Ga p k):=by
  intro U hU
  obtain ⟨m,hm⟩:=qce 1 hU
  exact ⟨m,fun c=>hm _ fun i hi=>qca 1 m c i hi⟩
end B1
noncomputable section B2
open scoped Pointwise
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
lemma qcc (X:FontaineTriple p k) (a:Wk p k) :
 Continuous (fun m:X.M=>a• m):=by
  refine continuous_of_continuousAt_zero (DistribMulAction.toAddMonoidHom X.M a) ?_
  intro U hU
  rw[map_zero] at hU
  obtain ⟨N,hNo,-,hNU⟩:=X.isFontaineModule.exists_open_submodule U hU
  exact Filter.mem_map.2 (qjq (hNo.mem_nhds N.zero_mem)
    fun m hm=>hNU (N.smul_mem a hm))
instance qiy (X:FontaineTriple p k):ContinuousConstSMul (Wk p k) X.M :=
  ⟨fun a=>qcc X a⟩
lemma qf6 (X:FontaineTriple p k) (U:Submodule (Wk p k) X.M)
 (hU:IsOpen (U:Set X.M)):∃ n:ℕ,∀ m:X.M,(p:Wk p k)^ n• m∈ U:=by
  haveI hQ:Finite (X.M⧸ U):=AddSubgroup.quotient_finite_of_isOpen U.toAddSubgroup hU
  have key:∀ a b:ℕ,a < b→ (∀ q:X.M⧸ U,(p:Wk p k)^ a• q =
      (p:Wk p k)^ b• q)→ ∀ m:X.M,(p:Wk p k)^ a• m∈ U:=by
    intro a b hab he m
    obtain ⟨c,rfl⟩:=Nat.exists_eq_add_of_lt hab
    have hu:IsUnit (1- (p:Wk p k)^ (c+ 1)):=by
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      rw[← WittVector.constantCoeff_apply,map_sub,map_one,map_pow,map_natCast,
        CharP.cast_eq_zero,zero_pow (Nat.succ_ne_zero c),sub_zero]
      exact one_ne_zero
    have h1:=he (Submodule.Quotient.mk m)
    have h2:(1- (p:Wk p k)^ (c+ 1))• ((p:Wk p k)^ a •
        (Submodule.Quotient.mk m:X.M⧸ U))=0:=by
      rw[sub_smul,one_smul,smul_smul,← pow_add,add_comm (c+ 1) a,← add_assoc,← h1,
        sub_self]
    rw[hu.smul_eq_zero,← Submodule.Quotient.mk_smul,qja] at h2
    exact h2
  obtain ⟨a,b,hab,he⟩:=Finite.exists_ne_map_eq_of_infinite
    (fun j:ℕ=>fun q:X.M⧸ U=>(p:Wk p k)^ j• q)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,key a b h fun q=>congrFun he q⟩
  · exact ⟨b,key b a h fun q=>(congrFun he q).symm⟩
lemma qg0 (X:FontaineTriple p k) (x:X.M)
 (h:∀ n:ℕ,∃ y:X.M,x=(p:Wk p k)^ n• y):x=0:=by
  by_contra hx
  obtain ⟨N,hNo,-,hNU⟩ :=
    X.isFontaineModule.exists_open_submodule _ (compl_singleton_mem_nhds (Ne.symm hx))
  obtain ⟨n,hn⟩:=qf6 X N hNo
  obtain ⟨y,rfl⟩:=h n
  exact hNU (hn y) rfl
lemma qf7 (a:Wk p k):∃ (c:k) (b:Wk p k),
 a=WittVector.teichmuller p c+ (p:Wk p k)* b:=by
  refine ⟨a.coeff 0,?_⟩
  have hd:WittVector.constantCoeff (a- WittVector.teichmuller p (a.coeff 0))=0:=by
    rw[map_sub,WittVector.constantCoeff_apply,WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero,sub_self]
  obtain ⟨b,hb⟩:∃ b,a- WittVector.teichmuller p (a.coeff 0)=(p:Wk p k)* b:=by
    by_cases h0:a- WittVector.teichmuller p (a.coeff 0)=0
    · exact ⟨0,by rw[h0,mul_zero]⟩
    obtain ⟨m,b,hb,he⟩:=WittVector.exists_eq_pow_p_mul _ h0
    rcases m with- | j
    · rw[pow_zero,one_mul] at he
      rw[he,WittVector.constantCoeff_apply] at hd
      exact absurd hd hb
    · exact ⟨(p:Wk p k)^ j* b,by rw[he,pow_succ',mul_assoc]⟩
  exact ⟨b,by rw[← hb]; ring⟩
lemma qdg (X:FontaineTriple p k) (m:X.M)
 (S:Submodule (Wk p k) X.M) (hS:∀ x,x∈ S↔ ∃ a:Wk p k,a• m=x) :
 IsClosed (S:Set X.M):=by
  classical
  have hCc:IsCompact (closure (S:Set X.M)):=isClosed_closure.isCompact
  have hstep:∀ y:X.M,∃ a:Wk p k,∃ y':X.M,
      y∈ closure (S:Set X.M)→ y'∈ closure (S:Set X.M) ∧
        y=a• m+ (p:Wk p k)• y':=by
    have hT:IsClosed (⋃ c:k,(fun z=>WittVector.teichmuller p c• m +
        (p:Wk p k)• z) '' closure (S:Set X.M)) :=
      isClosed_iUnion_of_finite fun c =>
        (hCc.image (continuous_const.add (continuous_const_smul _))).isClosed
    have hsub:=closure_minimal (s:=(S:Set X.M)) (fun z hz=>by
        obtain ⟨a,rfl⟩:=(hS z).1 hz
        obtain ⟨c,b,rfl⟩:=qf7 a
        refine Set.mem_iUnion.2 ⟨c,b• m,
          subset_closure ((hS _).2 ⟨b,rfl⟩),?_⟩
        simp only[add_smul,mul_smul]) hT
    intro y
    by_cases hy:y∈ closure (S:Set X.M)
    · obtain ⟨c,y',hy',hyy⟩:=Set.mem_iUnion.1 (hsub hy)
      exact ⟨WittVector.teichmuller p c,y',fun _=>⟨hy',hyy.symm⟩⟩
    · exact ⟨0,0,fun h=>absurd h hy⟩
  choose α β hαβ using hstep
  refine closure_subset_iff_isClosed.1 fun x hx=>?_
  have hmem:∀ n:ℕ,β^[n] x∈ closure (S:Set X.M):=by
    intro n
    induction n with
    | zero=>exact hx
    | succ n ih=>rw[qi6]; exact (hαβ _ ih).1
  let as:ℕ→ Wk p k:=fun n =>
    ∑ j∈ Finset.range n,(p:Wk p k)^ j* α (β^[j] x)
  have hx_eq:∀ n:ℕ,x=as n• m+ (p:Wk p k)^ n• β^[n] x:=by
    intro n
    induction n with
    | zero=>simp[as]
    | succ n ih =>
      have h2:=(hαβ _ (hmem n)).2
      have h3:as (n+ 1)=as n+ (p:Wk p k)^ n* α (β^[n] x) :=
        Finset.sum_range_succ _ _
      rw[h3,qi6]
      conv_lhs=>rw[ih,h2]
      module
  have hcau:∀ {i j:ℕ},i≤ j→ as i ≡ as j [SMOD ((Ideal.span {(p:Wk p k)})^ i •
      ⊤:Submodule (Wk p k) (Wk p k))]:=by
    intro i j hij
    rw[SModEq.sub_mem,Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      qjp]
    induction j,hij using Nat.le_induction with
    | base=>exact ⟨0,by rw[sub_self,zero_mul]⟩
    | succ j hij ih =>
      obtain ⟨c,hc⟩:=ih
      refine ⟨c- (p:Wk p k)^ (j- i)* α (β^[j] x),?_⟩
      have h3:as (j+ 1)=as j+ (p:Wk p k)^ j* α (β^[j] x) :=
        Finset.sum_range_succ _ _
      have h4:(p:Wk p k)^ j=(p:Wk p k)^ (j- i) *
          (p:Wk p k)^ i:=by
        rw[← pow_add,Nat.sub_add_cancel hij]
      rw[h3,h4,sub_mul,hc]
      ring
  obtain ⟨a,ha⟩:=IsPrecomplete.prec (inferInstance :
    IsPrecomplete (Ideal.span {(p:Wk p k)}) (Wk p k)) hcau
  have hxa:x- a• m=0:=by
    apply qg0 X
    intro n
    have hn:=SModEq.sub_mem.1 (ha n)
    rw[Ideal.smul_eq_mul,Ideal.mul_top,Ideal.span_singleton_pow,
      qjp] at hn
    obtain ⟨c,hc⟩:=hn
    refine ⟨c• m+ β^[n] x,?_⟩
    have ha':a=as n- c* (p:Wk p k)^ n:=by rw[hc]; ring
    conv_lhs=>rw[hx_eq n,ha']
    module
  rw[sub_eq_zero] at hxa
  rw[hxa]
  exact (hS _).2 ⟨a,rfl⟩
lemma qdo (X:FontaineTriple p k) (S:Submodule (Wk p k) X.M)
 (hS:S.FG):IsCompact (S:Set X.M):=by
  classical
  obtain ⟨s,rfl⟩:=hS
  refine Finset.induction_on s ?_ ?_
  · rw[Finset.coe_empty,Submodule.span_empty,Submodule.bot_coe]
    exact isCompact_singleton
  · intro a s _ ih
    rw[Finset.coe_insert,Submodule.span_insert,Submodule.coe_sup]
    exact (qdg X a _ fun _=>Submodule.mem_span_singleton).isCompact.add ih
lemma qcd {M:Type*} [AddCommGroup M] [Module (Wk p k) M] (F:M →+ M)
 (N:Submodule (Wk p k) M) (hF:∀ m∈ N,F m∈ N) (n:ℕ) (m:N) :
 (((qal F N hF)^[n] m:N):M)=F^[n] m:=by
  induction n generalizing m with
  | zero=>rfl
  | succ n ih=>rw[qi8,qi8,ih]; rfl
lemma qc2 (X:FontaineTriple p k) (n:ℕ) (m:X.M) :
 (X.F)^[n] ((p:Wk p k)• m)=(p:Wk p k)• (X.F)^[n] m:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw[qi6,qi6,ih,
      X.isFontaineModule.map_smul,map_natCast]
variable {X Y:FontaineTriple p k} (f:X⟶ Y)
def qa0 (N:Submodule (Wk p k) X.M):Prop :=
  (∀ n∈ N,X.F n∈ N)∧ (∀ n∈ N,∃ n'∈ N,X.F n'=(p:Wk p k)• n) ∧
    (∀ n∈ N,fM f n=0)∧ ∀ n∈ N,∃ l,fL f l=0∧ ∃ n'∈ N,n=X.r l+ X.F n'
def krS:Submodule (Wk p k) X.M :=
  ⨆ N:{N:Submodule (Wk p k) X.M // qa0 f N},N.1
lemma qcn {N:Submodule (Wk p k) X.M} (h:qa0 f N):N≤ krS f :=
  le_iSup (fun N:{N:Submodule (Wk p k) X.M // qa0 f N}=>N.1) ⟨N,h⟩
lemma qb0:qa0 f (krS f):=by
  have hi:∀ {C:X.M→ Prop},(∀ N,qa0 f N→ ∀ x∈ N,C x)→ C 0 →
      (∀ x y,C x→ C y→ C (x+ y))→ ∀ n∈ krS f,C n:=fun {C} h h0 ha n hn =>
    Submodule.iSup_induction (fun N:{N:Submodule (Wk p k) X.M // qa0 f N}=>N.1)
      (motive:=C) hn (fun N=>h N.1 N.2) h0 ha
  refine ⟨?_,?_,?_,?_⟩
  · refine hi (fun N hN x hx=>qcn f hN (hN.1 x hx)) ?_ ?_
    · rw[map_zero]; exact zero_mem _
    · intro x y hx hy; rw[map_add]; exact add_mem hx hy
  · refine hi (fun N hN x hx=>?_) ⟨0,zero_mem _,by rw[map_zero,smul_zero]⟩ ?_
    · obtain ⟨n',hn',h⟩:=hN.2.1 x hx
      exact ⟨n',qcn f hN hn',h⟩
    · rintro x y ⟨a,ha,hax⟩ ⟨b,hb,hby⟩
      exact ⟨a+ b,add_mem ha hb,by rw[map_add,hax,hby,smul_add]⟩
  · refine hi (fun N hN=>hN.2.2.1) (map_zero _) ?_
    intro x y hx hy; rw[map_add,hx,hy,add_zero]
  · refine hi (fun N hN x hx=>?_)
      ⟨0,map_zero _,0,zero_mem _,by rw[map_zero,map_zero,add_zero]⟩ ?_
    · obtain ⟨l,hl,n',hn',h⟩:=hN.2.2.2 x hx
      exact ⟨l,hl,n',qcn f hN hn',h⟩
    · rintro x y ⟨l,hl,a,ha,rfl⟩ ⟨l',hl',b,hb,rfl⟩
      exact ⟨l+ l',by rw[map_add,hl,hl',add_zero],a+ b,add_mem ha hb,
        by rw[map_add,map_add]; abel⟩
def krN:Submodule (Wk p k) X.M:=(krS f).topologicalClosure
lemma qcf:krS f≤ krN f:=Submodule.le_topologicalClosure _
lemma qaq:IsClosed (krN f:Set X.M):=Submodule.isClosed_topologicalClosure _
lemma qb1:(krN f:Set X.M)=closure (krS f:Set X.M) :=
  Submodule.topologicalClosure_coe _
lemma qdp {N:Submodule (Wk p k) X.M} (h:qa0 f N):N≤ krN f :=
  (qcn f h).trans (qcf f)
lemma qaf:∀ n∈ krN f,X.F n∈ krN f:=by
  intro n hn
  rw[← qjo,qb1] at hn ⊢
  exact map_mem_closure X.isFontaineModule.continuous hn fun x hx=>(qb0 f).1 x hx
lemma qei:∀ n∈ krN f,fM f n=0:=by
  have hc:IsClosed {n:X.M | fM f n=0}:=isClosed_eq (qab f) continuous_const
  have hs:(krN f:Set X.M)⊆ {n | fM f n=0}:=by
    rw[qb1]; exact closure_minimal (fun x hx=>(qb0 f).2.2.1 x hx) hc
  exact fun n hn=>hs hn
lemma qco:∀ n∈ krN f,∃ n'∈ krN f,X.F n'=(p:Wk p k)• n:=by
  have hcpt:IsCompact (X.F '' (krN f:Set X.M)) :=
    (qaq f).isCompact.image X.isFontaineModule.continuous
  intro n hn
  have h1:(p:Wk p k)• n∈ closure (X.F '' (krN f:Set X.M)):=by
    rw[← qjo,qb1] at hn
    refine map_mem_closure (qcc X _) hn ?_
    intro x hx
    obtain ⟨x',hx',h⟩:=(qb0 f).2.1 x hx
    exact ⟨x',qcf f hx',h⟩
  rw[hcpt.isClosed.closure_eq] at h1
  obtain ⟨n',hn',h⟩:=h1
  exact ⟨n',hn',h⟩
lemma qa1:∀ n∈ krN f,∃ l,fL f l=0∧ ∃ n'∈ krN f,n=X.r l+ X.F n':=by
  have hT:IsCompact (X.r '' {l | fL f l=0}+ X.F '' (krN f:Set X.M)):=by
    have h:=qdo X _ ((IsNoetherian.noetherian (LinearMap.ker (fL f))).map X.r)
    exact IsCompact.add h ((qaq f).isCompact.image X.isFontaineModule.continuous)
  have hsub:(krN f:Set X.M)⊆ X.r '' {l | fL f l=0}+ X.F '' (krN f:Set X.M):=by
    rw[qb1]
    refine closure_minimal ?_ hT.isClosed
    intro x hx
    obtain ⟨l,hl,n',hn',rfl⟩:=(qb0 f).2.2.2 x hx
    exact Set.add_mem_add ⟨l,hl,rfl⟩ ⟨n',qcf f hn',rfl⟩
  intro n hn
  obtain ⟨_,⟨l,hl,rfl⟩,_,⟨n',hn',rfl⟩,hab⟩:=Set.mem_add.1 (hsub hn)
  exact ⟨l,hl,n',hn',hab.symm⟩
lemma qfe (i:ℕ) {n:X.M} (hn:n∈ krN f):(X.F)^[i] n∈ krN f:=by
  induction i with
  | zero=>exact hn
  | succ i ih=>rw[qi6]; exact qaf f _ ih
lemma qf8 {l':X.L} (hl':fL f l'=0)
 (hm:∃ m∈ krN f,X.F m=(p:Wk p k)• X.r l'):X.r l'∈ krN f:=by
  obtain ⟨m,hmN,hmF⟩:=hm
  let N':Submodule (Wk p k) X.M:=Submodule.span (Wk p k)
    ((krN f:Set X.M) ∪ Set.range fun i:ℕ=>(X.F)^[i] (X.r l'))
  have hK:∀ x∈ krN f,x∈ N':=fun x hx=>Submodule.subset_span (Or.inl hx)
  have hI:∀ i:ℕ,(X.F)^[i] (X.r l')∈ N':=fun i =>
    Submodule.subset_span (Or.inr ⟨i,rfl⟩)
  have hN':qa0 f N':=by
    refine ⟨fun x hx=>?_,fun x hx=>?_,fun x hx=>?_,fun x hx=>?_⟩
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro x (hx | ⟨i,rfl⟩)
        · exact hK _ (qaf f x hx)
        · rw[← qi6 X.F]; exact hI _
      · rw[map_zero]; exact zero_mem _
      · intro x y _ _ hx hy; rw[map_add]; exact add_mem hx hy
      · intro a x _ hx; rw[X.isFontaineModule.map_smul]; exact N'.smul_mem _ hx
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro x (hx | ⟨i,rfl⟩)
        · obtain ⟨n',hn',h⟩:=qco f x hx
          exact ⟨n',hK _ hn',h⟩
        · refine ⟨(X.F)^[i] m,hK _ (qfe f i hmN),?_⟩
          rw[← qi6 X.F,qi8,hmF,
            qc2]
      · exact ⟨0,zero_mem _,by rw[map_zero,smul_zero]⟩
      · rintro x y _ _ ⟨a,ha,hax⟩ ⟨b,hb,hby⟩
        exact ⟨a+ b,add_mem ha hb,by rw[map_add,hax,hby,smul_add]⟩
      · rintro a x _ ⟨n',hn',h⟩
        obtain ⟨b,hb⟩:=qT a
        exact ⟨b• n',N'.smul_mem b hn',by rw[X.isFontaineModule.map_smul,hb,h,smul_comm]⟩
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro x (hx | ⟨i,rfl⟩)
        · exact qei f x hx
        · rw[qcz,qM,hl',map_zero]
          exact qjr (map_zero Y.F) i
      · exact map_zero _
      · intro x y _ _ hx hy; rw[map_add,hx,hy,add_zero]
      · intro a x _ hx; rw[map_smul,hx,smul_zero]
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro x (hx | ⟨i,rfl⟩)
        · obtain ⟨l,hl,n',hn',h⟩:=qa1 f x hx
          exact ⟨l,hl,n',hK _ hn',h⟩
        · rcases i with- | j
          · exact ⟨l',hl',0,zero_mem _,by
              show (X.F)^[0] (X.r l')=X.r l'+ X.F 0
              rw[map_zero,add_zero,Function.iterate_zero_apply]⟩
          · exact ⟨0,map_zero _,(X.F)^[j] (X.r l'),hI j,
              by
                show (X.F)^[j+ 1] (X.r l')=X.r 0+ X.F ((X.F)^[j] (X.r l'))
                rw[map_zero,zero_add,qi6]⟩
      · exact ⟨0,map_zero _,0,zero_mem _,by rw[map_zero,map_zero,add_zero]⟩
      · rintro x y _ _ ⟨l,hl,a,ha,rfl⟩ ⟨l₂,hl₂,b,hb,rfl⟩
        exact ⟨l+ l₂,by rw[map_add,hl,hl₂,add_zero],a+ b,add_mem ha hb,
          by rw[map_add,map_add]; abel⟩
      · rintro a x _ ⟨l,hl,n',hn',rfl⟩
        obtain ⟨b,hb⟩:=qT a
        exact ⟨a• l,by rw[map_smul,hl,smul_zero],b• n',N'.smul_mem b hn',
          by rw[smul_add,map_smul,X.isFontaineModule.map_smul,hb]⟩
  exact qdp f hN' (hI 0)
def krL:Submodule (Wk p k) X.L:=LinearMap.ker (fL f)⊓ (krN f).comap X.r
def krK:FontaineTriple p k where
  L:=↥(krL f)
  M:=↥(krN f)
  F:=qal X.F (krN f) (qaf f)
  isFontaineModule :=
    qE (IsFontaineModule.pre X.isFontaineModule) (krN f) (qaq f)
      (qaf f) (qco f)
  r:=X.r.restrict fun _ hl=>(qjb.1 hl).2
  r_injective:=by
    rintro ⟨l,hl⟩ ⟨m,hm⟩ h
    have h':X.r l=X.F m:=congrArg Subtype.val h
    obtain ⟨l',rfl⟩:=X.r_injective l m h'
    have hl1:fL f l'=0:=by
      have h0:=qi7.1 (qjb.1 hl).1
      rw[map_smul] at h0
      exact qA h0
    refine ⟨⟨l',qjb.2 ⟨qi7.2 hl1,?_⟩⟩,rfl⟩
    exact qf8 f hl1 ⟨m,hm,h'.symm.trans (map_smul X.r _ _)⟩
  r_surjective:=by
    rintro ⟨m,hm⟩
    obtain ⟨l,hl,n',hn',h⟩:=qa1 f m hm
    have hrl:X.r l∈ krN f:=by
      have h2:X.r l=m- X.F n':=by rw[h,add_sub_cancel_right]
      rw[h2]; exact sub_mem hm (qaf f n' hn')
    exact ⟨⟨l,qjb.2 ⟨qi7.2 hl,hrl⟩⟩,⟨n',hn'⟩,Subtype.ext h⟩
def qej:krK f⟶ X :=
  qK (X:=krK f) (krL f).subtype (krN f).subtype continuous_subtype_val
    (fun _=>rfl) (fun _=>rfl)
lemma qbn:qej f≫ f=0 :=
  qh (fun l=>qi7.1 (qjb.1 l.2).1) (fun m=>qei f m.1 m.2)
lemma qbh {Z:FontaineTriple p k} (t:Z⟶ X) (ht:t≫ f=0) :
 LinearMap.range (fM t)≤ krN f:=by
  apply qdp
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨m,rfl⟩; exact ⟨Z.F m,qD t m⟩
  · rintro _ ⟨m,rfl⟩
    obtain ⟨m',hm'⟩:=Z.isFontaineModule.p_smul_mem m
    exact ⟨fM t m',⟨m',rfl⟩,by rw[← qD,hm',map_smul]⟩
  · rintro _ ⟨m,rfl⟩; exact congrArg (fun φ:Z⟶ Y=>fM φ m) ht
  · rintro _ ⟨m,rfl⟩
    obtain ⟨l,m',rfl⟩:=Z.r_surjective m
    refine ⟨fL t l,congrArg (fun φ:Z⟶ Y=>fL φ l) ht,fM t m',⟨m',rfl⟩,?_⟩
    rw[map_add,qM,qD]
lemma qcp {Z:FontaineTriple p k} (t:Z⟶ X) (ht:t≫ f=0) (l:Z.L) :
 fL t l∈ krL f:=by
  refine qjb.2 ⟨qi7.2 (congrArg (fun φ:Z⟶ Y=>fL φ l) ht),?_⟩
  rw[Submodule.mem_comap,← qM]
  exact qbh f t ht ⟨_,rfl⟩
def qa8 {Z:FontaineTriple p k} (t:Z⟶ X) (ht:t≫ f=0) :
 Z⟶ krK f :=
  qK (Y:=krK f) (LinearMap.codRestrict (krL f) (fL t) (qcp f t ht))
    (LinearMap.codRestrict (krN f) (fM t) fun m=>qbh f t ht ⟨m,rfl⟩)
    ((qab t).subtype_mk _) (fun m=>Subtype.ext (qD t m))
    (fun l=>Subtype.ext (qM t l))
def qda:IsLimit (KernelFork.ofι (qej f) (qbn f)) :=
  KernelFork.IsLimit.ofι _ _ (fun t ht=>qa8 f t ht)
    (fun _ _=>qh (fun _=>rfl) (fun _=>rfl))
    (fun _ _ m hm=>qh (fun l=>Subtype.ext (congrArg (fun φ=>fL φ l) hm))
      (fun x=>Subtype.ext (congrArg (fun φ=>fM φ x) hm)))
lemma qcg (hX:isConnected p k X):isConnected p k (krK f):=by
  intro U hU
  obtain ⟨t,ht,hts⟩:=(mem_nhds_subtype (krN f:Set X.M) 0 (show Set (krN f) from U)).1 hU
  obtain ⟨n,hn⟩:=hX t ht
  refine ⟨n,fun m=>hts ?_⟩
  show ((qal X.F (krN f) (qaf f))^[n] m:X.M)∈ t
  exact (congrArg (·∈ t) (qcd X.F (krN f) (qaf f) n m)).mpr (hn m.1)
lemma qek {Z W:FontaineTriple p k} (e:Z ≅ W) (hW:isConnected p k W) :
 isConnected p k Z:=by
  intro U hU
  have hU':fM e.inv ⁻¹' U∈ 𝓝 (0:W.M) :=
    (qab e.inv).continuousAt.preimage_mem_nhds (by rw[map_zero]; exact hU)
  obtain ⟨n,hn⟩:=hW _ hU'
  refine ⟨n,fun m=>?_⟩
  have h3:=hn (fM e.hom m)
  rw[Set.mem_preimage,← qcz,← qak,e.hom_inv_id,qhn,qjk] at h3
  exact h3
lemma qbo:HasKernels (FontaineTriple p k) :=
  ⟨fun f=>HasLimit.mk ⟨_,qda f⟩⟩
lemma qff:(isConnected p k).IsClosedUnderKernels :=
  ⟨by
    rintro _ ⟨f,c,hc,hf⟩
    exact qek (hc.conePointUniqueUpToIso (qda f)) (qcg f hf.1)⟩
lemma qb8:HasKernels (isConnected p k).FullSubcategory:=by
  haveI:=qbo (p:=p) (k:=k)
  haveI:=qff (p:=p) (k:=k)
  infer_instance
end B2
noncomputable section B2C
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
variable {X Y:FontaineTriple p k} (f:X⟶ Y)
def qan:Submodule (Wk p k) Y.L where
  carrier:={l | ∃ n:ℕ,(p:Wk p k)^ n• l∈ LinearMap.range (fL f)}
  zero_mem':=⟨0,by rw[smul_zero]; exact zero_mem _⟩
  add_mem':=by
    rintro a b ⟨n,hn⟩ ⟨n',hn'⟩
    refine ⟨n+ n',?_⟩
    have e:(p:Wk p k)^ (n+ n')• (a+ b) =
        (p:Wk p k)^ n'• ((p:Wk p k)^ n• a) +
          (p:Wk p k)^ n• ((p:Wk p k)^ n'• b):=by
      rw[smul_add,smul_smul,smul_smul,← pow_add,← pow_add,add_comm n' n]
    rw[e]
    exact add_mem (qjl _ _ hn) (qjl _ _ hn')
  smul_mem':=by
    rintro c l ⟨n,hn⟩
    exact ⟨n,by rw[smul_comm]; exact qjl _ _ hn⟩
lemma qad {l:Y.L} :
 l∈ qan f↔ ∃ n:ℕ,(p:Wk p k)^ n• l∈ LinearMap.range (fL f):=Iff.rfl
def qV:Type u:=Y.L⧸ qan f
instance qia:AddCommGroup (qV f):=inferInstanceAs (AddCommGroup (Y.L⧸ qan f))
instance qib:Module (Wk p k) (qV f) :=
  inferInstanceAs (Module (Wk p k) (Y.L⧸ qan f))
def qQ:Y.L →ₗ[Wk p k] qV f:=(qan f).mkQ
lemma qar:Function.Surjective (qQ f):=(qan f).mkQ_surjective
lemma qR {l:Y.L}:qQ f l=0↔ l∈ qan f :=
  qja _
lemma qf9 (x:X.L):qQ f (fL f x)=0 :=
  (qR f).2 ((qad f).2 ⟨0,by rw[pow_zero,one_smul]; exact ⟨x,rfl⟩⟩)
instance qfg:Module.Finite (Wk p k) (qV f) :=
  Module.Finite.of_surjective (qQ f) (qar f)
instance qga:Module.IsTorsionFree (Wk p k) (qV f):=by
  rw[Module.isTorsionFree_iff_smul_eq_zero]
  intro r x h
  by_cases hr:r=0
  · exact Or.inl hr
  right
  obtain ⟨l,rfl⟩:=qar f x
  rw[← map_smul,qR,qad] at h
  rw[qR,qad]
  obtain ⟨n,hn⟩:=h
  obtain ⟨m,u,rfl⟩:=WittVector.exists_eq_pow_p_mul' r hr
  refine ⟨n+ m,?_⟩
  have hu:((u⁻¹:(Wk p k)ˣ):Wk p k)* (u:Wk p k)=1 :=
    Units.inv_mul u
  have e:(p:Wk p k)^ (n+ m)• l=((u⁻¹:(Wk p k)ˣ):Wk p k) •
      ((p:Wk p k)^ n• (((p:Wk p k)^ m* u)• l)):=by
    rw[smul_smul,smul_smul]
    congr 1
    linear_combination (-((p:Wk p k)^ n* (p:Wk p k)^ m))* hu
  rw[e]
  exact qjl _ _ hn
instance qh2:Module.Free (Wk p k) (qV f) :=
  qjn
def qel:Set (Submodule (Wk p k) Y.M) :=
  {N | LinearMap.range (fM f)≤ N∧ (∀ l∈ qan f,Y.r l∈ N)∧ (∀ m∈ N,Y.F m∈ N) ∧
    ∀ m,Y.F m∈ N→ m∈ N}
def kcS:Submodule (Wk p k) Y.M:=sInf (qel f)
lemma qas {m:Y.M}:m∈ kcS f↔ ∀ N∈ qel f,m∈ N:=Submodule.mem_sInf
lemma qgb (x:X.M):fM f x∈ kcS f:=(qas f).2 fun _ hN=>hN.1 ⟨x,rfl⟩
lemma qgc {l:Y.L} (hl:l∈ qan f):Y.r l∈ kcS f :=
  (qas f).2 fun _ hN=>hN.2.1 l hl
lemma qgd {m:Y.M} (hm:m∈ kcS f):Y.F m∈ kcS f :=
  (qas f).2 fun N hN=>hN.2.2.1 m ((qas f).1 hm N hN)
lemma qge {m:Y.M} (hm:Y.F m∈ kcS f):m∈ kcS f :=
  (qas f).2 fun N hN=>hN.2.2.2 m ((qas f).1 hm N hN)
def qS:Type u:=Y.M⧸ kcS f
instance qic:AddCommGroup (qS f):=inferInstanceAs (AddCommGroup (Y.M⧸ kcS f))
instance qid:Module (Wk p k) (qS f) :=
  inferInstanceAs (Module (Wk p k) (Y.M⧸ kcS f))
def qN:Y.M →ₗ[Wk p k] qS f:=(kcS f).mkQ
lemma qG:Function.Surjective (qN f):=(kcS f).mkQ_surjective
lemma qv {m:Y.M}:qN f m=0↔ m∈ kcS f :=
  qja _
lemma qgf (m:X.M):qN f (fM f m)=0:=(qv f).2 (qgb f m)
def qdj (Y:FontaineTriple p k) :
 Y.M →ₛₗ[(WittVector.frobenius:Wk p k →+* Wk p k)] Y.M where
  toFun:=Y.F
  map_add':=map_add Y.F
  map_smul':=Y.isFontaineModule.map_smul
def qew :
 qS f →ₛₗ[(WittVector.frobenius:Wk p k →+* Wk p k)] qS f :=
  Submodule.mapQ (kcS f) (kcS f) (qdj Y) fun _ hm=>qgd f hm
def qbp:qS f →+ qS f:=(qew f).toAddMonoidHom
lemma qa9 (m:Y.M):qbp f (qN f m)=qN f (Y.F m):=rfl
lemma qex (a:Wk p k) (m:qS f) :
 qbp f (a• m)=WittVector.frobenius a• qbp f m :=
  (qew f).map_smulₛₗ a m
lemma qfh:Function.Injective (qbp f):=by
  intro x y h
  obtain ⟨a,rfl⟩:=qG f x
  obtain ⟨b,rfl⟩:=qG f y
  rw[qa9,qa9,← sub_eq_zero,← map_sub,← map_sub,qv] at h
  rw[← sub_eq_zero,← map_sub,qv]
  exact qge f h
lemma qg1 (m:qS f):∃ m',qbp f m'=(p:Wk p k)• m:=by
  obtain ⟨a,rfl⟩:=qG f m
  obtain ⟨a',ha'⟩:=Y.isFontaineModule.p_smul_mem a
  exact ⟨qN f a',by rw[qa9,ha',map_smul]⟩
def qdq:qV f →ₗ[Wk p k] qS f :=
  (qan f).liftQ (qN f∘ₗ Y.r) fun l hl=>by
    rw[qi7,qje,qv]
    exact qgc f hl
lemma qd6 (l:Y.L):qdq f (qQ f l)=qN f (Y.r l):=rfl
lemma qg2 (m:qS f):∃ (l:qV f) (m':qS f),m=qdq f l+ qbp f m':=by
  obtain ⟨a,rfl⟩:=qG f m
  obtain ⟨l,m',rfl⟩:=Y.r_surjective a
  exact ⟨qQ f l,qN f m',by rw[map_add,qd6,qa9]⟩
lemma qau {L:Type*} [AddCommGroup L] [Module (Wk p k) L]
 [Module.Free (Wk p k) L] (n:ℕ) {y:L}
 (h:(p:Wk p k)^ n• y=0):y=0:=by
  induction n generalizing y with
  | zero=>rwa[pow_zero,one_smul] at h
  | succ n ih=>rw[pow_succ,mul_smul] at h; exact qA (ih h)
variable {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0)
include ht
lemma qd7:qan f≤ LinearMap.ker (fL t):=by
  intro l hl
  obtain ⟨n,x,hx⟩:=(qad f).1 hl
  have h1:(p:Wk p k)^ n• fL t l=0:=by
    rw[← map_smul,← hx]
    exact congrArg (fun φ:X⟶ T=>fL φ x) ht
  exact qi7.2 (qau n h1)
lemma qg3:kcS f≤ LinearMap.ker (fM t):=by
  refine sInf_le ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact congrArg (fun φ:X⟶ T=>fM φ x) ht
  · intro l hl
    rw[qi7,qM,qi7.1 (qd7 f t ht hl),map_zero]
  · intro m hm
    rw[qi7,qD,qi7.1 hm,map_zero]
  · intro m hm
    rw[qi7,qD] at hm
    rw[qi7]
    exact T.isFontaineModule.injective (hm.trans (map_zero T.F).symm)
def qfi:qV f →ₗ[Wk p k] T.L:=(qan f).liftQ (fL t) (qd7 f t ht)
lemma qgg (l:Y.L):qfi f t ht (qQ f l)=fL t l:=rfl
def qdr:qS f →ₗ[Wk p k] T.M:=(kcS f).liftQ (fM t) (qg3 f t ht)
lemma qc3 (m:Y.M):qdr f t ht (qN f m)=fM t m:=rfl
lemma qgh (l:qV f):qdr f t ht (qdq f l)=T.r (qfi f t ht l):=by
  obtain ⟨l,rfl⟩:=qar f l
  rw[qd6,qc3,qgg,qM]
lemma qgi (m:qS f):qdr f t ht (qbp f m)=T.F (qdr f t ht m):=by
  obtain ⟨m,rfl⟩:=qG f m
  rw[qa9,qc3,qc3,qD]
end B2C
noncomputable section B4E
section Tw
variable {A:Type u} [CommRing A]
def qa5 (τ:A →+* A):ℕ→ A →+* A
  | 0=>RingHom.id A
  | i+ 1=>(qa5 τ i).comp τ
def e_P (_:A →+* A) (N:Type u) [AddCommGroup N]:Type u:=ℕ →₀ N
variable (τ:A →+* A) {N:Type u} [AddCommGroup N]
instance qip:AddCommGroup (e_P τ N):=inferInstanceAs (AddCommGroup (ℕ →₀ N))
def qc (i:ℕ):e_P τ N →+ N:=Finsupp.applyAddHom (ι:=ℕ) (M:=N) i
lemma qL {x y:e_P τ N} (h:∀ i,qc τ i x=qc τ i y):x=y :=
  Finsupp.ext (α:=ℕ) (M:=N) h
def qe (i:ℕ):N →+ e_P τ N:=Finsupp.singleAddHom (ι:=ℕ) (M:=N) i
lemma qO (i j:ℕ) (n:N):qc τ i (qe τ j n)=if j=i then n else 0 :=
  Finsupp.single_apply (α:=ℕ) (M:=N)
lemma qhp {C:e_P τ N→ Prop} (h0:C 0) (ha:∀ x y,C x→ C y→ C (x+ y))
 (hs:∀ i n,C (qe τ i n)) (x:e_P τ N):C x :=
  Finsupp.induction_linear (motive:=C) x h0 ha hs
lemma qav {M:Type u} [AddCommGroup M] {f g:e_P τ N →+ M}
 (h:∀ i n,f (qe τ i n)=g (qe τ i n)) (x:e_P τ N):f x=g x :=
  qhp τ (C:=fun x=>f x=g x) (by rw[map_zero,map_zero])
    (fun x y hx hy=>by rw[map_add,map_add,hx,hy]) h x
def qr:e_P τ N →+ e_P τ N:=Finsupp.mapDomain.addMonoidHom (M:=N) Nat.succ
lemma qb2 (i:ℕ) (n:N):qr τ (qe τ i n)=qe τ (i+ 1) n :=
  Finsupp.mapDomain_single (M:=N) (f:=Nat.succ)
lemma qs (x:e_P τ N):qc τ 0 (qr τ x)=0 :=
  qav τ (f:=(qc τ 0).comp (qr τ)) (g:=0) (fun i n=>by
    show qc τ 0 (qr τ (qe τ i n))=0
    rw[qb2,qO,if_neg (Nat.succ_ne_zero i)]) x
lemma qt (i:ℕ) (x:e_P τ N) :
 qc τ (i+ 1) (qr τ x)=qc τ i x :=
  qav τ (f:=(qc τ (i+ 1)).comp (qr τ)) (g:=qc τ i) (fun j n=>by
    show qc τ (i+ 1) (qr τ (qe τ j n))=qc τ i (qe τ j n)
    rw[qb2,qO,qO]
    simp only[Nat.add_right_cancel_iff]) x
def qbq (x:e_P τ N):e_P τ N :=
  Finsupp.comapDomain (M:=N) Nat.succ x Nat.succ_injective.injOn
lemma qgj (i:ℕ) (x:e_P τ N):qc τ i (qbq τ x)=qc τ (i+ 1) x:=rfl
lemma qch (x:e_P τ N) :
 x=qe τ 0 (qc τ 0 x)+ qr τ (qbq τ x):=by
  refine qL τ fun i=>?_
  rw[map_add,qO]
  cases i with
  | zero=>rw[if_pos rfl,qs,add_zero]
  | succ i=>rw[if_neg (Nat.succ_ne_zero i).symm,qt,qgj,zero_add]
variable [Module A N]
instance qie:SMul A (e_P τ N) where
  smul a x:=Finsupp.onFinset (M:=N) (Finsupp.support (α:=ℕ) (M:=N) x)
    (fun i=>qa5 τ i a• qc τ i x) fun i h=>by
      refine Finsupp.mem_support_iff.2 fun h0=>h ?_
      have h1:qc τ i x=0:=h0
      rw[h1,smul_zero]
lemma qw (i:ℕ) (a:A) (x:e_P τ N) :
 qc τ i (a• x)=qa5 τ i a• qc τ i x:=rfl
instance qiq:Module A (e_P τ N) where
  one_smul x:=qL τ fun i=>by simp only[qw,map_one,one_smul]
  mul_smul a b x:=qL τ fun i=>by simp only[qw,map_mul,mul_smul]
  smul_zero a:=qL τ fun i=>by simp only[qw,map_zero,smul_zero]
  smul_add a x y:=qL τ fun i=>by simp only[qw,map_add,smul_add]
  add_smul a b x:=qL τ fun i=>by simp only[qw,map_add,add_smul]
  zero_smul x:=qL τ fun i=>by simp only[qw,map_zero,zero_smul]
lemma qdb (i:ℕ) (a:A) (n:N) :
 a• qe τ i n=qe τ i (qa5 τ i a• n):=by
  refine qL τ fun j=>?_
  rw[qw,qO,qO]
  by_cases h:i=j
  · rw[if_pos h,if_pos h,h]
  · rw[if_neg h,if_neg h,smul_zero]
lemma qey {σ:A →+* A} (h:∀ a,τ (σ a)=a) (a:A) (x:e_P τ N) :
 qr τ (a• x)=σ a• qr τ x:=by
  refine qL τ fun i=>?_
  rw[qw]
  cases i with
  | zero=>rw[qs,qs,smul_zero]
  | succ i =>
    have e:qa5 τ (i+ 1) (σ a)=qa5 τ i (τ (σ a)):=rfl
    rw[qt,qt,qw,e,h]
def qW {N':Type u} [AddCommGroup N'] [Module A N'] (g:N →ₗ[A] N') :
 e_P τ N →ₗ[A] e_P τ N' where
  toFun x:=Finsupp.mapRange (α:=ℕ) (M:=N) (N:=N') g (map_zero g) x
  map_add' x y:=qL τ fun i=>map_add g (qc τ i x) (qc τ i y)
  map_smul' a x:=qL τ fun i=>map_smul g (qa5 τ i a) (qc τ i x)
lemma qba {N':Type u} [AddCommGroup N'] [Module A N'] (g:N →ₗ[A] N') (i:ℕ)
 (x:e_P τ N):qc τ i (qW τ g x)=g (qc τ i x):=rfl
lemma qd8 {N':Type u} [AddCommGroup N'] [Module A N'] (g:N →ₗ[A] N') (i:ℕ)
 (n:N):qW τ g (qe τ i n)=qe τ i (g n):=by
  refine qL τ fun j=>?_
  rw[qba,qO,qO]
  by_cases h:i=j
  · rw[if_pos h,if_pos h]
  · rw[if_neg h,if_neg h,map_zero]
lemma qd9 {N':Type u} [AddCommGroup N'] [Module A N'] (g:N →ₗ[A] N')
 (x:e_P τ N):qW τ g (qr τ x)=qr τ (qW τ g x):=by
  refine qL τ fun i=>?_
  rw[qba]
  cases i with
  | zero=>rw[qs,qs,map_zero]
  | succ i=>rw[qt,qt,qba]
section Sum
variable {M:Type u} [AddCommGroup M]
def qao (F:M →+ M):ℕ→ M →+ M
  | 0=>AddMonoidHom.id M
  | i+ 1=>F.comp (qao F i)
lemma qbr (F:M →+ M) (m:M):qao F 0 m=m:=rfl
lemma qag (F:M →+ M) (i:ℕ) (m:M):qao F (i+ 1) m=F (qao F i m):=rfl
variable [Module A M] {τ}
lemma qez {σ:A →+* A} (h:∀ a,σ (τ a)=a) {F:M →+ M}
 (hF:∀ (a:A) (m:M),F (a• m)=σ a• F m) (i:ℕ) (a:A) (m:M) :
 qao F i (qa5 τ i a• m)=a• qao F i m:=by
  induction i generalizing a with
  | zero=>rfl
  | succ i ih =>
    have e:qa5 τ (i+ 1) a=qa5 τ i (τ a):=rfl
    rw[qag,qag,e,ih,hF,h]
variable (τ) in
def qz (F:M →+ M) (f:N →ₗ[A] M):e_P τ N →+ M :=
  Finsupp.liftAddHom (α:=ℕ) (M:=N) (N:=M) fun i=>(qao F i).comp f.toAddMonoidHom
lemma qH (F:M →+ M) (f:N →ₗ[A] M) (i:ℕ) (n:N) :
 qz τ F f (qe τ i n)=qao F i (f n) :=
  Finsupp.liftAddHom_apply_single (α:=ℕ) (M:=N) (N:=M)
    (fun i=>(qao F i).comp f.toAddMonoidHom) i n
def qP {σ:A →+* A} (h:∀ a,σ (τ a)=a) {F:M →+ M}
 (hF:∀ (a:A) (m:M),F (a• m)=σ a• F m) (f:N →ₗ[A] M):e_P τ N →ₗ[A] M where
  toFun:=qz τ F f
  map_add':=map_add _
  map_smul' a x:=by
    exact qav τ (f:=(qz τ F f).comp (DistribSMul.toAddMonoidHom _ a))
      (g:=(DistribSMul.toAddMonoidHom M a).comp (qz τ F f)) (fun i n=>by
        show qz τ F f (a• qe τ i n)=a• qz τ F f (qe τ i n)
        rw[qdb,qH,qH,map_smul,qez h hF]) x
variable {σ:A →+* A} (h:∀ a,σ (τ a)=a) {F:M →+ M}
  (hF:∀ (a:A) (m:M),F (a• m)=σ a• F m)
lemma qc4 (f:N →ₗ[A] M) (i:ℕ) (n:N) :
 qP h hF f (qe τ i n)=qao F i (f n):=qH F f i n
lemma qb3 (f:N →ₗ[A] M) (x:e_P τ N) :
 qP h hF f (qr τ x)=F (qP h hF f x) :=
  qav τ (f:=(qz τ F f).comp (qr τ)) (g:=F.comp (qz τ F f)) (fun i n=>by
    show qz τ F f (qr τ (qe τ i n))=F (qz τ F f (qe τ i n))
    rw[qb2,qH,qH,qag]) x
lemma qgk {N':Type u} [AddCommGroup N'] [Module A N'] (g:N →ₗ[A] N')
 (f:N' →ₗ[A] M) (x:e_P τ N) :
 qP h hF f (qW τ g x)=qP h hF (f∘ₗ g) x :=
  qav τ (f:=(qz τ F f).comp (qW τ g).toAddMonoidHom)
    (g:=qz τ F (f∘ₗ g)) (fun i n=>by
      show qz τ F f (qW τ g (qe τ i n))=_
      rw[qd8,qH,qH,qje]) x
end Sum
end Tw
structure qbs (A:Type u) [CommRing A] where
  σ:A →+* A
  τ:A →+* A
  στ:∀ a,σ (τ a)=a
  τσ:∀ a,τ (σ a)=a
  p:A
  σp:σ p=p
  M:Type u
  L:Type u
  [acgM:AddCommGroup M]
  [modM:Module A M]
  [acgL:AddCommGroup L]
  [modL:Module A L]
  F:M →+ M
  F_smul:∀ (a:A) (m:M),F (a• m)=σ a• F m
  F_inj:Function.Injective F
  F_p:∀ m,∃ m',F m'=p• m
  r:L →ₗ[A] M
  r_surj:∀ m,∃ l m',m=r l+ F m'
  L_tf:∀ l:L,p• l=0→ l=0
instance qh3 {A:Type u} [CommRing A] (X:qbs A):AddCommGroup X.M:=X.acgM
instance qh4 {A:Type u} [CommRing A] (X:qbs A):Module A X.M:=X.modM
instance qh5 {A:Type u} [CommRing A] (X:qbs A):AddCommGroup X.L:=X.acgL
instance qh6 {A:Type u} [CommRing A] (X:qbs A):Module A X.L:=X.modL
section Step
variable {A:Type u} [CommRing A] (X:qbs A)
def e_L:Submodule A X.L where
  carrier:={l | ∃ m,X.r l=X.F m}
  add_mem' {a b} ha hb:=by
    obtain ⟨m,hm⟩:=ha
    obtain ⟨n,hn⟩:=hb
    exact ⟨m+ n,by rw[map_add,map_add,hm,hn]⟩
  zero_mem':=⟨0,by rw[map_zero,map_zero]⟩
  smul_mem' a l hl:=by
    obtain ⟨m,hm⟩:=hl
    exact ⟨X.τ a• m,by rw[map_smul,hm,X.F_smul,X.στ]⟩
lemma qb4 {l:X.L}:l∈ e_L X↔ ∃ m,X.r l=X.F m:=Iff.rfl
def qf:X.L →ₗ[A] e_L X :=
  LinearMap.codRestrict (e_L X) (X.p• LinearMap.id) fun l=>by
    obtain ⟨m,hm⟩:=X.F_p (X.r l)
    refine (qb4 X).2 ⟨m,?_⟩
    rw[LinearMap.smul_apply,qjk,map_smul,hm]
lemma qdc (l:X.L):((qf X l:e_L X):X.L)=X.p• l:=rfl
lemma qbt (l:e_L X):qf X (l:X.L)=X.p• l:=Subtype.ext rfl
lemma qdd {l:X.L} (h:qf X l=0):l=0 :=
  X.L_tf l (by rw[← qdc,h]; rfl)
def qap:e_P X.τ X.L →ₗ[A] X.M× e_P X.τ (e_L X) :=
  LinearMap.prod (qP X.στ X.F_smul X.r) (-(qW X.τ (qf X)))
def e_E:Type u:=(X.M× e_P X.τ (e_L X))⧸ LinearMap.range (qap X)
instance qir:AddCommGroup (e_E X) :=
  inferInstanceAs (AddCommGroup ((X.M× e_P X.τ (e_L X))⧸ LinearMap.range (qap X)))
instance qis:Module A (e_E X) :=
  inferInstanceAs (Module A ((X.M× e_P X.τ (e_L X))⧸ LinearMap.range (qap X)))
def qq:X.M× e_P X.τ (e_L X) →ₗ[A] e_E X:=(LinearMap.range (qap X)).mkQ
lemma qah (e:e_E X):∃ m u,qq X (m,u)=e:=by
  obtain ⟨⟨m,u⟩,h⟩:=qjf (LinearMap.range (qap X)) e
  exact ⟨m,u,h⟩
lemma qX (m:X.M) (u:e_P X.τ (e_L X)):qq X (m,u)=0 ↔
 ∃ l,qP X.στ X.F_smul X.r l=m∧ -(qW X.τ (qf X) l)=u:=by
  refine (qja (LinearMap.range (qap X))).trans
    (LinearMap.mem_range.trans (exists_congr fun l=>?_))
  exact Prod.ext_iff
lemma qfj (l:e_P X.τ X.L):qq X (qP X.στ X.F_smul X.r l,0) =
 qq X (0,qW X.τ (qf X) l):=by
  have h:=(qX X _ _).2 ⟨l,rfl,rfl⟩
  rw[← sub_eq_zero,← map_sub,Prod.mk_sub_mk,sub_zero,zero_sub]
  exact h
def qg4:(X.M× e_P X.τ (e_L X)) →ₛₗ[X.σ] (X.M× e_P X.τ (e_L X)) where
  toFun x:=(X.F x.1,qr X.τ x.2)
  map_add' x y:=Prod.ext (map_add X.F x.1 y.1) (map_add (qr X.τ) x.2 y.2)
  map_smul' a x:=Prod.ext (X.F_smul a x.1) (qey X.τ X.τσ a x.2)
lemma qgl :
 LinearMap.range (qap X)≤ (LinearMap.range (qap X)).comap (qg4 X):=by
  rintro _ ⟨l,rfl⟩
  refine ⟨qr X.τ l,Prod.ext (qb3 X.στ X.F_smul X.r l) ?_⟩
  show -(qW X.τ (qf X) (qr X.τ l))=qr X.τ (-(qW X.τ (qf X) l))
  rw[qd9,map_neg]
def e_F:e_E X →ₛₗ[X.σ] e_E X :=
  Submodule.mapQ (LinearMap.range (qap X)) (LinearMap.range (qap X)) (qg4 X)
    (qgl X)
lemma qbb (m:X.M) (u:e_P X.τ (e_L X)) :
 e_F X (qq X (m,u))=qq X (X.F m,qr X.τ u):=rfl
def e_j:X.M →ₗ[A] e_E X:=qq X∘ₗ LinearMap.inl A X.M (e_P X.τ (e_L X))
lemma qa2 (m:X.M):e_j X m=qq X (m,0):=rfl
def e_r:e_L X →ₗ[A] e_E X where
  toFun x:=qq X (0,qe X.τ 0 x)
  map_add' x y:=by
    rw[← map_add,Prod.mk_add_mk,add_zero,map_add]
  map_smul' a x:=by
    have h:qe X.τ 0 (a• x)=a• qe X.τ 0 x:=(qdb X.τ 0 a x).symm
    rw[RingHom.id_apply,← map_smul,Prod.smul_mk,smul_zero,h]
lemma qbu (x:e_L X):e_r X x=qq X (0,qe X.τ 0 x):=rfl
lemma qem (m:X.M):e_j X (X.F m)=e_F X (e_j X m):=by
  rw[qa2,qa2,qbb,map_zero]
lemma qc5 (l:X.L):e_r X (qf X l)=e_j X (X.r l):=by
  have h:=qfj X (qe X.τ 0 l)
  rw[qc4,qd8,qbr] at h
  exact h.symm
lemma qgm:Function.Injective (e_F X):=by
  rw[injective_iff_map_eq_zero]
  intro e he
  obtain ⟨m,u,rfl⟩:=qah X e
  rw[qbb] at he
  obtain ⟨l,h1,h2⟩:=(qX X _ _).1 he
  have h0:qc X.τ 0 l=0:=by
    have h:=congrArg (qc X.τ 0) h2
    rw[map_neg,qs,neg_eq_zero,qba] at h
    exact qdd X h
  have hl:qr X.τ (qbq X.τ l)=l:=by
    have h:=qch X.τ l
    rw[h0,map_zero,zero_add] at h
    exact h.symm
  refine (qX X _ _).2 ⟨qbq X.τ l,X.F_inj ?_,qL X.τ fun i=>?_⟩
  · rw[← qb3 X.στ X.F_smul,hl,h1]
  · rw[← qt X.τ i (-(qW X.τ (qf X) (qbq X.τ l))),
      ← qt X.τ i u,map_neg (qr X.τ),← qd9,hl,h2]
lemma qea (m:X.M) (u:e_P X.τ (e_L X)) :
 qq X (m,u)=e_j X m+ qq X (0,u):=by
  rw[qa2,← map_add,Prod.mk_add_mk,add_zero,zero_add]
lemma qe0 (e:e_E X):∃ l e',e=e_r X l+ e_F X e':=by
  obtain ⟨m,u,rfl⟩:=qah X e
  obtain ⟨l,m',hm⟩:=X.r_surj m
  refine ⟨qf X l+ qc X.τ 0 u,e_j X m'+ qq X (0,qbq X.τ u),?_⟩
  have h2:qq X (0,u) =
      e_r X (qc X.τ 0 u)+ e_F X (qq X (0,qbq X.τ u)):=by
    rw[qbu,qbb,← map_add,Prod.mk_add_mk,map_zero,add_zero,← qch]
  have h4:e_j X m=e_r X (qf X l)+ e_F X (e_j X m'):=by
    rw[qc5,← qem,← map_add,← hm]
  rw[qea,h2,h4,map_add,map_add]
  abel
lemma qgn (e:e_E X):∃ e',e_F X e'=X.p• e:=by
  obtain ⟨l,e',rfl⟩:=qe0 X e
  obtain ⟨m,hm⟩:=(qb4 X).1 l.2
  refine ⟨e_j X m+ X.p• e',?_⟩
  rw[map_add,LinearMap.map_smulₛₗ,X.σp,← qem,← hm,← qc5,qbt,map_smul,smul_add]
lemma qg5 (x:e_L X) (e:e_E X) (h:e_r X x=e_F X e) :
 ∃ y,x=X.p• y:=by
  obtain ⟨m,u,rfl⟩:=qah X e
  rw[qbu,qbb,← sub_eq_zero,← map_sub,Prod.mk_sub_mk,zero_sub] at h
  obtain ⟨l,h1,h2⟩:=(qX X _ _).1 h
  have h3:-(qf X (qc X.τ 0 l))=x:=by
    have h4:=congrArg (qc X.τ 0) h2
    rw[map_neg,qba,map_sub,qO,if_pos rfl,qs,sub_zero] at h4
    exact h4
  have h5:qc X.τ 0 l∈ e_L X:=by
    refine (qb4 X).2 ⟨-m- qP X.στ X.F_smul X.r (qbq X.τ l),?_⟩
    have h6:=congrArg (qP X.στ X.F_smul X.r) (qch X.τ l)
    rw[h1,map_add,qc4,qbr,qb3] at h6
    rw[map_sub,map_neg,h6,add_sub_cancel_right]
  refine ⟨-⟨qc X.τ 0 l,h5⟩,?_⟩
  rw[smul_neg,← qbt,← h3]
section Lift
variable {N:Type u} [AddCommGroup N] [Module A N] {G:N →+ N}
  (hG:∀ (a:A) (n:N),G (a• n)=X.σ a• G n) (t:X.M →ₗ[A] N) (s:e_L X →ₗ[A] N)
  (hF:∀ m,t (X.F m)=G (t m)) (hs:∀ l,s (qf X l)=t (X.r l))
include hF in
lemma qg6 (l:e_P X.τ X.L) :
 t (qP X.στ X.F_smul X.r l)=qP X.στ hG (t∘ₗ X.r) l:=by
  have hi:∀ (i:ℕ) (m:X.M),t (qao X.F i m)=qao G i (t m):=by
    intro i m
    induction i with
    | zero=>rfl
    | succ i ih=>rw[qag,qag,hF,ih]
  exact qav X.τ (f:=t.toAddMonoidHom.comp (qz X.τ X.F X.r))
    (g:=qz X.τ G (t∘ₗ X.r)) (fun i n=>by
      show t (qz X.τ X.F X.r (qe X.τ i n))=_
      rw[qH,qH,hi,qje]) l
def qeb:(X.M× e_P X.τ (e_L X)) →ₗ[A] N:=t.coprod (qP X.στ hG s)
include hF hs in
lemma qen:LinearMap.range (qap X)≤ LinearMap.ker (qeb X hG t s):=by
  rintro _ ⟨l,rfl⟩
  rw[qi7]
  show t (qP X.στ X.F_smul X.r l)+ qP X.στ hG s (-(qW X.τ (qf X) l))=0
  have e:s∘ₗ qf X=t∘ₗ X.r:=LinearMap.ext hs
  rw[map_neg,qgk,e,qg6 X hG t hF,add_neg_cancel]
def qbc:e_E X →ₗ[A] N :=
  (LinearMap.range (qap X)).liftQ (qeb X hG t s) (qen X hG t s hF hs)
lemma qa3 (m:X.M) (u:e_P X.τ (e_L X)) :
 qbc X hG t s hF hs (qq X (m,u))=t m+ qP X.στ hG s u:=rfl
lemma qfk (m:X.M):qbc X hG t s hF hs (e_j X m)=t m:=by
  rw[qa2,qa3,map_zero,add_zero]
lemma qfl (x:e_L X):qbc X hG t s hF hs (e_r X x)=s x:=by
  rw[qbu,qa3,map_zero,zero_add,qc4,qbr]
lemma qfm (e:e_E X) :
 qbc X hG t s hF hs (e_F X e)=G (qbc X hG t s hF hs e):=by
  obtain ⟨m,u,rfl⟩:=qah X e
  rw[qbb,qa3,qa3,qb3,hF,map_add]
end Lift
lemma qe1 {N:Type u} [AddCommGroup N] (G:N →+ N) (φ ψ:e_E X →+ N)
 (hφ:∀ e,φ (e_F X e)=G (φ e)) (hψ:∀ e,ψ (e_F X e)=G (ψ e))
 (hj:∀ m,φ (e_j X m)=ψ (e_j X m)) (hr:∀ x,φ (e_r X x)=ψ (e_r X x)) :
 φ=ψ:=by
  have hsg:∀ (i:ℕ) (x:e_L X),
      φ (qq X (0,qe X.τ i x))=ψ (qq X (0,qe X.τ i x)):=by
    intro i x
    induction i with
    | zero=>exact hr x
    | succ i ih =>
      have e:qq X (0,qe X.τ (i+ 1) x)=e_F X (qq X (0,qe X.τ i x)):=by
        rw[qbb,map_zero,qb2]
      rw[e,hφ,hψ,ih]
  have hu:∀ u:e_P X.τ (e_L X),φ (qq X (0,u))=ψ (qq X (0,u)) :=
    qav X.τ (f:=φ.comp ((qq X).toAddMonoidHom.comp (AddMonoidHom.inr X.M _)))
      (g:=ψ.comp ((qq X).toAddMonoidHom.comp (AddMonoidHom.inr X.M _))) hsg
  refine AddMonoidHom.ext fun e=>?_
  obtain ⟨m,u,rfl⟩:=qah X e
  rw[qea,map_add,map_add,hj,hu]
end Step
section Witt
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
lemma qaw:∃ τ:Wk p k →+* Wk p k,
 (∀ a,WittVector.frobenius (τ a)=a)∧ ∀ a,τ (WittVector.frobenius a)=a:=by
  let e:=RingEquiv.ofBijective (WittVector.frobenius:Wk p k →+* Wk p k)
    (qjj p k)
  exact ⟨e.symm.toRingHom,fun a=>e.apply_symm_apply a,fun a=>e.symm_apply_apply a⟩
def e_W (M L:Type u) [AddCommGroup M] [Module (Wk p k) M] [AddCommGroup L]
 [Module (Wk p k) L] [Module.Free (Wk p k) L] (F:M →+ M)
 (hF:∀ (a:Wk p k) (m:M),F (a• m)=WittVector.frobenius a• F m)
 (hi:Function.Injective F) (hp:∀ m,∃ m',F m'=(p:Wk p k)• m)
 (r:L →ₗ[Wk p k] M) (hr:∀ m,∃ l m',m=r l+ F m') :
 qbs (Wk p k) where
  σ:=WittVector.frobenius
  τ:=qaw.choose
  στ:=qaw.choose_spec.1
  τσ:=qaw.choose_spec.2
  p:=p
  σp:=map_natCast _ p
  M:=M
  L:=L
  F:=F
  F_smul:=hF
  F_inj:=hi
  F_p:=hp
  r:=r
  r_surj:=hr
  L_tf _ h:=qA h
lemma qhq {L N:Type u} [AddCommGroup L] [Module (Wk p k) L] [AddCommGroup N]
 [Module (Wk p k) N] [Module.Free (Wk p k) N]
 (L':Submodule (Wk p k) L) (t:L →ₗ[Wk p k] N)
 (h:∀ l∈ L',∃ y,t l=(p:Wk p k)• y) :
 ∃ s:L' →ₗ[Wk p k] N,∀ l:L',(p:Wk p k)• s l=t l:=by
  choose f hf using fun l:L'=>h l l.2
  refine ⟨{ toFun:=f,map_add':=fun a b=>?_,map_smul':=fun a b=>?_ },
    fun l=>(hf l).symm⟩
  · refine qj (p:=p) (k:=k) ?_
    rw[smul_add,← hf,← hf,← hf,Submodule.coe_add,map_add]
  · refine qj (p:=p) (k:=k) ?_
    rw[RingHom.id_apply,smul_comm,← hf,← hf,Submodule.coe_smul,map_smul]
variable (X:qbs (Wk p k)) (hσ:X.σ=WittVector.frobenius)
  (hp:X.p=(p:Wk p k))
include hσ hp in
lemma qg7 (T:FontaineTriple p k) (tL:X.L →ₗ[Wk p k] T.L)
 (tM:X.M →ₗ[Wk p k] T.M) (hr:∀ l,tM (X.r l)=T.r (tL l))
 (hF:∀ m,tM (X.F m)=T.F (tM m)) :
 ∃ (sL:e_L X →ₗ[Wk p k] T.L) (φ:e_E X →ₗ[Wk p k] T.M),
 (∀ l,sL (qf X l)=tL l)∧ (∀ m,φ (e_j X m)=tM m) ∧
 (∀ x,φ (e_r X x)=T.r (sL x))∧ ∀ e,φ (e_F X e)=T.F (φ e):=by
  obtain ⟨sL,hsL⟩:=qhq (e_L X) tL fun l hl=>by
    obtain ⟨m,hm⟩:=(qb4 X).1 hl
    exact T.r_injective (tL l) (tM m) (by rw[← hr,hm,hF])
  have h1:∀ l,sL (qf X l)=tL l:=fun l=>by
    refine qj (p:=p) (k:=k) ?_
    rw[hsL,qdc,hp,map_smul]
  have hG:∀ (a:Wk p k) (n:T.M),T.F (a• n)=X.σ a• T.F n:=by
    rw[hσ]
    exact T.isFontaineModule.map_smul
  have hs:∀ l,(T.r∘ₗ sL) (qf X l)=tM (X.r l):=fun l=>by
    rw[qje,h1,hr]
  exact ⟨sL,qbc X hG tM (T.r∘ₗ sL) hF hs,h1,qfk X hG tM (T.r∘ₗ sL) hF hs,
    qfl X hG tM (T.r∘ₗ sL) hF hs,qfm X hG tM (T.r∘ₗ sL) hF hs⟩
end Witt
end B4E
noncomputable section B3
section Cpl
variable {R:Type*} [CommRing R] {σ:R →+* R}
variable {E:Type*} [AddCommGroup E] [Module R E]
def qC (N:Submodule R E):Type _:=E⧸ N
instance qh7 (N:Submodule R E):AddCommGroup (qC N) :=
  inferInstanceAs (AddCommGroup (E⧸ N))
instance qh8 (N:Submodule R E):Module R (qC N) :=
  inferInstanceAs (Module R (E⧸ N))
instance qh9 (N:Submodule R E):TopologicalSpace (qC N):=⊥
instance qhr (N:Submodule R E):DiscreteTopology (qC N):=⟨rfl⟩
def qd (N:Submodule R E):E →ₗ[R] qC N:=N.mkQ
lemma qb (N:Submodule R E):Function.Surjective (qd N) :=
  N.mkQ_surjective
lemma qn {N:Submodule R E} {e:E}:qd N e=0↔ e∈ N :=
  qja N
lemma qY {N:Submodule R E} {a b:E}:qd N a=qd N b↔ a- b∈ N :=
  Submodule.Quotient.eq N
def qai {N₁ N₂:Submodule R E} (h:N₁≤ N₂):qC N₁ →ₗ[R] qC N₂ :=
  Submodule.factor h
lemma qI {N₁ N₂:Submodule R E} (h:N₁≤ N₂) (e:E) :
 qai h (qd N₁ e)=qd N₂ e:=rfl
def qax (F:E →ₛₗ[σ] E) {N:Submodule R E} (h:N≤ N.comap F) :
 qC N →ₛₗ[σ] qC N :=
  Submodule.mapQ N N F h
lemma qbi (F:E →ₛₗ[σ] E) {N:Submodule R E} (h:N≤ N.comap F) (e:E) :
 qax F h (qd N e)=qd N (F e):=rfl
lemma qe2 (F:E →ₛₗ[σ] E) {N:Submodule R E} (h:N≤ N.comap F) (n:ℕ) (e:E) :
 (qax F h)^[n] (qd N e)=qd N (F^[n] e) :=
  (qjh (f:=qd N) (fun _=>rfl) n e).symm
variable (R E σ) in
structure qbd where
  F:E →ₛₗ[σ] E
  NN:Set (Submodule R E)
  stab:∀ N∈ NN,N≤ N.comap F
  fin:∀ N∈ NN,N.toAddSubgroup.FiniteIndex
  inf_mem:∀ N₁∈ NN,∀ N₂∈ NN,N₁⊓ N₂∈ NN
  top_mem:⊤∈ NN
  inj:Function.Injective F
  img:∀ N∈ NN,∃ N'∈ NN,∀ e,e∈ N'↔ ∃ e'∈ N,F e'=e
namespace qbd
variable (D:qbd R σ E)
def hatSub:Submodule R ((N:D.NN)→ qC (N:Submodule R E)) where
  carrier:={x | ∀ (N₁ N₂:D.NN) (h:(N₁:Submodule R E)≤ N₂),qai h (x N₁)=x N₂}
  add_mem':=by
    intro x y hx hy
    rw[Set.mem_setOf_eq] at hx hy ⊢
    intro N₁ N₂ h
    rw[Pi.add_apply,Pi.add_apply,map_add,hx N₁ N₂ h,hy N₁ N₂ h]
  zero_mem':=by
    rw[Set.mem_setOf_eq]
    intro N₁ N₂ h
    rw[Pi.zero_apply,Pi.zero_apply,map_zero]
  smul_mem':=by
    intro c x hx
    rw[Set.mem_setOf_eq] at hx ⊢
    intro N₁ N₂ h
    rw[Pi.smul_apply,Pi.smul_apply,map_smul,hx N₁ N₂ h]
lemma mem_hatSub (x:(N:D.NN)→ qC (N:Submodule R E)) :
 x∈ D.hatSub↔ ∀ (N₁ N₂:D.NN) (h:(N₁:Submodule R E)≤ N₂),qai h (x N₁)=x N₂ :=
  Iff.rfl
abbrev Hat:Type _:=↥D.hatSub
def proj (N:D.NN):D.Hat →ₗ[R] qC (N:Submodule R E) :=
  (LinearMap.proj N).comp D.hatSub.subtype
lemma proj_apply (N:D.NN) (x:D.Hat) :
 D.proj N x=(x:(N:D.NN)→ qC (N:Submodule R E)) N:=rfl
lemma compat (x:D.Hat) {N₁ N₂:D.NN} (h:(N₁:Submodule R E)≤ N₂) :
 qai h (D.proj N₁ x)=D.proj N₂ x :=
  (D.mem_hatSub x.1).1 x.2 N₁ N₂ h
lemma hat_ext {x y:D.Hat} (h:∀ N,D.proj N x=D.proj N y):x=y :=
  Subtype.ext (funext h)
def incl:E →ₗ[R] D.Hat where
  toFun e:=⟨fun N=>qd (N:Submodule R E) e,
    (D.mem_hatSub _).2 fun _ _ h=>qI h e⟩
  map_add' a b:=Subtype.ext (funext fun N=>map_add (qd (N:Submodule R E)) a b)
  map_smul' c a:=Subtype.ext (funext fun N=>map_smul (qd (N:Submodule R E)) c a)
lemma proj_incl (N:D.NN) (e:E):D.proj N (D.incl e)=qd (N:Submodule R E) e:=rfl
lemma continuous_proj (N:D.NN):Continuous (D.proj N) :=
  (continuous_apply N).comp continuous_subtype_val
lemma isOpen_ker_proj (N:D.NN):IsOpen {x:D.Hat | D.proj N x=0} :=
  (isOpen_discrete ({0}:Set (qC (N:Submodule R E)))).preimage (D.continuous_proj N)
lemma isClosed_hatSub :
 IsClosed (D.hatSub:Set ((N:D.NN)→ qC (N:Submodule R E))):=by
  have:(D.hatSub:Set ((N:D.NN)→ qC (N:Submodule R E))) =
      ⋂ (N₁:D.NN),⋂ (N₂:D.NN),⋂ (h:(N₁:Submodule R E)≤ N₂),
        {x | qai h (x N₁)=x N₂}:=by
    ext x
    simp only[qjo,mem_hatSub,Set.mem_iInter,Set.mem_setOf_eq]
  rw[this]
  exact isClosed_iInter fun N₁=>isClosed_iInter fun N₂=>isClosed_iInter fun h =>
    isClosed_eq ((continuous_of_discreteTopology (f:=qai h)).comp (continuous_apply N₁))
      (continuous_apply N₂)
lemma compactSpace_hat:CompactSpace D.Hat:=by
  haveI:∀ N:D.NN,Finite (qC (N:Submodule R E)):=fun N=>by
    haveI:=D.fin N N.2
    exact (N:Submodule R E).toAddSubgroup.finite_quotient_of_finiteIndex
  exact isCompact_iff_compactSpace.mp D.isClosed_hatSub.isCompact
lemma finset_inf_mem (I:Finset D.NN):I.inf (fun N=>(N:Submodule R E))∈ D.NN:=by
  classical
  induction I using Finset.induction_on with
  | empty=>rw[Finset.inf_empty]; exact D.top_mem
  | insert a s _ ih=>rw[Finset.inf_insert]; exact D.inf_mem _ a.2 _ ih
lemma exists_proj {U:Set D.Hat} (hU:U∈ 𝓝 (0:D.Hat)) :
 ∃ N:D.NN,∀ x:D.Hat,D.proj N x=0→ x∈ U:=by
  obtain ⟨u,hu,hsub⟩ :=
    (mem_nhds_subtype (D.hatSub:Set ((N:D.NN)→ qC (N:Submodule R E)))
      (0:D.Hat) U).1 hU
  obtain ⟨t,htu,ht,h0⟩:=mem_nhds_iff.1 hu
  obtain ⟨I,w,hw,hpi⟩:=isOpen_pi_iff.1 ht _ h0
  refine ⟨⟨_,D.finset_inf_mem I⟩,fun x hx=>hsub (htu (hpi (Set.mem_pi.2 fun a ha=>?_)))⟩
  have hle:I.inf (fun N=>(N:Submodule R E))≤ (a:Submodule R E) :=
    Finset.inf_le (f:=fun N:D.NN=>(N:Submodule R E)) (Finset.mem_coe.1 ha)
  have hx':(x:(N:D.NN)→ qC (N:Submodule R E)) a=0:=by
    rw[← D.proj_apply a x,← D.compat x (N₁:=⟨_,D.finset_inf_mem I⟩) hle,hx,map_zero]
  rw[hx']
  exact (hw a (Finset.mem_coe.1 ha)).2
def hatF:D.Hat →ₛₗ[σ] D.Hat where
  toFun x:=⟨fun N=>qax D.F (D.stab N N.2) (D.proj N x),(D.mem_hatSub _).2 fun N₁ N₂ h=>by
      show qai h (qax D.F (D.stab N₁ N₁.2) (D.proj N₁ x)) =
        qax D.F (D.stab N₂ N₂.2) (D.proj N₂ x)
      obtain ⟨e,he⟩:=qb _ (D.proj N₁ x)
      rw[← D.compat x h,← he]
      rfl⟩
  map_add' x y:=Subtype.ext (funext fun N =>
    map_add (qax D.F (D.stab N N.2)) (D.proj N x) (D.proj N y))
  map_smul' c x:=Subtype.ext (funext fun N =>
    LinearMap.map_smulₛₗ (qax D.F (D.stab N N.2)) c (D.proj N x))
lemma proj_hatF (N:D.NN) (x:D.Hat) :
 D.proj N (D.hatF x)=qax D.F (D.stab N N.2) (D.proj N x):=rfl
lemma proj_hatF_iter (N:D.NN) (n:ℕ) (x:D.Hat) :
 D.proj N ((D.hatF)^[n] x)=(qax D.F (D.stab N N.2))^[n] (D.proj N x) :=
  qjh (f:=D.proj N) (fun _=>rfl) n x
lemma hatF_incl (e:E):D.hatF (D.incl e)=D.incl (D.F e):=rfl
lemma continuous_hatF:Continuous D.hatF:=by
  refine continuous_induced_rng.2 ?_
  exact continuous_pi fun N =>
    (continuous_of_discreteTopology (f:=qax D.F (D.stab N N.2))).comp (D.continuous_proj N)
def phiN (N:D.NN):D.NN:=⟨(D.img N N.2).choose,(D.img N N.2).choose_spec.1⟩
lemma mem_phiN (N:D.NN) (e:E) :
 e∈ (D.phiN N:Submodule R E)↔ ∃ e'∈ (N:Submodule R E),D.F e'=e :=
  (D.img N N.2).choose_spec.2 e
lemma F_mem_phiN (N:D.NN) (e:E) :
 D.F e∈ (D.phiN N:Submodule R E)↔ e∈ (N:Submodule R E):=by
  rw[D.mem_phiN]
  constructor
  · rintro ⟨e',he',h⟩
    rwa[← D.inj h]
  · intro h
    exact ⟨e,h,rfl⟩
lemma phiN_le (N:D.NN):(D.phiN N:Submodule R E)≤ N:=by
  intro e he
  obtain ⟨e',he',rfl⟩:=(D.mem_phiN N e).1 he
  exact D.stab N N.2 he'
lemma phiN_mono {N₁ N₂:D.NN} (h:(N₁:Submodule R E)≤ N₂) :
 (D.phiN N₁:Submodule R E)≤ D.phiN N₂:=by
  intro e he
  obtain ⟨e',he',rfl⟩:=(D.mem_phiN N₁ e).1 he
  exact (D.F_mem_phiN N₂ e').2 (h he')
lemma hatF_injective:Function.Injective D.hatF:=by
  rw[injective_iff_map_eq_zero]
  intro x hx
  refine D.hat_ext fun N=>?_
  obtain ⟨c,hc⟩:=qb _ (D.proj (D.phiN N) x)
  have h1:D.proj (D.phiN N) (D.hatF x)=0:=by rw[hx,map_zero]
  rw[D.proj_hatF,← hc,qbi,qn,D.F_mem_phiN] at h1
  rw[map_zero,← D.compat x (D.phiN_le N),← hc,qI,qn]
  exact h1
def N0:D.NN:=D.phiN ⟨⊤,D.top_mem⟩
lemma mem_N0 (e:E):e∈ (D.N0:Submodule R E)↔ ∃ e',D.F e'=e:=by
  rw[N0,D.mem_phiN]
  constructor
  · rintro ⟨e',-,h⟩
    exact ⟨e',h⟩
  · rintro ⟨e',h⟩
    exact ⟨e',qjd,h⟩
lemma exists_hatF_eq (x:D.Hat) (hx:D.proj D.N0 x=0):∃ y,D.hatF y=x:=by
  have key:∀ N:D.NN,∃ e:E,qd _ (D.F e)=D.proj (D.phiN N) x:=by
    intro N
    obtain ⟨c,hc⟩:=qb _ (D.proj (D.phiN N) x)
    have hle:(D.phiN N:Submodule R E)≤ D.N0:=by
      intro e he
      obtain ⟨e',-,rfl⟩:=(D.mem_phiN N e).1 he
      exact (D.mem_N0 _).2 ⟨e',rfl⟩
    have hc0:c∈ (D.N0:Submodule R E):=by
      rw[← qn,← qI hle,hc,D.compat x hle,hx]
    obtain ⟨e,rfl⟩:=(D.mem_N0 c).1 hc0
    exact ⟨e,hc⟩
  choose g hg using key
  refine ⟨⟨fun N=>qd _ (g N),(D.mem_hatSub _).2 fun N₁ N₂ h=>?_⟩,?_⟩
  · show qai h (qd (N₁:Submodule R E) (g N₁))=qd (N₂:Submodule R E) (g N₂)
    rw[qI,qY,← D.F_mem_phiN N₂,map_sub,← qY,hg N₂,
      ← qI (D.phiN_mono h),hg N₁,D.compat x (D.phiN_mono h)]
  · refine D.hat_ext fun N=>?_
    show qax D.F (D.stab N N.2) (qd _ (g N))=D.proj N x
    rw[qbi,← qI (D.phiN_le N),hg N,D.compat x (D.phiN_le N)]
lemma incl_mem_range_iff (e:E):(∃ y,D.hatF y=D.incl e)↔ ∃ e',D.F e'=e:=by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,hc⟩:=qb _ (D.proj D.N0 y)
    have h1:D.proj D.N0 (D.hatF y)=D.proj D.N0 (D.incl e):=by rw[hy]
    rw[D.proj_hatF,← hc,qbi,D.proj_incl,qY] at h1
    obtain ⟨e'',he''⟩:=(D.mem_N0 _).1 (D.N0.1.neg_mem h1)
    refine ⟨e''+ c,?_⟩
    rw[map_add,he'']
    abel
  · rintro ⟨e',rfl⟩
    exact ⟨D.incl e',D.hatF_incl e'⟩
lemma exists_decomp (x:D.Hat):∃ e:E,∃ y:D.Hat,x=D.incl e+ D.hatF y:=by
  obtain ⟨e,he⟩:=qb _ (D.proj D.N0 x)
  obtain ⟨y,hy⟩:=D.exists_hatF_eq (x- D.incl e) (by rw[map_sub,D.proj_incl,he,sub_self])
  exact ⟨e,y,by rw[hy]; abel⟩
lemma exists_open_submodule {U:Set D.Hat} (hU:U∈ 𝓝 (0:D.Hat)) :
 ∃ N:Submodule R D.Hat,IsOpen (N:Set D.Hat)∧ (∀ m∈ N,D.hatF m∈ N) ∧
 (N:Set D.Hat)⊆ U:=by
  obtain ⟨N,hN⟩:=D.exists_proj hU
  refine ⟨LinearMap.ker (D.proj N),D.isOpen_ker_proj N,fun m hm=>?_,fun m hm=>hN m hm⟩
  rw[qi7] at hm ⊢
  rw[D.proj_hatF,hm,map_zero]
section Ext
variable {M:Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [T2Space M]
lemma hat_hom_ext {g₁ g₂:D.Hat →+ M} (h₁:Continuous g₁) (h₂:Continuous g₂)
 (h:∀ e,g₁ (D.incl e)=g₂ (D.incl e)):g₁=g₂:=by
  ext x
  by_contra hne
  have hd:Continuous (g₁- g₂):=h₁.sub h₂
  have hne':(g₁- g₂) x≠ 0:=sub_ne_zero.2 hne
  have hV:({(g₁- g₂) x}ᶜ:Set M)∈ 𝓝 ((g₁- g₂) 0):=by
    rw[map_zero]
    exact isOpen_compl_singleton.mem_nhds (qjm.2 hne'.symm)
  obtain ⟨N,hN⟩:=D.exists_proj (hd.continuousAt.preimage_mem_nhds hV)
  obtain ⟨e,he⟩:=qb _ (D.proj N x)
  have hz:=hN (x- D.incl e) (by rw[map_sub,D.proj_incl,he,sub_self])
  have key:(g₁- g₂) (x- D.incl e)=(g₁- g₂) x:=by
    rw[map_sub,AddMonoidHom.sub_apply g₁ g₂ (D.incl e),h e,sub_self,sub_zero]
  exact absurd key hz
variable [CompactSpace M] (FM:M →+ M)
  (hB:∀ U∈ 𝓝 (0:M),∃ N:Submodule R M,IsOpen (N:Set M)∧ (∀ m∈ N,FM m∈ N) ∧
      (N:Set M)⊆ U)
  (φ:E →ₗ[R] M)
  (hφ:∀ U:Submodule R M,IsOpen (U:Set M)→ (∀ m∈ U,FM m∈ U)→ U.comap φ∈ D.NN)
variable (R M) in
abbrev J:Type _:={U:Submodule R M // IsOpen (U:Set M)∧ ∀ m∈ U,FM m∈ U}
def NJ (U:J R M FM):D.NN:=⟨U.1.comap φ,hφ U.1 U.2.1 U.2.2⟩
def lift (x:D.Hat) (U:J R M FM):E :=
  (qb _ (D.proj (D.NJ FM φ hφ U) x)).choose
lemma lift_spec (x:D.Hat) (U:J R M FM) :
 qd _ (D.lift FM φ hφ x U)=D.proj (D.NJ FM φ hφ U) x :=
  (qb _ (D.proj (D.NJ FM φ hφ U) x)).choose_spec
lemma lift_sub_mem (x:D.Hat) (U:J R M FM) (e:E)
 (he:qd _ e=D.proj (D.NJ FM φ hφ U) x):φ e- φ (D.lift FM φ hφ x U)∈ U.1:=by
  rw[← D.lift_spec FM φ hφ x U,qY] at he
  rw[← map_sub]
  exact he
def C (x:D.Hat) (U:J R M FM):Set M :=
  (fun m=>m- φ (D.lift FM φ hφ x U)) ⁻¹' (U.1:Set M)
lemma C_mono (x:D.Hat) (U V:J R M FM) (hVU:(V.1:Set M)⊆ U.1) :
 D.C FM φ hφ x V⊆ D.C FM φ hφ x U:=by
  intro m hm
  have hle:((D.NJ FM φ hφ V:D.NN):Submodule R E)≤ D.NJ FM φ hφ U :=
    fun e he=>hVU (show φ e∈ (V.1:Set M) from he)
  have h1:=D.lift_sub_mem FM φ hφ x U (D.lift FM φ hφ x V) (by
    rw[← qI hle,D.lift_spec,D.compat x hle])
  have h2:m- φ (D.lift FM φ hφ x V)∈ U.1 :=
    hVU (show m- φ (D.lift FM φ hφ x V)∈ (V.1:Set M) from hm)
  show m- φ (D.lift FM φ hφ x U)∈ U.1
  have:m- φ (D.lift FM φ hφ x U) =
      (m- φ (D.lift FM φ hφ x V))+ (φ (D.lift FM φ hφ x V)- φ (D.lift FM φ hφ x U)):=by
    abel
  rw[this]
  exact U.1.add_mem h2 h1
include hB in
lemma exists_point (x:D.Hat):(⋂ U:J R M FM,D.C FM φ hφ x U).Nonempty:=by
  haveI:Nonempty (J R M FM) :=
    ⟨⟨⊤,by rw[Submodule.top_coe]; exact isOpen_univ,fun _ _=>qjd⟩⟩
  have hcl:∀ U:J R M FM,IsClosed (D.C FM φ hφ x U):=fun U =>
    (AddSubgroup.isClosed_of_isOpen U.1.toAddSubgroup U.2.1).preimage
      (continuous_id.sub continuous_const)
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro U₁ U₂
    obtain ⟨V,hV,hVF,hVsub⟩:=hB _ ((U₁.2.1.inter U₂.2.1).mem_nhds
      (Set.mem_inter U₁.1.zero_mem U₂.1.zero_mem))
    exact ⟨⟨V,hV,hVF⟩,D.C_mono FM φ hφ x U₁ ⟨V,hV,hVF⟩ fun m hm=>(hVsub hm).1,
      D.C_mono FM φ hφ x U₂ ⟨V,hV,hVF⟩ fun m hm=>(hVsub hm).2⟩
  · intro U
    refine ⟨φ (D.lift FM φ hφ x U),?_⟩
    show φ (D.lift FM φ hφ x U)- φ (D.lift FM φ hφ x U)∈ U.1
    rw[sub_self]
    exact U.1.zero_mem
  · exact fun U=>(hcl U).isCompact
  · exact hcl
def psiFun (x:D.Hat):M:=(D.exists_point FM hB φ hφ x).some
lemma psiFun_mem (x:D.Hat) (U:J R M FM) :
 D.psiFun FM hB φ hφ x- φ (D.lift FM φ hφ x U)∈ U.1 :=
  Set.mem_iInter.1 (D.exists_point FM hB φ hφ x).some_mem U
lemma psiFun_eq (x:D.Hat) (m:M)
 (hm:∀ U:J R M FM,∃ e,qd _ e=D.proj (D.NJ FM φ hφ U) x∧ m- φ e∈ U.1) :
 D.psiFun FM hB φ hφ x=m:=by
  have hall:∀ U:J R M FM,D.psiFun FM hB φ hφ x- m∈ U.1:=by
    intro U
    obtain ⟨e,he,hme⟩:=hm U
    have h1:=D.psiFun_mem FM hB φ hφ x U
    have h2:=D.lift_sub_mem FM φ hφ x U e he
    have:D.psiFun FM hB φ hφ x- m =
        (D.psiFun FM hB φ hφ x- φ (D.lift FM φ hφ x U))- (m- φ e) -
          (φ e- φ (D.lift FM φ hφ x U)):=by abel
    rw[this]
    exact U.1.sub_mem (U.1.sub_mem h1 hme) h2
  by_contra hne
  have hne':D.psiFun FM hB φ hφ x- m≠ 0:=sub_ne_zero.2 hne
  obtain ⟨V,hV,hVF,hVsub⟩:=hB _
    (isOpen_compl_singleton.mem_nhds (qjm.2 hne'.symm))
  exact absurd rfl (hVsub (hall ⟨V,hV,hVF⟩))
def psi:D.Hat →ₗ[R] M where
  toFun:=D.psiFun FM hB φ hφ
  map_add' x y:=D.psiFun_eq FM hB φ hφ _ _ fun U =>
    ⟨D.lift FM φ hφ x U+ D.lift FM φ hφ y U,
      by rw[map_add,map_add,D.lift_spec,D.lift_spec],by
        have h:=U.1.add_mem (D.psiFun_mem FM hB φ hφ x U) (D.psiFun_mem FM hB φ hφ y U)
        rw[map_add]
        convert h using 1
        abel⟩
  map_smul' c x:=by
    rw[RingHom.id_apply]
    exact D.psiFun_eq FM hB φ hφ _ _ fun U =>
      ⟨c• D.lift FM φ hφ x U,by rw[map_smul,map_smul,D.lift_spec],by
        rw[map_smul,← smul_sub]
        exact U.1.smul_mem c (D.psiFun_mem FM hB φ hφ x U)⟩
lemma psi_apply (x:D.Hat):D.psi FM hB φ hφ x=D.psiFun FM hB φ hφ x:=rfl
lemma psi_incl (e:E):D.psi FM hB φ hφ (D.incl e)=φ e :=
  D.psiFun_eq FM hB φ hφ _ _ fun U=>⟨e,rfl,by rw[sub_self]; exact U.1.zero_mem⟩
lemma continuous_psi:Continuous (D.psi FM hB φ hφ):=by
  apply continuous_of_continuousAt_zero (D.psi FM hB φ hφ)
  rw[ContinuousAt,map_zero]
  refine Filter.tendsto_def.2 fun V hV=>?_
  obtain ⟨U,hUo,hUF,hUV⟩:=hB V hV
  refine qjq ((D.isOpen_ker_proj (D.NJ FM φ hφ ⟨U,hUo,hUF⟩)).mem_nhds
    (map_zero _)) fun z hz=>hUV ?_
  have h1:=D.psiFun_mem FM hB φ hφ z ⟨U,hUo,hUF⟩
  have h2:D.lift FM φ hφ z ⟨U,hUo,hUF⟩ ∈
      ((D.NJ FM φ hφ ⟨U,hUo,hUF⟩:D.NN):Submodule R E):=by
    rw[← qn,D.lift_spec]
    exact hz
  have h2':φ (D.lift FM φ hφ z ⟨U,hUo,hUF⟩)∈ U:=h2
  have h3:=U.add_mem h1 h2'
  rw[sub_add_cancel] at h3
  exact h3
lemma psi_hatF (hφF:∀ e,φ (D.F e)=FM (φ e)) (x:D.Hat) :
 D.psi FM hB φ hφ (D.hatF x)=FM (D.psi FM hB φ hφ x) :=
  D.psiFun_eq FM hB φ hφ _ _ fun U =>
    ⟨D.F (D.lift FM φ hφ x U),by rw[D.proj_hatF,← D.lift_spec FM φ hφ x U,qbi],by
      rw[hφF,D.psi_apply,← map_sub]
      exact U.2.2 _ (D.psiFun_mem FM hB φ hφ x U)⟩
end Ext
end qbd
end Cpl
section CplW
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k]
variable {E:Type*} [AddCommGroup E] [Module (Wk p k) E]
lemma qbd.isFontaineModule (D:qbd (Wk p k) WittVector.frobenius E)
 (hp:∀ e:E,∃ e',D.F e'=(p:Wk p k)• e) :
 IsFontaineModule p k D.hatF.toAddMonoidHom where
  topologicalAddGroup:=inferInstance
  compactSpace:=D.compactSpace_hat
  t2Space:=inferInstance
  exists_open_submodule _ hU:=D.exists_open_submodule hU
  map_smul a m:=LinearMap.map_smulₛₗ D.hatF a m
  continuous:=D.continuous_hatF
  injective:=D.hatF_injective
  p_smul_mem m:=by
    obtain ⟨e,he⟩:=qb _ (D.proj D.N0 m)
    obtain ⟨e',he'⟩:=hp e
    refine D.exists_hatF_eq _ ?_
    rw[map_smul,← he,← map_smul (qd _),qn,D.mem_N0]
    exact ⟨e',he'⟩
end CplW
section Cok
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
instance qhs :
 RingHomSurjective (WittVector.frobenius:Wk p k →+* Wk p k) :=
  ⟨fun a=>qT a⟩
lemma qec {L Q:Type*} [AddCommGroup L] [Module (Wk p k) L]
 [Module.Finite (Wk p k) L] [AddCommGroup Q] [Module (Wk p k) Q]
 (N:Submodule (Wk p k) Q) (g:L →ₗ[Wk p k] Q) (hs:∀ q,∃ l,q- g l∈ N)
 (hp:∀ l,(p:Wk p k)• g l∈ N):N.toAddSubgroup.FiniteIndex:=by
  haveI:Finite (Wk p k⧸ Ideal.span {(p:Wk p k)}) :=
    Finite.of_equiv k WittVector.quotientPEquiv.symm.toEquiv
  haveI:Finite (L⧸ (⊤:Submodule (Wk p k) L)) :=
    Finite.of_surjective (fun _:Unit=>0) fun q=>⟨(),by
      obtain ⟨x,rfl⟩:=qjf _ q
      exact ((qja _).2 qjd).symm⟩
  haveI:Finite (L⧸ Ideal.span {(p:Wk p k)}• (⊤:Submodule (Wk p k) L)) :=
    Submodule.finite_quotient_smul _ Module.Finite.fg_top
  have hk:Ideal.span {(p:Wk p k)}• (⊤:Submodule (Wk p k) L) ≤
      LinearMap.ker (N.mkQ∘ₗ g):=by
    rw[Submodule.smul_le]
    intro r hr x _
    obtain ⟨a,rfl⟩:=qjp.1 hr
    rw[qi7,qje,qjg,
      qja,map_smul,mul_smul]
    exact N.smul_mem a (hp x)
  haveI:Finite (Q⧸ N):=Finite.of_surjective
    ((Ideal.span {(p:Wk p k)}• (⊤:Submodule (Wk p k) L)).liftQ _ hk)
    fun q=>by
      obtain ⟨q,rfl⟩:=N.mkQ_surjective q
      obtain ⟨l,hl⟩:=hs q
      exact ⟨Submodule.Quotient.mk l,((Submodule.Quotient.eq N).2 hl).symm⟩
  haveI:Finite (Q⧸ N.toAddSubgroup):=‹Finite (Q⧸ N)›
  exact AddSubgroup.finiteIndex_of_finite_quotient
lemma qds {G G':Type*} [AddCommGroup G] [AddCommGroup G'] (φ:G →+ G')
 (hφ:Function.Injective φ) (H:AddSubgroup G) [H.FiniteIndex] [φ.range.FiniteIndex] :
 (H.map φ).FiniteIndex:=by
  constructor
  have h:=AddSubgroup.relIndex_mul_index (AddSubgroup.map_mono (f:=φ) (le_top:H≤ ⊤))
  rw[AddSubgroup.relIndex_map_map_of_injective _ _ hφ,AddSubgroup.relIndex_top_right,
    ← AddMonoidHom.range_eq_map] at h
  rw[← h]
  exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
lemma qfx (Y:FontaineTriple p k):(LinearMap.range (qdj Y)).toAddSubgroup.FiniteIndex :=
  qec _ Y.r (fun q=>by
      obtain ⟨l,m',h⟩:=Y.r_surjective q
      refine ⟨l,⟨m',?_⟩⟩
      rw[h]
      show Y.F m'=Y.r l+ Y.F m'- Y.r l
      abel)
    fun l=>by
      obtain ⟨m,hm⟩:=Y.isFontaineModule.p_smul_mem (Y.r l)
      exact ⟨m,hm⟩
lemma qeo (Y:FontaineTriple p k) (U:Submodule (Wk p k) Y.M)
 (hU:IsOpen (U:Set Y.M)):IsOpen ((U.map (qdj Y):Submodule _ Y.M):Set Y.M):=by
  haveI:Finite (Y.M⧸ U.toAddSubgroup):=AddSubgroup.quotient_finite_of_isOpen _ hU
  haveI:U.toAddSubgroup.FiniteIndex:=AddSubgroup.finiteIndex_of_finite_quotient
  haveI:Y.F.range.FiniteIndex:=qfx Y
  haveI:(U.toAddSubgroup.map Y.F).FiniteIndex:=qds Y.F Y.isFontaineModule.injective _
  have hcl:IsClosed ((U.toAddSubgroup.map Y.F:AddSubgroup Y.M):Set Y.M) :=
    (((AddSubgroup.isClosed_of_isOpen U.toAddSubgroup hU).isCompact).image
      Y.isFontaineModule.continuous).isClosed
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
structure qay {X Y:FontaineTriple p k} (f:X⟶ Y) where
  E:Type u
  [acg:AddCommGroup E]
  [mod:Module (Wk p k) E]
  FE:E →ₛₗ[(WittVector.frobenius:Wk p k →+* _)] E
  L:Type u
  [acgL:AddCommGroup L]
  [modL:Module (Wk p k) L]
  [freeL:Module.Free (Wk p k) L]
  [finL:Module.Finite (Wk p k) L]
  jM:Y.M →ₗ[Wk p k] E
  r:L →ₗ[Wk p k] E
  ιL:Y.L →ₗ[Wk p k] L
  jM_F:∀ m,jM (Y.F m)=FE (jM m)
  jM_r:∀ l,jM (Y.r l)=r (ιL l)
  ιL_f:∀ l,ιL (fL f l)=0
  jM_f:∀ m,jM (fM f m)=0
  ιL_dvd:∀ y:L,∃ l,ιL l=(p:Wk p k)• y
  FE_inj:Function.Injective FE
  p_mem:∀ e,∃ e',FE e'=(p:Wk p k)• e
  surj:∀ e,∃ y e',e=r y+ FE e'
  rinj:∀ y e,r y=FE e→ ∃ y',y=(p:Wk p k)• y'
  liftL:∀ {T:FontaineTriple p k} (t:Y⟶ T),f≫ t=0→ L →ₗ[Wk p k] T.L
  lift:∀ {T:FontaineTriple p k} (t:Y⟶ T),f≫ t=0→ E →ₗ[Wk p k] T.M
  liftL_ι:∀ {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0) (l:Y.L),
    liftL t ht (ιL l)=fL t l
  lift_j:∀ {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0) (m:Y.M),
    lift t ht (jM m)=fM t m
  lift_F:∀ {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0) (e:E),
    lift t ht (FE e)=T.F (lift t ht e)
  lift_r:∀ {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0) (y:L),
    lift t ht (r y)=T.r (liftL t ht y)
  hom_ext:∀ {N:Type u} [AddCommGroup N] (G:N →+ N) (g₁ g₂:E →+ N),
    (∀ e,g₁ (FE e)=G (g₁ e))→ (∀ e,g₂ (FE e)=G (g₂ e)) →
    (∀ m,g₁ (jM m)=g₂ (jM m))→ (∀ y,g₁ (r y)=g₂ (r y))→ g₁=g₂
instance qi4 {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f):AddCommGroup I.E:=I.acg
instance qiz {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f) :
 Module (Wk p k) I.E:=I.mod
instance qi5 {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f):AddCommGroup I.L:=I.acgL
instance qi0 {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f) :
 Module (Wk p k) I.L:=I.modL
instance qi1 {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f) :
 Module.Free (Wk p k) I.L:=I.freeL
instance qi2 {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f) :
 Module.Finite (Wk p k) I.L:=I.finL
variable {X Y:FontaineTriple p k} {f:X⟶ Y} (I:qay f)
def qfn (b:Bool):Set (Submodule (Wk p k) I.E) :=
  {N | N≤ N.comap I.FE∧ N.toAddSubgroup.FiniteIndex∧ IsOpen (I.jM ⁻¹' (N:Set I.E)) ∧
    (b=true→ ∃ n:ℕ,∀ e,(I.FE)^[n] e∈ N)}
lemma qht:(LinearMap.range I.FE).toAddSubgroup.FiniteIndex :=
  qec _ I.r (fun e=>by
      obtain ⟨y,e',h⟩:=I.surj e
      exact ⟨y,⟨e',by rw[h]; abel⟩⟩)
    fun y=>by
      obtain ⟨e',h⟩:=I.p_mem (I.r y)
      exact ⟨e',h⟩
lemma qfo {b:Bool} {N:Submodule (Wk p k) I.E} (hN:N∈ qfn I b) :
 N.map I.FE∈ qfn I b:=by
  obtain ⟨h1,h2,h3,h4⟩:=hN
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    exact ⟨I.FE e,h1 he,rfl⟩
  · haveI:=h2
    haveI:I.FE.toAddMonoidHom.range.FiniteIndex:=qht I
    exact qds I.FE.toAddMonoidHom I.FE_inj N.toAddSubgroup
  · exact Submodule.isOpen_mono (U:=(N.comap I.jM).map (qdj Y))
      (P:=(N.map I.FE).comap I.jM)
      (by rintro _ ⟨m,hm,rfl⟩; exact ⟨I.jM m,hm,(I.jM_F m).symm⟩) (qeo Y _ h3)
  · intro hb
    obtain ⟨n,hn⟩:=h4 hb
    exact ⟨n+ 1,fun e=>⟨(I.FE)^[n] e,hn e,(qi6 _ _ _).symm⟩⟩
def ckD (b:Bool):qbd (Wk p k) WittVector.frobenius I.E where
  F:=I.FE
  NN:=qfn I b
  stab _ h:=h.1
  fin _ h:=h.2.1
  inf_mem N₁ h₁ N₂ h₂:=⟨fun e he=>⟨h₁.1 he.1,h₂.1 he.2⟩,by
      haveI:=h₁.2.1
      haveI:=h₂.2.1
      exact (inferInstance:(N₁.toAddSubgroup⊓ N₂.toAddSubgroup).FiniteIndex),
    h₁.2.2.1.inter h₂.2.2.1,fun hb=>by
      obtain ⟨n₁,hn₁⟩:=h₁.2.2.2 hb
      obtain ⟨n₂,hn₂⟩:=h₂.2.2.2 hb
      exact ⟨n₁+ n₂,fun e=>⟨by rw[qjc]; exact hn₁ _,
        by rw[add_comm,qjc]; exact hn₂ _⟩⟩⟩
  top_mem:=⟨fun _ _=>qjd,
    ⟨by rw[Submodule.top_toAddSubgroup,AddSubgroup.index_top]; exact one_ne_zero⟩,
    by rw[Submodule.top_coe,Set.preimage_univ]; exact isOpen_univ,
    fun _=>⟨0,fun _=>qjd⟩⟩
  inj:=I.FE_inj
  img N hN:=⟨N.map I.FE,qfo I hN,fun _=>Submodule.mem_map⟩
def ckC (b:Bool):FontaineTriple p k where
  L:=I.L
  M:=(ckD I b).Hat
  F:=(ckD I b).hatF.toAddMonoidHom
  isFontaineModule:=(ckD I b).isFontaineModule I.p_mem
  r:=(ckD I b).incl∘ₗ I.r
  r_injective l m h:=by
    obtain ⟨e',he'⟩:=((ckD I b).incl_mem_range_iff (I.r l)).1 ⟨m,h.symm⟩
    exact I.rinj l e' he'.symm
  r_surjective m:=by
    obtain ⟨e,z,rfl⟩:=(ckD I b).exists_decomp m
    obtain ⟨y,e',rfl⟩:=I.surj e
    refine ⟨y,(ckD I b).incl e'+ z,?_⟩
    have hh:(ckD I b).incl (I.FE e')=(ckD I b).hatF ((ckD I b).incl e'):=rfl
    show _=(ckD I b).incl (I.r y)+ (ckD I b).hatF ((ckD I b).incl e'+ z)
    rw[map_add,map_add,hh,add_assoc]
lemma qg8 (b:Bool):Continuous ((ckD I b).incl∘ₗ I.jM):=by
  refine continuous_induced_rng.2 (continuous_pi fun N=>?_)
  have hN:IsOpen (I.jM ⁻¹' ((N:Submodule (Wk p k) I.E):Set I.E)):=N.2.2.2.1
  refine continuous_of_continuousAt_zero (qd (N:Submodule (Wk p k) I.E)∘ₗ I.jM) ?_
  rw[ContinuousAt,map_zero,nhds_discrete (qC (N:Submodule (Wk p k) I.E)),
    Filter.tendsto_pure]
  refine qjq (hN.mem_nhds ?_) fun m hm=>qn.2 hm
  show I.jM 0∈ (N:Submodule (Wk p k) I.E)
  rw[map_zero]
  exact Submodule.zero_mem _
def qo (b:Bool):Y⟶ ckC I b :=
  qK I.ιL ((ckD I b).incl∘ₗ I.jM) (qg8 I b)
    (fun m=>by
      show (ckD I b).incl (I.jM (Y.F m))=(ckD I b).hatF ((ckD I b).incl (I.jM m))
      rw[I.jM_F]
      rfl)
    fun l=>by
      show (ckD I b).incl (I.jM (Y.r l))=(ckD I b).incl (I.r (I.ιL l))
      rw[I.jM_r]
lemma qe3 (b:Bool):f≫ qo I b=0 :=
  qh (fun l=>I.ιL_f l) fun m=>by
    show (ckD I b).incl (I.jM (fM f m))=0
    rw[I.jM_f,map_zero]
variable {T:FontaineTriple p k} (t:Y⟶ T) (ht:f≫ t=0)
lemma qfy (b:Bool) (hT:b=true→ isConnected p k T) (U:Submodule (Wk p k) T.M)
 (hU:IsOpen (U:Set T.M)) (hUF:∀ m∈ U,T.F m∈ U) :
 U.comap (I.lift t ht)∈ (ckD I b).NN:=by
  refine ⟨fun e he=>?_,?_,?_,?_⟩
  · show I.lift t ht (I.FE e)∈ U
    rw[I.lift_F]
    exact hUF _ he
  · haveI:Finite (T.M⧸ U):=AddSubgroup.quotient_finite_of_isOpen U.toAddSubgroup hU
    haveI:Finite (I.E⧸ U.comap (I.lift t ht)) :=
      Finite.of_injective (Submodule.mapQ _ U (I.lift t ht) le_rfl) (by
        intro a c h
        obtain ⟨a,rfl⟩:=qjf _ a
        obtain ⟨c,rfl⟩:=qjf _ c
        rw[qjg,qjg,Submodule.mapQ_apply,Submodule.mapQ_apply,
          Submodule.Quotient.eq] at h
        rw[qjg,qjg,Submodule.Quotient.eq,Submodule.mem_comap,
          map_sub]
        exact h)
    haveI:Finite (I.E⧸ (U.comap (I.lift t ht)).toAddSubgroup) :=
      ‹Finite (I.E⧸ U.comap (I.lift t ht))›
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · have h:I.jM ⁻¹' ((U.comap (I.lift t ht):Submodule _ I.E):Set I.E) =
        (fM t) ⁻¹' (U:Set T.M):=by
      ext m
      show I.lift t ht (I.jM m)∈ U↔ fM t m∈ U
      rw[I.lift_j]
    rw[h]
    exact hU.preimage (qab t)
  · intro hb
    obtain ⟨n,hn⟩:=hT hb (U:Set T.M) (hU.mem_nhds U.zero_mem)
    refine ⟨n,fun e=>?_⟩
    show I.lift t ht ((I.FE)^[n] e)∈ U
    rw[(qjh (f:=I.lift t ht) (I.lift_F t ht) n) e]
    exact hn _
def qbv (b:Bool) (hT:b=true→ isConnected p k T):ckC I b⟶ T :=
  qK (I.liftL t ht)
    ((ckD I b).psi T.F T.isFontaineModule.exists_open_submodule (I.lift t ht) (qfy I t ht b hT))
    ((ckD I b).continuous_psi _ _ _ _)
    (fun m=>(ckD I b).psi_hatF _ _ _ _ (I.lift_F t ht) m)
    fun y=>((ckD I b).psi_incl _ _ _ _ (I.r y)).trans (I.lift_r t ht y)
lemma qdk (b:Bool) (hT:b=true→ isConnected p k T) :
 qo I b≫ qbv I t ht b hT=t :=
  qh (fun l=>I.liftL_ι t ht l)
    fun m=>((ckD I b).psi_incl T.F T.isFontaineModule.exists_open_submodule (I.lift t ht)
      (qfy I t ht b hT) (I.jM m)).trans (I.lift_j t ht m)
lemma qhu (b:Bool) {d₁ d₂:ckC I b⟶ T} (hL:∀ y,fL d₁ y=fL d₂ y)
 (hM:∀ m,fM d₁ ((ckD I b).incl (I.jM m))=fM d₂ ((ckD I b).incl (I.jM m))) :
 d₁=d₂ :=
  qh hL fun x=>DFunLike.congr_fun ((ckD I b).hat_hom_ext
    (g₁:=(fM d₁).toAddMonoidHom) (g₂:=(fM d₂).toAddMonoidHom) (qab d₁) (qab d₂)
    fun e=>DFunLike.congr_fun (I.hom_ext T.F
      ((fM d₁).toAddMonoidHom.comp (ckD I b).incl.toAddMonoidHom)
      ((fM d₂).toAddMonoidHom.comp (ckD I b).incl.toAddMonoidHom)
      (fun e=>qD d₁ ((ckD I b).incl e)) (fun e=>qD d₂ ((ckD I b).incl e)) hM
      fun y=>(qM d₁ y).trans ((congrArg T.r (hL y)).trans (qM d₂ y).symm)) e) x
lemma qe4 (b:Bool) (hT:b=true→ isConnected p k T) (d:ckC I b⟶ T)
 (hd:qo I b≫ d=t):d=qbv I t ht b hT :=
  qhu I b (fun y=>qj (p:=p) (k:=k) (by
      obtain ⟨l,hl⟩:=I.ιL_dvd y
      rw[← map_smul,← map_smul]
      refine ((congrArg (fL d) hl).symm.trans ?_).trans (congrArg (fL (qbv I t ht b hT)) hl)
      exact (congrArg (fun g=>fL g l) hd).trans
        (congrArg (fun g=>fL g l) (qdk I t ht b hT)).symm))
    fun m=>(congrArg (fun g=>fM g m) hd).trans
      (congrArg (fun g=>fM g m) (qdk I t ht b hT)).symm
lemma qe5:isConnected p k (ckC I true):=by
  intro U hU
  obtain ⟨N,hN⟩:=(ckD I true).exists_proj hU
  obtain ⟨n,hn⟩:=N.2.2.2.2 rfl
  refine ⟨n,fun m=>hN _ ?_⟩
  show (ckD I true).proj N ((⇑(ckD I true).hatF)^[n] m)=0
  obtain ⟨e,he⟩:=qb _ ((ckD I true).proj N m)
  refine ((ckD I true).proj_hatF_iter N n m).trans ?_
  rw[← he,qe2,qn]
  exact hn e
end Cok
lemma qb9 {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
 (hI:∀ {X Y:FontaineTriple p k} (f:X⟶ Y),qay f) :
 HasCokernels (FontaineTriple p k) :=
  ⟨fun f=>HasColimit.mk ⟨_,CokernelCofork.IsColimit.ofπ (qo (hI f) false)
    (qe3 (hI f) false) (fun t ht=>qbv (hI f) t ht false fun h=>(Bool.false_ne_true h).elim)
    (fun t ht=>qdk (hI f) t ht false _) (fun t ht d hd=>qe4 (hI f) t ht false _ d hd)⟩⟩
section Conn
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
  (hI:∀ {X Y:FontaineTriple p k} (f:X⟶ Y),qay f)
  {X Y:(isConnected p k).FullSubcategory} (f:X⟶ Y)
def qep:(isConnected p k).FullSubcategory:=⟨ckC (hI f.hom) true,qe5 (hI f.hom)⟩
def qZ:Y⟶ qep hI f:=ObjectProperty.homMk (qo (hI f.hom) true)
lemma qat:f≫ qZ hI f=0:=ObjectProperty.hom_ext _ (qe3 (hI f.hom) true)
variable {Z':(isConnected p k).FullSubcategory} (t:Y⟶ Z') (ht:f≫ t=0)
def qb5:qep hI f⟶ Z' :=
  ObjectProperty.homMk
    (qbv (hI f.hom) t.hom (congrArg (fun g=>g.hom) ht) true fun _=>Z'.property)
lemma qe6:qZ hI f≫ qb5 hI f t ht=t :=
  ObjectProperty.hom_ext _
    (qdk (hI f.hom) t.hom (congrArg (fun g=>g.hom) ht) true fun _=>Z'.property)
lemma qc6 (d:qep hI f⟶ Z') (hd:qZ hI f≫ d=t):d=qb5 hI f t ht :=
  ObjectProperty.hom_ext _ (qe4 (hI f.hom) t.hom (congrArg (fun g=>g.hom) ht) true
    (fun _=>Z'.property) d.hom (congrArg (fun g=>g.hom) hd))
end Conn
lemma qa6 {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k]
 [CharP k p] (hI:∀ {X Y:FontaineTriple p k} (f:X⟶ Y),qay f) :
 HasCokernels (isConnected p k).FullSubcategory :=
  ⟨fun f=>HasColimit.mk ⟨_,CokernelCofork.IsColimit.ofπ (qZ hI f) (qat hI f)
    (fun t ht=>qb5 hI f t ht) (fun t ht=>qe6 hI f t ht)
    (fun t ht d hd=>qc6 hI f t ht d hd)⟩⟩
end B3
noncomputable section B3G
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
def ckX {X Y:FontaineTriple p k} (f:X⟶ Y):qbs (Wk p k) :=
  e_W (qS f) (qV f) (qbp f) (qex f) (qfh f) (qg1 f) (qdq f)
    (qg2 f)
instance qi3 {X Y:FontaineTriple p k} (f:X⟶ Y) :
 Module.IsTorsionFree (Wk p k) (ckX f).L:=qga f
instance qix {X Y:FontaineTriple p k} (f:X⟶ Y) :
 Module.Finite (Wk p k) (ckX f).L:=qfg f
lemma qbe {X Y:FontaineTriple p k} (f:X⟶ Y) {T:FontaineTriple p k} (t:Y⟶ T)
 (ht:f≫ t=0) :
 ∃ (sL:e_L (ckX f) →ₗ[Wk p k] T.L)
 (φ:e_E (ckX f) →ₗ[Wk p k] T.M),
 (∀ l,sL (qf (ckX f) l)=qfi f t ht l) ∧
 (∀ m,φ (e_j (ckX f) m)=qdr f t ht m) ∧
 (∀ x,φ (e_r (ckX f) x)=T.r (sL x))∧ ∀ e,φ (e_F (ckX f) e)=T.F (φ e) :=
  qg7 (ckX f) rfl rfl T _ _ (qgh f t ht) (qgi f t ht)
def qa {X Y:FontaineTriple p k} (f:X⟶ Y):qay f where
  E:=e_E (ckX f)
  FE:=e_F (ckX f)
  L:=e_L (ckX f)
  freeL:=qjn
  finL:=inferInstance
  jM:=e_j (ckX f)∘ₗ qN f
  r:=e_r (ckX f)
  ιL:=qf (ckX f)∘ₗ qQ f
  jM_F m:=qem (ckX f) (qN f m)
  jM_r l:=(qc5 (ckX f) (qQ f l)).symm
  ιL_f l:=(congrArg (qf (ckX f)) (qf9 f l)).trans (map_zero (qf (ckX f)))
  jM_f m:=(congrArg (e_j (ckX f)) (qgf f m)).trans (map_zero (e_j (ckX f)))
  ιL_dvd y:=by
    obtain ⟨l,hl⟩:=qar f y.1
    exact ⟨l,(congrArg (qf (ckX f)) hl).trans (qbt (ckX f) y)⟩
  FE_inj:=qgm (ckX f)
  p_mem:=qgn (ckX f)
  surj:=qe0 (ckX f)
  rinj:=qg5 (ckX f)
  liftL t ht:=(qbe f t ht).choose
  lift t ht:=(qbe f t ht).choose_spec.choose
  liftL_ι t ht l:=(qbe f t ht).choose_spec.choose_spec.1 (qQ f l)
  lift_j t ht m:=(qbe f t ht).choose_spec.choose_spec.2.1 (qN f m)
  lift_r t ht y:=(qbe f t ht).choose_spec.choose_spec.2.2.1 y
  lift_F t ht e:=(qbe f t ht).choose_spec.choose_spec.2.2.2 e
  hom_ext G g₁ g₂ h₁ h₂ hj hr:=qe1 (ckX f) G g₁ g₂ h₁ h₂ (fun m=>by
    obtain ⟨m,rfl⟩:=qG f m
    exact hj m) hr
lemma qc7:HasCokernels (FontaineTriple p k) :=
  qb9 fun f=>qa f
lemma qbl:HasCokernels (isConnected p k).FullSubcategory :=
  qa6 fun f=>qa f
end B3G
noncomputable section B4
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k]
lemma b4fin_biprod.{w,v} {C:Type w} [Category.{v} C] [Preadditive C] (Z:C)
 (hZ:𝟙 Z=0) (hb:∀ X Y:C,∃ b:BinaryBicone X Y,
 b.fst≫ b.inl+ b.snd≫ b.inr=𝟙 b.pt):HasFiniteBiproducts C:=by
  have h0:HasZeroObject C:=((IsZero.iff_id_eq_zero Z).2 hZ).hasZeroObject
  have h2:HasBinaryBiproducts C:=⟨fun X Y=>by
    obtain ⟨b,h⟩:=hb X Y
    exact hasBinaryBiproduct_of_total b h⟩
  have h3:HasFiniteProducts C:=hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts
def qu (X Y:FontaineTriple p k):FontaineTriple p k where
  L:=X.L× Y.L
  M:=X.M× Y.M
  F:=X.F.prodMap Y.F
  isFontaineModule:=qk
    (qbm (IsFontaineModule.pre X.isFontaineModule)
      (IsFontaineModule.pre Y.isFontaineModule)) fun m=>by
    obtain ⟨a,ha⟩:=X.isFontaineModule.p_smul_mem m.1
    obtain ⟨b,hb⟩:=Y.isFontaineModule.p_smul_mem m.2
    exact ⟨(a,b),Prod.ext ha hb⟩
  r:=X.r.prodMap Y.r
  r_injective l m h:=by
    obtain ⟨a,ha⟩:=X.r_injective l.1 m.1 (congrArg Prod.fst h)
    obtain ⟨b,hb⟩:=Y.r_injective l.2 m.2 (congrArg Prod.snd h)
    exact ⟨(a,b),Prod.ext ha hb⟩
  r_surjective m:=by
    obtain ⟨a,a',ha⟩:=X.r_surjective m.1
    obtain ⟨b,b',hb⟩:=Y.r_surjective m.2
    exact ⟨(a,b),(a',b'),Prod.ext ha hb⟩
def qcq (X Y:FontaineTriple p k):X⟶ qu X Y :=
  qK (Y:=qu X Y) (LinearMap.inl (Wk p k) X.L Y.L)
    (LinearMap.inl (Wk p k) X.M Y.M)
    (by
      show Continuous fun x:X.M=>(x,(0:Y.M))
      exact continuous_id.prodMk continuous_const)
    (fun _=>Prod.ext rfl (map_zero Y.F).symm) (fun _=>Prod.ext rfl (map_zero Y.r).symm)
def qcr (X Y:FontaineTriple p k):Y⟶ qu X Y :=
  qK (Y:=qu X Y) (LinearMap.inr (Wk p k) X.L Y.L)
    (LinearMap.inr (Wk p k) X.M Y.M)
    (by
      show Continuous fun y:Y.M=>((0:X.M),y)
      exact continuous_const.prodMk continuous_id)
    (fun _=>Prod.ext (map_zero X.F).symm rfl) (fun _=>Prod.ext (map_zero X.r).symm rfl)
def qcs (X Y:FontaineTriple p k):qu X Y⟶ X :=
  qK (X:=qu X Y) (LinearMap.fst (Wk p k) X.L Y.L)
    (LinearMap.fst (Wk p k) X.M Y.M) continuous_fst (fun _=>rfl) (fun _=>rfl)
def qct (X Y:FontaineTriple p k):qu X Y⟶ Y :=
  qK (X:=qu X Y) (LinearMap.snd (Wk p k) X.L Y.L)
    (LinearMap.snd (Wk p k) X.M Y.M) continuous_snd (fun _=>rfl) (fun _=>rfl)
lemma qfz (X Y:FontaineTriple p k) :
 qcq X Y≫ qcs X Y=𝟙 X∧ qcq X Y≫ qct X Y=0 ∧
 qcr X Y≫ qcs X Y=0∧ qcr X Y≫ qct X Y=𝟙 Y:=by
  refine ⟨?_,?_,?_,?_⟩ <;> exact qh (fun _=>rfl) fun _=>rfl
lemma qed (X Y:FontaineTriple p k) :
 qcs X Y≫ qcq X Y+ qct X Y≫ qcr X Y=𝟙 (qu X Y) :=
  qh (fun l=>Prod.ext (add_zero (Prod.fst (α:=X.L) (β:=Y.L) l))
      (zero_add (Prod.snd (α:=X.L) (β:=Y.L) l)))
    (fun m=>Prod.ext (add_zero (Prod.fst (α:=X.M) (β:=Y.M) m))
      (zero_add (Prod.snd (α:=X.M) (β:=Y.M) m)))
lemma qgo:IsFontaineModule p k (M:=PUnit.{u+ 1}) 0 where
  topologicalAddGroup :=
    { continuous_add:=continuous_of_discreteTopology
      continuous_neg:=continuous_of_discreteTopology }
  compactSpace:=inferInstance
  t2Space:=inferInstance
  exists_open_submodule U hU :=
    ⟨⊤,isOpen_discrete _,fun _ _=>qjd,fun m _=>by
      have h:=mem_of_mem_nhds hU
      rwa[Subsingleton.elim m 0]⟩
  map_smul _ _:=rfl
  continuous:=continuous_of_discreteTopology
  injective _ _ _:=rfl
  p_smul_mem _:=⟨0,rfl⟩
variable (p k) in
def qcu:FontaineTriple p k where
  L:=PUnit.{u+ 1}
  M:=PUnit.{u+ 1}
  F:=0
  isFontaineModule:=qgo
  r:=0
  r_injective _ _ _:=⟨0,rfl⟩
  r_surjective _:=⟨0,0,rfl⟩
lemma qde:𝟙 (qcu p k)=0:=qh (fun _=>rfl) (fun _=>rfl)
lemma qfp:HasFiniteBiproducts (FontaineTriple p k) :=
  b4fin_biprod (qcu p k) qde fun X Y =>
    have h:=qfz X Y
    ⟨⟨qu X Y,qcs X Y,qct X Y,qcq X Y,qcr X Y,h.1,h.2.1,h.2.2.1,
      h.2.2.2⟩,qed X Y⟩
lemma qdx:isConnected p k (qcu p k):=fun U hU=>⟨0,fun m=>by
  have h:(0:PUnit.{u+ 1})∈ U:=mem_of_mem_nhds hU
  exact h⟩
lemma qdy (X Y:FontaineTriple p k) (n:ℕ) (a:X.M) (b:Y.M) :
 ((qu X Y).F)^[n] (show (qu X Y).M from (a,b)) =
 ((X.F)^[n] a,(Y.F)^[n] b):=by
  induction n generalizing a b with
  | zero=>rfl
  | succ n ih=>exact ih (X.F a) (Y.F b)
lemma qcv {X Y:FontaineTriple p k} (hX:isConnected p k X)
 (hY:isConnected p k Y) (V:Set (X.M× Y.M)) (hV:V∈ 𝓝 ((0:X.M),(0:Y.M))) :
 ∃ n:ℕ,∀ m:X.M× Y.M,((X.F)^[n] m.1,(Y.F)^[n] m.2)∈ V:=by
  rw[nhds_prod_eq,Filter.mem_prod_iff] at hV
  obtain ⟨t₁,ht₁,t₂,ht₂,hsub⟩:=hV
  obtain ⟨a,ha⟩:=hX t₁ ht₁
  obtain ⟨b,hb⟩:=hY t₂ ht₂
  refine ⟨a+ b,fun m=>hsub ⟨?_,?_⟩⟩
  · show (X.F)^[a+ b] m.1∈ t₁
    rw[qjc]
    exact ha _
  · show (Y.F)^[a+ b] m.2∈ t₂
    rw[add_comm a b,qjc]
    exact hb _
lemma qdz {X Y:FontaineTriple p k} (hX:isConnected p k X)
 (hY:isConnected p k Y):isConnected p k (qu X Y):=by
  intro U hU
  obtain ⟨n,hn⟩:=qcv hX hY U hU
  refine ⟨n,fun m=>?_⟩
  exact (congrArg (fun z:(qu X Y).M=>z∈ U) (qdy X Y n (Prod.fst (α:=X.M)
    (β:=Y.M) m) (Prod.snd (α:=X.M) (β:=Y.M) m))).mpr (hn m)
lemma qm {X Y:(isConnected p k).FullSubcategory} {f g:X⟶ Y}
 (h:f.hom=g.hom):f=g :=
  ObjectProperty.hom_ext _ h
lemma qdh:HasFiniteBiproducts (isConnected p k).FullSubcategory :=
  b4fin_biprod ⟨qcu p k,qdx⟩ (qm qde) fun ⟨X,hX⟩ ⟨Y,hY⟩ =>
    have h:=qfz X Y
    ⟨⟨⟨qu X Y,qdz hX hY⟩,ObjectProperty.homMk (qcs X Y),
      ObjectProperty.homMk (qct X Y),ObjectProperty.homMk (qcq X Y),
      ObjectProperty.homMk (qcr X Y),qm h.1,qm h.2.1,qm h.2.2.1,
      qm h.2.2.2⟩,qm (qed X Y)⟩
lemma qe7 {Z W:FontaineTriple p k} (hW:isConnected p k W) (t:Z⟶ W)
 (h:∀ l,fL t l=0) (m:Z.M):fM t m=0:=by
  have key:∀ (n:ℕ) (m:Z.M),∃ m',fM t m=(W.F)^[n] (fM t m'):=by
    intro n
    induction n with
    | zero=>exact fun m=>⟨m,rfl⟩
    | succ n ih =>
      intro m
      obtain ⟨m₁,h₁⟩:=ih m
      obtain ⟨l,m₂,h₂⟩:=Z.r_surjective m₁
      refine ⟨m₂,?_⟩
      rw[h₁,h₂,map_add,qM,h l,map_zero,zero_add,qD,qi8]
  by_contra hne
  obtain ⟨n,hn⟩:=hW _ (compl_singleton_mem_nhds (Ne.symm hne))
  obtain ⟨m',hm'⟩:=key n m
  exact qjm.1 (hn (fM t m')) hm'.symm
lemma qcw {Z W:FontaineTriple p k} (hW:isConnected p k W) (f g:Z⟶ W)
 (h:∀ l,fL f l=fL g l):f=g :=
  qh h fun m =>
    sub_eq_zero.1 (qe7 hW (f- g) (fun l=>sub_eq_zero.2 (h l)) m)
section Conn
variable [Finite k] [CharP k p]
def qaj (X:FontaineTriple p k) (hp:∀ m:X.M,(p:Wk p k)• m=0):X⟶ X :=
  qK ((p:Wk p k)• LinearMap.id) 0
    (by
      show Continuous fun _:X.M=>(0:X.M)
      exact continuous_const)
    (fun _=>(map_zero X.F).symm) fun l=>by
      rw[qi9,LinearMap.smul_apply,qjk,map_smul,hp]
lemma qci (X:FontaineTriple p k) (hp:∀ m:X.M,(p:Wk p k)• m=0)
 (l:X.L):fL (qaj X hp) l=(p:Wk p k)• l:=by
  rw[qaj,qfc,LinearMap.smul_apply,qjk]
lemma qd0 {X Z:FontaineTriple p k} (hX:isConnected p k X)
 (hp:∀ m:X.M,(p:Wk p k)• m=0) (g h:Z⟶ X)
 (e:g≫ qaj X hp=h≫ qaj X hp):g=h:=by
  refine qcw hX g h fun l=>?_
  have e1:=congrArg (fun φ:Z⟶ X=>fL φ l) e
  simp only[qi,qci] at e1
  exact qj e1
lemma qeq {X Z:FontaineTriple p k} (hZ:isConnected p k Z)
 (hp:∀ m:X.M,(p:Wk p k)• m=0) (g h:X⟶ Z)
 (e:qaj X hp≫ g=qaj X hp≫ h):g=h:=by
  refine qcw hZ g h fun l=>?_
  have e1:=congrArg (fun φ:X⟶ Z=>fL φ l) e
  simp only[qi,qci,map_smul] at e1
  exact qj e1
lemma b4bal.{w,v} {C:Type w} [Category.{v} C] (_:Abelian C) {X Y:C} (f:X⟶ Y)
 (_:Mono f) (_:Epi f):IsIso f :=
  isIso_of_mono_of_epi f
lemma qcj (X:FontaineTriple p k) (hX:isConnected p k X)
 (hp:∀ m:X.M,(p:Wk p k)• m=0)
 (hL:¬ ∀ l:X.L,∃ l',(p:Wk p k)• l'=l) :
 IsEmpty (Abelian (isConnected p k).FullSubcategory):=by
  refine ⟨fun hA=>hL fun l=>?_⟩
  let G:(isConnected p k).FullSubcategory:=⟨X,hX⟩
  let t:G⟶ G:=ObjectProperty.homMk (qaj X hp)
  have h1:Mono t:=⟨fun {Z} g h e=>qm (qd0 hX hp g.hom h.hom
    (congrArg (fun φ:Z⟶ G=>φ.hom) e))⟩
  have h2:Epi t:=⟨fun {Z} g h e=>qm (qeq Z.property hp g.hom h.hom
    (congrArg (fun φ:G⟶ Z=>φ.hom) e))⟩
  obtain ⟨g,-,hg⟩:=(b4bal hA t h1 h2).out
  have e:g.hom≫ qaj X hp=𝟙 X:=congrArg (fun φ:G⟶ G=>φ.hom) hg
  have e1:=congrArg (fun φ:X⟶ X=>fL φ l) e
  simp only[qi,qci,qhm,qjk] at e1
  exact ⟨_,e1⟩
lemma qgp (c:ℕ→ Qn p k 1):(p:Wk p k)• c=0 :=
  funext fun i=>qB (c i)
lemma qdt (h:∃ a:Wk p k,(p:Wk p k)* a=1):False :=
  (WittVector.irreducible p).not_isUnit (isUnit_iff_exists_inv.2 h)
lemma qbw:IsEmpty (Abelian (isConnected p k).FullSubcategory) :=
  qcj (Ga p k) qc1 (fun m=>qgp m) fun h=>by
    obtain ⟨a,ha⟩:=h (1:Wk p k)
    exact qdt ⟨a,(smul_eq_mul (p:Wk p k) a).symm.trans ha⟩
lemma qd1 (X:FontaineTriple p k) (n:ℕ) (a:Wk p k) (m:X.M) :
 ∃ b:Wk p k,(X.F)^[n] (b• m)=a• (X.F)^[n] m:=by
  induction n generalizing a with
  | zero=>exact ⟨a,rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩:=qT a
    obtain ⟨c,hc⟩:=ih b
    refine ⟨c,?_⟩
    rw[qi6,qi6,hc,
      X.isFontaineModule.map_smul,hb]
def b4D (X:FontaineTriple p k):Submodule (Wk p k) X.M where
  carrier:={m | ∀ n:ℕ,∃ m',(X.F)^[n] m'=m}
  add_mem' {a b} ha hb n:=by
    obtain ⟨a',ha'⟩:=ha n
    obtain ⟨b',hb'⟩:=hb n
    exact ⟨a'+ b',by rw[iterate_map_add,ha',hb']⟩
  zero_mem' n:=⟨0,qjr (map_zero X.F) n⟩
  smul_mem' a m hm n:=by
    obtain ⟨m',hm'⟩:=hm n
    obtain ⟨b,hb⟩:=qd1 X n a m'
    exact ⟨b• m',by rw[hb,hm']⟩
lemma qer (X:FontaineTriple p k):IsClosed (b4D X:Set X.M):=by
  have h:(b4D X:Set X.M)=⋂ n:ℕ,Set.range ((X.F)^[n]):=by
    ext m
    rw[Set.mem_iInter]
    rfl
  rw[h]
  exact isClosed_iInter fun n =>
    (isCompact_range (X.isFontaineModule.continuous.iterate n)).isClosed
lemma qf0 (X:FontaineTriple p k):∀ m∈ b4D X,X.F m∈ b4D X:=by
  intro m hm n
  have hm:∀ n:ℕ,∃ m',(X.F)^[n] m'=m:=hm
  obtain ⟨m',h⟩:=hm n
  exact ⟨X.F m',(qi8 X.F n m').symm.trans
    ((qi6 X.F n m').trans (congrArg X.F h))⟩
lemma qee (X:FontaineTriple p k):∀ m∈ b4D X,∃ m'∈ b4D X,X.F m'=m:=by
  intro m hm
  have hm:∀ n:ℕ,∃ m',(X.F)^[n] m'=m:=hm
  obtain ⟨m₁,h₁⟩:=hm 1
  have h₁':X.F m₁=m:=h₁
  refine ⟨m₁,fun n=>?_,h₁'⟩
  obtain ⟨m',h'⟩:=hm (n+ 1)
  rw[qi6] at h'
  exact ⟨m',X.isFontaineModule.injective (h'.trans h₁'.symm)⟩
def qf1 (X:FontaineTriple p k):FontaineTriple p k where
  L:=PUnit.{u+ 1}
  M:=b4D X
  F:=qal X.F (b4D X) (qf0 X)
  isFontaineModule:=qE (IsFontaineModule.pre X.isFontaineModule) (b4D X)
    (qer X) (qf0 X) fun _ hm=>qee X _ ((b4D X).smul_mem _ hm)
  r:=0
  r_injective _ _ _:=⟨0,rfl⟩
  r_surjective m:=by
    obtain ⟨m',hm',h⟩:=qee X m m.2
    exact ⟨0,⟨m',hm'⟩,Subtype.ext (h.symm.trans (zero_add (X.F m')).symm)⟩
def qc8 (X:FontaineTriple p k):qf1 X⟶ X :=
  qK (X:=qf1 X) 0 (b4D X).subtype continuous_subtype_val (fun _=>rfl)
    (fun _=>(map_zero X.r).symm)
lemma qes {C I Y:FontaineTriple p k} (g:C⟶ I) (i:I⟶ Y) [Mono i]
 (hY:isConnected p k Y) (d:C.M) (hd:d≠ 0) (h:∀ n:ℕ,∃ m,(C.F)^[n] m=d) :
 ¬ Mono g:=by
  intro hg
  have h1:(qc8 C≫ g)≫ i=0≫ i:=qcw hY _ _ fun l=>by
    show fL i (fL g 0)=fL i 0
    exact congrArg (fL i) (map_zero (fL g))
  have h2:qc8 C=0:=(cancel_mono g).1 (((cancel_mono i).1 h1).trans zero_comp.symm)
  have h3:fM (qc8 C) (⟨d,h⟩:b4D C)=0:=by rw[h2]; rfl
  exact hd h3
lemma qfq (X:FontaineTriple p k) (S:Set X.M) (hS:IsClosed S)
 (h:∀ n:ℕ,∃ m,(X.F)^[n] m∈ S):∃ d∈ S,∀ n:ℕ,∃ m,(X.F)^[n] m=d:=by
  have hc:∀ n:ℕ,IsClosed (Set.range ((X.F)^[n])∩ S):=fun n =>
    (isCompact_range (X.isFontaineModule.continuous.iterate n)).isClosed.inter hS
  have hne:(⋂ n:ℕ,Set.range ((X.F)^[n])∩ S).Nonempty:=by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n=>Set.range ((X.F)^[n])∩ S) ?_ ?_ (hc 0).isCompact hc
    · rintro n _ ⟨⟨m,rfl⟩,hm⟩
      exact ⟨⟨X.F m,(qi8 X.F n m).symm⟩,hm⟩
    · intro n
      obtain ⟨m,hm⟩:=h n
      exact ⟨_,⟨m,rfl⟩,hm⟩
  obtain ⟨d,hd⟩:=hne
  rw[Set.mem_iInter] at hd
  exact ⟨d,(hd 0).2,fun n=>(hd n).1⟩
end Conn
end B4
noncomputable section B4T
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
lemma qbj (a:Wk p k) (x:Qn p k 1) :
 ((p:Wk p k)* a)• x=0:=by
  rw[mul_smul]
  exact qB (a• x)
lemma qg9:(1:Qn p k 1)≠ 0:=by
  intro h
  obtain ⟨l,hl⟩:=qcb (l:=(1:Wk p k)) ((map_one (qmk 1)).trans h)
  have e:(p:Wk p k)* l=1:=hl.symm
  exact qdt ⟨l,e⟩
lemma qfr (m:(ℕ→ Qn p k 1)× Qn p k 1) :
 ∃ (l:Wk p k) (m':(ℕ→ Qn p k 1)× Qn p k 1),
 m=l• ((qam 1,1):(ℕ→ Qn p k 1)× Qn p k 1) +
 (Fsh 1).prodMap (sig 1).toAddMonoidHom m':=by
  obtain ⟨l,a,ha⟩:=qdn m.1
  obtain ⟨x,hx⟩:=qy 1 (m.2- l• (1:Qn p k 1))
  refine ⟨l,(a,x),Prod.ext ha ?_⟩
  show m.2=l• (1:Qn p k 1)+ sig 1 x
  rw[hx,add_sub_cancel]
variable (p k) in
def Tc:FontaineTriple p k where
  L:=Wk p k
  M:=(ℕ→ Qn p k 1)× Qn p k 1
  F:=(Fsh 1).prodMap (sig 1).toAddMonoidHom
  isFontaineModule:=qk (qbm (qbz 1) (qgz 1)) fun m =>
    ⟨0,(map_zero _).trans (Prod.ext (funext fun i=>(qB (m.1 i)).symm)
      (qB m.2).symm)⟩
  r:=LinearMap.toSpanSingleton (Wk p k) _
    ((qam 1,1):(ℕ→ Qn p k 1)× Qn p k 1)
  r_injective l m h:=qd5 l m.1 (congrArg Prod.fst h)
  r_surjective m:=qfr m
lemma qif (a:Wk p k) :
 (Tc p k).r a=a• ((qam 1,1):(ℕ→ Qn p k 1)× Qn p k 1):=rfl
variable (p k) in
def qaz (m:(Tc p k).M):Qn p k 1:=Prod.snd (α:=ℕ→ Qn p k 1) (β:=Qn p k 1) m
lemma qd2 (n:ℕ) (m:(Tc p k).M) :
 qaz p k (((Tc p k).F)^[n] m)=(sig 1)^[n] (qaz p k m):=by
  induction n generalizing m with
  | zero=>rfl
  | succ n ih =>
    rw[qi8,qi8,ih]
    rfl
lemma qd3:Continuous (qaz p k):=continuous_snd
lemma qdi (n:ℕ) :
 qaz p k (((Tc p k).F)^[n] ((Tc p k).r (1:Wk p k)))=1:=by
  have h:qaz p k ((Tc p k).r (1:Wk p k))=1 :=
    congrArg (qaz p k) ((qif (1:Wk p k)).trans (one_smul (Wk p k) _))
  rw[qd2,h]
  exact qjr (qf5 1) n
end B4T
noncomputable section B1b
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
def yv:ℕ→ Qn p k 2:=Pi.single 1 1
def zv:ℕ→ Qn p k 2:=Pi.single 0 (qmk 2 p)
lemma qb6:yv (p:=p) (k:=k) 0=0:=Pi.single_eq_of_ne (by decide) 1
lemma qdu:yv (p:=p) (k:=k) 1=1:=Pi.single_eq_same 1 1
lemma qcx (j:ℕ):yv (p:=p) (k:=k) (j+ 1+ 1)=0 :=
  Pi.single_eq_of_ne (by omega) 1
lemma qbf:zv (p:=p) (k:=k) 0=qmk 2 p:=Pi.single_eq_same 0 _
lemma qb7 (j:ℕ):zv (p:=p) (k:=k) (j+ 1)=0 :=
  Pi.single_eq_of_ne (Nat.succ_ne_zero j) _
lemma qe8:zv (p:=p) (k:=k) 1=0:=qb7 0
lemma qef:qmk (p:=p) (k:=k) 2 ((p:Wk p k)* p)=0 :=
  (qx 2 _).mpr ⟨1,by ring⟩
lemma qe9:(p:Wk p k)• zv (p:=p) (k:=k)=0:=by
  funext i
  cases i with
  | zero=>rw[Pi.smul_apply,qbf,ql,qef]; rfl
  | succ j=>rw[Pi.smul_apply,qb7,smul_zero]; rfl
lemma qeg (n:ℕ) (c:ℕ→ Qn p k n):Fsh n c 1=sig n (c 0):=rfl
def MXs:Submodule (Wk p k) (ℕ→ Qn p k 2) where
  carrier:={c | ∃ b,c 0=qmk 2 p* b}
  add_mem' {a b} ha hb:=by
    obtain ⟨x,hx⟩:=ha
    obtain ⟨y,hy⟩:=hb
    exact ⟨x+ y,by rw[Pi.add_apply,hx,hy,mul_add]⟩
  zero_mem':=by
    show ∃ b,(0:ℕ→ Qn p k 2) 0=qmk 2 p* b
    exact ⟨0,by rw[mul_zero]; rfl⟩
  smul_mem' a c hc:=by
    obtain ⟨x,hx⟩:=hc
    exact ⟨qmk 2 a* x,by rw[Pi.smul_apply,hx,qU]; ring⟩
lemma qae {c:ℕ→ Qn p k 2}:c∈ MXs↔ ∃ b,c 0=qmk 2 p* b:=Iff.rfl
lemma qet:IsClosed (MXs (p:=p) (k:=k):Set (ℕ→ Qn p k 2)):=by
  show IsClosed ((fun c:ℕ→ Qn p k 2=>c 0) ⁻¹' {x:Qn p k 2 | ∃ b,x=qmk 2 p* b})
  exact IsClosed.preimage (f:=fun c:ℕ→ Qn p k 2=>c 0) (continuous_apply 0)
    (isClosed_discrete _)
lemma qa4:∀ c∈ MXs (p:=p) (k:=k),Fsh 2 c∈ MXs (p:=p) (k:=k) :=
  fun c _=>qae.mpr ⟨0,by rw[qac,mul_zero]⟩
lemma qhv:∀ c∈ MXs (p:=p) (k:=k),
    ∃ c'∈ MXs (p:=p) (k:=k),Fsh 2 c'=(p:Wk p k)• c:=by
  intro c hc
  obtain ⟨b,hb⟩:=qae.mp hc
  have hc':∀ j,sig 2 (Classical.choose (qy 2 ((p:Wk p k)• c (j+ 1)))) =
      (p:Wk p k)• c (j+ 1):=fun j=>Classical.choose_spec (qy 2 _)
  obtain ⟨e,he⟩:=qy 2 (c 1)
  refine ⟨fun j=>Classical.choose (qy 2 ((p:Wk p k)• c (j+ 1))),
    qae.mpr ⟨e,qc0 2 ?_⟩,?_⟩
  · rw[hc',map_mul,qeh,he,qU]
  · funext i
    cases i with
    | zero =>
      rw[qac,Pi.smul_apply,hb,qU,← mul_assoc,← map_mul,qef,
        zero_mul]
    | succ j=>exact hc' j
def qaa:(Fin 2→ Wk p k) →ₗ[Wk p k] (ℕ→ Qn p k 2) :=
  (LinearMap.proj (R:=Wk p k) (φ:=fun _:Fin 2=>Wk p k) 0).smulRight yv +
    (LinearMap.proj (R:=Wk p k) (φ:=fun _:Fin 2=>Wk p k) 1).smulRight zv
lemma qg (l:Fin 2→ Wk p k):qaa l=l 0• yv+ l 1• zv:=rfl
lemma qfa (l:Fin 2→ Wk p k):qaa l∈ MXs (p:=p) (k:=k):=by
  refine qae.mpr ⟨qmk 2 (l 1),?_⟩
  rw[qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qb6,qbf,smul_zero,
    zero_add,ql,← map_mul,mul_comm]
def rX:(Fin 2→ Wk p k) →ₗ[Wk p k] MXs (p:=p) (k:=k) :=
  LinearMap.codRestrict MXs qaa qfa
lemma qgq (l:Fin 2→ Wk p k) (m:MXs (p:=p) (k:=k))
    (h:rX l=qal (Fsh 2) MXs qa4 m):∃ l',l=(p:Wk p k)• l':=by
  have h':qaa l=Fsh 2 m.1:=congrArg Subtype.val h
  have h0:=congrFun h' 0
  have h1:=congrFun h' 1
  rw[qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qb6,qbf,smul_zero,
    zero_add,ql,qac,qx] at h0
  obtain ⟨c,hc⟩:=h0
  obtain ⟨b,hb⟩:=qae.mp m.2
  obtain ⟨e,he⟩:=qF 2 (sig 2 b)
  rw[qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qdu,qe8,smul_zero,
    add_zero,qeg,hb,map_mul,qeh,← he,← map_one (qmk (p:=p) (k:=k) 2),ql,
    mul_one,← map_mul,← sub_eq_zero,← map_sub,qx] at h1
  obtain ⟨d,hd⟩:=h1
  refine ⟨![e+ p* d,c],funext fun i=>?_⟩
  fin_cases i
  · show l 0=(p:Wk p k)* (e+ p* d)
    linear_combination hd
  · show l 1=(p:Wk p k)* c
    apply mul_right_cancel₀ (qcm (p:=p) (k:=k))
    linear_combination hc
lemma qfs (m:MXs (p:=p) (k:=k)) :
    ∃ (l:Fin 2→ Wk p k) (m':MXs (p:=p) (k:=k)),
      m=rX l+ qal (Fsh 2) MXs qa4 m':=by
  obtain ⟨b,hb⟩:=qae.mp m.2
  obtain ⟨l0,hl0⟩:=qF 2 (m.1 1)
  obtain ⟨l1,hl1⟩:=qF 2 b
  let c':ℕ→ Qn p k 2:=fun j =>
    if j=0 then 0 else Classical.choose (qy 2 (m.1 (j+ 1)))
  have hc'0:c' 0=0:=if_pos rfl
  have hc':∀ j,c' (j+ 1)=Classical.choose (qy 2 (m.1 (j+ 1+ 1))) :=
    fun j=>if_neg (Nat.succ_ne_zero j)
  refine ⟨![l0,l1],⟨c',qae.mpr ⟨0,by rw[hc'0,mul_zero]⟩⟩,
    Subtype.ext (funext fun i=>?_)⟩
  rcases i with _ | _ | j
  · show m.1 0=(qaa ![l0,l1]+ Fsh 2 c') 0
    rw[Pi.add_apply,qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qb6,qbf,
      qac,smul_zero,zero_add,add_zero,hb,ql]
    show qmk (p:=p) (k:=k) 2 (p:Wk p k)* b=qmk 2 (l1* (p:Wk p k))
    rw[← hl1,← map_mul,mul_comm]
  · show m.1 1=(qaa ![l0,l1]+ Fsh 2 c') 1
    rw[Pi.add_apply,qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qdu,qe8,
      qeg,hc'0,map_zero,smul_zero,add_zero,add_zero]
    show m.1 1=l0• (1:Qn p k 2)
    rw[← hl0, ← map_one (qmk (p:=p) (k:=k) 2),ql,mul_one]
  · show m.1 (j+ 1+ 1)=(qaa ![l0,l1]+ Fsh 2 c') (j+ 1+ 1)
    rw[Pi.add_apply,qg,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,qcx,
      qb7,smul_zero,smul_zero,zero_add,zero_add,qbg,hc']
    exact (Classical.choose_spec (qy 2 (m.1 (j+ 1+ 1)))).symm
variable (p k) in
def Xc:FontaineTriple p k where
  L:=Fin 2→ Wk p k
  M:=MXs (p:=p) (k:=k)
  F:=qal (Fsh 2) MXs qa4
  isFontaineModule:=qE (qbz 2) MXs qet qa4 qhv
  r:=rX
  r_injective l m h:=qgq l m h
  r_surjective m:=qfs m
lemma qft (U:Set (MXs (p:=p) (k:=k))) (hU:U∈ 𝓝 (0:MXs (p:=p) (k:=k))) :
    ∃ n:ℕ,∀ m,(qal (Fsh 2) MXs qa4)^[n] m∈ U:=by
  obtain ⟨V,hV0,hVU⟩:=(mem_nhds_subtype _ 0 U).mp hU
  obtain ⟨n,hn⟩:=qce 2 hV0
  refine ⟨n,fun m=>hVU ?_⟩
  have h:=hn _ fun i hi=>qca 2 n (m:ℕ→ Qn p k 2) i hi
  rw[← qcd (Fsh 2) MXs qa4 n m] at h
  exact h
lemma qgr:isConnected p k (Xc p k):=fun U hU=>qft U hU
def e0:Fin 2→ Wk p k:=Pi.single 0 1
def e1:Fin 2→ Wk p k:=Pi.single 1 1
lemma qfu:e0 (p:=p) (k:=k) 0=1:=Pi.single_eq_same 0 1
lemma qha:e0 (p:=p) (k:=k) 1=0:=Pi.single_eq_of_ne (by decide) 1
lemma qig:e1 (p:=p) (k:=k) 0=0:=Pi.single_eq_of_ne (by decide) 1
lemma qhb:e1 (p:=p) (k:=k) 1=1:=Pi.single_eq_same 1 1
lemma qhw:(Xc p k).F ((Xc p k).r e1)=(p:Wk p k)• (Xc p k).r e0:=by
  apply Subtype.ext
  show Fsh (p:=p) (k:=k) 2 (qaa e1)=(p:Wk p k)• qaa (p:=p) (k:=k) e0
  rw[qg,qg,qig,qhb,qfu,qha,zero_smul,one_smul,zero_add,zero_smul,
    one_smul,add_zero]
  funext i
  rcases i with _ | _ | j
  · show (0:Qn p k 2)=(p:Wk p k)• yv (p:=p) (k:=k) 0
    rw[qb6,smul_zero]
  · show sig (p:=p) (k:=k) 2 (zv 0)=(p:Wk p k)• yv (p:=p) (k:=k) 1
    rw[qbf,qdu,qeh,← map_one (qmk (p:=p) (k:=k) 2),ql,mul_one]
  · show sig (p:=p) (k:=k) 2 (zv (j+ 1)) =
      (p:Wk p k)• yv (p:=p) (k:=k) (j+ 1+ 1)
    rw[qb7,qcx,map_zero,smul_zero]
def gX:(Fin 2→ Wk p k) →ₗ[Wk p k] Wk p k :=
  (p:Wk p k)• LinearMap.proj (R:=Wk p k)
    (φ:=fun _:Fin 2=>Wk p k) 1
lemma qck (l:Fin 2→ Wk p k):gX l=(p:Wk p k)* l 1:=rfl
lemma qhx:gX (e1 (p:=p) (k:=k))=p:=by rw[qck,qhb,mul_one]
lemma qdf {M N:Type*} [AddCommGroup M] [Module (Wk p k) M] [TopologicalSpace M]
 [AddCommGroup N] [Module (Wk p k) N] [TopologicalSpace N] :
 Continuous (0:M →ₗ[Wk p k] N) :=
  (continuous_const (y:=(0:N))).congr fun _=>rfl
lemma qih (l:Fin 2→ Wk p k) :
 (0:MXs (p:=p) (k:=k) →ₗ[Wk p k] (ℕ→ Qn p k 1)) (rX l)=gX l• qam 1:=by
  rw[qi9,qck]
  funext i
  exact (qbj (l 1) (qam 1 i)).symm
lemma qii (l:Fin 2→ Wk p k) :
 (0:MXs (p:=p) (k:=k) →ₗ[Wk p k] ((ℕ→ Qn p k 1)× Qn p k 1)) (rX l) =
      gX l• ((qam 1,1):(ℕ→ Qn p k 1)× Qn p k 1):=by
  rw[qi9,qck]
  exact Prod.ext (funext fun i=>(qbj (l 1) (qam 1 i)).symm) (qbj (l 1) 1).symm
variable (p k) in
def fX:Xc p k⟶ Ga p k :=
  qK gX 0 qdf (fun m=>by rw[qi9,qi9,map_zero])
    qih
variable (p k) in
def tX:Xc p k⟶ Tc p k :=
  qK gX 0 qdf (fun m=>by rw[qi9,qi9,map_zero])
    qii
lemma qhy:fL (tX p k) e1=(p:Wk p k)• ((1:Wk p k):(Tc p k).L) :=
  (qhx (p:=p) (k:=k)).trans (mul_one _).symm
def sL:(Fin 2→ Wk p k) →ₗ[Wk p k] (Fin 2→ Wk p k) :=
  (p:Wk p k)• (LinearMap.proj (R:=Wk p k)
    (φ:=fun _:Fin 2=>Wk p k) 0).smulRight e0
lemma qcl (l:Fin 2→ Wk p k):sL l=(p:Wk p k)• (l 0• e0):=rfl
lemma qij (l:Fin 2→ Wk p k):sL l 0=(p:Wk p k)* l 0:=by
  rw[qcl,Pi.smul_apply,Pi.smul_apply,qfu,smul_eq_mul,smul_eq_mul,mul_one]
lemma qhc (l:Fin 2→ Wk p k):sL l 1=0:=by
  rw[qcl,Pi.smul_apply,Pi.smul_apply,qha,smul_zero,smul_zero]
lemma qhz:sL (e0 (p:=p) (k:=k))=(p:Wk p k)• e0:=by
  rw[qcl,qfu,one_smul]
def pX:MXs (p:=p) (k:=k) →ₗ[Wk p k] MXs (p:=p) (k:=k) :=
  (p:Wk p k)• LinearMap.id
lemma qdv (m:MXs (p:=p) (k:=k)):pX m=(p:Wk p k)• m:=rfl
lemma qgs:Continuous (pX (p:=p) (k:=k)) :=
  (continuous_id.nsmul p).congr fun m=>(Nat.cast_smul_eq_nsmul (Wk p k) p m).symm
lemma qik (m:MXs (p:=p) (k:=k)) :
    pX (qal (Fsh 2) MXs qa4 m)=qal (Fsh 2) MXs qa4 (pX m):=by
  rw[qdv,qdv]
  apply Subtype.ext
  show (p:Wk p k)• Fsh (p:=p) (k:=k) 2 (m:ℕ→ Qn p k 2) =
    Fsh 2 ((p:Wk p k)• (m:ℕ→ Qn p k 2))
  rw[(qbz (p:=p) (k:=k) 2).map_smul,map_natCast]
lemma qil (l:Fin 2→ Wk p k):pX (rX l)=rX (sL l):=by
  apply Subtype.ext
  show (p:Wk p k)• qaa (p:=p) (k:=k) l=qaa (sL l)
  rw[qg,qg,qij,qhc,smul_add,smul_comm (p:Wk p k) (l 1) zv,
    qe9,smul_zero,add_zero,zero_smul,add_zero,mul_smul]
variable (p k) in
def sX:Xc p k⟶ Xc p k:=qK sL pX qgs qik qil
lemma qh0:sX p k≫ fX p k=0 :=
  qh (fun l=>by
    exact (congrArg (fun z=>(p:Wk p k)* z) (qhc (p:=p) (k:=k) l)).trans
      (mul_zero _)) (fun _=>rfl)
lemma qfv:fL (sX p k) e0=(p:Wk p k)• e0:=qhz
lemma qhd [HasKernels (FontaineTriple p k)] [HasCokernels (FontaineTriple p k)]
 {X Y T:FontaineTriple p k} (f:X⟶ Y) (s:X⟶ X) (t:X⟶ T) (hsf:s≫ f=0)
 (e0 e1:X.L) (hs:fL s e0=(p:Wk p k)• e0)
 (hz:X.F (X.r e1)=(p:Wk p k)• X.r e0)
 (htL:∀ x,fL f x=0→ fL t x=0) (htM:∀ m,fM t m=0) (u:T.L)
 (ht1:fL t e1=(p:Wk p k)• u) (hY:isConnected p k Y)
 (χ:T.M→ Qn p k 1) (hχc:Continuous χ) (hχ:∀ n:ℕ,χ ((T.F)^[n] (T.r u))=1)
 (hχ0:χ 0=0):¬ Mono (Abelian.coimageImageComparison f):=by
  have hsq:s≫ Abelian.coimage.π f=0:=by
    rw[← kernel.lift_ι f s hsf,Category.assoc]
    exact (congrArg (kernel.lift f s hsf≫ ·) (cokernel.condition (kernel.ι f))).trans comp_zero
  have hq0:fL (Abelian.coimage.π f) e0=0:=by
    have h:=congrArg (fun t=>fL t e0) hsq
    simp only[qi,qbx,qi9] at h
    rw[hs,map_smul] at h
    exact qA h
  have hqz:fM (Abelian.coimage.π f) (X.r e1)=0:=by
    apply (Abelian.coimage f).isFontaineModule.injective
    rw[← qD,hz,map_smul,qM,hq0]
    simp only[map_zero,smul_zero]
  obtain ⟨l,hl⟩:=(Abelian.coimage f).r_injective (fL (Abelian.coimage.π f) e1) 0
    (by rw[← qM,hqz,map_zero])
  have hιt:kernel.ι f≫ t=0:=qh (fun x=>by
    rw[qi,qbx,qi9]
    apply htL
    rw[← qi,kernel.condition,qbx,qi9]) (fun m=>by
    rw[qak,htM,qf2,qi9])
  have hψ:Abelian.coimage.π f≫ cokernel.desc (kernel.ι f) t hιt=t:=cokernel.π_desc _ _ _
  have hψl:fL (cokernel.desc (kernel.ι f) t hιt) l=u:=by
    refine qj (p:=p) (k:=k) ?_
    rw[← map_smul,← hl,← qi,hψ,ht1]
  have hit:∀ n:ℕ,χ (fM (cokernel.desc (kernel.ι f) t hιt)
      (((Abelian.coimage f).F)^[n] ((Abelian.coimage f).r l)))=1:=by
    intro n
    rw[qcz,qM,hψl]
    exact hχ n
  obtain ⟨d,hd1,hd⟩:=qfq (Abelian.coimage f)
    {m | χ (fM (cokernel.desc (kernel.ι f) t hιt) m)=1}
    ((isClosed_discrete {(1:Qn p k 1)}).preimage
      (hχc.comp (qab (cokernel.desc (kernel.ι f) t hιt)))) fun n=>⟨_,hit n⟩
  refine qes (Abelian.coimageImageComparison f) (Abelian.image.ι f) hY d ?_ hd
  rintro rfl
  have h1:χ (fM (cokernel.desc (kernel.ι f) t hιt) 0)=1:=hd1
  rw[map_zero,hχ0] at h1
  exact qg9 h1.symm
lemma qd4 [HasKernels (FontaineTriple p k)] [HasCokernels (FontaineTriple p k)] :
 ¬ Mono (Abelian.coimageImageComparison (fX p k)) :=
  qhd (fX p k) (sX p k) (tX p k) qh0 e0 e1 qfv qhw (fun _ h=>h) (fun _=>rfl)
    (1:Wk p k) qhy qc1 (qaz p k) qd3 qdi rfl
lemma qcy:∀ (_:HasKernels (FontaineTriple p k))
 (_:HasCokernels (FontaineTriple p k)),∃ (X Y:FontaineTriple p k) (f:X⟶ Y),
 isConnected p k X∧ isConnected p k Y∧ ¬ Mono (Abelian.coimageImageComparison f) :=
  fun _ _=>⟨Xc p k,Ga p k,fX p k,qgr,qc1,qd4⟩
end B1b
noncomputable section RK
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
variable {K X Y T:FontaineTriple p k}
def qdl (κ:K⟶ X) (f:X⟶ Y):Prop :=
  Function.Injective (fL κ)∧ LinearMap.range (fL κ)=krL f∧ LinearMap.range (fM κ)=krN f
lemma qbk (X:FontaineTriple p k) (j:ℕ) (x:X.M) :
 X.F ((p:Wk p k)^ j• x)=(p:Wk p k)^ j• X.F x:=by
  rw[X.isFontaineModule.map_smul,map_pow,map_natCast]
lemma qhe (hX:isConnected p k X) (N:Submodule (Wk p k) X.M)
 (hc:IsClosed (N:Set X.M)) (hF:∀ n∈ N,X.F n∈ N)
 (hV:∀ n∈ N,∃ n'∈ N,X.F n'=(p:Wk p k)• n) :
 ∃ j₀:ℕ,∀ (j:ℕ) (x:X.M),(p:Wk p k)^ j• x∈ N →
 (p:Wk p k)^ j₀• x∈ N:=by
  haveI:=X.isFontaineModule.topologicalAddGroup
  haveI:X.F.range.FiniteIndex:=qfx X
  haveI:WellFoundedGT (Set (X.M⧸ X.F.range)):=Finite.to_wellFoundedGT
  have h1:∀ (j:ℕ) (z:X.M),(p:Wk p k)^ j• X.F z∈ N →
      (p:Wk p k)^ (j+ 1)• z∈ N:=fun j z hz=>by
    rw[← qbk] at hz
    obtain ⟨n',hn',e⟩:=hV _ hz
    have e':X.F n'=X.F ((p:Wk p k)^ (j+ 1)• z):=by
      rw[e,pow_succ',mul_smul,X.isFontaineModule.map_smul (p:Wk p k),map_natCast]
    rw[← X.isFontaineModule.injective e']
    exact hn'
  have hm:∀ (i j:ℕ) (x:X.M),i≤ j→ (p:Wk p k)^ i• x∈ N →
      (p:Wk p k)^ j• x∈ N:=fun i j x hij hx=>by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hij
    rw[pow_add,mul_comm,mul_smul]
    exact N.smul_mem _ hx
  let s:ℕ →o Set (X.M⧸ X.F.range) :=
    ⟨fun j=>QuotientAddGroup.mk '' {x | (p:Wk p k)^ j• x∈ N},
      monotone_nat_of_le_succ fun j=>Set.image_mono fun x hx=>hm j (j+ 1) x
        (Nat.le_succ j) hx⟩
  obtain ⟨j₀,hj₀⟩:=WellFoundedGT.monotone_chain_condition s
  have h2:∀ (j:ℕ) (x:X.M),j₀≤ j→ (p:Wk p k)^ j• x∈ N →
      ∃ y z,(p:Wk p k)^ j₀• y∈ N∧ x=y+ X.F z:=fun j x hj hx=>by
    have hx':(QuotientAddGroup.mk x:X.M⧸ X.F.range)∈ s j:=Set.mem_image_of_mem _ hx
    rw[← hj₀ j hj] at hx'
    obtain ⟨y,hy,e⟩:∃ y,(p:Wk p k)^ j₀• y∈ N ∧
      (QuotientAddGroup.mk y:X.M⧸ X.F.range)=QuotientAddGroup.mk x:=hx'
    obtain ⟨z,hz⟩:=QuotientAddGroup.eq.1 e
    exact ⟨y,z,hy,by rw[hz]; abel⟩
  have h3:∀ (n j:ℕ) (x:X.M),j₀≤ j→ (p:Wk p k)^ j• x∈ N →
      ∃ y w,(p:Wk p k)^ j₀• y∈ N∧ x=y+ (X.F)^[n] w:=by
    intro n
    induction n with
    | zero=>exact fun j x _ _=>⟨0,x,by rw[smul_zero]; exact N.zero_mem,(zero_add x).symm⟩
    | succ n ih =>
      intro j x hj hx
      obtain ⟨y,z,hy,rfl⟩:=h2 j x hj hx
      have hz:=N.sub_mem hx (hm _ _ _ hj hy)
      rw[smul_add,add_sub_cancel_left] at hz
      obtain ⟨y',w,hy',e⟩:=ih (j+ 1) z (Nat.le_succ_of_le hj) (h1 j z hz)
      refine ⟨y+ X.F y',w,?_,?_⟩
      · rw[smul_add,← qbk]
        exact N.add_mem hy (hF _ hy')
      · rw[e,map_add,qi6,add_assoc]
  refine ⟨j₀,fun j x hx=>?_⟩
  by_contra hn
  have hW:{u:X.M | (p:Wk p k)^ j₀• (x- u) ∉ N}∈ 𝓝 (0:X.M) :=
    (hc.isOpen_compl.preimage ((continuous_const.sub continuous_id).const_smul _)).mem_nhds
      (by simpa using hn)
  obtain ⟨n,hn'⟩:=hX _ hW
  obtain ⟨y,w,hy,e⟩:=h3 n (j+ j₀) x (Nat.le_add_left _ _)
    (hm _ _ _ (Nat.le_add_right _ _) hx)
  exact absurd (by rw[e,add_sub_cancel_right]; exact hy :
    (p:Wk p k)^ j₀• (x- (X.F)^[n] w)∈ N) (hn' w)
lemma qhf (hX:isConnected p k X) (κ:K⟶ X) (f:X⟶ Y) (h:qdl κ f) :
 ∃ j₀:ℕ,∀ x∈ kcS κ,(p:Wk p k)^ j₀• x∈ krN f:=by
  obtain ⟨j₀,hj⟩:=qhe hX (krN f) (qaq f) (qaf f) (qco f)
  have hS:(krN f).comap (LinearMap.lsmul (Wk p k) X.M ((p:Wk p k)^ j₀)) ∈
      qel κ:=by
    refine ⟨?_,fun l hl=>?_,fun m hm=>?_,fun m hm=>?_⟩
    · rintro _ ⟨m,rfl⟩
      exact qjl _ _ (h.2.2.le ⟨m,rfl⟩)
    · obtain ⟨n,hn⟩:=(qad κ).1 hl
      have h1:X.r ((p:Wk p k)^ n• l)∈ krN f:=(qjb.1 (h.2.1.le hn)).2
      rw[map_smul] at h1
      exact hj n _ h1
    · show (p:Wk p k)^ j₀• X.F m∈ krN f
      rw[← qbk]
      exact qaf f _ hm
    · obtain ⟨n,hn,e⟩:=qco f _ hm
      have h1:n=(p:Wk p k)^ (j₀+ 1)• m:=X.isFontaineModule.injective (by
        rw[e,qbk,pow_succ',mul_smul]
        rfl)
      exact hj (j₀+ 1) m (h1 ▸ hn)
  exact ⟨j₀,fun x hx=>(sInf_le hS:kcS κ≤ _) hx⟩
lemma qhg (κ:K⟶ X) (l:X.L) (d:(qa κ).L)
 (h:(qa κ).ιL l=(p:Wk p k)• d):∃ z,X.r l- X.F z∈ kcS κ:=by
  obtain ⟨d,m,hm⟩:=d
  obtain ⟨z,rfl⟩:=qG κ m
  have h1:(p:Wk p k)• qQ κ l=(p:Wk p k)• (show qV κ from d) :=
    congrArg (fun y:e_L (ckX κ)=>(show qV κ from y.1)) h
  have h2:qQ κ l=(show qV κ from d) :=
    sub_eq_zero.1 (qA (p:=p) (k:=k) (by rw[smul_sub,h1,sub_self]))
  refine ⟨z,(qv κ).1 ?_⟩
  rw[map_sub,sub_eq_zero]
  exact (congrArg (qdq κ) h2).trans hm
lemma qhh (f:X⟶ Y) (A:Submodule (Wk p k) X.M) (hF:∀ n∈ A,X.F n∈ A)
 (hV:∀ n∈ A,∃ n'∈ A,X.F n'=(p:Wk p k)• n) (hh:∀ n∈ A,fM f n=0)
 (hs:∀ n∈ A,∃ l,fL f l=0∧ ∃ n'∈ A ⊔ krN f,n=X.r l+ X.F n'):A≤ krN f:=by
  refine (le_sup_left (b:=krN f)).trans (qdp f (N:=A ⊔ krN f) ⟨?_,?_,?_,?_⟩) <;>
    intro n hn <;>
    obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.1 hn
  · rw[map_add]
    exact add_mem (qjs (hF a ha)) (qji (qaf f b hb))
  · obtain ⟨a',ha',e⟩:=hV a ha
    obtain ⟨b',hb',e'⟩:=qco f b hb
    exact ⟨a'+ b',add_mem (qjs ha') (qji hb'),
      by rw[map_add,e,e',smul_add]⟩
  · rw[map_add,hh a ha,qei f b hb,add_zero]
  · obtain ⟨l,hl,n',hn',e⟩:=hs a ha
    obtain ⟨l₂,hl₂,n₂,hn₂,e₂⟩:=qa1 f b hb
    exact ⟨l+ l₂,by rw[map_add,hl,hl₂,add_zero],n'+ n₂,
      add_mem hn' (qji hn₂),by rw[e,e₂,map_add,map_add]; abel⟩
lemma qgt (hX:isConnected p k X) (κ:K⟶ X) (f:X⟶ Y) (h:qdl κ f)
 (u:ckC (qa κ) true⟶ Y) (hu:qo (qa κ) true≫ u=f)
 (t:T⟶ ckC (qa κ) true) (ht:t≫ u=0):t=0:=by
  obtain ⟨j₀,hj⟩:=qhf hX κ f h
  have hfL:∀ x,fL f x=fL u (fL (qo (qa κ) true) x):=fun x=>by rw[← hu]; rfl
  have hfM:∀ x,fM f x=fM u (fM (qo (qa κ) true) x):=fun x=>by rw[← hu]; rfl
  have htL:∀ l,fL u (fL t l)=0:=fun l=>by rw[← qi,ht]; rfl
  have htM:∀ m,fM u (fM t m)=0:=fun m=>by rw[← qak,ht]; rfl
  have hq0:∀ s∈ kcS κ,fM (qo (qa κ) true) s=0:=fun s hs=>by
    show (ckD (qa κ) true).incl ((qa κ).jM s)=0
    rw[show (qa κ).jM s=0 from
      (congrArg (e_j (ckX κ)) ((qv κ).2 hs)).trans (map_zero _),map_zero]
  obtain ⟨W,hW⟩:∃ W:Submodule (Wk p k) X.M,∀ w,w∈ W↔ ∃ μ,fM t μ=fM (qo (qa κ) true) w :=
    ⟨(LinearMap.range (fM t)).comap (fM (qo (qa κ) true)),fun _=>Iff.rfl⟩
  have hW1:∀ w∈ W,X.F w∈ W:=fun w hw=>by
    obtain ⟨μ,hμ⟩:=(hW w).1 hw
    exact (hW _).2 ⟨T.F μ,by rw[qD,hμ,qD]⟩
  have hW2:∀ w∈ W,∃ w'∈ W,X.F w'=(p:Wk p k)• w:=fun w hw=>by
    obtain ⟨μ,hμ⟩:=(hW w).1 hw
    obtain ⟨w',hw'⟩:=X.isFontaineModule.p_smul_mem w
    obtain ⟨μ',hμ'⟩:=T.isFontaineModule.p_smul_mem μ
    refine ⟨w',(hW _).2 ⟨μ',(ckC (qa κ) true).isFontaineModule.injective ?_⟩,hw'⟩
    rw[← qD,← qD,hμ',hw',map_smul,map_smul,hμ]
  have hW4:∀ w∈ W,∃ l,fL f l=0∧ ∃ x∈ W,∃ s∈ kcS κ,w=X.r l+ X.F x- s :=
      fun w hw=>by
    obtain ⟨μ,hμ⟩:=(hW w).1 hw
    obtain ⟨l₀,μ₁,rfl⟩:=T.r_surjective μ
    obtain ⟨l₁,x₀,hw₀⟩:=X.r_surjective w
    have e0:fM (qo (qa κ) true) (X.r l₁)+ fM (qo (qa κ) true) (X.F x₀)=(ckC (qa κ) true).r (fL t l₀)+ (ckC (qa κ) true).F (fM t μ₁):=by
      rw[← map_add,← hw₀,← hμ,map_add,qM,qD]
    have key:(ckC (qa κ) true).r (fL t l₀- fL (qo (qa κ) true) l₁)=(ckC (qa κ) true).F (fM (qo (qa κ) true) x₀- fM t μ₁):=by
      rw[map_sub,map_sub,← qM (qo (qa κ) true) l₁,← qD (qo (qa κ) true) x₀,sub_eq_sub_iff_add_eq_add,← e0,add_comm]
    obtain ⟨d,hd⟩:=(ckC (qa κ) true).r_injective _ _ key
    obtain ⟨l₂,hl₂⟩:=(qa κ).ιL_dvd d
    have hl₂':fL (qo (qa κ) true) l₂=(p:Wk p k)• d:=hl₂
    obtain ⟨z,hz⟩:=qhg κ l₂ d hl₂
    have e3:fM (qo (qa κ) true) (X.F z)=(ckC (qa κ) true).F (fM (qo (qa κ) true) x₀)- (ckC (qa κ) true).F (fM t μ₁):=by
      have hs:=hq0 _ hz
      rw[map_sub,sub_eq_zero,qM,hl₂',← hd,key,map_sub] at hs
      exact hs.symm
    refine ⟨l₁+ l₂,?_,x₀- z,(hW _).2 ⟨μ₁,(ckC (qa κ) true).isFontaineModule.injective ?_⟩,_,hz,?_⟩
    · rw[hfL,map_add,hl₂',← hd,add_sub_cancel,htL]
    · rw[map_sub (fM (qo (qa κ) true)),map_sub,← qD (qo (qa κ) true) z,e3,sub_sub_cancel]
    · rw[hw₀,map_add,map_sub]
      abel
  obtain ⟨A,hA⟩:∃ A:Submodule (Wk p k) X.M,
      ∀ n,n∈ A↔ ∃ w∈ W,(p:Wk p k)^ j₀• w=n :=
    ⟨W.map ((p:Wk p k)^ j₀• LinearMap.id),fun _=>Iff.rfl⟩
  have hAN:A≤ krN f:=by
    refine qhh f A (fun n hn=>?_) (fun n hn=>?_) (fun n hn=>?_) (fun n hn=>?_) <;>
      obtain ⟨w,hw,rfl⟩:=(hA n).1 hn
    · exact (hA _).2 ⟨_,hW1 w hw,(qbk X j₀ w).symm⟩
    · obtain ⟨w',hw',e⟩:=hW2 w hw
      exact ⟨_,(hA _).2 ⟨w',hw',rfl⟩,by rw[qbk,e,smul_comm]⟩
    · obtain ⟨μ,hμ⟩:=(hW w).1 hw
      rw[map_smul,hfM,← hμ,htM,smul_zero]
    · obtain ⟨l,hl,x,hx,s,hs,e⟩:=hW4 w hw
      obtain ⟨l₃,hl₃,n₃,hn₃,e₃⟩:=qa1 f _ (neg_mem (hj s hs))
      refine ⟨(p:Wk p k)^ j₀• l+ l₃,by rw[map_add,map_smul,hl,hl₃,smul_zero,
        add_zero],_,add_mem (qjs ((hA _).2 ⟨x,hx,rfl⟩))
        (qji hn₃),?_⟩
      rw[e,map_add,map_add,map_smul,qbk,smul_sub,smul_add,sub_eq_add_neg,e₃]
      abel
  refine qcw (qe5 (qa κ)) t 0 fun l=>?_
  obtain ⟨x,hx⟩:=(qa κ).ιL_dvd (fL t l)
  have hx':fL (qo (qa κ) true) x=(p:Wk p k)• fL t l:=hx
  have hxW:X.r x∈ W:=(hW _).2 ⟨(p:Wk p k)• T.r l,by
    rw[map_smul,qM,qM,hx',map_smul]⟩
  have h1:(p:Wk p k)^ j₀• x∈ LinearMap.range (fL κ):=by
    rw[h.2.1]
    refine qjb.2 ⟨?_,?_⟩
    · refine qi7.2 ?_
      rw[map_smul,hfL,hx',map_smul,htL,smul_zero,smul_zero]
    · show X.r _∈ krN f
      rw[map_smul]
      exact hAN ((hA _).2 ⟨_,hxW,rfl⟩)
  obtain ⟨l',hl'⟩:=h1
  have h0:(p:Wk p k)^ j₀• (p:Wk p k)• fL t l=0:=by
    rw[← hx',← map_smul,← hl']
    exact (qa κ).ιL_f l'
  rw[qbx,qi9]
  have h5:(p:Wk p k)^ (j₀+ 1)• fL t l=0:=by
    rw[pow_succ,mul_smul]; exact h0
  exact qau (j₀+ 1) h5
end RK
noncomputable section Epi
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
variable {X Y I T:FontaineTriple p k}
lemma qhi (f:X⟶ Y) {l:Y.L} (h:fL (qo (qa f) true) l=0) :
 ∃ n:ℕ,(p:Wk p k)^ n• l∈ LinearMap.range (fL f) :=
  (qad f).1 ((qR f).1 (qdd (ckX f) h))
lemma qgu (f:X⟶ Y) (v:X⟶ I) (i:I⟶ Y) (t:I⟶ T) (hT:isConnected p k T)
 (hv:v≫ i=f) (ht:v≫ t=0) (hi:∀ l,fL i l=0→ l=0)
 (hc:i≫ qo (qa f) true=0):t=0 :=
  qcw hT _ _ fun l=>by
    obtain ⟨n,x,hx⟩:=qhi f (l:=fL i l) (congrArg (fun φ=>fL φ l) hc)
    have h:(p:Wk p k)^ n• l- fL v x=0:=hi _ (by
      rw[map_sub,map_smul,sub_eq_zero,← hx]
      exact (congrArg (fun φ=>fL φ x) hv).symm)
    refine qau n (Eq.trans (map_smul (fL t) _ l).symm ?_)
    rw[sub_eq_zero.1 h]
    exact congrArg (fun φ=>fL φ x) ht
lemma qhj (g:Y⟶ T) (i:I⟶ Y) (hi:i≫ g=0) (s:krK g⟶ I)
 (hs:qa8 g i hi≫ s=𝟙 I) (l:I.L) (h:fL i l=0):l=0:=by
  have h0:fL (qa8 g i hi) l=0:=Subtype.ext h
  refine (congrArg (fun φ=>fL φ l) hs).symm.trans ?_
  show fL s (fL (qa8 g i hi) l)=0
  rw[h0,map_zero]
lemma qeu [HasKernels (isConnected p k).FullSubcategory]
 {Y T:(isConnected p k).FullSubcategory} (g:Y⟶ T) (l:(kernel g).obj.L)
 (h:fL (kernel.ι g).hom l=0):l=0:=by
  have hi:(kernel.ι g).hom≫ g.hom=0:=congrArg (fun φ=>φ.hom) (kernel.condition g)
  let K:(isConnected p k).FullSubcategory:=⟨krK g.hom,qcg g.hom Y.property⟩
  let j:K⟶ Y:=ObjectProperty.homMk (qej g.hom)
  have hj:j≫ g=0:=ObjectProperty.hom_ext _ (qbn g.hom)
  let a:kernel g⟶ K:=ObjectProperty.homMk (qa8 g.hom _ hi)
  have hs:a≫ kernel.lift g j hj=𝟙 _:=(cancel_mono (kernel.ι g)).1 (by
    rw[Category.assoc,kernel.lift_ι,Category.id_comp]
    exact ObjectProperty.hom_ext _ (qh (fun _=>rfl) (fun _=>rfl)))
  exact qhj g.hom _ hi (kernel.lift g j hj).hom (congrArg (fun φ=>φ.hom) hs) l h
lemma qhk [HasKernels (isConnected p k).FullSubcategory]
 [HasCokernels (isConnected p k).FullSubcategory] {X Y:(isConnected p k).FullSubcategory}
 (f:X⟶ Y):Epi (Abelian.coimageImageComparison f):=by
  have hv:(Abelian.coimage.π f≫ Abelian.coimageImageComparison f)≫ kernel.ι (cokernel.π f)
      = f:=(Category.assoc _ _ _).trans (Abelian.coimage_image_factorisation f)
  have hq:f≫ qZ (fun f=>qa f) f=0:=qat _ f
  have hc:kernel.ι (cokernel.π f)≫ qZ (fun f=>qa f) f=0:=by
    rw[← cokernel.π_desc f _ hq,← Category.assoc,kernel.condition,zero_comp]
  haveI:Epi (Abelian.coimage.π f≫ Abelian.coimageImageComparison f) :=
    Preadditive.epi_of_cancel_zero _ fun {T} t ht=>ObjectProperty.hom_ext _
      (qgu f.hom (Abelian.coimage.π f≫ Abelian.coimageImageComparison f).hom
        (kernel.ι (cokernel.π f)).hom t.hom T.property
        (congrArg (fun φ=>φ.hom) hv) (congrArg (fun φ=>φ.hom) ht)
        (qeu (cokernel.π f)) (congrArg (fun φ=>φ.hom) hc))
  exact epi_of_epi (Abelian.coimage.π f) _
end Epi
noncomputable section RKT
variable {p:ℕ} [Fact p.Prime] {k:Type u} [Field k] [Finite k] [CharP k p]
lemma qhl {K X Y:(isConnected p k).FullSubcategory} (κ:K⟶ X) (f:X⟶ Y) [Mono κ]
 (h0:κ≫ f=0) (hl:∀ {T:(isConnected p k).FullSubcategory} (t:T⟶ X),t≫ f=0 →
 ∃ s,s≫ κ=t):qdl κ.hom f.hom:=by
  have h0':κ.hom≫ f.hom=0:=congrArg (fun g=>g.hom) h0
  let K0:(isConnected p k).FullSubcategory:=⟨krK f.hom,qcg f.hom X.property⟩
  let ι0:K0⟶ X:=ObjectProperty.homMk (qej f.hom)
  obtain ⟨s,hs⟩:=hl ι0 (qm (qbn f.hom))
  let s':K⟶ K0:=ObjectProperty.homMk (qa8 f.hom κ.hom h0')
  have h1:s'≫ ι0=κ:=qm (qh (fun _=>rfl) fun _=>rfl)
  have h2:s'≫ s=𝟙 K:=by
    rw[← cancel_mono κ,Category.assoc,hs,h1,Category.id_comp]
  refine ⟨fun a b hab=>?_,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
  · have h3:fL s'.hom a=fL s'.hom b:=Subtype.ext hab
    have h4:∀ a,fL s.hom (fL s'.hom a)=a:=fun a =>
      congrArg (fun g=>fL g.hom a) h2
    rw[← h4 a,← h4 b,h3]
  · rintro _ ⟨a,rfl⟩
    exact qcp f.hom κ.hom h0' a
  · intro x hx
    exact ⟨fL s.hom (⟨x,hx⟩:krL f.hom),congrArg (fun g=>fL g.hom (⟨x,hx⟩:krL f.hom)) hs⟩
  · exact qbh f.hom κ.hom h0'
  · intro x hx
    exact ⟨fM s.hom (⟨x,hx⟩:krN f.hom),congrArg (fun g=>fM g.hom (⟨x,hx⟩:krN f.hom)) hs⟩
lemma qfw {X Y:(isConnected p k).FullSubcategory} (f:X⟶ Y) [HasCokernel f] :
 ∃ e:qep (fun f=>qa f) f ≅ cokernel f,
 qZ (fun f=>qa f) f≫ e.hom=cokernel.π f:=by
  have h1:=qe6 (fun f=>qa f) f (cokernel.π f) (cokernel.condition f)
  have h2:cokernel.π f≫ cokernel.desc f (qZ (fun f=>qa f) f)
      (qat (fun f=>qa f) f)=qZ (fun f=>qa f) f:=cokernel.π_desc _ _ _
  refine ⟨⟨qb5 (fun f=>qa f) f (cokernel.π f) (cokernel.condition f),
    cokernel.desc f (qZ (fun f=>qa f) f) (qat (fun f=>qa f) f),?_,?_⟩,h1⟩
  · refine (qc6 (fun f=>qa f) f _ (qat (fun f=>qa f) f) _ ?_).trans
      (qc6 (fun f=>qa f) f _ (qat (fun f=>qa f) f) _ (Category.comp_id _)).symm
    rw[← Category.assoc,h1,h2]
  · rw[← cancel_epi (cokernel.π f),← Category.assoc,h2,h1,Category.comp_id]
lemma qgv:IsSemiabelian (isConnected p k).FullSubcategory:=by
  refine ⟨⟨qdh,qb8,qbl⟩,fun hk hc X Y f=>⟨?_,?_⟩⟩
  · obtain ⟨e,he⟩:=qfw (kernel.ι f)
    have hw:Abelian.coimage.π f≫ Abelian.coimageImageComparison f≫ Abelian.image.ι f=f :=
      Abelian.coimage_image_factorisation f
    have hu:qZ (fun f=>qa f) (kernel.ι f)≫ e.hom ≫
        Abelian.coimageImageComparison f≫ Abelian.image.ι f=f:=by
      rw[← Category.assoc,he]
      exact hw
    have hκ:qdl (kernel.ι f).hom f.hom:=qhl (kernel.ι f) f (kernel.condition f)
      fun t ht=>⟨kernel.lift f t ht,kernel.lift_ι f t ht⟩
    haveI h1:Mono (e.hom≫ Abelian.coimageImageComparison f≫ Abelian.image.ι f) :=
      Preadditive.mono_of_cancel_zero _ fun t ht=>qm
        (qgt X.property (kernel.ι f).hom f.hom hκ _ (congrArg (fun g=>g.hom) hu) t.hom
          (congrArg (fun g=>g.hom) ht))
    haveI h2:Mono (Abelian.coimageImageComparison f≫ Abelian.image.ι f):=by
      rw[← e.inv_hom_id_assoc (Abelian.coimageImageComparison f≫ Abelian.image.ι f)]
      infer_instance
    exact mono_of_mono_fac (h:=Abelian.coimageImageComparison f≫ Abelian.image.ι f) rfl
  · exact qhk f
end RKT
theorem main_proof:type_of% @OMA.S_mo_109619.main:=by
  intro p _ k _ _ _
  refine ⟨⟨qfp,qbo,qc7⟩,?_,qcy,qgv,qbw⟩
  rintro ⟨⟨-,hk,hc⟩,h⟩
  obtain ⟨X,Y,f,-,-,hf⟩:=qcy hk hc
  exact hf (h hk hc X Y f).1
end OMA.mo_109619_proof
theorem OMA.solution:type_of% @OMA.S_mo_109619.main:=@OMA.mo_109619_proof.main_proof
