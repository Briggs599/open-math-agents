import OMAStatements.S_mo_461719
import Mathlib

namespace OMA.mo_461719_proof
open NumberField Complex Filter Topology Metric Set Classical
alias qbp:=Real.norm_eq_abs
alias qbq:=Complex.norm_real
alias qbr:=Complex.ofReal_ne_zero
alias qbs:=Real.rpow_nonneg
alias qbt:=Summable.of_nonneg_of_le
alias qbu:=Ideal.absNorm_eq_zero_iff
alias qbv:=Complex.finrank_real_complex
alias qbw:=Real.log_nonneg
alias qbx:=Complex.ofReal_re
alias qby:=Real.log_le_log
alias qbz:=Complex.norm_cpow_eq_rpow_re_of_pos
alias qb0:=Submodule.IsPrincipal.span_singleton_generator
alias qb1:=Set.mem_ofPred_eq
alias qb2:=Real.rpow_le_rpow_of_nonpos
alias qb3:=Complex.normSq_eq_norm_sq
alias qb4:=Real.rpow_le_rpow_of_exponent_le
alias qb5:=Complex.abs_re_le_norm
alias qb6:=Complex.real_smul
alias qb7:=Real.rpow_natCast
alias qb8:=Submodule.subset_span
alias qb9:=Complex.continuous_re
alias qca:=Complex.ofReal_mem_slitPlane
alias qcb:=ZLattice.summable_norm_rpow
alias qcc:=Filter.Eventually.of_forall
alias qcd:=Complex.continuous_ofReal
alias qce:=Complex.ofReal_one
alias qcf:=Ideal.absNorm_eq_one_iff
alias qcg:=Complex.ofReal_mul
alias qch:=Complex.sub_re
alias qci:=Real.rpow_add
alias qcj:=Real.rpow_mul
alias qck:=Complex.cpow_add
alias qcl:=Summable.of_norm
alias qcm:=Nat.cast_nonneg
alias qcn:=Complex.zero_re
section defs
variable {F:Type} [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] (φ:F →+* ℂ)
noncomputable def gen (I:Ideal (𝓞 F)):ℂ:=φ (algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator I))
noncomputable def lam (m:ℤ) (I:Ideal (𝓞 F)):ℂ:=(gen φ I / (‖gen φ I‖:ℂ)) ^ m
noncomputable def qa (m:ℤ) (s:ℂ) (I:{I:Ideal (𝓞 F) // I≠ ⊥}):ℂ :=
  lam φ m I* (‖gen φ I‖:ℂ) ^ (-2* s)
open Classical in
noncomputable def vm (I:Ideal (𝓞 F)):ℝ :=
  if h:∃ (P:Ideal (𝓞 F)) (k:ℕ),P.IsPrime∧ P≠ ⊥∧ 0 < k∧ I=P ^ k then
    Real.log (Ideal.absNorm h.choose:ℝ) else 0
noncomputable def fs (m:ℤ) (s z:ℂ):ℂ:=(z / (‖z‖:ℂ)) ^ m* (‖z‖:ℂ) ^ (-2* s)
end defs
variable {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [IsPrincipalIdealRing (𝓞 F)] (φ:F →+* ℂ)
section
lemma qae (hF:Module.finrank ℚ F=2) (w:InfinitePlace F):w=InfinitePlace.mk φ:=by
  have h1:=NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K:=F)
  have h2:=NumberField.IsTotallyComplex.nrRealPlaces_eq_zero (K:=F)
  have h3:=NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K:=F)
  have h4:Fintype.card (InfinitePlace F)≤ 1:=by omega
  exact Fintype.card_le_one_iff.1 h4 w _
lemma qas (hF:Module.finrank ℚ F=2) (x:F) :
    ‖φ x‖ ^ 2=|((Algebra.norm ℚ x:ℚ):ℝ)|:=by
  have h:=NumberField.InfinitePlace.prod_eq_abs_norm x
  rw[Fintype.prod_eq_single (InfinitePlace.mk φ) (fun w hw=>absurd (qae φ hF w) hw),
    NumberField.IsTotallyComplex.mult_eq,NumberField.InfinitePlace.apply] at h
  rw[h]
  simp
lemma qaf (x:𝓞 F) :
    ((Algebra.norm ℤ x:ℤ):ℝ)=((Algebra.norm ℚ (algebraMap (𝓞 F) F x):ℚ):ℝ):=by
  have h:=congrArg (fun q:ℚ=>(q:ℝ)) (Algebra.coe_norm_int x)
  simp only[Rat.cast_intCast] at h
  rw[h,NumberField.RingOfIntegers.coe_eq_algebraMap]
lemma qh (hF:Module.finrank ℚ F=2) (I:Ideal (𝓞 F)) :
    (Ideal.absNorm I:ℝ)=‖gen φ I‖ ^ 2:=by
  have h1:Ideal.span {Submodule.IsPrincipal.generator I}=I :=
    qb0 I
  have h2:(Ideal.absNorm I:ℝ) =
      ((Algebra.norm ℤ (Submodule.IsPrincipal.generator I)).natAbs:ℝ):=by
    conv_lhs=>rw[← h1]
    rw[Ideal.absNorm_span_singleton]
  have h3:(((Algebra.norm ℤ (Submodule.IsPrincipal.generator I)).natAbs:ℕ):ℝ) =
      |((Algebra.norm ℤ (Submodule.IsPrincipal.generator I):ℤ):ℝ)|:=by
    rw[← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw[h2,h3,qaf,gen,qas φ hF]
lemma qu (hF:Module.finrank ℚ F=2) (u:(𝓞 F)ˣ):‖φ (algebraMap (𝓞 F) F u)‖=1:=by
  have h1:IsUnit (Algebra.norm ℤ (u:𝓞 F)):=u.isUnit.map (Algebra.norm ℤ)
  have h2:|Algebra.norm ℤ (u:𝓞 F)|=1:=Int.isUnit_iff_abs_eq.1 h1
  have h3:‖φ (algebraMap (𝓞 F) F u)‖ ^ 2=1:=by
    rw[qas φ hF,← qaf,← Int.cast_abs,h2,Int.cast_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
end
section
open NumberField Complex Filter Topology Metric Set MeasureTheory
open scoped Pointwise
noncomputable section P2C2
def qb (m:ℤ) (s z:ℂ):ℂ:=z ^ m* (‖z‖:ℂ) ^ (-(m:ℂ)- 2* s)
lemma qE (m:ℤ) (s:ℂ) {z:ℂ} (hz:z≠ 0) :
    (z / (‖z‖:ℂ)) ^ m* (‖z‖:ℂ) ^ (-2* s)=qb m s z:=by
  have h1:(‖z‖:ℂ)≠ 0:=by
    simpa using norm_ne_zero_iff.2 hz
  have h2:(z / (‖z‖:ℂ)) ^ m=z ^ m* ((‖z‖:ℂ) ^ m)⁻¹:=by
    rw[div_zpow,div_eq_mul_inv]
  have h3:((‖z‖:ℂ) ^ m)⁻¹=(‖z‖:ℂ) ^ (-(m:ℂ)):=by
    rw[← Complex.cpow_intCast,← Complex.cpow_neg]
  rw[qb,h2,h3,mul_assoc,← qck _ _ h1]
  ring_nf
lemma qn (m:ℤ) (s:ℂ) {z:ℂ} (hz:z≠ 0) :
    ‖qb m s z‖=‖z‖ ^ (-2* s.re):=by
  have h0:(0:ℝ) < ‖z‖:=norm_pos_iff.2 hz
  have h1:‖(z:ℂ) ^ m‖=‖z‖ ^ m:=norm_zpow z m
  have h2:‖(‖z‖:ℂ) ^ (-(m:ℂ)- 2* s)‖=‖z‖ ^ (-(m:ℝ)- 2* s.re):=by
    rw[qbz h0]
    congr 1
    simp[qch,Complex.mul_re]
  rw[qb,norm_mul,h1,h2,← Real.rpow_intCast ‖z‖ m,← qci h0]
  congr 1
  push_cast
  ring
lemma qaa {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (φ:F →+* ℂ):∃ x:F,(φ x).im≠ 0:=by
  by_contra h
  push_neg at h
  refine NumberField.IsTotallyComplex.complexEmbedding_not_isReal φ ?_
  refine RingHom.ext fun x=>?_
  exact Complex.conj_eq_iff_im.2 (h x)
lemma qL {w:ℂ} (hw:w.im≠ 0):LinearIndependent ℝ ![(1:ℂ),w]:=by
  rw[LinearIndependent.pair_iff]
  intro a b hab
  have h1:(a:ℂ)+ b* w=0:=by
    simpa [qb6] using hab
  have h2:b* w.im=0:=by
    have h3:=congrArg Complex.im h1
    simpa [Complex.add_im,Complex.mul_im,Complex.ofReal_im,qbx] using h3
  have hb:b=0:=by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hw
  refine ⟨?_,hb⟩
  have h4:(a:ℂ)=0:=by
    rw[hb] at h1
    simpa using h1
  exact_mod_cast h4
def qd {F:Type} [Field F] [NumberField F] (φ:F →+* ℂ):Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range fun x:𝓞 F=>φ (algebraMap (𝓞 F) F x))
lemma qg {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    (hF:Module.finrank ℚ F=2) (φ:F →+* ℂ) :
    ∃ _:DiscreteTopology (qd φ),IsZLattice ℝ (qd φ):=by
  classical
  set e:Module.Free.ChooseBasisIndex ℤ (𝓞 F)→ ℂ:=fun i=>φ (NumberField.integralBasis F i)
    with he
  have hcard:Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F))=2:=by
    rw[← Module.finrank_eq_card_basis (NumberField.integralBasis F),hF]
  have hmem:∀ x:F,φ x∈ Submodule.span ℝ (Set.range e):=by
    intro x
    have h1:∑ i,((NumberField.integralBasis F).repr x i)• (NumberField.integralBasis F) i=x :=
      (NumberField.integralBasis F).sum_repr x
    have h2:φ x=∑ i,(((NumberField.integralBasis F).repr x i:ℚ):ℝ)• e i:=by
      conv_lhs=>rw[← h1,map_sum]
      refine Finset.sum_congr rfl fun i _=>?_
      rw[he,Rat.smul_def,map_mul,map_ratCast,qb6,Complex.ofReal_ratCast]
    rw[h2]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (qb8 (Set.mem_range_self i))
  have hspan:⊤≤ Submodule.span ℝ (Set.range e):=by
    obtain ⟨w,hw⟩:=qaa φ
    have h4:Fintype.card (Fin 2)=Module.finrank ℝ ℂ:=by
      simp[qbv]
    have h5:Submodule.span ℝ (Set.range ![(1:ℂ),φ w])=⊤:=by
      have h6:=(basisOfLinearIndependentOfCardEqFinrank (qL hw) h4).span_eq
      rwa[coe_basisOfLinearIndependentOfCardEqFinrank] at h6
    rw[← h5]
    refine Submodule.span_le.2 ?_
    rintro y ⟨i,rfl⟩
    fin_cases i
    · simpa using hmem 1
    · exact hmem w
  have hfr:Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F))=Module.finrank ℝ ℂ:=by
    rw[hcard,qbv]
  have hBe:⇑(basisOfTopLeSpanOfCardEqFinrank e hspan hfr)=e :=
    coe_basisOfTopLeSpanOfCardEqFinrank e hspan hfr
  have hlat:qd φ=Submodule.span ℤ (Set.range e):=by
    rw[qd]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro y ⟨x,rfl⟩
      have h7:(algebraMap (𝓞 F) F x) ∈
          Submodule.span ℤ (Set.range (NumberField.integralBasis F)) :=
        (NumberField.mem_span_integralBasis F).2 ⟨x,rfl⟩
      have h8:=Submodule.apply_mem_span_image_of_mem_span φ.toIntLinearMap h7
      rw[← Set.range_comp] at h8
      exact h8
    · rintro y ⟨i,rfl⟩
      refine qb8 ⟨NumberField.RingOfIntegers.basis F i,?_⟩
      show φ (algebraMap (𝓞 F) F (NumberField.RingOfIntegers.basis F i))
        = φ (NumberField.integralBasis F i)
      rw[NumberField.integralBasis_apply]
  rw[hlat,← hBe]
  exact ⟨inferInstance,inferInstance⟩
section
lemma qj (hF:Module.finrank ℚ F=2):Finite (𝓞 F)ˣ:=by
  have h:∀ u:(𝓞 F)ˣ,u∈ NumberField.Units.torsion F:=fun u =>
    (NumberField.Units.mem_torsion F).2 fun w=>by
      rw[← NumberField.InfinitePlace.norm_embedding_eq w]
      exact qu w.embedding hF u
  exact Finite.of_injective (fun u=>(⟨u,h u⟩:NumberField.Units.torsion F))
    fun a b hab=>congrArg Subtype.val hab
lemma qav (m:ℤ) (s:ℂ) {a:ℂ} (ha:a ^ m=1) (hn:‖a‖=1) (z:ℂ) :
    qb m s (a* z)=qb m s z:=by
  simp only[qb,mul_zpow,ha,one_mul,norm_mul,hn]
lemma qk {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)] (φ:F →+* ℂ) (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1)
    (s:ℂ) (hs:1 < s.re) (c:ℂ)
    (hc:HasSum (fun z:{z:qd φ // (z:ℂ)≠ 0}=>qb m s (z:ℂ)) c) :
    HasSum (qa φ m s) (c / (Nat.card (𝓞 F)ˣ:ℂ)):=by
  classical
  haveI:=qj hF
  haveI:Fintype (𝓞 F)ˣ:=Fintype.ofFinite _
  set e:𝓞 F→ ℂ:=fun x=>φ (algebraMap (𝓞 F) F x) with he
  have he_inj:Function.Injective e:=by
    first
    | exact φ.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)
    | exact φ.injective.comp (algebraMap_injective (𝓞 F) F)
    | exact φ.injective.comp NumberField.RingOfIntegers.coe_injective
  have he0:e 0=0:=by simp[he]
  have hmem:∀ x:𝓞 F,e x∈ qd φ:=fun x=>qb8 ⟨x,rfl⟩
  have hrange:∀ z∈ qd φ,∃ x:𝓞 F,e x=z:=by
    intro z hz
    set f:=((φ.comp (algebraMap (𝓞 F) F)).toAddMonoidHom).toIntLinearMap with hf
    have hset:Set.range (fun x:𝓞 F=>φ (algebraMap (𝓞 F) F x)) =
        (LinearMap.range f:Set ℂ):=by
      ext z; rfl
    rw[qd,hset,Submodule.span_eq] at hz
    obtain ⟨x,hx⟩:=LinearMap.mem_range.1 hz
    exact ⟨x,hx⟩
  have hg0:∀ I:{I:Ideal (𝓞 F) // I≠ ⊥},
      Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))≠ 0:=fun I h =>
    I.2 ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero (I:Ideal (𝓞 F))).2 h)
  have hne:∀ (I:{I:Ideal (𝓞 F) // I≠ ⊥}) (u:(𝓞 F)ˣ),
      e (u* Submodule.IsPrincipal.generator (I:Ideal (𝓞 F)))≠ 0:=by
    intro I u h
    exact mul_ne_zero u.ne_zero (hg0 I) (he_inj (h.trans he0.symm))
  let ψ:{I:Ideal (𝓞 F) // I≠ ⊥}× (𝓞 F)ˣ→ {z:qd φ // (z:ℂ)≠ 0}:=fun p =>
    ⟨⟨e (p.2* Submodule.IsPrincipal.generator (p.1:Ideal (𝓞 F))),hmem _⟩,hne p.1 p.2⟩
  have hinj:Function.Injective ψ:=by
    rintro ⟨I,u⟩ ⟨J,v⟩ h
    have h1:(u:𝓞 F)* Submodule.IsPrincipal.generator (I:Ideal (𝓞 F)) =
        v* Submodule.IsPrincipal.generator (J:Ideal (𝓞 F)) :=
      he_inj (congrArg (fun w:{z:qd φ // (z:ℂ)≠ 0}=>((w:qd φ):ℂ)) h)
    have hIJ:I=J:=by
      apply Subtype.ext
      have h2:=congrArg (fun x:𝓞 F=>Ideal.span {x}) h1
      simp only[Ideal.span_singleton_mul_left_unit u.isUnit,
        Ideal.span_singleton_mul_left_unit v.isUnit] at h2
      rw[← qb0 (I:Ideal (𝓞 F)),
        ← qb0 (J:Ideal (𝓞 F))]
      exact h2
    subst hIJ
    have huv:(u:𝓞 F)=v:=mul_right_cancel₀ (hg0 I) h1
    rw[Units.ext huv]
  have hsurj:Function.Surjective ψ:=by
    rintro ⟨⟨z,hz⟩,hz0⟩
    obtain ⟨x,rfl⟩:=hrange z hz
    have hx0:x≠ 0:=fun h=>hz0 (by simp[h,he0])
    have hI:Ideal.span {x}≠ ⊥:=by
      rw[Ne,Ideal.span_singleton_eq_bot]
      exact hx0
    set I:{I:Ideal (𝓞 F) // I≠ ⊥}:=⟨Ideal.span {x},hI⟩ with hIdef
    have hass:Associated (Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))) x:=by
      rw[← Ideal.span_singleton_eq_span_singleton,Ideal.span_singleton_generator] <;> rfl
    obtain ⟨u,hu⟩:=hass
    refine ⟨(I,u),?_⟩
    apply Subtype.ext
    apply Subtype.ext
    show e (u* Submodule.IsPrincipal.generator (I:Ideal (𝓞 F)))=e x
    rw[mul_comm,hu]
  have hval:∀ p:{I:Ideal (𝓞 F) // I≠ ⊥}× (𝓞 F)ˣ,
      qb m s (((ψ p:qd φ):ℂ))=qa φ m s p.1:=by
    rintro ⟨I,u⟩
    show qb m s (e (u* Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))))=qa φ m s I
    have hgen0:gen φ (I:Ideal (𝓞 F))≠ 0:=by
      intro h
      exact hg0 I (he_inj (h.trans he0.symm))
    have e1:e (u* Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))) =
        φ (algebraMap (𝓞 F) F u)* gen φ (I:Ideal (𝓞 F)):=by
      simp only[he,gen,map_mul]
    rw[e1,qav m s (hm u) (qu φ hF u)]
    show qb m s (gen φ (I:Ideal (𝓞 F))) =
      (gen φ (I:Ideal (𝓞 F)) / (‖gen φ (I:Ideal (𝓞 F))‖:ℂ)) ^ m *
        (‖gen φ (I:Ideal (𝓞 F))‖:ℂ) ^ (-2* s)
    rw[qE m s hgen0]
  have h1:=(Equiv.hasSum_iff (Equiv.ofBijective ψ ⟨hinj,hsurj⟩)).2 hc
  have h2:HasSum (fun p:{I:Ideal (𝓞 F) // I≠ ⊥}× (𝓞 F)ˣ=>qa φ m s p.1) c:=by
    convert h1 using 1
    funext p
    exact (hval p).symm
  have hN:(Nat.card (𝓞 F)ˣ:ℂ)≠ 0:=Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h3:HasSum (fun I:{I:Ideal (𝓞 F) // I≠ ⊥} =>
      (Nat.card (𝓞 F)ˣ:ℂ)* qa φ m s I) c:=by
    refine h2.prod_fiberwise fun I=>?_
    have h4:=hasSum_fintype (fun _:(𝓞 F)ˣ=>qa φ m s I)
    rwa[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at h4
  have h4:=h3.div_const (Nat.card (𝓞 F)ˣ:ℂ)
  exact h4.congr_fun fun I=>(mul_div_cancel_left₀ _ hN).symm
end
lemma qaw {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)] (hF:Module.finrank ℚ F=2) (φ:F →+* ℂ) (σ:ℝ)
    (hσ:1 < σ) :
    Summable fun I:{I:Ideal (𝓞 F) // I≠ ⊥} =>
      (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-σ):=by
  obtain ⟨hdisc,hlat⟩:=qg hF φ
  have hrank:Module.finrank ℤ (qd φ)=2:=by
    rw[ZLattice.rank ℝ,qbv]
  have h1:Summable fun z:qd φ=>‖(z:ℂ)‖ ^ (-2* σ):=by
    refine qcb (qd φ) (-2* σ) ?_
    rw[hrank]
    push_cast
    linarith
  have hgen:∀ I:{I:Ideal (𝓞 F) // I≠ ⊥},gen φ (I:Ideal (𝓞 F))∈ qd φ:=fun I =>
    qb8 ⟨Submodule.IsPrincipal.generator (I:Ideal (𝓞 F)),rfl⟩
  have hinj:Function.Injective
      fun I:{I:Ideal (𝓞 F) // I≠ ⊥}=>(⟨gen φ (I:Ideal (𝓞 F)),hgen I⟩:qd φ):=by
    intro I J hIJ
    have h2:gen φ (I:Ideal (𝓞 F))=gen φ (J:Ideal (𝓞 F)):=congrArg Subtype.val hIJ
    have h3:Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))
        = Submodule.IsPrincipal.generator (J:Ideal (𝓞 F)):=by
      have h4:algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator (I:Ideal (𝓞 F)))
          = algebraMap (𝓞 F) F (Submodule.IsPrincipal.generator (J:Ideal (𝓞 F))) :=
        φ.injective h2
      exact (FaithfulSMul.algebraMap_injective (𝓞 F) F) h4
    refine Subtype.ext ?_
    rw[← Ideal.span_singleton_generator (I:Ideal (𝓞 F)),
      ← Ideal.span_singleton_generator (J:Ideal (𝓞 F)),h3]
  refine (h1.comp_injective hinj).congr fun I=>?_
  have h5:(Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)=‖gen φ (I:Ideal (𝓞 F))‖ ^ 2 :=
    qh φ hF (I:Ideal (𝓞 F))
  rw[h5,← qb7 ‖gen φ (I:Ideal (𝓞 F))‖ 2,← qcj (norm_nonneg _)]
  norm_num
lemma qag {L₁ L₂:ℂ→ ℂ} (h1:DifferentiableOn ℂ L₁ {s:ℂ | 1 / 2 < s.re})
    (h2:DifferentiableOn ℂ L₂ {s:ℂ | 1 / 2 < s.re}) (heq:∀ s:ℂ,1 < s.re→ L₁ s=L₂ s) :
    ∀ s:ℂ,1 / 2 < s.re→ L₁ s=L₂ s:=by
  have hop:IsOpen {s:ℂ | 1 / 2 < s.re}:=isOpen_lt continuous_const qb9
  have hop1:IsOpen {s:ℂ | 1 < s.re}:=isOpen_lt continuous_const qb9
  have hpre:IsPreconnected {s:ℂ | 1 / 2 < s.re} :=
    (convex_halfSpace_re_gt (r:=1 / 2)).isPreconnected
  have ha1:AnalyticOnNhd ℂ L₁ {s:ℂ | 1 / 2 < s.re}:=h1.analyticOnNhd hop
  have ha2:AnalyticOnNhd ℂ L₂ {s:ℂ | 1 / 2 < s.re}:=h2.analyticOnNhd hop
  have hz:(2:ℂ)∈ {s:ℂ | 1 / 2 < s.re}:=by
    simp only[Set.mem_setOf_eq]
    norm_num
  have hev:L₁ =ᶠ[nhds (2:ℂ)] L₂:=by
    filter_upwards [hop1.mem_nhds (by simp only[Set.mem_setOf_eq]; norm_num)] with s hs
    exact heq s hs
  exact fun s hs=>ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hpre hz hev hs
theorem qF {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)] (hF:Module.finrank ℚ F=2) (σ:ℝ)
    (hσ:1 < σ) :
    Summable fun I:{I:Ideal (𝓞 F) // I≠ ⊥} =>
      (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-σ):=by
  obtain ⟨ψ⟩:Nonempty (F →+* ℂ):=inferInstance
  exact qaw hF ψ σ hσ
section
noncomputable section P2K
open scoped Pointwise
lemma qv (m:ℤ) {s:ℂ} (hs:s≠ 0):qb m s 0=0:=by
  unfold qb
  rcases eq_or_ne m 0 with rfl | hm
  · rw[zpow_zero,one_mul,norm_zero,Complex.ofReal_zero,Int.cast_zero,neg_zero,zero_sub,
      Complex.zero_cpow (neg_ne_zero.2 (mul_ne_zero two_ne_zero hs))]
  · rw[zero_zpow m hm,zero_mul]
lemma qU (m:ℤ) (s:ℂ) {z:ℂ} (hz:z≠ 0):ContinuousAt (qb m s) z:=by
  have h1:ContinuousAt (fun x:ℂ=>x ^ m) z:=continuousAt_zpow₀ z m (Or.inl hz)
  have h2:((‖z‖:ℝ):ℂ)∈ Complex.slitPlane :=
    qca.2 (norm_pos_iff.2 hz)
  have h3:ContinuousAt (fun x:ℂ=>((‖x‖:ℝ):ℂ) ^ (-(m:ℂ)- 2* s)) z :=
    ContinuousAt.cpow (qcd.comp continuous_norm).continuousAt
      continuousAt_const h2
  exact h1.mul h3
lemma qw (m:ℤ) (s:ℂ) {x:ℂ} (hx:x≠ 0) :
    HasDerivAt (fun s=>qb m s x) (qb m s x* (Complex.log (‖x‖:ℂ)* (-2))) s:=by
  have hc:((‖x‖:ℝ):ℂ)≠ 0:=qbr.2 (norm_ne_zero_iff.2 hx)
  have hg:HasDerivAt (fun s:ℂ=>-(m:ℂ)- 2* s) (-2) s:=by
    have:=((hasDerivAt_id' s).const_mul (2:ℂ)).const_sub (-(m:ℂ))
    simpa using this
  have e:=(hg.const_cpow (Or.inl hc)).const_mul (x ^ m)
  exact e.congr_deriv (by unfold qb; ring)
lemma qz (a b:ℂ) (ha:‖a‖=1) (hb:‖b‖=1) (n:ℕ) :
    ‖a ^ n- b ^ n‖≤ n* ‖a- b‖:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    have e:a ^ (n+ 1)- b ^ (n+ 1)=a ^ n* (a- b)+ (a ^ n- b ^ n)* b:=by ring
    rw[e]
    calc ‖a ^ n* (a- b)+ (a ^ n- b ^ n)* b‖≤ ‖a ^ n* (a- b)‖+ ‖(a ^ n- b ^ n)* b‖ :=
          norm_add_le _ _
      _=‖a- b‖+ ‖a ^ n- b ^ n‖:=by
          rw[norm_mul,norm_mul,norm_pow,ha,hb,one_pow,one_mul,mul_one]
      _≤ ‖a- b‖+ n* ‖a- b‖:=by linarith
      _=((n+ 1:ℕ):ℝ)* ‖a- b‖:=by push_cast; ring
lemma qax (m:ℤ) (a b:ℂ) (ha:‖a‖=1) (hb:‖b‖=1) :
    ‖a ^ m- b ^ m‖≤ |(m:ℝ)| * ‖a- b‖:=by
  rcases Int.eq_nat_or_neg m with ⟨n,rfl | rfl⟩
  · rw[zpow_natCast,zpow_natCast,Int.cast_natCast,abs_of_nonneg (qcm n)]
    exact qz a b ha hb n
  · have ha0:a≠ 0:=fun h=>by rw[h,norm_zero] at ha; exact zero_ne_one ha
    have hb0:b≠ 0:=fun h=>by rw[h,norm_zero] at hb; exact zero_ne_one hb
    have e:a ^ (-(n:ℤ))- b ^ (-(n:ℤ))=(b ^ n- a ^ n) / (a ^ n* b ^ n):=by
      rw[zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,
        inv_sub_inv (pow_ne_zero n ha0) (pow_ne_zero n hb0)]
    rw[e,norm_div,norm_mul,norm_pow,norm_pow,ha,hb,one_pow,mul_one,div_one,
      norm_sub_rev,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (qcm n)]
    exact qz a b ha hb n
lemma qbb {x z:ℂ} (hx:x≠ 0) (hz:z≠ 0) :
    ‖x / (‖x‖:ℂ)- z / (‖z‖:ℂ)‖≤ 2* ‖x- z‖ / ‖x‖:=by
  have hxa:(0:ℝ) < ‖x‖:=norm_pos_iff.2 hx
  have hza:(0:ℝ) < ‖z‖:=norm_pos_iff.2 hz
  have hxc:((‖x‖:ℝ):ℂ)≠ 0:=qbr.2 hxa.ne'
  have hzc:((‖z‖:ℝ):ℂ)≠ 0:=qbr.2 hza.ne'
  have e:x / (‖x‖:ℂ)- z / (‖z‖:ℂ)=(x- z) / (‖x‖:ℂ) +
      z* (((‖z‖- ‖x‖:ℝ):ℂ) / ((‖x‖:ℂ)* (‖z‖:ℂ))):=by
    push_cast
    field_simp <;> ring
  rw[e]
  have h1:‖z* (((‖z‖- ‖x‖:ℝ):ℂ) / ((‖x‖:ℂ)* (‖z‖:ℂ)))‖=|‖z‖- ‖x‖| / ‖x‖:=by
    rw[norm_mul,norm_div,norm_mul,qbq,qbq,qbq,
      qbp,qbp,qbp,abs_of_pos hxa,abs_of_pos hza,
      mul_comm ‖x‖ ‖z‖,mul_div_assoc',mul_div_mul_left _ _ hza.ne']
  have h2:|‖z‖- ‖x‖| ≤ ‖x- z‖:=by rw[norm_sub_rev]; exact abs_norm_sub_norm_le z x
  have h3:‖(x- z) / (‖x‖:ℂ)‖=‖x- z‖ / ‖x‖:=by
    rw[norm_div,qbq,qbp,abs_of_pos hxa]
  calc _≤ ‖(x- z) / (‖x‖:ℂ)‖+ ‖z* (((‖z‖- ‖x‖:ℝ):ℂ) / ((‖x‖:ℂ)* (‖z‖:ℂ)))‖ :=
        norm_add_le _ _
    _=‖x- z‖ / ‖x‖+ |‖z‖- ‖x‖| / ‖x‖:=by rw[h1,h3]
    _≤ 2* ‖x- z‖ / ‖x‖:=by
        rw[← add_div,div_le_div_iff_of_pos_right hxa]
        linarith
lemma qay (s:ℂ) (hs:0≤ s.re) {c a b:ℝ} (hc:0 < c) (ha:c≤ a) (hb:c≤ b) :
    ‖(a:ℂ) ^ (-2* s)- (b:ℂ) ^ (-2* s)‖≤ 2* ‖s‖* c ^ (-2* s.re- 1)* |a- b|:=by
  have hd:∀ t∈ Set.Ici c,HasDerivWithinAt (fun y:ℝ=>(y:ℂ) ^ (-2* s))
      ((-2* s)* (t:ℂ) ^ (-2* s- 1)) (Set.Ici c) t:=by
    intro t ht
    have ht0:0 < t:=hc.trans_le ht
    have h1:(t:ℂ)∈ Complex.slitPlane:=qca.2 ht0
    have h0:HasStrictDerivAt (fun y:ℂ=>y) 1 (t:ℂ):=hasStrictDerivAt_id _
    have h2:=(h0.cpow_const (c:=-2* s) h1).hasDerivAt.comp_ofReal
    exact (h2.congr_deriv (by ring)).hasDerivWithinAt
  have hbd:∀ t∈ Set.Ici c,‖(-2* s)* (t:ℂ) ^ (-2* s- 1)‖ ≤
      2* ‖s‖* c ^ (-2* s.re- 1):=by
    intro t ht
    have ht0:0 < t:=hc.trans_le ht
    rw[norm_mul,qbz ht0]
    have e1:‖(-2* s)‖=2* ‖s‖:=by
      rw[show (-2* s)=((-2:ℝ):ℂ)* s by push_cast; ring,norm_mul,qbq,
        qbp]
      norm_num
    have e2:(-2* s- 1).re=-2* s.re- 1:=by simp
    rw[e1,e2]
    have e3:t ^ (-2* s.re- 1)≤ c ^ (-2* s.re- 1) :=
      qb2 hc ht (by linarith)
    exact mul_le_mul_of_nonneg_left e3 (by positivity)
  have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Ici c) hb ha
  rwa[qbp] at this
lemma qbc (m:ℤ) {s:ℂ} (hs:0≤ s.re) {δ:ℝ} (hδ:0 < δ) {z x:ℂ}
    (hz:2* δ≤ ‖z‖) (hx:‖x- z‖≤ δ) :
    ‖qb m s x- qb m s z‖≤ δ* (2* |(m:ℝ)| + 2* ‖s‖)* (‖z‖ / 2) ^ (-2* s.re- 1):=by
  have hz0:0 < ‖z‖:=by linarith
  have hxz:‖z‖ / 2≤ ‖x‖:=by
    have:=norm_sub_norm_le z (z- x)
    rw[sub_sub_cancel,norm_sub_rev] at this
    linarith
  have hx0:0 < ‖x‖:=by linarith
  have hzne:z≠ 0:=norm_pos_iff.1 hz0
  have hxne:x≠ 0:=norm_pos_iff.1 hx0
  have hc:(0:ℝ) < ‖z‖ / 2:=by linarith
  rw[← qE m s hxne,← qE m s hzne]
  set u:=x / (‖x‖:ℂ) with hu_def
  set v:=z / (‖z‖:ℂ) with hv_def
  have hu:‖u‖=1:=by
    rw[hu_def,norm_div,qbq,qbp,abs_of_pos hx0,div_self hx0.ne']
  have hv:‖v‖=1:=by
    rw[hv_def,norm_div,qbq,qbp,abs_of_pos hz0,div_self hz0.ne']
  have hp:‖((‖x‖:ℝ):ℂ) ^ (-2* s)‖=‖x‖ ^ (-2* s.re):=by
    rw[qbz hx0]
    congr 1
    simp
  set Q:=(‖z‖ / 2) ^ (-2* s.re- 1) with hQ
  have e:u ^ m* ((‖x‖:ℝ):ℂ) ^ (-2* s)- v ^ m* ((‖z‖:ℝ):ℂ) ^ (-2* s) =
      (u ^ m- v ^ m)* ((‖x‖:ℝ):ℂ) ^ (-2* s) +
        v ^ m* (((‖x‖:ℝ):ℂ) ^ (-2* s)- ((‖z‖:ℝ):ℂ) ^ (-2* s)):=by ring
  rw[e]
  have t1:‖(u ^ m- v ^ m)* ((‖x‖:ℝ):ℂ) ^ (-2* s)‖≤ 2* |(m:ℝ)| * δ* Q:=by
    rw[norm_mul,hp]
    have h1:‖u ^ m- v ^ m‖≤ |(m:ℝ)| * (2* δ / ‖x‖):=by
      refine (qax m u v hu hv).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      refine (qbb hxne hzne).trans ?_
      rw[div_le_div_iff_of_pos_right hx0]
      linarith
    have h2:‖x‖ ^ (-2* s.re) / ‖x‖=‖x‖ ^ (-2* s.re- 1) :=
      (Real.rpow_sub_one hx0.ne' _).symm
    have h3:‖x‖ ^ (-2* s.re- 1)≤ Q:=qb2 hc hxz (by linarith)
    calc ‖u ^ m- v ^ m‖* ‖x‖ ^ (-2* s.re)≤ |(m:ℝ)| * (2* δ / ‖x‖)* ‖x‖ ^ (-2* s.re) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _=2* |(m:ℝ)| * δ* (‖x‖ ^ (-2* s.re) / ‖x‖):=by ring
      _=2* |(m:ℝ)| * δ* ‖x‖ ^ (-2* s.re- 1):=by rw[h2]
      _≤ 2* |(m:ℝ)| * δ* Q:=mul_le_mul_of_nonneg_left h3 (by positivity)
  have t2:‖v ^ m* (((‖x‖:ℝ):ℂ) ^ (-2* s)- ((‖z‖:ℝ):ℂ) ^ (-2* s))‖ ≤
      2* ‖s‖* δ* Q:=by
    rw[norm_mul,norm_zpow,hv,one_zpow,one_mul]
    have h1:=qay s hs hc hxz (by linarith:‖z‖ / 2≤ ‖z‖)
    have h2:|‖x‖- ‖z‖| ≤ δ:=(abs_norm_sub_norm_le x z).trans hx
    calc _≤ 2* ‖s‖* Q* |‖x‖- ‖z‖|:=h1
      _≤ 2* ‖s‖* Q* δ:=mul_le_mul_of_nonneg_left h2 (by positivity)
      _=2* ‖s‖* δ* Q:=by ring
  calc _≤ _:=norm_add_le _ _
    _≤ 2* |(m:ℝ)| * δ* Q+ 2* ‖s‖* δ* Q:=add_le_add t1 t2
    _=δ* (2* |(m:ℝ)| + 2* ‖s‖)* Q:=by ring
lemma qm (m:ℤ) (s:ℂ) {K:Set ℂ} (hK:∀ x∈ K,x≠ 0):ContinuousOn (qb m s) K :=
  fun x hx=>(qU m s (hK x hx)).continuousWithinAt
lemma qaz (m:ℤ) {s:ℂ} (hs:0≤ s.re) {K:Set ℂ} {δ:ℝ} (hδ:0 < δ)
    (hK0:0 < volume.real K) (hKf:volume K < ⊤) {z:ℂ}
    (hz:2* δ≤ ‖z‖) (hK:∀ x∈ K,‖x- z‖≤ δ) :
    ‖qb m s z- (volume.real K)⁻¹• ∫ x in K,qb m s x‖ ≤
      δ* (2* |(m:ℝ)| + 2* ‖s‖)* (‖z‖ / 2) ^ (-2* s.re- 1):=by
  have hsub:K⊆ closedBall z δ:=fun x hx=>by
    rw[mem_closedBall,dist_eq_norm]; exact hK x hx
  have hne:∀ x∈ closedBall z δ,x≠ 0:=fun x hx h0=>by
    rw[mem_closedBall,dist_eq_norm,h0,zero_sub,norm_neg] at hx
    linarith
  have hint:IntegrableOn (qb m s) K :=
    ((qm m s hne).integrableOn_compact (isCompact_closedBall z δ)).mono_set hsub
  have e1:qb m s z=(volume.real K)⁻¹• ∫ x in K,qb m s z:=by
    rw[setIntegral_const,smul_smul,inv_mul_cancel₀ hK0.ne',one_smul]
  have e2:qb m s z- (volume.real K)⁻¹• ∫ x in K,qb m s x =
      (volume.real K)⁻¹• ∫ x in K,(qb m s z- qb m s x):=by
    rw[integral_sub (f:=fun _=>qb m s z) (g:=qb m s) (integrableOn_const hKf.ne) hint,
      smul_sub,← e1]
  rw[e2,norm_smul,qbp,abs_inv,abs_of_pos hK0]
  have e3:=norm_setIntegral_le_of_norm_le_const hKf (fun x hx=>by
    rw[norm_sub_rev]; exact qbc m hs hδ hz (hK x hx))
    (f:=fun x=>qb m s z- qb m s x)
  calc (volume.real K)⁻¹* ‖∫ x in K,(qb m s z- qb m s x)‖ ≤
        (volume.real K)⁻¹* (δ* (2* |(m:ℝ)| + 2* ‖s‖)* (‖z‖ / 2) ^ (-2* s.re- 1) *
          volume.real K):=mul_le_mul_of_nonneg_left e3 (by positivity)
    _=_:=by field_simp
lemma qJ (m:ℤ) {K:Set ℂ} (hKm:MeasurableSet K) {r₁ r₂:ℝ} (hr₁:0 < r₁)
    (hK:∀ x∈ K,r₁≤ ‖x‖∧ ‖x‖≤ r₂):Differentiable ℂ (fun s=>∫ x in K,qb m s x):=by
  intro s₀
  have hK0:∀ x∈ K,x≠ 0:=fun x hx h=>by
    have:=(hK x hx).1; rw[h,norm_zero] at this; linarith
  have hKsub:K⊆ closedBall 0 r₂:=fun x hx=>by
    rw[mem_closedBall,dist_zero_right]; exact (hK x hx).2
  have hKf:volume K < ⊤:=(measure_mono hKsub).trans_lt measure_closedBall_lt_top
  have:IsFiniteMeasure (volume.restrict K):=isFiniteMeasure_restrict.2 hKf.ne
  set Kc:Set ℂ:=closedBall 0 r₂∩ {x | r₁≤ ‖x‖} with hKc
  have hKcc:IsCompact Kc:=(isCompact_closedBall 0 r₂).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKKc:K⊆ Kc:=fun x hx=>⟨hKsub hx,(hK x hx).1⟩
  have hKc0:∀ x∈ Kc,x≠ 0:=fun x hx h=>by
    have:=hx.2; rw[qb1,h,norm_zero] at this; linarith
  set Λ:=|Real.log r₁| + |Real.log r₂| with hΛ
  set E:=2* |s₀.re| + 2 with hE
  set F':ℂ→ ℂ→ ℂ:=fun s x=>qb m s x* (Complex.log (‖x‖:ℂ)* (-2)) with hF'
  have hlog:∀ x∈ K,|Real.log ‖x‖| ≤ Λ:=fun x hx=>by
    have h1:=qby hr₁ (hK x hx).1
    have h2:=qby (hr₁.trans_le (hK x hx).1) (hK x hx).2
    rw[abs_le]
    constructor <;> linarith [neg_abs_le (Real.log r₁),le_abs_self (Real.log r₂),
      abs_nonneg (Real.log r₁),abs_nonneg (Real.log r₂)]
  have hb:∀ x∈ K,∀ s∈ ball s₀ 1,‖F' s x‖≤ Real.exp (E* Λ)* (2* Λ):=by
    intro x hx s hs
    have hx0:0 < ‖x‖:=norm_pos_iff.2 (hK0 x hx)
    have hlg:‖Complex.log (‖x‖:ℂ)* (-2)‖=|Real.log ‖x‖| * 2:=by
      rw[norm_mul,← Complex.ofReal_log hx0.le,qbq,qbp,norm_neg]
      norm_num
    rw[hF']
    simp only[]
    rw[norm_mul,qn m s (hK0 x hx),hlg]
    have hsr:|s.re- s₀.re| ≤ 1:=by
      have:=qb5 (s- s₀)
      rw[qch] at this
      rw[mem_ball,dist_eq_norm] at hs
      linarith
    have e1:‖x‖ ^ (-2* s.re)≤ Real.exp (E* Λ):=by
      rw[Real.rpow_def_of_pos hx0]
      refine Real.exp_le_exp.2 ?_
      have h3:|-2* s.re| ≤ E:=by
        rw[abs_mul,abs_neg,abs_two,hE]
        have:=abs_sub_abs_le_abs_sub s.re s₀.re
        linarith
      calc Real.log ‖x‖* (-2* s.re)≤ |Real.log ‖x‖* (-2* s.re)|:=le_abs_self _
        _=|Real.log ‖x‖| * |-2* s.re|:=abs_mul _ _
        _≤ Λ* E:=mul_le_mul (hlog x hx) h3 (abs_nonneg _) (by positivity)
        _=E* Λ:=mul_comm _ _
    calc ‖x‖ ^ (-2* s.re)* (|Real.log ‖x‖| * 2)≤ Real.exp (E* Λ)* (Λ* 2) :=
          mul_le_mul e1 (mul_le_mul_of_nonneg_right (hlog x hx) (by norm_num))
            (by positivity) (by positivity)
      _=Real.exp (E* Λ)* (2* Λ):=by ring
  have hmeas:∀ s,AEStronglyMeasurable (fun x=>qb m s x) (volume.restrict K):=fun s =>
    (qm m s hK0).aestronglyMeasurable hKm
  have hcF':ContinuousOn (F' s₀) K:=by
    intro x hx
    have h1:((‖x‖:ℝ):ℂ)∈ Complex.slitPlane :=
      qca.2 (norm_pos_iff.2 (hK0 x hx))
    have h2:ContinuousAt (fun x:ℂ=>Complex.log ((‖x‖:ℝ):ℂ)) x :=
      ContinuousAt.clog (qcd.comp continuous_norm).continuousAt h1
    exact ((qU m s₀ (hK0 x hx)).mul (h2.mul continuousAt_const)).continuousWithinAt
  have hint:Integrable (fun x=>qb m s₀ x) (volume.restrict K) :=
    ((qm m s₀ hKc0).integrableOn_compact hKcc).mono_set hKKc
  have:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict K)
    (F:=fun s x=>qb m s x) (F':=F') (x₀:=s₀) (ball_mem_nhds s₀ one_pos)
    (qcc hmeas) hint (hcF'.aestronglyMeasurable hKm)
    (ae_restrict_of_forall_mem hKm fun x hx s hs=>hb x hx s hs) (integrable_const _)
    (ae_restrict_of_forall_mem hKm fun x hx s _=>qw m s (hK0 x hx))
  exact this.2.differentiableAt
lemma qan (L:Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (P:Set ℂ) (δ:ℝ),IsAddFundamentalDomain L P volume∧ MeasurableSet P∧ 1≤ δ ∧
      (∀ x∈ P,‖x‖≤ δ)∧ 0 < volume.real P∧ volume P < ⊤:=by
  let b:=Module.Free.chooseBasis ℤ L
  obtain ⟨δ,hδ⟩:=isBounded_iff_forall_norm_le.1
    (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ))
  have hlt:volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) < ⊤ :=
    Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)
  refine ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ),max δ 1,
    ZLattice.isAddFundamentalDomain b volume,ZSpan.fundamentalDomain_measurableSet _,
    le_max_right _ _,fun x hx=>(hδ x hx).trans (le_max_left _ _),?_,hlt⟩
  exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _) hlt.ne
lemma qP {L:Submodule ℤ ℂ} (g:L) (P:Set ℂ) :
    (g +ᵥ P)=(fun x=>(-(g:ℂ))+ x) ⁻¹' P:=by
  ext x
  rw[Set.mem_vadd_set_iff_neg_vadd_mem,Submodule.vadd_def,vadd_eq_add,Set.mem_preimage]
  simp
lemma qK {L:Submodule ℤ ℂ} (g:L) {P:Set ℂ} (hP:MeasurableSet P) {δ:ℝ}
    (hδ:∀ x∈ P,‖x‖≤ δ):MeasurableSet (g +ᵥ P)∧ volume (g +ᵥ P)=volume P ∧
      ∀ x∈ g +ᵥ P,‖x- g‖≤ δ:=by
  rw[qP]
  refine ⟨(measurable_const_add _) hP,measure_preimage_add _ _ _,fun x hx=>?_⟩
  have h:‖-(g:ℂ)+ x‖≤ δ:=hδ _ hx
  rwa[neg_add_eq_sub] at h
lemma qQ (m:ℤ) (hm:m≠ 0) (s:ℂ) (R:ℝ) :
    ∫ x,Set.indicator {x:ℂ | R≤ ‖x‖} (qb m s) x=0:=by
  set F:=Set.indicator {x:ℂ | R≤ ‖x‖} (qb m s) with hF
  set u:Circle:=Circle.exp (Real.pi / m) with hu_def
  have hmc:(m:ℂ)≠ 0:=Int.cast_ne_zero.2 hm
  have hu:((u:ℂ)) ^ m=-1:=by
    rw[hu_def,Circle.coe_exp,← Complex.exp_int_mul]
    have e:(m:ℂ)* (((Real.pi / m:ℝ):ℂ)* Complex.I)=Real.pi* Complex.I:=by
      push_cast
      field_simp
    rw[e,Complex.exp_pi_mul_I]
  have hF2:∀ x,F ((u:ℂ)* x)=-F x:=by
    intro x
    have hn:‖(u:ℂ)* x‖=‖x‖:=by rw[norm_mul,Circle.norm_coe,one_mul]
    rw[hF]
    by_cases h:R≤ ‖x‖
    · rw[Set.indicator_of_mem (show (u:ℂ)* x∈ {x:ℂ | R≤ ‖x‖} by
        rw[qb1,hn]; exact h),
        Set.indicator_of_mem (show x∈ {x:ℂ | R≤ ‖x‖} from h)]
      unfold qb
      rw[mul_zpow,hu,hn]
      ring
    · rw[Set.indicator_of_notMem (show (u:ℂ)* x ∉ {x:ℂ | R≤ ‖x‖} by
        rw[qb1,hn]; exact h),Set.indicator_of_notMem
          (show x ∉ {x:ℂ | R≤ ‖x‖} from h),neg_zero]
  have e:=(rotation u).measurePreserving.integral_comp
    (rotation u).toHomeomorph.measurableEmbedding F
  simp only[rotation_apply] at e
  have e2:∫ x,F ((u:ℂ)* x)=-∫ x,F x:=by
    rw[← integral_neg]
    exact integral_congr_ae (qcc hF2)
  rw[e2] at e
  linear_combination (-1 / 2:ℂ)* e
lemma qbd (s:ℂ) (hs:1 < s.re) {R:ℝ} (hR:0 < R) :
    ∫ x,Set.indicator {x:ℂ | R≤ ‖x‖} (qb 0 s) x =
      Real.pi* (R:ℂ) ^ (2- 2* s) / (s- 1):=by
  set w:ℂ:=-((0:ℤ):ℂ)- 2* s with hw
  set h:ℝ→ ℂ:=Set.indicator (Set.Ici R) (fun y:ℝ=>(y:ℂ) ^ w) with hh
  have e1:(Set.indicator {x:ℂ | R≤ ‖x‖} (qb 0 s))=fun x=>h ‖x‖:=by
    funext x
    rw[hh]
    by_cases hx:R≤ ‖x‖
    · rw[Set.indicator_of_mem (show x∈ {x:ℂ | R≤ ‖x‖} from hx),
        Set.indicator_of_mem (show ‖x‖∈ Set.Ici R from hx)]
      unfold qb
      rw[zpow_zero,one_mul]
    · rw[Set.indicator_of_notMem (show x ∉ {x:ℂ | R≤ ‖x‖} from hx),
        Set.indicator_of_notMem (show ‖x‖ ∉ Set.Ici R from hx)]
  rw[e1,MeasureTheory.integral_fun_norm_addHaar volume h,qbv]
  have hv:volume.real (Metric.ball (0:ℂ) 1)=Real.pi:=by
    rw[measureReal_def,Complex.volume_ball]
    simp
  have e2:∫ y in Set.Ioi (0:ℝ),y ^ (2- 1)• h y =
      ∫ y in Set.Ioi (0:ℝ),(Set.Ici R).indicator (fun y:ℝ=>(y:ℂ) ^ (w+ 1)) y:=by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy=>?_
    have hy0:(0:ℝ) < y:=hy
    rw[hh]
    by_cases hyR:R≤ y
    · rw[Set.indicator_of_mem (show y∈ Set.Ici R from hyR),
        Set.indicator_of_mem (show y∈ Set.Ici R from hyR),pow_one,qb6,
        qck _ _ (qbr.2 hy0.ne'),Complex.cpow_one]
      ring
    · rw[Set.indicator_of_notMem (show y ∉ Set.Ici R from hyR),
        Set.indicator_of_notMem (show y ∉ Set.Ici R from hyR),smul_zero]
  have hre:(w+ 1).re < -1:=by rw[hw]; simp; linarith
  have e3:∫ y in Set.Ioi (0:ℝ),(Set.Ici R).indicator (fun y:ℝ=>(y:ℂ) ^ (w+ 1)) y =
      -(R:ℂ) ^ (w+ 1+ 1) / (w+ 1+ 1):=by
    rw[setIntegral_indicator measurableSet_Ici,
      show Set.Ioi (0:ℝ)∩ Set.Ici R=Set.Ici R from Set.inter_eq_right.2
        (fun y hy=>lt_of_lt_of_le hR hy),integral_Ici_eq_integral_Ioi,
      integral_Ioi_cpow_of_lt hre hR]
  rw[hv,e2,e3]
  have hs1:s- 1≠ 0:=fun h=>by
    have:=congrArg Complex.re h; simp at this; linarith
  have e4:w+ 1+ 1=2- 2* s:=by rw[hw]; push_cast; ring
  rw[e4]
  rw[nsmul_eq_mul,qb6]
  generalize (R:ℂ) ^ (2- 2* s)=q
  rw[show (2:ℂ)- 2* s=-2* (s- 1) by ring]
  push_cast
  field_simp <;> ring
lemma qV (L:Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (R₁ A K₁ K₂:ℝ),0 < R₁∧ 0 < A∧ 0≤ K₁∧ 0≤ K₂∧ ∀ m:ℤ,∃ G:ℂ→ ℂ,
      DifferentiableOn ℂ G {s | 1 / 2 < s.re} ∧
      (∀ s:ℂ,1 < s.re→ HasSum (fun z:L=>qb m s (z:ℂ))
        (G s+ A⁻¹• ∫ x,Set.indicator {x:ℂ | R₁≤ ‖x‖} (qb m s) x)) ∧
      ∀ s:ℂ,5 / 8≤ s.re→ s.re≤ 13 / 8→ ‖G s‖≤ K₁* (‖s‖+ |(m:ℝ)|)+ K₂:=by
  obtain ⟨P,δ,hFD,hPm,hδ1,hPδ,hA0,hPf⟩:=qan L
  have hδ:0 < δ:=by linarith
  set A:=volume.real P with hA
  set R₁:ℝ:=δ+ 1 with hR₁
  set R₀:ℝ:=2* δ+ 2 with hR₀
  have hrank:(Module.finrank ℤ L:ℝ)=2:=by
    rw[ZLattice.rank ℝ L,qbv]; norm_num
  have hc:=fun g:L=>qK g hPm hPδ
  have hcA:∀ g:L,volume.real (g +ᵥ P)=A:=fun g=>by
    rw[hA,measureReal_def,measureReal_def,(hc g).2.1]
  have hcf:∀ g:L,volume (g +ᵥ P) < ⊤:=fun g=>by rw[(hc g).2.1]; exact hPf
  have hSm:MeasurableSet {x:ℂ | R₁≤ ‖x‖}:=measurableSet_le measurable_const measurable_norm
  have hfin:Set.Finite {z:L | ‖(z:ℂ)‖ < R₀}:=by
    have hsum:=qcb L (-3) (by rw[hrank]; norm_num)
    have hev:=Filter.eventually_cofinite.1 (hsum.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity:(0:ℝ) < R₀ ^ (-3:ℝ))))
    refine (hev.insert 0).subset fun z hz=>?_
    by_cases h0:z=0
    · exact Or.inl h0
    · refine Or.inr ?_
      show ¬ ‖z‖ ^ (-3:ℝ) < R₀ ^ (-3:ℝ)
      have hz0:0 < ‖z‖:=norm_pos_iff.2 h0
      exact not_lt.2 (qb2 hz0 (le_of_lt hz) (by norm_num))
  set T:=hfin.toFinset with hT
  set maj:ℝ→ L→ ℝ:=fun σ z=>if R₀≤ ‖(z:ℂ)‖ then (‖(z:ℂ)‖ / 2) ^ (-2* σ- 1) else 0
    with hmaj
  have hmaj0:∀ σ z,0≤ maj σ z:=fun σ z=>by
    rw[hmaj]; simp only[]; split_ifs <;> positivity
  have hmajs:∀ σ:ℝ,1 / 2 < σ→ Summable (maj σ):=by
    intro σ hσ
    have hs:=(qcb L (-2* σ- 1) (by rw[hrank]; linarith)).mul_left
      ((2:ℝ) ^ (2* σ+ 1))
    refine qbt (hmaj0 σ) (fun z=>?_) hs
    rw[hmaj]
    simp only[]
    split_ifs with h
    · rw[Real.div_rpow (norm_nonneg _) zero_le_two,div_eq_mul_inv,mul_comm,
        ← Real.rpow_neg zero_le_two,show -(-2* σ- 1)=2* σ+ 1 by ring]
      exact le_rfl
    · positivity
  have hmajm:∀ σ σ':ℝ,σ'≤ σ→ ∀ z,maj σ z≤ maj σ' z:=by
    intro σ σ' h z
    rw[hmaj]
    simp only[]
    split_ifs with hz
    · exact qb4 (by linarith) (by linarith)
    · exact le_rfl
  set F:ℤ→ ℂ→ ℂ→ ℂ:=fun m s=>Set.indicator {x:ℂ | R₁≤ ‖x‖} (qb m s) with hFdef
  set a:ℤ→ ℂ→ L→ ℂ:=fun m s z=>if R₀≤ ‖(z:ℂ)‖ then
    qb m s z- A⁻¹• ∫ x in z +ᵥ P,qb m s x else 0 with ha
  set b:ℤ→ ℂ→ L→ ℂ:=fun m s z=>(if (z:ℂ)=0 then 0 else qb m s z) -
    A⁻¹• ∫ x in z +ᵥ P,F m s x with hb
  have hbig:∀ z:L,R₀≤ ‖(z:ℂ)‖→ ∀ x∈ z +ᵥ P,R₁≤ ‖x‖∧ ‖x‖≤ ‖(z:ℂ)‖+ δ:=by
    intro z hz x hx
    have h1:=(hc z).2.2 x hx
    constructor
    · have:=norm_sub_norm_le (z:ℂ) (z- x)
      rw[sub_sub_cancel,norm_sub_rev] at this
      linarith
    · have:=norm_add_le (x- z) (z:ℂ)
      rw[sub_add_cancel] at this
      linarith
  have hbnd:∀ m s,0≤ s.re→ ∀ σ',σ'≤ s.re→ ∀ z:L,
      ‖a m s z‖≤ δ* (2* |(m:ℝ)| + 2* ‖s‖)* maj σ' z:=by
    intro m s hs σ' hσ' z
    rw[ha]
    simp only[]
    split_ifs with hz
    · have hz2:2* δ≤ ‖(z:ℂ)‖:=by linarith
      have h1:=qaz m hs hδ (by rw[hcA]; exact hA0) (hcf z) hz2 (hc z).2.2
      rw[hcA] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h2:=hmajm s.re σ' hσ' z
      rw[hmaj] at h2
      rw[hmaj]
      simp only[if_pos hz] at h2 ⊢
      exact h2
    · rw[norm_zero]; exact mul_nonneg (by positivity) (hmaj0 σ' z)
  have hdiffa:∀ m (z:L),Differentiable ℂ (fun s=>a m s z):=by
    intro m z
    rw[ha]
    simp only[]
    split_ifs with hz
    · have hz0:(z:ℂ)≠ 0:=fun h=>by rw[h,norm_zero] at hz; linarith
      exact Differentiable.sub (fun s=>(qw m s hz0).differentiableAt)
        ((qJ m (hc z).1 (by linarith:(0:ℝ) < R₁) (hbig z hz)).const_smul A⁻¹)
    · exact differentiable_const 0
  have hFint:∀ m s (z:L),∫ x in z +ᵥ P,F m s x =
      ∫ x in (z +ᵥ P)∩ {x | R₁≤ ‖x‖},qb m s x :=
    fun m s z=>setIntegral_indicator hSm
  have hdiffb:∀ m (z:L),Differentiable ℂ (fun s=>b m s z):=by
    intro m z
    rw[hb]
    simp only[hFint]
    have hK:∀ x∈ (z +ᵥ P)∩ {x | R₁≤ ‖x‖},R₁≤ ‖x‖∧ ‖x‖≤ ‖(z:ℂ)‖+ δ:=by
      intro x hx
      refine ⟨hx.2,?_⟩
      have:=norm_add_le (x- z) (z:ℂ)
      rw[sub_add_cancel] at this
      linarith [(hc z).2.2 x hx.1]
    have h2:=(qJ m ((hc z).1.inter hSm) (by linarith:(0:ℝ) < R₁) hK).const_smul A⁻¹
    by_cases hz:(z:ℂ)=0
    · simp only[hz,if_true]
      exact (differentiable_const 0).sub h2
    · simp only[hz,if_false]
      exact Differentiable.sub (fun s=>(qw m s hz).differentiableAt) h2
  refine ⟨R₁,A,2* δ* ∑' z,maj (5 / 8) z,∑ z∈ T,((if (z:ℂ)=0 then 0 else
    ‖(z:ℂ)‖ ^ (-5 / 4:ℝ)+ ‖(z:ℂ)‖ ^ (-13 / 4:ℝ))+ 1),by linarith,hA0,
    mul_nonneg (by positivity) (tsum_nonneg (hmaj0 (5 / 8))),
    Finset.sum_nonneg fun z _=>by split_ifs <;> positivity,fun m=>?_⟩
  refine ⟨fun s=>(∑' z,a m s z)+ ∑ z∈ T,b m s z,?_,?_,?_⟩
  · intro s₀ hs₀
    rw[qb1] at hs₀
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.add ?_
      (Differentiable.differentiableAt (fun s=>?_)))
    · set r:=min 1 ((s₀.re- 1 / 2) / 2) with hr
      have hr0:0 < r:=lt_min one_pos (by linarith)
      have hr1:r≤ 1:=min_le_left _ _
      have hr2:r≤ (s₀.re- 1 / 2) / 2:=min_le_right _ _
      have hσ1:1 / 2 < s₀.re- r:=by linarith
      have hU:=differentiableOn_tsum_of_summable_norm (U:=ball s₀ r)
        ((hmajs (s₀.re- r) hσ1).mul_left (δ* (2* |(m:ℝ)| + 2* (‖s₀‖+ 1))))
        (fun z=>(hdiffa m z).differentiableOn) isOpen_ball (fun z s hs=>by
          rw[mem_ball,dist_eq_norm] at hs
          have h1:s₀.re- r≤ s.re:=by
            have:=qb5 (s- s₀)
            rw[qch,abs_le] at this
            linarith
          have h2:‖s‖≤ ‖s₀‖+ 1:=by
            have:=norm_add_le (s- s₀) s₀
            rw[sub_add_cancel] at this
            linarith
          refine (hbnd m s (by linarith) _ h1 z).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
            (hmaj0 _ z))
      exact hU.differentiableAt (ball_mem_nhds s₀ hr0)
    · exact (Differentiable.fun_sum fun z _=>hdiffb m z) s
  · intro s hs
    have hs0:s≠ 0:=fun h=>by rw[h,qcn] at hs; linarith
    have hFi:Integrable (F m s):=by
      have hmeas:AEStronglyMeasurable (F m s) volume:=by
        rw[hFdef]
        refine (aestronglyMeasurable_indicator_iff hSm).2 ?_
        refine (qm m s fun x hx h0=>?_).aestronglyMeasurable hSm
        have:=hx; rw[qb1,h0,norm_zero] at this; linarith
      refine Integrable.mono' ((integrable_one_add_norm (E:=ℂ) (μ:=volume) (r:=2* s.re)
        (by rw[qbv]; push_cast; linarith)).const_mul
          ((2:ℝ) ^ (2* s.re))) hmeas (qcc fun x=>?_)
      rw[hFdef]
      simp only[]
      by_cases hx:R₁≤ ‖x‖
      · rw[Set.indicator_of_mem (show x∈ {x:ℂ | R₁≤ ‖x‖} from hx)]
        have hx1:1≤ ‖x‖:=by linarith
        have hx0:x≠ 0:=fun h=>by rw[h,norm_zero] at hx1; linarith
        rw[qn m s hx0]
        have h1:(2* ‖x‖) ^ (-(2* s.re))≤ (1+ ‖x‖) ^ (-(2* s.re)) :=
          qb2 (by positivity) (by linarith) (by linarith)
        rw[Real.mul_rpow zero_le_two (norm_nonneg _)] at h1
        have h2:(2:ℝ) ^ (2* s.re)* (2:ℝ) ^ (-(2* s.re))=1:=by
          rw[← qci zero_lt_two,add_neg_cancel,Real.rpow_zero]
        have h3:‖x‖ ^ (-2* s.re)=‖x‖ ^ (-(2* s.re)):=by ring_nf
        rw[h3]
        calc ‖x‖ ^ (-(2* s.re))=(2:ℝ) ^ (2* s.re)* ((2:ℝ) ^ (-(2* s.re)) *
              ‖x‖ ^ (-(2* s.re))):=by rw[← mul_assoc,h2,one_mul]
          _≤ (2:ℝ) ^ (2* s.re)* (1+ ‖x‖) ^ (-(2* s.re)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw[Set.indicator_of_notMem (show x ∉ {x:ℂ | R₁≤ ‖x‖} from hx),norm_zero]
        positivity
    have:MeasurableConstVAdd L ℂ:=⟨fun c=>measurable_const_add (c:ℂ)⟩
    have:VAddInvariantMeasure L ℂ (volume:Measure ℂ) :=
      ⟨fun c t _=>measure_preimage_add volume (c:ℂ) t⟩
    have hsumc:Summable (fun z:L=>∫ x in z +ᵥ P,F m s x):=by
      have hl:=hFD.lintegral_eq_tsum (fun x=>‖F m s x‖ₑ)
      have hfin2:∑' z:L,∫⁻ x in z +ᵥ P,‖F m s x‖ₑ≠ ⊤:=by
        rw[← hl]; exact hFi.2.ne
      refine Summable.of_norm_bounded (g:=fun z:L=>(∫⁻ x in z +ᵥ P,‖F m s x‖ₑ).toReal)
        (ENNReal.summable_toReal hfin2) fun z=>?_
      have:=norm_integral_le_lintegral_norm (μ:=volume.restrict (z +ᵥ P)) (F m s)
      simpa only [ofReal_norm] using this
    have hc3:HasSum (fun z:L=>A⁻¹• ∫ x in z +ᵥ P,F m s x) (A⁻¹• ∫ x,F m s x):=by
      rw[hFD.integral_eq_tsum (F m s) hFi]
      exact hsumc.hasSum.const_smul A⁻¹
    have hc1:HasSum (fun z:L=>a m s z) (∑' z,a m s z) :=
      (Summable.of_norm_bounded (g:=fun z=>δ* (2* |(m:ℝ)| + 2* ‖s‖)* maj (s.re) z)
        ((hmajs s.re (by linarith)).mul_left _)
        fun z=>hbnd m s (by linarith) s.re le_rfl z).hasSum
    have hc2:HasSum (fun z:L=>if z∈ T then b m s z else 0) (∑ z∈ T,b m s z):=by
      have h:HasSum (fun z:L=>if z∈ T then b m s z else 0)
          (∑ z∈ T,if z∈ T then b m s z else 0) :=
        hasSum_sum_of_ne_finset_zero fun z hz=>if_neg hz
      rwa[Finset.sum_ite_mem,Finset.inter_self] at h
    have hall:=(hc1.add hc2).add hc3
    convert hall using 1
    funext z
    by_cases hz:R₀≤ ‖(z:ℂ)‖
    · have hzT:z ∉ T:=by rw[hT,Set.Finite.mem_toFinset,qb1]; linarith
      rw[if_neg hzT,ha]
      simp only[if_pos hz,add_zero]
      have e:∫ x in z +ᵥ P,F m s x=∫ x in z +ᵥ P,qb m s x:=by
        refine setIntegral_congr_fun (hc z).1 fun x hx=>?_
        rw[hFdef]
        exact Set.indicator_of_mem (show x∈ {x:ℂ | R₁≤ ‖x‖} from (hbig z hz x hx).1) _
      rw[e]
      abel
    · have hzT:z∈ T:=by rw[hT,Set.Finite.mem_toFinset,qb1]; linarith
      rw[if_pos hzT,ha,hb]
      simp only[if_neg hz,zero_add]
      by_cases h0:(z:ℂ)=0
      · rw[if_pos h0,h0,qv m hs0]
        abel
      · rw[if_neg h0]
        abel
  · intro s hs1 hs2
    have hs0:0≤ s.re:=by linarith
    have g1:‖∑' z,a m s z‖≤ 2* δ* (∑' z,maj (5 / 8) z)* (‖s‖+ |(m:ℝ)|):=by
      have hh:=((hmajs (5 / 8) (by norm_num)).hasSum.mul_left (δ* (2* |(m:ℝ)| + 2* ‖s‖)))
      refine (tsum_of_norm_bounded hh fun z=>hbnd m s hs0 (5 / 8) hs1 z).trans (le_of_eq ?_)
      ring
    have g2:‖∑ z∈ T,b m s z‖≤ ∑ z∈ T,((if (z:ℂ)=0 then 0 else
        ‖(z:ℂ)‖ ^ (-5 / 4:ℝ)+ ‖(z:ℂ)‖ ^ (-13 / 4:ℝ))+ 1):=by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _=>?_)
      rw[hb]
      simp only[]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · by_cases h0:(z:ℂ)=0
        · rw[if_pos h0,if_pos h0,norm_zero]
        · rw[if_neg h0,if_neg h0,qn m s h0]
          have hz0:0 < ‖(z:ℂ)‖:=norm_pos_iff.2 h0
          by_cases h1:1≤ ‖(z:ℂ)‖
          · have:=qb4 h1
              (show -2* s.re≤ (-5 / 4:ℝ) by linarith)
            linarith [qbs (norm_nonneg (z:ℂ)) (-13 / 4:ℝ)]
          · have:=Real.rpow_le_rpow_of_exponent_ge hz0 (le_of_lt (not_le.1 h1))
              (show (-13 / 4:ℝ)≤ -2* s.re by linarith)
            linarith [qbs (norm_nonneg (z:ℂ)) (-5 / 4:ℝ)]
      · rw[norm_smul,qbp,abs_inv,abs_of_pos hA0]
        have h3:=norm_setIntegral_le_of_norm_le_const (hcf z) (C:=1) (f:=F m s)
          (fun x _=>by
            rw[hFdef]
            simp only[]
            by_cases hx:R₁≤ ‖x‖
            · rw[Set.indicator_of_mem (show x∈ {x:ℂ | R₁≤ ‖x‖} from hx)]
              have hx0:x≠ 0:=fun h=>by rw[h,norm_zero] at hx; linarith
              rw[qn m s hx0]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
            · rw[Set.indicator_of_notMem (show x ∉ {x:ℂ | R₁≤ ‖x‖} from hx),norm_zero]
              exact zero_le_one)
        rw[hcA,one_mul] at h3
        calc A⁻¹* ‖∫ x in z +ᵥ P,F m s x‖≤ A⁻¹* A :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _=1:=inv_mul_cancel₀ hA0.ne'
    calc ‖(∑' z,a m s z)+ ∑ z∈ T,b m s z‖≤ ‖∑' z,a m s z‖+ ‖∑ z∈ T,b m s z‖ :=
          norm_add_le _ _
      _≤ _:=add_le_add g1 g2
theorem qo (L:Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ K:ℝ,∀ m:ℤ,m≠ 0→ ∃ G:ℂ→ ℂ,DifferentiableOn ℂ G {s | 1 / 2 < s.re} ∧
      (∀ s:ℂ,1 < s.re→ HasSum (fun z:{z:L // (z:ℂ)≠ 0}=>qb m s (z:ℂ)) (G s)) ∧
      ∀ s:ℂ,5 / 8≤ s.re→ s.re≤ 13 / 8→ ‖G s‖≤ K* (‖s‖+ |(m:ℝ)|):=by
  obtain ⟨R₁,A,K₁,K₂,hR₁,hA,hK₁,hK₂,h⟩:=qV L
  refine ⟨K₁+ K₂,fun m hm=>?_⟩
  obtain ⟨G,hG,hs,hg⟩:=h m
  refine ⟨G,hG,fun s hs1=>?_,fun s h1 h2=>(hg s h1 h2).trans ?_⟩
  · have hs0:s≠ 0:=fun h=>by rw[h,qcn] at hs1; linarith
    have e:=hs s hs1
    rw[qQ m hm s R₁,smul_zero,add_zero] at e
    have hsupp:Function.support (fun z:L=>qb m s (z:ℂ))⊆ {z:L | (z:ℂ)≠ 0} :=
      fun z hz h0=>hz (by simp only[h0,qv m hs0])
    exact (hasSum_subtype_iff_of_support_subset hsupp).2 e
  · have hm1:(1:ℝ)≤ |(m:ℝ)|:=by
      rw[← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    nlinarith [norm_nonneg s]
theorem qC (L:Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (kappa:ℝ) (G:ℂ→ ℂ),0 < kappa∧ DifferentiableOn ℂ G {s | 1 / 2 < s.re} ∧
      ∀ s:ℂ,1 < s.re →
        HasSum (fun z:{z:L // (z:ℂ)≠ 0}=>qb 0 s (z:ℂ)) (kappa / (s- 1)+ G s):=by
  obtain ⟨R₁,A,K₁,K₂,hR₁,hA,-,-,h⟩:=qV L
  obtain ⟨G,hG,hs,-⟩:=h 0
  set f:ℂ→ ℂ:=fun s=>(R₁:ℂ) ^ (2- 2* s) with hf
  have hR:(R₁:ℂ)≠ 0:=qbr.2 hR₁.ne'
  have hfd:Differentiable ℂ f:=fun s =>
    ((((hasDerivAt_id' s).const_mul (2:ℂ)).const_sub 2).const_cpow (Or.inl hR)).differentiableAt
  have hds:DifferentiableOn ℂ (dslope f 1) Set.univ :=
    (differentiableOn_dslope Filter.univ_mem).2 hfd.differentiableOn
  refine ⟨Real.pi / A,fun s=>G s+ ((A⁻¹* Real.pi:ℝ):ℂ)* dslope f 1 s,by positivity,
    hG.add ((hds.mono (Set.subset_univ _)).const_mul _),fun s hs1=>?_⟩
  have hs0:s≠ 0:=fun h=>by rw[h,qcn] at hs1; linarith
  have hs1':s≠ 1:=fun h=>by rw[h,Complex.one_re] at hs1; linarith
  have e:=hs s hs1
  rw[qbd s hs1 hR₁] at e
  have hsupp:Function.support (fun z:L=>qb 0 s (z:ℂ))⊆ {z:L | (z:ℂ)≠ 0} :=
    fun z hz h0=>hz (by simp only[h0,qv 0 hs0])
  refine (hasSum_subtype_iff_of_support_subset hsupp).2 ?_
  convert e using 1
  have e2:dslope f 1 s=(f s- f 1) / (s- 1):=by
    rw[dslope_of_ne _ hs1',slope_def_field]
  have e3:f 1=1:=by rw[hf]; simp
  have hsub:s- 1≠ 0:=sub_ne_zero.2 hs1'
  have hA':(A:ℂ)≠ 0:=qbr.2 hA.ne'
  show ((Real.pi / A:ℝ):ℂ) / (s- 1)+ (G s+ ((A⁻¹* Real.pi:ℝ):ℂ)* dslope f 1 s)=_
  rw[e2,e3,hf,qb6]
  beta_reduce
  generalize (R₁:ℂ) ^ (2- 2* s)=q
  push_cast
  field_simp
  ring
end P2K
end
theorem qbe {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)] (φ:F →+* ℂ) (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm0:m≠ 0) (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) :
    ∃ L:ℂ→ ℂ,DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧
      (∀ s:ℂ,1 < s.re→ HasSum (qa φ m s) (L s)):=by
  obtain ⟨hdisc,hlat⟩:=qg hF φ
  obtain ⟨K,hK⟩:=qo (qd φ)
  obtain ⟨G,hGd,hGs,-⟩:=hK m hm0
  exact ⟨fun s=>G s / (Nat.card (𝓞 F)ˣ:ℂ),hGd.div_const _,
    fun s hs=>qk φ hF m hm s hs (G s) (hGs s hs)⟩
theorem qbf {F:Type} [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
    [IsPrincipalIdealRing (𝓞 F)] (φ:F →+* ℂ) (hF:Module.finrank ℚ F=2) :
    ∃ K:ℝ,∀ m:ℤ,m≠ 0→ (∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) →
      ∀ L:ℂ→ ℂ,DifferentiableOn ℂ L {s | 1 / 2 < s.re} →
        (∀ s:ℂ,1 < s.re→ HasSum (qa φ m s) (L s)) →
        ∀ s:ℂ,5 / 8≤ s.re→ s.re≤ 13 / 8→ ‖L s‖≤ K* (‖s‖+ |(m:ℝ)|):=by
  obtain ⟨hdisc,hlat⟩:=qg hF φ
  obtain ⟨K,hK⟩:=qo (qd φ)
  haveI:=qj hF
  have hw:(0:ℝ) < (Nat.card (𝓞 F)ˣ:ℝ):=by
    have h1:0 < Nat.card (𝓞 F)ˣ:=Nat.card_pos
    exact_mod_cast h1
  have hw':((Nat.card (𝓞 F)ˣ:ℕ):ℝ)≠ 0:=ne_of_gt hw
  refine ⟨K / (Nat.card (𝓞 F)ˣ:ℝ),fun m hm0 hm L hLd hLs s h1 h2=>?_⟩
  obtain ⟨G,hGd,hGs,hGb⟩:=hK m hm0
  have h3:∀ s:ℂ,1 < s.re→ L s=G s / (Nat.card (𝓞 F)ˣ:ℂ):=fun s hs =>
    (hLs s hs).unique (qk φ hF m hm s hs (G s) (hGs s hs))
  have h4:L s=G s / (Nat.card (𝓞 F)ˣ:ℂ) :=
    qag hLd (hGd.div_const _) h3 s (by linarith)
  have h5:‖G s‖≤ K* (‖s‖+ |(m:ℝ)|):=hGb s h1 h2
  rw[h4,norm_div,Complex.norm_natCast]
  rw[div_le_iff₀ hw]
  have h6:K / (Nat.card (𝓞 F)ˣ:ℝ)* (‖s‖+ |(m:ℝ)|)* (Nat.card (𝓞 F)ˣ:ℝ)
      = K* (‖s‖+ |(m:ℝ)|):=by
    field_simp
  rw[h6]
  exact h5
section
open NumberField Complex Filter Topology Metric Set MeasureTheory
open scoped Pointwise
noncomputable section P2T6
end P2T6
end
section
lemma qa0 {κ:ℝ} (hκ:0 < κ) {G:ℂ→ ℂ} (hG:DifferentiableOn ℂ G {s | 1 / 2 < s.re}) :
    ∃ A ε:ℝ,0 < ε∧ ∀ Z:ℂ→ ℂ,(∀ s:ℂ,1 < s.re→ Z s=κ / (s- 1)+ G s) →
      ∀ σ:ℝ,1 < σ→ σ≤ 1+ ε→ (-(deriv Z σ / Z σ)).re≤ 1 / (σ- 1)+ A:=by
  have hO:IsOpen {s:ℂ | 1 / 2 < s.re}:=isOpen_lt continuous_const qb9
  have hK:IsCompact ((fun x:ℝ=>(x:ℂ)) '' Icc 1 2) :=
    isCompact_Icc.image qcd
  have hKO:(fun x:ℝ=>(x:ℂ)) '' Icc 1 2⊆ {s:ℂ | 1 / 2 < s.re}:=by
    rintro _ ⟨x,hx,rfl⟩
    show 1 / 2 < ((x:ℂ)).re
    rw[qbx]
    linarith [hx.1]
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKO)
  obtain ⟨B',hB'⟩:=hK.exists_bound_of_continuousOn ((hG.deriv hO).continuousOn.mono hKO)
  obtain ⟨g,hg0,hg1,hg2⟩:∃ g:ℝ,0≤ g∧ B≤ g∧ B'≤ g :=
    ⟨max 0 (max B B'),le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨4* g / κ,min 1 (κ / (2* g+ 1)),lt_min one_pos (by positivity),?_⟩
  intro Z hZ σ h1 h2
  obtain ⟨x,hx⟩:∃ x:ℝ,x=σ- 1:=⟨_,rfl⟩
  have hx0:0 < x:=by linarith
  have hx1:x≤ 1:=by linarith [min_le_left 1 (κ / (2* g+ 1))]
  have hx2:x* (2* g+ 1)≤ κ:=by
    rw[← le_div_iff₀ (by linarith)]
    linarith [min_le_right 1 (κ / (2* g+ 1))]
  have hσK:(σ:ℂ)∈ (fun x:ℝ=>(x:ℂ)) '' Icc 1 2:=⟨σ,⟨h1.le,by linarith⟩,rfl⟩
  have hσO:=hKO hσK
  have b1:‖G σ‖≤ g:=(hB _ hσK).trans hg1
  have b2:‖deriv G σ‖≤ g:=(hB' _ hσK).trans hg2
  have hxc:(σ:ℂ)- 1=(x:ℂ):=by rw[hx,Complex.ofReal_sub,qce]
  have hxn:(x:ℂ)≠ 0:=qbr.2 hx0.ne'
  have hnx:‖(x:ℂ)‖=x:=Complex.norm_of_nonneg hx0.le
  have hσ1:1 < ((σ:ℂ)).re:=by rwa[qbx]
  have hZσ:Z σ=κ / x+ G σ:=by rw[hZ _ hσ1,hxc]
  have hev:Z =ᶠ[𝓝 (σ:ℂ)] fun s=>κ / (s- 1)+ G s:=by
    filter_upwards [(isOpen_lt continuous_const qb9).mem_nhds hσ1] with s hs
    exact hZ s hs
  have hdZ:deriv Z σ=-κ / (x:ℂ) ^ 2+ deriv G σ:=by
    have e1:HasDerivAt (fun s:ℂ=>s- 1) 1 (σ:ℂ):=(hasDerivAt_id (σ:ℂ)).sub_const 1
    have e2:HasDerivAt (fun s:ℂ=>(κ:ℂ) / (s- 1)) (-κ / (x:ℂ) ^ 2) (σ:ℂ):=by
      have h3:=(e1.fun_inv (by rw[hxc]; exact hxn)).const_mul (κ:ℂ)
      rw[hxc] at h3
      refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s=>?_)
      · ring
      · show (κ:ℂ) / (s- 1)=κ* (s- 1)⁻¹
        rw[div_eq_mul_inv]
    rw[hev.deriv_eq]
    exact (e2.add (hG.differentiableAt (hO.mem_nhds hσO)).hasDerivAt).deriv
  obtain ⟨D,hD⟩:∃ D:ℂ,D=κ+ G σ* x:=⟨_,rfl⟩
  have hGx:‖G σ* x‖≤ κ / 2:=by
    rw[norm_mul,hnx]
    nlinarith [mul_le_mul_of_nonneg_right b1 hx0.le]
  have hDn:κ / 2≤ ‖D‖:=by
    have h3:=norm_sub_norm_le (κ:ℂ) (-(G σ* x))
    rw[sub_neg_eq_add,← hD,norm_neg,Complex.norm_of_nonneg hκ.le] at h3
    linarith
  have hD0:D≠ 0:=norm_pos_iff.1 (by linarith)
  have hZD:Z σ=D / x:=by
    rw[hZσ,hD,add_div,mul_div_cancel_right₀ _ hxn]
  have key:-(deriv Z σ / Z σ)=((1 / x:ℝ):ℂ)+ -(deriv G σ* x+ G σ) / D:=by
    have e1:deriv Z σ=(deriv G σ* (x:ℂ) ^ 2- κ) / (x:ℂ) ^ 2:=by
      rw[hdZ,sub_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 hxn)]
      ring
    rw[e1,hZD,Complex.ofReal_div,qce,div_add_div _ _ hxn hD0,div_div_eq_mul_div,
      ← neg_div,div_eq_div_iff hD0 (mul_ne_zero hxn hD0),div_mul_eq_mul_div,← neg_div,
      div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hxn)]
    rw[hD]
    ring
  have hE:‖-(deriv G σ* x+ G σ) / D‖≤ 4* g / κ:=by
    have h3:‖deriv G σ* x+ G σ‖≤ 2* g:=by
      have h4:=norm_add_le (deriv G σ* x) (G σ)
      rw[norm_mul,hnx] at h4
      nlinarith [mul_le_mul b2 hx1 hx0.le hg0]
    rw[norm_div,norm_neg,div_le_div_iff₀ (by linarith) hκ]
    nlinarith [mul_le_mul_of_nonneg_right h3 hκ.le,mul_le_mul_of_nonneg_left hDn hg0]
  rw[key,Complex.add_re,qbx,← hx]
  linarith [Complex.re_le_norm (-(deriv G σ* x+ G σ) / D)]
end
end P2C2
end
section
theorem qD {P Q:Ideal (𝓞 F)} (hP:P.IsPrime) (hP0:P≠ ⊥) {k:ℕ} (hk:0 < k)
    (hQ:Q.IsPrime) (hQ0:Q≠ ⊥) {l:ℕ} (h:P ^ k=Q ^ l):P=Q:=by
  have h1:P ∣ Q ^ l:=by rw[← h]; exact dvd_pow_self P hk.ne'
  have h2:P ∣ Q:=(Ideal.prime_of_isPrime hP0 hP).dvd_of_dvd_pow h1
  exact ((hQ.isMaximal hQ0).eq_of_le hP.ne_top (Ideal.le_of_dvd h2)).symm
theorem qah {Q:Ideal (𝓞 F)} (hQ:Q.IsPrime) (hQ0:Q≠ ⊥) {k:ℕ} (hk:0 < k) :
    vm (Q ^ k)=Real.log (Ideal.absNorm Q:ℝ):=by
  have h:∃ (P:Ideal (𝓞 F)) (k':ℕ),P.IsPrime∧ P≠ ⊥∧ 0 < k'∧ Q ^ k=P ^ k' :=
    ⟨Q,k,hQ,hQ0,hk,rfl⟩
  unfold vm
  rw[dif_pos h]
  obtain ⟨k',h1,h2,h3,h4⟩:=h.choose_spec
  rw[qD h1 h2 h3 hQ hQ0 h4.symm]
theorem qai:vm (⊤:Ideal (𝓞 F))=0:=by
  unfold vm
  refine dif_neg ?_
  rintro ⟨P,k,hP,-,hk,h⟩
  have:(⊤:Ideal (𝓞 F))≤ P:=by rw[h]; exact Ideal.pow_le_self hk.ne'
  exact hP.ne_top (top_le_iff.1 this)
theorem qa1 (I:Ideal (𝓞 F)):I≠ ⊥ →
    HasSum (fun J:{I:Ideal (𝓞 F) // I≠ ⊥} =>
      if (J:Ideal (𝓞 F)) ∣ I then vm (J:Ideal (𝓞 F)) else 0)
      (Real.log (Ideal.absNorm I:ℝ)):=by
  refine UniqueFactorizationMonoid.induction_on_prime I ?_ ?_ ?_
  · intro h
    first
    | exact absurd Ideal.zero_eq_bot h
    | exact absurd (by simp) h
  · intro x hx _
    have hx1:x=⊤:=by
      first
      | exact Ideal.isUnit_iff.1 hx
      | exact (isUnit_iff_eq_one.1 hx).trans Ideal.one_eq_top
    subst hx1
    rw[Ideal.absNorm_top,Nat.cast_one,Real.log_one]
    have h0:(fun J:{I:Ideal (𝓞 F) // I≠ ⊥} =>
        if (J:Ideal (𝓞 F)) ∣ ⊤ then vm (J:Ideal (𝓞 F)) else 0)=fun _=>0:=by
      funext J
      split_ifs with hJ
      · have hJt:(J:Ideal (𝓞 F))=⊤:=top_le_iff.1 (Ideal.le_of_dvd hJ)
        rw[hJt]
        exact qai
      · rfl
    rw[h0]
    exact hasSum_zero
  · intro a p ha hp ih _
    have hp0:p≠ ⊥:=by simpa using hp.ne_zero
    have ha0:a≠ ⊥:=by simpa using ha
    have hpI:p.IsPrime:=Ideal.isPrime_of_prime hp
    obtain ⟨v,hv0,hv1⟩:∃ v,p ^ v ∣ a∧ ¬ p ^ (v+ 1) ∣ a:=by
      classical
      have hex:∃ k,¬ p ^ (k+ 1) ∣ a:=by
        refine ⟨Ideal.absNorm a,fun h=>?_⟩
        have h1:Ideal.absNorm p ^ (Ideal.absNorm a+ 1) ∣ Ideal.absNorm a:=by
          simpa [map_pow] using map_dvd Ideal.absNorm h
        have hNa:0 < Ideal.absNorm a :=
          Nat.pos_of_ne_zero fun h=>ha0 (qbu.1 h)
        have hn0:Ideal.absNorm p≠ 0:=fun h=>hp0 (qbu.1 h)
        have hn1:Ideal.absNorm p≠ 1:=fun h=>hpI.ne_top (qcf.1 h)
        have h2:2≤ Ideal.absNorm p:=by omega
        have h3:Ideal.absNorm a < 2 ^ (Ideal.absNorm a+ 1):=by
          have:Ideal.absNorm a < 2 ^ Ideal.absNorm a:=by
            first
            | exact Nat.lt_two_pow_self
            | exact Nat.lt_two_pow_self (n:=Ideal.absNorm a)
            | exact Nat.lt_two_pow (Ideal.absNorm a)
            | exact Nat.lt_two_pow_self (Ideal.absNorm a)
          exact this.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
        have h4:2 ^ (Ideal.absNorm a+ 1)≤ Ideal.absNorm p ^ (Ideal.absNorm a+ 1) :=
          Nat.pow_le_pow_left h2 _
        exact absurd (h3.trans_le (h4.trans (Nat.le_of_dvd hNa h1))) (lt_irrefl _)
      refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw[h0,pow_zero]
        exact one_dvd a
      · have hlt:Nat.find hex- 1 < Nat.find hex:=Nat.sub_lt hpos one_pos
        have hm:¬¬ p ^ (Nat.find hex- 1+ 1) ∣ a:=Nat.find_min hex hlt
        rw[not_not,Nat.sub_add_cancel hpos] at hm
        exact hm
    have hpv:p ^ (v+ 1) ∣ p* a:=by
      rw[pow_succ']
      exact mul_dvd_mul_left p hv0
    have hpow0:p ^ (v+ 1)≠ ⊥:=by simpa using pow_ne_zero (v+ 1) hp.ne_zero
    have key:∀ J:{I:Ideal (𝓞 F) // I≠ ⊥},
        (if (J:Ideal (𝓞 F)) ∣ p* a then vm (J:Ideal (𝓞 F)) else 0) =
          (if (J:Ideal (𝓞 F)) ∣ a then vm (J:Ideal (𝓞 F)) else 0) +
            (if (J:Ideal (𝓞 F))=p ^ (v+ 1) then Real.log (Ideal.absNorm p:ℝ) else 0):=by
      intro J
      by_cases h1:(J:Ideal (𝓞 F)) ∣ a
      · have h2:(J:Ideal (𝓞 F)) ∣ p* a:=dvd_mul_of_dvd_right h1 p
        have h3:(J:Ideal (𝓞 F))≠ p ^ (v+ 1):=fun e=>hv1 (e ▸ h1)
        rw[if_pos h2,if_pos h1,if_neg h3,add_zero]
      · by_cases h2:(J:Ideal (𝓞 F)) ∣ p* a
        · rw[if_pos h2,if_neg h1,zero_add]
          by_cases hJ:∃ (Q:Ideal (𝓞 F)) (k:ℕ),Q.IsPrime∧ Q≠ ⊥∧ 0 < k ∧
              (J:Ideal (𝓞 F))=Q ^ k
          · obtain ⟨Q,k,hQ,hQ0,hk,hJk⟩:=hJ
            rw[hJk] at h1 h2 ⊢
            have hQp:Q ∣ p:=by
              by_contra hn
              exact h1 ((Ideal.prime_of_isPrime hQ0 hQ).pow_dvd_of_dvd_mul_left k hn h2)
            have hQe:Q=p :=
              ((hpI.isMaximal hp0).eq_of_le hQ.ne_top (Ideal.le_of_dvd hQp)).symm
            rw[hQe] at h1 h2 ⊢
            obtain ⟨j,rfl⟩:∃ j,k=j+ 1:=⟨k- 1,by omega⟩
            have hj:p ^ j ∣ a:=by
              rw[pow_succ'] at h2
              exact (mul_dvd_mul_iff_left hp.ne_zero).1 h2
            have hjv:j=v:=by
              rcases lt_trichotomy j v with hlt | heq | hgt
              · exact absurd ((pow_dvd_pow p (by omega:j+ 1≤ v)).trans hv0) h1
              · exact heq
              · exact absurd ((pow_dvd_pow p (by omega:v+ 1≤ j)).trans hj) hv1
            rw[hjv,if_pos rfl]
            exact qah hpI hp0 (Nat.succ_pos v)
          · have hne:(J:Ideal (𝓞 F))≠ p ^ (v+ 1) :=
              fun e=>hJ ⟨p,v+ 1,hpI,hp0,Nat.succ_pos v,e⟩
            rw[if_neg hne]
            unfold vm
            exact dif_neg hJ
        · have h3:(J:Ideal (𝓞 F))≠ p ^ (v+ 1):=fun e=>h2 (e ▸ hpv)
          rw[if_neg h2,if_neg h1,if_neg h3,add_zero]
    set g:{I:Ideal (𝓞 F) // I≠ ⊥}→ ℝ:=fun J =>
      if (J:Ideal (𝓞 F))=p ^ (v+ 1) then Real.log (Ideal.absNorm p:ℝ) else 0 with hgdef
    have hg:HasSum g (Real.log (Ideal.absNorm p:ℝ)):=by
      have h:=hasSum_single (f:=g) (⟨p ^ (v+ 1),hpow0⟩:{I:Ideal (𝓞 F) // I≠ ⊥})
        (fun b hb=>if_neg (fun e=>hb (Subtype.ext e)))
      have hval:g ⟨p ^ (v+ 1),hpow0⟩=Real.log (Ideal.absNorm p:ℝ):=if_pos rfl
      rwa[hval] at h
    have hsum:=(ih ha0).add hg
    have hfun:(fun J:{I:Ideal (𝓞 F) // I≠ ⊥} =>
        if (J:Ideal (𝓞 F)) ∣ p* a then vm (J:Ideal (𝓞 F)) else 0) =
        fun J:{I:Ideal (𝓞 F) // I≠ ⊥} =>
          (if (J:Ideal (𝓞 F)) ∣ a then vm (J:Ideal (𝓞 F)) else 0)+ g J :=
      funext key
    have hNp:(Ideal.absNorm p:ℝ)≠ 0 :=
      Nat.cast_ne_zero.2 fun h=>hp0 (qbu.1 h)
    have hNa:(Ideal.absNorm a:ℝ)≠ 0 :=
      Nat.cast_ne_zero.2 fun h=>ha0 (qbu.1 h)
    rw[hfun,map_mul,Nat.cast_mul,Real.log_mul hNp hNa,
      add_comm (Real.log (Ideal.absNorm p:ℝ))]
    exact hsum
theorem qbg (I:{I:Ideal (𝓞 F) // I≠ ⊥}) :
    HasSum (fun J:{I:Ideal (𝓞 F) // I≠ ⊥} =>
      if (J:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then vm (J:Ideal (𝓞 F)) else 0)
      (Real.log (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)) :=
  qa1 I.1 I.2
end
section
abbrev NZI (F:Type) [Field F] [NumberField F]:={I:Ideal (𝓞 F) // I≠ ⊥}
noncomputable abbrev nrm (I:NZI F):ℝ:=(Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)
lemma qc (I:NZI F):1≤ nrm I:=by
  have h:Ideal.absNorm (I:Ideal (𝓞 F))≠ 0:=fun h=>I.2 (qbu.1 h)
  show (1:ℝ)≤ (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 h
lemma qr (hF:Module.finrank ℚ F=2) (I:NZI F):0 < ‖gen φ I‖:=by
  have h1:=qh φ hF I
  have h2:=qc I
  rcases (norm_nonneg (gen φ I)).lt_or_eq with h | h
  · exact h
  · rw[← h] at h1
    simp only[nrm] at h2
    nlinarith
lemma qR (m:ℤ) (I:Ideal (𝓞 F)) (h:gen φ I≠ 0):‖lam φ m I‖=1:=by
  rw[lam,norm_zpow,norm_div,qbq,qbp,abs_norm,
    div_self (norm_ne_zero_iff.2 h),one_zpow]
lemma qi (hF:Module.finrank ℚ F=2) (m:ℤ) (s:ℂ) (I:NZI F) :
    ‖qa φ m s I‖=nrm I ^ (-s.re):=by
  have hp:=qr φ hF I
  rw[qa,norm_mul,qR φ m _ (norm_pos_iff.1 hp),one_mul,
    qbz hp,nrm,qh φ hF I,← qb7,
    ← qcj (norm_nonneg _)]
  congr 1
  simp[Complex.mul_re]
lemma qf (I J:NZI F):(I:Ideal (𝓞 F))* J≠ ⊥:=fun h =>
  (Ideal.mul_eq_bot.1 h).elim I.2 J.2
lemma qao (I J:Ideal (𝓞 F)):∃ u:(𝓞 F)ˣ,
    Submodule.IsPrincipal.generator (I* J)* (u:𝓞 F) =
      Submodule.IsPrincipal.generator I* Submodule.IsPrincipal.generator J:=by
  have h:Ideal.span {Submodule.IsPrincipal.generator (I* J)} =
      Ideal.span {Submodule.IsPrincipal.generator I* Submodule.IsPrincipal.generator J}:=by
    rw[← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_generator,
      Ideal.span_singleton_generator,Ideal.span_singleton_generator]
  exact Ideal.span_singleton_eq_span_singleton.1 h
lemma qM (m:ℤ) {a b:ℂ} :
    (a* b / (‖a* b‖:ℂ)) ^ m=(a / (‖a‖:ℂ)) ^ m* (b / (‖b‖:ℂ)) ^ m:=by
  rw[← mul_zpow,norm_mul,qcg,mul_div_mul_comm]
lemma qS (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (s:ℂ) (I J:NZI F) :
    qa φ m s ⟨(I:Ideal (𝓞 F))* J,qf I J⟩=qa φ m s I* qa φ m s J:=by
  obtain ⟨u,hu⟩:=qao (I:Ideal (𝓞 F)) J
  have hu1:=qu φ hF u
  have hu0:φ (algebraMap (𝓞 F) F u)≠ 0:=fun h=>by
    rw[h,norm_zero] at hu1
    exact zero_ne_one hu1
  have hg:gen φ ((I:Ideal (𝓞 F))* J)* φ (algebraMap (𝓞 F) F u)=gen φ I* gen φ J:=by
    simp only[gen,← map_mul,hu]
  have hIJ:gen φ ((I:Ideal (𝓞 F))* J) =
      gen φ I* gen φ J* (φ (algebraMap (𝓞 F) F u))⁻¹:=by
    rw[← hg,mul_inv_cancel_right₀ hu0]
  have hv:‖(φ (algebraMap (𝓞 F) F u))⁻¹‖=1:=by rw[norm_inv,hu1,inv_one]
  have hvm:((φ (algebraMap (𝓞 F) F u))⁻¹) ^ m=1:=by rw[inv_zpow,hm u,inv_one]
  have hn:‖gen φ ((I:Ideal (𝓞 F))* J)‖=‖gen φ I‖* ‖gen φ J‖:=by
    rw[hIJ,norm_mul,norm_mul,hv,mul_one]
  have hl:lam φ m ((I:Ideal (𝓞 F))* J)=lam φ m I* lam φ m J:=by
    rw[lam,lam,lam,hIJ,qM m,qM m,hv,qce,div_one,hvm,mul_one]
  have hc:((‖gen φ ((I:Ideal (𝓞 F))* J)‖:ℝ):ℂ) ^ (-2* s) =
      (‖gen φ I‖:ℂ) ^ (-2* s)* (‖gen φ J‖:ℂ) ^ (-2* s):=by
    rw[hn,qcg,Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  show lam φ m ((I:Ideal (𝓞 F))* J)* ((‖gen φ ((I:Ideal (𝓞 F))* J)‖:ℝ):ℂ) ^ (-2* s)=_
  rw[hl,hc,qa,qa]
  ring
lemma qx (hF:Module.finrank ℚ F=2) (σ:ℝ) (hσ:1 < σ) :
    Summable (fun I:NZI F=>(1+ Real.log (nrm I))* nrm I ^ (-σ)):=by
  set ε:ℝ:=(σ- 1) / 2 with hε
  have hε0:0 < ε:=by rw[hε]; linarith
  have hs:=(qF hF (σ- ε) (by rw[hε]; linarith)).mul_left (1+ 1 / ε)
  refine qbt (fun I=>?_) (fun I=>?_) hs
  · have:=qbw (qc I)
    have:=qbs (show (0:ℝ)≤ nrm I by linarith [qc I]) (-σ)
    positivity
  · have hN:=qc I
    have hN0:0 < nrm I:=by linarith
    have h1:Real.log (nrm I ^ ε)≤ nrm I ^ ε- 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN0 ε)
    rw[Real.log_rpow hN0] at h1
    have h2:1≤ nrm I ^ ε:=Real.one_le_rpow hN hε0.le
    have h3:1+ Real.log (nrm I)≤ (1+ 1 / ε)* nrm I ^ ε:=by
      have h4:Real.log (nrm I)≤ nrm I ^ ε / ε:=by
        rw[le_div_iff₀ hε0]
        linarith
      have h5:nrm I ^ ε / ε=1 / ε* nrm I ^ ε:=by ring
      nlinarith
    have h6:nrm I ^ (-(σ- ε))=nrm I ^ ε* nrm I ^ (-σ):=by
      rw[← qci hN0]
      congr 1
      ring
    show (1+ Real.log (nrm I))* nrm I ^ (-σ)≤ (1+ 1 / ε)* nrm I ^ (-(σ- ε))
    rw[h6,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (qbs hN0.le _)
lemma qab (hF:Module.finrank ℚ F=2) (m:ℤ) (σ:ℝ) (w:ℂ) (hw:σ≤ w.re)
    (I:NZI F):‖qa φ m w I‖≤ nrm I ^ (-σ):=by
  rw[qi φ hF]
  exact qb4 (qc I) (by linarith)
lemma qB (hF:Module.finrank ℚ F=2) (m:ℤ) (a:NZI F→ ℂ)
    (ha:∀ I,‖a I‖≤ 1+ Real.log (nrm I)) (s:ℂ) (hs:1 < s.re) :
    DifferentiableAt ℂ (fun w=>∑' I,a I* qa φ m w I) s ∧
    HasSum (fun I=>-(Real.log (nrm I):ℂ)* (a I* qa φ m s I))
      (deriv (fun w=>∑' I,a I* qa φ m w I) s):=by
  set σ₀:ℝ:=(1+ s.re) / 2 with hσ₀
  set U:Set ℂ:={w | σ₀ < w.re} with hU
  have hUo:IsOpen U:=Complex.isOpen_re_gt σ₀
  have hsU:s∈ U:=by
    show σ₀ < s.re
    rw[hσ₀]
    linarith
  have hu:=qx hF σ₀ (by rw[hσ₀]; linarith)
  have hder:∀ (I:NZI F) (z:ℂ),HasDerivAt (fun w=>a I* qa φ m w I)
      (a I* (lam φ m I* ((‖gen φ I‖:ℂ) ^ (-2* z)* Complex.log (‖gen φ I‖:ℂ)* (-2))))
      z:=by
    intro I z
    have hr:((‖gen φ I‖:ℝ):ℂ)≠ 0:=qbr.2 (qr φ hF I).ne'
    have h1:HasDerivAt (fun w:ℂ=>-2* w) (-2* 1) z:=(hasDerivAt_id' z).const_mul (-2)
    have h2:=(h1.const_cpow (c:=((‖gen φ I‖:ℝ):ℂ)) (Or.inl hr)).const_mul (lam φ m I)
    have h3:=h2.const_mul (a I)
    simp only[mul_one] at h3
    exact h3
  have hF_le:∀ (I:NZI F),∀ w∈ U,‖a I* qa φ m w I‖ ≤
      (1+ Real.log (nrm I))* nrm I ^ (-σ₀):=by
    intro I w hw
    rw[norm_mul]
    exact mul_le_mul (ha I) (qab φ hF m σ₀ w (le_of_lt (show σ₀ < w.re from hw)) I)
      (norm_nonneg _) (by have:=qbw (qc I); linarith)
  have hdiff:∀ (I:NZI F),DifferentiableOn ℂ (fun w=>a I* qa φ m w I) U :=
    fun I w _=>(hder I w).differentiableAt.differentiableWithinAt
  refine ⟨(differentiableOn_tsum_of_summable_norm hu hdiff hUo hF_le).differentiableAt
    (hUo.mem_nhds hsU),?_⟩
  have h:=hasSum_deriv_of_summable_norm hu hdiff hUo hF_le hsU
  refine (h).congr_fun fun I=>?_
  rw[(hder I s).deriv,qa,← Complex.ofReal_log (norm_nonneg _),nrm,qh φ hF I,
    Real.log_pow]
  push_cast
  ring
lemma qe (I:Ideal (𝓞 F)):0≤ vm I:=by
  unfold vm
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl
lemma qs (I:NZI F):vm (I:Ideal (𝓞 F))≤ Real.log (nrm I):=by
  have h:=qbg I
  have h2:(if (I:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then vm (I:Ideal (𝓞 F)) else 0) ≤
      Real.log (nrm I) :=
    le_hasSum h I (fun J _=>by split_ifs <;> simp[qe])
  rwa[if_pos (dvd_refl _)] at h2
lemma qap (I:NZI F):‖(vm (I:Ideal (𝓞 F)):ℂ)‖≤ 1+ Real.log (nrm I):=by
  rw[qbq,qbp,abs_of_nonneg (qe _)]
  linarith [qs I]
lemma qt (hF:Module.finrank ℚ F=2) (m:ℤ) (s:ℂ) (hs:1 < s.re) :
    Summable (fun I:NZI F=>‖(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I‖):=by
  refine qbt (fun _=>norm_nonneg _) (fun I=>?_) (qx hF s.re hs)
  rw[norm_mul,qi φ hF]
  exact mul_le_mul_of_nonneg_right (qap I) (qbs (by linarith [qc I]) _)
lemma qac (v c:NZI F→ ℂ) (S:ℂ)
    (hP:HasSum (fun p:NZI F× NZI F =>
      v p.1* c ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩) S) :
    HasSum (fun p:NZI F× NZI F =>
      if (p.2:Ideal (𝓞 F)) ∣ (p.1:Ideal (𝓞 F)) then v p.2* c p.1 else 0) S:=by
  let g:NZI F× NZI F→ NZI F× NZI F :=
    fun p=>(⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩,p.1)
  have hginj:Function.Injective g:=by
    intro p q h
    have h1:(p.1:Ideal (𝓞 F))* p.2=(q.1:Ideal (𝓞 F))* q.2 :=
      congrArg (fun x:NZI F× NZI F=>(x.1:Ideal (𝓞 F))) h
    have h2:p.1=q.1:=congrArg Prod.snd h
    rw[← h2] at h1
    have h0:(p.1:Ideal (𝓞 F))≠ 0:=by simpa using p.1.2
    have h3:(p.2:Ideal (𝓞 F))=q.2:=mul_left_cancel₀ h0 h1
    exact Prod.ext h2 (Subtype.ext h3)
  have hGz:∀ x ∉ Set.range g,(fun p:NZI F× NZI F =>
      if (p.2:Ideal (𝓞 F)) ∣ (p.1:Ideal (𝓞 F)) then v p.2* c p.1 else 0) x=0:=by
    rintro ⟨I,J⟩ hx
    show (if (J:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then v J* c I else 0)=0
    split_ifs with h
    · exfalso
      obtain ⟨K,hK⟩:=h
      have hK0:K≠ ⊥:=fun h0=>I.2 (by rw[hK,h0,Ideal.mul_bot])
      exact hx ⟨(J,⟨K,hK0⟩),Prod.ext (Subtype.ext hK.symm) rfl⟩
    · rfl
  refine (hginj.hasSum_iff hGz).1 (hP.congr_fun fun p=>?_)
  show (if (p.1:Ideal (𝓞 F)) ∣ (p.1:Ideal (𝓞 F))* p.2 then
    v p.1* c ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩ else 0)=_
  rw[if_pos (dvd_mul_right _ _)]
lemma qbh (m:ℤ) (s:ℂ) (I:NZI F) :
    HasSum (fun J:NZI F=>if (J:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then
      (vm (J:Ideal (𝓞 F)):ℂ)* qa φ m s I else 0) ((Real.log (nrm I):ℂ)* qa φ m s I):=by
  have h2:HasSum (fun J:NZI F=>((if (J:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then
      vm (J:Ideal (𝓞 F)) else 0:ℝ):ℂ)* qa φ m s I)
      ((Real.log (nrm I):ℂ)* qa φ m s I) :=
    ((qbg I).mapL Complex.ofRealCLM).mul_right (qa φ m s I)
  refine h2.congr_fun fun J=>?_
  split_ifs <;> simp
lemma qaq (v c w:NZI F→ ℂ) (S:ℂ)
    (hP:HasSum (fun p:NZI F× NZI F =>
      v p.1* c ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩) S)
    (hf:∀ I:NZI F,HasSum (fun J:NZI F =>
      if (J:Ideal (𝓞 F)) ∣ (I:Ideal (𝓞 F)) then v J* c I else 0) (w I)) :
    HasSum w S :=
  (qac v c S hP).prod_fiberwise hf
lemma qbi {ι:Type} (a b:ι→ ℂ) (d:ι× ι→ ℂ) (T:ℂ) (ha:Summable fun i=>‖a i‖)
    (hb:Summable fun i=>‖b i‖) (hT:HasSum b T) (hd:∀ p,d p=a p.1* b p.2) :
    HasSum d ((∑' i,a i)* T) :=
  ((qcl ha).hasSum.mul hT (summable_mul_of_summable_norm ha hb)).congr_fun hd
lemma qa2 (hF:Module.finrank ℚ F=2) (m:ℤ) (s:ℂ) (hs:1 < s.re) :
    Summable (fun I:NZI F=>‖qa φ m s I‖) :=
  (summable_congr fun I=>qi φ hF m s I).2 (qF hF s.re hs)
lemma qbm (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (s:ℂ) (p:NZI F× NZI F) :
    (vm (p.1:Ideal (𝓞 F)):ℂ)* qa φ m s ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩ =
      (vm (p.1:Ideal (𝓞 F)):ℂ)* qa φ m s p.1* qa φ m s p.2 :=
  (congrArg ((vm (p.1:Ideal (𝓞 F)):ℂ)* ·) (qS φ hF m hm s p.1 p.2)).trans
    (mul_assoc _ _ _).symm
lemma qa3 (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (s:ℂ) (hs:1 < s.re)
    (Ls:ℂ) (hL:HasSum (qa φ m s) Ls) :
    HasSum (fun p:NZI F× NZI F=>(vm (p.1:Ideal (𝓞 F)):ℂ) *
      qa φ m s ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩)
      ((∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I)* Ls) :=
  qbi (fun I:NZI F=>(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I) (qa φ m s)
    (fun p:NZI F× NZI F=>(vm (p.1:Ideal (𝓞 F)):ℂ) *
      qa φ m s ⟨(p.1:Ideal (𝓞 F))* p.2,qf p.1 p.2⟩) Ls
    (qt φ hF m s hs) (qa2 φ hF m s hs) hL (qbm φ hF m hm s)
lemma qW (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (s:ℂ) (hs:1 < s.re)
    (Ls:ℂ) (hL:HasSum (qa φ m s) Ls) :
    HasSum (fun I:NZI F=>(Real.log (nrm I):ℂ)* qa φ m s I)
      ((∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I)* Ls) :=
  qaq (fun J=>(vm (J:Ideal (𝓞 F)):ℂ)) (qa φ m s)
    (fun I=>(Real.log (nrm I):ℂ)* qa φ m s I) _ (qa3 φ hF m hm s hs Ls hL)
    (qbh φ m s)
noncomputable def lq (m:ℤ) (w:ℂ):ℂ :=
  ∑' I:NZI F,((vm (I:Ideal (𝓞 F)) / Real.log (nrm I):ℝ):ℂ)* qa φ m w I
lemma qG (I:NZI F) :
    ‖(((vm (I:Ideal (𝓞 F)) / Real.log (nrm I):ℝ)):ℂ)‖≤ 1:=by
  rw[qbq,qbp]
  rcases (qbw (qc I)).lt_or_eq with h | h
  · rw[abs_of_nonneg (div_nonneg (qe _) h.le),div_le_one h]
    exact qs I
  · rw[← h,div_zero,abs_zero]
    exact zero_le_one
lemma qar (I:NZI F) :
    ‖(((vm (I:Ideal (𝓞 F)) / Real.log (nrm I):ℝ)):ℂ)‖≤ 1+ Real.log (nrm I):=by
  have:=qbw (qc I)
  linarith [qG I]
lemma qaj (I:NZI F) :
    (Real.log (nrm I):ℂ)* (((vm (I:Ideal (𝓞 F)) / Real.log (nrm I):ℝ)):ℂ) =
      (vm (I:Ideal (𝓞 F)):ℂ):=by
  rcases (qbw (qc I)).lt_or_eq with h | h
  · rw[← qcg]
    congr 1
    field_simp
  · have h3:=qs I
    rw[← h] at h3
    have h2:vm (I:Ideal (𝓞 F))=0:=le_antisymm h3 (qe _)
    rw[h2,← h]
    simp
lemma qN (hF:Module.finrank ℚ F=2) (m:ℤ) (a:NZI F→ ℂ) (ha:∀ I,‖a I‖≤ 1)
    (w:ℂ) (I:NZI F):‖a I* qa φ m w I‖≤ nrm I ^ (-w.re):=by
  rw[norm_mul,qi φ hF]
  exact mul_le_of_le_one_left (qbs (by linarith [qc I]) _) (ha I)
lemma qak (hF:Module.finrank ℚ F=2) (m:ℤ) (w:ℂ) (hw:1 < w.re) :
    ‖lq φ m w‖≤ ∑' I:NZI F,nrm I ^ (-w.re):=by
  have hs:Summable (fun I:NZI F=>nrm I ^ (-w.re)):=qF hF _ hw
  have hb:=qN φ hF m _ qG w
  have hn:=qbt (fun _=>norm_nonneg _) hb hs
  unfold lq
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hb hn hs)
lemma qa4 (σ:ℝ) (hσ:2≤ σ) (I:NZI F) :
    (if nrm I=1 then 0 else nrm I ^ (-σ))≤ (1 / 2) ^ (σ- 2)* nrm I ^ (-(2:ℝ)):=by
  split_ifs with h
  · have:=qbs (show (0:ℝ)≤ nrm I by linarith [qc I]) (-(2:ℝ))
    positivity
  · have hN:2≤ nrm I:=by
      have h1:Ideal.absNorm (I:Ideal (𝓞 F))≠ 1:=fun h1=>h (by simp[nrm,h1])
      have h2:Ideal.absNorm (I:Ideal (𝓞 F))≠ 0 :=
        fun h0=>I.2 (qbu.1 h0)
      have h3:2≤ Ideal.absNorm (I:Ideal (𝓞 F)):=by omega
      show (2:ℝ)≤ (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)
      exact_mod_cast h3
    have hN0:0 < nrm I:=by linarith
    have h4:nrm I ^ (-σ)=nrm I ^ (-(σ- 2))* nrm I ^ (-(2:ℝ)):=by
      rw[← qci hN0]
      congr 1
      ring
    rw[h4]
    refine mul_le_mul_of_nonneg_right ?_ (qbs hN0.le _)
    calc nrm I ^ (-(σ- 2))=(nrm I)⁻¹ ^ (σ- 2):=by
          rw[Real.rpow_neg hN0.le,Real.inv_rpow hN0.le]
      _≤ (1 / 2) ^ (σ- 2):=Real.rpow_le_rpow (inv_nonneg.2 hN0.le)
          (by rw[one_div]; exact inv_anti₀ (by norm_num) hN) (by linarith)
lemma qbj (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (w:ℂ) (I:NZI F) (h:nrm I=1) :
    qa φ m w I=1:=by
  have h':((Ideal.absNorm (I:Ideal (𝓞 F)):ℕ):ℝ)=1:=h
  have hI:(I:Ideal (𝓞 F))=⊤:=qcf.1 (by exact_mod_cast h')
  have hg1:‖gen φ I‖=1:=by
    have h1:=qh φ hF I
    have h2:‖gen φ I‖ ^ 2=1:=by rw[← h1]; exact h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hu:IsUnit (Submodule.IsPrincipal.generator (I:Ideal (𝓞 F))):=by
    rw[← Ideal.span_singleton_eq_top,Ideal.span_singleton_generator]
    exact hI
  obtain ⟨u,hu⟩:=hu
  rw[qa,lam,hg1,qce,div_one,Complex.one_cpow,mul_one,gen,← hu]
  exact hm u
lemma qA (hF:Module.finrank ℚ F=2) (m:ℤ)
    (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1) (a:NZI F→ ℂ)
    (ha:∀ I,‖a I‖≤ 1) (c:ℂ) (hc:∀ I,nrm I=1→ a I=c) (σ:ℝ) (hσ:2≤ σ) :
    ‖(∑' I:NZI F,a I* qa φ m σ I)- c‖ ≤
      (1 / 2) ^ (σ- 2)* ∑' I:NZI F,nrm I ^ (-(2:ℝ)):=by
  have hs2:Summable (fun I:NZI F=>nrm I ^ (-(2:ℝ))):=qF hF 2 (by norm_num)
  have hsσ:Summable (fun I:NZI F=>nrm I ^ (-σ)):=qF hF σ (by linarith)
  have hsum:Summable (fun I:NZI F=>a I* qa φ m σ I) :=
    qcl (qbt (fun _=>norm_nonneg _)
      (fun I=>by simpa using qN φ hF m a ha σ I) hsσ)
  have htop:(⊤:Ideal (𝓞 F))≠ ⊥:=top_ne_bot
  set T:NZI F:=⟨⊤,htop⟩ with hT
  have hTn:nrm T=1:=by simp[nrm,hT]
  have hsplit:(∑' I:NZI F,a I* qa φ m σ I)- c =
      ∑' I:NZI F,(a I* qa φ m σ I- if I=T then c else 0):=by
    rw[Summable.tsum_sub hsum (summable_of_ne_finset_zero (s:={T})
      (fun b hb=>if_neg (by simpa using hb))),tsum_ite_eq]
  rw[hsplit]
  have hb:∀ I:NZI F,‖a I* qa φ m σ I- if I=T then c else 0‖ ≤
      (if nrm I=1 then 0 else nrm I ^ (-σ)):=by
    intro I
    by_cases hI:I=T
    · subst hI
      rw[if_pos rfl,if_pos hTn,hc _ hTn,qbj φ hF m hm _ _ hTn,mul_one,sub_self,norm_zero]
    · have hn1:nrm I≠ 1:=fun h1=>hI (Subtype.ext (qcf.1
        (by exact_mod_cast (show ((Ideal.absNorm (I:Ideal (𝓞 F)):ℕ):ℝ)=1 from h1))))
      rw[if_neg hI,if_neg hn1,sub_zero]
      simpa using qN φ hF m a ha σ I
  have hb2:Summable (fun I:NZI F=>if nrm I=1 then 0 else nrm I ^ (-σ)) :=
    qbt (fun I=>by
      split_ifs
      · exact le_rfl
      · exact qbs (by linarith [qc I]) _) (fun I=>by
      split_ifs
      · exact qbs (by linarith [qc I]) _
      · exact le_rfl) hsσ
  have hn:=qbt (fun _=>norm_nonneg _) hb hb2
  refine (norm_tsum_le_tsum_norm hn).trans ((Summable.tsum_le_tsum hb hn hb2).trans ?_)
  exact (Summable.tsum_le_tsum (qa4 σ hσ) hb2 (hs2.mul_left _)).trans_eq tsum_mul_left
theorem ql (hF:Module.finrank ℚ F=2) (m:ℤ) (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1)
    (L:ℂ→ ℂ) (hL:DifferentiableOn ℂ L {s | 1 / 2 < s.re})
    (hs:∀ s:ℂ,1 < s.re→ HasSum (qa φ m s) (L s)) (s:ℂ) (h1:1 < s.re) :
    L s≠ 0∧ HasSum (fun I:{I:Ideal (𝓞 F) // I≠ ⊥}=>-(vm (I:Ideal (𝓞 F)):ℂ) *
      qa φ m s I) (deriv L s / L s) ∧
      Real.exp (-∑' I:{I:Ideal (𝓞 F) // I≠ ⊥},(Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-s.re)) ≤
        ‖L s‖:=by
  set U:Set ℂ:={w | 1 < w.re} with hU
  have hUo:IsOpen U:=Complex.isOpen_re_gt 1
  have hLeq:∀ z∈ U,L =ᶠ[𝓝 z] (fun w=>∑' I:NZI F,(1:ℂ)* qa φ m w I):=by
    intro z hz
    filter_upwards [hUo.mem_nhds hz] with w hw
    simp only[one_mul]
    exact (hs w hw).tsum_eq.symm
  have hD:∀ z∈ U,deriv L z =
      -((∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m z I)* L z):=by
    intro z hz
    have h2:=(qB φ hF m (fun _=>1) (fun I=>by
      simp only[norm_one]; linarith [qbw (qc I)]) z hz).2
    beta_reduce at h2
    rw[← (hLeq z hz).deriv_eq] at h2
    have h3:=(qW φ hF m hm z hz (L z) (hs z hz)).neg
    have h4:HasSum (fun I:NZI F=>-(Real.log (nrm I):ℂ)* ((1:ℂ)* qa φ m z I))
        (-((∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m z I)* L z)):=by
      refine (h3).congr_fun fun I=>?_
      ring
    exact h2.unique h4
  have hQ:∀ z∈ U,DifferentiableAt ℂ (lq φ m) z ∧
      deriv (lq φ m) z=-(∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m z I):=by
    intro z hz
    obtain ⟨hd,h2⟩:=qB φ hF m _ qar z hz
    refine ⟨hd,h2.unique ?_⟩
    refine ((qcl (qt φ hF m z hz)).hasSum.neg).congr_fun fun I=>?_
    rw[← mul_assoc,neg_mul,neg_mul,qaj]
  set H:ℂ→ ℂ:=fun w=>L w* Complex.exp (-lq φ m w) with hH
  have hHd:∀ z∈ U,HasDerivAt H 0 z:=by
    intro z hz
    have hz':(1:ℝ) < z.re:=hz
    have hLz:DifferentiableAt ℂ L z :=
      hL.differentiableAt ((Complex.isOpen_re_gt (1 / 2)).mem_nhds (by
        show (1 / 2:ℝ) < z.re
        linarith))
    obtain ⟨hQd,hQd'⟩:=hQ z hz
    have h2:=hLz.hasDerivAt.mul (hQd.hasDerivAt.neg.cexp)
    refine h2.congr_deriv ?_
    rw[hD z hz,hQd']
    ring
  have hpre:IsPreconnected U:=(convex_halfSpace_re_gt 1).isPreconnected
  have hdiff:DifferentiableOn ℂ H U :=
    fun w hw=>(hHd w hw).differentiableAt.differentiableWithinAt
  have hzero:Set.EqOn (deriv H) 0 U:=fun w hw=>(hHd w hw).deriv
  have h2U:(2:ℂ)∈ U:=by show (1:ℝ) < (2:ℂ).re; norm_num
  have hconst:∀ z∈ U,H z=H 2:=by
    intro z hz
    first
    | exact hUo.is_const_of_deriv_eq_zero hpre hdiff hzero hz h2U
    | exact hUo.is_const_of_deriv_eq_zero hpre hdiff hzero z hz 2 h2U
  have hH1:1≤ ‖H 2‖:=by
    set Z2:ℝ:=∑' I:NZI F,nrm I ^ (-(2:ℝ)) with hZ2
    have hZ0:0≤ Z2:=tsum_nonneg (fun I=>qbs (by linarith [qc I]) _)
    refine le_of_forall_pos_lt_add (fun ε hε=>?_)
    set ε':ℝ:=min ε 1 with hε'
    have hε'0:0 < ε':=lt_min hε one_pos
    obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (show 0 < ε' / (4* (Z2+ 1)) by positivity)
      (show (1 / 2:ℝ) < 1 by norm_num)
    set σ:ℝ:=n+ 2 with hσ
    have hσ2:2≤ σ:=by rw[hσ]; linarith [(qcm n:(0:ℝ)≤ n)]
    have hpow:(1 / 2:ℝ) ^ (σ- 2)=(1 / 2) ^ n:=by
      rw[hσ,add_sub_cancel_right,qb7]
    set δ:ℝ:=(1 / 2) ^ (σ- 2)* Z2 with hδ
    have hδ0:0≤ δ:=by rw[hδ]; positivity
    have hδε:δ≤ ε' / 4:=by
      rw[hδ,hpow]
      have h5:(1 / 2:ℝ) ^ n* Z2≤ (1 / 2) ^ n* (Z2+ 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h6:(1 / 2:ℝ) ^ n* (Z2+ 1)≤ ε' / (4* (Z2+ 1))* (Z2+ 1) :=
        mul_le_mul_of_nonneg_right hn.le (by linarith)
      have h7:ε' / (4* (Z2+ 1))* (Z2+ 1)=ε' / 4:=by field_simp
      linarith
    have hε'1:ε'≤ 1:=min_le_right _ _
    have hε'ε:ε'≤ ε:=min_le_left _ _
    have hσU:(σ:ℂ)∈ U:=by
      show (1:ℝ) < (σ:ℂ).re
      rw[qbx]
      linarith
    have hL1:‖L σ- 1‖≤ δ:=by
      have h8:=qA φ hF m hm (fun _=>1) (fun _=>by simp) 1 (fun _ _=>rfl) σ hσ2
      simp only[one_mul] at h8
      rwa[(hs σ hσU).tsum_eq] at h8
    have hQ1:‖lq φ m σ‖≤ δ:=by
      have h8:=qA φ hF m hm _ qG 0 (fun I h=>by simp[h]) σ hσ2
      rwa[sub_zero] at h8
    have h9:(1- δ)* Real.exp (-δ)≤ ‖H σ‖:=by
      show (1- δ)* Real.exp (-δ)≤ ‖L σ* Complex.exp (-lq φ m σ)‖
      rw[norm_mul,Complex.norm_exp]
      have h10:1- δ≤ ‖L σ‖:=by
        have:=norm_sub_norm_le (1:ℂ) (L σ)
        rw[norm_one,norm_sub_rev] at this
        linarith
      have h11:-δ≤ (-lq φ m σ).re:=by
        have h12:=abs_le.1 ((qb5 (lq φ m σ)).trans hQ1)
        rw[Complex.neg_re]
        linarith [h12.2]
      exact mul_le_mul h10 (Real.exp_le_exp.2 h11) (Real.exp_nonneg _) (norm_nonneg _)
    have h12:1- 2* δ≤ (1- δ)* Real.exp (-δ):=by
      have h13:=Real.add_one_le_exp (-δ)
      have h14:0≤ 1- δ:=by linarith
      nlinarith [mul_nonneg h14 (show 0≤ Real.exp (-δ)- (-δ+ 1) by linarith)]
    rw[← hconst σ hσU]
    linarith
  have hHs:=hconst s h1
  have hL0:L s≠ 0:=by
    intro h0
    have h5:H s=0:=by
      show L s* Complex.exp (-lq φ m s)=0
      rw[h0,zero_mul]
    rw[h5] at hHs
    rw[← hHs,norm_zero] at hH1
    linarith
  refine ⟨hL0,?_,?_⟩
  · rw[hD s h1,neg_mul_eq_neg_mul,mul_div_cancel_right₀ _ hL0]
    refine ((qcl (qt φ hF m s h1)).hasSum.neg).congr_fun fun I=>?_
    ring
  · have hLs:L s=H s* Complex.exp (lq φ m s):=by
      show L s=L s* Complex.exp (-lq φ m s)* Complex.exp (lq φ m s)
      rw[mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    rw[hLs,norm_mul,Complex.norm_exp,hHs]
    have hq:=qak φ hF m s h1
    have h14:-(∑' I:NZI F,nrm I ^ (-s.re))≤ (lq φ m s).re:=by
      have h15:=abs_le.1 ((qb5 (lq φ m s)).trans hq)
      linarith [h15.1]
    calc Real.exp (-∑' I:NZI F,nrm I ^ (-s.re))≤ Real.exp (lq φ m s).re :=
          Real.exp_le_exp.2 h14
      _≤ ‖H 2‖* Real.exp (lq φ m s).re:=le_mul_of_one_le_left (Real.exp_nonneg _) hH1
lemma qbk (hF:Module.finrank ℚ F=2) (m:ℤ) (σ γ:ℝ) (I:NZI F) :
    qa φ (2* m) (σ+ 2* γ* Complex.I) I =
      (qa φ m (σ+ γ* Complex.I) I) ^ 2* ((nrm I ^ σ:ℝ):ℂ):=by
  have hp:=qr φ hF I
  have hr:((‖gen φ I‖:ℝ):ℂ)≠ 0:=qbr.2 hp.ne'
  have hN:((nrm I ^ σ:ℝ):ℂ)=((‖gen φ I‖:ℝ):ℂ) ^ (((2* σ:ℝ)):ℂ):=by
    rw[show nrm I=‖gen φ I‖ ^ 2 from qh φ hF I,← qb7,
      ← qcj (norm_nonneg _),Complex.ofReal_cpow (norm_nonneg _)]
    simp only[Nat.cast_ofNat]
  have e1:((‖gen φ I‖:ℝ):ℂ) ^ (-2* ((σ:ℂ)+ 2* γ* Complex.I)) =
      ((‖gen φ I‖:ℝ):ℂ) ^ (-2* ((σ:ℂ)+ γ* Complex.I)) *
        ((‖gen φ I‖:ℝ):ℂ) ^ (-2* ((σ:ℂ)+ γ* Complex.I)) *
        ((‖gen φ I‖:ℝ):ℂ) ^ (((2* σ:ℝ)):ℂ):=by
    rw[← qck _ _ hr,← qck _ _ hr]
    congr 1
    push_cast
    ring
  rw[hN,qa,qa,lam,lam,e1,mul_comm (2:ℤ) m,zpow_mul,zpow_ofNat]
  ring
theorem qbo (hF:Module.finrank ℚ F=2) (m:ℤ) (hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ m=1)
    (L L₂:ℂ→ ℂ) (hL:DifferentiableOn ℂ L {s | 1 / 2 < s.re})
    (hLs:∀ s:ℂ,1 < s.re→ HasSum (qa φ m s) (L s))
    (hL₂:DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re})
    (hL₂s:∀ s:ℂ,1 < s.re→ HasSum (qa φ (2* m) s) (L₂ s)) (σ γ:ℝ) (hσ:1 < σ) :
    0≤ 3* (∑' I:{I:Ideal (𝓞 F) // I≠ ⊥},
        vm (I:Ideal (𝓞 F))* (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-σ)) +
      4* (-(deriv L (σ+ γ* Complex.I) / L (σ+ γ* Complex.I))).re +
      (-(deriv L₂ (σ+ 2* γ* Complex.I) / L₂ (σ+ 2* γ* Complex.I))).re:=by
  have hm2:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ (2* m)=1:=fun u=>by
    rw[mul_comm,zpow_mul,hm u,one_zpow]
  have hs1:1 < ((σ:ℂ)+ γ* Complex.I).re:=by simpa using hσ
  have hs2:1 < ((σ:ℂ)+ 2* γ* Complex.I).re:=by simpa using hσ
  have hA:=Complex.hasSum_re ((ql φ hF m hm L hL hLs _ hs1).2.1.neg)
  have hB:=Complex.hasSum_re ((ql φ hF (2* m) hm2 L₂ hL₂ hL₂s _ hs2).2.1.neg)
  have hC:HasSum (fun I:NZI F=>vm (I:Ideal (𝓞 F))* nrm I ^ (-σ))
      (∑' I:NZI F,vm (I:Ideal (𝓞 F))* nrm I ^ (-σ)):=by
    refine (qbt (fun I=>mul_nonneg (qe _)
      (qbs (by linarith [qc I]) _)) (fun I=>?_) (qx hF σ hσ)).hasSum
    exact mul_le_mul_of_nonneg_right (by linarith [qs I,qbw (qc I)])
      (qbs (by linarith [qc I]) _)
  have hT:=((hC.mul_left 3).add (hA.mul_left 4)).add hB
  refine HasSum.nonneg (fun I=>?_) hT
  simp only[neg_mul,neg_neg,Complex.re_ofReal_mul]
  have hv:=qe (I:Ideal (𝓞 F))
  have hN0:0 < nrm I:=by linarith [qc I]
  rw[qbk φ hF m σ γ I]
  set w:=qa φ m ((σ:ℂ)+ γ* Complex.I) I with hw
  have hρ:‖w‖=nrm I ^ (-σ):=by rw[hw,qi φ hF]; simp
  have hk:nrm I ^ σ* nrm I ^ (-σ)=1:=by
    rw[← qci hN0,add_neg_cancel,Real.rpow_zero]
  have hre:(w ^ 2* ((nrm I ^ σ:ℝ):ℂ)).re=(w.re ^ 2- w.im ^ 2)* nrm I ^ σ:=by
    rw[mul_comm,Complex.re_ofReal_mul,sq,Complex.mul_re]
    ring
  rw[hre]
  have hsq:w.re ^ 2+ w.im ^ 2=(nrm I ^ (-σ)) ^ 2:=by
    rw[← hρ,Complex.sq_norm,Complex.normSq_apply]
    ring
  set ρ:=nrm I ^ (-σ) with hρdef
  set P:=nrm I ^ σ with hPdef
  have hP0:0 < P:=Real.rpow_pos_of_pos hN0 σ
  have key:3* ρ+ 4* w.re+ (w.re ^ 2- w.im ^ 2)* P=2* P* (ρ+ w.re) ^ 2:=by
    have e3:w.im ^ 2=ρ ^ 2- w.re ^ 2:=by linarith
    rw[e3]
    have e4:3* ρ+ 4* w.re=(3* ρ+ 4* w.re)* (P* ρ):=by rw[hk,mul_one]
    rw[e4]
    ring
  have h5:0≤ vm (I:Ideal (𝓞 F))* (3* ρ+ 4* w.re+ (w.re ^ 2- w.im ^ 2)* P):=by
    rw[key]
    positivity
  have e5:3* (vm (I:Ideal (𝓞 F))* ρ)+ 4* (vm (I:Ideal (𝓞 F))* w.re) +
      vm (I:Ideal (𝓞 F))* ((w.re ^ 2- w.im ^ 2)* P) =
      vm (I:Ideal (𝓞 F))* (3* ρ+ 4* w.re+ (w.re ^ 2- w.im ^ 2)* P):=by ring
  first
  | (rw[e5]; exact h5)
  | nlinarith [h5]
end
section
lemma qX (hF:Module.finrank ℚ F=2) (σ:ℝ) (I:NZI F) :
    qa φ 0 (σ:ℂ) I=((nrm I ^ (-σ):ℝ):ℂ):=by
  have e:(-2* (σ:ℂ))=((-2* σ:ℝ):ℂ):=by
    push_cast
    ring
  rw[qa,lam,zpow_zero,one_mul,e,← Complex.ofReal_cpow (norm_nonneg _),nrm,
    qh φ hF I,← qb7,← qcj (norm_nonneg _)]
  congr 2
  push_cast
  ring
lemma qa5 (hF:Module.finrank ℚ F=2) {κ:ℝ} (hκ:0 < κ) {G:ℂ→ ℂ}
    (hG:DifferentiableOn ℂ G {s | 1 / 2 < s.re})
    (hZ:∀ s:ℂ,1 < s.re→ HasSum (qa φ 0 s) (κ / (s- 1)+ G s)) :
    ∃ A ε:ℝ,0 < ε∧ ∀ σ:ℝ,1 < σ→ σ≤ 1+ ε →
      (∑' I:NZI F,vm (I:Ideal (𝓞 F))* nrm I ^ (-σ))≤ 1 / (σ- 1)+ A:=by
  obtain ⟨A,ε,hε,h⟩:=qa0 hκ hG
  refine ⟨A,ε,hε,fun σ h1 h2=>?_⟩
  have hs:1 < ((σ:ℂ)).re:=by rwa[qbx]
  have hm:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ (0:ℤ)=1:=fun _=>zpow_zero _
  obtain ⟨Z,hZd⟩:∃ Z:ℂ→ ℂ,Z=fun w=>∑' I:NZI F,(1:ℂ)* qa φ 0 w I:=⟨_,rfl⟩
  have hZe:∀ s:ℂ,1 < s.re→ Z s=κ / (s- 1)+ G s:=fun s h3=>by
    rw[hZd]
    simp only[one_mul]
    exact (hZ s h3).tsum_eq
  have hsum:HasSum (qa φ 0 (σ:ℂ)) (Z σ):=by
    rw[hZe _ hs]
    exact hZ _ hs
  have hd:=(qB φ hF 0 (fun _=>1) (fun I=>by
    rw[norm_one]
    linarith [qbw (qc I)]) _ hs).2
  rw[← hZd] at hd
  have hc:=(qW φ hF 0 hm _ hs _ hsum).neg
  have hD:deriv Z σ =
      -((∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ 0 (σ:ℂ) I)* Z σ):=by
    refine hd.unique (hc.congr_fun fun I=>?_)
    ring
  have hS:=qF hF σ h1
  have hSpos:0 < ∑' I:NZI F,nrm I ^ (-σ) :=
    hS.tsum_pos (fun I=>qbs (by linarith [qc I]) _) ⟨⊤,top_ne_bot⟩
      (Real.rpow_pos_of_pos (by linarith [qc (F:=F) ⟨⊤,top_ne_bot⟩]) _)
  have hZS:Z σ=((∑' I:NZI F,nrm I ^ (-σ):ℝ):ℂ):=by
    refine hsum.unique ?_
    rw[funext (qX φ hF σ)]
    exact Complex.hasSum_ofReal.2 hS.hasSum
  have hZ0:Z σ≠ 0:=by
    rw[hZS]
    exact qbr.2 hSpos.ne'
  have hV:(∑' I:NZI F,(vm (I:Ideal (𝓞 F)):ℂ)* qa φ 0 (σ:ℂ) I) =
      ((∑' I:NZI F,vm (I:Ideal (𝓞 F))* nrm I ^ (-σ):ℝ):ℂ):=by
    rw[Complex.ofReal_tsum]
    refine tsum_congr fun I=>?_
    rw[qX φ hF σ I,qcg]
  have h3:=h Z hZe σ h1 h2
  rwa[hD,neg_div,neg_neg,mul_div_cancel_right₀ _ hZ0,hV,qbx] at h3
theorem qal (hF:Module.finrank ℚ F=2):∃ A ε:ℝ,0 < ε∧ ∀ σ:ℝ,1 < σ→ σ≤ 1+ ε →
    (∑' I:{I:Ideal (𝓞 F) // I≠ ⊥},vm (I:Ideal (𝓞 F))* (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-σ))
      ≤ 1 / (σ- 1)+ A:=by
  obtain ⟨φ⟩:Nonempty (F →+* ℂ):=inferInstance
  obtain ⟨hdisc,hlat⟩:=qg hF φ
  obtain ⟨κ,G,hκ,hG,hZ⟩:=qC (qd φ)
  have:=qj hF
  have hw:0 < (Nat.card (𝓞 F)ˣ:ℝ):=Nat.cast_pos.2 Nat.card_pos
  refine qa5 φ hF (div_pos hκ hw) (G:=fun s=>G s / (Nat.card (𝓞 F)ˣ:ℂ))
    (hG.div_const _) fun s hs=>?_
  have h:=qk φ hF 0 (fun _=>zpow_zero _) s hs _ (hZ s hs)
  convert h using 1
  push_cast
  ring
end
section
noncomputable section P4
theorem qbn {h:ℂ→ ℂ} {s₀:ℂ} {r A:ℝ} (hr:0 < r) (hA:0 < A)
    (hd:DifferentiableOn ℂ h (ball s₀ r)) (h0:h s₀=0)
    (hre:∀ z∈ ball s₀ r,(h z).re < A) {s:ℂ} (hs:dist s s₀≤ r / 2) :
    ‖deriv h s‖≤ 24* A / r:=by
  have hne:∀ z∈ ball s₀ r,((2* A:ℝ):ℂ)- h z≠ 0:=fun z hz he=>by
    have e:=congrArg Complex.re he
    rw[qch,qbx,qcn] at e
    linarith [hre z hz]
  set φ:ℂ→ ℂ:=fun z=>h z / (((2* A:ℝ):ℂ)- h z) with hφ
  have hφd:DifferentiableOn ℂ φ (ball s₀ r) :=
    hd.div ((differentiableOn_const _).sub hd) hne
  have hφ0:φ s₀=0:=by rw[hφ]; simp only[h0,zero_div]
  have hφm:MapsTo φ (ball s₀ r) (closedBall (φ s₀) 1):=by
    intro z hz
    rw[mem_closedBall,hφ0,dist_zero_right,hφ]
    show ‖h z / (((2* A:ℝ):ℂ)- h z)‖≤ 1
    rw[norm_div,div_le_one (norm_pos_iff.2 (hne z hz))]
    have key:Complex.normSq (h z)≤ Complex.normSq (((2* A:ℝ):ℂ)- h z):=by
      rw[Complex.normSq_apply,Complex.normSq_apply]
      simp only[qch,Complex.sub_im,qbx,Complex.ofReal_im]
      nlinarith [hre z hz]
    rw[qb3,qb3] at key
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 key
  have hb:∀ z,dist z s₀≤ 3* r / 4→ ‖h z‖≤ 6* A:=by
    intro z hz
    have hzb:z∈ ball s₀ r:=by rw[mem_ball]; linarith
    have e1:=Complex.norm_dslope_le_div_of_mapsTo_ball hφd hφm hzb
    have e2:=sub_smul_dslope φ s₀ z
    rw[hφ0,sub_zero,smul_eq_mul] at e2
    have e3:‖φ z‖≤ 3 / 4:=by
      rw[← e2,norm_mul,← dist_eq_norm]
      calc dist z s₀* ‖dslope φ s₀ z‖≤ (3* r / 4)* (1 / r) :=
            mul_le_mul hz e1 (norm_nonneg _) (by positivity)
        _=3 / 4:=by field_simp
    have e4:h z* (1+ φ z)=((2* A:ℝ):ℂ)* φ z:=by
      have e5:φ z* (((2* A:ℝ):ℂ)- h z)=h z:=div_mul_cancel₀ _ (hne z hzb)
      linear_combination -e5
    have e6:‖h z‖* ‖1+ φ z‖=2* A* ‖φ z‖:=by
      rw[← norm_mul,e4,norm_mul,qbq,qbp,
        abs_of_pos (by linarith)]
    have e7:1≤ ‖1+ φ z‖+ ‖φ z‖:=by
      have:=norm_add_le (1+ φ z) (-φ z)
      rw[add_neg_cancel_right,norm_one,norm_neg] at this
      exact this
    nlinarith [norm_nonneg (h z),norm_nonneg (φ z)]
  have hsub:closedBall s (r / 4)⊆ ball s₀ r:=fun z hz=>by
    rw[mem_closedBall] at hz
    rw[mem_ball]
    linarith [dist_triangle z s s₀]
  have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity:0 < r / 4)
    (hd.diffContOnCl_ball hsub) fun z hz=>hb z (by
      rw[mem_sphere] at hz
      linarith [dist_triangle z s s₀])
  calc ‖deriv h s‖≤ 6* A / (r / 4):=hc
    _=24* A / r:=by field_simp; ring
theorem qa6 {g:ℂ→ ℂ} {s₀:ℂ} {r M:ℝ} (hr:0 < r)
    (hd:DifferentiableOn ℂ g (ball s₀ r)) (hne:∀ z∈ ball s₀ r,g z≠ 0)
    (hb:∀ z∈ ball s₀ r,‖g z‖≤ M* ‖g s₀‖) {s:ℂ} (hs:dist s s₀≤ r / 2) :
    ‖deriv g s / g s‖≤ 24* Real.log M / r:=by
  have hs0:s₀∈ ball s₀ r:=mem_ball_self hr
  have hg0:0 < ‖g s₀‖:=norm_pos_iff.2 (hne s₀ hs0)
  have hM1:1≤ M:=by
    have:=hb s₀ hs0
    nlinarith
  have hlog:0≤ Real.log M:=qbw hM1
  have hq:DifferentiableOn ℂ (fun z=>deriv g z / g z) (ball s₀ r) :=
    (hd.deriv isOpen_ball).div hd hne
  obtain ⟨h,hh0,hh⟩:=hq.isExactOn_ball.with_val_at s₀ 0
  have hgd:∀ z∈ ball s₀ r,HasDerivAt g (deriv g z) z:=fun z hz =>
    (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hk:∀ z∈ ball s₀ r,HasDerivAt (fun y=>g y* Complex.exp (-h y)) 0 z:=by
    intro z hz
    have e:=(hgd z hz).mul (hh z hz).neg.cexp
    refine e.congr_deriv ?_
    field_simp[hne z hz]
    ring
  have hconst:∀ z∈ ball s₀ r,g z* Complex.exp (-h z)=g s₀:=by
    intro z hz
    have e:=(convex_ball s₀ r).is_const_of_fderivWithin_eq_zero (𝕜:=ℂ)
      (f:=fun y=>g y* Complex.exp (-h y))
      (fun x hx=>(hk x hx).differentiableAt.differentiableWithinAt)
      (fun x hx=>by
        rw[fderivWithin_of_isOpen isOpen_ball hx,(hk x hx).hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext_ring (by simp)) hz hs0
    rw[e]
    show g s₀* Complex.exp (-h s₀)=g s₀
    rw[hh0,neg_zero,Complex.exp_zero,mul_one]
  have hre:∀ z∈ ball s₀ r,(h z).re≤ Real.log M:=by
    intro z hz
    have e:g z=g s₀* Complex.exp (h z):=by
      rw[← hconst z hz,mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,
        mul_one]
    have e2:‖g z‖=‖g s₀‖* Real.exp (h z).re:=by rw[e,norm_mul,Complex.norm_exp]
    have e3:Real.exp (h z).re≤ M:=by
      have:=hb z hz
      rw[e2] at this
      nlinarith
    calc (h z).re=Real.log (Real.exp (h z).re):=(Real.log_exp _).symm
      _≤ Real.log M:=qby (Real.exp_pos _) e3
  have hsb:s∈ ball s₀ r:=by rw[mem_ball]; linarith
  have hds:deriv h s=deriv g s / g s:=(hh s hsb).deriv
  rw[← hds]
  refine le_of_forall_pos_le_add fun ε hε=>?_
  have hA:0 < Real.log M+ ε* r / 24:=by positivity
  have hdh:DifferentiableOn ℂ h (ball s₀ r):=fun z hz =>
    (hh z hz).differentiableAt.differentiableWithinAt
  have:=qbn hr hA hdh hh0 (fun z hz=>by
    have:=hre z hz
    have:0 < ε* r / 24:=by positivity
    linarith) hs
  calc ‖deriv h s‖≤ 24* (Real.log M+ ε* r / 24) / r:=this
    _=24* Real.log M / r+ ε:=by field_simp
theorem qY {f:ℂ→ ℂ} {s₀ ρ:ℂ} {R M:ℝ} (hR:0 < R)
    (hf:DifferentiableOn ℂ f (closedBall s₀ R)) (h0:f s₀≠ 0)
    (hb:∀ s∈ closedBall s₀ R,‖f s‖≤ M* ‖f s₀‖) (hρ:ρ∈ closedBall s₀ (R / 2))
    (hρ0:f ρ=0):∃ f1:ℂ→ ℂ,DifferentiableOn ℂ f1 (closedBall s₀ R)∧ f1 s₀≠ 0 ∧
      (∀ s∈ closedBall s₀ R,‖f1 s‖≤ M / 2* ‖f1 s₀‖) ∧
      (∀ s∈ closedBall s₀ R,(f s=0↔ s=ρ ∨ f1 s=0)) ∧
      ∀ s∈ closedBall s₀ (R / 4),f s≠ 0 →
        ‖deriv f s / f s- (deriv f1 s / f1 s+ 1 / (s- ρ))‖≤ 4 / (7* R):=by
  rw[mem_closedBall] at hρ
  have hρb:ρ∈ ball s₀ R:=by rw[mem_ball]; linarith
  set c:ℂ:=(starRingEnd ℂ) (ρ- s₀) with hc
  have hcn:‖c‖≤ R / 2:=by rw[hc,Complex.norm_conj,← dist_eq_norm]; exact hρ
  set D:ℂ→ ℂ:=dslope f ρ with hD
  set Bn:ℂ→ ℂ:=fun s=>(R:ℂ) ^ 2- c* (s- s₀) with hBn
  have hR0:(R:ℂ)≠ 0:=qbr.2 hR.ne'
  have hfD:∀ s,f s=(s- ρ)* D s:=fun s=>by
    have e:=sub_smul_dslope f ρ s
    rw[hρ0,sub_zero,smul_eq_mul] at e
    exact e.symm
  have hDd:DifferentiableOn ℂ D (closedBall s₀ R) :=
    (differentiableOn_dslope (closedBall_mem_nhds_of_mem hρb)).2 hf
  have hBlow:∀ s,dist s s₀≤ R→ R ^ 2- R / 2* dist s s₀≤ ‖Bn s‖:=by
    intro s hs
    have e1:‖c* (s- s₀)‖≤ R / 2* dist s s₀:=by
      rw[norm_mul,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right hcn dist_nonneg
    have e2:=norm_sub_norm_le ((R:ℂ) ^ 2) (c* (s- s₀))
    rw[norm_pow,qbq,qbp,abs_of_pos hR] at e2
    show R ^ 2- R / 2* dist s s₀≤ ‖(R:ℂ) ^ 2- c* (s- s₀)‖
    linarith
  have hBne:∀ s∈ closedBall s₀ R,Bn s≠ 0:=fun s hs he=>by
    rw[mem_closedBall] at hs
    have e:=hBlow s hs
    rw[he,norm_zero] at e
    nlinarith [dist_nonneg (x:=s) (y:=s₀)]
  set f1:ℂ→ ℂ:=fun s=>D s* (Bn s / R) with hf1
  have hBd:∀ s,HasDerivAt Bn (-c) s:=fun s=>by
    have e:=(hasDerivAt_const s ((R:ℂ) ^ 2)).sub
      (((hasDerivAt_id' s).sub_const s₀).const_mul c)
    exact e.congr_deriv (by ring)
  have hf1d:DifferentiableOn ℂ f1 (closedBall s₀ R) :=
    hDd.mul fun s _=>((hBd s).differentiableAt.div_const (R:ℂ)).differentiableWithinAt
  have hBs0:Bn s₀ / R=R:=by
    rw[hBn]
    simp only[sub_self,mul_zero,sub_zero]
    field_simp
  have hD0:f s₀=(s₀- ρ)* D s₀:=hfD s₀
  have hlow:2* ‖f s₀‖≤ ‖f1 s₀‖:=by
    show 2* ‖f s₀‖≤ ‖D s₀* (Bn s₀ / R)‖
    rw[hBs0,norm_mul,qbq,qbp,abs_of_pos hR,hD0,norm_mul,
      ← dist_eq_norm,dist_comm]
    nlinarith [norm_nonneg (D s₀)]
  have hf10:f1 s₀≠ 0:=fun he=>by
    rw[he,norm_zero] at hlow
    exact h0 (norm_eq_zero.1 (by linarith [norm_nonneg (f s₀)]))
  refine ⟨f1,hf1d,hf10,?_,?_,?_⟩
  · have hsph:∀ s∈ sphere s₀ R,‖f1 s‖≤ M / 2* ‖f1 s₀‖:=by
      intro s hs
      have hw:‖s- s₀‖=R:=by rwa[mem_sphere,dist_eq_norm] at hs
      have e:Bn s=(s- s₀)* (starRingEnd ℂ) (s- ρ):=by
        have e0:(s- s₀)* (starRingEnd ℂ) (s- s₀)=(R:ℂ) ^ 2:=by
          rw[Complex.mul_conj,qb3,hw]
          push_cast
          ring
        show (R:ℂ) ^ 2- c* (s- s₀)=_
        rw[← e0,hc,map_sub,map_sub,map_sub]
        ring
      have e2:‖f1 s‖=‖f s‖:=by
        show ‖D s* (Bn s / R)‖=‖f s‖
        rw[e,hfD s,norm_mul,norm_div,norm_mul,norm_mul,Complex.norm_conj,hw,
          qbq,qbp,abs_of_pos hR]
        field_simp
      rw[e2]
      have h1:=hb s (sphere_subset_closedBall hs)
      have hM:0≤ M:=by
        have h:=hb s₀ (mem_closedBall_self hR.le)
        nlinarith [norm_pos_iff.2 h0]
      nlinarith [mul_le_mul_of_nonneg_left hlow hM]
    intro s hs
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf1d.diffContOnCl_ball subset_rfl) ?_ ?_
    · rw[frontier_ball s₀ hR.ne']
      exact hsph
    · rw[closure_ball s₀ hR.ne']
      exact hs
  · intro s hs
    show f s=0↔ s=ρ ∨ D s* (Bn s / R)=0
    rw[hfD s,mul_eq_zero,sub_eq_zero,mul_eq_zero,div_eq_zero_iff]
    simp only[hBne s hs,hR0,or_false]
  · intro s hs hfs
    rw[mem_closedBall] at hs
    have hsR:s∈ ball s₀ R:=by rw[mem_ball]; linarith
    have hsn:closedBall s₀ R∈ 𝓝 s:=closedBall_mem_nhds_of_mem hsR
    have hDs:HasDerivAt D (deriv D s) s:=(hDd.differentiableAt hsn).hasDerivAt
    have hsρ:s- ρ≠ 0:=fun he=>hfs (by rw[hfD s,he,zero_mul])
    have hDne:D s≠ 0:=fun he=>hfs (by rw[hfD s,he,mul_zero])
    have hBs:Bn s≠ 0:=hBne s (mem_closedBall.2 (by linarith))
    have e1:f=fun y=>(y- ρ)* D y:=funext hfD
    have d1:deriv f s=1* D s+ (s- ρ)* deriv D s:=by
      rw[e1]
      exact (((hasDerivAt_id' s).sub_const ρ).mul hDs).deriv
    have d2:deriv f1 s=deriv D s* (Bn s / R)+ D s* (-c / R) :=
      (hDs.mul ((hBd s).div_const (R:ℂ))).deriv
    have e2:deriv f s / f s- (deriv f1 s / f1 s+ 1 / (s- ρ))=c / Bn s:=by
      rw[d1,d2,hfD s]
      show _- ((deriv D s* (Bn s / R)+ D s* (-c / R)) / (D s* (Bn s / R))+ 1 / (s- ρ))=_
      field_simp
      ring
    rw[e2,norm_div]
    have e3:=hBlow s (by linarith)
    have e4:7* R ^ 2 / 8≤ ‖Bn s‖:=by nlinarith
    have e5:0 < ‖Bn s‖:=by nlinarith
    rw[div_le_iff₀ e5]
    have e6:4 / (7* R)* (7* R ^ 2 / 8)=R / 2:=by field_simp; ring
    calc ‖c‖≤ R / 2:=hcn
      _=4 / (7* R)* (7* R ^ 2 / 8):=e6.symm
      _≤ 4 / (7* R)* ‖Bn s‖:=mul_le_mul_of_nonneg_left e4 (by positivity)
theorem qat {s₀:ℂ} {R:ℝ} (hR:0 < R) (f:ℂ→ ℂ) (M:ℝ)
    (hf:DifferentiableOn ℂ f (closedBall s₀ R)) (h0:f s₀≠ 0)
    (hb:∀ s∈ closedBall s₀ R,‖f s‖≤ M* ‖f s₀‖)
    (hz:¬ ∃ ρ∈ closedBall s₀ (R / 2),f ρ=0) :
    ∃ Z:Multiset ℂ,(∀ ρ∈ Z,ρ∈ closedBall s₀ (R / 2)∧ f ρ=0) ∧
      (∀ ρ∈ closedBall s₀ (R / 2),f ρ=0→ ρ∈ Z)∧ (2:ℝ) ^ Z.card≤ M ∧
      ∀ s∈ closedBall s₀ (R / 4),f s≠ 0 →
        ‖deriv f s / f s- (Z.map fun ρ=>1 / (s- ρ)).sum‖ ≤
          48* Real.log M / R+ Z.card* (4 / (7* R)):=by
  have hsub:ball s₀ (R / 2)⊆ closedBall s₀ R:=fun z hz=>by
    rw[mem_ball] at hz
    rw[mem_closedBall]
    linarith
  have hM:1≤ M:=by
    have:=hb s₀ (mem_closedBall_self hR.le)
    have:=norm_pos_iff.2 h0
    nlinarith
  refine ⟨0,fun ρ h=>absurd h (Multiset.notMem_zero ρ),fun ρ hρ hf0=>(hz ⟨ρ,hρ,hf0⟩).elim,
    by simpa using hM,fun s hs hfs=>?_⟩
  rw[Multiset.map_zero,Multiset.sum_zero,sub_zero,Multiset.card_zero,Nat.cast_zero,zero_mul,
    add_zero]
  rw[mem_closedBall] at hs
  have e:=qa6 (by linarith:0 < R / 2) (hf.mono hsub)
    (fun z hz' he=>hz ⟨z,ball_subset_closedBall hz',he⟩)
    (fun z hz'=>hb z (hsub hz')) (s:=s) (by linarith)
  calc ‖deriv f s / f s‖≤ 24* Real.log M / (R / 2):=e
    _=48* Real.log M / R:=by field_simp; ring
theorem qbl {s₀:ℂ} {R:ℝ} (hR:0 < R) (N:ℕ):∀ (f:ℂ→ ℂ) (M:ℝ),M≤ 2 ^ N →
    DifferentiableOn ℂ f (closedBall s₀ R)→ f s₀≠ 0 →
    (∀ s∈ closedBall s₀ R,‖f s‖≤ M* ‖f s₀‖) →
    ∃ Z:Multiset ℂ,(∀ ρ∈ Z,ρ∈ closedBall s₀ (R / 2)∧ f ρ=0) ∧
      (∀ ρ∈ closedBall s₀ (R / 2),f ρ=0→ ρ∈ Z)∧ (2:ℝ) ^ Z.card≤ M ∧
      ∀ s∈ closedBall s₀ (R / 4),f s≠ 0 →
        ‖deriv f s / f s- (Z.map fun ρ=>1 / (s- ρ)).sum‖ ≤
          48* Real.log M / R+ Z.card* (4 / (7* R)):=by
  induction N with
  | zero =>
    intro f M hMN hf h0 hb
    by_cases hz:∃ ρ∈ closedBall s₀ (R / 2),f ρ=0
    · exfalso
      obtain ⟨ρ,hρ,hρ0⟩:=hz
      obtain ⟨f1,-,hf10,hb1,-,-⟩:=qY hR hf h0 hb hρ hρ0
      have:=hb1 s₀ (mem_closedBall_self hR.le)
      have:=norm_pos_iff.2 hf10
      rw[pow_zero] at hMN
      nlinarith
    · exact qat hR f M hf h0 hb hz
  | succ k ih =>
    intro f M hMN hf h0 hb
    by_cases hz:∃ ρ∈ closedBall s₀ (R / 2),f ρ=0
    · obtain ⟨ρ,hρ,hρ0⟩:=hz
      obtain ⟨f1,hf1d,hf10,hb1,hiff,hlog⟩:=qY hR hf h0 hb hρ hρ0
      have hM2:M / 2≤ 2 ^ k:=by rw[pow_succ] at hMN; linarith
      obtain ⟨Z1,hZ1,hZ1c,hZ1n,hZ1b⟩:=ih f1 (M / 2) hM2 hf1d hf10 hb1
      have hM1:1≤ M:=by
        have:=hb1 s₀ (mem_closedBall_self hR.le)
        have:=norm_pos_iff.2 hf10
        nlinarith
      have hR2:closedBall s₀ (R / 2)⊆ closedBall s₀ R :=
        closedBall_subset_closedBall (by linarith)
      refine ⟨ρ ::ₘ Z1,?_,?_,?_,?_⟩
      · intro ρ' hρ'
        rcases Multiset.mem_cons.1 hρ' with h | h
        · rw[h]; exact ⟨hρ,hρ0⟩
        · exact ⟨(hZ1 ρ' h).1,(hiff ρ' (hR2 (hZ1 ρ' h).1)).2 (Or.inr (hZ1 ρ' h).2)⟩
      · intro ρ' hρ' hf0
        rcases (hiff ρ' (hR2 hρ')).1 hf0 with h | h
        · rw[h]; exact Multiset.mem_cons_self _ _
        · exact Multiset.mem_cons_of_mem (hZ1c ρ' hρ' h)
      · rw[Multiset.card_cons,pow_succ]
        linarith
      · intro s hs hfs
        have hsR:s∈ closedBall s₀ R:=closedBall_subset_closedBall (by linarith) hs
        have hf1s:f1 s≠ 0:=fun he=>hfs ((hiff s hsR).2 (Or.inr he))
        have e1:=hZ1b s hs hf1s
        have e2:=hlog s hs hfs
        have e3:deriv f s / f s- ((ρ ::ₘ Z1).map fun ρ=>1 / (s- ρ)).sum =
            (deriv f1 s / f1 s- (Z1.map fun ρ=>1 / (s- ρ)).sum) +
              (deriv f s / f s- (deriv f1 s / f1 s+ 1 / (s- ρ))):=by
          rw[Multiset.map_cons,Multiset.sum_cons]
          ring
        have e4:Real.log (M / 2)≤ Real.log M :=
          qby (by linarith) (by linarith)
        have e5:48* Real.log (M / 2) / R≤ 48* Real.log M / R :=
          (div_le_div_iff_of_pos_right hR).2 (by linarith)
        rw[e3,Multiset.card_cons]
        push_cast
        calc _≤ ‖deriv f1 s / f1 s- (Z1.map fun ρ=>1 / (s- ρ)).sum‖ +
              ‖deriv f s / f s- (deriv f1 s / f1 s+ 1 / (s- ρ))‖:=norm_add_le _ _
          _≤ (48* Real.log (M / 2) / R+ Z1.card* (4 / (7* R)))+ 4 / (7* R) :=
            add_le_add e1 e2
          _≤ 48* Real.log M / R+ (Z1.card+ 1)* (4 / (7* R)):=by linarith
    · exact qat hR f M hf h0 hb hz
theorem qT {f:ℂ→ ℂ} {s₀:ℂ} {R M:ℝ} (hR:0 < R) (hM:1≤ M)
    (hf:DifferentiableOn ℂ f (closedBall s₀ R)) (h0:f s₀≠ 0)
    (hb:∀ s∈ closedBall s₀ R,‖f s‖≤ M* ‖f s₀‖) :
    ∃ Z:Multiset ℂ,(∀ ρ∈ Z,ρ∈ closedBall s₀ (R / 2)∧ f ρ=0) ∧
      (∀ ρ∈ closedBall s₀ (R / 2),f ρ=0→ ρ∈ Z) ∧
      (Z.card:ℝ)* Real.log 2≤ Real.log M ∧
      ∀ s∈ closedBall s₀ (R / 4),f s≠ 0 →
        ‖deriv f s / f s- (Z.map fun ρ=>1 / (s- ρ)).sum‖≤ 49* Real.log M / R:=by
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt M (by norm_num:(1:ℝ) < 2)
  obtain ⟨Z,hZ1,hZ2,hZ3,hZ4⟩:=qbl hR N f M hN.le hf h0 hb
  have hc:(Z.card:ℝ)* Real.log 2≤ Real.log M:=by
    rw[← Real.log_pow]
    exact qby (by positivity) hZ3
  have hl2:4≤ 7* Real.log 2:=by linarith [Real.log_two_gt_d9]
  refine ⟨Z,hZ1,hZ2,hc,fun s hs hfs=>(hZ4 s hs hfs).trans ?_⟩
  have h1:(Z.card:ℝ)* 4 / 7≤ Real.log M:=by
    nlinarith [(qcm Z.card:(0:ℝ)≤ Z.card)]
  have h2:(Z.card:ℝ)* (4 / (7* R))=(Z.card* 4 / 7) / R:=by
    field_simp
  have h3:(Z.card* 4 / 7:ℝ) / R≤ Real.log M / R:=(div_le_div_iff_of_pos_right hR).2 h1
  have h4:49* Real.log M / R=48* Real.log M / R+ Real.log M / R:=by ring
  rw[h2,h4]
  linarith
end P4
end
section
section P5
lemma qH {γ R:ℝ} {s:ℂ} (hs:s∈ closedBall ((9 / 8:ℂ)+ γ* I) R) :
    |s.re- 9 / 8| ≤ R∧ |s.im- γ| ≤ R:=by
  rw[mem_closedBall,dist_eq_norm] at hs
  have h1:=abs_re_le_norm (s- (9 / 8+ γ* I))
  have h2:=abs_im_le_norm (s- (9 / 8+ γ* I))
  norm_num at h1 h2
  exact ⟨h1.trans hs,h2.trans hs⟩
lemma qy {γ R:ℝ} {z:ℂ} (hz:z.im=γ) (h:|z.re- 9 / 8| ≤ R) :
    z∈ closedBall ((9 / 8:ℂ)+ γ* I) R:=by
  have e:z- (9 / 8+ γ* I)=((z.re- 9 / 8:ℝ):ℂ) :=
    Complex.ext (by norm_num) (by simp[hz])
  rw[mem_closedBall,dist_eq_norm,e,qbq,qbp]
  exact h
lemma qO (Z:Multiset ℂ) (f:ℂ→ ℂ) :
    ((Z.map f).sum).re=(Z.map fun ρ=>(f ρ).re).sum:=by
  induction Z using Multiset.induction_on with
  | empty=>simp
  | cons a Z ih=>simp[ih]
lemma qZ {s:ℂ} (Z:Multiset ℂ) (h:∀ ρ∈ Z,ρ.re≤ s.re) :
    0≤ ((Z.map fun ρ=>1 / (s- ρ)).sum).re:=by
  rw[qO]
  refine Multiset.sum_nonneg fun x hx=>?_
  obtain ⟨ρ,hρ,rfl⟩:=Multiset.mem_map.1 hx
  rw[one_div,inv_re]
  exact div_nonneg (by simp[h ρ hρ]) (normSq_nonneg _)
lemma qa7 (u:ℂ) {δ:ℝ} (hδ:0 < δ) (hu:2* δ≤ u.re) :
    ‖1 / (u- δ)- 1 / u‖≤ 2* (1 / u).re:=by
  have hr:(u- δ).re=u.re- δ:=by simp
  have h1:δ≤ ‖u- δ‖:=by
    have:=abs_re_le_norm (u- δ); rw[hr] at this; linarith [le_abs_self (u.re- δ)]
  have h2:‖u‖≤ 2* ‖u- δ‖:=by
    have h:=norm_add_le (u- δ) (δ:ℂ)
    rw[sub_add_cancel,qbq,qbp,abs_of_pos hδ] at h; linarith
  have hu0:0 < ‖u‖:=by have:=abs_re_le_norm u; linarith [le_abs_self u.re]
  have hv0:0 < ‖u- δ‖:=by linarith
  have e:1 / (u- δ)- 1 / u=δ / ((u- δ)* u):=by
    rw[div_sub_div _ _ (norm_pos_iff.1 hv0) (norm_pos_iff.1 hu0)]; congr 1; ring
  have key:δ* ‖u‖≤ 2* u.re* ‖u- δ‖:=by
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le,
      mul_le_mul_of_nonneg_right (by linarith:δ≤ u.re) (norm_nonneg (u- δ))]
  rw[e,norm_div,norm_mul,qbq,qbp,abs_of_pos hδ,one_div,inv_re,
    qb3,div_le_iff₀ (mul_pos hv0 hu0),
    show 2* (u.re / ‖u‖ ^ 2)* (‖u- δ‖* ‖u‖)=2* u.re* ‖u- δ‖ / ‖u‖ by field_simp <;> ring,
    le_div_iff₀ hu0]
  exact key
noncomputable def zfB (K c₁:ℝ):ℝ:=98* (Real.log (max 1 (2* K / c₁)) / Real.log 4+ 1)
lemma qI {K c₁ μ:ℝ} (hK:1≤ K) (hc:0 < c₁) (hμ:2≤ |μ|) {L:ℂ→ ℂ}
    (hL:DifferentiableOn ℂ L {s | 1 / 2 < s.re})
    (hg:∀ s:ℂ,5 / 8≤ s.re→ s.re≤ 13 / 8→ ‖L s‖≤ K* (‖s‖+ |μ|))
    (hl:∀ s:ℂ,s.re=9 / 8→ c₁≤ ‖L s‖) (γ:ℝ) :
    ∃ Z:Multiset ℂ,(∀ ρ∈ Z,ρ∈ closedBall ((9 / 8:ℂ)+ γ* I) (1 / 4)∧ L ρ=0) ∧
      (∀ ρ∈ closedBall ((9 / 8:ℂ)+ γ* I) (1 / 4),L ρ=0→ ρ∈ Z) ∧
      ∀ s∈ closedBall ((9 / 8:ℂ)+ γ* I) (1 / 8),L s≠ 0 →
        ‖deriv L s / L s- (Z.map fun ρ=>1 / (s- ρ)).sum‖ ≤
          zfB K c₁* Real.log (γ ^ 2+ μ ^ 2):=by
  unfold zfB
  have hX:4≤ γ ^ 2+ μ ^ 2:=by nlinarith [sq_nonneg γ,sq_abs μ]
  have hl4:Real.log 4≤ Real.log (γ ^ 2+ μ ^ 2):=qby (by norm_num) hX
  have hlog4:0 < Real.log 4:=Real.log_pos (by norm_num)
  have hL0:c₁≤ ‖L (9 / 8+ γ* I)‖:=hl _ (by norm_num)
  obtain ⟨M,hMe⟩:∃ M:ℝ,M=max 1 (2* K / c₁* (γ ^ 2+ μ ^ 2)):=⟨_,rfl⟩
  have hM:1≤ M:=hMe ▸ le_max_left _ _
  obtain ⟨Z,hZ1,hZ2,hZ3,hZ4⟩:=qT (f:=L) (s₀:=9 / 8+ γ* I) (R:=1 / 2) (M:=M)
    (by norm_num) hM (hL.mono fun s hs=>by
      have:=(qH hs).1; show 1 / 2 < s.re; linarith [neg_abs_le (s.re- 9 / 8)])
    (norm_pos_iff.1 (hc.trans_le hL0)) fun s hs=>by
      obtain ⟨h1,h2⟩:=qH hs
      have hre:=neg_abs_le (s.re- 9 / 8)
      have hre':=le_abs_self (s.re- 9 / 8)
      have hn:‖s‖≤ |γ| + 3:=(norm_le_abs_re_add_abs_im s).trans (by
        have:=abs_sub_abs_le_abs_sub s.im γ
        rw[abs_of_pos (by linarith:(0:ℝ) < s.re)]; linarith)
      have hq:|γ| + 3+ |μ| ≤ 2* (γ ^ 2+ μ ^ 2):=by
        nlinarith [sq_abs γ,sq_abs μ,sq_nonneg (|γ| - 1 / 2),
          mul_le_mul_of_nonneg_left hμ (abs_nonneg μ)]
      calc ‖L s‖≤ K* (‖s‖+ |μ|):=hg s (by linarith) (by linarith)
        _≤ K* (2* (γ ^ 2+ μ ^ 2)):=mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _=2* K / c₁* (γ ^ 2+ μ ^ 2)* c₁:=by field_simp
        _≤ M* ‖L (9 / 8+ γ* I)‖ :=
          mul_le_mul (hMe ▸ le_max_right _ _) hL0 hc.le (by linarith)
  refine ⟨Z,fun ρ hρ=>⟨by have h:=(hZ1 ρ hρ).1; rwa[show (1 / 2:ℝ) / 2=1 / 4 by norm_num] at h,
    (hZ1 ρ hρ).2⟩,fun ρ hρ h=>hZ2 ρ (by rwa[show (1 / 2:ℝ) / 2=1 / 4 by norm_num]) h,
    fun s hs h=>(hZ4 s (by rwa[show (1 / 2:ℝ) / 4=1 / 8 by norm_num]) h).trans ?_⟩
  have hB:1≤ max 1 (2* K / c₁):=le_max_left _ _
  have hMB:M≤ max 1 (2* K / c₁)* (γ ^ 2+ μ ^ 2):=hMe ▸ max_le (by nlinarith)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hlog:Real.log M≤ Real.log (max 1 (2* K / c₁))+ Real.log (γ ^ 2+ μ ^ 2):=by
    rw[← Real.log_mul (by linarith) (by linarith)]
    exact qby (by linarith) hMB
  have hBl:Real.log (max 1 (2* K / c₁)) ≤
      Real.log (max 1 (2* K / c₁)) / Real.log 4* Real.log (γ ^ 2+ μ ^ 2):=by
    calc Real.log (max 1 (2* K / c₁))
        = Real.log (max 1 (2* K / c₁)) / Real.log 4* Real.log 4:=by field_simp
      _≤ _:=by gcongr; exact div_nonneg (qbw hB) hlog4.le
  have e:49* Real.log M / (1 / 2)=98* Real.log M:=by ring
  rw[e]
  nlinarith
def qq (K c₁ μ:ℝ) (L:ℂ→ ℂ):Prop :=
  DifferentiableOn ℂ L {s | 1 / 2 < s.re} ∧
    (∀ s:ℂ,5 / 8≤ s.re→ s.re≤ 13 / 8→ ‖L s‖≤ K* (‖s‖+ |μ|)) ∧
    (∀ s:ℂ,s.re=9 / 8→ c₁≤ ‖L s‖)∧ ∀ s:ℂ,1 < s.re→ L s≠ 0
lemma qad:1 < Real.log 4:=by
  rw[Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
lemma qau {μ:ℝ} (hμ:2≤ |μ|) (γ:ℝ):Real.log 4≤ Real.log (γ ^ 2+ μ ^ 2) :=
  qby (by norm_num) (by nlinarith [sq_nonneg γ,sq_abs μ])
lemma qam {K c₁ μ:ℝ} {L:ℂ→ ℂ} (hL:qq K c₁ μ L) (ρ:ℂ) (h:L ρ=0):ρ.re≤ 1:=by
  by_contra h'; exact hL.2.2.2 ρ (by linarith) h
lemma qa8 {K c₁ A' B a μ:ℝ} {W:ℝ→ ℝ} {L L₂:ℂ→ ℂ} (hK:1≤ K) (hc:0 < c₁)
    (hμ:2≤ |μ|) (hBe:B=zfB K c₁)
    (hB:98≤ B) (hA':0≤ A') (ha0:0 < a) (ha8:a≤ 1 / 8) (haA:a* (3* A'+ 6* B)≤ 1 / 2)
    (hW:∀ σ:ℝ,1 < σ→ σ≤ 1+ a→ W σ≤ 1 / (σ- 1)+ A')
    (hL:qq K c₁ μ L) (hL₂:qq K c₁ (2* μ) L₂)
    (h341:∀ σ γ:ℝ,1 < σ→ 0≤ 3* W σ+ 4* (-(deriv L (σ+ γ* I) / L (σ+ γ* I))).re +
        (-(deriv L₂ (σ+ 2* γ* I) / L₂ (σ+ 2* γ* I))).re)
    (ρ:ℂ) (hρ:L ρ=0):ρ.re≤ 1- a / 7 / Real.log (ρ.im ^ 2+ μ ^ 2):=by
  have hre1:=qam hL
  have hre2:=qam hL₂
  obtain ⟨hLd,hLg,hLl,hL0⟩:=hL
  obtain ⟨hL₂d,hL₂g,hL₂l,hL₂0⟩:=hL₂
  have hμ2:2≤ |2* μ|:=by rw[abs_mul,abs_two]; linarith
  have hlog4:=qad
  have hlg:=qau hμ
  obtain ⟨l,hle⟩:∃ l,l=Real.log (ρ.im ^ 2+ μ ^ 2):=⟨_,rfl⟩
  rw[← hle]
  have hl1:1 < l:=hle ▸ hlog4.trans_le (hlg _)
  have hl0:0 < l:=by linarith
  have hcl:a / 7 / l≤ 1 / 8:=by
    rw[div_le_iff₀ hl0]; nlinarith
  by_cases hβ:ρ.re < 7 / 8
  · linarith
  push_neg at hβ
  have hβ1:=hre1 ρ hρ
  obtain ⟨Z,hZ0,hZin,hZE⟩:=qI hK hc hμ hLd hLg hLl ρ.im
  obtain ⟨Z₂,hZ₂0,-,hZ₂E⟩:=qI hK hc hμ2 hL₂d hL₂g hL₂l (2* ρ.im)
  rw[← hBe] at hZE hZ₂E
  rw[← hle] at hZE
  have hal:a / l≤ a:=div_le_self ha0.le hl1.le
  have hal0:0 < a / l:=div_pos ha0 hl0
  obtain ⟨σ,hσe⟩:∃ σ:ℝ,σ=1+ a / l:=⟨_,rfl⟩
  have hσ1:1 < σ:=by linarith
  have hsB:((σ:ℂ)+ ρ.im* I)∈ closedBall ((9 / 8:ℂ)+ ρ.im* I) (1 / 8) :=
    qy (by simp) (by simp; rw[abs_le]; constructor <;> linarith)
  have hs₂B:((σ:ℂ)+ 2* ρ.im* I)∈ closedBall ((9 / 8:ℂ)+ ((2* ρ.im:ℝ):ℂ)* I) (1 / 8) :=
    qy (by simp) (by simp; rw[abs_le]; constructor <;> linarith)
  have hρB:ρ∈ closedBall ((9 / 8:ℂ)+ ρ.im* I) (1 / 4) :=
    qy rfl (by rw[abs_le]; constructor <;> linarith)
  have hE:=hZE _ hsB (hL0 _ (by simp; linarith))
  have hE₂:=hZ₂E _ hs₂B (hL₂0 _ (by simp; linarith))
  have hl₂:Real.log ((2* ρ.im) ^ 2+ (2* μ) ^ 2)≤ 2* l:=by
    rw[show (2* ρ.im) ^ 2+ (2* μ) ^ 2=4* (ρ.im ^ 2+ μ ^ 2) by ring,
      Real.log_mul (by norm_num) (by nlinarith [sq_nonneg ρ.im,sq_abs μ]),← hle]
    linarith [hle ▸ hlg ρ.im]
  obtain ⟨Z',rfl⟩:=Multiset.exists_cons_of_mem (hZin ρ hρB hρ)
  have hsum:1 / (σ- ρ.re) ≤
      ((((ρ ::ₘ Z').map fun r=>1 / ((σ:ℂ)+ ρ.im* I- r)).sum)).re:=by
    rw[Multiset.map_cons,Multiset.sum_cons,add_re]
    have h1:(σ:ℂ)+ ρ.im* I- ρ=((σ- ρ.re:ℝ):ℂ):=Complex.ext (by simp) (by simp)
    have h2:(1 / ((σ:ℂ)+ ρ.im* I- ρ)).re=1 / (σ- ρ.re):=by
      rw[h1,← ofReal_one,← ofReal_div,ofReal_re]
    have h3:=qZ (s:=(σ:ℂ)+ ρ.im* I) Z' fun r hr=>by
      have:=hre1 r (hZ0 r (Multiset.mem_cons_of_mem hr)).2
      simp; linarith
    linarith
  have hsum₂:=qZ (s:=(σ:ℂ)+ 2* ρ.im* I) Z₂ fun r hr=>by
    have:=hre2 r (hZ₂0 r hr).2
    simp; linarith
  have k1:=(abs_re_le_norm _).trans hE
  have k2:=(abs_re_le_norm _).trans hE₂
  rw[sub_re] at k1 k2
  have hW1:=hW σ hσ1 (by linarith)
  have h41:=h341 σ ρ.im hσ1
  rw[neg_re,neg_re] at h41
  have hσa:1 / (σ- 1)=l / a:=by rw[hσe,show 1+ a / l- 1=a / l by ring,one_div_div]
  have hx:0 < σ- ρ.re:=by linarith
  have k3:4 / (σ- ρ.re)≤ (3 / a+ (3* A'+ 6* B))* l:=by
    have:=neg_abs_le ((deriv L (σ+ ρ.im* I) / L (σ+ ρ.im* I)).re -
      (((ρ ::ₘ Z').map fun r=>1 / ((σ:ℂ)+ ρ.im* I- r)).sum).re)
    have:=neg_abs_le ((deriv L₂ (σ+ 2* ρ.im* I) / L₂ (σ+ 2* ρ.im* I)).re -
      ((Z₂.map fun r=>1 / ((σ:ℂ)+ 2* ρ.im* I- r)).sum).re)
    have e4:4 / (σ- ρ.re)=4* (1 / (σ- ρ.re)):=by ring
    have e3:(3 / a+ (3* A'+ 6* B))* l=3* (l / a)+ 3* A'* l+ 6* B* l:=by ring
    have hAl:A'≤ A'* l:=le_mul_of_one_le_right hA' hl1.le
    have hBl:=mul_le_mul_of_nonneg_left hl₂ (by linarith:(0:ℝ)≤ B)
    linarith
  have hy:8* a / 7≤ l* (σ- ρ.re):=by
    have h4':4≤ (3 / a+ (3* A'+ 6* B))* (l* (σ- ρ.re)):=by
      rw[div_le_iff₀ hx] at k3; linarith
    have h5:3 / a+ (3* A'+ 6* B)≤ 7 / (2* a):=by
      have:3* A'+ 6* B≤ 1 / (2* a):=by rw[le_div_iff₀ (by linarith)]; linarith
      have e:3 / a+ 1 / (2* a)=7 / (2* a):=by field_simp <;> ring
      linarith
    have h7:4≤ 7 / (2* a)* (l* (σ- ρ.re)) :=
      h4'.trans (mul_le_mul_of_nonneg_right h5 (mul_pos hl0 hx).le)
    rw[div_mul_eq_mul_div,le_div_iff₀ (by linarith)] at h7
    linarith
  have:8* a / (7* l)≤ σ- ρ.re:=by rw[div_le_iff₀ (by linarith)]; linarith
  have e:a / l- 8* a / (7* l)=-(a / 7 / l):=by field_simp <;> ring
  linarith
lemma qa9 {K c₁ A' B a μ:ℝ} {W:ℝ→ ℝ} {L:ℂ→ ℂ} (hK:1≤ K) (hc:0 < c₁)
    (hμ:2≤ |μ|) (hBe:B=zfB K c₁)
    (hA':0≤ A') (ha0:0 < a) (ha8:a≤ 1 / 8)
    (hW:∀ σ:ℝ,1 < σ→ σ≤ 1+ a→ W σ≤ 1 / (σ- 1)+ A') (hL:qq K c₁ μ L)
    (hLW:∀ s:ℂ,1 < s.re→ ‖deriv L s / L s‖≤ W s.re)
    (zf4:∀ ρ:ℂ,L ρ=0→ ρ.re≤ 1- a / 7 / Real.log (ρ.im ^ 2+ μ ^ 2)) (t:ℝ) :
    L (1+ t* I)≠ 0 ∧
      ‖deriv L (1+ t* I) / L (1+ t* I)‖≤ (3 / (a / 14)+ 3* A'+ 4* B)* Real.log (t ^ 2+ μ ^ 2):=by
  obtain ⟨hLd,hLg,hLl,hL0⟩:=hL
  have hlog4:=qad
  have hlg:=qau hμ
  have hμ4:4≤ μ ^ 2:=by nlinarith [sq_abs μ]
  obtain ⟨l,hle⟩:∃ l,l=Real.log (t ^ 2+ μ ^ 2):=⟨_,rfl⟩
  rw[← hle]
  have hl1:1 < l:=hle ▸ hlog4.trans_le (hlg _)
  have hl0:0 < l:=by linarith
  obtain ⟨Z,hZ0,hZin,hZE⟩:=qI hK hc hμ hLd hLg hLl t
  rw[← hBe,← hle] at hZE
  obtain ⟨δ,hδe⟩:∃ δ:ℝ,δ=a / 14 / l:=⟨_,rfl⟩
  obtain ⟨s₁,hs₁⟩:∃ s₁:ℂ,s₁=((1+ δ:ℝ):ℂ)+ t* I:=⟨_,rfl⟩
  have hδ0:0 < δ:=by rw[hδe]; exact div_pos (div_pos ha0 (by norm_num)) hl0
  have hδ8:δ≤ 1 / 8:=by rw[hδe,div_le_iff₀ hl0]; nlinarith
  have hZre:∀ ρ∈ Z,ρ.re≤ 1- δ:=fun ρ hρ=>by
    obtain ⟨hρB,hρ0⟩:=hZ0 ρ hρ
    obtain ⟨-,h2⟩:=qH hρB
    have hq:ρ.im ^ 2+ μ ^ 2≤ 2* (t ^ 2+ μ ^ 2):=by
      obtain ⟨h3a,h3b⟩:=abs_le.1 h2
      have h3:(ρ.im- t) ^ 2≤ 1 / 16:=by nlinarith
      nlinarith [sq_nonneg (ρ.im- 2* t)]
    have hpos:0 < ρ.im ^ 2+ μ ^ 2:=by nlinarith [sq_nonneg ρ.im,sq_abs μ]
    have hq':Real.log (ρ.im ^ 2+ μ ^ 2)≤ 2* l:=by
      calc Real.log (ρ.im ^ 2+ μ ^ 2)≤ Real.log (2* (t ^ 2+ μ ^ 2)):=qby hpos hq
        _=Real.log 2+ l:=by
          rw[Real.log_mul (by norm_num) (by nlinarith [sq_nonneg t,sq_abs μ]),hle]
        _≤ 2* l:=by
          linarith [qby (by norm_num) (by norm_num:(2:ℝ)≤ 4),hle ▸ hlg t]
    have hpl:0 < Real.log (ρ.im ^ 2+ μ ^ 2):=by linarith [hlg ρ.im]
    have h4:=zf4 ρ hρ0
    have:a / 14 / l≤ a / 7 / Real.log (ρ.im ^ 2+ μ ^ 2):=by
      rw[div_div,div_div,div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  have hsB:(1+ t* I:ℂ)∈ closedBall ((9 / 8:ℂ)+ t* I) (1 / 8) :=
    qy (by simp) (by norm_num [abs_of_neg])
  have hs1B:s₁∈ closedBall ((9 / 8:ℂ)+ t* I) (1 / 8):=by
    rw[hs₁]; exact qy (by simp) (by simp; rw[abs_le]; constructor <;> linarith)
  have hL1:L (1+ t* I)≠ 0:=fun h=>by
    have hm:=hZin _ (closedBall_subset_closedBall (by norm_num) hsB) h
    have:=hZre _ hm
    simp at this; linarith
  refine ⟨hL1,?_⟩
  have hLs1:L s₁≠ 0:=hL0 _ (by rw[hs₁]; simp; linarith)
  have hE:=hZE _ hsB hL1
  have hE1:=hZE _ hs1B hLs1
  have hd1:‖deriv L s₁ / L s₁‖ ≤
      l / (a / 14)+ A':=by
    have hr:s₁.re=1+ δ:=by rw[hs₁]; simp
    have h1:=hLW _ (by rw[hr]; linarith)
    have h2:=hW (1+ δ) (by linarith) (by
      have:δ≤ a:=by rw[hδe]; exact (div_le_self (by linarith:(0:ℝ)≤ a / 14) hl1.le).trans (by linarith)
      linarith)
    rw[hr] at h1
    have hσa:1 / (1+ δ- 1)=l / (a / 14):=by rw[show 1+ δ- 1=δ by ring,hδe,one_div_div]
    linarith
  obtain ⟨S,hSe⟩:∃ S,S=(Z.map fun ρ=>1 / ((1+ t* I:ℂ)- ρ)).sum:=⟨_,rfl⟩
  obtain ⟨S1,hS1e⟩:∃ S1,S1=(Z.map fun ρ=>1 / (s₁- ρ)).sum :=
    ⟨_,rfl⟩
  rw[← hSe] at hE
  rw[← hS1e] at hE1
  have hD:‖S- S1‖≤ 2* S1.re:=by
    rw[hSe,hS1e,← Multiset.sum_map_sub]
    refine (norm_multiset_sum_le _).trans ?_
    rw[Multiset.map_map,qO,← Multiset.sum_map_mul_left]
    refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ=>?_
    have e:(1+ t* I:ℂ)- ρ=(s₁- ρ)- δ:=by rw[hs₁]; push_cast; ring
    simp only[Function.comp_apply]
    rw[e]
    exact qa7 _ hδ0 (by rw[hs₁]; simp; linarith [hZre ρ hρ])
  have hR:S1.re≤ ‖deriv L s₁ / L s₁‖ +
      B* l:=by
    have:=norm_sub_norm_le S1 (deriv L s₁ / L s₁)
    rw[norm_sub_rev] at this
    linarith [re_le_norm S1]
  have hsplit:deriv L (1+ t* I) / L (1+ t* I)=(deriv L (1+ t* I) / L (1+ t* I)- S) +
      (S- S1)- (deriv L s₁ / L s₁- S1) +
      deriv L s₁ / L s₁:=by ring
  rw[hsplit]
  refine (norm_add_le _ _).trans ?_
  have h3:=(norm_sub_le ((deriv L (1+ t* I) / L (1+ t* I)- S)+ (S- S1))
    (deriv L s₁ / L s₁- S1)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  have hAl:A'≤ A'* l:=le_mul_of_one_le_right hA' hl1.le
  have e:3* (l / (a / 14))=3 / (a / 14)* l:=by ring
  linarith
theorem qba {K c₁ A ε:ℝ} (hK:1≤ K) (hc:0 < c₁) (hε:0 < ε) (W:ℝ→ ℝ)
    (hW:∀ σ:ℝ,1 < σ→ σ≤ 1+ ε→ W σ≤ 1 / (σ- 1)+ A) :
    ∃ C:ℝ,∀ μ:ℝ,2≤ |μ| → ∀ L L₂:ℂ→ ℂ,qq K c₁ μ L→ qq K c₁ (2* μ) L₂ →
      (∀ s:ℂ,1 < s.re→ ‖deriv L s / L s‖≤ W s.re) →
      (∀ σ γ:ℝ,1 < σ→ 0≤ 3* W σ+ 4* (-(deriv L (σ+ γ* I) / L (σ+ γ* I))).re +
        (-(deriv L₂ (σ+ 2* γ* I) / L₂ (σ+ 2* γ* I))).re) →
      ∀ t:ℝ,L (1+ t* I)≠ 0 ∧
        ‖deriv L (1+ t* I) / L (1+ t* I)‖≤ C* Real.log (t ^ 2+ μ ^ 2):=by
  obtain ⟨B,hBe⟩:∃ B:ℝ,B=zfB K c₁:=⟨_,rfl⟩
  have hB:98≤ B:=by
    rw[hBe,zfB]
    have:=div_nonneg (qbw (le_max_left 1 (2* K / c₁))) (by linarith [qad]:(0:ℝ)≤ Real.log 4)
    linarith
  obtain ⟨A',hA'e⟩:∃ A':ℝ,A'=max A 0:=⟨_,rfl⟩
  have hA':0≤ A':=hA'e ▸ le_max_right _ _
  have hAA:A≤ A':=hA'e ▸ le_max_left _ _
  obtain ⟨a,ha0,ha8,haε,haA⟩:∃ a:ℝ,0 < a∧ a≤ 1 / 8∧ a≤ ε∧ a* (3* A'+ 6* B)≤ 1 / 2 :=
    ⟨min (min (1 / 8) ε) (1 / (2* (3* A'+ 6* B))),
      lt_min (lt_min (by norm_num) hε) (div_pos one_pos (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),by
        have hp:0 < 3* A'+ 6* B:=by linarith
        calc _≤ 1 / (2* (3* A'+ 6* B))* (3* A'+ 6* B) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
          _=1 / 2:=by field_simp⟩
  have hW':∀ σ:ℝ,1 < σ→ σ≤ 1+ a→ W σ≤ 1 / (σ- 1)+ A':=fun σ h1 h2 =>
    (hW σ h1 (by linarith)).trans (by linarith)
  exact ⟨3 / (a / 14)+ 3* A'+ 4* B,fun μ hμ L L₂ hL hL₂ hLW h341 =>
    qa9 hK hc hμ hBe hA' ha0 ha8 hW' hL hLW
      (qa8 hK hc hμ hBe hB hA' ha0 ha8 haA hW' hL hL₂ h341)⟩
theorem main_proof:type_of% @OMA.S_mo_461719.main:=by
  intro F _ _ _ _ hF φ
  obtain ⟨K₀,hK₀⟩:=qbf φ hF
  obtain ⟨A,ε,hε,hA⟩:=qal (F:=F) hF
  obtain ⟨Z0,hZ0e⟩:∃ Z0:ℝ,Z0=∑' I:{I:Ideal (𝓞 F) // I≠ ⊥},
      (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-(9 / 8:ℝ)):=⟨_,rfl⟩
  obtain ⟨C,hC⟩:=qba (le_max_right K₀ 1) (Real.exp_pos (-Z0)) hε
    (fun σ=>∑' I:{I:Ideal (𝓞 F) // I≠ ⊥},
      vm (I:Ideal (𝓞 F))* (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-σ)) hA
  refine ⟨C,fun m hm0 hm=>?_⟩
  have hm2:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ (2* m)=1:=fun u=>by
    rw[mul_comm,zpow_mul,hm u,one_zpow]
  obtain ⟨L,hLd,hLs⟩:=qbe φ hF m hm0 hm
  obtain ⟨L₂,hL₂d,hL₂s⟩:=qbe φ hF (2* m) (mul_ne_zero two_ne_zero hm0) hm2
  have hμ:2≤ |(m:ℝ)|:=by
    have h1:=hm (-1)
    simp only[Units.val_neg,Units.val_one,map_neg,map_one] at h1
    rcases Int.even_or_odd m with ⟨k,rfl⟩ | ho
    · have hk:k≠ 0:=by rintro rfl; simp at hm0
      have:(1:ℝ)≤ |(k:ℝ)|:=by exact_mod_cast Int.one_le_abs hk
      push_cast; rw[← two_mul,abs_mul,abs_two]; linarith
    · rw[ho.neg_one_zpow] at h1; norm_num at h1
  have hlow:∀ (n:ℤ) (hn:∀ u:(𝓞 F)ˣ,φ (algebraMap (𝓞 F) F u) ^ n=1) (L:ℂ→ ℂ)
      (hL:DifferentiableOn ℂ L {s | 1 / 2 < s.re})
      (hs:∀ s:ℂ,1 < s.re→ HasSum (qa φ n s) (L s)) (s:ℂ),s.re=9 / 8 →
      Real.exp (-Z0)≤ ‖L s‖:=fun n hn L hL hs s hs9=>by
    have key:=(ql φ hF n hn L hL hs s (by rw[hs9]; norm_num)).2.2
    rw[hs9,← hZ0e] at key
    exact key
  have hnorm:∀ (s:ℂ) (I:{I:Ideal (𝓞 F) // I≠ ⊥}),
      ‖-(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I‖ =
        vm (I:Ideal (𝓞 F))* (Ideal.absNorm (I:Ideal (𝓞 F)):ℝ) ^ (-s.re):=fun s I=>by
    have hN:=qh φ hF (I:Ideal (𝓞 F))
    have hN0:(Ideal.absNorm (I:Ideal (𝓞 F)):ℝ)≠ 0:=by
      exact_mod_cast (qbu.not.2 I.2)
    have hg:0 < ‖gen φ (I:Ideal (𝓞 F))‖:=by
      rcases (norm_nonneg (gen φ (I:Ideal (𝓞 F)))).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw[hN,← h]; ring) hN0
    have hv:0≤ vm (I:Ideal (𝓞 F)):=by
      unfold vm; split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    rw[norm_mul,norm_neg,qbq,qbp,abs_of_nonneg hv]
    congr 1
    rw[qa,lam,norm_mul,norm_zpow,norm_div,qbq,qbp,
      abs_of_pos hg,div_self hg.ne',one_zpow,one_mul,norm_cpow_eq_rpow_re_of_pos hg,hN]
    rw[show (-2* s).re=2* (-s.re) by simp <;> ring,qcj hg.le]
    norm_num
  refine ⟨L,hLd,hLs,hC (m:ℝ) hμ L L₂
    ⟨hLd,fun s h1 h2=>(hK₀ m hm0 hm L hLd hLs s h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hlow m hm L hLd hLs,fun s hs=>(ql φ hF m hm L hLd hLs s hs).1⟩
    ⟨hL₂d,fun s h1 h2=>by
      have:=hK₀ (2* m) (mul_ne_zero two_ne_zero hm0) hm2 L₂ hL₂d hL₂s s h1 h2
      push_cast at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hlow (2* m) hm2 L₂ hL₂d hL₂s,fun s hs=>(ql φ hF (2* m) hm2 L₂ hL₂d hL₂s s hs).1⟩
    (fun s hs=>by
      have hS:=(ql φ hF m hm L hLd hLs s hs).2.1
      have hsn:Summable fun I:{I:Ideal (𝓞 F) // I≠ ⊥} =>
          ‖-(vm (I:Ideal (𝓞 F)):ℂ)* qa φ m s I‖:=summable_norm_iff.2 hS.summable
      rw[← hS.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsn).trans (le_of_eq (tsum_congr fun I=>hnorm s I)))
    (fun σ γ hσ=>qbo φ hF m hm L L₂ hLd hLs hL₂d hL₂s σ γ hσ)⟩
end P5
end
end OMA.mo_461719_proof
theorem OMA.solution:type_of% @OMA.S_mo_461719.main:=@OMA.mo_461719_proof.main_proof
