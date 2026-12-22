import OMAStatements.S_mo_239173
import Mathlib

/-!
Own proof. For two simplicial subsets `S`, `T` covering `X`, the complexes of chains form a short
complex `C(S inf T) -> C(S) + C(T) -> C(X)` which is split in every degree: send a simplex of `X`
to the summand of `S` when it lies in `S` and to the one of `T` otherwise. The long exact sequence
of a short exact sequence of complexes then gives the statement. The cover of the orbifold gives a
cover of the diagonal nerve because the vertices of a simplex are all isomorphic.
For the example take one object with group of order two in every degree; the label of the edge is
a cocycle mod 2 which is nonzero on the nontrivial loop.
-/

open CategoryTheory Simplicial Opposite Limits

namespace OMA.mo_239173_proof

noncomputable section

section Chains

variable {A : AddCommGrpCat.{0}} {X Y : SSet.{0}}

/-- A map out of the chain group given on simplices. -/
def cdesc {n : ℕ} {T : AddCommGrpCat.{0}} (φ : X _⦋n⦌ → (A ⟶ T)) :
    (X.chainComplex A).X n ⟶ T :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan A n) φ

theorem ι_cdesc {n : ℕ} {T : AddCommGrpCat.{0}} (φ : X _⦋n⦌ → (A ⟶ T)) (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ cdesc φ = φ x :=
  Cofan.IsColimit.fac (X.isColimitChainComplexXCofan A n) φ x

variable (A) (S T : X.Subcomplex)

abbrev iS : (S : SSet).chainComplex A ⟶ X.chainComplex A := SSet.chainComplexMap S.ι A

abbrev lS : ((S ⊓ T : X.Subcomplex) : SSet).chainComplex A ⟶ (S : SSet).chainComplex A :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : S ⊓ T ≤ S)) A

abbrev rT : ((S ⊓ T : X.Subcomplex) : SSet).chainComplex A ⟶ (T : SSet).chainComplex A :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : S ⊓ T ≤ T)) A

theorem square : lS A S T ≫ iS A S = rT A S T ≫ iS A T := by
  have h1 : lS A S T ≫ iS A S = SSet.chainComplexMap (S ⊓ T).ι A :=
    (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj A).map_comp _ _).symm
  have h2 : rT A S T ≫ iS A T = SSet.chainComplexMap (S ⊓ T).ι A :=
    (((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj A).map_comp _ _).symm
  rw [h1, h2]

end Chains

section Generic

/-! Four complexes in a commutative square with chosen degreewise retraction and section. -/

variable {K L M N : ChainComplex AddCommGrpCat.{0} ℕ}
  (i : N ⟶ K) (j : N ⟶ L) (p : K ⟶ M) (q : L ⟶ M)

abbrev ff : N ⟶ K ⊞ L := biprod.lift i (-j)

abbrev gg : K ⊞ L ⟶ M := biprod.desc p q

theorem w (h : i ≫ p = j ≫ q) : ff i j ≫ gg p q = 0 := by
  unfold ff gg
  rw [biprod.lift_desc, Preadditive.neg_comp, h, add_neg_cancel]

theorem ffn (n : ℕ) : (ff i j).f n = i.f n ≫ (biprod.inl : K ⟶ K ⊞ L).f n -
    j.f n ≫ (biprod.inr : L ⟶ K ⊞ L).f n := by
  have h : ff i j = i ≫ biprod.inl + (-j) ≫ biprod.inr := biprod.lift_eq
  rw [h, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.neg_f_apply, Preadditive.neg_comp]
  exact (sub_eq_add_neg _ _).symm

theorem inl_gg (n : ℕ) : (biprod.inl : K ⟶ K ⊞ L).f n ≫ (gg p q).f n = p.f n :=
  HomologicalComplex.biprod_inl_desc_f _ _ _

theorem inr_gg (n : ℕ) : (biprod.inr : L ⟶ K ⊞ L).f n ≫ (gg p q).f n = q.f n :=
  HomologicalComplex.biprod_inr_desc_f _ _ _

theorem ff_snd (n : ℕ) : (ff i j).f n ≫ (biprod.snd : K ⊞ L ⟶ L).f n = -j.f n := by
  have h := HomologicalComplex.biprod_lift_snd_f i (-j) n
  rw [HomologicalComplex.neg_f_apply] at h
  exact h

theorem wn (h : i ≫ p = j ≫ q) (n : ℕ) : (ff i j).f n ≫ (gg p q).f n = 0 := by
  rw [← HomologicalComplex.comp_f, w i j p q h, HomologicalComplex.zero_f]

/-- The degreewise splitting built from a map `ρ` and a section `s`. -/
def splitn (h : i ≫ p = j ≫ q) (n : ℕ) (ρ : L.X n ⟶ N.X n) (s : M.X n ⟶ (K ⊞ L).X n)
    (h1 : j.f n ≫ ρ = -𝟙 _) (h2 : s ≫ (gg p q).f n = 𝟙 _)
    (h3 : p.f n ≫ s = (biprod.inl : K ⟶ K ⊞ L).f n)
    (h4 : ρ ≫ (ff i j).f n + q.f n ≫ s = (biprod.inr : L ⟶ K ⊞ L).f n) :
    (ShortComplex.mk ((ff i j).f n) ((gg p q).f n) (wn i j p q h n)).Splitting where
  r := (biprod.snd : K ⊞ L ⟶ L).f n ≫ ρ
  s := s
  f_r := by
    show (ff i j).f n ≫ (biprod.snd : K ⊞ L ⟶ L).f n ≫ ρ = 𝟙 _
    rw [← Category.assoc, ff_snd, Preadditive.neg_comp, h1, neg_neg]
  s_g := h2
  id := by
    show ((biprod.snd : K ⊞ L ⟶ L).f n ≫ ρ) ≫ (ff i j).f n + (gg p q).f n ≫ s = 𝟙 ((K ⊞ L).X n)
    apply HomologicalComplex.biprodX_ext_from
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        HomologicalComplex.biprod_inl_snd_f, zero_comp, zero_comp, zero_add, ← Category.assoc,
        inl_gg, h3, Category.comp_id]
    · rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        HomologicalComplex.biprod_inr_snd_f, Category.id_comp, ← Category.assoc, inr_gg, h4,
        Category.comp_id]

end Generic

section Chains2

variable (A : AddCommGrpCat.{0}) {X : SSet.{0}} (S T : X.Subcomplex)

open Classical in
/-- Minus the inclusion on simplices of `T` lying in `S`, zero on the others. -/
def rho (n : ℕ) : ((T : SSet).chainComplex A).X n ⟶
    (((S ⊓ T : X.Subcomplex) : SSet).chainComplex A).X n :=
  cdesc (fun x => if h : x.1 ∈ S.obj (op ⦋n⦌) then
    -((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex (⟨x.1, h, x.2⟩ :
      ((S ⊓ T : X.Subcomplex) : SSet) _⦋n⦌) else 0)

open Classical in
/-- The section. -/
def sec (hc : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), x ∈ S.obj n ∨ x ∈ T.obj n) (n : ℕ) :
    (X.chainComplex A).X n ⟶ ((S : SSet).chainComplex A ⊞ (T : SSet).chainComplex A).X n :=
  cdesc (fun x => if h : x ∈ S.obj (op ⦋n⦌) then
      (S : SSet).ιChainComplex (⟨x, h⟩ : (S : SSet) _⦋n⦌) ≫
        (biprod.inl : (S : SSet).chainComplex A ⟶ _ ⊞ (T : SSet).chainComplex A).f n
    else (T : SSet).ιChainComplex (⟨x, (hc _ x).resolve_left h⟩ : (T : SSet) _⦋n⦌) ≫
        (biprod.inr : (T : SSet).chainComplex A ⟶ (S : SSet).chainComplex A ⊞ _).f n)

theorem iS_ι (n : ℕ) (x : (S : SSet) _⦋n⦌) :
    (S : SSet).ιChainComplex x ≫ (iS A S).f n = X.ιChainComplex x.1 :=
  SSet.ι_chainComplexMap_f _ _ _ A x

theorem lS_ι (n : ℕ) (x : ((S ⊓ T : X.Subcomplex) : SSet) _⦋n⦌) :
    ((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex x ≫ (lS A S T).f n =
      (S : SSet).ιChainComplex (⟨x.1, x.2.1⟩ : (S : SSet) _⦋n⦌) :=
  SSet.ι_chainComplexMap_f _ _ _ A x

theorem rT_ι (n : ℕ) (x : ((S ⊓ T : X.Subcomplex) : SSet) _⦋n⦌) :
    ((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex x ≫ (rT A S T).f n =
      (T : SSet).ιChainComplex (⟨x.1, x.2.2⟩ : (T : SSet) _⦋n⦌) :=
  SSet.ι_chainComplexMap_f _ _ _ A x

theorem rho_ι (n : ℕ) (x : (T : SSet) _⦋n⦌) (h : x.1 ∈ S.obj (op ⦋n⦌)) :
    (T : SSet).ιChainComplex x ≫ rho A S T n =
      -((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex (⟨x.1, h, x.2⟩ :
        ((S ⊓ T : X.Subcomplex) : SSet) _⦋n⦌) := by
  unfold rho
  rw [ι_cdesc, dif_pos h]

theorem rho_ι' (n : ℕ) (x : (T : SSet) _⦋n⦌) (h : x.1 ∉ S.obj (op ⦋n⦌)) :
    (T : SSet).ιChainComplex x ≫ rho A S T n = 0 := by
  unfold rho
  rw [ι_cdesc, dif_neg h]

variable (hc : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj n), x ∈ S.obj n ∨ x ∈ T.obj n)

theorem sec_ι (n : ℕ) (x : X _⦋n⦌) (h : x ∈ S.obj (op ⦋n⦌)) :
    X.ιChainComplex x ≫ sec A S T hc n =
      (S : SSet).ιChainComplex (⟨x, h⟩ : (S : SSet) _⦋n⦌) ≫
        (biprod.inl : (S : SSet).chainComplex A ⟶ _ ⊞ (T : SSet).chainComplex A).f n := by
  unfold sec
  rw [ι_cdesc, dif_pos h]

theorem sec_ι' (n : ℕ) (x : X _⦋n⦌) (h : x ∉ S.obj (op ⦋n⦌)) (h' : x ∈ T.obj (op ⦋n⦌)) :
    X.ιChainComplex x ≫ sec A S T hc n =
      (T : SSet).ιChainComplex (⟨x, h'⟩ : (T : SSet) _⦋n⦌) ≫
        (biprod.inr : (T : SSet).chainComplex A ⟶ (S : SSet).chainComplex A ⊞ _).f n := by
  unfold sec
  rw [ι_cdesc, dif_neg h]

theorem nsa {P : Type} [AddCommGroup P] {a b c d : P} (h1 : a = c) (h2 : b = d) :
    -(a - b) + c = d := by
  rw [h1, h2]
  abel

theorem r1 (n : ℕ) : (rT A S T).f n ≫ rho A S T n = -𝟙 _ := by
  refine SSet.chainComplex_hom_ext (fun x => ?_)
  rw [← Category.assoc, rT_ι]
  have e : ((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex (R := A) x ≫ (-𝟙 _) =
      -((S ⊓ T : X.Subcomplex) : SSet).ιChainComplex x := by
    rw [Preadditive.comp_neg, Category.comp_id]
  exact (rho_ι A S T n (⟨x.1, x.2.2⟩ : (T : SSet) _⦋n⦌) x.2.1).trans e.symm

theorem r2 (n : ℕ) : sec A S T hc n ≫ (gg (iS A S) (iS A T)).f n = 𝟙 _ := by
  refine SSet.chainComplex_hom_ext (fun x => ?_)
  rw [← Category.assoc, Category.comp_id]
  by_cases h : x ∈ S.obj (op ⦋n⦌)
  · rw [sec_ι A S T hc n x h, Category.assoc, inl_gg]
    exact iS_ι A S n ⟨x, h⟩
  · rw [sec_ι' A S T hc n x h ((hc _ x).resolve_left h), Category.assoc, inr_gg]
    exact iS_ι A T n ⟨x, (hc _ x).resolve_left h⟩

theorem r3 (n : ℕ) : (iS A S).f n ≫ sec A S T hc n =
    (biprod.inl : (S : SSet).chainComplex A ⟶ _ ⊞ (T : SSet).chainComplex A).f n := by
  refine SSet.chainComplex_hom_ext (fun x => ?_)
  rw [← Category.assoc, iS_ι, sec_ι A S T hc n x.1 x.2]
  rfl

theorem r4 (n : ℕ) : rho A S T n ≫ (ff (lS A S T) (rT A S T)).f n + (iS A T).f n ≫ sec A S T hc n =
    (biprod.inr : (T : SSet).chainComplex A ⟶ (S : SSet).chainComplex A ⊞ _).f n := by
  refine SSet.chainComplex_hom_ext (fun x => ?_)
  rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, iS_ι]
  by_cases h : x.1 ∈ S.obj (op ⦋n⦌)
  · rw [rho_ι A S T n x h, sec_ι A S T hc n x.1 h, Preadditive.neg_comp, ffn,
      Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
    refine nsa ?_ ?_
    · exact congrArg (fun z => z ≫
        (biprod.inl : (S : SSet).chainComplex A ⟶ _ ⊞ (T : SSet).chainComplex A).f n)
        (lS_ι A S T n ⟨x.1, h, x.2⟩)
    · exact congrArg (fun z => z ≫
        (biprod.inr : (T : SSet).chainComplex A ⟶ (S : SSet).chainComplex A ⊞ _).f n)
        (rT_ι A S T n ⟨x.1, h, x.2⟩)
  · rw [rho_ι' A S T n x h, sec_ι' A S T hc n x.1 h x.2, zero_comp, zero_add]
    rfl

include hc in
theorem shortExact : (ShortComplex.mk (ff (lS A S T) (rT A S T)) (gg (iS A S) (iS A T))
    (w _ _ _ _ (square A S T))).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n => (splitn (lS A S T) (rT A S T) (iS A S) (iS A T) (square A S T) n (rho A S T n)
      (sec A S T hc n) (r1 A S T n) (r2 A S T hc n) (r3 A S T hc n) (r4 A S T hc n)).shortExact)

end Chains2

section Elements

variable {K L M : ChainComplex AddCommGrpCat.{0} ℕ}

/-- The map in homology as a homomorphism of groups. -/
def hm (φ : K ⟶ L) (n : ℕ) : K.homology n →+ L.homology n :=
  (HomologicalComplex.homologyMap φ n).hom

theorem hm_comp (φ : K ⟶ L) (ψ : L ⟶ M) (n : ℕ) (x : K.homology n) :
    hm (φ ≫ ψ) n x = hm ψ n (hm φ n x) := by
  unfold hm
  rw [HomologicalComplex.homologyMap_comp]
  rfl

theorem hm_add (φ ψ : K ⟶ L) (n : ℕ) (x : K.homology n) :
    hm (φ + ψ) n x = hm φ n x + hm ψ n x := by
  unfold hm
  rw [HomologicalComplex.homologyMap_add]
  rfl

theorem hm_neg (φ : K ⟶ L) (n : ℕ) (x : K.homology n) : hm (-φ) n x = -hm φ n x := by
  unfold hm
  rw [HomologicalComplex.homologyMap_neg]
  rfl

theorem hm_id (n : ℕ) (x : K.homology n) : hm (𝟙 K) n x = x := by
  unfold hm
  rw [HomologicalComplex.homologyMap_id]
  rfl

theorem hm_zero (n : ℕ) (x : K.homology n) : hm (0 : K ⟶ L) n x = 0 := by
  unfold hm
  rw [HomologicalComplex.homologyMap_zero]
  rfl

theorem hm_split (n : ℕ) (y : (K ⊞ L).homology n) :
    y = hm biprod.inl n (hm biprod.fst n y) + hm biprod.inr n (hm biprod.snd n y) := by
  rw [← hm_comp, ← hm_comp, ← hm_add, biprod.total, hm_id]

end Elements

section Sequence

variable {K L M N : ChainComplex AddCommGrpCat.{0} ℕ}
  (i : N ⟶ K) (j : N ⟶ L) (p : K ⟶ M) (q : L ⟶ M) (h : i ≫ p = j ≫ q)
  (hE : (ShortComplex.mk (ff i j) (gg p q) (w i j p q h)).ShortExact)

theorem ff_fst (n : ℕ) (c : N.homology n) : hm biprod.fst n (hm (ff i j) n c) = hm i n c := by
  rw [← hm_comp]
  exact congrArg (fun φ => hm φ n c) (biprod.lift_fst _ _)

theorem ff_snd' (n : ℕ) (c : N.homology n) : hm biprod.snd n (hm (ff i j) n c) = -hm j n c := by
  rw [← hm_comp, ← hm_neg]
  exact congrArg (fun φ => hm φ n c) (biprod.lift_snd _ _)

theorem gg_inl (n : ℕ) (a : K.homology n) : hm (gg p q) n (hm biprod.inl n a) = hm p n a := by
  rw [← hm_comp]
  exact congrArg (fun φ => hm φ n a) (biprod.inl_desc _ _)

theorem gg_inr (n : ℕ) (b : L.homology n) : hm (gg p q) n (hm biprod.inr n b) = hm q n b := by
  rw [← hm_comp]
  exact congrArg (fun φ => hm φ n b) (biprod.inr_desc _ _)

theorem gg_split (n : ℕ) (y : (K ⊞ L).homology n) :
    hm (gg p q) n y = hm p n (hm biprod.fst n y) + hm q n (hm biprod.snd n y) := by
  conv_lhs => rw [hm_split n y]
  rw [map_add, gg_inl, gg_inr]

theorem fst_inl (n : ℕ) (a : K.homology n) :
    hm (biprod.fst : K ⊞ L ⟶ K) n (hm biprod.inl n a) = a := by
  rw [← hm_comp, biprod.inl_fst, hm_id]

theorem fst_inr (n : ℕ) (b : L.homology n) :
    hm (biprod.fst : K ⊞ L ⟶ K) n (hm biprod.inr n b) = 0 := by
  rw [← hm_comp, biprod.inr_fst, hm_zero]

theorem snd_inl (n : ℕ) (a : K.homology n) :
    hm (biprod.snd : K ⊞ L ⟶ L) n (hm biprod.inl n a) = 0 := by
  rw [← hm_comp, biprod.inl_snd, hm_zero]

theorem snd_inr (n : ℕ) (b : L.homology n) :
    hm (biprod.snd : K ⊞ L ⟶ L) n (hm biprod.inr n b) = b := by
  rw [← hm_comp, biprod.inr_snd, hm_id]

theorem rel (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl

/-- The connecting homomorphism. -/
def del (n : ℕ) : M.homology (n + 1) ⟶ N.homology n := hE.δ (n + 1) n (rel n)

include hE in
theorem at2 (n : ℕ) (y : (K ⊞ L).homology n) (hy : hm (gg p q) n y = 0) :
    ∃ c : N.homology n, hm (ff i j) n c = y :=
  (ShortComplex.ab_exact_iff _).1 (hE.homology_exact₂ n) y hy

theorem at3 (n : ℕ) (x : M.homology (n + 1)) (hx : (del i j p q h hE n).hom x = 0) :
    ∃ y : (K ⊞ L).homology (n + 1), hm (gg p q) (n + 1) y = x :=
  (ShortComplex.ab_exact_iff _).1 (hE.homology_exact₃ (n + 1) n (rel n)) x hx

theorem at1 (n : ℕ) (c : N.homology n) (hc : hm (ff i j) n c = 0) :
    ∃ x : M.homology (n + 1), (del i j p q h hE n).hom x = c :=
  (ShortComplex.ab_exact_iff _).1 (hE.homology_exact₁ (n + 1) n (rel n)) c hc

theorem del_gg (n : ℕ) (y : (K ⊞ L).homology (n + 1)) :
    (del i j p q h hE n).hom (hm (gg p q) (n + 1) y) = 0 :=
  congrArg (fun φ => φ.hom y) (hE.comp_δ (n + 1) n (rel n))

theorem ff_del (n : ℕ) (x : M.homology (n + 1)) :
    hm (ff i j) n ((del i j p q h hE n).hom x) = 0 :=
  congrArg (fun φ => φ.hom x) (hE.δ_comp (n + 1) n (rel n))

include hE in
theorem ex2 (n : ℕ) (a : K.homology n) (b : L.homology n) :
    hm p n a = hm q n b ↔ ∃ c, hm i n c = a ∧ hm j n c = b := by
  constructor
  · intro hab
    have hy : hm (gg p q) n (hm biprod.inl n a + hm biprod.inr n (-b)) = 0 := by
      rw [map_add, gg_inl, gg_inr, map_neg, hab, add_neg_cancel]
    obtain ⟨c, hcc⟩ := at2 i j p q h hE n _ hy
    refine ⟨c, ?_, ?_⟩
    · rw [← ff_fst i j, hcc, map_add, fst_inl, fst_inr, add_zero]
    · have h2 := ff_snd' i j n c
      rw [hcc, map_add, snd_inl, snd_inr, zero_add] at h2
      exact (neg_injective h2).symm
  · rintro ⟨c, rfl, rfl⟩
    rw [← hm_comp, ← hm_comp, h]

theorem ex3 (n : ℕ) (x : M.homology (n + 1)) :
    (del i j p q h hE n).hom x = 0 ↔ ∃ a b, x = hm p (n + 1) a + hm q (n + 1) b := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := at3 i j p q h hE n x hx
    refine ⟨hm biprod.fst (n + 1) y, hm biprod.snd (n + 1) y, ?_⟩
    rw [← gg_split, hy]
  · rintro ⟨a, b, rfl⟩
    rw [← gg_inl p q, ← gg_inr p q, ← map_add]
    exact del_gg i j p q h hE n _

theorem ex1 (n : ℕ) (c : N.homology n) :
    (hm i n c = 0 ∧ hm j n c = 0) ↔ ∃ x, (del i j p q h hE n).hom x = c := by
  constructor
  · rintro ⟨h1, h2⟩
    refine at1 i j p q h hE n c ?_
    rw [hm_split n (hm (ff i j) n c), ff_fst, ff_snd', h1, h2, neg_zero, map_zero, map_zero,
      add_zero]
  · rintro ⟨x, rfl⟩
    have h0 := ff_del i j p q h hE n x
    refine ⟨?_, ?_⟩
    · rw [← ff_fst i j, h0, map_zero]
    · have h2 := ff_snd' i j n ((del i j p q h hE n).hom x)
      rw [h0, map_zero] at h2
      exact neg_eq_zero.1 h2.symm

include hE in
theorem ex0 (x : M.homology 0) : ∃ a b, x = hm p 0 a + hm q 0 b := by
  have hg : Epi (gg p q) := hE.epi_g
  have hg0 : Epi ((gg p q).f 0) := inferInstance
  have hE0 : Epi (HomologicalComplex.homologyMap (gg p q) 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0
      (fun j h => Nat.succ_ne_zero j h)
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hE0 x
  have hy' : hm (gg p q) 0 y = x := hy
  refine ⟨hm biprod.fst 0 y, hm biprod.snd 0 y, ?_⟩
  rw [← gg_split, hy']

end Sequence

open OMA.S_mo_239173

theorem cover {G : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0}} (U V : Suborbifold G)
    (h : ∀ n (x : G.obj n), x ∈ U.carrier n ∨ x ∈ V.carrier n)
    (n : SimplexCategoryᵒᵖ) (s : (classifyingSpace G).obj n) :
    s ∈ U.space.obj n ∨ s ∈ V.space.obj n := by
  have key : ∀ i j : Fin (n.unop.len + 1), Nonempty (vertex s i ⟶ vertex s j) := by
    intro i j
    let F : ComposableArrows (G.obj n) n.unop.len := s
    have h0 : ∀ k : Fin (n.unop.len + 1), F.obj 0 ⟶ F.obj k :=
      fun k => F.map (homOfLE (Fin.zero_le k))
    exact ⟨Groupoid.inv (h0 i) ≫ h0 j⟩
  rcases h n (vertex s 0) with h0 | h0
  · exact Or.inl (fun i => U.iso_mem n _ _ (key 0 i) h0)
  · exact Or.inr (fun i => V.iso_mem n _ _ (key 0 i) h0)

section Example

/-- One object with a group of order two, in every degree. -/
def G2 : SimplexCategoryᵒᵖ ⥤ Grpd.{0, 0} :=
  (Functor.const _).obj (Grpd.of (SingleObj (Multiplicative (ZMod 2))))

abbrev B : SSet.{0} := classifyingSpace G2

/-- The label of the arrow between two vertices of a simplex. -/
def lab {n : ℕ} (s : B _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) : ZMod 2 :=
  Multiplicative.toAdd (show Multiplicative (ZMod 2) from
    (show ComposableArrows (SingleObj (Multiplicative (ZMod 2))) n from s).map (homOfLE h))

theorem lab_add {n : ℕ} (s : B _⦋n⦌) (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k) :
    lab s i k (h.trans h') = lab s i j h + lab s j k h' := by
  have e := (show ComposableArrows (SingleObj (Multiplicative (ZMod 2))) n from s).map_comp
    (homOfLE h) (homOfLE h')
  exact (congrArg (fun z : Multiplicative (ZMod 2) => Multiplicative.toAdd z) e).trans
    (add_comm _ _)

theorem lab_δ {n : ℕ} (s : B _⦋n + 1⦌) (k : Fin (n + 2)) (i j : Fin (n + 1)) (h : i ≤ j) :
    lab (B.δ k s) i j h = lab s (k.succAbove i) (k.succAbove j)
      ((Fin.strictMono_succAbove k).monotone h) := rfl

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- The mod 2 cocycle. -/
def phi : (B.chainComplex Z).X 1 ⟶ AddCommGrpCat.of (ZMod 2) :=
  cdesc (fun s => AddCommGrpCat.ofHom (zmultiplesHom (ZMod 2) (lab s 0 1 (Fin.zero_le 1))))

theorem d_phi : (B.chainComplex Z).d 2 1 ≫ phi = 0 := by
  refine SSet.chainComplex_hom_ext (fun s => ?_)
  have e : B.ιChainComplex (R := Z) s ≫ (B.chainComplex Z).d 2 1 =
      ∑ i : Fin 3, (-1 : ℤ) ^ i.val • B.ιChainComplex (R := Z) (B.δ i s) :=
    SSet.ιChainComplex_d _ _ _
  rw [← Category.assoc, e, Fin.sum_univ_three, comp_zero]
  have h3 : lab s 0 2 (Fin.zero_le 2) = lab s 0 1 (Fin.zero_le 1) + lab s 1 2 (by decide) :=
    lab_add s 0 1 2 _ _
  have hd0 : lab (B.δ 0 s) 0 1 (Fin.zero_le 1) = lab s 1 2 (by decide) := lab_δ s 0 0 1 _
  have hd1 : lab (B.δ 1 s) 0 1 (Fin.zero_le 1) = lab s 0 2 (Fin.zero_le 2) := lab_δ s 1 0 1 _
  have hd2 : lab (B.δ 2 s) 0 1 (Fin.zero_le 1) = lab s 0 1 (Fin.zero_le 1) := lab_δ s 2 0 1 _
  simp only [Preadditive.add_comp, Preadditive.zsmul_comp]
  unfold phi
  rw [ι_cdesc, ι_cdesc, ι_cdesc, hd0, hd1, hd2, h3]
  have key : ∀ a b : ZMod 2, b + (b + a) + a = 0 := by decide
  ext
  simp
  exact key _ _

/-- The nontrivial loop. -/
def loop : B _⦋1⦌ :=
  (show ComposableArrows (SingleObj (Multiplicative (ZMod 2))) 1 from
    ComposableArrows.mk₁ (X₀ := SingleObj.star _) (X₁ := SingleObj.star _)
      (show SingleObj.star _ ⟶ SingleObj.star _ from Multiplicative.ofAdd (1 : ZMod 2)))

theorem lab_loop : lab loop 0 1 (Fin.zero_le 1) = 1 := rfl

theorem loop_cycle : B.ιChainComplex (R := Z) loop ≫ (B.chainComplex Z).d 1 0 = 0 := by
  have e : B.ιChainComplex (R := Z) loop ≫ (B.chainComplex Z).d 1 0 =
      ∑ i : Fin 2, (-1 : ℤ) ^ i.val • B.ιChainComplex (R := Z) (B.δ i loop) :=
    SSet.ιChainComplex_d _ _ _
  have h0 : B.δ 0 loop = B.δ 1 loop := by
    refine ComposableArrows.ext₀ (C := SingleObj (Multiplicative (ZMod 2))) ?_
    exact Subsingleton.elim (α := Unit) _ _
  rw [e, Fin.sum_univ_two, h0]
  simp

theorem example_ne : ∃ c : H B Z 1, c ≠ 0 := by
  let K := B.chainComplex Z
  let z := K.liftCycles (B.ιChainComplex (R := Z) loop) 0 (by simp) loop_cycle
  let q := K.descOpcycles phi 2 (by simp) d_phi
  have e : (z ≫ K.homologyπ 1) ≫ K.homologyι 1 ≫ q = B.ιChainComplex (R := Z) loop ≫ phi := by
    rw [Category.assoc, ← Category.assoc (K.homologyπ 1), HomologicalComplex.homology_π_ι,
      Category.assoc, HomologicalComplex.p_descOpcycles, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  refine ⟨(z ≫ K.homologyπ 1).hom (1 : ℤ), fun h => ?_⟩
  have e1 : ((z ≫ K.homologyπ 1) ≫ K.homologyι 1 ≫ q).hom (1 : ℤ) = 0 := by
    have : ((z ≫ K.homologyπ 1) ≫ K.homologyι 1 ≫ q).hom (1 : ℤ) =
        (K.homologyι 1 ≫ q).hom ((z ≫ K.homologyπ 1).hom (1 : ℤ)) := rfl
    rw [this, h, map_zero]
  rw [e] at e1
  have e2 : B.ιChainComplex (R := Z) loop ≫ phi =
      AddCommGrpCat.ofHom (zmultiplesHom (ZMod 2) (lab loop 0 1 (Fin.zero_le 1))) := ι_cdesc _ _
  rw [e2, lab_loop] at e1
  have e3 : (1 : ℤ) • (1 : ZMod 2) = 0 := e1
  rw [one_zsmul] at e3
  exact one_ne_zero e3

end Example

end

end OMA.mo_239173_proof

theorem OMA.solution : type_of% @OMA.S_mo_239173.main := by
  refine ⟨?_, ?_⟩
  · intro G U V h A
    have hs := OMA.mo_239173_proof.square A U.space V.space
    have hE := OMA.mo_239173_proof.shortExact A U.space V.space
      (OMA.mo_239173_proof.cover U V h)
    exact ⟨OMA.mo_239173_proof.del _ _ _ _ hs hE, OMA.mo_239173_proof.ex2 _ _ _ _ hs hE,
      OMA.mo_239173_proof.ex3 _ _ _ _ hs hE, OMA.mo_239173_proof.ex1 _ _ _ _ hs hE,
      OMA.mo_239173_proof.ex0 _ _ _ _ hs hE⟩
  · refine ⟨OMA.mo_239173_proof.G2, fun n =>
      ⟨CategoryTheory.SingleObj.star (Multiplicative (ZMod 2))⟩, fun n x y => ?_,
      fun n x y => ?_, OMA.mo_239173_proof.example_ne⟩
    · exact Nonempty.intro (α := x ⟶ y) (1 : Multiplicative (ZMod 2))
    · exact (inferInstance : Finite (Multiplicative (ZMod 2)))
