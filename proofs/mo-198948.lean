import OMAStatements.S_mo_198948

namespace P198948
open OMA.S_mo_198948
open scoped TensorProduct


theorem d_one.{v} {k : Type v} [CommRing k] {R : Type v} [Ring R] [Algebra k R]
    (dR : DGAlg k R) : dR.d 1 = 0 := by
  have h := dR.leibniz (n := 0) dR.one_mem (1 : R)
  simp only [mul_one, Int.negOnePow_zero, one_smul, one_mul] at h
  have h2 : dR.d 1 + dR.d 1 = dR.d 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

def cyc.{v} {k : Type v} [CommRing k] {R : Type v} [Ring R] [Algebra k R]
    (dR : DGAlg k R) : Subalgebra k R where
  carrier := {r | r ∈ dR.deg 0 ∧ dR.d r = 0}
  mul_mem' := by
    intro a b ha hb
    show a * b ∈ dR.deg 0 ∧ dR.d (a * b) = 0
    refine ⟨?_, ?_⟩
    · have := dR.mul_mem ha.1 hb.1
      simpa using this
    · rw [dR.leibniz ha.1 b, ha.2, hb.2]
      simp
  one_mem' := ⟨dR.one_mem, d_one dR⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ c dR.one_mem, by rw [map_smul, d_one dR, smul_zero]⟩

theorem mem_cyc.{v} {k : Type v} [CommRing k] {R : Type v} [Ring R] [Algebra k R]
    {dR : DGAlg k R} {r : R} : r ∈ cyc dR ↔ r ∈ dR.deg 0 ∧ dR.d r = 0 := Iff.rfl

theorem cof_of_llp.{v} {k : Type v} [CommRing k] (A : Type v) [Ring A] [Algebra k A]
    (h : HasLLPAgainstSurj k A) : IsCofibrant (degZero k A) := by
  intro R S iR aR iS aS dR dS f hf g hg
  obtain ⟨hdg, hsurj, hH, -⟩ := hf
  have hfZ : ∀ x : cyc dR, (f.comp (cyc dR).val) x ∈ cyc dS := fun x =>
    mem_cyc.2 ⟨hdg.1 0 x (mem_cyc.1 x.2).1, by
      show dS.d (f x) = 0
      rw [← hdg.2, (mem_cyc.1 x.2).2, map_zero]⟩
  let fZ : cyc dR →ₐ[k] cyc dS := (f.comp (cyc dR).val).codRestrict (cyc dS) hfZ
  have hfZs : Function.Surjective fZ := by
    intro s
    obtain ⟨hs0, hs1⟩ := mem_cyc.1 s.2
    obtain ⟨r, hr0, hr1, t, ht, hrt⟩ := hH 0 s hs0 hs1
    obtain ⟨t', ht', htt⟩ := hsurj (0 + 1) t ht
    refine ⟨⟨r - dR.d t', mem_cyc.2 ⟨?_, ?_⟩⟩, ?_⟩
    · exact Submodule.sub_mem _ hr0 (dR.d_mem ht')
    · rw [map_sub, hr1, dR.d_d, sub_zero]
    · apply Subtype.ext
      show f (r - dR.d t') = (s : S)
      rw [map_sub, hdg.2, htt, hrt, add_sub_cancel_right]
  have hgZ : ∀ a : A, g a ∈ cyc dS := fun a =>
    mem_cyc.2 ⟨hg.1 0 a (by simp [degZero]), by rw [← hg.2]; simp [degZero]⟩
  let gZ : A →ₐ[k] cyc dS := g.codRestrict (cyc dS) hgZ
  obtain ⟨hZ, hhZ⟩ := h fZ hfZs gZ
  refine ⟨(cyc dR).val.comp hZ, ⟨?_, ?_⟩, ?_⟩
  · intro n a ha
    by_cases hn : n = 0
    · subst hn
      exact (mem_cyc.1 (hZ a).2).1
    · have : a = 0 := by simpa [degZero, hn] using ha
      subst this
      simp
  · intro a
    have h0 : (degZero k A).d a = 0 := by simp [degZero]
    rw [h0, map_zero]
    exact ((mem_cyc.1 (hZ a).2).2).symm
  · apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (AlgHom.congr_fun hhZ a)


def cone.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : Subalgebra k (Matrix (Fin 2) (Fin 2) R) where
  carrier := {M | M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ f (M 0 1) = 0}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    show (a * b) 1 0 = 0 ∧ (a * b) 0 0 = (a * b) 1 1 ∧ f ((a * b) 0 1) = 0
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb1, ha2, hb2]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, ha3, hb3]
  one_mem' := by
    show (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (1 : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (1 : Matrix (Fin 2) (Fin 2) R) 1 1 ∧ f ((1 : Matrix (Fin 2) (Fin 2) R) 0 1) = 0
    simp [Matrix.one_apply]
  add_mem' := by
    intro a b ha hb
    obtain ⟨ha1, ha2, ha3⟩ := ha
    obtain ⟨hb1, hb2, hb3⟩ := hb
    show (a + b) 1 0 = 0 ∧ (a + b) 0 0 = (a + b) 1 1 ∧ f ((a + b) 0 1) = 0
    simp [ha1, hb1, ha2, hb2, ha3, hb3]
  zero_mem' := by
    show (0 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 ∧ (0 : Matrix (Fin 2) (Fin 2) R) 0 0 =
      (0 : Matrix (Fin 2) (Fin 2) R) 1 1 ∧ f ((0 : Matrix (Fin 2) (Fin 2) R) 0 1) = 0
    simp
  algebraMap_mem' := by
    intro c
    show (algebraMap k (Matrix (Fin 2) (Fin 2) R) c) 1 0 = 0 ∧
      (algebraMap k (Matrix (Fin 2) (Fin 2) R) c) 0 0 =
        (algebraMap k (Matrix (Fin 2) (Fin 2) R) c) 1 1 ∧
      f ((algebraMap k (Matrix (Fin 2) (Fin 2) R) c) 0 1) = 0
    simp [Matrix.algebraMap_matrix_apply]

theorem mem_cone.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ cone f ↔ M 1 0 = 0 ∧ M 0 0 = M 1 1 ∧ f (M 0 1) = 0 := Iff.rfl

theorem cext.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) {x y : cone f}
    (h00 : x.1 0 0 = y.1 0 0) (h01 : x.1 0 1 = y.1 0 1) : x = y := by
  obtain ⟨hx1, hx2, -⟩ := (mem_cone f).1 x.2
  obtain ⟨hy1, hy2, -⟩ := (mem_cone f).1 y.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact hx1.trans hy1.symm
  · exact hx2.symm.trans (h00.trans hy2)

def e01.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : cone f →ₗ[k] R where
  toFun x := x.1 0 1
  map_add' x y := by first | rfl | simp
  map_smul' c x := by first | rfl | simp

def e00.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : cone f →ₗ[k] R where
  toFun x := x.1 0 0
  map_add' x y := by first | rfl | simp
  map_smul' c x := by first | rfl | simp

theorem e01_apply.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (x : cone f) : e01 f x = x.1 0 1 := rfl

theorem e00_apply.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (x : cone f) : e00 f x = x.1 0 0 := rfl

def cdeg.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (n : ℤ) : Submodule k (cone f) :=
  if n = 0 then LinearMap.ker (e01 f) else if n = 1 then LinearMap.ker (e00 f) else ⊥

theorem mem_cdeg0.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) {x : cone f} : x ∈ cdeg f 0 ↔ x.1 0 1 = 0 := by
  simp [cdeg, LinearMap.mem_ker, e01_apply]

theorem mem_cdeg1.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) {x : cone f} : x ∈ cdeg f 1 ↔ x.1 0 0 = 0 := by
  simp [cdeg, LinearMap.mem_ker, e00_apply]

theorem mem_cdeg_other.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R]
    [Ring S] [Algebra k S] (f : R →ₐ[k] S) {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) {x : cone f} :
    x ∈ cdeg f n ↔ x = 0 := by
  simp [cdeg, h0, h1]

def cd.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : cone f →ₗ[k] cone f where
  toFun x := ⟨Matrix.diagonal (fun _ => x.1 0 1), (mem_cone f).2 ⟨by simp, by simp, by simp⟩⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply]

theorem cd_apply.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (x : cone f) :
    (cd f x).1 = Matrix.diagonal (fun _ => x.1 0 1) := rfl

theorem disj01.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : Disjoint (cdeg f 0) (cdeg f 1) := by
  rw [Submodule.disjoint_def]
  intro x h0 h1
  rw [mem_cdeg0 f] at h0
  rw [mem_cdeg1 f] at h1
  apply cext f
  · simpa using h1
  · simpa using h0

def cdg.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : DGAlg k (cone f) where
  deg := cdeg f
  isInternal := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      rcases eq_or_ne i 0 with rfl | hi0
      · have hle : (⨆ (j : ℤ) (_ : j ≠ 0), cdeg f j) ≤ cdeg f 1 := by
          refine iSup₂_le fun j hj => ?_
          rcases eq_or_ne j 1 with rfl | hj1
          · exact le_rfl
          · simp [cdeg, hj, hj1]
        exact Disjoint.mono_right hle (disj01 f)
      · rcases eq_or_ne i 1 with rfl | hi1
        · have hle : (⨆ (j : ℤ) (_ : j ≠ 1), cdeg f j) ≤ cdeg f 0 := by
            refine iSup₂_le fun j hj => ?_
            rcases eq_or_ne j 0 with rfl | hj0
            · exact le_rfl
            · simp [cdeg, hj, hj0]
          exact Disjoint.mono_right hle (disj01 f).symm
        · simp [cdeg, hi0, hi1]
    · rw [eq_top_iff]
      intro x _
      have hx := (mem_cone f).1 x.2
      let a : cone f := ⟨Matrix.diagonal (fun _ => x.1 0 0),
        (mem_cone f).2 ⟨by simp, by simp, by simp⟩⟩
      let b : cone f := ⟨Matrix.of ![![0, x.1 0 1], ![0, 0]],
        (mem_cone f).2 ⟨by simp, by simp, by simpa using hx.2.2⟩⟩
      have hab : x = a + b := cext f (by simp [a, b]) (by simp [a, b])
      rw [hab]
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem 0 ((mem_cdeg0 f).2 (by simp [a])))
        (Submodule.mem_iSup_of_mem 1 ((mem_cdeg1 f).2 (by simp [b])))
  one_mem := (mem_cdeg0 f).2 (by simp)
  mul_mem := by
    intro m n a b ha hb
    have hA := (mem_cone f).1 a.2
    have hB := (mem_cone f).1 b.2
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_ne n 0 with rfl | hn0
      · rw [zero_add, mem_cdeg0 f]
        rw [mem_cdeg0 f] at ha hb
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [zero_add, mem_cdeg1 f]
          rw [mem_cdeg0 f] at ha
          rw [mem_cdeg1 f] at hb
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
        · rw [mem_cdeg_other f hn0 hn1] at hb
          subst hb
          simp
    · rcases eq_or_ne m 1 with rfl | hm1
      · rcases eq_or_ne n 0 with rfl | hn0
        · rw [add_zero, mem_cdeg1 f]
          rw [mem_cdeg1 f] at ha
          simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hB.1]
        · rcases eq_or_ne n 1 with rfl | hn1
          · rw [mem_cdeg1 f] at ha hb
            have hb11 : b.1 1 1 = 0 := hB.2.1.symm.trans hb
            have hab : a * b = 0 := cext f
              (by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hB.1])
              (by simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb11])
            rw [hab]
            exact Submodule.zero_mem _
          · rw [mem_cdeg_other f hn0 hn1] at hb
            subst hb
            simp
      · rw [mem_cdeg_other f hm0 hm1] at ha
        subst ha
        simp
  d := cd f
  d_mem := by
    intro n a ha
    by_cases hn : n = 0
    · subst hn
      rw [mem_cdeg0 f]
      simp [cd_apply]
    · have h01 : a.1 0 1 = 0 := by
        by_cases hn1 : n + 1 = 0
        · rw [hn1, mem_cdeg0 f] at ha
          exact ha
        · have hn2 : n + 1 ≠ 1 := fun h => hn (by omega)
          rw [mem_cdeg_other f hn1 hn2] at ha
          subst ha
          simp
      have h : cd f a = 0 := cext f (by simp [cd_apply, h01]) (by simp [cd_apply])
      rw [h]
      exact Submodule.zero_mem _
  d_d := by
    intro a
    exact cext f (by simp [cd_apply]) (by simp [cd_apply])
  leibniz := by
    intro n a ha b
    have hB := (mem_cone f).1 b.2
    have hA := (mem_cone f).1 a.2
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [mem_cdeg0 f] at ha
      rw [Int.negOnePow_zero, one_smul]
      apply cext f
      · simp [cd_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ha, hB.1]
      · simp [cd_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ha, hB.1]
    · rcases eq_or_ne n 1 with rfl | hn1
      · rw [mem_cdeg1 f] at ha
        rw [Int.negOnePow_one, Units.neg_smul, one_smul]
        apply cext f
        · simp [cd_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ha, hB.1,
            hB.2.1]
        · simp [cd_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, ha, hB.1]
      · have h : a = 0 := by rwa [mem_cdeg_other f hn0 hn1] at ha
        subst h
        simp only [zero_mul, map_zero, zero_add]
        first
          | simp [Units.smul_def]
          | exact cext f (by simp [Units.smul_def]) (by simp [Units.smul_def])
          | exact (smul_zero (n.negOnePow : ℤ)).symm

theorem cdg_deg.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : (cdg f).deg = cdeg f := rfl

theorem cdg_d.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : (cdg f).d = cd f := rfl

def cpi.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) : cone f →ₐ[k] R where
  toFun x := x.1 0 0
  map_one' := by simp
  map_mul' x y := by
    have hy := (mem_cone f).1 y.2
    simp [Matrix.mul_apply, Fin.sum_univ_two, hy.1]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' c := by simp [Matrix.algebraMap_matrix_apply]

theorem cpi_apply.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (x : cone f) : cpi f x = x.1 0 0 := rfl

theorem cacyc.{v} {k : Type v} [CommRing k] {R S : Type v} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (f : R →ₐ[k] S) (hf : Function.Surjective f) :
    IsAcyclicFibration (cdg f) (degZero k S) (f.comp (cpi f)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n a ha
    by_cases hn : n = 0
    · subst hn
      simp [degZero]
    · simp only [degZero, hn, if_false, Submodule.mem_bot]
      by_cases hn1 : n = 1
      · subst hn1
        rw [cdg_deg, mem_cdeg1 f] at ha
        simp [cpi_apply, ha]
      · rw [cdg_deg, mem_cdeg_other f hn hn1] at ha
        subst ha
        simp
  · intro a
    have hA := (mem_cone f).1 a.2
    simp [cdg_d, cpi_apply, cd_apply, degZero, hA.2.2]
  · intro n s hs
    by_cases hn : n = 0
    · subst hn
      obtain ⟨r, hr⟩ := hf s
      refine ⟨⟨Matrix.diagonal (fun _ => r), (mem_cone f).2 ⟨by simp, by simp, by simp⟩⟩,
        ?_, ?_⟩
      · rw [cdg_deg, mem_cdeg0 f]
        simp
      · simp [cpi_apply, hr]
    · have h : s = 0 := by simpa [degZero, hn] using hs
      exact ⟨0, Submodule.zero_mem _, by simp [h]⟩
  · intro n s hs _
    by_cases hn : n = 0
    · subst hn
      obtain ⟨r, hr⟩ := hf s
      refine ⟨⟨Matrix.diagonal (fun _ => r), (mem_cone f).2 ⟨by simp, by simp, by simp⟩⟩,
        ?_, ?_, 0, Submodule.zero_mem _, ?_⟩
      · rw [cdg_deg, mem_cdeg0 f]
        simp
      · rw [cdg_d]
        exact cext f (by simp [cd_apply]) (by simp [cd_apply])
      · simp [cpi_apply, hr]
    · have h : s = 0 := by simpa [degZero, hn] using hs
      exact ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by simp [h]⟩
  · intro n r hr hdr hex
    obtain ⟨t, -, hft⟩ := hex
    have hft' : f (r.1 0 0) = 0 := by simpa [degZero, cpi_apply] using hft
    by_cases hn : n = 0
    · subst hn
      rw [cdg_deg, mem_cdeg0 f] at hr
      refine ⟨⟨Matrix.of ![![0, r.1 0 0], ![0, 0]],
        (mem_cone f).2 ⟨by simp, by simp, by simpa using hft'⟩⟩, ?_, ?_⟩
      · rw [cdg_deg, zero_add, mem_cdeg1 f]
        simp
      · rw [cdg_d]
        exact cext f (by simp [cd_apply]) (by simp [cd_apply, hr])
    · have h : r = 0 := by
        by_cases hn1 : n = 1
        · subst hn1
          rw [cdg_deg, mem_cdeg1 f] at hr
          have h01 : r.1 0 1 = 0 := by
            have := congrArg (fun x : cone f => x.1 0 0) hdr
            simpa [cdg_d, cd_apply] using this
          exact cext f (by simp [hr]) (by simp [h01])
        · rwa [cdg_deg, mem_cdeg_other f hn hn1] at hr
      subst h
      exact ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩

theorem llp_of_cof.{v} {k : Type v} [CommRing k] (A : Type v) [Ring A] [Algebra k A]
    (h : IsCofibrant (degZero k A)) : HasLLPAgainstSurj k A := by
  intro R S iR aR iS aS f hf g
  have hg : IsDGHom (degZero k A) (degZero k S) g := by
    refine ⟨?_, ?_⟩
    · intro n a ha
      by_cases hn : n = 0
      · subst hn
        simp [degZero]
      · have : a = 0 := by simpa [degZero, hn] using ha
        subst this
        simp
    · intro a
      simp [degZero]
  obtain ⟨hC, -, hhC⟩ := h (cdg f) (degZero k S) (f.comp (cpi f)) (cacyc f hf) g hg
  refine ⟨(cpi f).comp hC, ?_⟩
  rw [← AlgHom.comp_assoc]
  exact hhC


theorem llp_poly.{v} {k : Type v} [CommRing k] : HasLLPAgainstSurj k (Polynomial k) := by
  intro R S iR aR iS aS f hf g
  obtain ⟨r, hr⟩ := hf (g Polynomial.X)
  refine ⟨Polynomial.aeval r, ?_⟩
  apply Polynomial.algHom_ext
  simp [hr]

theorem llp_free.{v} {k : Type v} [CommRing k] (α : Type v) :
    HasLLPAgainstSurj k (FreeAlgebra k α) := by
  intro R S iR aR iS aS f hf g
  choose r hr using fun a => hf (g (FreeAlgebra.ι k a))
  refine ⟨FreeAlgebra.lift k r, ?_⟩
  apply FreeAlgebra.hom_ext
  funext a
  simp [hr]

theorem comm_llp.{v} (k : Type v) [CommRing k] :
    HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro R S iR aR iS aS f hf g
  choose r hr using fun i => hf (g (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval r, ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  simp [hr]

theorem llp_equiv.{v} {k : Type v} [CommRing k] {A B : Type v} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (e : A ≃ₐ[k] B) (h : HasLLPAgainstSurj k A) : HasLLPAgainstSurj k B := by
  intro R S iR aR iS aS f hf g
  obtain ⟨φ, hφ⟩ := h f hf (g.comp e.toAlgHom)
  refine ⟨φ.comp e.symm.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro b
  have := AlgHom.congr_fun hφ (e.symm b)
  simpa using this

noncomputable def tensEq.{v} (k : Type v) [CommRing k] :
    Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  (polyEquivTensor k (Polynomial k)).symm.trans
    ((Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)).symm).trans
      (MvPolynomial.finSuccEquiv k 1).symm)


def B4.{v} (k : Type v) [CommRing k] : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 1 1 ∧ M 1 1 = M 2 2}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb
    show _ ∧ _ ∧ _ ∧ _ ∧ _
    simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  one_mem' := by
    show _ ∧ _ ∧ _ ∧ _ ∧ _
    simp [Matrix.one_apply]
  add_mem' := by
    intro a b ha hb
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb
    show _ ∧ _ ∧ _ ∧ _ ∧ _
    simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  zero_mem' := by
    show _ ∧ _ ∧ _ ∧ _ ∧ _
    simp
  algebraMap_mem' := by
    intro c
    show _ ∧ _ ∧ _ ∧ _ ∧ _
    simp [Matrix.algebraMap_matrix_apply]

theorem mem_B4.{v} (k : Type v) [CommRing k] {M : Matrix (Fin 3) (Fin 3) k} :
    M ∈ B4 k ↔ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 1 1 ∧ M 1 1 = M 2 2 :=
  Iff.rfl

def q.{v} (k : Type v) [CommRing k] : B4 k →ₐ[k] TrivSqZeroExt k (k × k) where
  toFun M := TrivSqZeroExt.inl (M.1 0 0) + TrivSqZeroExt.inr (M.1 0 1, M.1 1 2)
  map_one' := by
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp [Matrix.one_apply]
  map_mul' x y := by
    obtain ⟨x1, x2, x3, x4, x5⟩ := (mem_B4 k).1 x.2
    obtain ⟨y1, y2, y3, y4, y5⟩ := (mem_B4 k).1 y.2
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, x1, x2, x3, x4, x5, y1, y2, y3, y4, y5] <;>
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp
  map_add' x y := by
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_) <;> simp [Matrix.one_apply]

theorem q_fst.{v} (k : Type v) [CommRing k] (M : B4 k) : (q k M).fst = M.1 0 0 := by
  simp [q]

theorem q_snd1.{v} (k : Type v) [CommRing k] (M : B4 k) : (q k M).snd.1 = M.1 0 1 := by
  simp [q]

theorem q_snd2.{v} (k : Type v) [CommRing k] (M : B4 k) : (q k M).snd.2 = M.1 1 2 := by
  simp [q]

theorem q_surj.{v} (k : Type v) [CommRing k] : Function.Surjective (q k) := by
  intro t
  refine ⟨⟨Matrix.of ![![t.fst, t.snd.1, 0], ![0, t.fst, t.snd.2], ![0, 0, t.fst]],
    (mem_B4 k).2 ⟨by simp, by simp, by simp, by simp, by simp⟩⟩, ?_⟩
  refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
  · rw [q_fst]; simp
  · rw [q_snd1]; simp
  · rw [q_snd2]; simp

theorem not_llp.{v} (k : Type v) [CommRing k] [Nontrivial k] :
    ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro h
  let g : MvPolynomial (Fin 2) k →ₐ[k] TrivSqZeroExt k (k × k) :=
    MvPolynomial.aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]
  obtain ⟨φ, hφ⟩ := h (q k) (q_surj k) g
  have hx := AlgHom.congr_fun hφ (MvPolynomial.X 0)
  have hy := AlgHom.congr_fun hφ (MvPolynomial.X 1)
  have a00 : (φ (MvPolynomial.X 0)).1 0 0 = 0 := by
    have := congrArg (fun t => t.fst) hx
    simpa [q_fst, g] using this
  have a01 : (φ (MvPolynomial.X 0)).1 0 1 = 1 := by
    have := congrArg (fun t => t.snd.1) hx
    simpa [q_snd1, g] using this
  have a12 : (φ (MvPolynomial.X 0)).1 1 2 = 0 := by
    have := congrArg (fun t => t.snd.2) hx
    simpa [q_snd2, g] using this
  have b00 : (φ (MvPolynomial.X 1)).1 0 0 = 0 := by
    have := congrArg (fun t => t.fst) hy
    simpa [q_fst, g] using this
  have b01 : (φ (MvPolynomial.X 1)).1 0 1 = 0 := by
    have := congrArg (fun t => t.snd.1) hy
    simpa [q_snd1, g] using this
  have b12 : (φ (MvPolynomial.X 1)).1 1 2 = 1 := by
    have := congrArg (fun t => t.snd.2) hy
    simpa [q_snd2, g] using this
  obtain ⟨-, -, -, xa, xb⟩ := (mem_B4 k).1 (φ (MvPolynomial.X 0)).2
  obtain ⟨-, -, -, ya, yb⟩ := (mem_B4 k).1 (φ (MvPolynomial.X 1)).2
  have a22 : (φ (MvPolynomial.X 0)).1 2 2 = 0 := by rw [← xb, ← xa, a00]
  have b22 : (φ (MvPolynomial.X 1)).1 2 2 = 0 := by rw [← yb, ← ya, b00]
  have hcomm : φ (MvPolynomial.X 0) * φ (MvPolynomial.X 1) =
      φ (MvPolynomial.X 1) * φ (MvPolynomial.X 0) := by
    rw [← map_mul, ← map_mul, mul_comm]
  have := congrArg (fun M : B4 k => M.1 0 2) hcomm
  simp [Matrix.mul_apply, Fin.sum_univ_three, a00, a01, a12, b00, b01, b12, a22, b22] at this

end P198948

open OMA.S_mo_198948 P198948 in
theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  intro k _ _
  have hiff : ∀ (A : Type _) [Ring A] [Algebra k A],
      IsCofibrant (degZero k A) ↔ HasLLPAgainstSurj k A :=
    fun A _ _ => ⟨llp_of_cof A, cof_of_llp A⟩
  have hnot := not_llp k
  exact ⟨hiff, cof_of_llp _ llp_poly, fun α => cof_of_llp _ (llp_free α), ⟨tensEq k⟩, hnot,
    fun hc => hnot ((hiff _).1 hc),
    fun hc => hnot (llp_equiv (tensEq k) ((hiff _).1 hc)), comm_llp k⟩
