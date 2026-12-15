import OMAStatements.S_mo_255793
import Mathlib

namespace OMA.mo_255793_proof

open Set Metric Bornology OMA.S_mo_255793
open scoped Pointwise

section Measures

variable {E : Type} [NormedAddCommGroup E]

lemma bound_pairs {s : Set E} (hs : IsBounded s) :
    ∃ R, 0 ≤ R ∧ ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ R := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hs
  exact ⟨max C 0, le_max_right _ _, fun x hx y hy => (hC hx hy).trans (le_max_left _ _)⟩

/-! ### Kuratowski -/

def KS (s : Set E) : Set ℝ := {r | 0 ≤ r ∧ OMA.S_mo_255793.DiameterCover s r}

lemma kur_eq (s : Set E) : measure .kuratowski s = sInf (KS s) := rfl

lemma kur_bdd (s : Set E) : BddBelow (KS s) := ⟨0, fun _ hr => hr.1⟩

lemma kur_nonempty {s : Set E} (hs : IsBounded s) : (KS s).Nonempty := by
  obtain ⟨R, hR0, hR⟩ := bound_pairs hs
  refine ⟨R, hR0, {s}, finite_singleton s, fun x hx => ⟨s, mem_singleton s, hx⟩, ?_⟩
  intro A hA x hx y hy
  rw [mem_singleton_iff] at hA
  subst hA
  exact hR x hx y hy

lemma kur_nonneg (s : Set E) : 0 ≤ sInf (KS s) := Real.sInf_nonneg (fun _ hr => hr.1)

lemma kur_mono {A B : Set E} (hAB : A ⊆ B) (hB : IsBounded B) :
    sInf (KS A) ≤ sInf (KS B) := by
  apply csInf_le_csInf (kur_bdd A) (kur_nonempty hB)
  rintro r ⟨hr0, C, hCf, hcov, hd⟩
  exact ⟨hr0, C, hCf, fun x hx => hcov x (hAB hx), hd⟩

lemma kur_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {s : Set E} (hs : IsBounded s) :
    sInf (KS (L '' s)) ≤ ‖L‖ * sInf (KS s) := by
  have key : ∀ r ∈ KS s, ‖L‖ * r ∈ KS (L '' s) := by
    rintro r ⟨hr0, C, hCf, hcov, hdiam⟩
    refine ⟨mul_nonneg (norm_nonneg _) hr0, (fun A => L '' A) '' C, hCf.image _, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨A, hA, hxA⟩ := hcov x hx
      exact ⟨L '' A, mem_image_of_mem _ hA, mem_image_of_mem _ hxA⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 : dist (L x) (L y) ≤ ‖L‖ * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact L.le_opNorm _
      exact h1.trans (mul_le_mul_of_nonneg_left (hdiam A hA x hx y hy) (norm_nonneg _))
  obtain ⟨r0, hr0⟩ := kur_nonempty hs
  by_cases hL : ‖L‖ = 0
  · have h := csInf_le (kur_bdd _) (key r0 hr0)
    rw [hL, zero_mul] at h ⊢
    exact h
  · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL)
    have h : sInf (KS (L '' s)) / ‖L‖ ≤ sInf (KS s) := by
      apply le_csInf ⟨r0, hr0⟩
      intro r hr
      rw [div_le_iff₀ hLpos]
      have := csInf_le (kur_bdd _) (key r hr)
      linarith [mul_comm r ‖L‖]
    rw [div_le_iff₀ hLpos] at h
    linarith [mul_comm (sInf (KS s)) ‖L‖]

lemma kur_add {A C : Set E} (hA : IsBounded A) (hC : TotallyBounded C) :
    sInf (KS (A + C)) ≤ sInf (KS A) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have key : ∀ r ∈ KS A, r + ε ∈ KS (A + C) := by
    rintro r ⟨hr0, CA, hCAf, hcov, hdiam⟩
    obtain ⟨t, htf, htC⟩ := Metric.totallyBounded_iff.mp hC (ε / 2) (by linarith)
    refine ⟨by linarith, (fun p : Set E × E => p.1 + ball p.2 (ε / 2)) '' (CA ×ˢ t),
      (hCAf.prod htf).image _, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_add.mp hz
      obtain ⟨A', hA', haA'⟩ := hcov a ha
      obtain ⟨y, hy, hcy⟩ := Set.mem_iUnion₂.mp (htC hc)
      exact ⟨A' + ball y (ε / 2), ⟨(A', y), ⟨hA', hy⟩, rfl⟩, Set.add_mem_add haA' hcy⟩
    · rintro _ ⟨⟨A', y⟩, ⟨hA', hy⟩, rfl⟩ z1 hz1 z2 hz2
      obtain ⟨a1, ha1, c1, hc1, rfl⟩ := Set.mem_add.mp hz1
      obtain ⟨a2, ha2, c2, hc2, rfl⟩ := Set.mem_add.mp hz2
      have h1 := hdiam A' hA' a1 ha1 a2 ha2
      rw [Metric.mem_ball] at hc1 hc2
      have h2 : dist c1 c2 < ε := by linarith [dist_triangle_right c1 c2 y]
      calc dist (a1 + c1) (a2 + c2) ≤ dist a1 a2 + dist c1 c2 := dist_add_add_le _ _ _ _
        _ ≤ r + ε := by linarith
  have h : sInf (KS (A + C)) - ε ≤ sInf (KS A) := by
    apply le_csInf (kur_nonempty hA)
    intro r hr
    have := csInf_le (kur_bdd _) (key r hr)
    linarith
  linarith

lemma kur_zero_iff {s : Set E} (hs : IsBounded s) : sInf (KS s) = 0 ↔ TotallyBounded s := by
  constructor
  · intro h0
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨r, ⟨hr0, C, hCf, hcov, hdiam⟩, hrε⟩ :=
      exists_lt_of_csInf_lt (kur_nonempty hs) (by rw [h0]; exact hε)
    classical
    refine ⟨(fun A => if h : (A ∩ s).Nonempty then h.some else 0) '' C, hCf.image _,
      fun x hx => ?_⟩
    obtain ⟨A, hA, hxA⟩ := hcov x hx
    have hne : (A ∩ s).Nonempty := ⟨x, hxA, hx⟩
    have hgA : (if h : (A ∩ s).Nonempty then h.some else 0) ∈ A := by
      rw [dif_pos hne]
      exact hne.some_mem.1
    refine Set.mem_iUnion₂.mpr ⟨_, mem_image_of_mem _ hA, ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (hdiam A hA x hxA _ hgA) hrε
  · intro htb
    refine le_antisymm ?_ (kur_nonneg s)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, htf, hst⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (by linarith)
    have hmem : ε ∈ KS s := by
      refine ⟨hε.le, (fun y => ball y (ε / 2)) '' t, htf.image _, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hst hx)
        exact ⟨ball y (ε / 2), mem_image_of_mem _ hy, hxy⟩
      · rintro _ ⟨y, hy, rfl⟩ x hx z hz
        rw [Metric.mem_ball] at hx hz
        linarith [dist_triangle_right x z y]
    have := csInf_le (kur_bdd s) hmem
    linarith

/-! ### Hausdorff -/

def HS (s : Set E) : Set ℝ := {r | 0 ≤ r ∧ OMA.S_mo_255793.BallCover s r}

lemma haus_eq (s : Set E) : measure .hausdorff s = sInf (HS s) := rfl

lemma haus_bdd (s : Set E) : BddBelow (HS s) := ⟨0, fun _ hr => hr.1⟩

lemma haus_nonempty {s : Set E} (hs : IsBounded s) : (HS s).Nonempty := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hs
  refine ⟨max R 0, le_max_right _ _, {0}, finite_singleton 0, fun x hx => ⟨0, mem_singleton 0, ?_⟩⟩
  exact (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _)

lemma haus_nonneg (s : Set E) : 0 ≤ sInf (HS s) := Real.sInf_nonneg (fun _ hr => hr.1)

lemma haus_mono {A B : Set E} (hAB : A ⊆ B) (hB : IsBounded B) :
    sInf (HS A) ≤ sInf (HS B) := by
  apply csInf_le_csInf (haus_bdd A) (haus_nonempty hB)
  rintro r ⟨hr0, C, hCf, hcov⟩
  exact ⟨hr0, C, hCf, fun x hx => hcov x (hAB hx)⟩

lemma haus_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {s : Set E} (hs : IsBounded s) :
    sInf (HS (L '' s)) ≤ ‖L‖ * sInf (HS s) := by
  have key : ∀ r ∈ HS s, ‖L‖ * r ∈ HS (L '' s) := by
    rintro r ⟨hr0, C, hCf, hcov⟩
    refine ⟨mul_nonneg (norm_nonneg _) hr0, L '' C, hCf.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    refine ⟨L c, mem_image_of_mem _ hc, ?_⟩
    have h1 : dist (L x) (L c) ≤ ‖L‖ * dist x c := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact L.le_opNorm _
    exact h1.trans (mul_le_mul_of_nonneg_left hxc (norm_nonneg _))
  obtain ⟨r0, hr0⟩ := haus_nonempty hs
  by_cases hL : ‖L‖ = 0
  · have h := csInf_le (haus_bdd _) (key r0 hr0)
    rw [hL, zero_mul] at h ⊢
    exact h
  · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL)
    have h : sInf (HS (L '' s)) / ‖L‖ ≤ sInf (HS s) := by
      apply le_csInf ⟨r0, hr0⟩
      intro r hr
      rw [div_le_iff₀ hLpos]
      have := csInf_le (haus_bdd _) (key r hr)
      linarith [mul_comm r ‖L‖]
    rw [div_le_iff₀ hLpos] at h
    linarith [mul_comm (sInf (HS s)) ‖L‖]

lemma haus_add {A C : Set E} (hA : IsBounded A) (hC : TotallyBounded C) :
    sInf (HS (A + C)) ≤ sInf (HS A) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have key : ∀ r ∈ HS A, r + ε ∈ HS (A + C) := by
    rintro r ⟨hr0, CA, hCAf, hcov⟩
    obtain ⟨t, htf, htC⟩ := Metric.totallyBounded_iff.mp hC ε hε
    refine ⟨by linarith, (fun p : E × E => p.1 + p.2) '' (CA ×ˢ t), (hCAf.prod htf).image _, ?_⟩
    intro z hz
    obtain ⟨a, ha, c, hc, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨c0, hc0, hac0⟩ := hcov a ha
    obtain ⟨y, hy, hcy⟩ := Set.mem_iUnion₂.mp (htC hc)
    refine ⟨c0 + y, ⟨(c0, y), ⟨hc0, hy⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball] at hcy
    calc dist (a + c) (c0 + y) ≤ dist a c0 + dist c y := dist_add_add_le _ _ _ _
      _ ≤ r + ε := by linarith
  have h : sInf (HS (A + C)) - ε ≤ sInf (HS A) := by
    apply le_csInf (haus_nonempty hA)
    intro r hr
    have := csInf_le (haus_bdd _) (key r hr)
    linarith
  linarith

lemma haus_zero_iff {s : Set E} (hs : IsBounded s) : sInf (HS s) = 0 ↔ TotallyBounded s := by
  constructor
  · intro h0
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨r, ⟨hr0, C, hCf, hcov⟩, hrε⟩ :=
      exists_lt_of_csInf_lt (haus_nonempty hs) (by rw [h0]; exact hε)
    refine ⟨C, hCf, fun x hx => ?_⟩
    obtain ⟨c, hc, hxc⟩ := hcov x hx
    exact Set.mem_iUnion₂.mpr ⟨c, hc, by rw [Metric.mem_ball]; linarith⟩
  · intro htb
    refine le_antisymm ?_ (haus_nonneg s)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, htf, hst⟩ := Metric.totallyBounded_iff.mp htb ε hε
    have hmem : ε ∈ HS s := by
      refine ⟨hε.le, t, htf, fun x hx => ?_⟩
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hst hx)
      rw [Metric.mem_ball] at hxy
      exact ⟨y, hy, hxy.le⟩
    have := csInf_le (haus_bdd s) hmem
    linarith

/-! ### Istrățescu -/

def IS (s : Set E) : Set ℝ := {0} ∪ {r | 0 ≤ r ∧ OMA.S_mo_255793.Separated s r}

lemma ist_eq (s : Set E) : measure .istratescu s = sSup (IS s) := rfl

lemma ist_bdd {s : Set E} (hs : IsBounded s) : BddAbove (IS s) := by
  obtain ⟨R, hR0, hR⟩ := bound_pairs hs
  refine ⟨R, fun r hr => ?_⟩
  rcases hr with h | ⟨_, f, hf, hsep⟩
  · rw [mem_singleton_iff] at h
    rw [h]
    exact hR0
  · exact (hsep 0 1 (by norm_num)).le.trans (hR _ (hf 0) _ (hf 1))

lemma ist_zero_mem (s : Set E) : (0 : ℝ) ∈ IS s := Or.inl rfl

lemma ist_nonneg {s : Set E} (hs : IsBounded s) : 0 ≤ sSup (IS s) :=
  le_csSup (ist_bdd hs) (ist_zero_mem s)

lemma ist_mono {A B : Set E} (hAB : A ⊆ B) (hB : IsBounded B) :
    sSup (IS A) ≤ sSup (IS B) := by
  apply csSup_le_csSup (ist_bdd hB) ⟨0, ist_zero_mem A⟩
  rintro r (h | ⟨hr0, f, hf, hsep⟩)
  · exact Or.inl h
  · exact Or.inr ⟨hr0, f, fun i => hAB (hf i), hsep⟩

lemma ist_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {s : Set E} (hs : IsBounded s) :
    sSup (IS (L '' s)) ≤ ‖L‖ * sSup (IS s) := by
  apply csSup_le ⟨0, ist_zero_mem _⟩
  rintro r (h | ⟨hr0, f, hf, hsep⟩)
  · rw [mem_singleton_iff] at h
    rw [h]
    exact mul_nonneg (norm_nonneg _) (ist_nonneg hs)
  · choose x hx hLx using hf
    have hd : ∀ i j, dist (f i) (f j) ≤ ‖L‖ * dist (x i) (x j) := by
      intro i j
      rw [← hLx i, ← hLx j, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact L.le_opNorm _
    by_cases hL : ‖L‖ = 0
    · exfalso
      have h1 := hsep 0 1 (by norm_num)
      have h2 := hd 0 1
      rw [hL, zero_mul] at h2
      linarith
    · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL)
      have hmem : r / ‖L‖ ∈ IS s := by
        refine Or.inr ⟨div_nonneg hr0 hLpos.le, x, hx, fun i j hij => ?_⟩
        rw [div_lt_iff₀ hLpos]
        have h1 := hsep i j hij
        have h2 := hd i j
        linarith [mul_comm (dist (x i) (x j)) ‖L‖]
      have h3 := le_csSup (ist_bdd hs) hmem
      rw [div_le_iff₀ hLpos] at h3
      linarith [mul_comm (sSup (IS s)) ‖L‖]

lemma ist_add {A C : Set E} (hA : IsBounded A) (hC : TotallyBounded C) :
    sSup (IS (A + C)) ≤ sSup (IS A) := by
  apply csSup_le ⟨0, ist_zero_mem _⟩
  rintro r (h | ⟨hr0, f, hf, hsep⟩)
  · rw [mem_singleton_iff] at h
    rw [h]
    exact ist_nonneg hA
  · apply le_of_forall_pos_le_add
    intro δ hδ
    choose a ha c hc hac using fun i => Set.mem_add.mp (hf i)
    obtain ⟨t, htf, htC⟩ := Metric.totallyBounded_iff.mp hC (δ / 2) (by linarith)
    have hcen : ∀ i, ∃ y : t, c i ∈ ball (y : E) (δ / 2) := by
      intro i
      obtain ⟨y, hy, hcy⟩ := Set.mem_iUnion₂.mp (htC (hc i))
      exact ⟨⟨y, hy⟩, hcy⟩
    choose σ hσ using hcen
    haveI : Finite t := htf.to_subtype
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber σ
    have hinf : (σ ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
    let e := hinf.natEmbedding
    have hpair : ∀ k l : ℕ, k ≠ l → r - δ < dist (a (e k)) (a (e l)) := by
      intro k l hkl
      have hne : ((e k : ℕ)) ≠ (e l : ℕ) := fun h => hkl (e.injective (Subtype.ext h))
      have h1 := hsep _ _ hne
      have hk : σ (e k) = y := (e k).2
      have hl : σ (e l) = y := (e l).2
      have hck := hσ (e k)
      have hcl := hσ (e l)
      rw [hk] at hck
      rw [hl] at hcl
      rw [Metric.mem_ball] at hck hcl
      have hcc : dist (c (e k)) (c (e l)) < δ := by
        linarith [dist_triangle_right (c (e k)) (c (e l)) (y : E)]
      have h2 : dist (f (e k)) (f (e l)) ≤
          dist (a (e k)) (a (e l)) + dist (c (e k)) (c (e l)) := by
        rw [← hac (e k), ← hac (e l)]
        exact dist_add_add_le _ _ _ _
      linarith
    by_cases hrd : r - δ < 0
    · linarith [ist_nonneg hA]
    · push_neg at hrd
      have hmem : r - δ ∈ IS A := Or.inr ⟨hrd, fun k => a (e k), fun k => ha _, hpair⟩
      have := le_csSup (ist_bdd hA) hmem
      linarith

lemma ist_zero_iff {s : Set E} (hs : IsBounded s) : sSup (IS s) = 0 ↔ TotallyBounded s := by
  constructor
  · intro h0
    by_contra hntb
    rw [Metric.totallyBounded_iff] at hntb
    push_neg at hntb
    obtain ⟨ε, hε, hno⟩ := hntb
    obtain ⟨f, hfs, hfr⟩ := exists_seq_of_forall_finset_exists (fun x => x ∈ s)
      (fun x z => ε ≤ dist x z) (fun u _ => by
        have h1 := hno (u : Set E) u.finite_toSet
        obtain ⟨z, hzs, hz⟩ : ∃ z ∈ s, z ∉ ⋃ y ∈ (u : Set E), ball y ε := by
          first
            | exact Set.not_subset.mp h1
            | exact h1
        refine ⟨z, hzs, fun x hx => ?_⟩
        by_contra hlt
        push_neg at hlt
        exact hz (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mpr hx,
          by rw [Metric.mem_ball, dist_comm]; exact hlt⟩))
    have hmem : ε / 2 ∈ IS s := by
      refine Or.inr ⟨by linarith, f, hfs, fun i j hij => ?_⟩
      rcases lt_or_gt_of_ne hij with h | h
      · have := hfr i j h
        linarith
      · have := hfr j i h
        rw [dist_comm]
        linarith
    have := le_csSup (ist_bdd hs) hmem
    rw [h0] at this
    linarith
  · intro htb
    refine le_antisymm (csSup_le ⟨0, ist_zero_mem s⟩ ?_) (ist_nonneg hs)
    rintro r (h | ⟨hr0, f, hf, hsep⟩)
    · rw [mem_singleton_iff] at h
      exact le_of_eq h
    · by_contra hpos
      push_neg at hpos
      obtain ⟨t, htf, hst⟩ := Metric.totallyBounded_iff.mp htb (r / 2) (by linarith)
      have hcen : ∀ i, ∃ y : t, f i ∈ ball (y : E) (r / 2) := by
        intro i
        obtain ⟨y, hy, hfy⟩ := Set.mem_iUnion₂.mp (hst (hf i))
        exact ⟨⟨y, hy⟩, hfy⟩
      choose σ hσ using hcen
      haveI : Finite t := htf.to_subtype
      obtain ⟨i, j, hij, hσij⟩ := Finite.exists_ne_map_eq_of_infinite σ
      have h1 := hsep i j hij
      have hi := hσ i
      have hj := hσ j
      rw [hσij] at hi
      rw [Metric.mem_ball] at hi hj
      linarith [dist_triangle_right (f i) (f j) (σ j : E)]

/-! ### Uniform interface -/

lemma m_nonneg (φ : MeasureKind) {s : Set E} (hs : IsBounded s) : 0 ≤ measure φ s := by
  cases φ
  · exact kur_nonneg s
  · exact ist_nonneg hs
  · exact haus_nonneg s

lemma m_mono (φ : MeasureKind) {A B : Set E} (hAB : A ⊆ B) (hB : IsBounded B) :
    measure φ A ≤ measure φ B := by
  cases φ
  · exact kur_mono hAB hB
  · exact ist_mono hAB hB
  · exact haus_mono hAB hB

lemma m_add (φ : MeasureKind) {A C : Set E} (hA : IsBounded A) (hC : TotallyBounded C) :
    measure φ (A + C) ≤ measure φ A := by
  cases φ
  · exact kur_add hA hC
  · exact ist_add hA hC
  · exact haus_add hA hC

lemma m_zero_iff (φ : MeasureKind) {s : Set E} (hs : IsBounded s) :
    measure φ s = 0 ↔ TotallyBounded s := by
  cases φ
  · exact kur_zero_iff hs
  · exact ist_zero_iff hs
  · exact haus_zero_iff hs

lemma m_image {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (φ : MeasureKind) (L : E →L[ℝ] F) {s : Set E} (hs : IsBounded s) :
    measure φ (L '' s) ≤ ‖L‖ * measure φ s := by
  cases φ
  · exact kur_image L hs
  · exact ist_image L hs
  · exact haus_image L hs

end Measures

/-! ### Operator estimates -/

section Operators

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma bdd_image {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G)
    {s : Set E} (hs : IsBounded s) : IsBounded (L '' s) :=
  L.lipschitz.isBounded_image hs

lemma tb_image (K : E →L[ℝ] F) (hK : IsCompactOperator K) {s : Set E} (hs : IsBounded s) :
    TotallyBounded (K '' s) := by
  obtain ⟨Kc, hKc, hsub⟩ :=
    IsCompactOperator.image_subset_compact_of_bounded (f := (K : E →ₗ[ℝ] F)) hK hs
  exact hKc.totallyBounded.subset hsub

lemma coef_le (φ : MeasureKind) (T : E →L[ℝ] F) {k : ℝ} (hk : Admissible φ T k) :
    coefficient φ T ≤ k :=
  csInf_le ⟨0, fun _ hk' => hk'.1.le⟩ hk

lemma coef_nonneg (φ : MeasureKind) (T : E →L[ℝ] F) : 0 ≤ coefficient φ T :=
  Real.sInf_nonneg (fun _ hk => hk.1.le)

lemma coef_comp_le {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (φ : MeasureKind) (T : E →L[ℝ] F) (S : D →L[ℝ] E) (K : E →L[ℝ] F)
    (hK : IsCompactOperator K) : coefficient φ (T.comp S) ≤ ‖T - K‖ * ‖S‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply coef_le
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hε,
    fun s hs => ?_⟩
  have hs' : IsBounded (S '' s) := bdd_image S hs
  have himg : (T.comp S) '' s = T '' (S '' s) := by
    rw [← Set.image_comp]
    rfl
  have hsub : T '' (S '' s) ⊆ (T - K) '' (S '' s) + K '' (S '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_add.mpr ⟨(T - K) x, mem_image_of_mem _ hx, K x, mem_image_of_mem _ hx, ?_⟩
    rw [ContinuousLinearMap.sub_apply, sub_add_cancel]
  have hb1 : IsBounded ((T - K) '' (S '' s) + K '' (S '' s)) :=
    (bdd_image (T - K) hs').add (bdd_image K hs')
  have h1 := m_mono φ hsub hb1
  have h2 := m_add φ (bdd_image (T - K) hs') (tb_image K hK hs')
  have h3 := m_image φ (T - K) hs'
  have h4 := m_image φ S hs
  have h5 := m_nonneg φ hs
  have h6 := m_nonneg φ hs'
  have hTK := norm_nonneg (T - K)
  rw [himg]
  calc measure φ (T '' (S '' s)) ≤ ‖T - K‖ * measure φ (S '' s) := h1.trans (h2.trans h3)
    _ ≤ ‖T - K‖ * (‖S‖ * measure φ s) := mul_le_mul_of_nonneg_left h4 hTK
    _ ≤ (‖T - K‖ * ‖S‖ + ε) * measure φ s := by nlinarith

lemma coef_le_K (φ : MeasureKind) (T K : E →L[ℝ] F) (hK : IsCompactOperator K) :
    coefficient φ T ≤ ‖T - K‖ := by
  have h := coef_comp_le φ T (ContinuousLinearMap.id ℝ E) K hK
  rw [ContinuousLinearMap.comp_id] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

lemma ess_nonempty (T : E →L[ℝ] F) :
    ({r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖} : Set ℝ).Nonempty :=
  ⟨‖T - 0‖, 0, isCompactOperator_zero, rfl⟩

lemma ess_bdd (T : E →L[ℝ] F) :
    BddBelow ({r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖} : Set ℝ) := by
  refine ⟨0, ?_⟩
  rintro r ⟨K, _, rfl⟩
  exact norm_nonneg _

theorem main_aux [CompleteSpace F] (T : E →L[ℝ] F) (φ : MeasureKind) :
    0 ≤ coefficient φ T ∧ coefficient φ T ≤ essentialNorm T ∧ essentialNorm T ≤ ‖T‖ ∧
      (0 < coefficient φ T ↔ ¬ IsCompactOperator T) ∧
      (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (S : D →L[ℝ] E),
        coefficient φ (T.comp S) ≤ essentialNorm T * ‖S‖) := by
  refine ⟨coef_nonneg φ T, ?_, ?_, ?_, ?_⟩
  · apply le_csInf (ess_nonempty T)
    rintro r ⟨K, hK, rfl⟩
    exact coef_le_K φ T K hK
  · apply csInf_le (ess_bdd T)
    exact ⟨0, isCompactOperator_zero, by rw [sub_zero]⟩
  · constructor
    · intro hpos hc
      have h : coefficient φ T ≤ 0 := by
        have := coef_le_K φ T T hc
        rwa [sub_self, norm_zero] at this
      linarith
    · intro hnc
      have hB : IsBounded (closedBall (0 : E) 1) := Metric.isBounded_closedBall
      have hTB : ¬ TotallyBounded (T '' closedBall (0 : E) 1) := by
        intro htb
        apply hnc
        rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
        exact ⟨closedBall (0 : E) 1, closedBall_mem_nhds 0 one_pos,
          htb.closure.isCompact_of_isClosed isClosed_closure⟩
      have hTBb := bdd_image T hB
      have hμTB : 0 < measure φ (T '' closedBall (0 : E) 1) :=
        lt_of_le_of_ne (m_nonneg φ hTBb) (fun h => hTB ((m_zero_iff φ hTBb).mp h.symm))
      have hadm : Admissible φ T (‖T‖ + 1) := by
        refine ⟨by positivity, fun s hs => ?_⟩
        have h1 := m_image φ T hs
        have h2 := m_nonneg φ hs
        nlinarith
      have hμB : 0 < measure φ (closedBall (0 : E) 1) := by
        by_contra h
        push_neg at h
        have h1 := hadm.2 _ hB
        have h2 := m_nonneg φ hB
        have h3 : measure φ (closedBall (0 : E) 1) = 0 := le_antisymm h h2
        rw [h3, mul_zero] at h1
        linarith
      have hlow : measure φ (T '' closedBall (0 : E) 1) / measure φ (closedBall (0 : E) 1) ≤
          coefficient φ T := by
        unfold coefficient
        refine le_csInf ⟨_, hadm⟩ (fun k hk => ?_)
        rw [div_le_iff₀ hμB]
        exact hk.2 _ hB
      exact lt_of_lt_of_le (div_pos hμTB hμB) hlow
  · intro D _ _ S
    by_cases hS : ‖S‖ = 0
    · have h := coef_comp_le φ T S 0 isCompactOperator_zero
      rw [hS, mul_zero] at h ⊢
      exact h
    · have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS)
      have h : coefficient φ (T.comp S) / ‖S‖ ≤ essentialNorm T := by
        apply le_csInf (ess_nonempty T)
        rintro r ⟨K, hK, rfl⟩
        rw [div_le_iff₀ hSpos]
        exact coef_comp_le φ T S K hK
      rwa [div_le_iff₀ hSpos] at h

end Operators

end OMA.mo_255793_proof

theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  intro E F _ _ _ _ _ T φ
  exact OMA.mo_255793_proof.main_aux T φ
