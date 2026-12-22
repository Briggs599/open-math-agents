import OMAStatements.S_mo_482882
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple

open OMA.S_mo_482882

namespace D219M4828

theorem perf_of_surj {H K : Type} [Group H] [Group K] (f : H →* K) (hf : Function.Surjective f)
    (h : commutator H = ⊤) : commutator K = ⊤ := by
  have e := Subgroup.map_commutator (⊤ : Subgroup H) (⊤ : Subgroup H) f
  rw [Subgroup.map_top_of_surjective f hf] at e
  show ⁅(⊤ : Subgroup K), ⊤⁆ = ⊤
  rw [← e]
  have h' : ⁅(⊤ : Subgroup H), ⊤⁆ = ⊤ := h
  rw [h', Subgroup.map_top_of_surjective f hf]

theorem simple_of_equiv {H K : Type} [Group H] [Group K] (e : H ≃* K) [IsSimpleGroup H] : IsSimpleGroup K := by
  haveI : Nontrivial K := e.injective.nontrivial
  exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective

theorem memZ {G : Type} [Group G] {G₀ : Subgroup G} (x : G₀) (h : (x : G) ∈ centerSubgroup G₀) :
    x ∈ Subgroup.center G₀ := by
  obtain ⟨c, hc, he⟩ := Subgroup.mem_map.mp h
  have : c = x := Subtype.ext he
  rw [← this]; exact hc

theorem centerSubgroup_top (G : Type) [Group G] : centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := by
  ext x
  constructor
  · intro hx
    have hx' := memZ (G₀ := ⊤) ⟨x, Subgroup.mem_top x⟩ hx
    rw [Subgroup.mem_center_iff] at hx' ⊢
    intro g
    exact congrArg Subtype.val (hx' ⟨g, Subgroup.mem_top g⟩)
  · intro hx
    refine Subgroup.mem_map.mpr ⟨⟨x, Subgroup.mem_top x⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    exact Subtype.ext (hx g)

theorem centralizer_top (G : Type) [Group G] :
    Subgroup.centralizer ((⊤ : Subgroup G) : Set G) = centerSubgroup (⊤ : Subgroup G) := by
  rw [centerSubgroup_top]
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
  exact ⟨fun h g => h g (Subgroup.mem_top g), fun h g _ => h g⟩

theorem center_map_top (G : Type) [Group G] :
    (Subgroup.center (⊤ : Subgroup G)).map (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom =
      Subgroup.center G := by
  ext x
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Subgroup.mem_center_iff] at hy ⊢
    intro g
    exact congrArg Subtype.val (hy ⟨g, Subgroup.mem_top g⟩)
  · intro hx
    refine ⟨⟨x, Subgroup.mem_top x⟩, ?_, rfl⟩
    rw [Subgroup.mem_center_iff] at hx ⊢
    intro g
    exact Subtype.ext (hx g)

theorem p1 (G : Type) [Group G] : IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
  constructor
  · rintro ⟨_, hcomm, _, hsimp⟩
    refine ⟨perf_of_surj (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).surjective hcomm, ?_⟩
    exact simple_of_equiv (QuotientGroup.congr _ _ Subgroup.topEquiv (center_map_top G))
  · rintro ⟨hcomm, hsimp⟩
    refine ⟨inferInstance, perf_of_surj (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
      (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.surjective hcomm, centralizer_top G, ?_⟩
    exact simple_of_equiv (QuotientGroup.congr _ _ Subgroup.topEquiv (center_map_top G)).symm

theorem p2 (G : Type) [Group G] (G₀ : Subgroup G) (hc : Subgroup.center G₀ = ⊥) :
    IsNearlySimple G₀ ↔
      G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧ Subgroup.centralizer (G₀ : Set G) = ⊥ := by
  have hZ : centerSubgroup G₀ = ⊥ := by
    show (Subgroup.center G₀).map G₀.subtype = ⊥
    rw [hc, Subgroup.map_bot]
  have hl : Subgroup.center G₀ ≤ (MonoidHom.id G₀).ker := by rw [hc]; exact bot_le
  let L : G₀ ⧸ Subgroup.center G₀ →* G₀ := QuotientGroup.lift _ (MonoidHom.id G₀) hl
  have hLs : Function.Surjective L := fun x => ⟨QuotientGroup.mk x, rfl⟩
  constructor
  · rintro ⟨hN, hcomm, hcent, hsimp⟩
    have hnt : Nontrivial G₀ := by
      obtain ⟨a, ha⟩ := exists_ne (1 : G₀ ⧸ Subgroup.center G₀)
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      exact ⟨⟨x, 1, fun h => ha (by rw [h]; rfl)⟩⟩
    exact ⟨hN, IsSimpleGroup.isSimpleGroup_of_surjective L hLs, hcomm, hcent.trans hZ⟩
  · rintro ⟨hN, hsimp, hcomm, hcent⟩
    have hnt : Nontrivial (G₀ ⧸ Subgroup.center G₀) := by
      obtain ⟨x, hx⟩ := exists_ne (1 : G₀)
      refine ⟨⟨QuotientGroup.mk x, 1, fun h => hx ?_⟩⟩
      rw [QuotientGroup.eq_one_iff, hc] at h
      exact Subgroup.mem_bot.mp h
    exact ⟨hN, hcomm, hcent.trans hZ.symm,
      IsSimpleGroup.isSimpleGroup_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)⟩

section P3
variable {G : Type} [Group G] (G₀ : Subgroup G)

theorem conj_central (hN : G₀.Normal) (g c : G) (hc0 : c ∈ G₀)
    (hc : ∀ h : G, h ∈ G₀ → h * c = c * h) (h : G) (hh : h ∈ G₀) :
    h * (g * c * g⁻¹) = g * c * g⁻¹ * h := by
  have h1 : g⁻¹ * h * g ∈ G₀ := by simpa using hN.conj_mem h hh g⁻¹
  have hc' := hc _ h1
  calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left]
    _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [hc']
    _ = g * c * g⁻¹ * h := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

theorem central_iff (c : G₀) : c ∈ Subgroup.center G₀ ↔ ∀ h : G, h ∈ G₀ → h * (c : G) = (c : G) * h := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc h hh
    exact congrArg Subtype.val (hc ⟨h, hh⟩)
  · intro hc h
    exact Subtype.ext (hc h.1 h.2)

theorem Z_normal (hN : G₀.Normal) : (centerSubgroup G₀).Normal := by
  constructor
  intro z hz g
  obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.mp hz
  have hmem : g * (c : G) * g⁻¹ ∈ G₀ := hN.conj_mem c c.2 g
  refine Subgroup.mem_map.mpr ⟨⟨g * c * g⁻¹, hmem⟩, (central_iff G₀ _).mpr ?_, rfl⟩
  intro h hh
  exact conj_central G₀ hN g c c.2 ((central_iff G₀ c).mp hc) h hh

theorem center_le (hcent : Subgroup.centralizer (G₀ : Set G) = centerSubgroup G₀) :
    Subgroup.center G ≤ centerSubgroup G₀ := by
  intro x hx
  rw [← hcent, Subgroup.mem_centralizer_iff]
  intro h _
  exact Subgroup.mem_center_iff.mp hx h

theorem p3 (hns : IsNearlySimple G₀) :
    (centerSubgroup G₀).Normal ∧ Subgroup.center G ≤ centerSubgroup G₀ ∧
      ∀ [hN : (centerSubgroup G₀).Normal], IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀) := by
  obtain ⟨hN0, hcomm, hcent, hsimp⟩ := hns
  refine ⟨Z_normal G₀ hN0, center_le G₀ hcent, fun {hN} => ?_⟩
  let Z := centerSubgroup G₀
  let f : G₀ →* G₀.map (QuotientGroup.mk' Z) := (QuotientGroup.mk' Z).subgroupMap G₀
  have hf : Function.Surjective f := (QuotientGroup.mk' Z).subgroupMap_surjective G₀
  have hker : Subgroup.center G₀ ≤ f.ker := by
    intro c hc
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    show (QuotientGroup.mk' Z) (c : G) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_map.mpr ⟨c, hc, rfl⟩
  let φ : G₀ ⧸ Subgroup.center G₀ →* G₀.map (QuotientGroup.mk' Z) := QuotientGroup.lift _ f hker
  have hφ : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hnt : Nontrivial (G₀.map (QuotientGroup.mk' Z)) := by
    obtain ⟨a, ha⟩ := exists_ne (1 : G₀ ⧸ Subgroup.center G₀)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    refine ⟨⟨φ (QuotientGroup.mk x), 1, fun h => ha ?_⟩⟩
    have h1 : (QuotientGroup.mk' Z) (x : G) = 1 := congrArg Subtype.val h
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    rw [QuotientGroup.eq_one_iff]
    exact memZ x h1
  refine ⟨G₀.map (QuotientGroup.mk' Z), hN0.map _ (QuotientGroup.mk'_surjective Z),
    IsSimpleGroup.isSimpleGroup_of_surjective φ hφ, perf_of_surj f hf hcomm, ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Subgroup.mem_centralizer_iff] at hx
  -- u(h) = g h g⁻¹ h⁻¹ is central in G₀
  have hu : ∀ h : G, h ∈ G₀ → g * h * g⁻¹ * h⁻¹ ∈ centerSubgroup G₀ := by
    intro h hh
    have e := hx (QuotientGroup.mk h) (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at e
    have := hN.conj_mem _ e (h * g)
    have eq : h * g * ((h * g)⁻¹ * (g * h)) * (h * g)⁻¹ = g * h * g⁻¹ * h⁻¹ := by
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [eq] at this
    exact this
  have hmemG : ∀ h : G, h ∈ G₀ → g * h * g⁻¹ * h⁻¹ ∈ G₀ := fun h hh => by
    obtain ⟨c, _, hc⟩ := Subgroup.mem_map.mp (hu h hh)
    rw [← hc]; exact c.2
  let ψ : G₀ →* Subgroup.center G₀ :=
    { toFun := fun h => ⟨⟨g * h * g⁻¹ * h⁻¹, hmemG h h.2⟩, memZ _ (hu h h.2)⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        show g * (1 : G) * g⁻¹ * (1 : G)⁻¹ = 1
        simp
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        show g * ((a : G) * b) * g⁻¹ * ((a : G) * b)⁻¹ =
          (g * a * g⁻¹ * (a : G)⁻¹) * (g * b * g⁻¹ * (b : G)⁻¹)
        have hb := (central_iff G₀ _).mp (memZ (⟨g * b * g⁻¹ * (b : G)⁻¹, hmemG b b.2⟩ : G₀) (hu b b.2))
        have ha : g * (a : G) * g⁻¹ ∈ G₀ := hN0.conj_mem a a.2 g
        have hcomm' := hb _ ha
        calc g * ((a : G) * b) * g⁻¹ * ((a : G) * b)⁻¹
            = (g * a * g⁻¹) * (g * b * g⁻¹ * (b : G)⁻¹) * (a : G)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
          _ = (g * b * g⁻¹ * (b : G)⁻¹) * (g * a * g⁻¹) * (a : G)⁻¹ := by rw [hcomm']
          _ = (g * a * g⁻¹ * (a : G)⁻¹) * (g * b * g⁻¹ * (b : G)⁻¹) := by
              rw [mul_assoc _ (g * a * g⁻¹), ← hb _ (by
                have : g * (a : G) * g⁻¹ * (a : G)⁻¹ ∈ G₀ := hmemG a a.2
                exact this)]
              (try simp only [mul_assoc]) }
  have hcomm_le : commutator G₀ ≤ ψ.ker := by
    show ⁅(⊤ : Subgroup G₀), ⊤⁆ ≤ ψ.ker
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (ψ a).2 (ψ b : G₀)).symm
  rw [hcomm] at hcomm_le
  have hgc : g ∈ Subgroup.centralizer (G₀ : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have h1 : ψ ⟨h, hh⟩ = 1 := hcomm_le (Subgroup.mem_top _)
    have h2 : g * h * g⁻¹ * h⁻¹ = 1 := congrArg (fun t : Subgroup.center G₀ => ((t : G₀) : G)) h1
    have h3 : g * h * g⁻¹ = h := by
      have := congrArg (· * h) h2
      simpa [mul_assoc] using this
    calc h * g = g * h * g⁻¹ * g := by rw [h3]
      _ = g * h := by simp [mul_assoc]
  rw [hcent] at hgc
  show (QuotientGroup.mk g : G ⧸ centerSubgroup G₀) = 1
  rw [QuotientGroup.eq_one_iff]
  exact hgc

end P3

theorem p4 (G : Type) [Group G] (hq : IsQuasisimple G) :
    ¬ (∀ x y : G, x * y = y * x) ∧ IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
  have hns := (p1 G).mpr hq
  obtain ⟨hZN, _, hall⟩ := p3 (⊤ : Subgroup G) hns
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨hcomm, hsimp⟩ := hq
    have hle : commutator G ≤ ⊥ := by
      show ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ⊥
      rw [Subgroup.commutator_le]
      intro a _ b _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hc a b
    rw [hcomm] at hle
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ Subgroup.center G)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    have hx : x = 1 := Subgroup.mem_bot.mp (hle (Subgroup.mem_top x))
    have hy : y = 1 := Subgroup.mem_bot.mp (hle (Subgroup.mem_top y))
    exact hab (by rw [hx, hy])
  · have key : ∀ (N : Subgroup G) [N.Normal], N = Subgroup.center G →
        IsAlmostSimpleGroup (G ⧸ N) → IsAlmostSimpleGroup (G ⧸ Subgroup.center G) := by
      intro N _ h hA
      subst h
      exact hA
    exact key _ (centerSubgroup_top G) (@hall hZN)

end D219M4828

theorem OMA.solution : type_of% @OMA.S_mo_482882.main :=
  ⟨fun G _ => D219M4828.p1 G, fun G _ G₀ hc => D219M4828.p2 G G₀ hc,
    fun G _ G₀ hns => D219M4828.p3 G₀ hns, fun G _ hq => D219M4828.p4 G hq⟩
