import OMAStatements.S_mo_513028
import Mathlib.Algebra.Group.Subgroup.Lattice

open OMA.S_mo_513028

namespace D219M513

section P3
variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)} {F : ℕ → ∀ n, AddSubgroup (C n)}

theorem anti (hF : IsFilteredComplex C d F) : ∀ (k a n : ℕ) (x : C n), x ∈ F (a + k) n → x ∈ F a n := by
  intro k
  induction k with
  | zero => intro a n x h; exact h
  | succ k ih => intro a n x h; exact ih a n x (hF.2.1 (a + k) n h)

theorem anti' (hF : IsFilteredComplex C d F) {a b n : ℕ} {x : C n} (hab : b ≤ a) (h : x ∈ F a n) : x ∈ F b n := by
  have e : a = b + (a - b) := by omega
  rw [e] at h
  exact anti hF (a - b) b n x h

theorem fidx {a b n : ℕ} {x : C n} (e : a = b) (h : x ∈ F a n) : x ∈ F b n := e ▸ h

theorem bd_succ (hF : IsFilteredComplex C d F) (r p m : ℕ) (x : C (m + 1)) :
    IsSSBound C d F r p (m + 1) x ↔ ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1) := by
  show (if r = 0 then x ∈ F (p + 1) (m + 1) else ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1)) ↔ _
  by_cases hr : r = 0
  · rw [if_pos hr]
    subst hr
    constructor
    · intro h
      refine ⟨0, zero_mem _, ?_⟩
      have e : x - d m 0 = x := by rw [map_zero]; grind
      rw [e]; exact h
    · rintro ⟨y, hy, h⟩
      have e : x = (x - d m y) + d m y := by grind
      rw [e]
      exact add_mem h (hF.2.2 (p + 1) m y hy)
  · rw [if_neg hr]

end P3

section Step
variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)} {F : ℕ → ∀ n, AddSubgroup (C n)}
  {C' : ℕ → Type} [∀ n, AddCommGroup (C' n)] {d' : ∀ n, C' n →+ C' (n + 1)} {G : ℕ → ∀ n, AddSubgroup (C' n)}
  {φ : ∀ n, C n →+ C' n}

theorem step (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) (r : ℕ)
    (hiso : ∀ p n, IsSSIsoAt C d F C' d' G φ r p n) : ∀ p n, IsSSIsoAt C d F C' d' G φ (r + 1) p n := by
  intro p n
  constructor
  · -- injectivity
    intro x hx hb
    cases n with
    | zero =>
      exact (hiso p 0).1 x ⟨hx.1, anti hF 1 (p + r) 1 _ (fidx (by omega) hx.2)⟩ hb
    | succ m =>
      have hxr : IsSSCycle C d F r p (m + 1) x := ⟨hx.1, anti hF 1 (p + r) (m + 2) _ (fidx (by omega) hx.2)⟩
      obtain ⟨y', hy', hb'⟩ := (bd_succ hG (r + 1) p m (φ (m + 1) x)).mp hb
      by_cases hpr : p < r
      · have hb2 : IsSSBound C' d' G r p (m + 1) (φ (m + 1) x) :=
          (bd_succ hG r p m _).mpr ⟨y', fidx (by omega) hy', hb'⟩
        obtain ⟨y, hy, h⟩ := (bd_succ hF r p m x).mp ((hiso p (m + 1)).1 x hxr hb2)
        exact (bd_succ hF (r + 1) p m x).mpr ⟨y, fidx (by omega) hy, h⟩
      · -- q = p - r
        have hfx : φ (m + 1) x ∈ G p (m + 1) := hφF p (m + 1) x hx.1
        have hdy' : d' m y' ∈ G p (m + 1) := by
          have e : d' m y' = φ (m + 1) x - (φ (m + 1) x - d' m y') := by grind
          rw [e]; exact sub_mem hfx (hG.2.1 p (m + 1) hb')
        have hyc : IsSSCycle C' d' G r (p - r) m y' :=
          ⟨fidx (by omega) hy', fidx (by omega) hdy'⟩
        obtain ⟨y, hyc2, hyb⟩ := (hiso (p - r) m).2 y' hyc
        have hdyp : d m y ∈ F p (m + 1) := fidx (by omega) hyc2.2
        -- w' := y' - φ y (- d' z' when m ≥ 1)
        have key : ∃ w' : C' m, w' ∈ G (p + 1 - r) m ∧ d' m w' = d' m (y' - φ m y) := by
          cases m with
          | zero =>
            exact ⟨y' - φ 0 y, fidx (by omega) hyb, rfl⟩
          | succ k =>
            obtain ⟨z', hz', hzb⟩ := (bd_succ hG r (p - r) k _).mp hyb
            refine ⟨(y' - φ (k + 1) y) - d' k z', fidx (by omega) hzb, ?_⟩
            rw [map_sub, hC' k z']; grind
        obtain ⟨w', hw', hdw'⟩ := key
        let x₁ := x - d m y
        have hx₁c : IsSSCycle C d F r p (m + 1) x₁ := by
          refine ⟨sub_mem hx.1 hdyp, ?_⟩
          have e : d (m + 1) x₁ = d (m + 1) x := by
            show d (m + 1) (x - d m y) = _
            rw [map_sub, hC m y]; grind
          rw [e]; exact hxr.2
        have hfx₁ : IsSSBound C' d' G r p (m + 1) (φ (m + 1) x₁) := by
          refine (bd_succ hG r p m _).mpr ⟨w', hw', ?_⟩
          have e : φ (m + 1) x₁ - d' m w' = φ (m + 1) x - d' m y' := by
            show φ (m + 1) (x - d m y) - d' m w' = _
            rw [hdw', map_sub, map_sub, hφ m y]; grind
          rw [e]; exact hb'
        obtain ⟨u, hu, hub⟩ := (bd_succ hF r p m x₁).mp ((hiso p (m + 1)).1 x₁ hx₁c hfx₁)
        refine (bd_succ hF (r + 1) p m x).mpr ⟨y + u, ?_, ?_⟩
        · exact add_mem (fidx (by omega) hyc2.1) (anti' hF (by omega) hu)
        · have e : x - d m (y + u) = x₁ - d m u := by
            show _ = (x - d m y) - d m u
            rw [map_add]; grind
          rw [e]; exact hub
  · -- surjectivity
    intro x' hx'
    have hx'r : IsSSCycle C' d' G r p n x' := ⟨hx'.1, anti hG 1 (p + r) (n + 1) _ (fidx (by omega) hx'.2)⟩
    obtain ⟨x₀, hx₀, hb₀⟩ := (hiso p n).2 x' hx'r
    -- g' and u' (u' = 0 when n = 0)
    have key : ∃ u' : C' n, (n = 0 → u' = 0) ∧ (x' - φ n x₀) - u' ∈ G (p + 1) n ∧
        d' n u' = 0 ∧ (∀ m (e : n = m + 1), ∃ v' : C' m, v' ∈ G (p - r) m ∧ e ▸ u' = d' m v') := by
      cases n with
      | zero =>
        refine ⟨0, fun _ => rfl, ?_, map_zero _, fun m e => absurd e (by omega)⟩
        have e : x' - φ 0 x₀ - 0 = x' - φ 0 x₀ := by grind
        rw [e]; exact hb₀
      | succ m =>
        obtain ⟨v', hv', hvb⟩ := (bd_succ hG r p m _).mp hb₀
        refine ⟨d' m v', fun h => absurd h (by omega), hvb, hC' m v', fun m' e => ?_⟩
        cases e
        exact ⟨v', anti' hG (by omega) hv', rfl⟩
    obtain ⟨u', hu0, hg, hdu', hu'⟩ := key
    -- d x₀ is an r-cycle at p + r with image a bound
    have hdx₀c : IsSSCycle C d F r (p + r) (n + 1) (d n x₀) := by
      refine ⟨hx₀.2, ?_⟩
      rw [hC n x₀]; exact zero_mem _
    have hfdx₀ : IsSSBound C' d' G r (p + r) (n + 1) (φ (n + 1) (d n x₀)) := by
      refine (bd_succ hG r (p + r) n _).mpr ⟨-((x' - φ n x₀) - u'), fidx (by omega) (neg_mem hg), ?_⟩
      have e : φ (n + 1) (d n x₀) - d' n (-((x' - φ n x₀) - u')) = d' n x' := by
        rw [hφ n x₀, map_neg, map_sub, map_sub, hdu']; grind
      rw [e]; exact fidx (by omega) hx'.2
    obtain ⟨v, hv, hvb⟩ := (bd_succ hF r (p + r) n _).mp ((hiso (p + r) (n + 1)).1 _ hdx₀c hfdx₀)
    have hvF : v ∈ F (p + 1) n := fidx (by omega) hv
    refine ⟨x₀ - v, ⟨sub_mem hx₀.1 (hF.2.1 p n hvF), ?_⟩, ?_⟩
    · have e : d n (x₀ - v) = d n x₀ - d n v := map_sub _ _ _
      rw [e]; exact fidx (by omega) hvb
    · have hgv : (x' - φ n (x₀ - v)) - u' ∈ G (p + 1) n := by
        have e : (x' - φ n (x₀ - v)) - u' = ((x' - φ n x₀) - u') + φ n v := by rw [map_sub]; grind
        rw [e]; exact add_mem hg (hφF (p + 1) n v hvF)
      cases n with
      | zero =>
        have e : x' - φ 0 (x₀ - v) - u' = x' - φ 0 (x₀ - v) := by rw [hu0 rfl]; grind
        rw [e] at hgv; exact hgv
      | succ m =>
        obtain ⟨v', hv', hv'e⟩ := hu' m rfl
        refine (bd_succ hG (r + 1) p m _).mpr ⟨v', fidx (by omega) hv', ?_⟩
        have e : u' = d' m v' := hv'e
        rw [← e]; exact hgv

theorem p3a (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) :
    ∀ r, (∀ p n, IsSSIsoAt C d F C' d' G φ r p n) →
      ∀ s, r ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n := by
  intro r h s hrs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction k with
  | zero => exact h
  | succ k ih => exact step hC hC' hF hG hφ hφF (r + k) (ih (by omega))

theorem cob_zero' {D : ℕ → Type} [∀ n, AddCommGroup (D n)] (e : ∀ n, D n →+ D (n + 1)) (n : ℕ) :
    IsCoboundaryAt D e n 0 := by
  cases n with
  | zero => rfl
  | succ m => exact ⟨0, map_zero _⟩

theorem top_mem {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {e : ∀ n, D n →+ D (n + 1)}
    {H : ℕ → ∀ n, AddSubgroup (D n)} (hH : IsFilteredComplex D e H) {a n : ℕ} (ha : a = 0) (x : D n) : x ∈ H a n := by
  subst ha; rw [hH.1 n]; exact AddSubgroup.mem_top x

theorem bot_eq {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {e : ∀ n, D n →+ D (n + 1)}
    {H : ℕ → ∀ n, AddSubgroup (D n)} (hH : IsFilteredComplex D e H) (hfin : IsFiniteFiltration D H)
    {a n : ℕ} (ha : n + 1 ≤ a) {x : D n} (hx : x ∈ H a n) : x = 0 := by
  have h1 : x ∈ H (n + 1) n := anti' hH ha hx
  rw [hfin n] at h1
  exact AddSubgroup.mem_bot.mp h1

theorem h_inj (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ)
    (hfin : IsFiniteFiltration C F) (n : ℕ)
    (hiso : ∀ p, IsSSIsoAt C d F C' d' G φ (n + 2) p n) :
    ∀ j p, p + j = n + 1 → ∀ x : C n, x ∈ F p n → d n x = 0 →
      IsCoboundaryAt C' d' n (φ n x) → IsCoboundaryAt C d n x := by
  intro j
  induction j with
  | zero =>
    intro p hp x hx _ _
    rw [bot_eq hF hfin (by omega) hx]
    exact cob_zero' d n
  | succ j ih =>
    intro p hp x hx hdx hcob
    have hxc : IsSSCycle C d F (n + 2) p n x := ⟨hx, by rw [hdx]; exact zero_mem _⟩
    cases n with
    | zero =>
      have hb : IsSSBound C' d' G 2 p 0 (φ 0 x) := by
        have e : φ 0 x = 0 := hcob
        show φ 0 x ∈ G (p + 1) 0
        rw [e]; exact zero_mem _
      have hb2 : x ∈ F (p + 1) 0 := (hiso p).1 x hxc hb
      exact ih (p + 1) (by omega) x hb2 hdx hcob
    | succ m =>
      obtain ⟨y', hy'⟩ := hcob
      have hb : IsSSBound C' d' G (m + 1 + 2) p (m + 1) (φ (m + 1) x) := by
        refine (bd_succ hG _ p m _).mpr ⟨y', top_mem hG (by omega) y', ?_⟩
        rw [hy']
        have e : φ (m + 1) x - φ (m + 1) x = 0 := by grind
        rw [e]; exact zero_mem _
      obtain ⟨y, _, hxy⟩ := (bd_succ hF _ p m x).mp ((hiso p).1 x hxc hb)
      have hd1 : d (m + 1) (x - d m y) = 0 := by rw [map_sub, hdx, hC m y]; grind
      have hc1 : IsCoboundaryAt C' d' (m + 1) (φ (m + 1) (x - d m y)) := by
        refine ⟨y' - φ m y, ?_⟩
        rw [map_sub, map_sub, hy', hφ m y]
      obtain ⟨z, hz⟩ := ih (p + 1) (by omega) _ hxy hd1 hc1
      refine ⟨z + y, ?_⟩
      rw [map_add, hz]; grind

theorem h_surj (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ)
    (hfin : IsFiniteFiltration C F) (hfin' : IsFiniteFiltration C' G) (n : ℕ)
    (hiso : ∀ p, IsSSIsoAt C d F C' d' G φ (n + 2) p n) :
    ∀ j p, p + j = n + 1 → ∀ x' : C' n, x' ∈ G p n → d' n x' = 0 →
      ∃ x : C n, d n x = 0 ∧ IsCoboundaryAt C' d' n (x' - φ n x) := by
  intro j
  induction j with
  | zero =>
    intro p hp x' hx' _
    refine ⟨0, map_zero _, ?_⟩
    have e : x' - φ n 0 = 0 := by rw [bot_eq hG hfin' (by omega) hx', map_zero]; grind
    rw [e]; exact cob_zero' d' n
  | succ j ih =>
    intro p hp x' hx' hdx'
    have hx'c : IsSSCycle C' d' G (n + 2) p n x' := ⟨hx', by rw [hdx']; exact zero_mem _⟩
    obtain ⟨x₀, hx₀, hb₀⟩ := (hiso p).2 x' hx'c
    have hdx₀ : d n x₀ = 0 := bot_eq hF hfin (by omega) hx₀.2
    cases n with
    | zero =>
      have hg : x' - φ 0 x₀ ∈ G (p + 1) 0 := hb₀
      have hdg : d' 0 (x' - φ 0 x₀) = 0 := by rw [map_sub, hdx', ← hφ 0 x₀, hdx₀, map_zero]; grind
      obtain ⟨x₁, hx₁, hc⟩ := ih (p + 1) (by omega) _ hg hdg
      refine ⟨x₀ + x₁, by rw [map_add, hdx₀, hx₁]; grind, ?_⟩
      have e : x' - φ 0 (x₀ + x₁) = x' - φ 0 x₀ - φ 0 x₁ := by rw [map_add]; grind
      rw [e]; exact hc
    | succ m =>
      obtain ⟨y', _, hgb⟩ := (bd_succ hG _ p m _).mp hb₀
      have hdg : d' (m + 1) (x' - φ (m + 1) x₀ - d' m y') = 0 := by
        rw [map_sub, map_sub, hdx', ← hφ (m + 1) x₀, hdx₀, map_zero, hC' m y']; grind
      obtain ⟨x₁, hx₁, ⟨z', hz'⟩⟩ := ih (p + 1) (by omega) _ hgb hdg
      refine ⟨x₀ + x₁, by rw [map_add, hdx₀, hx₁]; grind, ⟨z' + y', ?_⟩⟩
      rw [map_add, hz', map_add]; grind

theorem p3b (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) :
    IsFiniteFiltration C F → IsFiniteFiltration C' G →
      (∀ p n, IsSSIsoAt C d F C' d' G φ 2 p n) → ∀ n, IsCohomIsoAt C d C' d' φ n := by
  intro hfin hfin' h2 n
  have hs : ∀ p, IsSSIsoAt C d F C' d' G φ (n + 2) p n :=
    fun p => p3a hC hC' hF hG hφ hφF 2 h2 (n + 2) (by omega) p n
  refine ⟨fun x hdx hc => h_inj hC hC' hF hG hφ hφF hfin n hs (n + 1) 0 (by omega) x (top_mem hF rfl x) hdx hc,
    fun x' hdx' => h_surj hC hC' hF hG hφ hφF hfin hfin' n hs (n + 1) 0 (by omega) x' (top_mem hG rfl x') hdx'⟩

end Step

end D219M513


namespace D219M513

section P1
variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]
  {dh : ∀ a b, A a b →+ A (a + 1) b} {dv : ∀ a b, A a b →+ A a (b + 1)}

theorem as_succ {G : Type} [AddCommGroup G] (a : ℕ) (y : G) : altSign (a + 1) y = -altSign a y := by
  unfold altSign
  by_cases h : a % 2 = 0
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]; grind

theorem as_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (a : ℕ) (y : G) :
    f (altSign a y) = altSign a (f y) := by
  unfold altSign
  by_cases h : a % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, map_neg]

theorem as_zero {G : Type} [AddCommGroup G] (a : ℕ) : altSign a (0 : G) = 0 := by
  unfold altSign
  by_cases h : a % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h]; grind

theorem as_inv {G : Type} [AddCommGroup G] (a : ℕ) (y : G) : altSign a (altSign a y) = y := by
  unfold altSign
  by_cases h : a % 2 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; grind

theorem as_eq_zero {G : Type} [AddCommGroup G] (a : ℕ) (y : G) (h : altSign a y = 0) : y = 0 := by
  rw [← as_inv a y, h, as_zero]

theorem fin_alg {G : Type} [AddCommGroup G] (a : ℕ) (z : G) : 0 + altSign a z + -altSign a (z + 0) = 0 := by
  have e : z + 0 = z := by grind
  rw [e]; grind

theorem kmem {n p : ℕ} (x : Tot A n) :
    x ∈ koszulFilt A p n ↔ ∀ ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, ab.1.1 < p → x ab = 0 := Iff.rfl

theorem dT_ap (n : ℕ) (x : Tot A n) (a b : ℕ) (h : a + b = n + 1) :
    dTot A dh dv n x ⟨(a, b), h⟩ = dHorizAt A dh n x a b h + dVertAt A dv n x a b h := rfl

theorem dH_F {n p : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A p n) (a b : ℕ) (h : a + b = n + 1) (ha : a < p + 1) :
    dHorizAt A dh n x a b h = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    show dh a b (x ⟨(a, b), by omega⟩) = 0
    rw [hx ⟨(a, b), by omega⟩ (by show a < p; omega), map_zero]

theorem dV_F {n p : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A p n) (a b : ℕ) (h : a + b = n + 1) (ha : a < p) :
    dVertAt A dv n x a b h = 0 := by
  cases b with
  | zero => rfl
  | succ b =>
    show altSign a (dv a b (x ⟨(a, b), by omega⟩)) = 0
    rw [hx ⟨(a, b), by omega⟩ ha, map_zero, as_zero]

theorem dT_F {n p : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A p n) : dTot A dh dv n x ∈ koszulFilt A p (n + 1) := by
  intro ab hab
  rcases ab with ⟨⟨a, b⟩, h⟩
  show dHorizAt A dh n x a b h + dVertAt A dv n x a b h = 0
  rw [dH_F hx a b h (by show a < p + 1; have : a < p := hab; omega), dV_F hx a b h hab]; grind

theorem dd_zero (hh : ∀ a b (x : A a b), dh (a + 1) b (dh a b x) = 0)
    (hv : ∀ a b (x : A a b), dv a (b + 1) (dv a b x) = 0)
    (hc : ∀ a b (x : A a b), dh a (b + 1) (dv a b x) = dv (a + 1) b (dh a b x)) :
    IsCochainComplex (Tot A) (dTot A dh dv) := by
  intro n x
  funext ab
  rcases ab with ⟨⟨a, b⟩, h⟩
  show dHorizAt A dh (n + 1) (dTot A dh dv n x) a b h + dVertAt A dv (n + 1) (dTot A dh dv n x) a b h = 0
  have hHH : ∀ a' b' (h' : a' + b' = n + 1), dh a' b' (dHorizAt A dh n x a' b' h') = 0 := by
    intro a' b' h'
    cases a' with
    | zero => exact map_zero _
    | succ a' => exact hh a' b' _
  have hVV : ∀ a' b' (h' : a' + b' = n + 1), dv a' b' (dVertAt A dv n x a' b' h') = 0 := by
    intro a' b' h'
    cases b' with
    | zero => exact map_zero _
    | succ b' =>
      show dv a' (b' + 1) (altSign a' (dv a' b' (x ⟨(a', b'), by omega⟩))) = 0
      rw [as_map, hv, as_zero]
  cases a with
  | zero =>
    cases b with
    | zero => show (0 : A 0 0) + 0 = 0; grind
    | succ b =>
      show (0 : A 0 (b + 1)) + altSign 0 (dv 0 b (dHorizAt A dh n x 0 b (by omega) + dVertAt A dv n x 0 b (by omega))) = 0
      rw [map_add, hVV]
      have : dv 0 b (dHorizAt A dh n x 0 b (by omega)) = 0 := by
        show dv 0 b 0 = 0; exact map_zero _
      rw [this]; rw [show (0 : A 0 (b + 1)) + 0 = 0 by grind, as_zero]; grind
  | succ a =>
    cases b with
    | zero =>
      show dh a 0 (dHorizAt A dh n x a 0 (by omega) + dVertAt A dv n x a 0 (by omega)) + 0 = 0
      rw [map_add, hHH]
      have : dh a 0 (dVertAt A dv n x a 0 (by omega)) = 0 := by
        show dh a 0 0 = 0; exact map_zero _
      rw [this]; grind
    | succ b =>
      show dh a (b + 1) (dHorizAt A dh n x a (b + 1) (by omega) + dVertAt A dv n x a (b + 1) (by omega)) +
        altSign (a + 1) (dv (a + 1) b (dHorizAt A dh n x (a + 1) b (by omega) + dVertAt A dv n x (a + 1) b (by omega))) = 0
      rw [map_add, map_add, hHH, hVV]
      have e1 : dHorizAt A dh n x (a + 1) b (by omega) = dh a b (x ⟨(a, b), by omega⟩) := rfl
      have e2 : dVertAt A dv n x a (b + 1) (by omega) = altSign a (dv a b (x ⟨(a, b), by omega⟩)) := rfl
      rw [e1, e2]
      generalize (x ⟨(a, b), by omega⟩ : A a b) = y
      rw [as_map, as_succ, hc]
      exact fin_alg a _

theorem filt_ok : IsFilteredComplex (Tot A) (dTot A dh dv) (koszulFilt A) := by
  refine ⟨fun n => (AddSubgroup.eq_top_iff' _).mpr (fun x ab hab => absurd hab (Nat.not_lt_zero _)),
    fun p n x hx ab hab => hx ab (by have : ab.1.1 < p := hab; omega), fun p n x hx => dT_F hx⟩

theorem fin_ok : IsFiniteFiltration (Tot A) (koszulFilt A) := by
  intro n
  refine (AddSubgroup.eq_bot_iff_forall _).mpr (fun x hx => ?_)
  funext ab
  exact hx ab (by have := ab.2; show ab.1.1 < n + 1; omega)

def tsgl {n : ℕ} (a b : ℕ) (u : A a b) : Tot A n :=
  fun ab => if hab : ab.1.1 = a ∧ ab.1.2 = b then
    (by rcases ab with ⟨⟨a', b'⟩, _⟩; obtain ⟨h1, h2⟩ := hab; subst h1; subst h2; exact u) else 0

theorem tsgl_self {n : ℕ} (a b : ℕ) (u : A a b) (h : a + b = n) : tsgl (n := n) a b u ⟨(a, b), h⟩ = u := by
  unfold tsgl; rw [dif_pos ⟨rfl, rfl⟩]

theorem tsgl_ne {n : ℕ} (a b : ℕ) (u : A a b) (a' b' : ℕ) (h : a' + b' = n) (hne : ¬ (a' = a ∧ b' = b)) :
    tsgl (n := n) a b u ⟨(a', b'), h⟩ = 0 := by
  unfold tsgl; rw [dif_neg hne]

theorem tsgl_F {n : ℕ} (a b : ℕ) (u : A a b) : tsgl (n := n) a b u ∈ koszulFilt A a n := by
  intro ab hab
  rcases ab with ⟨⟨a', b'⟩, h⟩
  exact tsgl_ne a b u a' b' h (by have : a' < a := hab; omega)

theorem e1_cyc (p q : ℕ) (x : Tot A (p + q)) :
    IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x ↔
      x ∈ koszulFilt A p (p + q) ∧ dv p q (x ⟨(p, q), rfl⟩) = 0 := by
  constructor
  · rintro ⟨hx, hdx⟩
    refine ⟨hx, ?_⟩
    have h1 := hdx ⟨(p, q + 1), by omega⟩ (by show p < p + 1; omega)
    rw [dT_ap, dH_F hx p (q + 1) _ (by omega)] at h1
    have h2 : altSign p (dv p q (x ⟨(p, q), rfl⟩)) = 0 := by
      have e : dVertAt A dv (p + q) x p (q + 1) (by omega) = altSign p (dv p q (x ⟨(p, q), rfl⟩)) := rfl
      rw [← e]; grind
    exact as_eq_zero p _ h2
  · rintro ⟨hx, hdv⟩
    refine ⟨hx, fun ab hab => ?_⟩
    rcases ab with ⟨⟨a, b⟩, h⟩
    by_cases ha : a < p
    · exact dT_F hx ⟨(a, b), h⟩ ha
    · have hab' : a < p + 1 := hab
      obtain rfl : a = p := by omega
      obtain rfl : b = q + 1 := by omega
      rw [dT_ap, dH_F hx a (q + 1) h (by omega)]
      have e : dVertAt A dv (a + q) x a (q + 1) h = altSign a (dv a q (x ⟨(a, q), rfl⟩)) := rfl
      rw [e, hdv, as_zero]; grind

theorem e1_bdn (p q n : ℕ) (hn : p + q = n) (x : Tot A n) (hx : x ∈ koszulFilt A p n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 1 p n x ↔ IsVertCoboundary A dv p q (x ⟨(p, q), hn⟩) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
    constructor
    · intro h; exact h ⟨(0, 0), hn⟩ (by show 0 < 0 + 1; omega)
    · intro hu ab hab
      rcases ab with ⟨⟨a, b⟩, h⟩
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact hu
  | succ m =>
    rw [bd_succ filt_ok 1 p m x]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hyF : y ∈ koszulFilt A p m := fidx (by omega) hy
      have h1 : x ⟨(p, q), hn⟩ - dTot A dh dv m y ⟨(p, q), hn⟩ = 0 := hxy ⟨(p, q), hn⟩ (by show p < p + 1; omega)
      rw [dT_ap, dH_F hyF p q hn (by omega)] at h1
      cases q with
      | zero =>
        show x ⟨(p, 0), hn⟩ = 0
        have e : dVertAt A dv m y p 0 hn = 0 := rfl
        rw [e] at h1; grind
      | succ q =>
        refine ⟨altSign p (y ⟨(p, q), by omega⟩), ?_⟩
        have e : dVertAt A dv m y p (q + 1) hn = altSign p (dv p q (y ⟨(p, q), by omega⟩)) := rfl
        rw [e] at h1
        rw [as_map]; grind
    · intro hu
      cases q with
      | zero =>
        refine ⟨0, zero_mem _, fun ab hab => ?_⟩
        rcases ab with ⟨⟨a, b⟩, h⟩
        show x ⟨(a, b), h⟩ - dTot A dh dv m 0 ⟨(a, b), h⟩ = 0
        rw [map_zero]
        show x ⟨(a, b), h⟩ - (0 : A a b) = 0
        by_cases ha : a < p
        · rw [hx ⟨(a, b), h⟩ ha]; grind
        · have hab' : a < p + 1 := hab
          obtain rfl : a = p := by omega
          obtain rfl : b = 0 := by omega
          have hu' : x ⟨(a, 0), hn⟩ = 0 := hu
          show x ⟨(a, 0), h⟩ - 0 = 0
          rw [hu']; grind
      | succ q =>
        obtain ⟨v, hv⟩ := hu
        refine ⟨tsgl p q (altSign p v), fidx (by omega) (tsgl_F p q _), fun ab hab => ?_⟩
        rcases ab with ⟨⟨a, b⟩, h⟩
        show x ⟨(a, b), h⟩ - dTot A dh dv m (tsgl p q (altSign p v)) ⟨(a, b), h⟩ = 0
        by_cases ha : a < p
        · rw [hx ⟨(a, b), h⟩ ha, dT_F (tsgl_F p q _) ⟨(a, b), h⟩ ha]; grind
        · have hab' : a < p + 1 := hab
          obtain rfl : a = p := by omega
          obtain rfl : b = q + 1 := by omega
          rw [dT_ap, dH_F (tsgl_F a q _) a (q + 1) h (by omega)]
          have e : dVertAt A dv m (tsgl a q (altSign a v)) a (q + 1) h =
              altSign a (dv a q (tsgl (n := m) a q (altSign a v) ⟨(a, q), by omega⟩)) := rfl
          rw [e, tsgl_self, as_map, as_inv, hv]
          grind

theorem tadd_ap {n : ℕ} (x y : Tot A n) (ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }) : (x + y) ab = x ab + y ab := rfl

theorem dV_succ_ap {n : ℕ} (x : Tot A n) (a b : ℕ) (h : a + (b + 1) = n + 1) :
    dVertAt A dv n x a (b + 1) h = altSign a (dv a b (x ⟨(a, b), by omega⟩)) := rfl
theorem dH_succ_ap {n : ℕ} (x : Tot A n) (a b : ℕ) (h : a + 1 + b = n + 1) :
    dHorizAt A dh n x (a + 1) b h = dh a b (x ⟨(a, b), by omega⟩) := rfl
theorem dV_zero_ap {n : ℕ} (x : Tot A n) (a : ℕ) (h : a + 0 = n + 1) : dVertAt A dv n x a 0 h = 0 := rfl

theorem e2_lift (p q : ℕ) (u : A p q) (hu : dv p q u = 0) (hc : IsVertCoboundary A dv (p + 1) q (dh p q u)) :
    ∃ x : Tot A (p + q), IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ∧ x ⟨(p, q), rfl⟩ = u := by
  cases q with
  | zero =>
    have hc' : dh p 0 u = 0 := hc
    refine ⟨tsgl p 0 u, ⟨tsgl_F p 0 u, fun ab hab => ?_⟩, tsgl_self p 0 u rfl⟩
    rcases ab with ⟨⟨a, b⟩, h⟩
    have hab' : a < p + 2 := hab
    by_cases ha : a < p
    · exact dT_F (tsgl_F p 0 u) ⟨(a, b), h⟩ ha
    · rw [dT_ap]
      by_cases ha2 : a = p
      · subst ha2
        obtain rfl : b = 1 := by omega
        rw [dH_F (tsgl_F (n := a + 0) a 0 u) a 1 h (by omega), dV_succ_ap, tsgl_self, hu, as_zero]; grind
      · obtain rfl : a = p + 1 := by omega
        obtain rfl : b = 0 := by omega
        rw [dH_succ_ap, dV_zero_ap, tsgl_self, hc']; grind
  | succ q =>
    obtain ⟨w, hw⟩ := hc
    let x : Tot A (p + (q + 1)) := tsgl p (q + 1) u + tsgl (p + 1) q (altSign p w)
    have hxF : x ∈ koszulFilt A p (p + (q + 1)) :=
      add_mem (tsgl_F p (q + 1) u) ((filt_ok (dh := dh) (dv := dv)).2.1 p _ (tsgl_F (p + 1) q _))
    have hx1 : ∀ h, x ⟨(p, q + 1), h⟩ = u := by
      intro h
      show (tsgl p (q + 1) u + tsgl (p + 1) q (altSign p w) : Tot A (p + (q + 1))) ⟨(p, q + 1), h⟩ = u
      rw [tadd_ap, tsgl_self, tsgl_ne (p + 1) q _ p (q + 1) h (by omega)]; grind
    have hx2 : ∀ h, x ⟨(p + 1, q), h⟩ = altSign p w := by
      intro h
      show (tsgl p (q + 1) u + tsgl (p + 1) q (altSign p w) : Tot A (p + (q + 1))) ⟨(p + 1, q), h⟩ = altSign p w
      rw [tadd_ap, tsgl_self, tsgl_ne p (q + 1) u (p + 1) q h (by omega)]; grind
    refine ⟨x, ⟨hxF, fun ab hab => ?_⟩, hx1 rfl⟩
    rcases ab with ⟨⟨a, b⟩, h⟩
    have hab' : a < p + 2 := hab
    by_cases ha : a < p
    · exact dT_F hxF ⟨(a, b), h⟩ ha
    · rw [dT_ap]
      by_cases ha2 : a = p
      · subst ha2
        obtain rfl : b = q + 2 := by omega
        rw [dH_F hxF a (q + 2) h (by omega), dV_succ_ap, hx1, hu, as_zero]; grind
      · obtain rfl : a = p + 1 := by omega
        obtain rfl : b = q + 1 := by omega
        rw [dH_succ_ap, dV_succ_ap, hx1, hx2, as_map, as_succ, as_inv, hw]; grind

theorem e2_cyc (p q : ℕ) (x : Tot A (p + q))
    (hcyc : IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x) :
    dv p q (x ⟨(p, q), rfl⟩) = 0 ∧ IsVertCoboundary A dv (p + 1) q (dh p q (x ⟨(p, q), rfl⟩)) := by
  obtain ⟨hx, hdx⟩ := hcyc
  refine ⟨((e1_cyc (dh := dh) p q x).mp ⟨hx, fun ab hab => hdx ab (by have : ab.1.1 < p + 1 := hab; show ab.1.1 < p + 2; omega)⟩).2, ?_⟩
  have h1 := hdx ⟨(p + 1, q), by omega⟩ (by show p + 1 < p + 2; omega)
  rw [dT_ap, dH_succ_ap] at h1
  cases q with
  | zero =>
    rw [dV_zero_ap] at h1
    show dh p 0 (x ⟨(p, 0), rfl⟩) = 0
    have e : dh p 0 (x ⟨(p, 0), rfl⟩) = dh p 0 (x ⟨(p, 0), rfl⟩) + 0 := by grind
    rw [e]; exact h1
  | succ q =>
    rw [dV_succ_ap, as_succ] at h1
    refine ⟨altSign p (x ⟨(p + 1, q), by omega⟩), ?_⟩
    rw [as_map]; grind

theorem e2_bdn (p q n : ℕ) (hn : p + q = n) (x : Tot A n) (hx : x ∈ koszulFilt A p n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p n x ↔ IsE2Coboundary A dh dv p q (x ⟨(p, q), hn⟩) := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := ⟨by omega, by omega⟩
    constructor
    · intro h; exact h ⟨(0, 0), hn⟩ (by show 0 < 0 + 1; omega)
    · intro hu ab hab
      rcases ab with ⟨⟨a, b⟩, h⟩
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      exact hu
  | succ m =>
    rw [bd_succ filt_ok 2 p m x]
    cases p with
    | zero =>
      show _ ↔ IsVertCoboundary A dv 0 q (x ⟨(0, q), hn⟩)
      cases q with
      | zero => omega
      | succ q =>
        constructor
        · rintro ⟨y, _, hxy⟩
          have h1 : x ⟨(0, q + 1), hn⟩ - dTot A dh dv m y ⟨(0, q + 1), hn⟩ = 0 := hxy ⟨(0, q + 1), hn⟩ (by show 0 < 0 + 1; omega)
          rw [dT_ap, dV_succ_ap] at h1
          have e0 : dHorizAt A dh m y 0 (q + 1) hn = 0 := rfl
          rw [e0] at h1
          refine ⟨altSign 0 (y ⟨(0, q), by omega⟩), ?_⟩
          rw [as_map] <;> grind
        · rintro ⟨v, hv⟩
          refine ⟨tsgl 0 q (altSign 0 v), fidx (by omega) (tsgl_F (n := m) 0 q _), fun ab hab => ?_⟩
          rcases ab with ⟨⟨a, b⟩, h⟩
          have hab' : a < 0 + 1 := hab
          obtain rfl : a = 0 := by omega
          obtain rfl : b = q + 1 := by omega
          show x ⟨(0, q + 1), h⟩ - dTot A dh dv m (tsgl 0 q (altSign 0 v)) ⟨(0, q + 1), h⟩ = 0
          rw [dT_ap, dV_succ_ap, tsgl_self, as_map, as_inv, hv]
          have e0 : dHorizAt A dh m (tsgl 0 q (altSign 0 v)) 0 (q + 1) h = 0 := rfl
          rw [e0]; grind
    | succ p =>
      show _ ↔ ∃ w : A p q, dv p q w = 0 ∧ IsVertCoboundary A dv (p + 1) q (x ⟨(p + 1, q), hn⟩ - dh p q w)
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyF : y ∈ koszulFilt A p m := fidx (by omega) hy
        refine ⟨y ⟨(p, q), by omega⟩, ?_, ?_⟩
        · have hpq : p + (q + 1) = m + 1 := by omega
          have h1 : x ⟨(p, q + 1), hpq⟩ - dTot A dh dv m y ⟨(p, q + 1), hpq⟩ = 0 :=
            hxy ⟨(p, q + 1), hpq⟩ (by show p < p + 1 + 1; omega)
          rw [hx ⟨(p, q + 1), hpq⟩ (by show p < p + 1; omega), dT_ap,
            dH_F hyF p (q + 1) _ (by omega), dV_succ_ap] at h1
          have h2 : altSign p (dv p q (y ⟨(p, q), by omega⟩)) = 0 := by grind
          exact as_eq_zero p _ h2
        · have h1 : x ⟨(p + 1, q), hn⟩ - dTot A dh dv m y ⟨(p + 1, q), hn⟩ = 0 :=
            hxy ⟨(p + 1, q), hn⟩ (by show p + 1 < p + 1 + 1; omega)
          rw [dT_ap, dH_succ_ap] at h1
          cases q with
          | zero =>
            rw [dV_zero_ap] at h1
            show x ⟨(p + 1, 0), hn⟩ - dh p 0 (y ⟨(p, 0), by omega⟩) = 0
            grind
          | succ q =>
            rw [dV_succ_ap] at h1
            refine ⟨altSign (p + 1) (y ⟨(p + 1, q), by omega⟩), ?_⟩
            rw [as_map]; grind
      · rintro ⟨w, hw, hcob⟩
        cases q with
        | zero =>
          have hc0 : x ⟨(p + 1, 0), hn⟩ - dh p 0 w = 0 := hcob
          refine ⟨tsgl p 0 w, fidx (by omega) (tsgl_F (n := m) p 0 w), fun ab hab => ?_⟩
          rcases ab with ⟨⟨a, b⟩, h⟩
          have hab' : a < p + 1 + 1 := hab
          show x ⟨(a, b), h⟩ - dTot A dh dv m (tsgl p 0 w) ⟨(a, b), h⟩ = 0
          by_cases ha : a < p
          · rw [hx ⟨(a, b), h⟩ (by show a < p + 1; omega), dT_F (tsgl_F p 0 w) ⟨(a, b), h⟩ ha]; grind
          · by_cases ha2 : a = p
            · subst ha2
              obtain rfl : b = 1 := by omega
              rw [hx ⟨(a, 1), h⟩ (by show a < a + 1; omega), dT_ap, dH_F (tsgl_F (n := m) a 0 w) a 1 h (by omega),
                dV_succ_ap, tsgl_self, hw, as_zero]; grind
            · obtain rfl : a = p + 1 := by omega
              obtain rfl : b = 0 := by omega
              rw [dT_ap, dH_succ_ap, dV_zero_ap, tsgl_self]; grind
        | succ q =>
          obtain ⟨v, hv⟩ := hcob
          have hyF : (tsgl p (q + 1) w + tsgl (p + 1) q (altSign (p + 1) v) : Tot A m) ∈ koszulFilt A p m :=
            add_mem (tsgl_F p (q + 1) w) ((filt_ok (dh := dh) (dv := dv)).2.1 p m (tsgl_F (p + 1) q _))
          have hy1 : ∀ h, (tsgl p (q + 1) w + tsgl (p + 1) q (altSign (p + 1) v) : Tot A m) ⟨(p, q + 1), h⟩ = w := by
            intro h
            rw [tadd_ap, tsgl_self, tsgl_ne (p + 1) q _ p (q + 1) h (by omega)]; grind
          have hy2 : ∀ h, (tsgl p (q + 1) w + tsgl (p + 1) q (altSign (p + 1) v) : Tot A m) ⟨(p + 1, q), h⟩ = altSign (p + 1) v := by
            intro h
            rw [tadd_ap, tsgl_self, tsgl_ne p (q + 1) w (p + 1) q h (by omega)]; grind
          refine ⟨tsgl p (q + 1) w + tsgl (p + 1) q (altSign (p + 1) v), fidx (by omega) hyF, fun ab hab => ?_⟩
          rcases ab with ⟨⟨a, b⟩, h⟩
          have hab' : a < p + 1 + 1 := hab
          show x ⟨(a, b), h⟩ - dTot A dh dv m (tsgl p (q + 1) w + tsgl (p + 1) q (altSign (p + 1) v)) ⟨(a, b), h⟩ = 0
          by_cases ha : a < p
          · rw [hx ⟨(a, b), h⟩ (by show a < p + 1; omega), dT_F hyF ⟨(a, b), h⟩ ha]; grind
          · by_cases ha2 : a = p
            · subst ha2
              obtain rfl : b = q + 2 := by omega
              rw [hx ⟨(a, q + 2), h⟩ (by show a < a + 1; omega), dT_ap, dH_F hyF a (q + 2) h (by omega),
                dV_succ_ap, hy1, hw, as_zero]; grind
            · obtain rfl : a = p + 1 := by omega
              obtain rfl : b = q + 1 := by omega
              rw [dT_ap, dH_succ_ap, dV_succ_ap, hy1, hy2, as_map, as_inv, hv]; grind

theorem bd0 {n p : ℕ} (x : Tot A n) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 0 p n x ↔ x ∈ koszulFilt A (p + 1) n := by
  cases n with
  | zero => exact Iff.rfl
  | succ m =>
    show (if (0 : ℕ) = 0 then x ∈ koszulFilt A (p + 1) (m + 1) else
      ∃ y : Tot A m, y ∈ koszulFilt A (p + 1 - 0) m ∧ x - dTot A dh dv m y ∈ koszulFilt A (p + 1) (m + 1)) ↔ _
    rw [if_pos rfl]

theorem p2 (Φ : ∀ n, Tot A n →+ Tot A n)
    (hΦ : ∀ p n (x : Tot A n), x ∈ koszulFilt A p n → Φ n x - x ∈ koszulFilt A (p + 1) n) :
    IsFilteredMap (Tot A) (koszulFilt A) (Tot A) (koszulFilt A) Φ ∧
      (∀ p n, IsSSIsoAt (Tot A) (dTot A dh dv) (koszulFilt A) (Tot A) (dTot A dh dv) (koszulFilt A) Φ 0 p n) := by
  refine ⟨fun p n x hx => ?_, fun p n => ⟨fun x hx hb => ?_, fun x' hx' => ?_⟩⟩
  · have e : Φ n x = (Φ n x - x) + x := by grind
    rw [e]
    exact add_mem ((filt_ok (dh := dh) (dv := dv)).2.1 p n (hΦ p n x hx)) hx
  · have hb' : Φ n x ∈ koszulFilt A (p + 1) n := (bd0 (dh := dh) (dv := dv) _).mp hb
    refine (bd0 (dh := dh) (dv := dv) _).mpr ?_
    have e : x = Φ n x - (Φ n x - x) := by grind
    rw [e]
    exact sub_mem hb' (hΦ p n x hx.1)
  · refine ⟨x', hx', (bd0 (dh := dh) (dv := dv) _).mpr ?_⟩
    have e : x' - Φ n x' = -(Φ n x' - x') := by grind
    rw [e]
    exact neg_mem (hΦ p n x' hx'.1)

end P1
end D219M513

theorem OMA.solution : type_of% @OMA.S_mo_513028.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv hh hv hc
    refine ⟨D219M513.dd_zero hh hv hc, D219M513.filt_ok, D219M513.fin_ok, fun p q x => ⟨D219M513.e1_cyc p q x,
      fun hcyc => D219M513.e1_bdn p q (p + q) rfl x hcyc.1⟩, fun p q => ⟨fun u hu hcob => D219M513.e2_lift p q u hu hcob,
      fun x hcyc => ⟨(D219M513.e2_cyc p q x hcyc).1, (D219M513.e2_cyc p q x hcyc).2,
        D219M513.e2_bdn p q (p + q) rfl x hcyc.1⟩⟩⟩
  · intro A _ dh dv Φ hΦ
    exact D219M513.p2 Φ hΦ
  · intro C _ d F C' _ d' G φ hC hC' hF hG hφ hφF
    exact ⟨D219M513.p3a hC hC' hF hG hφ hφF, D219M513.p3b hC hC' hF hG hφ hφF⟩
