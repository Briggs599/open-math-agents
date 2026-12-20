import OMAStatements.S_mo_236352
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic

/-! Proof of mo-236352 (own work). -/

namespace OMA.S_mo_236352

namespace P235

theorem hsub {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G → H)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : G) : f (x - y) = f x - f y := by
  have h := hf (x - y) y
  rw [show x - y + y = x by grind] at h
  grind

theorem hzero {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G → H)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h := hf 0 0
  rw [show (0 : G) + 0 = 0 by grind] at h
  grind

section F
variable {I : Type} (F : EquivAddCech I)

theorem d0_add (f f' : AddC0 F) (i j : I) :
    deltaAdd0 F (fun i => f i + f' i) i j = deltaAdd0 F f i j + deltaAdd0 F f' i j := by
  unfold deltaAdd0; rw [F.res01_0_add, F.res01_1_add]; grind

theorem d1_add (a a' : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j + a' i j) i j k = deltaAdd1 F a i j k + deltaAdd1 F a' i j k := by
  unfold deltaAdd1; rw [F.res12_0_add, F.res12_1_add, F.res12_2_add]; grind

theorem d1_sub (a a' : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j - a' i j) i j k = deltaAdd1 F a i j k - deltaAdd1 F a' i j k := by
  unfold deltaAdd1
  rw [hsub _ (F.res12_0_add i j k), hsub _ (F.res12_1_add i j k), hsub _ (F.res12_2_add i j k)]; grind

theorem d2_add (c c' : AddC2 F) (i j k l : I) :
    deltaAdd2 F (fun i j k => c i j k + c' i j k) i j k l = deltaAdd2 F c i j k l + deltaAdd2 F c' i j k l := by
  unfold deltaAdd2; rw [F.res23_0_add, F.res23_1_add, F.res23_2_add, F.res23_3_add]; grind

theorem dd1 (f : AddC0 F) (i j k : I) : deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  unfold deltaAdd1 deltaAdd0
  rw [hsub _ (F.res12_0_add i j k), hsub _ (F.res12_1_add i j k), hsub _ (F.res12_2_add i j k)]
  have e1 := F.compat02_0 i j k (f k)
  have e2 := F.compat02_1 i j k (f j)
  have e3 := F.compat02_2 i j k (f i)
  grind

theorem dd2 (a : AddC1 F) (i j k l : I) : deltaAdd2 F (deltaAdd1 F a) i j k l = 0 := by
  unfold deltaAdd2 deltaAdd1
  rw [F.res23_0_add, F.res23_1_add, F.res23_2_add, F.res23_3_add,
    hsub _ (F.res23_0_add i j k l), hsub _ (F.res23_1_add i j k l), hsub _ (F.res23_2_add i j k l),
    hsub _ (F.res23_3_add i j k l)]
  have e0 := F.compat13_0 i j k l (a k l)
  have e1 := F.compat13_1 i j k l (a j l)
  have e2 := F.compat13_2 i j k l (a j k)
  have e3 := F.compat13_3 i j k l (a i l)
  have e4 := F.compat13_4 i j k l (a i k)
  have e5 := F.compat13_5 i j k l (a i j)
  grind

theorem tau_d0 (f : AddC0 F) (i j : I) :
    F.tau1 i j (deltaAdd0 F f i j) = deltaAdd0 F (fun i => F.tau0 i (f i)) i j := by
  unfold deltaAdd0; rw [hsub _ (F.tau1_add i j), F.tau_res01_0, F.tau_res01_1]

theorem tau_d1 (a : AddC1 F) (i j k : I) :
    F.tau2 i j k (deltaAdd1 F a i j k) = deltaAdd1 F (fun i j => F.tau1 i j (a i j)) i j k := by
  unfold deltaAdd1; rw [F.tau2_add, hsub _ (F.tau2_add i j k), F.tau_res12_0, F.tau_res12_1, F.tau_res12_2]

theorem tau_d2 (c : AddC2 F) (i j k l : I) :
    F.tau3 i j k l (deltaAdd2 F c i j k l) = deltaAdd2 F (fun i j k => F.tau2 i j k (c i j k)) i j k l := by
  unfold deltaAdd2
  rw [hsub _ (F.tau3_add i j k l), F.tau3_add, hsub _ (F.tau3_add i j k l),
    F.tau_res23_0, F.tau_res23_1, F.tau_res23_2, F.tau_res23_3]

theorem tau3_zero (i j k l : I) : F.tau3 i j k l 0 = 0 := hzero _ (F.tau3_add i j k l)

end F

section S
variable {I : Type} (S : EquivExpCechSystem I)

theorem iota_d1 (b : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z b i j k) = deltaAdd1 S.A (fun i j => S.iota1 i j (b i j)) i j k := by
  unfold deltaAdd1
  rw [S.iota2_add, hsub _ (S.iota2_add i j k), S.iota_res12_0, S.iota_res12_1, S.iota_res12_2]

theorem iota_d2 (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) = deltaAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) i j k l := by
  unfold deltaAdd2
  rw [hsub _ (S.iota3_add i j k l), S.iota3_add, hsub _ (S.iota3_add i j k l),
    S.iota_res23_0, S.iota_res23_1, S.iota_res23_2, S.iota_res23_3]

theorem exp1_sub (i j : I) (x y : S.A.F1 i j) : S.exp1 i j (x - y) = S.exp1 i j x * (S.exp1 i j y)⁻¹ := by
  apply eq_mul_inv_of_mul_eq; rw [← S.exp1_add, show x - y + y = x by grind]

theorem exp2_sub (i j k : I) (x y : S.A.F2 i j k) :
    S.exp2 i j k (x - y) = S.exp2 i j k x * (S.exp2 i j k y)⁻¹ := by
  apply eq_mul_inv_of_mul_eq; rw [← S.exp2_add, show x - y + y = x by grind]

/-- E3: `δ⁰(exp f) = exp(δ⁰ f)`. -/
theorem E3 (f : AddC0 S.A) (i j : I) :
    deltaMul0 S.M (fun i => S.exp0 i (f i)) i j = S.exp1 i j (deltaAdd0 S.A f i j) := by
  unfold deltaMul0 deltaAdd0; rw [exp1_sub, S.exp_res01_0, S.exp_res01_1]

/-- E4: `δ¹(exp a) = exp(δ¹ a)`. -/
theorem E4 (a : AddC1 S.A) (i j k : I) :
    deltaMul1 S.M (fun i j => S.exp1 i j (a i j)) i j k = S.exp2 i j k (deltaAdd1 S.A a i j k) := by
  unfold deltaMul1 deltaAdd1; rw [S.exp2_add, exp2_sub, S.exp_res12_0, S.exp_res12_1, S.exp_res12_2]

/-- E2: `Nm(exp a) = exp(a + τ a)`. -/
theorem E2 (a : AddC1 S.A) (i j : I) :
    norm1 S (fun i j => S.exp1 i j (a i j)) i j = S.exp1 i j (a i j + S.A.tau1 i j (a i j)) := by
  unfold norm1; rw [S.exp1_add, S.exp1_tau]

noncomputable def lift1 (g : MulC1 S.M) : AddC1 S.A := fun i j => Classical.choose (S.exp1_surj i j (g i j))

theorem lift1_spec (g : MulC1 S.M) (i j : I) : S.exp1 i j (lift1 S g i j) = g i j :=
  Classical.choose_spec (S.exp1_surj i j (g i j))

theorem g_eq (g : MulC1 S.M) : g = fun i j => S.exp1 i j (lift1 S g i j) :=
  funext (fun i => funext (fun j => (lift1_spec S g i j).symm))

noncomputable def lift0 (h : MulC0 S.M) : AddC0 S.A := fun i => Classical.choose (S.exp0_surj i (h i))

theorem h_eq (h : MulC0 S.M) : h = fun i => S.exp0 i (lift0 S h i) :=
  funext (fun i => (Classical.choose_spec (S.exp0_surj i (h i))).symm)

theorem iota1_zero (i j : I) : S.iota1 i j 0 = 0 := hzero _ (S.iota1_add i j)

theorem iota2_zero (i j k : I) : S.iota2 i j k 0 = 0 := hzero _ (S.iota2_add i j k)

theorem iota3_zero (i j k l : I) : S.iota3 i j k l 0 = 0 := hzero _ (S.iota3_add i j k l)

/-- A τ-invariant preimage under `ι¹`. -/
theorem iota1_tau_inv (i j : I) (z : S.Z.F1 i j) (h : S.A.tau1 i j (S.iota1 i j z) = S.iota1 i j z) :
    S.Z.tau1 i j z = z :=
  S.iota1_inj i j _ _ (by rw [S.iota1_tau, h])

end S

end P235

namespace P235

section S
variable {I : Type} (S : EquivExpCechSystem I)

theorem mul_inv_eq_one {G : Type} [CommGroup G] (x y z : G) (h : x = y * z) : x * y⁻¹ * z⁻¹ = 1 := by
  rw [h, mul_comm y z, mul_assoc z y y⁻¹, mul_inv_cancel y, mul_one, mul_inv_cancel z]

theorem p1a (g : MulC1 S.M) (hg : IsMulCocycle1 S.M g) :
    IsInvMul1 S.M (norm1 S g) ∧ IsMulCocycle1 S.M (norm1 S g) := by
  refine ⟨fun i j => ?_, fun i j k => ?_⟩
  · unfold norm1; rw [S.M.tau1_mul, S.M.tau1_invol, mul_comm]
  · have hn : norm1 S g = fun i j => S.exp1 i j (lift1 S g i j + S.A.tau1 i j (lift1 S g i j)) := by
      funext i j; have e := E2 S (lift1 S g) i j; rw [← g_eq S g] at e; exact e
    have hc := hg i j k
    rw [g_eq S g, E4] at hc
    obtain ⟨z, hz⟩ := S.exact2 i j k _ hc
    rw [hn, E4, d1_add, ← tau_d1, ← hz, ← S.iota2_tau, ← S.iota2_add, S.exp2_iota]

theorem p1b (g₁ g₂ : MulC1 S.M) (h : MulCohom1 S.M g₁ g₂) :
    MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂) := by
  obtain ⟨hh, hh_eq⟩ := h
  let f := lift0 S hh
  let a := lift1 S g₂
  refine ⟨fun i => S.exp0 i (f i + S.A.tau0 i (f i)), fun i => ?_, fun i j => ?_⟩
  · rw [← S.exp0_tau, S.A.tau0_add, S.A.tau0_invol]; congr 1; grind
  · have e1 : g₁ i j = S.exp1 i j (a i j + deltaAdd0 S.A f i j) := by
      rw [hh_eq, S.exp1_add, ← E3, ← h_eq, lift1_spec]
    have e2 : norm1 S g₂ i j = S.exp1 i j (a i j + S.A.tau1 i j (a i j)) := by
      have e := E2 S (lift1 S g₂) i j; rw [← g_eq S g₂] at e; exact e
    have e3 : norm1 S g₁ i j = S.exp1 i j ((a i j + deltaAdd0 S.A f i j) +
        S.A.tau1 i j (a i j + deltaAdd0 S.A f i j)) := by
      unfold norm1; rw [e1, ← S.exp1_tau, ← S.exp1_add]
    rw [e3, e2, E3, ← S.exp1_add, d0_add, S.A.tau1_add, tau_d0]
    congr 1; grind

end S

end P235

namespace P235

section S
variable {I : Type} (S : EquivExpCechSystem I)

theorem p1c (g₁ g₂ : MulC1 S.M) (i j : I) :
    norm1 S (mulC1 g₁ g₂) i j = norm1 S g₁ i j * norm1 S g₂ i j := by
  unfold norm1 mulC1; rw [S.M.tau1_mul, mul_mul_mul_comm]

theorem p1d (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) :
    IsInvAdd2 S.Z (transfer2 S c) ∧ IsAddCocycle2 S.Z (transfer2 S c) := by
  refine ⟨fun i j k => ?_, fun i j k l => ?_⟩
  · unfold transfer2; rw [S.Z.tau2_add, S.Z.tau2_invol]; grind
  · unfold transfer2; rw [d2_add, ← tau_d2, hc, tau3_zero]; grind

theorem p1e (c₁ c₂ : AddC2 S.Z) (h : AddCohom2 S.Z c₁ c₂) :
    AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), fun i j => ?_, fun i j k => ?_⟩
  · show S.Z.tau1 i j (b i j + S.Z.tau1 i j (b i j)) = _
    rw [S.Z.tau1_add, S.Z.tau1_invol]; grind
  · unfold transfer2; rw [d1_add, ← tau_d1, hb, S.Z.tau2_add]; grind

theorem p1f (c₁ c₂ : AddC2 S.Z) (i j k : I) :
    transfer2 S (addC2 c₁ c₂) i j k = transfer2 S c₁ i j k + transfer2 S c₂ i j k := by
  unfold transfer2 addC2; rw [S.Z.tau2_add]; grind

theorem p1g (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z) (h : MulCohom1 S.M g₁ g₂)
    (h1 : IsEulerClass S g₁ c₁) (h2 : IsEulerClass S g₂ c₂) : AddCohom2 S.Z c₁ c₂ := by
  obtain ⟨hh, hh_eq⟩ := h
  obtain ⟨a₁, ea₁, da₁⟩ := h1
  obtain ⟨a₂, ea₂, da₂⟩ := h2
  let f := lift0 S hh
  have key : ∀ i j, S.exp1 i j (a₁ i j - a₂ i j - deltaAdd0 S.A f i j) = 1 := by
    intro i j
    rw [exp1_sub, exp1_sub, ea₁, ea₂, ← E3, ← h_eq]
    exact mul_inv_eq_one _ _ _ (hh_eq i j)
  let b : AddC1 S.Z := fun i j => Classical.choose (S.exact1 i j _ (key i j))
  have hb : ∀ i j, S.iota1 i j (b i j) = a₁ i j - a₂ i j - deltaAdd0 S.A f i j :=
    fun i j => Classical.choose_spec (S.exact1 i j _ (key i j))
  refine ⟨b, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  have ha : a₁ = fun i j => a₂ i j + (S.iota1 i j (b i j) + deltaAdd0 S.A f i j) := by
    funext i j; rw [hb]; grind
  rw [S.iota2_add, iota_d1, da₁, da₂, ha, d1_add, d1_add, dd1]; grind

theorem p1h (g₁ g₂ : MulC1 S.M) (c₁ c₂ : AddC2 S.Z) (h1 : IsEulerClass S g₁ c₁)
    (h2 : IsEulerClass S g₂ c₂) : IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂) := by
  obtain ⟨a₁, ea₁, da₁⟩ := h1
  obtain ⟨a₂, ea₂, da₂⟩ := h2
  refine ⟨fun i j => a₁ i j + a₂ i j, fun i j => ?_, fun i j k => ?_⟩
  · show S.exp1 i j (a₁ i j + a₂ i j) = g₁ i j * g₂ i j
    rw [S.exp1_add, ea₁, ea₂]
  · show S.iota2 i j k (c₁ i j k + c₂ i j k) = _
    rw [S.iota2_add, d1_add, da₁, da₂]

/-- The τ-invariant lift `a + τ a` of `Nm(g)`. -/
theorem euler_norm (g : MulC1 S.M) (c : AddC2 S.Z) (h : IsEulerClass S g c) :
    IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  obtain ⟨a, ea, da⟩ := h
  refine ⟨fun i j => a i j + S.A.tau1 i j (a i j), fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
  · show S.A.tau1 i j (a i j + S.A.tau1 i j (a i j)) = _
    rw [S.A.tau1_add, S.A.tau1_invol]; grind
  · show S.exp1 i j (a i j + S.A.tau1 i j (a i j)) = g i j * S.M.tau1 i j (g i j)
    rw [S.exp1_add, S.exp1_tau, ea]
  · unfold transfer2
    rw [S.iota2_add, S.iota2_tau, da, d1_add, tau_d1]

theorem p1i (g : MulC1 S.M) (c : AddC2 S.Z) (h : IsEulerClass S g c) :
    IsInvMul1 S.M (norm1 S g) ∧ IsInvAdd2 S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) ∧
      (∀ c', IsEulerClassInv S (norm1 S g) c' → AddCohom2Inv S.Z c' (transfer2 S c)) := by
  refine ⟨fun i j => ?_, fun i j k => ?_, euler_norm S g c h, fun c' hc' => ?_⟩
  · unfold norm1; rw [S.M.tau1_mul, S.M.tau1_invol, mul_comm]
  · unfold transfer2; rw [S.Z.tau2_add, S.Z.tau2_invol]; grind
  · obtain ⟨a', ia', ea', da'⟩ := hc'
    obtain ⟨a, ia, ea, da⟩ := euler_norm S g c h
    have key : ∀ i j, S.exp1 i j (a' i j - a i j) = 1 := by
      intro i j; rw [exp1_sub, ea', ea, mul_inv_cancel]
    let z : AddC1 S.Z := fun i j => Classical.choose (S.exact1 i j _ (key i j))
    have hz : ∀ i j, S.iota1 i j (z i j) = a' i j - a i j :=
      fun i j => Classical.choose_spec (S.exact1 i j _ (key i j))
    refine ⟨z, fun i j => ?_, fun i j k => S.iota2_inj i j k _ _ ?_⟩
    · apply iota1_tau_inv
      rw [hz, hsub _ (S.A.tau1_add i j), ia, ia']
    · have ha : a' = fun i j => a i j + S.iota1 i j (z i j) := by
        funext i j; rw [hz]; grind
      rw [S.iota2_add, iota_d1, da', da, ha, d1_add]

end S

end P235

namespace P235

section S
variable {I : Type} (S : EquivExpCechSystem I)

theorem p2 : (∀ g, IsInvMul1 S.M g → norm1 S g = mulC1 g g) ∧
    (∀ c, IsInvAdd2 S.Z c → transfer2 S c = addC2 c c) := by
  refine ⟨fun g hg => ?_, fun c hc => ?_⟩
  · funext i j; unfold norm1 mulC1; rw [hg]
  · funext i j k; unfold transfer2 addC2; rw [hc]

theorem exp1_iota_add (i j : I) (x : S.A.F1 i j) (z : S.Z.F1 i j) :
    S.exp1 i j (S.iota1 i j z + x) = S.exp1 i j x := by
  rw [S.exp1_add, S.exp1_iota, one_mul]

theorem iota_cocycle (c : AddC2 S.Z) (hc : IsAddCocycle2 S.Z c) :
    IsAddCocycle2 S.A (fun i j k => S.iota2 i j k (c i j k)) := by
  intro i j k l; rw [← iota_d2, hc, iota3_zero]

theorem diff_cocycle (a : AddC1 S.A) (b : AddC1 S.Z)
    (h : ∀ i j k, deltaAdd1 S.A a i j k = deltaAdd1 S.A (fun i j => S.iota1 i j (b i j)) i j k) :
    IsAddCocycle1 S.A (fun i j => a i j - S.iota1 i j (b i j)) := by
  intro i j k; rw [d1_sub, h]; grind

theorem p3 (hA : IsAcyclic12 S.A) (hAi : IsAcyclic12Inv S.A) :
    (∀ g c, IsEulerClass S g c → IsAddCoboundary2 S.Z c → IsMulCoboundary1 S.M g) ∧
    (∀ c, IsAddCocycle2 S.Z c → ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c) ∧
    (∀ g c, IsInvMul1 S.M g → IsEulerClassInv S g c → IsAddCoboundary2Inv S.Z c →
      IsMulCoboundary1Inv S.M g) ∧
    (∀ c, IsInvAdd2 S.Z c → IsAddCocycle2 S.Z c →
      ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c) ∧
    (∀ g g' c c', IsEulerClass S g c → IsInvMul1 S.M g' → IsEulerClassInv S g' c' →
      AddCohom2Inv S.Z c' (transfer2 S c) → MulCohom1Inv S.M g' (norm1 S g)) := by
  refine ⟨fun g c hgc hcb => ?_, fun c hc => ?_, fun g c _ hgc hcb => ?_, fun c hci hc => ?_,
    fun g g' c c' hgc _ hg' hcc => ?_⟩
  · obtain ⟨a, ea, da⟩ := hgc
    obtain ⟨b, hb⟩ := hcb
    obtain ⟨f, hf⟩ := hA.1 _ (diff_cocycle S a b (fun i j k => by rw [← da, hb, iota_d1]))
    refine ⟨fun i => S.exp0 i (f i), fun i j => ?_⟩
    rw [E3, ← hf, ← ea]
    rw [← exp1_iota_add S i j (a i j - S.iota1 i j (b i j)) (b i j)]
    congr 1; grind
  · obtain ⟨a, ha⟩ := hA.2 _ (iota_cocycle S c hc)
    refine ⟨fun i j => S.exp1 i j (a i j), fun i j k => ?_, a, fun i j => rfl, ha⟩
    rw [E4, ← ha, S.exp2_iota]
  · obtain ⟨a, ia, ea, da⟩ := hgc
    obtain ⟨b, ib, hb⟩ := hcb
    obtain ⟨f, fi, hf⟩ := hAi.1 _ (fun i j => by
        show S.A.tau1 i j (a i j - S.iota1 i j (b i j)) = _
        rw [hsub _ (S.A.tau1_add i j), ia, ← S.iota1_tau, ib])
      (diff_cocycle S a b (fun i j k => by rw [← da, hb, iota_d1]))
    refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
    · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
      rw [← S.exp0_tau, fi]
    · rw [E3, ← hf, ← ea]
      rw [← exp1_iota_add S i j (a i j - S.iota1 i j (b i j)) (b i j)]
      congr 1; grind
  · obtain ⟨a, ai, ha⟩ := hAi.2 _ (fun i j k => by
        show S.A.tau2 i j k (S.iota2 i j k (c i j k)) = _
        rw [← S.iota2_tau, hci]) (iota_cocycle S c hc)
    refine ⟨fun i j => S.exp1 i j (a i j), fun i j => ?_, fun i j k => ?_, a, ai, fun i j => rfl, ha⟩
    · show S.M.tau1 i j (S.exp1 i j (a i j)) = S.exp1 i j (a i j)
      rw [← S.exp1_tau, ai]
    · rw [E4, ← ha, S.exp2_iota]
  · obtain ⟨as, ias, eas, das⟩ := euler_norm S g c hgc
    obtain ⟨a', ia', ea', da'⟩ := hg'
    obtain ⟨b, ib, hb⟩ := hcc
    let d : AddC1 S.A := fun i j => a' i j - as i j
    obtain ⟨f, fi, hf⟩ := hAi.1 (fun i j => d i j - S.iota1 i j (b i j))
      (fun i j => by
        show S.A.tau1 i j (a' i j - as i j - S.iota1 i j (b i j)) = _
        rw [hsub _ (S.A.tau1_add i j), hsub _ (S.A.tau1_add i j), ia', ias, ← S.iota1_tau, ib])
      (diff_cocycle S d b (fun i j k => by
        show deltaAdd1 S.A (fun i j => a' i j - as i j) i j k = _
        rw [d1_sub, ← da', ← das, hb, S.iota2_add, iota_d1]; grind))
    refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
    · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
      rw [← S.exp0_tau, fi]
    · rw [E3, ← hf, ← ea', ← eas, ← S.exp1_add,
        ← exp1_iota_add S i j (as i j + (d i j - S.iota1 i j (b i j))) (b i j)]
      congr 1; show _ = _ + (_ + (a' i j - as i j - _)); grind

end S

end P235

namespace P235

abbrev V : Type := Int × Int

def swV (v : V) : V := (v.2, v.1)

theorem swV_add (x y : V) : swV (x + y) = swV x + swV y := rfl

def ZC : EquivAddCech (Fin 4) where
  F0 _ := PUnit
  F1 _ _ := PUnit
  F2 _ _ _ := V
  F3 _ _ _ _ := V
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  inst3 _ _ _ _ := inferInstance
  res01_0 _ _ _ := PUnit.unit
  res01_1 _ _ _ := PUnit.unit
  res12_0 _ _ _ _ := (0 : V)
  res12_1 _ _ _ _ := (0 : V)
  res12_2 _ _ _ _ := (0 : V)
  res23_0 _ _ _ _ x := x
  res23_1 _ _ _ _ x := x
  res23_2 _ _ _ _ x := x
  res23_3 _ _ _ _ x := x
  res01_0_add _ _ _ _ := rfl
  res01_1_add _ _ _ _ := rfl
  res12_0_add _ _ _ _ _ := rfl
  res12_1_add _ _ _ _ _ := rfl
  res12_2_add _ _ _ _ _ := rfl
  res23_0_add _ _ _ _ _ _ := rfl
  res23_1_add _ _ _ _ _ _ := rfl
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ x := x
  tau1 _ _ x := x
  tau2 _ _ _ x := swV x
  tau3 _ _ _ _ x := swV x
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau3_invol _ _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

def AC : EquivAddCech (Fin 4) where
  F0 _ := V
  F1 _ _ := V
  F2 _ _ _ := V
  F3 _ _ _ _ := V
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  inst3 _ _ _ _ := inferInstance
  res01_0 _ _ x := x
  res01_1 _ _ x := x
  res12_0 _ _ _ x := x
  res12_1 _ _ _ x := x
  res12_2 _ _ _ x := x
  res23_0 _ _ _ _ x := x
  res23_1 _ _ _ _ x := x
  res23_2 _ _ _ _ x := x
  res23_3 _ _ _ _ x := x
  res01_0_add _ _ _ _ := rfl
  res01_1_add _ _ _ _ := rfl
  res12_0_add _ _ _ _ _ := rfl
  res12_1_add _ _ _ _ _ := rfl
  res12_2_add _ _ _ _ _ := rfl
  res23_0_add _ _ _ _ _ _ := rfl
  res23_1_add _ _ _ _ _ _ := rfl
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ x := swV x
  tau1 _ _ x := swV x
  tau2 _ _ _ x := swV x
  tau3 _ _ _ _ x := swV x
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau3_invol _ _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

abbrev MV : Type := Multiplicative V

def swM (m : MV) : MV := swV m

def MC : EquivMulCech (Fin 4) where
  G0 _ := MV
  G1 _ _ := MV
  G2 _ _ _ := PUnit
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  res01_0 _ _ x := x
  res01_1 _ _ x := x
  res12_0 _ _ _ _ := PUnit.unit
  res12_1 _ _ _ _ := PUnit.unit
  res12_2 _ _ _ _ := PUnit.unit
  res01_0_mul _ _ _ _ := rfl
  res01_1_mul _ _ _ _ := rfl
  res12_0_mul _ _ _ _ _ := rfl
  res12_1_mul _ _ _ _ _ := rfl
  res12_2_mul _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  tau0 _ x := swM x
  tau1 _ _ x := swM x
  tau2 _ _ _ x := x
  tau0_mul _ _ _ := rfl
  tau1_mul _ _ _ _ := rfl
  tau2_mul _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl

def SC : EquivExpCechSystem (Fin 4) where
  Z := ZC
  A := AC
  M := MC
  iota0 _ _ := (0 : V)
  iota1 _ _ _ := (0 : V)
  iota2 _ _ _ x := x
  iota3 _ _ _ _ x := x
  iota0_add _ _ _ := by show (0 : V) = 0 + 0; grind
  iota1_add _ _ _ _ := by show (0 : V) = 0 + 0; grind
  iota2_add _ _ _ _ _ := rfl
  iota3_add _ _ _ _ _ _ := rfl
  iota1_inj _ _ _ _ _ := rfl
  iota2_inj _ _ _ _ _ h := h
  iota3_inj _ _ _ _ _ _ h := h
  iota_res01_0 _ _ _ := rfl
  iota_res01_1 _ _ _ := rfl
  iota_res12_0 _ _ _ _ := rfl
  iota_res12_1 _ _ _ _ := rfl
  iota_res12_2 _ _ _ _ := rfl
  iota_res23_0 _ _ _ _ _ := rfl
  iota_res23_1 _ _ _ _ _ := rfl
  iota_res23_2 _ _ _ _ _ := rfl
  iota_res23_3 _ _ _ _ _ := rfl
  iota1_tau _ _ _ := rfl
  iota2_tau _ _ _ _ := rfl
  exp0 _ x := (x : MV)
  exp1 _ _ x := (x : MV)
  exp2 _ _ _ _ := PUnit.unit
  exp0_add _ _ _ := rfl
  exp1_add _ _ _ _ := rfl
  exp2_add _ _ _ _ _ := rfl
  exp_res01_0 _ _ _ := rfl
  exp_res01_1 _ _ _ := rfl
  exp_res12_0 _ _ _ _ := rfl
  exp_res12_1 _ _ _ _ := rfl
  exp_res12_2 _ _ _ _ := rfl
  exp0_tau _ _ := rfl
  exp1_tau _ _ _ := rfl
  exp1_iota _ _ _ := rfl
  exp2_iota _ _ _ _ := rfl
  exact1 _ _ a h := ⟨PUnit.unit, h.symm⟩
  exact2 _ _ _ a _ := ⟨a, rfl⟩
  exp0_surj _ m := ⟨m, rfl⟩
  exp1_surj _ _ m := ⟨m, rfl⟩
  exp0_inv_surj _ m h := ⟨m, h, rfl⟩
  exp1_inv_surj _ _ m h := ⟨m, h, rfl⟩

end P235

namespace P235

def aV (i j : Fin 4) : V := if i = 0 ∧ j = 1 then ((1 : Int), (0 : Int)) else 0

def cV (i j k : Fin 4) : V := aV j k - aV i k + aV i j

def aW : AddC1 SC.A := aV

def cW : AddC2 SC.Z := cV

def gW : MulC1 SC.M := fun i j => SC.exp1 i j (aW i j)

theorem cV_val : cV 1 0 1 = ((1 : Int), (0 : Int)) := by
  unfold cV aV
  rw [if_pos (And.intro rfl rfl), if_neg (by decide), if_neg (by decide)]
  grind

theorem contra5 (h : cV 1 0 1 = (0 : V) - 0 + 0) : False := by
  rw [cV_val] at h; exact absurd (congrArg Prod.fst h) (by decide)

theorem contra6 (h : cV 1 0 1 = swV (cV 1 0 1) + ((0 : V) - 0 + 0)) : False := by
  rw [cV_val] at h; exact absurd (congrArg Prod.fst h) (by decide)

theorem contra7 (h : cV 1 0 1 + swV (cV 1 0 1) = (0 : V) - 0 + 0) : False := by
  rw [cV_val] at h; exact absurd (congrArg Prod.fst h) (by decide)

theorem acyc1 (a : Fin 4 → Fin 4 → V) (h : ∀ i j, a i j - a 0 j + a 0 i = 0) (i j : Fin 4) :
    a i j = a 0 j - a 0 i := by
  have := h i j; grind

theorem acyc2 (c : Fin 4 → Fin 4 → Fin 4 → V) (h : ∀ i j k, c i j k - c 0 j k + c 0 i k - c 0 i j = 0)
    (i j k : Fin 4) : c i j k = c 0 j k - c 0 i k + c 0 i j := by
  have := h i j k; grind

theorem p4 : ∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
      IsAcyclic12 S.A ∧
      IsAcyclic12Inv S.A ∧
      IsMulCocycle1 S.M g ∧
      IsAddCocycle2 S.Z c ∧
      IsEulerClass S g c ∧
      ¬ IsAddCoboundary2 S.Z c ∧
      ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧
      ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c) := by
  have he : IsEulerClass SC gW cW := ⟨aW, fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨SC, gW, cW, ⟨fun a ha => ?_, fun c hc => ?_⟩, ⟨fun a hi ha => ?_, fun c hi hc => ?_⟩,
    fun _ _ _ => rfl, fun i j k l => dd2 SC.A aW i j k l, he, ?_, ?_, ?_, euler_norm SC gW cW he⟩
  · exact ⟨fun i => a 0 i, fun i j => acyc1 a (fun i j => ha 0 i j) i j⟩
  · exact ⟨fun i j => c 0 i j, fun i j k => acyc2 c (fun i j k => hc 0 i j k) i j k⟩
  · exact ⟨fun i => a 0 i, fun i => hi 0 i, fun i j => acyc1 a (fun i j => ha 0 i j) i j⟩
  · exact ⟨fun i j => c 0 i j, fun i j => hi 0 i j, fun i j k => acyc2 c (fun i j k => hc 0 i j k) i j k⟩
  · rintro ⟨b, hb⟩; exact contra5 (hb 1 0 1)
  · rintro ⟨b, hb⟩; exact contra6 (hb 1 0 1)
  · rintro ⟨b, _, hb⟩; exact contra7 (hb 1 0 1)

end P235


end OMA.S_mo_236352

open OMA.S_mo_236352 in
theorem OMA.solution : type_of% @OMA.S_mo_236352.main :=
  ⟨fun _ S => ⟨P235.p1a S, P235.p1b S, P235.p1c S, P235.p1d S, P235.p1e S, P235.p1f S,
      P235.p1g S, P235.p1h S, P235.p1i S⟩,
    fun _ S => P235.p2 S,
    fun _ S hA hAi => P235.p3 S hA hAi,
    P235.p4⟩
