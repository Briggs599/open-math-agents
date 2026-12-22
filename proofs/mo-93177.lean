import OMAStatements.S_mo_93177
import Mathlib

/-! Own proof of mo-93177 (lane D188).
All parts are direct semilinear algebra. For the dual intersection identity `(3)` we pick, for
every `x`, a decomposition `x = l + F y` (`M = L + FM`) and put `η x = σ (φ y)`; this is well
defined because `F y ∈ L` forces `F y = p l''`, hence `y = V l''` (injectivity of `F`) and
`σ (φ (V l'')) = ψ l'' = 0`. For `(4)` we pick `l` with `π x = V l` (unique by injectivity of
`V`) and put `φ x = σ⁻¹ (χ l)`. -/

namespace OMA.S_mo_93177.Proof

open OMA.S_mo_93177

theorem addsub {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A → B}
    (hf : ∀ x y : A, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  have h := hf (x - y) y
  rw [sub_add_cancel] at h
  rw [h]
  abel

section

variable {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
  {p : W} {σ σInv : W → W} {F V : M → M} {L : M → Prop}

theorem Lsub (hL : IsWSubmodule W L) {x y : M} (hx : L x) (hy : L y) : L (x - y) := by
  obtain ⟨_, Ladd, Lsmul⟩ := hL
  rw [sub_eq_add_neg, ← neg_one_smul W y]
  exact Ladd _ _ hx (Lsmul _ _ hy)

theorem part1 (hA : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (φ : M → W) (hφ : IsWLinear W φ) :
    IsWLinear W (dualF σ V φ) ∧
    IsWLinear W (dualV σInv F φ) ∧
    (∀ a : W, ∀ x : M, dualF σ V (fun y => a * φ y) x = σ a * dualF σ V φ x) ∧
    (∀ a : W, ∀ x : M, dualV σInv F (fun y => a * φ y) x = σInv a * dualV σInv F φ x) ∧
    (∀ x : M, dualF σ V (dualV σInv F φ) x = p * φ x) ∧
    (∀ x : M, dualV σInv F (dualF σ V φ) x = p * φ x) := by
  obtain ⟨σadd, σmul, iadd, imul, σi, iσ, _⟩ := hA
  obtain ⟨⟨Fadd, Fsmul, Vadd, Vsmul, FV, VF, _⟩, _, _, _⟩ := hH
  obtain ⟨φadd, φsmul⟩ := hφ
  refine ⟨⟨fun x y => ?_, fun a x => ?_⟩, ⟨fun x y => ?_, fun a x => ?_⟩, fun a x => ?_,
    fun a x => ?_, fun x => ?_, fun x => ?_⟩
  · show σ (φ (V (x + y))) = σ (φ (V x)) + σ (φ (V y))
    rw [Vadd, φadd, σadd]
  · show σ (φ (V (a • x))) = a • σ (φ (V x))
    rw [Vsmul, φsmul]
    simp only [smul_eq_mul]
    rw [σmul, σi]
  · show σInv (φ (F (x + y))) = σInv (φ (F x)) + σInv (φ (F y))
    rw [Fadd, φadd, iadd]
  · show σInv (φ (F (a • x))) = a • σInv (φ (F x))
    rw [Fsmul, φsmul]
    simp only [smul_eq_mul]
    rw [imul, iσ]
  · show σ (a * φ (V x)) = σ a * σ (φ (V x))
    rw [σmul]
  · show σInv (a * φ (F x)) = σInv a * σInv (φ (F x))
    rw [imul]
  · show σ (σInv (φ (F (V x)))) = p * φ x
    rw [σi, FV, φsmul, smul_eq_mul]
  · show σInv (σ (φ (V (F x)))) = p * φ x
    rw [iσ, VF, φsmul, smul_eq_mul]

theorem Finj (hH : IsHondaSystem p σ σInv F V L) (x y : M) (h : F x = F y) : x = y := by
  obtain ⟨⟨_, _, _, _, _, VF, tf⟩, _, _, _⟩ := hH
  have h1 : p • (x - y) = 0 := by rw [smul_sub, ← VF x, ← VF y, h, sub_self]
  exact sub_eq_zero.1 (tf _ h1)

theorem Vinj (hH : IsHondaSystem p σ σInv F V L) (x y : M) (h : V x = V y) : x = y := by
  obtain ⟨⟨_, _, _, _, FV, _, tf⟩, _, _, _⟩ := hH
  have h1 : p • (x - y) = 0 := by rw [smul_sub, ← FV x, ← FV y, h, sub_self]
  exact sub_eq_zero.1 (tf _ h1)

theorem part2c (hA : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (l m : M) (hl : L l) (h : V l = p • m) : ∃ l' : M, L l' ∧ V l = p • V l' := by
  obtain ⟨_, _, _, _, _, iσ, σp⟩ := hA
  obtain ⟨⟨_, Fsmul, _, Vsmul, FV, _, tf⟩, _, _, inter⟩ := hH
  have ip : σInv p = p := by
    have h0 := iσ p
    rwa [σp] at h0
  have h1 : p • l = p • F m := by rw [← FV l, h, Fsmul, σp]
  have h2 : l = F m := by
    have h3 := tf (l - F m) (by rw [smul_sub, h1, sub_self])
    exact sub_eq_zero.1 h3
  obtain ⟨l', hl', hl'eq⟩ := inter l m hl h2
  refine ⟨l', hl', ?_⟩
  rw [hl'eq, Vsmul, ip]

theorem part3a (hA : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (φ : M → W) (hφ : dualSubmodule W L φ) :
    ∃ ψ : M → W, IsWLinear W ψ ∧ ∀ x : M, p * φ x = dualF σ V ψ x := by
  obtain ⟨hφl, _⟩ := hφ
  refine ⟨dualV σInv F φ, (part1 hA hH φ hφl).2.1, fun x => ?_⟩
  obtain ⟨_, _, _, _, σi, _, _⟩ := hA
  obtain ⟨⟨_, _, _, _, FV, _, _⟩, _, _, _⟩ := hH
  obtain ⟨_, φsmul⟩ := hφl
  show p * φ x = σ (σInv (φ (F (V x))))
  rw [σi, FV, φsmul, smul_eq_mul]

theorem part3b (hA : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (ψ φ : M → W) (hψ : dualSubmodule W L ψ) (hφ : IsWLinear W φ)
    (hψφ : ∀ x : M, ψ x = dualF σ V φ x) :
    ∃ η : M → W, dualSubmodule W L η ∧ ∀ x : M, ψ x = p * η x := by
  have hFinj := Finj hH
  obtain ⟨σadd, σmul, _, _, σi, _, σp⟩ := hA
  obtain ⟨⟨Fadd, Fsmul, _, _, FV, VF, _⟩, hLsub, gen, inter⟩ := hH
  have hL' := hLsub
  obtain ⟨_, Ladd, Lsmul⟩ := hL'
  obtain ⟨⟨ψadd, _⟩, ψL⟩ := hψ
  obtain ⟨φadd, φsmul⟩ := hφ
  have K : ∀ y : M, L (F y) → σ (φ y) = 0 := by
    intro y hy
    obtain ⟨l'', hl'', he⟩ := inter (F y) y hy rfl
    have hy' : y = V l'' := hFinj y (V l'') (by rw [he, FV])
    rw [hy']
    have h0 := hψφ l''
    rw [ψL l'' hl''] at h0
    exact h0.symm
  have WD : ∀ l1 y1 l2 y2 : M, L l1 → L l2 → l1 + F y1 = l2 + F y2 →
      σ (φ y1) = σ (φ y2) := by
    intro l1 y1 l2 y2 h1 h2 e
    have hF : F (y1 - y2) = l2 - l1 := by
      rw [addsub Fadd]
      calc F y1 - F y2 = (l1 + F y1) - l1 - F y2 := by abel
        _ = (l2 + F y2) - l1 - F y2 := by rw [e]
        _ = l2 - l1 := by abel
    have h3 := K (y1 - y2) (by rw [hF]; exact Lsub hLsub h2 h1)
    rw [addsub φadd, addsub σadd] at h3
    exact sub_eq_zero.1 h3
  choose lf yf hlf hxf using gen
  refine ⟨fun x => σ (φ (yf x)), ⟨⟨fun x1 x2 => ?_, fun a x => ?_⟩, fun l hl => ?_⟩, fun x => ?_⟩
  · show σ (φ (yf (x1 + x2))) = σ (φ (yf x1)) + σ (φ (yf x2))
    have e : lf (x1 + x2) + F (yf (x1 + x2)) = (lf x1 + lf x2) + F (yf x1 + yf x2) := by
      calc lf (x1 + x2) + F (yf (x1 + x2)) = x1 + x2 := (hxf _).symm
        _ = (lf x1 + F (yf x1)) + (lf x2 + F (yf x2)) := by rw [← hxf x1, ← hxf x2]
        _ = (lf x1 + lf x2) + F (yf x1 + yf x2) := by rw [Fadd]; abel
    rw [WD _ _ _ _ (hlf _) (Ladd _ _ (hlf x1) (hlf x2)) e, φadd, σadd]
  · show σ (φ (yf (a • x))) = a • σ (φ (yf x))
    have e : lf (a • x) + F (yf (a • x)) = a • lf x + F (σInv a • yf x) := by
      calc lf (a • x) + F (yf (a • x)) = a • x := (hxf _).symm
        _ = a • (lf x + F (yf x)) := by rw [← hxf x]
        _ = a • lf x + F (σInv a • yf x) := by rw [Fsmul, σi, smul_add]
    rw [WD _ _ _ _ (hlf _) (Lsmul _ _ (hlf x)) e, φsmul, smul_eq_mul, smul_eq_mul, σmul, σi]
  · show σ (φ (yf l)) = 0
    apply K
    have h0 := hxf l
    have e : F (yf l) = l - lf l := by
      calc F (yf l) = (lf l + F (yf l)) - lf l := by abel
        _ = l - lf l := by rw [← h0]
    rw [e]
    exact Lsub hLsub hl (hlf l)
  · show ψ x = p * σ (φ (yf x))
    calc ψ x = ψ (lf x + F (yf x)) := by rw [← hxf x]
      _ = ψ (lf x) + ψ (F (yf x)) := ψadd _ _
      _ = σ (φ (V (F (yf x)))) := by
          rw [ψL _ (hlf x), zero_add]
          exact hψφ _
      _ = p * σ (φ (yf x)) := by rw [VF, φsmul, smul_eq_mul, σmul, σp]

theorem part4 (hA : IsFrobeniusAuto p σ σInv) (hH : IsHondaSystem p σ σInv F V L)
    (π : M → M) (hπ : IsWLinear W π) (hπV : ∀ x : M, ∃ l : M, L l ∧ π x = V l)
    (hπfix : ∀ l : M, L l → π (V l) = V l) (χ : M → W) (hχ : IsWLinear W χ) :
    ∃ α φ : M → W, dualSubmodule W L α ∧ IsWLinear W φ ∧
      ∀ x : M, χ x = α x + dualF σ V φ x := by
  have hVinj := Vinj hH
  have hA' := hA
  have hH' := hH
  obtain ⟨σadd, σmul, iadd, imul, σi, iσ, _⟩ := hA'
  obtain ⟨⟨_, _, Vadd, Vsmul, _, _, _⟩, _, _, _⟩ := hH'
  obtain ⟨πadd, πsmul⟩ := hπ
  obtain ⟨χadd, χsmul⟩ := hχ
  choose lπ _ hlπ using hπV
  have key : ∀ x l : M, π x = V l → lπ x = l := fun x l h =>
    hVinj _ _ (by rw [← hlπ x, h])
  have φlin : IsWLinear W (fun y => σInv (χ (lπ y))) := by
    refine ⟨fun y1 y2 => ?_, fun a y => ?_⟩
    · have e : lπ (y1 + y2) = lπ y1 + lπ y2 :=
        key _ _ (by rw [πadd, hlπ y1, hlπ y2, Vadd])
      show σInv (χ (lπ (y1 + y2))) = σInv (χ (lπ y1)) + σInv (χ (lπ y2))
      rw [e, χadd, iadd]
    · have e : lπ (a • y) = σ a • lπ y :=
        key _ _ (by rw [πsmul, hlπ y, Vsmul, iσ])
      show σInv (χ (lπ (a • y))) = a • σInv (χ (lπ y))
      rw [e, χsmul, smul_eq_mul, smul_eq_mul, imul, iσ]
  obtain ⟨⟨dFadd, dFsmul⟩, _⟩ := part1 hA hH _ φlin
  refine ⟨fun x => χ x - dualF σ V (fun y => σInv (χ (lπ y))) x, fun y => σInv (χ (lπ y)),
    ⟨⟨fun x y => ?_, fun a x => ?_⟩, fun l hl => ?_⟩, φlin, fun x => ?_⟩
  · show χ (x + y) - dualF σ V (fun y => σInv (χ (lπ y))) (x + y) =
      (χ x - dualF σ V (fun y => σInv (χ (lπ y))) x) +
        (χ y - dualF σ V (fun y => σInv (χ (lπ y))) y)
    rw [χadd, dFadd]
    abel
  · show χ (a • x) - dualF σ V (fun y => σInv (χ (lπ y))) (a • x) =
      a • (χ x - dualF σ V (fun y => σInv (χ (lπ y))) x)
    rw [χsmul, dFsmul, smul_sub]
  · show χ l - σ (σInv (χ (lπ (V l)))) = 0
    rw [σi, key (V l) l (hπfix l hl), sub_self]
  · show χ x = (χ x - dualF σ V (fun y => σInv (χ (lπ y))) x) +
      dualF σ V (fun y => σInv (χ (lπ y))) x
    rw [sub_add_cancel]

end

theorem main_proof :
    ∀ {W M : Type} [CommRing W] [AddCommGroup M] [Module W M]
      (p : W) (σ σInv : W → W) (F V : M → M) (L : M → Prop),
    IsFrobeniusAuto p σ σInv →
    IsHondaSystem p σ σInv F V L →
    ((∀ φ : M → W, IsWLinear W φ →
        IsWLinear W (dualF σ V φ) ∧
        IsWLinear W (dualV σInv F φ) ∧
        (∀ a : W, ∀ x : M, dualF σ V (fun y => a * φ y) x = σ a * dualF σ V φ x) ∧
        (∀ a : W, ∀ x : M, dualV σInv F (fun y => a * φ y) x = σInv a * dualV σInv F φ x) ∧
        (∀ x : M, dualF σ V (dualV σInv F φ) x = p * φ x) ∧
        (∀ x : M, dualV σInv F (dualF σ V φ) x = p * φ x)) ∧
     (∀ φ ψ : M → W, ∀ x : M,
        dualF σ V (fun y => φ y + ψ y) x = dualF σ V φ x + dualF σ V ψ x ∧
        dualV σInv F (fun y => φ y + ψ y) x = dualV σInv F φ x + dualV σInv F ψ x)) ∧
    ((∀ x y : M, F x = F y → x = y) ∧
     (∀ x y : M, V x = V y → x = y) ∧
     (∀ l m : M, L l → V l = p • m → ∃ l' : M, L l' ∧ V l = p • V l')) ∧
    ((∀ φ : M → W, dualSubmodule W L φ →
        ∃ ψ : M → W, IsWLinear W ψ ∧ ∀ x : M, p * φ x = dualF σ V ψ x) ∧
     (∀ ψ φ : M → W, dualSubmodule W L ψ → IsWLinear W φ →
        (∀ x : M, ψ x = dualF σ V φ x) →
        ∃ η : M → W, dualSubmodule W L η ∧ ∀ x : M, ψ x = p * η x)) ∧
    (∀ π : M → M, IsWLinear W π →
      (∀ x : M, ∃ l : M, L l ∧ π x = V l) →
      (∀ l : M, L l → π (V l) = V l) →
      ∀ χ : M → W, IsWLinear W χ →
        ∃ α φ : M → W, dualSubmodule W L α ∧ IsWLinear W φ ∧
          ∀ x : M, χ x = α x + dualF σ V φ x) ∧
    (∀ {M₂ : Type} [AddCommGroup M₂] [Module W M₂]
        (F₂ V₂ : M₂ → M₂) (L₂ : M₂ → Prop) (f : M → M₂),
      IsHondaHom W F V L F₂ V₂ L₂ f →
      (∀ φ : M₂ → W, IsWLinear W φ →
        IsWLinear W (dualMap f φ) ∧
        (∀ x : M, dualMap f (dualF σ V₂ φ) x = dualF σ V (dualMap f φ) x) ∧
        (∀ x : M, dualMap f (dualV σInv F₂ φ) x = dualV σInv F (dualMap f φ) x)) ∧
      (∀ φ : M₂ → W, dualSubmodule W L₂ φ → dualSubmodule W L (dualMap f φ))) ∧
    ((∀ x : M, ∀ φ : M → W,
        evalMap (F x) φ = dualF σ (dualV σInv F) (evalMap x) φ ∧
        evalMap (V x) φ = dualV σInv (dualF σ V) (evalMap x) φ) ∧
     (∀ l : M, L l → ∀ φ : M → W, dualSubmodule W L φ → evalMap l φ = 0)) := by
  intro W M _ _ _ p σ σInv F V L hA hH
  have hA' := hA
  obtain ⟨σadd, _, iadd, _, σi, iσ, _⟩ := hA'
  refine ⟨⟨part1 hA hH, fun φ ψ x => ⟨?_, ?_⟩⟩, ⟨Finj hH, Vinj hH, part2c hA hH⟩,
    ⟨part3a hA hH, part3b hA hH⟩, part4 hA hH, ?_, ⟨fun x φ => ⟨?_, ?_⟩, ?_⟩⟩
  · show σ (φ (V x) + ψ (V x)) = σ (φ (V x)) + σ (ψ (V x))
    rw [σadd]
  · show σInv (φ (F x) + ψ (F x)) = σInv (φ (F x)) + σInv (ψ (F x))
    rw [iadd]
  · intro M₂ _ _ F₂ V₂ L₂ f hf
    obtain ⟨⟨fadd, fsmul⟩, fF, fV, fL⟩ := hf
    have lin : ∀ φ : M₂ → W, IsWLinear W φ → IsWLinear W (dualMap f φ) := by
      intro φ hφ
      obtain ⟨φadd, φsmul⟩ := hφ
      refine ⟨fun x y => ?_, fun a x => ?_⟩
      · show φ (f (x + y)) = φ (f x) + φ (f y)
        rw [fadd, φadd]
      · show φ (f (a • x)) = a • φ (f x)
        rw [fsmul, φsmul]
    refine ⟨fun φ hφ => ⟨lin φ hφ, fun x => ?_, fun x => ?_⟩, fun φ hφ => ?_⟩
    · show σ (φ (V₂ (f x))) = σ (φ (f (V x)))
      rw [fV]
    · show σInv (φ (F₂ (f x))) = σInv (φ (f (F x)))
      rw [fF]
    · obtain ⟨hφl, hφL⟩ := hφ
      exact ⟨lin φ hφl, fun l hl => hφL (f l) (fL l hl)⟩
  · show φ (F x) = σ (σInv (φ (F x)))
    rw [σi]
  · show φ (V x) = σInv (σ (φ (V x)))
    rw [iσ]
  · intro l hl φ hφ
    obtain ⟨_, hφL⟩ := hφ
    exact hφL l hl

end OMA.S_mo_93177.Proof

theorem OMA.solution : type_of% @OMA.S_mo_93177.main :=
  OMA.S_mo_93177.Proof.main_proof
