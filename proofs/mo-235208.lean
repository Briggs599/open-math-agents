import OMAStatements.S_mo_235208

namespace OMA.S_mo_235208.Proof
open OMA.S_mo_235208

section
variable {K V : Type} {R : CommRingData K} (M : ModData R V)
theorem az (x : V) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]
theorem nl (x : V) : M.add (M.neg x) x = M.zero := by rw [M.add_comm, M.add_neg]
theorem nu {a b : V} (h : M.add a b = M.zero) : b = M.neg a :=
  calc b = M.add M.zero b := (M.zero_add b).symm
  _ = M.add (M.add (M.neg a) a) b := by rw [nl]
  _ = M.neg a := by rw [M.add_assoc, h, az]
theorem idem {a : V} (h : M.add a a = a) : a = M.zero :=
  calc a = M.add a (M.add a (M.neg a)) := by rw [M.add_neg, az]
  _ = M.zero := by rw [← M.add_assoc, h, M.add_neg]
theorem s0 (c : K) : M.smul c M.zero = M.zero := idem M (by rw [← M.smul_add, M.zero_add])
theorem zs (x : V) : M.smul R.zero x = M.zero := idem M (by rw [← M.add_smul, R.zero_add])
theorem sneg (c : K) (x : V) : M.smul (R.neg c) x = M.neg (M.smul c x) :=
  nu M (by rw [← M.add_smul, R.add_neg, zs])
theorem nn (x : V) : M.neg (M.neg x) = x := (nu M (nl M x)).symm
theorem subeq {a b c : V} : M.add a b = c ↔ a = M.add c (M.neg b) :=
  ⟨fun h => by rw [← h, M.add_assoc, M.add_neg, az], fun h => by rw [h, M.add_assoc, nl, az]⟩
theorem D0 (D : LinOp M) : D.apply M.zero = M.zero := idem M (by rw [← D.map_add, M.zero_add])
end

theorem rnn {K : Type} (R : CommRingData K) (c : K) : R.neg (R.neg c) = c := by
  have nuR : ∀ a b, R.add a b = R.zero → b = R.neg a := fun a b h =>
    calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [show R.add (R.neg a) a = R.zero by rw [R.add_comm, R.add_neg]]
    _ = R.neg a := by rw [R.add_assoc, h, R.add_comm, R.zero_add]
  exact (nuR (R.neg c) c (by rw [R.add_comm, R.add_neg])).symm

theorem exNZ {α V : Type} {z : V} {f : α → V} (hf : f ≠ fun _ => z) : ∃ i, f i ≠ z :=
  Classical.byContradiction fun hn => hf (funext fun i => Classical.byContradiction fun hi => hn ⟨i, hi⟩)

theorem gEig {K V W : Type} {R : CommRingData K} {M : ModData R V} {N : ModData R W}
    (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K) (v : V) :
    Eigenspace D₁ lam v ↔ Eigenspace D₂ lam (U.toFun v) := by
  unfold Eigenspace
  constructor
  · intro h; rw [← U.intertwine, h, U.map_smul]
  · intro h
    have e : U.toFun (D₁.apply v) = U.toFun (M.smul lam v) := by rw [U.intertwine, h, U.map_smul]
    have := congrArg U.invFun e
    rw [U.left_inv, U.left_inv] at this; exact this

theorem gIff {K V W : Type} {R : CommRingData K} {M : ModData R V} {N : ModData R W}
    (D₁ : LinOp M) (D₂ : LinOp N) (U : GaugeEquiv D₁ D₂) (lam : K) :
    IsEigenvalue D₁ lam ↔ IsEigenvalue D₂ lam := by
  have U0 : U.toFun M.zero = N.zero := idem N (by rw [← U.map_add, M.zero_add])
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨U.toFun v, fun h0 => hv ?_, (gEig D₁ D₂ U lam v).1 he⟩
    have := congrArg U.invFun h0
    rw [U.left_inv, ← U0, U.left_inv] at this; exact this
  · rintro ⟨w, hw, he⟩
    refine ⟨U.invFun w, fun h0 => hw ?_, (gEig D₁ D₂ U lam _).2 (by rw [U.right_inv]; exact he)⟩
    rw [← U.right_inv w, h0, U0]

theorem chi {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (Γ : ChiralityOp D) (lam : K) (v : V) (h : Eigenspace D lam v) :
    Eigenspace D (R.neg lam) (Γ.toFun v) := by
  unfold Eigenspace at *
  rw [← nn M (D.apply (Γ.toFun v)), ← Γ.anticomm, h, Γ.map_smul, sneg]

theorem chiIff {K V : Type} {R : CommRingData K} {M : ModData R V}
    (D : LinOp M) (Γ : ChiralityOp D) (lam : K) :
    IsEigenvalue D lam ↔ IsEigenvalue D (R.neg lam) := by
  have G0 : Γ.toFun M.zero = M.zero := idem M (by rw [← Γ.map_add, M.zero_add])
  have ne : ∀ v, v ≠ M.zero → Γ.toFun v ≠ M.zero := fun v hv h0 => hv (
    calc v = Γ.invFun (Γ.toFun v) := (Γ.left_inv v).symm
    _ = Γ.invFun (Γ.toFun M.zero) := by rw [h0, G0]
    _ = M.zero := Γ.left_inv _)
  constructor
  · rintro ⟨v, hv, he⟩; exact ⟨Γ.toFun v, ne v hv, chi D Γ lam v he⟩
  · rintro ⟨v, hv, he⟩
    have := chi D Γ _ v he
    rw [rnn] at this
    exact ⟨Γ.toFun v, ne v hv, this⟩

theorem twIff {K V : Type} {R : CommRingData K} {M : ModData R V}
    (r : Nat) (hr : 0 < r) (D : LinOp M) (lam : K) :
    (IsEigenvalue (trivialTwistOp r D) lam ↔ IsEigenvalue D lam) ∧
      (∀ v, v ≠ M.zero → Eigenspace D lam v →
        (∀ k : Fin r, coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
          Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v)) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ →
          coordEmbed (M := M) k₁ v ≠ coordEmbed (M := M) k₂ v)) := by
  have ce : ∀ v, v ≠ M.zero → Eigenspace D lam v → ∀ k : Fin r,
      coordEmbed (M := M) k v ≠ (finPowMod r M).zero ∧
        Eigenspace (trivialTwistOp r D) lam (coordEmbed (M := M) k v) := by
    intro v hv he k
    refine ⟨fun h => hv ?_, funext fun j => ?_⟩
    · have := congrFun h k
      change (if k = k then v else M.zero) = M.zero at this
      rw [if_pos rfl] at this; exact this
    · change D.apply (if j = k then v else M.zero) = M.smul lam (if j = k then v else M.zero)
      by_cases h : j = k
      · rw [if_pos h]; exact he
      · rw [if_neg h, D0, s0]
  refine ⟨⟨fun ⟨f, hf, he⟩ => ?_, fun ⟨v, hv, he⟩ => ⟨_, ce v hv he ⟨0, hr⟩⟩⟩,
    fun v hv he => ⟨ce v hv he, fun k₁ k₂ hk h => hv ?_⟩⟩
  · obtain ⟨i, hi⟩ := exNZ hf
    exact ⟨f i, hi, congrFun he i⟩
  · have := congrFun h k₁
    change (if k₁ = k₁ then v else M.zero) = (if k₁ = k₂ then v else M.zero) at this
    rw [if_pos rfl, if_neg hk] at this; exact this

theorem dsIff {K V₁ V₂ : Type} {R : CommRingData K} {M₁ : ModData R V₁} {M₂ : ModData R V₂}
    (D₁ : LinOp M₁) (D₂ : LinOp M₂) (lam : K) :
    IsEigenvalue (dirSumOp D₁ D₂) lam ↔ IsEigenvalue D₁ lam ∨ IsEigenvalue D₂ lam := by
  constructor
  · rintro ⟨⟨v₁, v₂⟩, hne, he⟩
    by_cases h1 : v₁ = M₁.zero
    · refine Or.inr ⟨v₂, fun h2 => hne ?_, congrArg Prod.snd he⟩
      rw [h1, h2]; rfl
    · exact Or.inl ⟨v₁, h1, congrArg Prod.fst he⟩
  · rintro (⟨v, hv, he⟩ | ⟨v, hv, he⟩)
    · refine ⟨(v, M₂.zero), fun h => hv (congrArg Prod.fst h), Prod.ext he ?_⟩
      show D₂.apply M₂.zero = M₂.smul lam M₂.zero
      rw [D0, s0]
    · refine ⟨(M₁.zero, v), fun h => hv (congrArg Prod.snd h), Prod.ext ?_ he⟩
      show D₁.apply M₁.zero = M₁.smul lam M₁.zero
      rw [D0, s0]

theorem cd (s lam : Int) : IsEigenvalue (circleDirac s) lam ↔ ∃ n : Int, lam = 2 * n + s := by
  constructor
  · rintro ⟨f, hf, he⟩
    obtain ⟨m, hm⟩ := exNZ hf
    have e : (2 * m + s) * f m = lam * f m := congrFun he m
    exact ⟨m, (Int.eq_of_mul_eq_mul_right hm e).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨fun m => if m = n then 1 else 0, fun h => ?_, funext fun m => ?_⟩
    · have := congrFun h n
      change (if n = n then (1 : Int) else 0) = 0 at this
      rw [if_pos rfl] at this; exact absurd this (by decide)
    · change (2 * m + s) * (if m = n then (1 : Int) else 0) = lam * (if m = n then (1 : Int) else 0)
      by_cases h : m = n
      · rw [if_pos h, h, hn]
      · rw [if_neg h, Int.mul_zero, Int.mul_zero]

theorem main_proof : type_of% @OMA.S_mo_235208.main := by
  refine ⟨fun D₁ D₂ U lam => ⟨gEig D₁ D₂ U lam, gIff D₁ D₂ U lam⟩,
    fun D J lam => ⟨fun v h => ?_, fun hs ⟨v, hv, he⟩ => ⟨v, hv, ?_⟩⟩,
    fun D Γ lam => chiIff D Γ lam, fun {K V R M} D c mu => ?_, fun D₁ D₂ lam => dsIff D₁ D₂ lam,
    fun r hr D lam => twIff r hr D lam, fun {K V R M} D B lam mu v h1 h2 => ?_, cd, ?_, ?_, ?_⟩
  · unfold Eigenspace at *; rw [← J.comm, h, J.map_smul]
  · unfold Eigenspace at *; rw [← J.comm, he, J.map_smul, hs]
  · have pw : ∀ v, Eigenspace (shiftOp D c) mu v ↔ Eigenspace D (R.add mu (R.neg c)) v := by
      intro v
      show M.add (D.apply v) (M.smul c v) = M.smul mu v ↔ D.apply v = M.smul (R.add mu (R.neg c)) v
      rw [M.add_smul, sneg, subeq]
    exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h1, (pw v).1 h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, h1, (pw v).2 h2⟩⟩
  · show M.add (D.apply v) (B.apply v) = M.smul (R.add lam mu) v
    rw [h1, h2, M.add_smul]
  · refine ⟨(cd 0 0).2 ⟨0, rfl⟩, fun h => ?_, fun lam ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := (cd 1 0).1 h; omega
    · obtain ⟨n, hn⟩ := (cd 0 lam).1 h1
      obtain ⟨m, hm⟩ := (cd 1 lam).1 h2
      omega
  · intro s k lam
    refine ⟨?_, gEig _ _ (circleLargeGauge s k) lam, fun ⟨h1, h2⟩ => ?_⟩
    · rw [cd, cd]
      exact ⟨fun ⟨n, h⟩ => ⟨n + k, by omega⟩, fun ⟨n, h⟩ => ⟨n - k, by omega⟩⟩
    · obtain ⟨n, hn⟩ := (cd _ lam).1 h1
      obtain ⟨m, hm⟩ := (cd _ lam).1 h2
      omega
  · refine ⟨fun lam => ?_, fun h => ?_, (twIff 2 (by decide) _ 0).1.2 ((cd 0 0).2 ⟨0, rfl⟩),
      fun lam => ⟨chiIff _ circleChirality lam, chi _ circleChirality lam⟩⟩
    · rw [dsIff]
      by_cases h : lam % 2 = 0
      · exact Or.inl ((cd 0 lam).2 ⟨lam / 2, by omega⟩)
      · exact Or.inr ((cd 1 lam).2 ⟨lam / 2, by omega⟩)
    · obtain ⟨n, hn⟩ := (cd 0 1).1 ((twIff 2 (by decide) _ 1).1.1 h)
      omega

end OMA.S_mo_235208.Proof

theorem OMA.solution : type_of% @OMA.S_mo_235208.main := OMA.S_mo_235208.Proof.main_proof
