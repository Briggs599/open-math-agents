import OMAStatements.S_mo_377207

namespace OMA.S_mo_377207.Proof
open OMA.S_mo_377207

/-! Own proof of mo-377207 (lane D179).
Part 1: a descending sequence in `H(B, J)` together with its comparison witnesses uses only
countably many indices; this countable well-ordered set embeds into the uncountable `I`, and
the blueprint facts transfer verbatim, giving a descending sequence in `H(B, I)`.
Part 2: an explicit blueprint over `Rat`: elements `bot`, points `pt x` and pairs `pr x y`
(the value of the binary function on `x < y`), with pairs below points, ordered by `y` and then
reversed `x`. Indiscernibility comes from order automorphisms of `Rat` (built by piecewise
linear bends); `t(n, ω)` for `n < ω` descends in `ω + 1`, while over `ω` all term values are
natural-valued and well-ordered.
Part 3: distinct values `t(γ, δ₁) ≠ t(γ, δ₂)` would by indiscernibility make
`δ ↦ t(γ₀, δ)` an injection of `{δ > γ₀}` into the countable set below `ι γ₀`. -/

theorem evalTerm_rename {L : FOLang} (M : Structure L) {n m : Nat} (σ : Fin n → Fin m)
    (env : Fin m → M.Dom) (t : Term L n) :
    evalTerm M env (renameTerm σ t) = evalTerm M (fun i => env (σ i)) t := by
  induction t with
  | var i => rfl
  | app f args ih =>
    simp only [renameTerm, evalTerm]
    exact congrArg (M.interpFunc f) (funext ih)

theorem not_wf_of_desc {α : Type} {r : α → α → Prop} (f : Nat → α)
    (h : ∀ k, r (f (k + 1)) (f k)) : ¬ WellFounded r := by
  intro hw
  have hk : ∀ a, Acc r a → ∀ k, f k ≠ a := by
    intro a ha
    induction ha with
    | intro a _ ih => intro k hk; exact ih (f (k + 1)) (hk ▸ h k) (k + 1) rfl
  exact hk _ (hw.apply (f 0)) 0 rfl

/-! ### Part 3 -/

theorem part3 : ∀ (L : FOLang) (M : Structure L) (I : LinOrd) (ι : I.Carrier → M.Dom),
      IsOrderIndiscernibles M I ι →
      (∃ γ₀ : I.Carrier,
        IsCountable { x : M.Dom // structLt M x (ι γ₀) } ∧
        ¬ IsCountable { δ : I.Carrier // I.lt γ₀ δ }) →
      ∀ (t : Term L 2),
        (∀ γ δ, I.lt γ δ →
          structLt M (evalTerm M (fun i => if i.val = 0 then ι γ else ι δ) t) (ι γ)) →
        ∀ γ δ₁ δ₂, I.lt γ δ₁ → I.lt δ₁ δ₂ →
          evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₁) t =
          evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₂) t := by
  intro L M I ι hI ⟨γ₀, ⟨f, hf⟩, hunc⟩ t hlt γ δ₁ δ₂ h1 h2
  apply Classical.byContradiction
  intro hne
  let σ1 : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let σ2 : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
  let φ : Formula L 3 := .imp (.eq (renameTerm σ1 t) (renameTerm σ2 t)) .bot
  let tri : I.Carrier → I.Carrier → I.Carrier → Fin 3 → I.Carrier := fun a b c i =>
    if i.val = 0 then a else if i.val = 1 then b else c
  let v : I.Carrier → I.Carrier → M.Dom := fun a b =>
    evalTerm M (fun i => if i.val = 0 then ι a else ι b) t
  have tri_inc : ∀ a b c, I.lt a b → I.lt b c → IsStrictInc I (tri a b c) := by
    intro a b c hab hbc i j hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | exact hab | exact I.trans hab hbc | exact hbc | (exfalso; simp only at hij; omega)
  have hkey : ∀ a b c, Satisfies M (fun i => ι (tri a b c i)) φ ↔ v a b ≠ v a c := by
    intro a b c
    show (evalTerm M _ (renameTerm σ1 t) = evalTerm M _ (renameTerm σ2 t) → False) ↔ _
    rw [evalTerm_rename, evalTerm_rename]
    have e1 : (fun i : Fin 2 => ι (tri a b c (σ1 i))) = (fun i => if i.val = 0 then ι a else ι b) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    have e2 : (fun i : Fin 2 => ι (tri a b c (σ2 i))) = (fun i => if i.val = 0 then ι a else ι c) := by
      funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    rw [e1, e2]
  have hall : ∀ a b c, I.lt a b → I.lt b c → v a b ≠ v a c := by
    intro a b c hab hbc
    exact (hkey a b c).mp ((hI.2 3 φ _ _ (tri_inc γ δ₁ δ₂ h1 h2) (tri_inc a b c hab hbc)).mp
      ((hkey γ δ₁ δ₂).mpr hne))
  apply hunc
  refine ⟨fun δ => f ⟨v γ₀ δ.1, hlt γ₀ δ.1 δ.2⟩, ?_⟩
  intro x y hxy
  have hv : v γ₀ x.1 = v γ₀ y.1 := congrArg Subtype.val (hf _ _ hxy)
  rcases I.trichot x.1 y.1 with h | h | h
  · exact absurd hv (hall _ _ _ x.2 h)
  · exact Subtype.ext h
  · exact absurd hv.symm (hall _ _ _ y.2 h)

/-! ### Part 1 -/

structure Wit {L : FOLang} (B : EMBlueprint L) (J : LinOrd) (p₁ p₂ : PreElem L J) where
  m : Nat
  c : Fin m → J.Carrier
  inc : IsStrictInc J c
  σ₁ : Fin p₁.n → Fin m
  σ₂ : Fin p₂.n → Fin m
  h1 : ∀ i, c (σ₁ i) = p₁.tuple i
  h2 : ∀ j, c (σ₂ j) = p₂.tuple j
  hold : B.holds m (.rel L.ltRel (fun k =>
      if k.val = 0 then renameTerm σ₁ p₁.term else renameTerm σ₂ p₂.term))

theorem wit_of_emLt {L : FOLang} {B : EMBlueprint L} {J : LinOrd} {p q : PreElem L J}
    (h : emLt B J p q) : Nonempty (Wit B J p q) :=
  let ⟨m, c, hc, σ1, σ2, h1, h2, h⟩ := h
  ⟨⟨m, c, hc, σ1, σ2, h1, h2, h⟩⟩

theorem prefix_mono (g : Nat → Nat) : ∀ k d,
    (Nat.rec 0 (fun j s => s + g j) k : Nat) + g k ≤ Nat.rec 0 (fun j s => s + g j) (k + 1 + d) := by
  intro k d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem part1 (L : FOLang) (B : EMBlueprint L) (I : LinOrd) (hI : IsUncountableWellOrder I)
    (hwf : WellFounded (emLt B I)) (J : LinOrd) (hJ : IsWellOrder J) :
    WellFounded (emLt B J) := by
  apply Classical.byContradiction
  intro hn
  have hex : ∃ p, ¬ Acc (emLt B J) p := by
    apply Classical.byContradiction; intro h; apply hn
    exact ⟨fun p => Classical.byContradiction fun hp => h ⟨p, hp⟩⟩
  obtain ⟨p0, hp0⟩ := hex
  have step : ∀ p : {p // ¬ Acc (emLt B J) p}, ∃ q : {p // ¬ Acc (emLt B J) p},
      emLt B J q.1 p.1 := by
    intro ⟨p, hp⟩
    apply Classical.byContradiction; intro h
    apply hp; constructor; intro q hq
    exact Classical.byContradiction fun hq' => h ⟨⟨q, hq'⟩, hq⟩
  let s : Nat → {p // ¬ Acc (emLt B J) p} := fun k =>
    Nat.rec ⟨p0, hp0⟩ (fun _ p => Classical.choose (step p)) k
  have hs : ∀ k, emLt B J (s (k + 1)).1 (s k).1 := fun k => Classical.choose_spec (step (s k))
  let W : ∀ k, Wit B J (s (k + 1)).1 (s k).1 := fun k => Classical.choice (wit_of_emLt (hs k))
  -- the countable set of indices used
  let P : J.Carrier → Prop := fun x => ∃ k, ∃ i : Fin (W k).m, (W k).c i = x
  let S : LinOrd :=
    { Carrier := {x : J.Carrier // P x}
      lt := fun a b => J.lt a.1 b.1
      irrefl := fun a => J.irrefl a.1
      trans := fun h1 h2 => J.trans h1 h2
      trichot := fun a b => by
        rcases J.trichot a.1 b.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Subtype.ext h))
        · exact Or.inr (Or.inr h) }
  have hSwo : IsWellOrder S := InvImage.wf (fun a : {x : J.Carrier // P x} => a.1) hJ
  let off : Nat → Nat := fun k => Nat.rec 0 (fun j s => s + (W j).m) k
  have hoff : ∀ k k' (i : Fin (W k).m) (i' : Fin (W k').m),
      off k + i.val = off k' + i'.val → (W k).c i = (W k').c i' := by
    intro k k' i i' h
    rcases Nat.lt_trichotomy k k' with hk | hk | hk
    · exfalso
      have hp := prefix_mono (fun j => (W j).m) k (k' - k - 1)
      have e : k + 1 + (k' - k - 1) = k' := by omega
      rw [e] at hp
      have := i.isLt
      change off k + (W k).m ≤ off k' at hp
      omega
    · subst hk
      have : i = i' := Fin.ext (by omega)
      rw [this]
    · exfalso
      have hp := prefix_mono (fun j => (W j).m) k' (k - k' - 1)
      have e : k' + 1 + (k - k' - 1) = k := by omega
      rw [e] at hp
      have := i'.isLt
      change off k' + (W k').m ≤ off k at hp
      omega
  have hS : IsCountable S.Carrier := by
    refine ⟨fun x => off (Classical.choose x.2) +
      (Classical.choose (Classical.choose_spec x.2)).val, ?_⟩
    intro x y hxy
    apply Subtype.ext
    rw [← Classical.choose_spec (Classical.choose_spec x.2),
      ← Classical.choose_spec (Classical.choose_spec y.2)]
    exact hoff _ _ _ _ hxy
  obtain ⟨e⟩ := hI.2 S hSwo hS
  let lift : ∀ k, Fin (s k).1.n → S.Carrier := fun k j =>
    ⟨(s k).1.tuple j, k, (W k).σ₂ j, (W k).h2 j⟩
  let q : Nat → PreElem L I := fun k =>
    ⟨(s k).1.n, (s k).1.term, fun j => e.toFun (lift k j),
      fun i j hij => e.map_lt ((s k).1.hinc i j hij)⟩
  apply not_wf_of_desc q _ hwf
  intro k
  let c' : Fin (W k).m → I.Carrier := fun i => e.toFun ⟨(W k).c i, k, i, rfl⟩
  refine ⟨(W k).m, c', fun i j hij => e.map_lt ((W k).inc i j hij), (W k).σ₁, (W k).σ₂,
    fun i => ?_, fun j => ?_, (W k).hold⟩
  · exact congrArg e.toFun (Subtype.ext ((W k).h1 i))
  · exact congrArg e.toFun (Subtype.ext ((W k).h2 j))

/-! ### Part 2: an explicit blueprint over the rationals -/

/-- Order automorphisms of `Rat`. -/
structure RAut where
  f : Rat → Rat
  g : Rat → Rat
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x
  mono : ∀ x y, x < y → f x < f y

theorem RAut.lt_iff (π : RAut) (x y : Rat) : π.f x < π.f y ↔ x < y := by
  constructor
  · intro h
    apply Classical.byContradiction; intro h'
    by_cases hxy : x = y
    · subst hxy; exact Rat.lt_irrefl h
    · have h2 := π.mono y x (by grind)
      grind
  · exact π.mono x y

theorem RAut.eq_iff (π : RAut) (x y : Rat) : π.f x = π.f y ↔ x = y :=
  ⟨fun h => by rw [← π.gf x, h, π.gf], fun h => h ▸ rfl⟩

def RAut.comp (π ρ : RAut) : RAut where
  f := fun x => π.f (ρ.f x)
  g := fun x => ρ.g (π.g x)
  fg := fun x => by rw [ρ.fg, π.fg]
  gf := fun x => by rw [π.gf, ρ.gf]
  mono := fun x y h => π.mono _ _ (ρ.mono _ _ h)

def RAut.id : RAut where
  f := fun x => x
  g := fun x => x
  fg := fun _ => rfl
  gf := fun _ => rfl
  mono := fun _ _ h => h

theorem pos_ratio {L u v : Rat} (hu : L < u) (hv : L < v) : 0 < (v - L) / (u - L) := by
  rw [Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind))

/-- The bend map: identity up to `L`, then the linear map sending `u` to `v`. -/
def bend (L u v : Rat) (hu : L < u) (hv : L < v) : RAut where
  f := fun x => if x ≤ L then x else L + (x - L) * ((v - L) / (u - L))
  g := fun x => if x ≤ L then x else L + (x - L) * ((u - L) / (v - L))
  fg := fun x => by
    have k1 := pos_ratio hu hv
    have k2 := pos_ratio hv hu
    by_cases hx : x ≤ L
    · simp only [hx, if_true]
    · have hp : 0 < (x - L) * ((u - L) / (v - L)) := Rat.mul_pos (by grind) k2
      have hn : ¬ (L + (x - L) * ((u - L) / (v - L)) ≤ L) := by grind
      simp only [hx, hn, if_false]
      grind
  gf := fun x => by
    have k1 := pos_ratio hu hv
    have k2 := pos_ratio hv hu
    by_cases hx : x ≤ L
    · simp only [hx, if_true]
    · have hp : 0 < (x - L) * ((v - L) / (u - L)) := Rat.mul_pos (by grind) k1
      have hn : ¬ (L + (x - L) * ((v - L) / (u - L)) ≤ L) := by grind
      simp only [hx, hn, if_false]
      grind
  mono := fun x y h => by
    have k1 := pos_ratio hu hv
    by_cases hx : x ≤ L <;> by_cases hy : y ≤ L <;> simp only [hx, hy, if_true, if_false]
    · exact h
    · have hp : 0 < (y - L) * ((v - L) / (u - L)) := Rat.mul_pos (by grind) k1
      grind
    · grind
    · have hp : 0 < (y - x) * ((v - L) / (u - L)) := Rat.mul_pos (by grind) k1
      grind

theorem bend_le (L u v : Rat) (hu : L < u) (hv : L < v) (x : Rat) (hx : x ≤ L) :
    (bend L u v hu hv).f x = x := by
  simp only [bend, hx, if_true]

theorem bend_u (L u v : Rat) (hu : L < u) (hv : L < v) : (bend L u v hu hv).f u = v := by
  have hn : ¬ u ≤ L := by grind
  simp only [bend, hn, if_false]
  grind

theorem exists_aut : ∀ (n : Nat) (a b : Fin n → Rat),
    (∀ i j : Fin n, i.val < j.val → a i < a j) → (∀ i j : Fin n, i.val < j.val → b i < b j) →
    ∃ π : RAut, ∀ i, π.f (a i) = b i := by
  intro n
  induction n with
  | zero => intro a b _ _; exact ⟨RAut.id, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro a b ha hb
    obtain ⟨π, hπ⟩ := ih (fun i => a ⟨i.val, by omega⟩) (fun i => b ⟨i.val, by omega⟩)
      (fun i j h => ha _ _ h) (fun i j h => hb _ _ h)
    let u := π.f (a ⟨n, by omega⟩)
    let v := b ⟨n, by omega⟩
    have hL : ∃ L, L < u ∧ L < v ∧ ∀ i : Fin n, b ⟨i.val, by omega⟩ ≤ L := by
      cases n with
      | zero =>
        refine ⟨if u < v then u - 1 else v - 1, ?_, ?_, fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
          <;> split <;> grind
      | succ n =>
        refine ⟨b ⟨n, by omega⟩, ?_, hb _ _ (by simp), fun i => ?_⟩
        · have h1 := hπ ⟨n, by omega⟩
          simp only at h1
          rw [← h1]
          exact π.mono _ _ (ha _ _ (by simp))
        · by_cases h : i.val = n
          · have : (⟨i.val, by omega⟩ : Fin (n + 1 + 1)) = ⟨n, by omega⟩ := Fin.ext h
            rw [this]; exact Rat.le_refl
          · exact Rat.le_of_lt (hb _ _ (by simp; omega))
    obtain ⟨L, hLu, hLv, hLb⟩ := hL
    refine ⟨RAut.comp (bend L u v hLu hLv) π, fun i => ?_⟩
    show (bend L u v hLu hLv).f (π.f (a i)) = b i
    by_cases h : i.val = n
    · have : i = ⟨n, by omega⟩ := Fin.ext h
      rw [this]
      exact bend_u L u v hLu hLv
    · have hi := hπ ⟨i.val, by omega⟩
      simp only at hi
      have e : (⟨i.val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
      rw [e] at hi
      rw [hi, bend_le _ _ _ _ _ _ (hLb ⟨i.val, by omega⟩)]

/-- Automorphism invariance of satisfaction. -/
theorem sat_aut {L : FOLang} (M : Structure L) (h g : M.Dom → M.Dom)
    (hg : ∀ x, h (g x) = x) (hinj : ∀ x y, h x = h y → x = y)
    (hf : ∀ {k : Nat} (f : L.Func k) (a : Fin k → M.Dom),
      h (M.interpFunc f a) = M.interpFunc f (fun i => h (a i)))
    (hr : ∀ {k : Nat} (r : L.Rel k) (a : Fin k → M.Dom),
      M.interpRel r (fun i => h (a i)) ↔ M.interpRel r a) :
    ∀ {n : Nat} (φ : Formula L n) (env : Fin n → M.Dom),
      Satisfies M (fun i => h (env i)) φ ↔ Satisfies M env φ := by
  have ht : ∀ {n : Nat} (env : Fin n → M.Dom) (t : Term L n),
      evalTerm M (fun i => h (env i)) t = h (evalTerm M env t) := by
    intro n env t
    induction t with
    | var i => rfl
    | app f args ih =>
      simp only [evalTerm]
      rw [hf]
      exact congrArg (M.interpFunc f) (funext ih)
  intro n φ
  induction φ with
  | eq t₁ t₂ =>
    intro env
    simp only [Satisfies]
    rw [ht, ht]
    exact ⟨hinj _ _, fun e => e ▸ rfl⟩
  | rel r args =>
    intro env
    simp only [Satisfies]
    have e : (fun j => evalTerm M (fun i => h (env i)) (args j)) =
        (fun j => h (evalTerm M env (args j))) := funext fun j => ht env (args j)
    rw [e]
    exact hr r _
  | bot => intro env; exact Iff.rfl
  | imp φ ψ ih₁ ih₂ =>
    intro env
    simp only [Satisfies]
    rw [ih₁, ih₂]
  | all φ ih =>
    intro env
    simp only [Satisfies]
    have e : ∀ x, consEnv (h x) (fun i => h (env i)) = (fun i => h (consEnv x env i)) := by
      intro x; funext i
      simp only [consEnv]
      split <;> rfl
    constructor
    · intro H x
      have := H (h x)
      rw [e, ih] at this
      exact this
    · intro H y
      rw [← hg y, e, ih]
      exact H (g y)

inductive D where
  | bot : D
  | pt : Rat → D
  | pr : Rat → Rat → D

def Dlt : D → D → Prop
  | .bot, .pt _ => True
  | .bot, .pr _ _ => True
  | .pr _ _, .pt _ => True
  | .pr x y, .pr x' y' => y < y' ∨ (y = y' ∧ x' < x)
  | .pt x, .pt z => x < z
  | _, _ => False

def tF : D → D → D
  | .pt x, .pt y => if x < y then .pr x y else .bot
  | _, _ => .bot

def mapD (f : Rat → Rat) : D → D
  | .bot => .bot
  | .pt x => .pt (f x)
  | .pr x y => .pr (f x) (f y)

def L0 : FOLang where
  Func := fun k => PLift (k = 2)
  Rel := fun k => PLift (k = 2)
  ltRel := ⟨rfl⟩

abbrev M0 : Structure L0 where
  Dom := D
  interpFunc := @fun k f a =>
    tF (a ⟨0, by have := f.down; omega⟩) (a ⟨1, by have := f.down; omega⟩)
  interpRel := @fun k r a =>
    Dlt (a ⟨0, by have := r.down; omega⟩) (a ⟨1, by have := r.down; omega⟩)

theorem mapD_inv (π : RAut) (d : D) : mapD π.f (mapD π.g d) = d := by
  cases d <;> simp only [mapD, RAut.fg]

theorem mapD_inj (π : RAut) (d e : D) (h : mapD π.f d = mapD π.f e) : d = e := by
  cases d <;> cases e <;> simp only [mapD, D.pt.injEq, D.pr.injEq, reduceCtorEq] at h ⊢
  · exact (π.eq_iff _ _).mp h
  · exact ⟨(π.eq_iff _ _).mp h.1, (π.eq_iff _ _).mp h.2⟩

theorem mapD_tF (π : RAut) (d e : D) : mapD π.f (tF d e) = tF (mapD π.f d) (mapD π.f e) := by
  cases d <;> cases e <;> simp only [mapD, tF]
  rename_i x y
  by_cases h : x < y
  · simp only [h, if_true, (π.lt_iff x y).mpr h]
  · have h' : ¬ π.f x < π.f y := fun h' => h ((π.lt_iff x y).mp h')
    simp only [h, h', if_false]

theorem mapD_lt (π : RAut) (d e : D) : Dlt (mapD π.f d) (mapD π.f e) ↔ Dlt d e := by
  cases d <;> cases e <;> simp only [mapD, Dlt]
  · exact π.lt_iff _ _
  · rw [π.lt_iff, π.lt_iff, π.eq_iff]

def RatOrd : LinOrd where
  Carrier := Rat
  lt := (· < ·)
  irrefl := fun _ => Rat.lt_irrefl
  trans := fun h1 h2 => by grind
  trichot := fun x y => by grind

theorem indisc0 : IsOrderIndiscernibles M0 RatOrd D.pt := by
  refine ⟨fun x y h => h, ?_⟩
  intro n φ a b ha hb
  obtain ⟨π, hπ⟩ := exists_aut n a b ha hb
  have := sat_aut M0 (mapD π.f) (mapD π.g) (mapD_inv π) (mapD_inj π)
    (fun f a => mapD_tF π _ _) (fun r a => mapD_lt π _ _) φ (fun i => D.pt (a i))
  have e : (fun i => mapD π.f (D.pt (a i))) = (fun i => D.pt (b i)) := by
    funext i; simp only [mapD, hπ]
  rw [e] at this
  exact this.symm

abbrev B0 : EMBlueprint L0 where
  witness := M0
  indOrd := RatOrd
  seq := fun n => (n : Rat)
  seq_strict := fun _ _ h => Rat.natCast_lt_natCast.mpr h
  indMap := D.pt
  isIndisc := indisc0

def t0 : Term L0 2 := .app (k := 2) ⟨rfl⟩ (fun i => .var i)

theorem eval_t0 (env : Fin 2 → D) :
    evalTerm M0 env t0 = tF (env ⟨0, by omega⟩) (env ⟨1, by omega⟩) := rfl

theorem tF_lt {x y : Rat} (h : x < y) : tF (.pt x) (.pt y) = .pr x y := by
  simp only [tF, h, if_true]

def nr (n : Nat) : Rat := n

theorem nat_lt_rat {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) := Rat.natCast_lt_natCast.mpr h

theorem holds_t0 {m : Nat} (σ τ : Fin 2 → Fin m)
    (h : Dlt (tF (D.pt (((σ ⟨0, by omega⟩).val : Nat) : Rat)) (D.pt (((σ ⟨1, by omega⟩).val : Nat) : Rat)))
      (tF (D.pt (((τ ⟨0, by omega⟩).val : Nat) : Rat)) (D.pt (((τ ⟨1, by omega⟩).val : Nat) : Rat)))) :
    B0.holds m (.rel L0.ltRel (fun k =>
      if k.val = 0 then renameTerm σ t0 else renameTerm τ t0)) := by
  show Dlt (evalTerm M0 (fun i : Fin m => D.pt (nr i.val)) (renameTerm σ t0))
    (evalTerm M0 (fun i : Fin m => D.pt (nr i.val)) (renameTerm τ t0))
  rw [evalTerm_rename, evalTerm_rename, eval_t0, eval_t0]
  exact h

theorem desc (J : LinOrd) (a b z : J.Carrier) (hab : J.lt a b) (hbz : J.lt b z) (haz : J.lt a z) :
    emLt B0 J (emEval2 J t0 b z hbz) (emEval2 J t0 a z haz) := by
  refine ⟨3, fun i => if i.val = 0 then a else if i.val = 1 then b else z, ?_,
    fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩,
    fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩, ?_, ?_, ?_⟩
  · intro i j hij
    rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
      first | exact hab | exact haz | exact hbz | (exfalso; simp only at hij; omega)
  · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · apply holds_t0
    show Dlt (tF (D.pt ((1 : Nat) : Rat)) (D.pt ((2 : Nat) : Rat)))
      (tF (D.pt ((0 : Nat) : Rat)) (D.pt ((2 : Nat) : Rat)))
    rw [tF_lt (nat_lt_rat (by decide)), tF_lt (nat_lt_rat (by decide))]
    exact Or.inr ⟨rfl, nat_lt_rat (by decide)⟩

theorem wf_omega1 : IsWellOrder OmegaPlusOne := by
  have hs : ∀ n : Nat, Acc omegaPlusOneLt (some n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      exact Acc.intro _ (fun y hy => match y, hy with
        | some k, hk => ih k hk
        | none, hk => False.elim hk)
  refine ⟨fun x => ?_⟩
  cases x with
  | some n => exact hs n
  | none => exact Acc.intro _ (fun y hy => match y, hy with
      | some k, _ => hs k
      | none, hk => False.elim hk)

theorem count_omega1 : IsCountable OmegaPlusOne.Carrier := by
  refine ⟨fun x => match x with | none => 0 | some n => n + 1, ?_⟩
  intro x y h
  cases x <;> cases y
  · rfl
  · exact absurd h (Nat.succ_ne_zero _).symm
  · exact absurd h (Nat.succ_ne_zero _)
  · exact congrArg some (Nat.succ.inj h)

def NatVal : D → Prop
  | .bot => True
  | .pt x => ∃ n : Nat, x = n
  | .pr x y => ∃ m n : Nat, m < n ∧ x = m ∧ y = n

def R0 (d e : D) : Prop := Dlt d e ∧ NatVal d ∧ NatVal e

theorem acc_bot : Acc R0 .bot :=
  Acc.intro _ (fun d h => by cases d <;> exact False.elim h.1)

theorem acc_pr (n : Nat) : ∀ m : Nat, m < n → Acc R0 (.pr m n) := by
  induction n using Nat.strongRecOn with
  | ind n ihn =>
    have hk : ∀ k, ∀ m : Nat, m < n → n - m = k → Acc R0 (.pr m n) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        intro m hm hkm
        constructor
        intro d hd
        obtain ⟨hlt, hd1, _⟩ := hd
        cases d with
        | bot => exact acc_bot
        | pt x => exact False.elim hlt
        | pr x y =>
          obtain ⟨m', n', hmn', hx, hy⟩ := hd1
          subst hx; subst hy
          rcases hlt with h | ⟨h1, h2⟩
          · exact ihn n' (Rat.natCast_lt_natCast.mp h) m' hmn'
          · have e : n' = n := Rat.natCast_inj.mp h1
            have h2' : m < m' := Rat.natCast_lt_natCast.mp h2
            rw [e]
            exact ihk (n - m') (by omega) m' (e ▸ hmn') rfl
    intro m hm
    exact hk _ m hm rfl

theorem acc_pt (n : Nat) : Acc R0 (.pt n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    intro d hd
    obtain ⟨hlt, hd1, _⟩ := hd
    cases d with
    | bot => exact acc_bot
    | pt x =>
      obtain ⟨k, hk⟩ := hd1
      subst hk
      exact ih k (Rat.natCast_lt_natCast.mp hlt)
    | pr x y =>
      obtain ⟨m', n', hmn', hx, hy⟩ := hd1
      subst hx; subst hy
      exact acc_pr n' m' hmn'

theorem wf_R0 : WellFounded R0 := by
  refine ⟨fun d => ?_⟩
  by_cases hd : NatVal d
  · cases d with
    | bot => exact acc_bot
    | pt x => obtain ⟨k, hk⟩ := hd; subst hk; exact acc_pt k
    | pr x y => obtain ⟨m, n, h, hx, hy⟩ := hd; subst hx; subst hy; exact acc_pr n m h
  · exact Acc.intro _ (fun e he => absurd he.2.2 hd)

theorem natval_tF (d e : D) (hd : NatVal d) (he : NatVal e) : NatVal (tF d e) := by
  cases d with
  | pt x =>
    cases e with
    | pt y =>
      obtain ⟨a, ha⟩ := hd; obtain ⟨b, hb⟩ := he
      subst ha; subst hb
      by_cases h : (a : Rat) < (b : Rat)
      · rw [tF_lt h]; exact ⟨a, b, Rat.natCast_lt_natCast.mp h, rfl, rfl⟩
      · simp only [tF, h, if_false, NatVal]
    | bot => trivial
    | pr _ _ => trivial
  | bot => trivial
  | pr _ _ => trivial

theorem natval_eval {n : Nat} (env : Fin n → D) (henv : ∀ i, NatVal (env i)) (t : Term L0 n) :
    NatVal (evalTerm M0 env t) := by
  induction t with
  | var i => exact henv i
  | app f args ih => exact natval_tF _ _ (ih _) (ih _)

theorem idx_lt {m : Nat} (c : Fin m → Nat) (hc : IsStrictInc NatOrder c) (i j : Fin m)
    (h : c i < c j) : i.val < j.val := by
  apply Classical.byContradiction; intro h'
  by_cases e : i.val = j.val
  · have : i = j := Fin.ext e
    subst this; exact Nat.lt_irrefl _ h
  · have := hc j i (by omega)
    exact Nat.lt_asymm h this

theorem wf_nat : WellFounded (emLt B0 NatOrder) := by
  let val : PreElem L0 NatOrder → D := fun p =>
    evalTerm M0 (fun i => D.pt (nr (p.tuple i))) p.term
  refine Subrelation.wf (fun {p q} hpq => ?_) (InvImage.wf val wf_R0)
  obtain ⟨m, (c : Fin m → Nat), hc, σ1, σ2, h1, h2, hh⟩ := hpq
  have hT := (indisc0.2 m _ (fun i => ((i.val : Nat) : Rat)) (fun i => nr (c i))
    (fun i j h => nat_lt_rat h) (fun i j h => nat_lt_rat (hc i j h))).mp hh
  change Dlt (evalTerm M0 (fun i : Fin m => D.pt (nr (c i))) (renameTerm σ1 p.term))
    (evalTerm M0 (fun i : Fin m => D.pt (nr (c i))) (renameTerm σ2 q.term)) at hT
  rw [evalTerm_rename, evalTerm_rename] at hT
  have e1 : (fun i => D.pt (nr (c (σ1 i)))) = (fun i => D.pt (nr (p.tuple i))) := by
    funext i; rw [h1]
  have e2 : (fun i => D.pt (nr (c (σ2 i)))) = (fun i => D.pt (nr (q.tuple i))) := by
    funext i; rw [h2]
  rw [e1, e2] at hT
  exact ⟨hT, natval_eval (fun i => D.pt (nr (p.tuple i))) (fun i => ⟨p.tuple i, rfl⟩) p.term,
    natval_eval (fun i => D.pt (nr (q.tuple i))) (fun i => ⟨q.tuple i, rfl⟩) q.term⟩

theorem part2d : ∀ (γ δ : Nat) (h : NatOrder.lt γ δ),
    emLt B0 NatOrder (emEval2 NatOrder t0 γ δ h) (emIndisc L0 NatOrder γ) := by
  intro γ δ h
  refine ⟨2, (emEval2 NatOrder t0 γ δ h).tuple, (emEval2 NatOrder t0 γ δ h).hinc,
    fun i => i, fun _ => (⟨0, by omega⟩ : Fin 2), fun i => rfl, fun j => rfl, ?_⟩
  show Dlt (evalTerm M0 (fun i : Fin 2 => D.pt (nr i.val)) (renameTerm (fun i : Fin 2 => i) t0))
    (evalTerm M0 (fun i : Fin 2 => D.pt (nr i.val))
      (renameTerm (fun _ : Fin 1 => (⟨0, by omega⟩ : Fin 2)) (.var ⟨0, by omega⟩)))
  rw [evalTerm_rename, evalTerm_rename, eval_t0]
  show Dlt (tF (D.pt ((0 : Nat) : Rat)) (D.pt ((1 : Nat) : Rat))) (D.pt ((0 : Nat) : Rat))
  rw [tF_lt (nat_lt_rat (by decide))]
  trivial

theorem part2e : ∀ (γ δ₁ δ₂ : Nat) (h₁ : NatOrder.lt γ δ₁) (h₂ : NatOrder.lt γ δ₂),
    NatOrder.lt δ₁ δ₂ →
    ¬ emEqv B0 NatOrder (emEval2 NatOrder t0 γ δ₁ h₁) (emEval2 NatOrder t0 γ δ₂ h₂) := by
  intro γ δ₁ δ₂ h₁ h₂ h12 ⟨m, (c : Fin m → Nat), hc, (σ1 : Fin 2 → Fin m), (σ2 : Fin 2 → Fin m), e1, e2, hh⟩
  change evalTerm M0 (fun i : Fin m => D.pt (nr i.val)) (renameTerm σ1 t0) =
    evalTerm M0 (fun i : Fin m => D.pt (nr i.val)) (renameTerm σ2 t0) at hh
  rw [evalTerm_rename, evalTerm_rename, eval_t0, eval_t0] at hh
  have a0 : c (σ1 ⟨0, by omega⟩) = γ := e1 (⟨0, by omega⟩ : Fin 2)
  have a1 : c (σ1 ⟨1, by omega⟩) = δ₁ := e1 (⟨1, by omega⟩ : Fin 2)
  have b0 : c (σ2 ⟨0, by omega⟩) = γ := e2 (⟨0, by omega⟩ : Fin 2)
  have b1 : c (σ2 ⟨1, by omega⟩) = δ₂ := e2 (⟨1, by omega⟩ : Fin 2)
  have l1 := idx_lt c hc _ _ (show c (σ1 ⟨0, by omega⟩) < c (σ1 ⟨1, by omega⟩) by rw [a0, a1]; exact h₁)
  have l2 := idx_lt c hc _ _ (show c (σ2 ⟨0, by omega⟩) < c (σ2 ⟨1, by omega⟩) by rw [b0, b1]; exact h₂)
  have hh' : tF (D.pt (((σ1 ⟨0, by omega⟩).val : Nat) : Rat)) (D.pt (((σ1 ⟨1, by omega⟩).val : Nat) : Rat)) =
      tF (D.pt (((σ2 ⟨0, by omega⟩).val : Nat) : Rat)) (D.pt (((σ2 ⟨1, by omega⟩).val : Nat) : Rat)) := hh
  rw [tF_lt (nat_lt_rat l1), tF_lt (nat_lt_rat l2)] at hh'
  injection hh' with _ hy
  have : σ1 ⟨1, by omega⟩ = σ2 ⟨1, by omega⟩ := Fin.ext (Rat.natCast_inj.mp hy)
  rw [this, b1] at a1
  subst a1
  exact Nat.lt_irrefl _ h12

theorem part2 : ∃ (L₀ : FOLang) (B₀ : EMBlueprint L₀) (t₀ : Term L₀ 2),
      WellFounded (emLt B₀ NatOrder) ∧
      ¬ WellFounded (emLt B₀ OmegaPlusOne) ∧
      (∀ (I : LinOrd), IsUncountableWellOrder I → ¬ WellFounded (emLt B₀ I)) ∧
      (∀ (γ δ : Nat) (h : NatOrder.lt γ δ),
        emLt B₀ NatOrder (emEval2 NatOrder t₀ γ δ h) (emIndisc L₀ NatOrder γ)) ∧
      (∀ (γ δ₁ δ₂ : Nat) (h₁ : NatOrder.lt γ δ₁) (h₂ : NatOrder.lt γ δ₂),
        NatOrder.lt δ₁ δ₂ →
        ¬ emEqv B₀ NatOrder (emEval2 NatOrder t₀ γ δ₁ h₁) (emEval2 NatOrder t₀ γ δ₂ h₂)) := by
  refine ⟨L0, B0, t0, wf_nat, ?_, ?_, part2d, part2e⟩
  · exact not_wf_of_desc (fun k => emEval2 OmegaPlusOne t0 (some k) none trivial)
      (fun k => desc OmegaPlusOne (some k) (some (k + 1)) none (Nat.lt_succ_self k) trivial trivial)
  · intro I hI
    obtain ⟨e⟩ := hI.2 OmegaPlusOne wf_omega1 count_omega1
    exact not_wf_of_desc
      (fun k => emEval2 I t0 (e.toFun (some k)) (e.toFun none) (e.map_lt (x := some k) (y := none) trivial))
      (fun k => desc I _ _ _ (e.map_lt (x := some k) (y := some (k + 1)) (Nat.lt_succ_self k))
        (e.map_lt (x := some (k + 1)) (y := none) trivial) (e.map_lt (x := some k) (y := none) trivial))

theorem main_proof : type_of% @OMA.S_mo_377207.main :=
  ⟨fun L B I hI hwf J hJ => part1 L B I hI hwf J hJ, part2, part3⟩

end OMA.S_mo_377207.Proof

theorem OMA.solution : type_of% @OMA.S_mo_377207.main := OMA.S_mo_377207.Proof.main_proof
