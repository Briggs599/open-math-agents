import OMAStatements.S_mo_503572_c2
import Mathlib

/-!
Own proof (MEDHARD6).
* The promonad laws hold definitionally: every side is a composite of the same underlying
  functions, so each law is `rfl` (or `ext; rfl`).
* `Fin n ↪ Fin m` is nonempty iff `n ≤ m`: cardinality one way, `Fin.castLE` the other.
* An algebra `A` gives the FI-set with `map = A.run` (identity law from `unital` and the species
  identity law, composition from `assoc`), which extends `S` by `unital`; conversely an FI-set `F`
  extending `S` gives an algebra with `run = F.map` (balance/naturality from functoriality, the
  identity law and `Extends`). Both round trips are the identity by structure eta.
* The free FI-set: `L.map f` sends the class of `⟨k, x, g⟩` to the class of `⟨k, x, g ≫ f⟩`,
  which respects `Slide` by associativity. Given `G` and `u`, `h ⟨k, x, g⟩ = G.map g (u x)`
  respects `Slide` by the naturality hypothesis on `u` and functoriality of `G`. Uniqueness: the
  class of `⟨k, x, g⟩` is `L.map g (gen x)`, so any natural `h'` with `h' ∘ gen = u` agrees.
-/

namespace OMA.S_mo_503572_c2.MH6B

theorem laws : PromonadLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | rfl | (ext; rfl)

theorem nonemptyP (n m : ℕ) : Nonempty (P n m) ↔ n ≤ m := by
  constructor
  · rintro ⟨f⟩
    have h := Fintype.card_le_of_embedding f
    simpa using h
  · intro h
    first
    | exact ⟨⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 h⟩,
        fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩⟩
    | exact ⟨Fin.castLEEmb h⟩

variable {X : ℕ → Type} (S : Species X)

theorem fi_refl (F : FI X) {k : ℕ} (y : X k) : F.map (unit (Equiv.refl (Fin k))) y = y :=
  F.idLaw y

def toFI (A : Algebra S) : {F : FI X // Extends S F} :=
  ⟨{ map := fun f x => A.run f x
     idLaw := fun x => (A.unital (Equiv.refl _) x).trans (S.idLaw x)
     comp := fun f g x => A.assoc f g x },
   by
     intro n m s x
     exact A.unital s x⟩

def ofFI (F : {F : FI X // Extends S F}) : Algebra S where
  run := fun f x => F.1.map f x
  balance := by
    intro n m k s f x
    show F.1.map (((unit s).trans f).trans (unit (Equiv.refl _))) x = F.1.map f (S.map s x)
    rw [F.1.comp, F.1.comp, fi_refl, F.2 s x]
  natural := by
    intro n m k f s x
    show F.1.map (((unit (Equiv.refl _)).trans f).trans (unit s)) x = S.map s (F.1.map f x)
    rw [F.1.comp, F.1.comp, fi_refl, F.2 s]
  unital := by
    intro n m s x
    exact F.2 s x
  assoc := by
    intro n m k f g x
    exact F.1.comp f g x

def equivAlg : Algebra S ≃ {F : FI X // Extends S F} where
  toFun := toFI S
  invFun := ofFI S
  left_inv := by
    intro A
    first
    | rfl
    | (cases A; rfl)
  right_inv := by
    intro F
    first
    | rfl
    | (obtain ⟨⟨m, i, c⟩, e⟩ := F; rfl)

def Lmap {n m : ℕ} (f : P n m) : Free S n → Free S m :=
  @Quot.lift (Rep X n) (Slide S n) (Free S m)
    (fun r => Quot.mk (Slide S m) ⟨r.1, r.2.1, mult r.2.2 f⟩)
    (by
      intro r1 r2 h
      cases h with
      | move s x g => exact Quot.sound (Slide.move s x (mult g f)))

def L : FI (Free S) where
  map := fun f q => Lmap S f q
  idLaw := by
    intro n q
    first
    | (induction q using Quot.ind with
       | mk r => first | rfl | (obtain ⟨k, x, g⟩ := r; rfl))
    | (revert q; apply Quot.ind; intro r; rfl)
  comp := by
    intro n m k f g q
    first
    | (induction q using Quot.ind with
       | mk r => first | rfl | (obtain ⟨k, x, g⟩ := r; rfl))
    | (revert q; apply Quot.ind; intro r; rfl)

theorem L_gen {n m : ℕ} (s : B n m) (x : X n) :
    (L S).map (unit s) (gen S x) = gen S (S.map s x) := by
  first
  | exact Quot.sound (Slide.move s x (Function.Embedding.refl _))
  | exact Quot.sound (Slide.move s x (unit (Equiv.refl _)))

def hmap (Y : ℕ → Type) (G : FI Y) (u : ∀ n, X n → Y n)
    (hu : ∀ {n m} (s : B n m) (x : X n), u m (S.map s x) = G.map (unit s) (u n x)) :
    ∀ n, Free S n → Y n := fun n =>
  @Quot.lift (Rep X n) (Slide S n) (Y n)
    (fun r => G.map r.2.2 (u r.1 r.2.1))
    (by
      intro r1 r2 h
      cases h with
      | move s x g =>
        exact (G.comp (unit s) g (u _ x)).trans (congrArg (G.map g) (hu s x).symm))

theorem isFree : IsFree S (L S) := by
  refine ⟨fun s x => L_gen S s x, ?_⟩
  intro Y G u hu
  refine ExistsUnique.intro (hmap S Y G u hu) ⟨?_, ?_⟩ ?_
  · intro n m f q
    first
    | (induction q using Quot.ind with
       | mk r => exact G.comp r.2.2 f (u r.1 r.2.1))
    | (revert q; apply Quot.ind; intro r; exact G.comp r.2.2 f (u r.1 r.2.1))
  · intro n x
    exact G.idLaw (u n x)
  · intro h' hh'
    obtain ⟨hn, hg⟩ := hh'
    funext n q
    first
    | (induction q using Quot.ind with
       | mk r =>
         obtain ⟨k, x, g⟩ := r
         exact (hn g (gen S x)).trans (congrArg (G.map g) (hg k x)))
    | (revert q; apply Quot.ind; rintro ⟨k, x, g⟩
       exact (hn g (gen S x)).trans (congrArg (G.map g) (hg k x)))

theorem mainProof : type_of% @OMA.S_mo_503572_c2.main := by
  refine ⟨laws, nonemptyP, ?_⟩
  intro X S
  refine ⟨⟨equivAlg S, ?_⟩, ⟨L S, isFree S⟩⟩
  intro A n m f x
  rfl

end OMA.S_mo_503572_c2.MH6B

theorem OMA.solution : type_of% @OMA.S_mo_503572_c2.main :=
  OMA.S_mo_503572_c2.MH6B.mainProof
