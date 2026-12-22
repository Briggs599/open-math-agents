import OMAStatements.S_mo_256732

namespace OMA.S_mo_256732.Proof
open OMA.S_mo_256732
theorem heq_symm {α β : Type} (h : HasEquiv α β) : HasEquiv β α := by
  obtain ⟨f, g, h1, h2⟩ := h; exact ⟨g, f, h2, h1⟩
theorem heq_trans {α β γ : Type} (h : HasEquiv α β) (k : HasEquiv β γ) : HasEquiv α γ := by
  obtain ⟨f, g, h1, h2⟩ := h; obtain ⟨f', g', k1, k2⟩ := k
  exact ⟨fun x => f' (f x), fun z => g (g' z), fun x => by show g (g' (f' (f x))) = x; rw [k1, h1],
    fun z => by show f' (f (g (g' z))) = z; rw [h2, k2]⟩
theorem heq_refl (α : Type) : HasEquiv α α := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
theorem heq_ofEq {α β : Type} (h : α = β) : HasEquiv α β := by subst h; exact heq_refl α
theorem heq_ofBij {α β : Type} {f : α → β} (h : IsBijective f) : HasEquiv α β := by
  obtain ⟨g, h1, h2⟩ := h; exact ⟨f, g, h1, h2⟩
theorem sub_of_unit {α : Type} (h : HasEquiv α Unit) (a b : α) : a = b := by
  obtain ⟨f, g, h1, _⟩ := h
  rw [← h1 a, ← h1 b]
section P1
variable {H : HomotopySpaceCat}
theorem gammaComp_zeroTo {m n : Nat} (f : GammaOpHom m n) : gammaComp (zeroTo m) f = zeroTo n := by
  unfold gammaComp zeroTo
  congr 1
  funext x
  exact f.map_base
theorem ptMap_ext {X Y : PtSpace H} (f g : PtMap X Y) (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl
def basedGamma (A : GammaSpace H) (x0 : H.Map H.pt (A.obj 0)) : PtGammaSpace H where
  obj := fun n => ⟨A.obj n, H.comp x0 (A.map (zeroTo n))⟩
  map := fun f => ⟨A.map f, by
    show H.comp (H.comp x0 (A.map (zeroTo _))) (A.map f) = H.comp x0 (A.map (zeroTo _))
    rw [H.comp_assoc, ← A.map_comp, gammaComp_zeroTo]⟩
  map_id := fun n => ptMap_ext _ _ (A.map_id n)
  map_comp := fun f g => ptMap_ext _ _ (A.map_comp f g)
theorem pi0_A0_unit (A : GammaSpace H) (hA : IsSpecial A) : HasEquiv (H.pi0 (A.obj 0)) Unit :=
  heq_trans (heq_ofBij (H.pi0_we (hA 0))) H.pi0_pt
theorem P1 (A : GammaSpace H) :
      (IsReduced A →
        ∃ P : PtGammaSpace H,
          (∀ n, (P.obj n).space = A.obj n) ∧
          (∀ {m n} (f : GammaOpHom m n),
            HEq (P.map f).map (A.map f))) ∧
      (IsSpecial A →
        ∀ (x0 y0 : H.Map H.pt (A.obj 0)),
          (∃ P : PtGammaSpace H,
            (∀ n, (P.obj n).space = A.obj n) ∧
            (∀ n, HEq (P.obj n).base (H.comp x0 (A.map (zeroTo n))))) ∧
          (∀ n (u : H.pi0 H.pt),
            H.pi0_map (H.comp x0 (A.map (zeroTo n))) u =
            H.pi0_map (H.comp y0 (A.map (zeroTo n))) u)) ∧
      (IsSpecial A → ¬ IsSpecial (adjoinDisjointPt A)) := by
  refine ⟨fun hA => ?_, fun hS x0 y0 => ⟨⟨basedGamma A x0, fun _ => rfl, fun _ => HEq.rfl⟩, fun n u => ?_⟩,
    fun hS hS' => ?_⟩
  · have e : H.pt = A.obj 0 := hA.symm
    exact ⟨basedGamma A (e ▸ H.id H.pt), fun _ => rfl, fun _ => HEq.rfl⟩
  · rw [H.pi0_map_comp, H.pi0_map_comp]
    rw [sub_of_unit (pi0_A0_unit A hS) (H.pi0_map x0 u) (H.pi0_map y0 u)]
  · have e1 := pi0_A0_unit A hS
    have e2 : HasEquiv (H.pi0 (H.addDisjointPt (A.obj 0))) Unit :=
      heq_trans (heq_ofBij (H.pi0_we (hS' 0))) H.pi0_pt
    obtain ⟨f, g, h1, h2⟩ := H.pi0_disjoint (A.obj 0)
    obtain ⟨_, g1, _, _⟩ := e1
    have := sub_of_unit e2 (g none) (g (some (g1 ())))
    have := congrArg f this
    rw [h2, h2] at this
    cases this
end P1
end OMA.S_mo_256732.Proof
namespace OMA.S_mo_256732.Proof
open OMA.S_mo_256732
section P2
variable (L : LoopSystem)
def kuGp (E : PosOmegaSpectrum L) : OmegaSpectrum L where
  level := fun n => match n with
    | 0 => L.loop (E.level 1)
    | k + 1 => E.level (k + 1)
  structMap := fun n => match n with
    | 0 => ptId (L.loop (E.level 1))
    | k + 1 => E.structMap (k + 1)
  isOmega := fun n => match n with
    | 0 => L.H.we_id _
    | k + 1 => E.isPosOmega (k + 1) (by omega)
def kuLev (X : PtSpace L.H) : Nat → PtSpace L.H
  | 0 => X
  | 1 => L.loop X
  | n + 2 => kuLev X n
def kuStr (X : PtSpace L.H) (b : PtMap X (iterLoop L 2 X)) : (n : Nat) → PtMap (kuLev L X n) (L.loop (kuLev L X (n + 1)))
  | 0 => b
  | 1 => ptId (L.loop X)
  | n + 2 => kuStr X b n
theorem kuStr_we (X : PtSpace L.H) (b : PtMap X (iterLoop L 2 X)) (hb : L.H.IsWE b.map) :
    ∀ n, L.H.IsWE (kuStr L X b n).map
  | 0 => hb
  | 1 => L.H.we_id _
  | n + 2 => kuStr_we X b hb n
def KUsp (E : PosOmegaSpectrum L) (B : BottPeriodicityData L E) : OmegaSpectrum L where
  level := kuLev L (L.loop (E.level 1))
  structMap := kuStr L (L.loop (E.level 1)) B.bottMap
  isOmega := kuStr_we L _ B.bottMap B.bott_we
theorem kuEven (X : PtSpace L.H) : ∀ j, kuLev L X (2 * j) = X
  | 0 => rfl
  | j + 1 => by rw [show 2 * (j + 1) = 2 * j + 2 by omega]; exact kuEven X j
theorem kuOdd (X : PtSpace L.H) : ∀ j, kuLev L X (2 * j + 1) = L.loop X
  | 0 => rfl
  | j + 1 => by rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega]; exact kuOdd X j
theorem iterLoop_two (X : PtSpace L.H) : ∀ k, iterLoop L k (iterLoop L 2 X) = iterLoop L (k + 2) X
  | 0 => rfl
  | k + 1 => by
    show L.loop (iterLoop L k (iterLoop L 2 X)) = L.loop (iterLoop L (k + 2) X)
    rw [iterLoop_two X k]
theorem iterLoopMap_we : ∀ (k : Nat) {X Y : PtSpace L.H} (f : PtMap X Y), L.H.IsWE f.map →
    L.H.IsWE (iterLoopMap L k f).map
  | 0, _, _, _, h => h
  | k + 1, _, _, f, h => L.loop_preserves_we _ (iterLoopMap_we k f h)
theorem stab_per (E : PosOmegaSpectrum L) (B : BottPeriodicityData L E) (m : Int) :
    HasEquiv (stablePi L (KUsp L E B) m) (stablePi L (KUsp L E B) (m + 2)) := by
  match m with
  | Int.ofNat k =>
    show HasEquiv (L.H.pi0 (iterLoop L k (L.loop (E.level 1))).space)
      (L.H.pi0 (iterLoop L (k + 2) (L.loop (E.level 1))).space)
    rw [← iterLoop_two]
    exact heq_ofBij (L.H.pi0_we (iterLoopMap_we L k B.bottMap B.bott_we))
  | Int.negSucc 0 => exact heq_refl _
  | Int.negSucc 1 => exact heq_refl _
  | Int.negSucc (j + 2) =>
    rw [show Int.negSucc (j + 2) + 2 = Int.negSucc j by omega]
    exact heq_refl _
theorem P2 (E : PosOmegaSpectrum L) (B : BottPeriodicityData L E) :
      ∃ (ku_gp KU : OmegaSpectrum L),
        (∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.ofNat k)) (stablePi L KU (Int.ofNat k))) ∧
        (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j + 1)))
          (homotopySet L 0 (L.loop (E.level 1)))) ∧
        (∀ j : Nat, HasEquiv (stablePi L KU (Int.negSucc (2 * j)))
          (homotopySet L 1 (L.loop (E.level 1)))) ∧
        (IsConnectivePosOmega L E →
          ∀ k : Nat, HasEquiv (stablePi L ku_gp (Int.negSucc k)) Unit) ∧
        (∀ F : OmegaSpectrum L,
          (∀ m : Int, HasEquiv (stablePi L F m) (stablePi L F (m + 2))) →
          HasEquiv (stablePi L F (Int.ofNat 0)) (stablePi L ku_gp (Int.ofNat 0)) →
          HasEquiv (stablePi L F (Int.ofNat 1)) (stablePi L ku_gp (Int.ofNat 1)) →
          ∀ m : Int, HasEquiv (stablePi L F m) (stablePi L KU m)) ∧
        (∀ f : SpectrumMap L ku_gp KU,
          L.H.IsWE (f.levelMap 0).map →
          ∀ k : Nat, IsBijective (L.H.pi0_map (iterLoopMap L k (f.levelMap 0)).map)) := by
  refine ⟨kuGp L E, KUsp L E B, fun k => heq_refl _, stab_per L E B, fun j => ?_, fun j => ?_,
    fun hc k => hc (k + 1) (by omega), fun F hF h0 h1 m => ?_,
    fun f hf k => L.H.pi0_we (iterLoopMap_we L k _ hf)⟩
  · show HasEquiv (L.H.pi0 (kuLev L (L.loop (E.level 1)) (2 * j + 2)).space) _
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, kuEven]
    exact heq_refl _
  · show HasEquiv (L.H.pi0 (kuLev L (L.loop (E.level 1)) (2 * j + 1)).space) _
    rw [kuOdd]
    exact heq_refl _
  · have base : ∀ r : Int, (r = 0 ∨ r = 1) → HasEquiv (stablePi L F r) (stablePi L (KUsp L E B) r) := by
      intro r hr
      rcases hr with hr | hr <;> subst hr
      · exact h0
      · exact h1
    have up : ∀ m, HasEquiv (stablePi L F m) (stablePi L (KUsp L E B) m) →
        HasEquiv (stablePi L F (m + 2)) (stablePi L (KUsp L E B) (m + 2)) := fun m h =>
      heq_trans (heq_symm (hF m)) (heq_trans h (stab_per L E B m))
    have down : ∀ m, HasEquiv (stablePi L F (m + 2)) (stablePi L (KUsp L E B) (m + 2)) →
        HasEquiv (stablePi L F m) (stablePi L (KUsp L E B) m) := fun m h =>
      heq_trans (hF m) (heq_trans h (heq_symm (stab_per L E B m)))
    have pos : ∀ (n : Nat) (r : Int), (r = 0 ∨ r = 1) →
        HasEquiv (stablePi L F (r + 2 * n)) (stablePi L (KUsp L E B) (r + 2 * n)) := by
      intro n r hr
      induction n with
      | zero => rw [show r + 2 * ((0 : Nat) : Int) = r by omega]; exact base r hr
      | succ n ih =>
        rw [show r + 2 * ((n + 1 : Nat) : Int) = (r + 2 * (n : Int)) + 2 by omega]
        exact up _ ih
    have neg : ∀ (n : Nat) (r : Int), (r = 0 ∨ r = 1) →
        HasEquiv (stablePi L F (r - 2 * n)) (stablePi L (KUsp L E B) (r - 2 * n)) := by
      intro n r hr
      induction n with
      | zero => rw [show r - 2 * ((0 : Nat) : Int) = r by omega]; exact base r hr
      | succ n ih =>
        apply down
        rw [show r - 2 * ((n + 1 : Nat) : Int) + 2 = r - 2 * (n : Int) by omega]
        exact ih
    by_cases hm : 0 ≤ m
    · have := pos (m / 2).toNat (m % 2) (by omega)
      rw [show m % 2 + 2 * (((m / 2).toNat : Nat) : Int) = m by omega] at this
      exact this
    · have := neg ((-m + 1) / 2).toNat (m % 2) (by omega)
      rw [show m % 2 - 2 * ((((-m + 1) / 2).toNat : Nat) : Int) = m by omega] at this
      exact this
end P2
end OMA.S_mo_256732.Proof
namespace OMA.S_mo_256732.Proof
open OMA.S_mo_256732
inductive Cd where
  | pt : Cd
  | two : Cd
  | opt : Cd → Cd
  | prod : Cd → Cd → Cd
def El : Cd → Type
  | Cd.pt => Unit
  | Cd.two => Bool
  | Cd.opt c => Option (El c)
  | Cd.prod a b => El a × El b
def oRec {X : Type} {Y : Type} (f : X → Y) (p : Unit → Y) : Option X → Y
  | none => p ()
  | some x => f x
abbrev HC : HomotopySpaceCat where
  Space := Cd
  Map := fun X Y => El X → El Y
  id := fun _ x => x
  comp := fun f g x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  IsWE := fun f => IsBijective f
  we_id := fun _ => ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  we_comp := fun {_ _ _ f g} hf hg => by
    obtain ⟨f', a1, a2⟩ := hf; obtain ⟨g', b1, b2⟩ := hg
    exact ⟨fun z => f' (g' z), fun x => by show f' (g' (g (f x))) = x; rw [b1, a1],
      fun z => by show g (f (f' (g' z))) = z; rw [a2, b2]⟩
  we_two_of_three_left := fun {_ _ _ f g} hg hfg => by
    obtain ⟨g', b1, _⟩ := hg; obtain ⟨h', c1, c2⟩ := hfg
    refine ⟨fun y => h' (g y), fun x => c1 x, fun y => ?_⟩
    have e : g (f (h' (g y))) = g y := c2 (g y)
    show f (h' (g y)) = y
    rw [← b1 (f (h' (g y))), e, b1]
  we_two_of_three_right := fun {_ _ _ f g} hf hfg => by
    obtain ⟨f', _, a2⟩ := hf; obtain ⟨h', c1, c2⟩ := hfg
    refine ⟨fun z => f (h' z), fun y => ?_, fun z => c2 z⟩
    have e : h' (g (f (f' y))) = f' y := c1 (f' y)
    show f (h' (g y)) = y
    rw [a2] at e
    rw [e, a2]
  pt := Cd.pt
  toPt := fun _ _ => ()
  toPt_unique := fun _ _ => funext fun _ => rfl
  prod := Cd.prod
  fst := fun _ _ p => p.1
  snd := fun _ _ p => p.2
  pair := fun f g z => (f z, g z)
  pair_fst := fun _ _ => rfl
  pair_snd := fun _ _ => rfl
  pair_unique := fun h₁ h₂ e1 e2 => funext fun z => Prod.ext (congrFun e1 z) (congrFun e2 z)
  addDisjointPt := Cd.opt
  disjointMap := fun f o => Option.map f o
  disjointMap_id := fun _ => funext fun o => by cases o <;> rfl
  disjointMap_comp := fun _ _ => funext fun o => by cases o <;> rfl
  disjointInl := fun _ x => some x
  disjointBase := fun _ _ => none
  disjointRec := fun f p => oRec f p
  disjointRec_inl := fun _ _ => rfl
  disjointRec_base := fun _ _ => rfl
  disjointRec_unique := fun h₁ h₂ e1 e2 => funext fun o => by
    cases o with
    | none => exact congrFun e2 ()
    | some x => exact congrFun e1 x
  pi0 := El
  pi0_map := fun f => f
  pi0_map_id := fun _ _ => rfl
  pi0_map_comp := fun _ _ _ => rfl
  pi0_we := fun h => h
  pi0_pt := heq_refl Unit
  pi0_disjoint := fun X => heq_refl (Option (El X))
abbrev LS : LoopSystem where
  H := HC
  loop := fun X => X
  loopMap := fun f => f
  loopMap_id := fun _ => rfl
  loopMap_comp := fun _ _ => rfl
  loop_preserves_we := fun _ h => h
theorem iterL : ∀ (k : Nat) (X : PtSpace LS.H), iterLoop LS k X = X
  | 0, _ => rfl
  | k + 1, X => iterL k X
def A3 : GammaSpace HC where
  obj := fun _ => Cd.pt
  map := fun _ _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
theorem iterPt : ∀ (n : Nat) (a b : El (iterProd HC Cd.pt n)), a = b
  | 0, _, _ => rfl
  | n + 1, a, b => Prod.ext rfl (iterPt n a.2 b.2)
theorem A3_special : IsSpecial A3 := fun n =>
  ⟨fun _ => (), fun _ => rfl, fun y => iterPt n _ y⟩
def E3 : PosOmegaSpectrum LS where
  level := fun _ => ⟨Cd.pt, fun x => x⟩
  structMap := fun _ => ptId _
  isPosOmega := fun _ _ => HC.we_id _
def B3 : BottPeriodicityData LS E3 where
  bottMap := ptId _
  bott_we := HC.we_id _
def KU3 : OmegaSpectrum LS where
  level := fun _ => ⟨Cd.two, fun _ => true⟩
  structMap := fun _ => ptId _
  isOmega := fun _ => HC.we_id _
theorem stabB (m : Int) : stablePi LS KU3 m = Bool := by
  match m with
  | Int.ofNat k =>
    show El (iterLoop LS k (KU3.level 0)).space = Bool
    rw [iterL]; rfl
  | Int.negSucc _ => rfl
theorem P3 : ∃ (L : LoopSystem) (A : GammaSpace L.H) (E : PosOmegaSpectrum L)
       (_ : BottPeriodicityData L E) (KU : OmegaSpectrum L),
      IsReduced A ∧
      IsSpecial A ∧
      ¬ IsSpecial (adjoinDisjointPt A) ∧
      IsConnectivePosOmega L E ∧
      (∀ m : Int, HasEquiv (stablePi L KU m) (stablePi L KU (m + 2))) ∧
      (∃ a b : stablePi L KU (-1), a ≠ b) ∧
      (∃ c d : stablePi L KU (-2), c ≠ d) :=
  ⟨LS, A3, E3, B3, KU3, rfl, A3_special, (P1 A3).2.2 A3_special, fun _ _ => heq_refl Unit,
   fun m => heq_ofEq ((stabB m).trans (stabB (m + 2)).symm),
   ⟨(true : Bool), (false : Bool), by intro h; cases h⟩,
   ⟨(true : Bool), (false : Bool), by intro h; cases h⟩⟩
end OMA.S_mo_256732.Proof

theorem OMA.solution : type_of% @OMA.S_mo_256732.main := by
  open OMA.S_mo_256732 OMA.S_mo_256732.Proof in
  exact ⟨fun _ A => P1 A, fun L E B => P2 L E B, P3⟩
