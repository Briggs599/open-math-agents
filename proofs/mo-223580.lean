import OMAStatements.S_mo_223580


namespace OMA.S_mo_223580.D195

theorem ev1_append (G : GroupData) (f : G.carrier → Int) (l1 l2 : BarChain1 G) :
    evalChain1 G f (l1 ++ l2) = evalChain1 G f l1 + evalChain1 G f l2 := by
  induction l1 with
  | nil => simp [evalChain1]
  | cons p rest ih =>
    obtain ⟨k, x⟩ := p
    simp only [List.cons_append, evalChain1, ih]
    omega

theorem ev2_append (G : GroupData) (c : G.carrier → G.carrier → Int) (l1 l2 : BarChain2 G) :
    evalChain2 G c (l1 ++ l2) = evalChain2 G c l1 + evalChain2 G c l2 := by
  induction l1 with
  | nil => simp [evalChain2]
  | cons p rest ih =>
    obtain ⟨k, x, y⟩ := p
    simp only [List.cons_append, evalChain2, ih]
    omega

theorem d2_append (G : GroupData) (l1 l2 : BarChain2 G) :
    barD2 G (l1 ++ l2) = barD2 G l1 ++ barD2 G l2 := by
  induction l1 with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, x, y⟩ := p
    simp only [List.cons_append, barD2, ih]

theorem E1_cons (G : GroupData) (f : G.carrier → Int) (k : Int) (a b : G.carrier)
    (xs : BarChain2 G) :
    evalChain1 G f (barD2 G ((k, a, b) :: xs)) =
      k * f b - k * f (G.mul a b) + k * f a + evalChain1 G f (barD2 G xs) := by
  simp only [barD2, evalChain1, Int.neg_mul]
  omega

theorem E1_append (G : GroupData) (f : G.carrier → Int) (l1 l2 : BarChain2 G) :
    evalChain1 G f (barD2 G (l1 ++ l2)) =
      evalChain1 G f (barD2 G l1) + evalChain1 G f (barD2 G l2) := by
  rw [d2_append, ev1_append]

theorem ev2_scale (G : GroupData) (c : G.carrier → G.carrier → Int) (m : Int) (z : BarChain2 G) :
    evalChain2 G c (scaleChain2 m z) = m * evalChain2 G c z := by
  induction z with
  | nil => simp [scaleChain2, evalChain2]
  | cons p rest ih =>
    obtain ⟨k, x, y⟩ := p
    have h : scaleChain2 m ((k, x, y) :: rest) = (m * k, x, y) :: scaleChain2 m rest := rfl
    rw [h]
    simp only [evalChain2, ih, Int.mul_add, Int.mul_assoc]

theorem E1_scale (G : GroupData) (f : G.carrier → Int) (m : Int) (z : BarChain2 G) :
    evalChain1 G f (barD2 G (scaleChain2 m z)) = m * evalChain1 G f (barD2 G z) := by
  induction z with
  | nil => simp [scaleChain2, barD2, evalChain1]
  | cons p rest ih =>
    obtain ⟨k, x, y⟩ := p
    have h : scaleChain2 m ((k, x, y) :: rest) = (m * k, x, y) :: scaleChain2 m rest := rfl
    rw [h, E1_cons, E1_cons, ih]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]

theorem cyc_comb (G : GroupData) (m n : Int) (z1 z2 : BarChain2 G)
    (h1 : IsBarCycle2 G z1) (h2 : IsBarCycle2 G z2) :
    IsBarCycle2 G (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) := by
  intro f
  show evalChain1 G f (barD2 G (scaleChain2 m z1 ++ scaleChain2 n z2)) = 0
  rw [E1_append, E1_scale, E1_scale, h1 f, h2 f, Int.mul_zero, Int.mul_zero]
  rfl

theorem ev2_comb (G : GroupData) (c : G.carrier → G.carrier → Int) (m n : Int)
    (z1 z2 : BarChain2 G) :
    evalChain2 G c (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) =
      m * evalChain2 G c z1 + n * evalChain2 G c z2 := by
  show evalChain2 G c (scaleChain2 m z1 ++ scaleChain2 n z2) = _
  rw [ev2_append, ev2_scale, ev2_scale]

theorem ev2_lin (G : GroupData) (e σ : G.carrier → G.carrier → Int) (m n : Int)
    (z : BarChain2 G) :
    evalChain2 G (fun x y => m * e x y + n * σ x y) z =
      m * evalChain2 G e z + n * evalChain2 G σ z := by
  induction z with
  | nil => simp [evalChain2]
  | cons p rest ih =>
    obtain ⟨k, x, y⟩ := p
    simp only [evalChain2, ih, Int.mul_add]
    simp only [Int.mul_left_comm k m, Int.mul_left_comm k n]
    omega

theorem d3_cycle (G : GroupData) (w : BarChain3 G) : IsBarCycle2 G (barD3 G w) := by
  intro f
  induction w with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a, b, c⟩ := p
    simp only [barD3]
    rw [E1_cons, E1_cons, E1_cons, E1_cons, ih, G.mul_assoc]
    simp only [Int.neg_mul]
    omega

theorem cocycle_bdry (G : GroupData) (c : G.carrier → G.carrier → Int) (hc : IsCocycle2 G c)
    (w : BarChain3 G) : evalChain2 G c (barD3 G w) = 0 := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a, b, d⟩ := p
    simp only [barD3, evalChain2, ih]
    have h := congrArg (fun t => k * t) (hc a b d)
    simp only [Int.mul_add, Int.mul_sub, Int.mul_zero] at h
    simp only [Int.neg_mul]
    omega

theorem cobdry_eval (G : GroupData) (c : G.carrier → G.carrier → Int) (f : G.carrier → Int)
    (hf : ∀ a b, c a b = f b - f (G.mul a b) + f a) (z : BarChain2 G) :
    evalChain2 G c z = evalChain1 G f (barD2 G z) := by
  induction z with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a, b⟩ := p
    rw [E1_cons, ← ih]
    simp only [evalChain2, hf, Int.mul_add, Int.mul_sub]

theorem part1 : ∀ (G : GroupData),
      (∀ w : BarChain3 G, IsBarCycle2 G (barD3 G w)) ∧
      (∀ c z, IsCocycle2 G c → IsBarBoundary2 G z → evalChain2 G c z = 0) ∧
      (∀ c z, IsCoboundary2 G c → IsBarCycle2 G z → evalChain2 G c z = 0) := by
  intro G
  refine ⟨d3_cycle G, ?_, ?_⟩
  · intro c z hc ⟨w, hw⟩
    rw [hw c]
    exact cocycle_bdry G c hc w
  · intro c z ⟨f, hf⟩ hz
    rw [cobdry_eval G c f hf z]
    exact hz f

end OMA.S_mo_223580.D195

namespace OMA.S_mo_223580.D195

theorem E1_push (G H : GroupData) (φ : GroupHom G H) (f : H.carrier → Int) (z : BarChain2 G) :
    evalChain1 H f (barD2 H (pushChain2 φ z)) =
      evalChain1 G (fun x => f (φ.toFun x)) (barD2 G z) := by
  induction z with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a, b⟩ := p
    have h : pushChain2 φ ((k, a, b) :: rest) =
        (k, φ.toFun a, φ.toFun b) :: pushChain2 φ rest := rfl
    rw [h, E1_cons, E1_cons, ih, φ.map_mul]

theorem ev2_push (G H : GroupData) (φ : GroupHom G H) (c : H.carrier → H.carrier → Int)
    (z : BarChain2 G) :
    evalChain2 G (pullbackCocycle2 φ c) z = evalChain2 H c (pushChain2 φ z) := by
  induction z with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a, b⟩ := p
    have h : pushChain2 φ ((k, a, b) :: rest) =
        (k, φ.toFun a, φ.toFun b) :: pushChain2 φ rest := rfl
    rw [h]
    simp only [evalChain2, ih]
    rfl

theorem part2 : ∀ (G H : GroupData) (f : GroupHom G H),
      (∀ z, IsBarCycle2 G z → IsBarCycle2 H (pushChain2 f z)) ∧
      (∀ c, IsCocycle2 H c → IsCocycle2 G (pullbackCocycle2 f c)) ∧
      (∀ c z, evalChain2 G (pullbackCocycle2 f c) z = evalChain2 H c (pushChain2 f z)) := by
  intro G H φ
  refine ⟨fun z hz g => ?_, fun c hc a b d => ?_, fun c z => ev2_push G H φ c z⟩
  · rw [E1_push]
    exact hz _
  · show c (φ.toFun b) (φ.toFun d) - c (φ.toFun (G.mul a b)) (φ.toFun d) +
      c (φ.toFun a) (φ.toFun (G.mul b d)) - c (φ.toFun a) (φ.toFun b) = 0
    rw [φ.map_mul, φ.map_mul]
    exact hc _ _ _

theorem comm_d (G : GroupData) (f : G.carrier → Int) (a b : G.carrier) :
    evalChain1 G f (barD2 G (commBarChain G a b)) = - f (groupComm G a b) := by
  simp only [commBarChain]
  rw [E1_cons, E1_cons, E1_cons, E1_cons, E1_cons, E1_cons, G.mul_inv, G.mul_inv, G.one_mul]
  have h0 : evalChain1 G f (barD2 G []) = 0 := rfl
  rw [h0]
  simp only [groupComm]
  omega

theorem aux_d (G : GroupData) (f : G.carrier → Int) (pairs : List (G.carrier × G.carrier)) :
    ∀ acc, evalChain1 G f (barD2 G (surfaceBarChainAux G acc pairs)) =
      f acc - f (commProdAux G acc pairs) := by
  induction pairs with
  | nil => intro acc; simp [surfaceBarChainAux, commProdAux, barD2, evalChain1]
  | cons p rest ih =>
    intro acc
    obtain ⟨a, b⟩ := p
    simp only [surfaceBarChainAux, commProdAux]
    rw [E1_append, E1_append, comm_d, ih, E1_cons]
    have h0 : evalChain1 G f (barD2 G []) = 0 := rfl
    rw [h0]
    omega

theorem part3 : ∀ (G : GroupData),
      (∀ pairs : List (G.carrier × G.carrier),
        commProdAux G G.one pairs = G.one → IsBarCycle2 G (surfaceBarCycle G pairs)) ∧
      (∀ a b : G.carrier, G.mul a b = G.mul b a → IsBarCycle2 G (torusBarCycle G a b)) := by
  intro G
  refine ⟨fun pairs h f => ?_, fun a b h f => ?_⟩
  · show evalChain1 G f (barD2 G (surfaceBarChainAux G G.one pairs)) = 0
    rw [aux_d, h]
    omega
  · simp only [torusBarCycle]
    rw [E1_cons, E1_cons, h]
    have h0 : evalChain1 G f (barD2 G []) = 0 := rfl
    rw [h0]
    omega

theorem part4 : ∀ (F G Gsp : GroupData) (ι : GroupHom F G) (ρ : GroupHom G Gsp)
      (σSp : Gsp.carrier → Gsp.carrier → Int) (z : BarChain2 F),
      (∀ x : F.carrier, ρ.toFun (ι.toFun x) = Gsp.one) →
      IsBarCycle2 F z →
      evalChain2 G (pullbackCocycle2 ρ σSp) (pushChain2 ι z) = 0 := by
  intro F G Gsp ι ρ σSp z hρ hz
  rw [← ev2_push]
  rw [cobdry_eval F _ (fun _ => σSp Gsp.one Gsp.one) (fun a b => ?_) z]
  · exact hz _
  · show σSp (ρ.toFun (ι.toFun a)) (ρ.toFun (ι.toFun b)) = _
    rw [hρ, hρ]
    omega

end OMA.S_mo_223580.D195

namespace OMA.S_mo_223580.D195

theorem alg (m n a b c d : Int) (hdet : a * d - b * c ≠ 0) (h1 : m * a + n * b = 0)
    (h2 : m * c + n * d = 0) : m = 0 ∧ n = 0 := by
  have e1 : m * (a * d - b * c) = d * (m * a + n * b) - b * (m * c + n * d) := by
    simp only [Int.mul_sub, Int.mul_add]
    simp only [Int.mul_comm, Int.mul_left_comm]
    omega
  have e2 : n * (a * d - b * c) = a * (m * c + n * d) - c * (m * a + n * b) := by
    simp only [Int.mul_sub, Int.mul_add]
    simp only [Int.mul_comm, Int.mul_left_comm]
    omega
  rw [h1, h2, Int.mul_zero, Int.mul_zero, Int.sub_zero] at e1 e2
  constructor
  · rcases Int.mul_eq_zero.mp e1 with h | h
    · exact h
    · exact absurd h hdet
  · rcases Int.mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hdet

theorem part5_core (G : GroupData) (e σ : G.carrier → G.carrier → Int) (z1 z2 : BarChain2 G)
    (he : IsCocycle2 G e) (hσ : IsCocycle2 G σ) (h1 : IsBarCycle2 G z1) (h2 : IsBarCycle2 G z2)
    (a b c d : Int) (ha : evalChain2 G e z1 = a) (hb : evalChain2 G e z2 = b)
    (hc : evalChain2 G σ z1 = c) (hd : evalChain2 G σ z2 = d) :
    (a * d - b * c ≠ 0 →
        (∀ m n : Int, IsBarBoundary2 G (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) →
          m = 0 ∧ n = 0) ∧
        (∀ m n : Int, IsCoboundary2 G (fun x y => m * e x y + n * σ x y) →
          m = 0 ∧ n = 0)) ∧
      ((a * d - b * c = 1 ∨ a * d - b * c = -1) →
        ∃ ze zσ : BarChain2 G,
          IsBarCycle2 G ze ∧ IsBarCycle2 G zσ ∧
          evalChain2 G e ze = 1 ∧ evalChain2 G σ ze = 0 ∧
          evalChain2 G e zσ = 0 ∧ evalChain2 G σ zσ = 1) := by
  have P1 := part1 G
  refine ⟨fun hdet => ⟨fun m n hB => ?_, fun m n hC => ?_⟩, fun hdet => ?_⟩
  · have q1 := P1.2.1 e _ he hB
    have q2 := P1.2.1 σ _ hσ hB
    rw [ev2_comb, ha, hb] at q1
    rw [ev2_comb, hc, hd] at q2
    exact alg m n a b c d hdet q1 q2
  · have q1 := P1.2.2 _ z1 hC h1
    have q2 := P1.2.2 _ z2 hC h2
    rw [ev2_lin, ha, hc] at q1
    rw [ev2_lin, hb, hd] at q2
    have hdet' : a * d - c * b ≠ 0 := by rw [Int.mul_comm c b]; exact hdet
    exact alg m n a c b d hdet' q1 q2
  · rcases hdet with hdet | hdet
    · refine ⟨addChain2 (scaleChain2 d z1) (scaleChain2 (-c) z2),
        addChain2 (scaleChain2 (-b) z1) (scaleChain2 a z2),
        cyc_comb G _ _ _ _ h1 h2, cyc_comb G _ _ _ _ h1 h2, ?_, ?_, ?_, ?_⟩
      all_goals rw [ev2_comb]
      all_goals simp only [ha, hb, hc, hd, Int.neg_mul]
      all_goals (try simp only [Int.mul_comm] at hdet ⊢)
      all_goals omega
    · refine ⟨addChain2 (scaleChain2 (-d) z1) (scaleChain2 c z2),
        addChain2 (scaleChain2 b z1) (scaleChain2 (-a) z2),
        cyc_comb G _ _ _ _ h1 h2, cyc_comb G _ _ _ _ h1 h2, ?_, ?_, ?_, ?_⟩
      all_goals rw [ev2_comb]
      all_goals simp only [ha, hb, hc, hd, Int.neg_mul]
      all_goals (try simp only [Int.mul_comm] at hdet ⊢)
      all_goals omega

theorem part5 : ∀ (G : GroupData) (e σ : G.carrier → G.carrier → Int) (z1 z2 : BarChain2 G),
      IsCocycle2 G e → IsCocycle2 G σ →
      IsBarCycle2 G z1 → IsBarCycle2 G z2 →
      let a := evalChain2 G e z1
      let b := evalChain2 G e z2
      let c := evalChain2 G σ z1
      let d := evalChain2 G σ z2
      let det := a * d - b * c
      (det ≠ 0 →
        (∀ m n : Int, IsBarBoundary2 G (addChain2 (scaleChain2 m z1) (scaleChain2 n z2)) →
          m = 0 ∧ n = 0) ∧
        (∀ m n : Int, IsCoboundary2 G (fun x y => m * e x y + n * σ x y) →
          m = 0 ∧ n = 0)) ∧
      ((det = 1 ∨ det = -1) →
        ∃ ze zσ : BarChain2 G,
          IsBarCycle2 G ze ∧ IsBarCycle2 G zσ ∧
          evalChain2 G e ze = 1 ∧ evalChain2 G σ ze = 0 ∧
          evalChain2 G e zσ = 0 ∧ evalChain2 G σ zσ = 1) :=
  fun G e σ z1 z2 he hσ h1 h2 =>
    part5_core G e σ z1 z2 he hσ h1 h2 _ _ _ _ rfl rfl rfl rfl

end OMA.S_mo_223580.D195

namespace OMA.S_mo_223580.D195

theorem two_dvd_tri (x : Int) : 2 ∣ x * (x - 1) := by
  apply Int.dvd_of_emod_eq_zero
  rw [Int.mul_emod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with h | h
  · rw [h, Int.zero_mul]
    rfl
  · have h' : (x - 1) % 2 = 0 := by omega
    rw [h', Int.mul_zero]
    rfl

theorem tri_add (x y : Int) :
    (x + y) * (x + y - 1) / 2 = x * (x - 1) / 2 + y * (y - 1) / 2 + x * y := by
  have h1 := Int.mul_ediv_cancel' (two_dvd_tri (x + y))
  have h2 := Int.mul_ediv_cancel' (two_dvd_tri x)
  have h3 := Int.mul_ediv_cancel' (two_dvd_tri y)
  generalize (x + y) * (x + y - 1) / 2 = A at h1 ⊢
  generalize x * (x - 1) / 2 = B at h2 ⊢
  generalize y * (y - 1) / 2 = C at h3 ⊢
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
    at h1 h2 h3
  simp only [Int.mul_comm y x] at h1 h2 h3
  omega

theorem heis_cocycle (a b d : Heis3) :
    heisEulerCocycle b d - heisEulerCocycle (heis3Mul a b) d +
      heisEulerCocycle a (heis3Mul b d) - heisEulerCocycle a b = 0 := by
  obtain ⟨x1, y1, z1⟩ := a
  obtain ⟨x2, y2, z2⟩ := b
  obtain ⟨x3, y3, z3⟩ := d
  simp only [heisEulerCocycle, heis3Mul]
  rw [tri_add]
  generalize x1 * (x1 - 1) / 2 = T1
  generalize x2 * (x2 - 1) / 2 = T2
  simp only [Int.add_mul, Int.mul_add]
  simp only [Int.mul_comm, Int.mul_left_comm]
  omega

theorem euler_cocycle : IsCocycle2 modelGammaGroup modelEulerCocycle :=
  fun a b d => heis_cocycle a.fiber b.fiber d.fiber

theorem meyer_cocycle : IsCocycle2 z2Group baseMeyerCocycle := by
  intro a b d
  show b.1 * d.2 - (a.1 + b.1) * d.2 + a.1 * (b.2 + d.2) - a.1 * b.2 = 0
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem cyc_scale (G : GroupData) (m : Int) (z : BarChain2 G) (h : IsBarCycle2 G z) :
    IsBarCycle2 G (scaleChain2 m z) := by
  intro f
  rw [E1_scale, h f, Int.mul_zero]

theorem zFiber_cyc : IsBarCycle2 modelGammaGroup
    (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) :=
  (part3 modelGammaGroup).1 _ (by
    rfl)

theorem zBase_cyc : IsBarCycle2 modelGammaGroup
    (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) :=
  (part3 modelGammaGroup).2 _ _ (by
    rfl)

theorem part6 : (∃ x y : ModelGamma, modelGammaGroup.mul x y ≠ modelGammaGroup.mul y x) ∧
     (∀ x : Heis3, modelSpRep.toFun (modelFiberIncl.toFun x) = z2Group.one) ∧
     IsCocycle2 modelGammaGroup modelEulerCocycle ∧
     IsCocycle2 z2Group baseMeyerCocycle ∧
     (groupComm modelGammaGroup (⟨⟨1, 0, 0⟩, 0, 0⟩ : ModelGamma) (⟨⟨0, 2, 0⟩, 0, 0⟩ : ModelGamma)
        ≠ modelGammaGroup.one ∧
      groupComm modelGammaGroup (⟨⟨2, 0, 0⟩, 0, 0⟩ : ModelGamma) (⟨⟨0, -1, 0⟩, 0, 0⟩ : ModelGamma)
        ≠ modelGammaGroup.one ∧
      commProdAux modelGammaGroup modelGammaGroup.one modelFiberSurfacePairs = modelGammaGroup.one) ∧
     (IsBarCycle2 modelGammaGroup (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) ∧
      IsBarCycle2 modelGammaGroup (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) ∧
      evalChain2 modelGammaGroup modelEulerCocycle
        (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = -1 ∧
      evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
        (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = 0 ∧
      evalChain2 modelGammaGroup modelEulerCocycle
        (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 0 ∧
      evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
        (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 1 ∧
      (∃ ze zσ : BarChain2 modelGammaGroup,
        IsBarCycle2 modelGammaGroup ze ∧ IsBarCycle2 modelGammaGroup zσ ∧
        evalChain2 modelGammaGroup modelEulerCocycle ze = 1 ∧
        evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle) ze = 0 ∧
        evalChain2 modelGammaGroup modelEulerCocycle zσ = 0 ∧
        evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle) zσ = 1)) := by
  have e1 : evalChain2 modelGammaGroup modelEulerCocycle
      (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = -1 := by decide
  have e2 : evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
      (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs) = 0 := by decide
  have e3 : evalChain2 modelGammaGroup modelEulerCocycle
      (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 0 := by decide
  have e4 : evalChain2 modelGammaGroup (pullbackCocycle2 modelSpRep baseMeyerCocycle)
      (torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB) = 1 := by decide
  refine ⟨⟨⟨⟨1, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, ?_⟩, fun _ => rfl, euler_cocycle,
    meyer_cocycle, ⟨?_, ?_, ?_⟩, zFiber_cyc, zBase_cyc, e1, e2, e3, e4,
    scaleChain2 (-1) (surfaceBarCycle modelGammaGroup modelFiberSurfacePairs),
    torusBarCycle modelGammaGroup modelBaseGenA modelBaseGenB,
    cyc_scale _ _ _ zFiber_cyc, zBase_cyc, ?_, ?_, e3, e4⟩
  · intro h
    have h' := congrArg (fun g : ModelGamma => g.fiber.z) h
    exact absurd h' (by decide)
  · intro h
    have h' := congrArg (fun g : ModelGamma => g.fiber.z) h
    exact absurd h' (by decide)
  · intro h
    have h' := congrArg (fun g : ModelGamma => g.fiber.z) h
    exact absurd h' (by decide)
  · rfl
  · exact (ev2_scale _ _ _ _).trans (by rw [e1]; rfl)
  · exact (ev2_scale _ _ _ _).trans (by rw [e2]; rfl)

end OMA.S_mo_223580.D195

theorem OMA.solution : type_of% @OMA.S_mo_223580.main :=
  ⟨OMA.S_mo_223580.D195.part1, OMA.S_mo_223580.D195.part2, OMA.S_mo_223580.D195.part3,
    OMA.S_mo_223580.D195.part4, OMA.S_mo_223580.D195.part5, OMA.S_mo_223580.D195.part6⟩
