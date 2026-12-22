import OMAStatements.S_mo_67051

namespace OMA.S_mo_67051.D185
open OMA.S_mo_67051
theorem az (A : AbData) (x : A.Carrier) : A.add x A.zero = x := by rw [A.add_comm, A.zero_add]
theorem na (A : AbData) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by rw [A.add_comm, A.add_neg]
theorem ui (A : AbData) (a b : A.Carrier) (h : A.add a b = A.zero) : b = A.neg a := by
  rw [← A.zero_add b, ← na A a, A.add_assoc, h, az]
theorem cl (A : AbData) (a x y : A.Carrier) (h : A.add a x = A.add a y) : x = y := by
  rw [← A.zero_add x, ← A.zero_add y, ← na A a, A.add_assoc, A.add_assoc, h]
theorem hz {A B : AbData} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply cl B (f.toFun A.zero)
  rw [← f.map_add, A.zero_add, az]
theorem hn {A B : AbData} (f : AbHom A B) (x : A.Carrier) : f.toFun (A.neg x) = B.neg (f.toFun x) :=
  ui B _ _ (by rw [← f.map_add, A.add_neg, hz])
theorem G4 (A : AbData) (a b c d : A.Carrier) (ha : a = A.zero) (hbc : A.add c b = A.zero) (hd : d = A.zero) :
    A.add (A.add a b) (A.add c d) = A.zero := by
  rw [ha, hd, A.zero_add, az, A.add_comm, hbc]
theorem G3 (A : AbData) (a b c : A.Carrier) (ha : a = A.zero) (hbc : A.add c b = A.zero) :
    A.add (A.add a b) c = A.zero := by
  rw [ha, A.zero_add, A.add_comm, hbc]
theorem dd {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 2)) :
    totD D n (totD D (n + 1) x) = totZero D n := by
  funext α
  unfold totD
  by_cases h : α.val < N
  · rw [dif_pos h, dif_pos h]
    by_cases h2 : α.val + 1 < N
    · rw [dif_pos h2, (D.dv α n).map_add]; erw [(D.dh ⟨α.val, h⟩ n).map_add]
      exact G4 _ _ _ _ _ (D.dv_comp _ _ _) (D.anticomm ⟨α.val, h⟩ n _) (D.dh_comp α.val (by omega) n _)
    · rw [dif_neg h2, (D.dv α n).map_add]
      exact G3 _ _ _ _ (D.dv_comp _ _ _) (D.anticomm ⟨α.val, h⟩ n _)
  · rw [dif_neg h, dif_neg h]
    exact D.dv_comp _ _ _
theorem tz {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier), (D.dh α n).toFun x = (D.obj α.castSucc n).zero)
    (n : Nat) (x : TotCarrier D (n + 1)) (α : Fin (N + 1)) : totD D n x α = (D.dv α n).toFun (x α) := by
  unfold totD
  split
  · rename_i h
    erw [hdh ⟨α.val, h⟩ n]
    exact az _ _
  · rfl
theorem P1b {N : Nat} (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier), (D.dh α n).toFun x = (D.obj α.castSucc n).zero)
    (n : Nat) (x : TotCarrier D (n + 1)) :
    (IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α)) ∧
    (IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α)) :=
  ⟨⟨fun h α => by have := congrFun h α; rwa [tz D hdh] at this,
    fun h => funext fun α => by rw [tz D hdh]; exact h α⟩,
   ⟨fun ⟨y, hy⟩ α => ⟨y α, by rw [← hy, tz D hdh]⟩,
    fun h => ⟨fun α => Classical.choose (h α), funext fun α => by rw [tz D hdh]; exact Classical.choose_spec (h α)⟩⟩⟩
theorem t0 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨0, by decide⟩ = (D.obj ⟨0, by decide⟩ n).add ((D.dv ⟨0, by decide⟩ n).toFun (x ⟨0, by decide⟩))
      ((D.dh ⟨0, by decide⟩ n).toFun (x ⟨1, by decide⟩)) := by
  unfold totD; rw [dif_pos (by decide)]
theorem t1 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨1, by decide⟩ = (D.dv ⟨1, by decide⟩ n).toFun (x ⟨1, by decide⟩) := by
  unfold totD; rw [dif_neg (by decide)]
theorem sb (A : AbData) (a b : A.Carrier) : A.add (A.add a b) (A.neg b) = a := by
  rw [A.add_assoc, A.add_neg, az]
theorem bs (A : AbData) (a b : A.Carrier) : A.add (A.add a (A.neg b)) b = a := by
  rw [A.add_assoc, na, az]
theorem nn (A : AbData) (a : A.Carrier) : A.neg (A.neg a) = a := (ui A _ _ (na A a)).symm
theorem n0 (A : AbData) : A.neg A.zero = A.zero := (ui A _ _ (A.zero_add _)).symm
theorem ns (A : AbData) (a b : A.Carrier) : A.add a (A.neg (A.add a (A.neg b))) = b := by
  have : Std.Associative A.add := ⟨A.add_assoc⟩
  have : Std.Commutative A.add := ⟨A.add_comm⟩
  calc _ = A.add (A.add a (A.neg (A.add a (A.neg b)))) (A.add (A.neg b) b) := by rw [na, az]
    _ = A.add (A.add (A.add a (A.neg b)) (A.neg (A.add a (A.neg b)))) b := by ac_rfl
    _ = b := by rw [A.add_neg, A.zero_add]
def mk2 (D : BoundedDoubleCx 1) (n : Nat) (a : (D.obj ⟨0, by decide⟩ n).Carrier) (b : (D.obj ⟨1, by decide⟩ n).Carrier) :
    TotCarrier D n := fun α =>
  match α with
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
theorem f2 (D : BoundedDoubleCx 1) (n : Nat) (x y : TotCarrier D n) (h0 : x ⟨0, by decide⟩ = y ⟨0, by decide⟩)
    (h1 : x ⟨1, by decide⟩ = y ⟨1, by decide⟩) : x = y := by
  funext α
  obtain ⟨_ | _ | k, hk⟩ := α
  · exact h0
  · exact h1
  · omega
theorem P2a (D : BoundedDoubleCx 1) (n : Nat) (c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier) :
    IsTotBoundary D n (col0Incl D (n + 1) c₀) ↔
      ∃ c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier,
        IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ ∧
        VertHomologous D ⟨0, by decide⟩ n c₀ ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁) := by
  constructor
  · rintro ⟨y, hy⟩
    have h0 := congrFun hy ⟨0, by decide⟩
    have h1 := congrFun hy ⟨1, by decide⟩
    rw [t0] at h0
    rw [t1] at h1
    refine ⟨y ⟨1, by decide⟩, h1, y ⟨0, by decide⟩, ?_⟩
    show _ = (D.obj ⟨0, by decide⟩ (n + 1)).add c₀ _
    rw [← show _ = c₀ from h0, sb]
  · rintro ⟨c₁, hc, z, hz⟩
    refine ⟨mk2 D (n + 2) z c₁, f2 D _ _ _ ?_ ?_⟩
    · rw [t0]
      show (D.obj ⟨0, by decide⟩ (n + 1)).add ((D.dv ⟨0, by decide⟩ (n + 1)).toFun z) _ = c₀
      rw [hz]; exact bs _ _ _
    · rw [t1]; exact hc
theorem P2b (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) (hx : IsTotCycle D n x) :
    IsVertBoundary D ⟨1, by decide⟩ n (x ⟨1, by decide⟩) ↔
      ∃ c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier,
        IsVertCycle D ⟨0, by decide⟩ n c₀ ∧ TotHomologous D n x (col0Incl D (n + 1) c₀) := by
  have h0 := congrFun hx ⟨0, by decide⟩
  have h1 := congrFun hx ⟨1, by decide⟩
  rw [t0] at h0
  rw [t1] at h1
  constructor
  · rintro ⟨y₁, hy⟩
    have ac := D.anticomm ⟨0, by decide⟩ n y₁
    refine ⟨(D.obj ⟨0, by decide⟩ (n + 1)).add (x ⟨0, by decide⟩) ((D.obj ⟨0, by decide⟩ (n + 1)).neg ((D.dh ⟨0, by decide⟩ (n + 1)).toFun y₁)), ?_, ?_⟩
    · have e := ui _ _ _ ac
      show (D.dv ⟨0, by decide⟩ n).toFun ((D.obj ⟨0, by decide⟩ (n + 1)).add _ _) = _
      rw [(D.dv _ n).map_add, hn]
      erw [e, nn, hy]
      exact h0
    · refine ⟨mk2 D (n + 2) (D.obj ⟨0, by decide⟩ (n + 2)).zero y₁, f2 D _ _ _ ?_ ?_⟩
      · rw [t0]
        show (D.obj ⟨0, by decide⟩ (n + 1)).add ((D.dv ⟨0, by decide⟩ (n + 1)).toFun (D.obj ⟨0, by decide⟩ (n + 2)).zero)
          ((D.dh ⟨0, by decide⟩ (n + 1)).toFun y₁) = (D.obj ⟨0, by decide⟩ (n + 1)).add (x ⟨0, by decide⟩)
            ((D.obj ⟨0, by decide⟩ (n + 1)).neg ((D.obj ⟨0, by decide⟩ (n + 1)).add (x ⟨0, by decide⟩)
              ((D.obj ⟨0, by decide⟩ (n + 1)).neg ((D.dh ⟨0, by decide⟩ (n + 1)).toFun y₁))))
        rw [hz, AbData.zero_add, ns]
      · rw [t1]
        show (D.dv ⟨1, by decide⟩ (n + 1)).toFun y₁ = (D.obj ⟨1, by decide⟩ (n + 1)).add (x ⟨1, by decide⟩)
          ((D.obj ⟨1, by decide⟩ (n + 1)).neg (D.obj ⟨1, by decide⟩ (n + 1)).zero)
        rw [n0, az, hy]
  · rintro ⟨c₀, _, y, hy⟩
    have e := congrFun hy ⟨1, by decide⟩
    rw [t1] at e
    refine ⟨y ⟨1, by decide⟩, ?_⟩
    rw [e]
    show (D.obj ⟨1, by decide⟩ (n + 1)).add (x ⟨1, by decide⟩) ((D.obj ⟨1, by decide⟩ (n + 1)).neg (D.obj ⟨1, by decide⟩ (n + 1)).zero) = _
    rw [n0, az]
theorem P2c (D : BoundedDoubleCx 1) (n : Nat) (c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier)
    (hc : IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁) :
    (∃ x : TotCarrier D (n + 2), IsTotCycle D (n + 1) x ∧ x ⟨1, by decide⟩ = c₁) ↔
      IsVertBoundary D ⟨0, by decide⟩ n ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h0 := congrFun hx ⟨0, by decide⟩
    rw [t0] at h0
    refine ⟨(D.obj ⟨0, by decide⟩ (n + 2)).neg (x ⟨0, by decide⟩), ?_⟩
    rw [hn]
    exact (ui _ _ _ h0).symm
  · rintro ⟨z, hz'⟩
    refine ⟨mk2 D (n + 2) ((D.obj ⟨0, by decide⟩ (n + 2)).neg z) c₁, f2 D _ _ _ ?_ ?_, rfl⟩
    · rw [t0]
      show (D.obj ⟨0, by decide⟩ (n + 1)).add ((D.dv ⟨0, by decide⟩ (n + 1)).toFun ((D.obj ⟨0, by decide⟩ (n + 2)).neg z))
          ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁) = (D.obj ⟨0, by decide⟩ (n + 1)).zero
      rw [hn, hz', na]
    · rw [t1]; exact hc
theorem S1 (S : ShortExactSeq) (c : S.C.Carrier) (h : S.C.add c c = S.C.zero) : ∃ a, SnakeDeltaRel S c a := by
  obtain ⟨b, hb⟩ := S.p_surj c
  obtain ⟨a, ha⟩ := (S.exact (S.B.add b b)).1 (by rw [S.p.map_add, hb, h])
  exact ⟨a, b, hb, ha⟩
theorem S2 (S : ShortExactSeq) (c : S.C.Carrier) (a₁ a₂ : S.A.Carrier) (h1 : SnakeDeltaRel S c a₁)
    (h2 : SnakeDeltaRel S c a₂) : ∃ u, S.A.add a₁ (S.A.neg a₂) = S.A.add u u := by
  obtain ⟨b₁, p1, i1⟩ := h1
  obtain ⟨b₂, p2, i2⟩ := h2
  obtain ⟨u, hu⟩ := (S.exact (S.B.add b₁ (S.B.neg b₂))).1 (by rw [S.p.map_add, hn, p1, p2, AbData.add_neg])
  refine ⟨u, S.i_inj _ _ ?_⟩
  have : Std.Associative S.B.add := ⟨S.B.add_assoc⟩
  have : Std.Commutative S.B.add := ⟨S.B.add_comm⟩
  have nd : S.B.neg (S.B.add b₂ b₂) = S.B.add (S.B.neg b₂) (S.B.neg b₂) := (ui _ _ _ (by
    calc S.B.add (S.B.add b₂ b₂) (S.B.add (S.B.neg b₂) (S.B.neg b₂))
        = S.B.add (S.B.add b₂ (S.B.neg b₂)) (S.B.add b₂ (S.B.neg b₂)) := by ac_rfl
      _ = S.B.zero := by rw [S.B.add_neg, S.B.zero_add])).symm
  rw [S.i.map_add, S.i.map_add, hn, i1, i2, hu, nd]
  ac_rfl
def Z2 : AbData := ⟨Fin 2, 0, fun x y => x + y, fun x => -x, (by decide : ∀ x y z : Fin 2, x + y + z = x + (y + z)),
  (by decide : ∀ x : Fin 2, 0 + x = x), (by decide : ∀ x y : Fin 2, x + y = y + x), (by decide : ∀ x : Fin 2, x + -x = 0)⟩
def Z4 : AbData := ⟨Fin 4, 0, fun x y => x + y, fun x => -x, (by decide : ∀ x y z : Fin 4, x + y + z = x + (y + z)),
  (by decide : ∀ x : Fin 4, 0 + x = x), (by decide : ∀ x y : Fin 4, x + y = y + x), (by decide : ∀ x : Fin 4, x + -x = 0)⟩
def Z22 : AbData := ⟨Fin 2 × Fin 2, (0, 0), fun x y => (x.1 + y.1, x.2 + y.2), fun x => (-x.1, -x.2),
  fun ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ => by revert a b c d e f; decide,
  fun ⟨a, b⟩ => by revert a b; decide, fun ⟨a, b⟩ ⟨c, d⟩ => by revert a b c d; decide,
  fun ⟨a, b⟩ => by revert a b; decide⟩
def U : AbData := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
def i24 (x : Fin 2) : Fin 4 := ⟨2 * x.val, by have := x.isLt; omega⟩
def p42 (b : Fin 4) : Fin 2 := ⟨b.val % 2, by omega⟩
def Sns : ShortExactSeq := ⟨Z2, Z4, Z2, ⟨i24, (by decide : ∀ x y : Fin 2, i24 (x + y) = i24 x + i24 y)⟩,
  ⟨p42, (by decide : ∀ x y : Fin 4, p42 (x + y) = p42 x + p42 y)⟩,
  (by decide : ∀ x y : Fin 2, i24 x = i24 y → x = y), (by decide : ∀ c : Fin 2, ∃ b, p42 b = c),
  (by decide : ∀ b : Fin 4, p42 b = 0 ↔ ∃ a, i24 a = b)⟩
def Ssp : ShortExactSeq := ⟨Z2, Z22, Z2, ⟨fun a => (a, 0), fun _ _ => rfl⟩, ⟨fun b => b.2, fun _ _ => rfl⟩,
  fun _ _ h => congrArg Prod.fst h, fun c => ⟨(0, c), rfl⟩,
  fun ⟨a, b⟩ => (by decide : ∀ a b : Fin 2, b = 0 ↔ ∃ c : Fin 2, (c, (0 : Fin 2)) = (a, b)) a b⟩
def Str : ShortExactSeq := ⟨Z4, Z4, U, ⟨fun a => a, fun _ _ => rfl⟩, ⟨fun _ => (), fun _ _ => rfl⟩,
  fun _ _ h => h, fun _ => ⟨(0 : Fin 4), rfl⟩, fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩⟩
def co (A0 C1 : AbData) (n : Nat) : Fin 2 → AbData
  | ⟨0, _⟩ => if n = 1 then A0 else U
  | ⟨1, _⟩ => if n = 2 then C1 else U
def zh (A B : AbData) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩
def cone2 (A0 C1 : AbData) (δ : AbHom C1 A0) : BoundedDoubleCx 1 where
  obj α n := co A0 C1 n α
  dv α n := zh _ _
  dh α n := match α, n with
    | ⟨0, _⟩, 1 => δ
    | _, _ => zh _ _
  dv_comp _ _ _ := rfl
  dh_comp k hk := absurd hk (by omega)
  anticomm α n x := by
    show AbData.add _ ((_ : AbHom _ _).toFun (AbData.zero _)) (AbData.zero _) = _
    rw [hz, az]
def idh : AbHom Z2 Z2 := ⟨fun x => x, fun _ _ => rfl⟩
theorem TN (n : Nat) : TotHomologyTrivial (cone2 Z2 Z2 idh) n := by
  intro x hx
  match n with
  | 0 =>
    refine ⟨mk2 _ 2 () (x ⟨0, by decide⟩), f2 _ _ _ _ ?_ rfl⟩
    rw [t0]; exact Z2.zero_add _
  | 1 =>
    have h0 := congrFun hx ⟨0, by decide⟩
    rw [t0] at h0
    refine ⟨totZero _ 3, f2 _ _ _ _ rfl ?_⟩
    rw [t1]; exact ((Z2.zero_add _).symm.trans h0).symm
  | m + 2 => exact ⟨totZero _ (m + 4), f2 _ _ _ _ rfl rfl⟩
theorem NS0 (C1 : AbData) : ¬ TotHomologyTrivial (cone2 Z2 C1 (zh _ _)) 0 := by
  intro h
  obtain ⟨y, hy⟩ := h (mk2 _ 1 (1 : Fin 2) ()) (f2 _ _ _ _ rfl rfl)
  have e := congrFun hy ⟨0, by decide⟩
  rw [t0] at e
  exact (by decide : (0 : Fin 2) + 0 ≠ 1) e
theorem NS1 : ¬ TotHomologyTrivial (cone2 Z2 Z2 (zh _ _)) 1 := by
  intro h
  obtain ⟨y, hy⟩ := h (mk2 _ 2 () (1 : Fin 2)) (f2 _ _ _ _ rfl rfl)
  have e := congrFun hy ⟨1, by decide⟩
  rw [t1] at e
  exact (by decide : (0 : Fin 2) ≠ 1) e
end OMA.S_mo_67051.D185
open OMA.S_mo_67051 OMA.S_mo_67051.D185 in
theorem OMA.solution : type_of% @OMA.S_mo_67051.main := by
  refine ⟨fun N D => ⟨fun n x => dd D n x, fun hdh n x => P1b D hdh n x⟩,
    fun D n => ⟨fun c₀ _ => P2a D n c₀, fun x hx => P2b D n x hx, fun c₁ hc => P2c D n c₁ hc⟩,
    fun S c h => ⟨S1 S c h, fun a₁ a₂ h1 h2 => S2 S c a₁ a₂ h1 h2⟩,
    Sns, Ssp, Str, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    cone2 Z2 Z2 idh, cone2 Z2 Z2 (zh _ _), cone2 Z2 U (zh _ _),
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, ?_⟩, ⟨rfl, rfl, fun _ => ⟨(0 : Fin 4), ⟨(0 : Fin 4), rfl, rfl⟩, rfl⟩⟩,
    TN, ⟨NS0 Z2, NS1⟩, NS0 U⟩
  · exact (by decide : ∀ x : Fin 2, ∃ b : Fin 4, p42 b = x ∧ i24 x = b + b)
  · intro x
    exact ⟨((0 : Fin 2), x), rfl, (by decide : ∀ x : Fin 2, ((0 : Fin 2), (0 : Fin 2)) = ((0 : Fin 2) + 0, x + x)) x⟩
