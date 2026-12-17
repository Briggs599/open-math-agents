import OMAStatements.S_mo_162415

namespace OMA.S_mo_162415

theorem unitMul (M : CommMonoid) (a b : M.M) (ha : IsUnit M a) (hb : IsUnit M b) : IsUnit M (M.mul a b) := by
  obtain ⟨y1, h1⟩ := ha
  obtain ⟨y2, h2⟩ := hb
  refine ⟨M.mul y1 y2, ?_⟩
  rw [M.mul_assoc, ← M.mul_assoc b y1 y2, M.mul_comm b y1, M.mul_assoc y1 b y2, h2,
    M.mul_comm y1 M.one, M.one_mul, h1]

theorem q1 (R : RingSpectrumData) :
    IsUnit R.Pi0 (R.pi0Map R.OmegaInf.one) ∧
      (∀ x y : GL1 R, IsUnit R.Pi0 (R.pi0Map (R.OmegaInf.mul x.1 y.1))) ∧
      (∃ proj : GL1 R → Units R.Pi0, ∀ x : GL1 R, (proj x).1 = R.pi0Map x.1) ∧
      (∃ f : GL1 R → GL1 (connectiveCover R), IsBijection f) := by
  refine ⟨⟨R.Pi0.one, ?_⟩, fun x y => ?_, ⟨fun x => ⟨R.pi0Map x.1, x.2⟩, fun _ => rfl⟩,
    ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩⟩
  · rw [R.pi0Map_one, R.Pi0.one_mul]
  · rw [R.pi0Map_mul]; exact unitMul _ _ _ x.2 y.2

theorem q2 (Adj : AdjunctionData) (R : Adj.CAlgObj) (k : Int) (hk : k < 0) :
    IsTrivialHom (Adj.SpHom (Adj.sphere k) (Adj.U R)) := by
  have ht : IsTrivialHom (Adj.CAlgHom (Adj.F (Adj.sphere k)) R) := by
    rw [Adj.F_neg_initial k hk]; exact Adj.S0_initial R
  obtain ⟨⟨c, _⟩, hu⟩ := ht
  refine ⟨⟨Adj.adjFwd _ _ c, trivial⟩, fun x y => ?_⟩
  rw [← Adj.adj_right _ _ x, ← Adj.adj_right _ _ y, hu (Adj.adjBwd _ _ x) (Adj.adjBwd _ _ y)]

def IntM : CommMonoid where
  M := Int
  one := 1
  mul a b := a * b
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul

def exR : RingSpectrumData where
  OmegaInf := IntM
  Pi0 := IntM
  pi0Map x := x
  pi0Map_one := rfl
  pi0Map_mul _ _ := rfl
  NegPi _ := Bool

theorem q3 : ∃ R : RingSpectrumData,
      (∃ a b : R.NegPi 1, a ≠ b) ∧
      (∃ u v : GL1 R, u ≠ v) ∧
      (∃ z : R.OmegaInf.M, ¬ IsUnit R.Pi0 (R.pi0Map z)) := by
  refine ⟨exR, ⟨(true : Bool), (false : Bool), Bool.noConfusion⟩,
    ⟨⟨(1 : Int), (1 : Int), rfl⟩, ⟨(-1 : Int), (-1 : Int), rfl⟩, fun h => ?_⟩, ⟨(0 : Int), ?_⟩⟩
  · have h1 : (1 : Int) = -1 := congrArg Subtype.val h
    exact absurd h1 (by decide)
  · intro ⟨(y : Int), hy⟩
    have : (0 : Int) * y = 1 := hy
    rw [Int.zero_mul] at this
    exact absurd this (by decide)

end OMA.S_mo_162415

theorem OMA.solution : type_of% @OMA.S_mo_162415.main :=
  ⟨OMA.S_mo_162415.q1, OMA.S_mo_162415.q2, OMA.S_mo_162415.q3⟩
