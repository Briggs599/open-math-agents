import OMAStatements.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem sf_add : ∀ {n : Nat} (f g : Fin n → Int), sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show sumFin (fun i : Fin n => f ⟨i.1, _⟩ + g ⟨i.1, _⟩) + (f ⟨n, _⟩ + g ⟨n, _⟩) =
      (sumFin (fun i : Fin n => f ⟨i.1, _⟩) + f ⟨n, _⟩) + (sumFin (fun i : Fin n => g ⟨i.1, _⟩) + g ⟨n, _⟩)
    rw [sf_add]; omega

theorem sf_mul : ∀ {n : Nat} (a : Int) (f : Fin n → Int), sumFin (fun i => a * f i) = a * sumFin f
  | 0, a, _ => by show (0 : Int) = a * 0; rw [Int.mul_zero]
  | n + 1, a, f => by
    show sumFin (fun i : Fin n => a * f ⟨i.1, _⟩) + a * f ⟨n, _⟩ =
      a * (sumFin (fun i : Fin n => f ⟨i.1, _⟩) + f ⟨n, _⟩)
    rw [sf_mul, Int.mul_add]

theorem sf_zero : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by
    show sumFin (fun _ : Fin n => (0 : Int)) + 0 = 0
    rw [sf_zero]; rfl

theorem sf_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) : sumFin f = sumFin g := by
  have : f = g := funext h
  rw [this]

theorem sf_comm : ∀ {n m : Nat} (f : Fin n → Fin m → Int),
    sumFin (fun i => sumFin (fun k => f i k)) = sumFin (fun k => sumFin (fun i => f i k))
  | 0, m, f => by show (0 : Int) = _; exact (sf_zero).symm
  | n + 1, m, f => by
    show sumFin (fun i : Fin n => sumFin (fun k => f ⟨i.1, _⟩ k)) + sumFin (fun k => f ⟨n, _⟩ k) = _
    rw [sf_comm, ← sf_add]
    rfl

theorem sf_delta : ∀ {n : Nat} (a : Fin n → Int) (j : Fin n),
    sumFin (fun i => if i = j then a i else 0) = a j
  | 0, _, j => absurd j.2 (Nat.not_lt_zero _)
  | n + 1, a, j => by
    show sumFin (fun i : Fin n => if (⟨i.1, _⟩ : Fin (n + 1)) = j then a ⟨i.1, _⟩ else 0) +
      (if (⟨n, _⟩ : Fin (n + 1)) = j then a ⟨n, _⟩ else 0) = a j
    by_cases hj : j.1 = n
    · have e : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
      rw [if_pos e]
      have : sumFin (fun i : Fin n => if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = j then a ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) = sumFin (fun _ : Fin n => (0 : Int)) :=
        sf_congr (fun i => by rw [if_neg (fun h => by have := congrArg Fin.val h; simp only at this; omega)])
      rw [this, sf_zero, Int.zero_add, e]
    · have hlt : j.1 < n := by have := j.2; omega
      rw [if_neg (fun h => hj (congrArg Fin.val h).symm), Int.add_zero]
      have := sf_delta (fun i : Fin n => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hlt⟩
      rw [← this]
      apply sf_congr
      intro i
      by_cases hi : i = ⟨j.1, hlt⟩
      · subst hi; rw [if_pos (Fin.ext rfl), if_pos rfl]
      · rw [if_neg hi, if_neg (fun (h : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = j) => hi (Fin.ext (by have := congrArg Fin.val h; exact this)))]

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem sf_mul_right {n : Nat} (f : Fin n → Int) (u : Int) : sumFin f * u = sumFin (fun i => f i * u) := by
  rw [Int.mul_comm, ← sf_mul]; exact sf_congr (fun i => Int.mul_comm _ _)

theorem sum_D {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (j : Fin r) (m : Fin r → Int) :
    sumFin (fun k => sumFin (fun i => F.dualBasis c i k * m i) * F.ray (F.coneRays c j) k) = m j := by
  have e1 : sumFin (fun k => sumFin (fun i => F.dualBasis c i k * m i) * F.ray (F.coneRays c j) k) =
      sumFin (fun k => sumFin (fun i => m i * (F.dualBasis c i k * F.ray (F.coneRays c j) k))) :=
    sf_congr (fun k => by rw [sf_mul_right]; exact sf_congr (fun i => by
      rw [Int.mul_comm (F.dualBasis c i k) (m i), Int.mul_assoc]))
  rw [e1, sf_comm]
  have e2 : sumFin (fun i => sumFin (fun k => m i * (F.dualBasis c i k * F.ray (F.coneRays c j) k))) =
      sumFin (fun i => if i = j then m i else 0) :=
    sf_congr (fun i => by
      rw [sf_mul]
      have u := F.unimodular c i j
      unfold dotInt at u
      rw [u]
      by_cases h : i = j
      · rw [if_pos h, if_pos h, Int.mul_one]
      · rw [if_neg h, if_neg h, Int.mul_zero])
  rw [e2, sf_delta]

theorem sum_Ddual {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (k : Fin r) (e : Fin r → Int) :
    sumFin (fun i => F.dualBasis c i k * sumFin (fun l => e l * F.ray (F.coneRays c i) l)) = e k := by
  have e1 : sumFin (fun i => F.dualBasis c i k * sumFin (fun l => e l * F.ray (F.coneRays c i) l)) =
      sumFin (fun i => sumFin (fun l => e l * (F.dualBasis c i k * F.ray (F.coneRays c i) l))) :=
    sf_congr (fun i => by rw [← sf_mul]; exact sf_congr (fun l => by
      rw [← Int.mul_assoc, Int.mul_comm (F.dualBasis c i k) (e l), Int.mul_assoc]))
  rw [e1, sf_comm]
  have e2 : sumFin (fun l => sumFin (fun i => e l * (F.dualBasis c i k * F.ray (F.coneRays c i) l))) =
      sumFin (fun l => if l = k then e l else 0) :=
    sf_congr (fun l => by
      rw [sf_mul, F.unimodular_dual c k l]
      by_cases h : l = k
      · rw [if_pos h.symm, if_pos h, Int.mul_one]
      · rw [if_neg (fun h' => h h'.symm), if_neg h, Int.mul_zero])
  rw [e2, sf_delta]

def incAt {r : Nat} (i : Fin r) (α : MultiIdx r) : MultiIdx r := fun j => if j = i then α j + 1 else α j

theorem dec_inc {r : Nat} (i : Fin r) (α : MultiIdx r) : decAt i (incAt i α) = α := by
  funext j; dsimp only [decAt, incAt]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]; omega
  · rw [if_neg h, if_neg h]

theorem inc_dec {r : Nat} (i : Fin r) (α : MultiIdx r) (h0 : α i ≠ 0) : incAt i (decAt i α) = α := by
  funext j; dsimp only [decAt, incAt]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]; subst h; omega
  · rw [if_neg h, if_neg h]

theorem inc_ne {r : Nat} (i : Fin r) (α : MultiIdx r) : incAt i α i ≠ 0 := by
  unfold incAt; rw [if_pos rfl]; omega

theorem pair_reg {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (ω : RegForms r) (j : Fin r) (α : MultiIdx r) :
    pairLog (regToLog F c ω) (F.ray (F.coneRays c j)) α = mulZ j (ω j) α :=
  sum_D F c j (fun i => mulZ i (ω i) α)

theorem part1 {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) :
      (∀ ω1 ω2, regToLog F c ω1 = regToLog F c ω2 → ω1 = ω2) ∧
      (∀ ω, ∀ i, (resMap F c (regToLog F c ω) i).1 = fun _ => 0) ∧
      (∀ η, (∀ i, (resMap F c η i).1 = fun _ => 0) ↔ ∃ ω, regToLog F c ω = η) ∧
      (∀ g : (i : Fin r) → BoundaryRing r i, ∃ η, resMap F c η = g) := by
  have h1b : ∀ ω, ∀ i, (resMap F c (regToLog F c ω) i).1 = fun _ => 0 := by
    intro ω i; funext α
    show modZ i (pairLog (regToLog F c ω) (F.ray (F.coneRays c i))) α = 0
    unfold modZ
    rw [pair_reg]
    by_cases h : α i = 0
    · rw [if_pos h]; unfold mulZ; rw [if_pos h]
    · rw [if_neg h]
  refine ⟨fun ω1 ω2 h => ?_, h1b, fun η => ⟨fun hres => ?_, fun ⟨ω, hω⟩ => hω ▸ h1b ω⟩, fun g => ?_⟩
  · funext j β
    have e1 := pair_reg F c ω1 j (incAt j β)
    have e2 := pair_reg F c ω2 j (incAt j β)
    rw [h] at e1
    have := e1.symm.trans e2
    unfold mulZ at this
    rw [if_neg (inc_ne j β), if_neg (inc_ne j β), dec_inc] at this
    exact this
  · refine ⟨fun i β => pairLog η (F.ray (F.coneRays c i)) (incAt i β), ?_⟩
    funext k α
    have hm : ∀ i, mulZ i (fun β => pairLog η (F.ray (F.coneRays c i)) (incAt i β)) α =
        pairLog η (F.ray (F.coneRays c i)) α := by
      intro i
      unfold mulZ
      by_cases h : α i = 0
      · rw [if_pos h]
        have := congrFun (hres i) α
        change modZ i (pairLog η (F.ray (F.coneRays c i))) α = 0 at this
        unfold modZ at this; rw [if_pos h] at this
        exact this.symm
      · rw [if_neg h]
        show pairLog η (F.ray (F.coneRays c i)) (incAt i (decAt i α)) = _
        rw [inc_dec i α h]
    show sumFin (fun i => F.dualBasis c i k * mulZ i _ α) = η k α
    rw [sf_congr (fun i => by rw [hm i])]
    exact sum_Ddual F c k (fun l => η l α)
  · refine ⟨fun k α => sumFin (fun i => F.dualBasis c i k * (g i).1 α), ?_⟩
    funext j
    apply Subtype.ext
    funext α
    show modZ j (pairLog _ (F.ray (F.coneRays c j))) α = (g j).1 α
    unfold modZ pairLog dotInt
    rw [sum_D F c j (fun i => (g i).1 α)]
    by_cases h : α j = 0
    · rw [if_pos h]
    · rw [if_neg h, (g j).2 α h]

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem dot_sub {r : Nat} (m1 m2 u : Fin r → Int) :
    dotInt (fun k => m1 k - m2 k) u = dotInt m1 u - dotInt m2 u := by
  unfold dotInt
  have : sumFin (fun k => (m1 k - m2 k) * u k) = sumFin (fun k => m1 k * u k + (-1) * (m2 k * u k)) :=
    sf_congr (fun k => by rw [Int.sub_mul]; omega)
  rw [this, sf_add, sf_mul]; omega

theorem dot_neg {r : Nat} (m u : Fin r → Int) : dotInt (fun k => -m k) u = -dotInt m u := by
  unfold dotInt
  have : sumFin (fun k => (-m k) * u k) = sumFin (fun k => (-1) * (m k * u k)) :=
    sf_congr (fun k => by rw [Int.neg_mul]; omega)
  rw [this, sf_mul]; omega

theorem lin_refl {r : Nat} (F : SmoothFan r) (D : Fin F.numRays → Int) : LinEquiv F D D :=
  ⟨fun _ => 0, fun ρ => by
    show D ρ - D ρ = dotInt (fun _ => 0) (F.ray ρ)
    unfold dotInt
    rw [Int.sub_self, sf_congr (fun k => Int.zero_mul (F.ray ρ k)), sf_zero]⟩

theorem lin_symm {r : Nat} (F : SmoothFan r) {D1 D2 : Fin F.numRays → Int} (h : LinEquiv F D1 D2) :
    LinEquiv F D2 D1 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨fun k => -m k, fun ρ => ?_⟩
  show D1 ρ - D2 ρ = dotInt (fun k => -m k) (F.ray ρ)
  rw [dot_neg]; have := hm ρ; unfold divMap at this; omega

theorem lin_trans {r : Nat} (F : SmoothFan r) {D1 D2 D3 : Fin F.numRays → Int} (h1 : LinEquiv F D1 D2)
    (h2 : LinEquiv F D2 D3) : LinEquiv F D1 D3 := by
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨fun k => m1 k - -m2 k, fun ρ => ?_⟩
  show D3 ρ - D1 ρ = dotInt (fun k => m1 k - -m2 k) (F.ray ρ)
  rw [dot_sub, dot_neg]
  have a := hm1 ρ; have b := hm2 ρ; unfold divMap at a b; omega

theorem pic_eq {r : Nat} (F : SmoothFan r) (D1 D2 : Fin F.numRays → Int) :
    picProj F D1 = picProj F D2 ↔ LinEquiv F D1 D2 := by
  constructor
  · intro h
    let P : PicGroup F → Prop := Quot.lift (fun D => LinEquiv F D1 D) (fun a b hab => by
      apply propext; constructor
      · intro ha; exact lin_trans F ha hab
      · intro hb; exact lin_trans F hb (lin_symm F hab))
    have h1 : P (picProj F D1) := lin_refl F D1
    rw [h] at h1
    exact h1
  · intro h; exact Quot.sound h

theorem part2a {r : Nat} (F : SmoothFan r) :
    (∀ m1 m2, divMap F m1 = divMap F m2 → m1 = m2) ∧
    (∀ D, picProj F D = picZero F ↔ ∃ m, D = divMap F m) := by
  refine ⟨fun m1 m2 h => ?_, fun D => ?_⟩
  · have hz := F.complete (fun k => m1 k - m2 k) (fun ρ => by
      rw [dot_sub]; have := congrFun h ρ; unfold divMap at this; omega)
    funext k
    have : m1 k - m2 k = 0 := congrFun hz k
    omega
  · unfold picZero
    rw [pic_eq]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨fun k => -m k, funext fun ρ => ?_⟩
      show D ρ = dotInt (fun k => -m k) (F.ray ρ)
      rw [dot_neg]; have h0 : 0 - D ρ = dotInt m (F.ray ρ) := hm ρ; omega
    · rintro ⟨m, hm⟩
      refine ⟨fun k => -m k, fun ρ => ?_⟩
      show 0 - D ρ = dotInt (fun k => -m k) (F.ray ρ)
      rw [dot_neg, hm]; unfold divMap; omega

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem part2c {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) :
    (∀ ω1 ω2, eulerIncl F c ω1 = eulerIncl F c ω2 → ω1 = ω2) ∧
    (∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F) ∧
    (∀ s, (∀ α, eulerProj F c s α = picZero F) ↔ ∃ ω, eulerIncl F c ω = s) ∧
    (∀ P : MultiIdx r → PicGroup F, ∃ s, eulerProj F c s = P) := by
  have hii : ∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F := by
    intro ω α
    exact ((part2a F).2 _).2 ⟨fun k => regToLog F c ω k α, rfl⟩
  refine ⟨fun ω1 ω2 h => ?_, hii, fun s => ⟨fun h => ?_, fun ⟨ω, hω⟩ α => hω ▸ hii ω α⟩, fun P => ?_⟩
  · funext j β
    have e := congrArg (fun s : EulerMiddle F c => s.1 (F.coneRays c j) (incAt j β)) h
    have e1 := pair_reg F c ω1 j (incAt j β)
    have e2 := pair_reg F c ω2 j (incAt j β)
    have := e1.symm.trans (e.trans e2)
    unfold mulZ at this
    rw [if_neg (inc_ne j β), if_neg (inc_ne j β), dec_inc] at this
    exact this
  · have hm : ∀ α, ∃ m, (fun ρ => s.1 ρ α) = divMap F m := fun α => ((part2a F).2 _).1 (h α)
    let η : LogForms r := fun k α => Classical.choose (hm α) k
    have hη : ∀ ρ α, pairLog η (F.ray ρ) α = s.1 ρ α := by
      intro ρ α
      have := congrFun (Classical.choose_spec (hm α)) ρ
      exact this.symm
    have hres : ∀ i, (resMap F c η i).1 = fun _ => 0 := by
      intro i; funext α
      show modZ i (pairLog η (F.ray (F.coneRays c i))) α = 0
      unfold modZ
      by_cases hα : α i = 0
      · rw [if_pos hα, hη]; exact s.2 i α hα
      · rw [if_neg hα]
    obtain ⟨ω, hω⟩ := ((part1 F c).2.2.1 η).1 hres
    refine ⟨ω, Subtype.ext (funext fun ρ => funext fun α => ?_)⟩
    show pairLog (regToLog F c ω) (F.ray ρ) α = s.1 ρ α
    rw [hω, hη]
  · let D : MultiIdx r → Fin F.numRays → Int := fun α => Classical.choose (Quot.exists_rep (P α))
    have hD : ∀ α, picProj F (D α) = P α := fun α => Classical.choose_spec (Quot.exists_rep (P α))
    let m : MultiIdx r → Fin r → Int :=
      fun α k => sumFin (fun i => F.dualBasis c i k * D α (F.coneRays c i))
    have hmc : ∀ α j, dotInt (m α) (F.ray (F.coneRays c j)) = D α (F.coneRays c j) :=
      fun α j => sum_D F c j (fun i => D α (F.coneRays c i))
    refine ⟨⟨fun ρ α => D α ρ - dotInt (m α) (F.ray ρ), fun i α _ => by
      show D α (F.coneRays c i) - dotInt (m α) (F.ray (F.coneRays c i)) = 0
      rw [hmc]; omega⟩, funext fun α => ?_⟩
    rw [← hD α]
    show picProj F (fun ρ => D α ρ - dotInt (m α) (F.ray ρ)) = picProj F (D α)
    rw [pic_eq]
    exact ⟨m α, fun ρ => by show D α ρ - (D α ρ - dotInt (m α) (F.ray ρ)) = dotInt (m α) (F.ray ρ); omega⟩

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem dot_smul_right {r : Nat} (m u : Fin r → Int) (t : Int) :
    dotInt m (fun k => t * u k) = t * dotInt m u := by
  unfold dotInt; rw [← sf_mul]; exact sf_congr (fun k => by rw [Int.mul_left_comm])

theorem dot_zero_right {r : Nat} (m : Fin r → Int) : dotInt m (fun _ => 0) = 0 := by
  unfold dotInt; rw [sf_congr (fun k => Int.mul_zero (m k)), sf_zero]

theorem dot_zero_left {r : Nat} (u : Fin r → Int) : dotInt (fun _ => 0) u = 0 := by
  unfold dotInt; rw [sf_congr (fun k => Int.zero_mul (u k)), sf_zero]

def unitV {r : Nat} (l : Fin r) : Fin r → Int := fun k => if k = l then 1 else 0

theorem mul_ite1 (a : Int) (p : Prop) [Decidable p] : a * (if p then 1 else 0) = if p then a else 0 := by
  by_cases h : p
  · rw [if_pos h, Int.mul_one, if_pos h]
  · rw [if_neg h, Int.mul_zero, if_neg h]

theorem ite1_mul (a : Int) (p : Prop) [Decidable p] : (if p then 1 else 0) * a = if p then a else 0 := by
  by_cases h : p
  · rw [if_pos h, Int.one_mul, if_pos h]
  · rw [if_neg h, Int.zero_mul, if_neg h]

theorem dot_unit {r : Nat} (m : Fin r → Int) (l : Fin r) : dotInt m (unitV l) = m l := by
  unfold dotInt unitV
  rw [sf_congr (fun k => mul_ite1 (m k) (k = l))]
  exact sf_delta m l

theorem zero_of_dots {r : Nat} (m : Fin r → Int) (h : ∀ v, dotInt m v = 0) : m = fun _ => 0 := by
  funext l; rw [← dot_unit m l]; exact h _

theorem zero_of_dots' {r : Nat} (v : Fin r → Int) (h : ∀ m : Fin r → Int, dotInt m v = 0) : v = fun _ => 0 := by
  funext l
  have := h (unitV l)
  unfold dotInt unitV at this
  rw [sf_congr (fun k => ite1_mul (v k) (k = l)), sf_delta v l] at this
  exact this

theorem part3a {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j1 j2 : Int) (m : Fin r → Int)
    (hj : j1 ≤ j2) (h : klyachkoCotang F ρ j2 m) : klyachkoCotang F ρ j1 m := by
  unfold klyachkoCotang at h ⊢
  by_cases a1 : j1 ≤ -1
  · rw [if_pos a1]; trivial
  rw [if_neg a1]
  rw [if_neg (by omega)] at h
  by_cases a2 : j1 = 0
  · rw [if_pos a2]
    by_cases b : j2 = 0
    · rw [if_pos b] at h; exact h
    · rw [if_neg b] at h; rw [h]; exact dot_zero_left _
  · rw [if_neg a2]; rw [if_neg (by omega)] at h; exact h

theorem part3c {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F ρ j m ↔ ∀ v, klyachkoTang F ρ (1 - j) v → dotInt m v = 0 := by
  unfold klyachkoCotang klyachkoTang
  by_cases a1 : j ≤ -1
  · rw [if_pos a1]
    refine ⟨fun _ v hv => ?_, fun _ => trivial⟩
    rw [if_neg (show ¬ (1 - j ≤ 0) by omega), if_neg (show ¬ (1 - j = 1) by omega)] at hv
    rw [hv]; exact dot_zero_right m
  rw [if_neg a1]
  by_cases a2 : j = 0
  · rw [if_pos a2]
    constructor
    · intro h v hv
      rw [if_neg (show ¬ (1 - j ≤ 0) by omega), if_pos (show 1 - j = 1 by omega)] at hv
      obtain ⟨t, rfl⟩ := hv
      rw [dot_smul_right, h, Int.mul_zero]
    · intro h
      have := h (fun k => 1 * F.ray ρ k) (by
        rw [if_neg (show ¬ (1 - j ≤ 0) by omega), if_pos (show 1 - j = 1 by omega)]; exact ⟨1, rfl⟩)
      rw [dot_smul_right, Int.one_mul] at this; exact this
  · rw [if_neg a2]
    exact ⟨fun h v _ => by rw [h]; exact dot_zero_left v,
      fun h => zero_of_dots m (fun v => h v (by rw [if_pos (show 1 - j ≤ 0 by omega)]; trivial))⟩

theorem part3e {r : Nat} (F : SmoothFan r) (m v : Fin r → Int) (h : klyachkoGlobalCotang F m v) :
    v = fun _ => 0 := by
  by_cases hex : ∃ ρ, -dotInt m (F.ray ρ) ≥ 1
  · obtain ⟨ρ, hρ⟩ := hex
    have := h ρ
    unfold klyachkoCotang at this
    rw [if_neg (by omega), if_neg (by omega)] at this
    exact this
  · have hall : ∀ ρ, dotInt (fun k => -m k) (F.ray ρ) ≤ 0 := by
      intro ρ; rw [dot_neg]; exact Int.not_lt.mp (fun hh => hex ⟨ρ, by omega⟩)
    have hm := F.complete _ hall
    have hm' : m = fun _ => 0 := by
      funext k; have : -m k = 0 := congrFun hm k; omega
    subst hm'
    have hv : ∀ ρ, dotInt v (F.ray ρ) = 0 := by
      intro ρ
      have := h ρ
      unfold klyachkoCotang at this
      rw [dot_zero_left] at this
      simp only [Int.neg_zero] at this
      rw [if_pos trivial] at this
      exact this
    have h1 := F.complete v (fun ρ => by rw [hv]; exact Int.le_refl 0)
    exact h1

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013
namespace D208

theorem part3b {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (i : Fin r) (j : Int) (m : Fin r → Int) :
    klyachkoCotang F (F.coneRays c i) j m ↔
      (∀ i' : Fin r,
        (j ≥ 1 → dotInt m (F.ray (F.coneRays c i')) = 0) ∧
        (j = 0 → i' = i → dotInt m (F.ray (F.coneRays c i')) = 0)) := by
  unfold klyachkoCotang
  by_cases a1 : j ≤ -1
  · rw [if_pos a1]; exact ⟨fun _ i' => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun _ => trivial⟩
  rw [if_neg a1]
  by_cases a2 : j = 0
  · rw [if_pos a2]
    exact ⟨fun h i' => ⟨fun h1 => absurd h1 (by omega), fun _ hi => hi ▸ h⟩, fun h => (h i).2 a2 rfl⟩
  · rw [if_neg a2]
    constructor
    · intro h i'; rw [h]; exact ⟨fun _ => dot_zero_left _, fun h0 => absurd h0 a2⟩
    · intro h
      funext k
      rw [← sum_Ddual F c k m]
      show sumFin (fun i' => F.dualBasis c i' k * dotInt m (F.ray (F.coneRays c i'))) = 0
      rw [sf_congr (fun i' => by rw [(h i').1 (by omega), Int.mul_zero]), sf_zero]

theorem part3f {r : Nat} (W : WeylFan r) (w : Fin W.weylOrder) (ρ : Fin W.fan.numRays) (j : Int)
    (m : Fin r → Int) :
    klyachkoCotang W.fan (W.actRay w ρ) j (W.actM w m) ↔ klyachkoCotang W.fan ρ j m := by
  unfold klyachkoCotang
  by_cases a1 : j ≤ -1
  · rw [if_pos a1, if_pos a1]
  rw [if_neg a1, if_neg a1]
  by_cases a2 : j = 0
  · rw [if_pos a2, if_pos a2, ← W.ray_equiv, W.pairing_inv]
  · rw [if_neg a2, if_neg a2]
    constructor
    · intro h; exact W.actM_inj w m _ (h.trans (W.actM_zero w).symm)
    · intro h; rw [h]; exact W.actM_zero w

theorem expand {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (v : Fin r → Int) (l : Fin r) :
    sumFin (fun i' => dotInt (F.dualBasis c i') v * F.ray (F.coneRays c i') l) = v l := by
  unfold dotInt
  have e1 : sumFin (fun i' => sumFin (fun k => F.dualBasis c i' k * v k) * F.ray (F.coneRays c i') l) =
      sumFin (fun i' => sumFin (fun k => v k * (F.dualBasis c i' k * F.ray (F.coneRays c i') l))) :=
    sf_congr (fun i' => by rw [sf_mul_right]; exact sf_congr (fun k => by
      rw [Int.mul_comm (F.dualBasis c i' k) (v k), Int.mul_assoc]))
  rw [e1, sf_comm]
  rw [sf_congr (fun k => by rw [sf_mul, F.unimodular_dual c k l, mul_ite1])]
  exact sf_delta v l |> fun h => by
    have : sumFin (fun k => if k = l then v k else 0) = v l := sf_delta v l
    exact this

theorem part3d {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (v : Fin r → Int) :
    klyachkoTang F ρ j v ↔ ∀ m, klyachkoCotang F ρ (1 - j) m → dotInt m v = 0 := by
  unfold klyachkoTang
  by_cases a1 : j ≤ 0
  · rw [if_pos a1]
    refine ⟨fun _ m hm => ?_, fun _ => trivial⟩
    unfold klyachkoCotang at hm
    rw [if_neg (show ¬ (1 - j ≤ -1) by omega), if_neg (show ¬ (1 - j = 0) by omega)] at hm
    rw [hm]; exact dot_zero_left v
  rw [if_neg a1]
  by_cases a2 : j = 1
  · rw [if_pos a2]
    constructor
    · rintro ⟨t, rfl⟩ m hm
      unfold klyachkoCotang at hm
      rw [if_neg (show ¬ (1 - j ≤ -1) by omega), if_pos (show 1 - j = 0 by omega)] at hm
      rw [dot_smul_right, hm, Int.mul_zero]
    · intro h
      obtain ⟨c, i, hci⟩ := F.ray_in_cone ρ
      refine ⟨dotInt (F.dualBasis c i) v, funext fun l => ?_⟩
      have hz : ∀ i', i' ≠ i → dotInt (F.dualBasis c i') v = 0 := by
        intro i' hi'
        apply h
        unfold klyachkoCotang
        rw [if_neg (show ¬ (1 - j ≤ -1) by omega), if_pos (show 1 - j = 0 by omega), ← hci, F.unimodular,
          if_neg hi']
      rw [← expand F c v l, ← hci]
      rw [sf_congr (fun i' => (by
        by_cases hi : i' = i
        · rw [if_pos hi]; subst hi; rfl
        · rw [if_neg hi, hz i' hi, Int.zero_mul] : dotInt (F.dualBasis c i') v * F.ray (F.coneRays c i') l =
          if i' = i then dotInt (F.dualBasis c i) v * F.ray (F.coneRays c i) l else 0))]
      have := sf_delta (fun _ : Fin r => dotInt (F.dualBasis c i) v * F.ray (F.coneRays c i) l) i
      exact this
  · rw [if_neg a2]
    refine ⟨fun h m _ => by rw [h]; exact dot_zero_right m, fun h => zero_of_dots' v (fun m => h m ?_)⟩
    unfold klyachkoCotang
    rw [if_pos (show 1 - j ≤ -1 by omega)]; trivial

end D208
end OMA.S_mo_115013

namespace OMA.S_mo_115013.D216
open OMA.S_mo_115013 OMA.S_mo_115013.D208

theorem sf_invol {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) (f : Fin n → Int) :
    sumFin (fun i => f (σ i)) = sumFin f := by
  have e1 : sumFin (fun i => f (σ i)) =
      sumFin (fun i => sumFin (fun j => if j = σ i then f j else 0)) :=
    sf_congr (fun i => (sf_delta f (σ i)).symm)
  rw [e1, sf_comm]
  apply sf_congr
  intro j
  have e2 : ∀ i, (if j = σ i then f j else 0) = (if i = σ j then (fun _ => f j) i else 0) := by
    intro i
    by_cases h : j = σ i
    · have h' : i = σ j := by rw [h, hσ]
      rw [if_pos h, if_pos h']
    · have h' : ¬ i = σ j := fun h' => h (by rw [h', hσ])
      rw [if_neg h, if_neg h']
  rw [sf_congr e2]
  exact sf_delta (fun _ => f j) (σ j)

theorem sf_const_neg_one : ∀ (n : Nat), sumFin (fun _ : Fin n => (-1 : Int)) = -(n : Int)
  | 0 => rfl
  | n + 1 => by
    show sumFin (fun _ : Fin n => (-1 : Int)) + (-1) = _
    rw [sf_const_neg_one n]
    omega

theorem sf_neg {n : Nat} (g : Fin n → Int) : sumFin (fun i => -g i) = -sumFin g := by
  have := sf_mul (-1) g
  rw [Int.neg_one_mul] at this
  rw [sf_congr (fun i => (Int.neg_one_mul (g i)).symm), this]

theorem part2d {r : Nat} (F : SmoothFan r) : IsCentrallySymmetric F → ∀ D, LinEquiv F (canonicalDiv F) D →
    totalDivDeg F D = -(F.numRays : Int) := by
  intro ⟨opp, hinv, hneg⟩ D ⟨m, hm⟩
  have hD : ∀ ρ, D ρ = -1 + dotInt m (F.ray ρ) := by
    intro ρ
    have := hm ρ
    unfold divMap canonicalDiv at this
    omega
  have hS : sumFin (fun ρ => dotInt m (F.ray ρ)) = 0 := by
    have h1 : sumFin (fun ρ => dotInt m (F.ray (opp ρ))) = sumFin (fun ρ => dotInt m (F.ray ρ)) :=
      sf_invol opp hinv (fun ρ => dotInt m (F.ray ρ))
    have h2 : ∀ ρ, dotInt m (F.ray (opp ρ)) = -dotInt m (F.ray ρ) := by
      intro ρ
      unfold dotInt
      rw [← sf_neg]
      apply sf_congr
      intro k
      rw [hneg ρ k, Int.mul_neg]
    rw [sf_congr h2, sf_neg] at h1
    omega
  unfold totalDivDeg
  rw [sf_congr hD, sf_add, sf_const_neg_one, hS]
  omega

theorem a1_sym : IsCentrallySymmetric weylFanA1.fan := by
  refine ⟨fun ρ => ⟨1 - ρ.1, by show 1 - ρ.1 < 2; have : ρ.1 < 2 := ρ.2; omega⟩, ?_, ?_⟩
  · intro ρ
    apply Fin.ext
    show 1 - (1 - ρ.1) = ρ.1
    have : ρ.1 < 2 := ρ.2
    omega
  · decide

theorem a1_deg : totalDivDeg weylFanA1.fan (canonicalDiv weylFanA1.fan) = -2 := by decide

theorem a1_div0 (m : Fin 1 → Int) : divMap weylFanA1.fan m ⟨0, by decide⟩ = m ⟨0, by decide⟩ := by
  show 0 + m ⟨0, _⟩ * 1 = _
  omega

theorem a1_div1 (m : Fin 1 → Int) : divMap weylFanA1.fan m ⟨1, by decide⟩ = -m ⟨0, by decide⟩ := by
  show 0 + m ⟨0, _⟩ * (-1) = _
  omega

def a1degF (D : Fin weylFanA1.fan.numRays → Int) : Int := D ⟨0, by decide⟩ + D ⟨1, by decide⟩

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) : ∀ ρ, P ρ := by
  intro ρ
  rcases ρ with ⟨_ | _ | n, hρ⟩
  · exact h0
  · exact h1
  · omega

def a1deg : PicGroup weylFanA1.fan → Int :=
  Quot.lift a1degF (by
    intro D1 D2 ⟨m, hm⟩
    have h0 := hm ⟨0, by decide⟩
    have h1 := hm ⟨1, by decide⟩
    rw [a1_div0] at h0
    rw [a1_div1] at h1
    unfold a1degF
    omega)

def a1inv (d : Int) : PicGroup weylFanA1.fan :=
  picProj weylFanA1.fan (fun ρ => if ρ.1 = 0 then d else 0)

theorem a1_iso : ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
    (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d) := by
  refine ⟨a1deg, a1inv, ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | _ D =>
      apply Quot.sound
      refine ⟨fun _ => -D ⟨1, by decide⟩, ?_⟩
      intro ρ
      rcases ρ with ⟨_ | _ | n, hρ⟩
      · show D ⟨0, _⟩ - (if (0 : Nat) = 0 then a1degF D else 0) = 0 + (-D ⟨1, _⟩) * 1
        rw [if_pos rfl]
        unfold a1degF
        omega
      · show D ⟨1, _⟩ - (if (1 : Nat) = 0 then a1degF D else 0) = 0 + (-D ⟨1, _⟩) * (-1)
        rw [if_neg (by decide)]
        omega
      · have h' : n + 1 + 1 < 2 := hρ
        omega
  · intro d
    show (if (0 : Nat) = 0 then d else 0) + (if (1 : Nat) = 0 then d else 0) = d
    rw [if_pos rfl, if_neg (by decide)]
    omega

def fanA2 : SmoothFan 2 where
  numRays := 6
  ray := rayA2
  numCones := 6
  hasCone := by decide
  coneRays := coneRaysA2
  dualBasis := dualBasisA2
  unimodular := by decide
  unimodular_dual := by decide
  coneRays_inj := by decide
  ray_in_cone := fun ρ => ⟨ρ, ⟨0, by decide⟩, rfl⟩
  complete := by
    intro m hm
    have h0 := hm ⟨0, by decide⟩
    have h1 := hm ⟨1, by decide⟩
    have h3 := hm ⟨3, by decide⟩
    have h4 := hm ⟨4, by decide⟩
    have e0 : dotInt m (rayA2 ⟨0, by decide⟩) = 0 + m ⟨0, by decide⟩ * 1 + m ⟨1, by decide⟩ * 0 := rfl
    have e1 : dotInt m (rayA2 ⟨1, by decide⟩) = 0 + m ⟨0, by decide⟩ * 0 + m ⟨1, by decide⟩ * 1 := rfl
    have e3 : dotInt m (rayA2 ⟨3, by decide⟩) = 0 + m ⟨0, by decide⟩ * (-1) + m ⟨1, by decide⟩ * 0 := rfl
    have e4 : dotInt m (rayA2 ⟨4, by decide⟩) = 0 + m ⟨0, by decide⟩ * 0 + m ⟨1, by decide⟩ * (-1) := rfl
    change dotInt m (rayA2 _) ≤ 0 at h0 h1 h3 h4
    rw [e0] at h0
    rw [e1] at h1
    rw [e3] at h3
    rw [e4] at h4
    funext k
    revert k
    apply fin2_cases
    · show m ⟨0, _⟩ = 0
      omega
    · show m ⟨1, _⟩ = 0
      omega

theorem a2_mzero : ∀ (w : Fin 6) (k : Fin 2), actMA2 w (fun _ => 0) k = 0 := by decide
theorem a2_rayeq : ∀ (w ρ : Fin 6) (k : Fin 2), actNA2 w (rayA2 ρ) k = rayA2 (actRayA2 w ρ) k := by decide
theorem a2_pair (w : Fin 6) (m u : Fin 2 → Int) : dotInt (actMA2 w m) (actNA2 w u) = dotInt m u := by
  rcases w with ⟨_|_|_|_|_|_|n, hw⟩ <;> simp [dotInt, sumFin, actMA2, actNA2] <;> grind

theorem a2_inj (w : Fin 6) (m1 m2 : Fin 2 → Int) (h : actMA2 w m1 = actMA2 w m2) : m1 = m2 := by
  have h0 := congrFun h ⟨0, by decide⟩
  have h1 := congrFun h ⟨1, by decide⟩
  funext k
  revert k
  apply fin2_cases <;>
  rcases w with ⟨_|_|_|_|_|_|n, hw⟩ <;> simp [actMA2] at h0 h1 ⊢ <;> omega

def weylFanA2 : WeylFan 2 where
  fan := fanA2
  weylOrder := 6
  actN := actNA2
  actM := actMA2
  actRay := actRayA2
  actM_zero := fun w => funext (a2_mzero w)
  actM_inj := a2_inj
  pairing_inv := a2_pair
  ray_equiv := fun w ρ => funext (a2_rayeq w ρ)

theorem a2_sym : IsCentrallySymmetric fanA2 := by
  refine ⟨fun ρ => ⟨(ρ.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · decide
  · decide

theorem a2_deg : totalDivDeg fanA2 (canonicalDiv fanA2) = -6 := by decide

def r0 : Fin fanA2.numRays := ⟨0, by decide⟩
def r1 : Fin fanA2.numRays := ⟨1, by decide⟩
def r2 : Fin fanA2.numRays := ⟨2, by decide⟩
def r3 : Fin fanA2.numRays := ⟨3, by decide⟩
def r4 : Fin fanA2.numRays := ⟨4, by decide⟩
def r5 : Fin fanA2.numRays := ⟨5, by decide⟩
def k0 : Fin 2 := ⟨0, by decide⟩
def k1 : Fin 2 := ⟨1, by decide⟩

theorem d0 (m : Fin 2 → Int) : divMap fanA2 m r0 = m k0 := by
  show 0 + m k0 * 1 + m k1 * 0 = _; omega
theorem d1 (m : Fin 2 → Int) : divMap fanA2 m r1 = m k1 := by
  show 0 + m k0 * 0 + m k1 * 1 = _; omega
theorem d2 (m : Fin 2 → Int) : divMap fanA2 m r2 = -m k0 + m k1 := by
  show 0 + m k0 * (-1) + m k1 * 1 = _; omega
theorem d3 (m : Fin 2 → Int) : divMap fanA2 m r3 = -m k0 := by
  show 0 + m k0 * (-1) + m k1 * 0 = _; omega
theorem d4 (m : Fin 2 → Int) : divMap fanA2 m r4 = -m k1 := by
  show 0 + m k0 * 0 + m k1 * (-1) = _; omega
theorem d5 (m : Fin 2 → Int) : divMap fanA2 m r5 = m k0 - m k1 := by
  show 0 + m k0 * 1 + m k1 * (-1) = _; omega

def nf (D : Fin fanA2.numRays → Int) : Fin 4 → Int := fun i =>
  if i.1 = 0 then D r2 + D r0 - D r1
  else if i.1 = 1 then D r3 + D r0
  else if i.1 = 2 then D r4 + D r1
  else D r5 - D r0 + D r1

def ofv (v : Fin 4 → Int) : Fin fanA2.numRays → Int := fun ρ =>
  if ρ.1 = 2 then v ⟨0, by decide⟩
  else if ρ.1 = 3 then v ⟨1, by decide⟩
  else if ρ.1 = 4 then v ⟨2, by decide⟩
  else if ρ.1 = 5 then v ⟨3, by decide⟩
  else 0

def toZ4 : PicGroup fanA2 → (Fin 4 → Int) :=
  Quot.lift nf (by
    intro D1 D2 ⟨m, hm⟩
    have h0 := hm r0
    have h1 := hm r1
    have h2 := hm r2
    have h3 := hm r3
    have h4 := hm r4
    have h5 := hm r5
    rw [d0] at h0
    rw [d1] at h1
    rw [d2] at h2
    rw [d3] at h3
    rw [d4] at h4
    rw [d5] at h5
    funext i
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · show D1 r2 + D1 r0 - D1 r1 = D2 r2 + D2 r0 - D2 r1
      omega
    · show D1 r3 + D1 r0 = D2 r3 + D2 r0
      omega
    · show D1 r4 + D1 r1 = D2 r4 + D2 r1
      omega
    · show D1 r5 - D1 r0 + D1 r1 = D2 r5 - D2 r0 + D2 r1
      omega
    · exact absurd hi (by omega))

def ofZ4 (v : Fin 4 → Int) : PicGroup fanA2 := picProj fanA2 (ofv v)

theorem a2_iso : ∃ (toZ : PicGroup fanA2 → (Fin 4 → Int)) (ofZ : (Fin 4 → Int) → PicGroup fanA2),
    (∀ p, ofZ (toZ p) = p) ∧ (∀ v, toZ (ofZ v) = v) := by
  refine ⟨toZ4, ofZ4, ?_, ?_⟩
  · intro p
    induction p using Quot.ind with
    | _ D =>
      apply Quot.sound
      refine ⟨fun k => if k.1 = 0 then D r0 else D r1, ?_⟩
      intro ρ
      rcases ρ with ⟨_ | _ | _ | _ | _ | _ | n, hρ⟩
      · show D r0 - 0 = divMap fanA2 _ r0
        rw [d0]; show D r0 - 0 = (if (0 : Nat) = 0 then D r0 else D r1); rw [if_pos rfl]; omega
      · show D r1 - 0 = divMap fanA2 _ r1
        rw [d1]; show D r1 - 0 = (if (1 : Nat) = 0 then D r0 else D r1); rw [if_neg (by decide)]; omega
      · show D r2 - (D r2 + D r0 - D r1) = divMap fanA2 _ r2
        rw [d2]
        show _ = -(if (0 : Nat) = 0 then D r0 else D r1) + (if (1 : Nat) = 0 then D r0 else D r1)
        rw [if_pos rfl, if_neg (by decide)]; omega
      · show D r3 - (D r3 + D r0) = divMap fanA2 _ r3
        rw [d3]
        show _ = -(if (0 : Nat) = 0 then D r0 else D r1)
        rw [if_pos rfl]; omega
      · show D r4 - (D r4 + D r1) = divMap fanA2 _ r4
        rw [d4]
        show _ = -(if (1 : Nat) = 0 then D r0 else D r1)
        rw [if_neg (by decide)]; omega
      · show D r5 - (D r5 - D r0 + D r1) = divMap fanA2 _ r5
        rw [d5]
        show _ = (if (0 : Nat) = 0 then D r0 else D r1) - (if (1 : Nat) = 0 then D r0 else D r1)
        rw [if_pos rfl, if_neg (by decide)]; omega
      · have h' : n + 1 + 1 + 1 + 1 + 1 + 1 < 6 := hρ
        omega
  · intro v
    funext i
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · show (v ⟨0, _⟩ + 0) - 0 = v ⟨0, _⟩
      omega
    · show v ⟨1, _⟩ + 0 = v ⟨1, _⟩
      omega
    · show v ⟨2, _⟩ + 0 = v ⟨2, _⟩
      omega
    · show v ⟨3, _⟩ - 0 + 0 = v ⟨3, _⟩
      omega
    · exact absurd hi (by omega)

theorem part4 : (IsCentrallySymmetric weylFanA1.fan ∧
      totalDivDeg weylFanA1.fan (canonicalDiv weylFanA1.fan) = -2 ∧
      ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
        (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d)) ∧
    (∃ W : WeylFan 2,
      ∃ (hr : W.fan.numRays = 6) (hc : W.fan.numCones = 6) (hw : W.weylOrder = 6),
        (∀ ρ : Fin 6, W.fan.ray ⟨ρ.1, hr.symm ▸ ρ.2⟩ = rayA2 ρ) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, (W.fan.coneRays ⟨c.1, hc.symm ▸ c.2⟩ i).1 = (coneRaysA2 c i).1) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, W.fan.dualBasis ⟨c.1, hc.symm ▸ c.2⟩ i = dualBasisA2 c i) ∧
        (∀ w : Fin 6, ∀ u, W.actN ⟨w.1, hw.symm ▸ w.2⟩ u = actNA2 w u) ∧
        (∀ w : Fin 6, ∀ m, W.actM ⟨w.1, hw.symm ▸ w.2⟩ m = actMA2 w m) ∧
        (∀ w ρ : Fin 6, (W.actRay ⟨w.1, hw.symm ▸ w.2⟩ ⟨ρ.1, hr.symm ▸ ρ.2⟩).1 = (actRayA2 w ρ).1) ∧
        IsCentrallySymmetric W.fan ∧
        totalDivDeg W.fan (canonicalDiv W.fan) = -6 ∧
        ∃ (toZ4 : PicGroup W.fan → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup W.fan),
          (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v)) :=
  ⟨⟨a1_sym, a1_deg, a1_iso⟩,
   ⟨weylFanA2, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, a2_sym, a2_deg, a2_iso⟩⟩

end OMA.S_mo_115013.D216

theorem OMA.solution : type_of% @OMA.S_mo_115013.main :=
  ⟨fun F c => OMA.S_mo_115013.D208.part1 F c,
   fun F => ⟨(OMA.S_mo_115013.D208.part2a F).1, (OMA.S_mo_115013.D208.part2a F).2,
     fun c => OMA.S_mo_115013.D208.part2c F c, OMA.S_mo_115013.D216.part2d F⟩,
   fun F => ⟨fun ρ j1 j2 m hj h => OMA.S_mo_115013.D208.part3a F ρ j1 j2 m hj h,
     fun c i j m => OMA.S_mo_115013.D208.part3b F c i j m,
     fun ρ j m => OMA.S_mo_115013.D208.part3c F ρ j m,
     fun ρ j v => OMA.S_mo_115013.D208.part3d F ρ j v,
     fun m v h => OMA.S_mo_115013.D208.part3e F m v h⟩,
   fun W w ρ j m => OMA.S_mo_115013.D208.part3f W w ρ j m,
   OMA.S_mo_115013.D216.part4.1, OMA.S_mo_115013.D216.part4.2⟩

