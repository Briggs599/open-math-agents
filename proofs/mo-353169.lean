import OMAStatements.S_mo_353169
import Mathlib

/-!
# Proof of mo-353169 (own work, lane D110)

Direct elementary proofs: `flipAt` is analysed by structural recursion (involution, length,
labels, child relation); `PGL₂` rigidity uses the 3×3 Vandermonde-type determinant of the
fixed-point equations; spheres are enumerated by induction on `flatMap`; every ring
endomorphism of `ℚ` is the identity (`eq_ratCast`); the substitution `t ↦ t + c tᵏ` is
checked coefficientwise in `ZMod p`.
-/

namespace OMA.S_mo_353169.Proof

open OMA.S_mo_353169

/-! ### Part 1: the flip automorphism -/

theorem flip_flip : ∀ (R : ℕ) (v : List ℕ), flipAt R (flipAt R v) = v
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (_ + 2) :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, 0 :: rest => by
    show 0 :: flipAt k (flipAt k rest) = 0 :: rest
    rw [flip_flip k rest]
  | _ + 1, (_ + 1) :: _ => rfl

theorem flip_length : ∀ (R : ℕ) (v : List ℕ), (flipAt R v).length = v.length
  | 0, [] => rfl
  | 0, 0 :: _ => rfl
  | 0, 1 :: _ => rfl
  | 0, (_ + 2) :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, 0 :: rest => by
    show (0 :: flipAt k rest).length = (0 :: rest).length
    simp only [List.length_cons, flip_length k rest]
  | _ + 1, (_ + 1) :: _ => rfl

theorem flip_mem : ∀ (R : ℕ) (v : List ℕ) (x : ℕ), x ∈ flipAt R v → x ∈ v ∨ x ≤ 1
  | 0, [], x, h => Or.inl h
  | 0, 0 :: rest, x, h => by
    have h' : x ∈ 1 :: rest := h
    rcases List.mem_cons.mp h' with e | e
    · right; omega
    · left; exact List.mem_cons_of_mem _ e
  | 0, 1 :: rest, x, h => by
    have h' : x ∈ 0 :: rest := h
    rcases List.mem_cons.mp h' with e | e
    · right; omega
    · left; exact List.mem_cons_of_mem _ e
  | 0, (_ + 2) :: _, x, h => Or.inl h
  | _ + 1, [], x, h => Or.inl h
  | k + 1, 0 :: rest, x, h => by
    have h' : x ∈ 0 :: flipAt k rest := h
    rcases List.mem_cons.mp h' with e | e
    · right; omega
    · rcases flip_mem k rest x e with e' | e'
      · left; exact List.mem_cons_of_mem _ e'
      · right; exact e'
  | _ + 1, (_ + 1) :: _, x, h => Or.inl h

theorem flip_short : ∀ (R : ℕ) (v : List ℕ), v.length ≤ R → flipAt R v = v
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => rfl
  | k + 1, 0 :: rest, h => by
    show 0 :: flipAt k rest = 0 :: rest
    rw [flip_short k rest (by simp at h; omega)]
  | _ + 1, (_ + 1) :: _, _ => rfl

theorem flip_nil : ∀ R : ℕ, flipAt R [] = []
  | 0 => rfl
  | _ + 1 => rfl

theorem flip_append : ∀ (R : ℕ) (u : List ℕ) (c : ℕ), ∃ c', flipAt R (u ++ [c]) = flipAt R u ++ [c']
  | 0, [], 0 => ⟨1, rfl⟩
  | 0, [], 1 => ⟨0, rfl⟩
  | 0, [], (c + 2) => ⟨c + 2, rfl⟩
  | 0, 0 :: rest, c => ⟨c, rfl⟩
  | 0, 1 :: rest, c => ⟨c, rfl⟩
  | 0, (_ + 2) :: rest, c => ⟨c, rfl⟩
  | k + 1, [], 0 => ⟨0, by
      show 0 :: flipAt k [] = flipAt (k + 1) [] ++ [0]
      simp [flip_nil]⟩
  | _ + 1, [], (c + 1) => ⟨c + 1, rfl⟩
  | k + 1, 0 :: rest, c => by
    obtain ⟨c', hc'⟩ := flip_append k rest c
    refine ⟨c', ?_⟩
    show 0 :: flipAt k (rest ++ [c]) = 0 :: flipAt k rest ++ [c']
    simp only [hc', List.cons_append]
  | _ + 1, (_ + 1) :: rest, c => ⟨c, rfl⟩

theorem flip_tree (q : ℕ) (hq : 2 ≤ q) : ∀ (R : ℕ), 1 ≤ R → ∀ v : List ℕ,
    IsTreeVertex q v → IsTreeVertex q (flipAt R v)
  | 0, h, _, _ => absurd h (by omega)
  | _ + 1, _, [], hv => hv
  | k + 1, _, 0 :: rest, hv => by
    show IsTreeVertex q (0 :: flipAt k rest)
    obtain ⟨h0, hr⟩ := hv
    refine ⟨h0, fun x hx => ?_⟩
    rcases flip_mem k rest x hx with e | e
    · exact hr x e
    · omega
  | _ + 1, _, (_ + 1) :: _, hv => hv

theorem child_flip (q : ℕ) (hq : 2 ≤ q) (R : ℕ) (hR : 1 ≤ R) (u v : List ℕ) (h : IsChild q u v) :
    IsChild q (flipAt R u) (flipAt R v) := by
  obtain ⟨hu, hv, c, rfl⟩ := h
  obtain ⟨c', hc'⟩ := flip_append R u c
  exact ⟨flip_tree q hq R hR u hu, flip_tree q hq R hR _ hv, c', hc'⟩

theorem adj_flip (q : ℕ) (hq : 2 ≤ q) (R : ℕ) (hR : 1 ≤ R) (u v : List ℕ) (h : IsAdj q u v) :
    IsAdj q (flipAt R u) (flipAt R v) := by
  rcases h with h | h
  · exact Or.inl (child_flip q hq R hR u v h)
  · exact Or.inr (child_flip q hq R hR v u h)

theorem flip_rep : ∀ (R : ℕ) (l : List ℕ),
    flipAt R (List.replicate R 0 ++ l) = List.replicate R 0 ++ flipAt 0 l
  | 0, l => rfl
  | k + 1, l => by
    show 0 :: flipAt k (List.replicate k 0 ++ l) = 0 :: (List.replicate k 0 ++ flipAt 0 l)
    rw [flip_rep k l]

theorem azb_false (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) : ∀ k : ℕ, allZeroBefore (k + 1) ξ = false
  | 0 => by simp [allZeroBefore, h]
  | k + 1 => by
    show (decide (ξ (k + 1) = 0) && allZeroBefore (k + 1) ξ) = false
    rw [azb_false ξ h k, Bool.and_false]

theorem azb_true (ξ : ℕ → ℕ) (h : ∀ i, ξ i = 0) : ∀ k : ℕ, allZeroBefore k ξ = true
  | 0 => rfl
  | k + 1 => by
    show (decide (ξ k = 0) && allZeroBefore k ξ) = true
    simp [azb_true ξ h k, h k]

theorem fixed_end (R : ℕ) (hR : 1 ≤ R) (ξ : ℕ → ℕ) (h : ξ 0 ≠ 0) : flipEnd R ξ = ξ := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  funext i
  simp [flipEnd, azb_false ξ h k]

theorem part1 : ∀ q R : Nat, 2 ≤ q → 1 ≤ R →
      (∀ v, flipAt R (flipAt R v) = v) ∧
      (∀ v, vertexType (flipAt R v) = vertexType v) ∧
      (∀ v, IsTreeVertex q v → IsTreeVertex q (flipAt R v)) ∧
      (∀ u v, IsAdj q u v ↔ IsAdj q (flipAt R u) (flipAt R v)) ∧
      (∀ v, v.length ≤ R → flipAt R v = v) ∧
      (IsTreeVertex q (List.replicate R 0 ++ [0]) ∧
       flipAt R (List.replicate R 0 ++ [0]) ≠ List.replicate R 0 ++ [0]) ∧
      (∃ ξ₁ ξ₂ ξ₃ ξ₄ : Nat → Nat,
        IsEnd q ξ₁ ∧ IsEnd q ξ₂ ∧ IsEnd q ξ₃ ∧ IsEnd q ξ₄ ∧
        ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₂ ≠ ξ₃ ∧
        flipEnd R ξ₁ = ξ₁ ∧ flipEnd R ξ₂ = ξ₂ ∧ flipEnd R ξ₃ = ξ₃ ∧
        flipEnd R ξ₄ ≠ ξ₄) := by
  intro q R hq hR
  refine ⟨flip_flip R, fun v => ?_, flip_tree q hq R hR, fun u v => ?_, flip_short R, ⟨?_, ?_⟩, ?_⟩
  · unfold vertexType
    rw [flip_length]
  · constructor
    · exact adj_flip q hq R hR u v
    · intro h
      have := adj_flip q hq R hR _ _ h
      rwa [flip_flip, flip_flip] at this
  · obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    show IsTreeVertex q (0 :: (List.replicate k 0 ++ [0]))
    refine ⟨by omega, fun x hx => ?_⟩
    rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl <;> omega
  · rw [flip_rep]
    intro h
    have h2 : flipAt 0 [0] = [0] := List.append_cancel_left h
    exact absurd h2 (by decide)
  · refine ⟨fun _ => 1, fun i => if i = 0 then 2 else 0, fun i => if i = 0 then 1 else 0,
      fun _ => 0,
      ⟨show 1 < q + 1 by omega, fun i _ => show 1 < q by omega⟩,
      ⟨show 2 < q + 1 by omega,
        fun i hi => show (if i = 0 then 2 else 0) < q by rw [if_neg (show i ≠ 0 by omega)]; omega⟩,
      ⟨show 1 < q + 1 by omega,
        fun i hi => show (if i = 0 then 1 else 0) < q by rw [if_neg (show i ≠ 0 by omega)]; omega⟩,
      ⟨show 0 < q + 1 by omega, fun i _ => show 0 < q by omega⟩, ?_, ?_, ?_,
      fixed_end R hR _ (by simp), fixed_end R hR _ (by simp), fixed_end R hR _ (by simp), ?_⟩
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h 1
      simp at this
    · intro h
      have := congrFun h 0
      simp at this
    · intro h
      have := congrFun h R
      simp [flipEnd, azb_true (fun _ => 0) (fun _ => rfl) R] at this

/-! ### Part 2: projective rigidity -/

theorem part2 : ∀ M : IntMat2, intMat2Det M ≠ 0 →
      ∀ P₁ P₂ P₃ : P1Pt,
        ¬ P1Eq P₁ P₂ → ¬ P1Eq P₁ P₃ → ¬ P1Eq P₂ P₃ →
        P1Eq (pgl2Act M P₁) P₁ → P1Eq (pgl2Act M P₂) P₂ → P1Eq (pgl2Act M P₃) P₃ →
        (M.2.1 = 0 ∧ M.2.2.1 = 0 ∧ M.1 = M.2.2.2 ∧ M.1 ≠ 0) ∧
        ∀ P : P1Pt, P1Eq (pgl2Act M P) P := by
  rintro ⟨a, b, c, d⟩ hdet ⟨X1, Y1⟩ ⟨X2, Y2⟩ ⟨X3, Y3⟩ h12 h13 h23 h1 h2 h3
  simp only [P1Eq, pgl2Act, intMat2Det] at *
  have n12 : X1 * Y2 - X2 * Y1 ≠ 0 := sub_ne_zero.mpr h12
  have n13 : X1 * Y3 - X3 * Y1 ≠ 0 := sub_ne_zero.mpr h13
  have n23 : X2 * Y3 - X3 * Y2 ≠ 0 := sub_ne_zero.mpr h23
  have hD : (X1 * Y2 - X2 * Y1) * (X1 * Y3 - X3 * Y1) * (X2 * Y3 - X3 * Y2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero n12 n13) n23
  have hc : (X1 * Y2 - X2 * Y1) * (X1 * Y3 - X3 * Y1) * (X2 * Y3 - X3 * Y2) * c = 0 := by
    linear_combination (-(X2*Y2*Y3^2 - X3*Y2^2*Y3)) * h1 + (-(-X1*Y1*Y3^2 + X3*Y1^2*Y3)) * h2 +
      (-(X1*Y1*Y2^2 - X2*Y1^2*Y2)) * h3
  have had : (X1 * Y2 - X2 * Y1) * (X1 * Y3 - X3 * Y1) * (X2 * Y3 - X3 * Y2) * (a - d) = 0 := by
    linear_combination (-X2^2*Y3^2 + X3^2*Y2^2) * h1 + (X1^2*Y3^2 - X3^2*Y1^2) * h2 +
      (-X1^2*Y2^2 + X2^2*Y1^2) * h3
  have hb : (X1 * Y2 - X2 * Y1) * (X1 * Y3 - X3 * Y1) * (X2 * Y3 - X3 * Y2) * b = 0 := by
    linear_combination (X2^2*X3*Y3 - X2*X3^2*Y2) * h1 + (-X1^2*X3*Y3 + X1*X3^2*Y1) * h2 +
      (X1^2*X2*Y2 - X1*X2^2*Y1) * h3
  have c0 : c = 0 := (mul_eq_zero.mp hc).resolve_left hD
  have b0 : b = 0 := (mul_eq_zero.mp hb).resolve_left hD
  have ad : a = d := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_left hD)
  subst c0 b0 ad
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, fun P => ?_⟩
  · intro ha
    apply hdet
    rw [ha]
    ring
  · ring

/-! ### Part 3: spheres -/

theorem tree_cons (q a : ℕ) (rest : List ℕ) :
    IsTreeVertex q (a :: rest) ↔ a < q + 1 ∧ ∀ x ∈ rest, x < q := Iff.rfl

theorem sphere_mem (q : ℕ) : ∀ (R : ℕ) (v : List ℕ),
    v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R
  | 0, v => by
    show v ∈ [[]] ↔ _
    constructor
    · intro h
      rw [List.mem_singleton] at h
      subst h
      exact ⟨trivial, rfl⟩
    · rintro ⟨_, h⟩
      obtain rfl := List.eq_nil_of_length_eq_zero h
      exact List.mem_singleton_self _
  | 1, v => by
    show v ∈ (List.range (q + 1)).map (fun a => [a]) ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [List.mem_range] at ha
      exact ⟨⟨ha, fun x hx => absurd hx List.not_mem_nil⟩, rfl⟩
    · rintro ⟨hv, hl⟩
      rcases v with _ | ⟨a, _ | ⟨b, l⟩⟩
      · simp at hl
      · obtain ⟨ha, _⟩ := hv
        exact ⟨a, List.mem_range.mpr ha, rfl⟩
      · simp at hl
  | R + 2, v => by
    show v ∈ (sphereVerts q (R + 1)).flatMap (fun u => (List.range q).map (fun c => u ++ [c])) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨u, hu, hv⟩
      rw [List.mem_map] at hv
      obtain ⟨c, hc, rfl⟩ := hv
      rw [List.mem_range] at hc
      obtain ⟨hut, hul⟩ := (sphere_mem q (R + 1) u).mp hu
      refine ⟨?_, by simp [hul]⟩
      rcases u with _ | ⟨a, rest⟩
      · simp at hul
      · obtain ⟨ha, hr⟩ := hut
        show a < q + 1 ∧ ∀ x ∈ rest ++ [c], x < q
        refine ⟨ha, fun x hx => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hr x hx
        · exact hc
    · rintro ⟨hvt, hvl⟩
      rcases List.eq_nil_or_concat v with h | ⟨u, c, h⟩
      · subst h
        simp at hvl
      · subst h
        rw [List.concat_eq_append] at hvt hvl ⊢
        rcases u with _ | ⟨a, rest⟩
        · simp at hvl
        · obtain ⟨ha, hr⟩ := hvt
          refine ⟨a :: rest, (sphere_mem q (R + 1) _).mpr
            ⟨⟨ha, fun x hx => hr x (List.mem_append_left _ hx)⟩, by simp at hvl ⊢; omega⟩, ?_⟩
          rw [List.mem_map]
          exact ⟨c, List.mem_range.mpr (hr c (List.mem_append_right _ (List.mem_singleton_self c))),
            rfl⟩

theorem flatMap_len (q : ℕ) : ∀ l : List (List ℕ),
    (l.flatMap (fun u => (List.range q).map (fun c => u ++ [c]))).length = q * l.length
  | [] => rfl
  | u :: l => by
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, flatMap_len q l,
      List.length_cons]
    ring

theorem sphere_len (q : ℕ) : ∀ R : ℕ, 1 ≤ R → (sphereVerts q R).length = (q + 1) * q ^ (R - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by
    show ((List.range (q + 1)).map (fun a => [a])).length = _
    simp
  | R + 2, _ => by
    show ((sphereVerts q (R + 1)).flatMap (fun u => (List.range q).map (fun c => u ++ [c]))).length = _
    rw [flatMap_len, sphere_len q (R + 1) (by omega)]
    show q * ((q + 1) * q ^ R) = (q + 1) * q ^ (R + 1)
    ring

theorem fact_ge (n : ℕ) (h : 1 ≤ n) : n ≤ natFact n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show m + 1 ≤ (m + 1) * natFact m
  have : 1 ≤ natFact m := by
    clear h
    induction m with
    | zero => exact le_refl 1
    | succ m ih => exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  nlinarith

theorem fact_gt : ∀ n : ℕ, 3 ≤ n → n < natFact n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, h => absurd h (by omega)
  | 3, _ => by decide
  | n + 4, _ => by
    have ih := fact_gt (n + 3) (by omega)
    show n + 4 < (n + 3 + 1) * natFact (n + 3)
    nlinarith

theorem part3 :
    (∀ q R : Nat, ∀ v : List Nat,
      v ∈ sphereVerts q R ↔ IsTreeVertex q v ∧ v.length = R) ∧
    (∀ q R : Nat, 1 ≤ R → (sphereVerts q R).length = (q + 1) * q ^ (R - 1)) ∧
    (∀ p R : Nat, 2 ≤ p → 2 ≤ R → p ^ 3 < (natFact p) ^ (sphereVerts p R).length) ∧
    (∀ p : Nat, 5 ≤ p → p * (p * p - 1) < natFact (p + 1)) := by
  refine ⟨fun q R v => sphere_mem q R v, fun q R h => sphere_len q R h, fun p R hp hR => ?_,
    fun p hp => ?_⟩
  · rw [sphere_len p R (by omega)]
    have hpf : p ≤ natFact p := fact_ge p (by omega)
    have hlen : 4 ≤ (p + 1) * p ^ (R - 1) := by
      have : 1 ≤ p ^ (R - 1) := Nat.one_le_pow _ _ (by omega)
      have : p ≤ p ^ (R - 1) := by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (R - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    calc p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ p ^ ((p + 1) * p ^ (R - 1)) := Nat.pow_le_pow_right (by omega) hlen
      _ ≤ (natFact p) ^ ((p + 1) * p ^ (R - 1)) := Nat.pow_le_pow_left hpf _
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 5 := ⟨p - 5, by omega⟩
    rw [show (n + 5) * (n + 5) = (n + 4) * (n + 6) + 1 by ring, Nat.add_sub_cancel]
    have h := fact_gt (n + 4) (by omega)
    show (n + 5) * ((n + 4) * (n + 6)) < (n + 5 + 1) * ((n + 4 + 1) * natFact (n + 4))
    have h2 := Nat.mul_lt_mul_of_pos_left h (show 0 < (n + 5) * (n + 6) by positivity)
    nlinarith [h2]

/-! ### Part 4 -/

theorem part4a : ∀ σ : Rat → Rat,
      σ 0 = 0 → σ 1 = 1 →
      (∀ x y : Rat, σ (x + y) = σ x + σ y) →
      (∀ x y : Rat, σ (x * y) = σ x * σ y) →
      ∀ x : Rat, σ x = x := by
  intro σ h0 h1 hadd hmul x
  let f : ℚ →+* ℚ :=
    { toFun := σ, map_one' := h1, map_mul' := hmul, map_zero' := h0, map_add' := hadd }
  have := eq_ratCast f x
  exact this.trans (Rat.cast_id x)

theorem emod_iff (p : ℕ) (x y : ℤ) : x % (p : ℤ) = y % (p : ℤ) ↔ (x : ZMod p) = (y : ZMod p) :=
  (ZMod.intCast_eq_intCast_iff' x y p).symm

theorem foldl_sum (F : ℕ → ℤ) : ∀ m : ℕ,
    (List.range m).foldl (fun acc i => acc + F i) 0 = ∑ i ∈ Finset.range m, F i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_sum F m, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]

theorem mul_cast (p : ℕ) (f g : ℕ → ℤ) (n : ℕ) :
    ((seriesMul p f g n : ℤ) : ZMod p) = ∑ i ∈ Finset.range (n + 1), (f i : ZMod p) * (g (n - i) : ZMod p) := by
  unfold seriesMul
  rw [ZMod.intCast_mod, foldl_sum (fun i => f i * g (n - i))]
  simp only [Int.cast_sum, Int.cast_mul]

theorem subst_cast (p k : ℕ) (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    ((seriesSubst p k c f n : ℤ) : ZMod p) =
      if n = k then (f k : ZMod p) + (c : ZMod p) * (f 1 : ZMod p) else (f n : ZMod p) := by
  unfold seriesSubst
  rw [ZMod.intCast_mod]
  split_ifs <;> push_cast <;> rfl

theorem split_sum {M : Type} [AddCommMonoid M] (h : ℕ → M) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1 + 1), h i = (∑ i ∈ Finset.range j, h (i + 1)) + h 0 + h (j + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']

theorem small_sum {M : Type} [AddCommMonoid M] (h : ℕ → M) :
    ∑ i ∈ Finset.range (1 + 1), h i = h 0 + h 1 := by
  simp [Finset.sum_range_succ]

theorem part4b : ∀ p k : Nat, 2 ≤ p → 2 ≤ k →
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesAdd p f g))
          (seriesAdd p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f g : Nat → Int,
        SeriesEqMod p (k + 1)
          (seriesSubst p k 1 (seriesMul p f g))
          (seriesMul p (seriesSubst p k 1 f) (seriesSubst p k 1 g))) ∧
      (∀ f : Nat → Int,
        SeriesEqMod p (k + 1) (seriesSubst p k (-1) (seriesSubst p k 1 f)) f ∧
        SeriesEqMod p (k + 1) (seriesSubst p k 1 (seriesSubst p k (-1) f)) f) ∧
      (∀ f : Nat → Int, SeriesEqMod p k (seriesSubst p k 1 f) f) ∧
      ¬ SeriesEqMod p (k + 1) (seriesSubst p k 1 seriesT) seriesT := by
  intro p k hp hk
  have h1k : (1 : ℕ) ≠ k := by omega
  have hadd : ∀ (f g : ℕ → ℤ) (n : ℕ), ((seriesAdd p f g n : ℤ) : ZMod p) =
      (f n : ZMod p) + (g n : ZMod p) := by
    intro f g n
    unfold seriesAdd
    rw [ZMod.intCast_mod]
    simp only [Int.cast_add]
  refine ⟨fun f g n _ => ?_, fun f g n hn => ?_, fun f => ⟨fun n _ => ?_, fun n _ => ?_⟩,
    fun f n hn => ?_, ?_⟩
  · rw [emod_iff]
    simp only [subst_cast, hadd, Int.cast_one, one_mul]
    split_ifs <;> ring
  · rw [emod_iff]
    simp only [subst_cast, mul_cast, Int.cast_one, one_mul]
    by_cases hnk : n = k
    · subst hnk
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [split_sum _ j, split_sum _ j, small_sum]
      have hmid : ∀ i ∈ Finset.range j,
          (if i + 1 = j + 1 then (f (j + 1) : ZMod p) + (f 1 : ZMod p) else (f (i + 1) : ZMod p)) *
          (if j + 1 - (i + 1) = j + 1 then (g (j + 1) : ZMod p) + (g 1 : ZMod p)
            else (g (j + 1 - (i + 1)) : ZMod p)) =
          (f (i + 1) : ZMod p) * (g (j + 1 - (i + 1)) : ZMod p) := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_neg (show ¬ (i + 1 = j + 1) by omega),
          if_neg (show ¬ (j + 1 - (i + 1) = j + 1) by omega)]
      rw [Finset.sum_congr rfl hmid]
      simp only [Nat.sub_self, Nat.sub_zero, eq_self_iff_true, if_true,
        if_neg (show (0 : ℕ) ≠ j + 1 by omega)]
      ring
    · rw [if_neg hnk]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg (show ¬ (i = k) by omega), if_neg (show ¬ (n - i = k) by omega)]
  · rw [emod_iff]
    by_cases h : n = k
    · subst h
      simp only [subst_cast, eq_self_iff_true, if_true, h1k, if_false, Int.cast_neg, Int.cast_one]
      ring
    · simp only [subst_cast, h, if_false]
  · rw [emod_iff]
    by_cases h : n = k
    · subst h
      simp only [subst_cast, eq_self_iff_true, if_true, h1k, if_false, Int.cast_neg, Int.cast_one]
      ring
    · simp only [subst_cast, h, if_false]
  · rw [emod_iff]
    simp only [subst_cast, show n ≠ k by omega, if_false]
  · intro h
    have h' := h k (by omega)
    rw [emod_iff] at h'
    have h3 : ((seriesSubst p k 1 seriesT k : ℤ) : ZMod p) = 1 := by
      rw [subst_cast, if_pos rfl]
      simp [seriesT, Ne.symm h1k]
    have h4 : ((seriesT k : ℤ) : ZMod p) = 0 := by
      simp [seriesT, Ne.symm h1k]
    rw [h3, h4] at h'
    have h2 : ((1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_one]; exact h'
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 p).mp h2)
    omega

end OMA.S_mo_353169.Proof

theorem OMA.solution : type_of% @OMA.S_mo_353169.main :=
  ⟨OMA.S_mo_353169.Proof.part1, OMA.S_mo_353169.Proof.part2, OMA.S_mo_353169.Proof.part3.1,
    OMA.S_mo_353169.Proof.part3.2.1, OMA.S_mo_353169.Proof.part3.2.2.1,
    OMA.S_mo_353169.Proof.part3.2.2.2, OMA.S_mo_353169.Proof.part4a,
    OMA.S_mo_353169.Proof.part4b⟩
