import OMAStatements.S_mo_206807
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_mo_206807

theorem d219_dropF (N : ℕ) (x : W) :
    (List.replicate N false ++ true :: x).dropWhile (!·) = true :: x := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by rfl)]
    exact ih

theorem d219_strip_pad (N : ℕ) (x : W) : strip (List.replicate N false ++ true :: x) = x := by
  unfold strip
  rw [d219_dropF]
  rfl

theorem d219_fp_comp1 {f : Op} (g : W → W) (hf : FP f) (hg : FP (fun x _ => g x)) :
    FP (fun x y => f (g x) y) :=
  FP.seq hf hg FP.snd

theorem d219_rep_eq (a b : ℕ) :
    List.replicate a false = List.replicate b false ↔ a = b := by
  constructor
  · intro h
    have := congrArg List.length h
    simpa using this
  · intro h; rw [h]

def d219_allW : ℕ → Finset W
  | 0 => {[]}
  | m + 1 => ({[]} ∪ (d219_allW m).image (List.cons true)) ∪ (d219_allW m).image (List.cons false)

theorem d219_allW_card (m : ℕ) : (d219_allW m).card + 1 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => simp [d219_allW]
  | succ m ih =>
    have a1 := Finset.card_union_le ({[]} ∪ (d219_allW m).image (List.cons true))
      ((d219_allW m).image (List.cons false))
    have a2 := Finset.card_union_le ({[]} : Finset W) ((d219_allW m).image (List.cons true))
    have a3 : ((d219_allW m).image (List.cons true)).card ≤ (d219_allW m).card :=
      Finset.card_image_le
    have a4 : ((d219_allW m).image (List.cons false)).card ≤ (d219_allW m).card :=
      Finset.card_image_le
    have a5 : ({[]} : Finset W).card = 1 := Finset.card_singleton _
    show (({[]} ∪ (d219_allW m).image (List.cons true)) ∪
      (d219_allW m).image (List.cons false)).card + 1 ≤ 2 ^ (m + 1 + 1)
    rw [pow_succ]
    omega

theorem d219_allW_mem (m : ℕ) : ∀ x : W, x.length ≤ m → x ∈ d219_allW m := by
  induction m with
  | zero =>
    intro x hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [d219_allW]
  | succ m ih =>
    intro x hx
    unfold d219_allW
    cases x with
    | nil => simp
    | cons b x =>
      have hx' : x.length ≤ m := by simp at hx; omega
      cases b
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih x hx'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih x hx')))

end OMA.S_mo_206807

open OMA.S_mo_206807 in
theorem OMA.solution : type_of% @OMA.S_mo_206807.main := by
  refine ⟨?_, ?_⟩
  · -- part 1
    intro A hA ⟨yes, hyes⟩ ⟨no, hno⟩ hnc
    apply Classical.byContradiction
    intro hcon
    have hall : ∀ L, NP L → P L := by
      intro L hL
      apply Classical.byContradiction
      intro hP
      exact hcon ⟨L, hL, hP⟩
    apply hnc
    refine ⟨hA, ?_⟩
    intro L hL
    obtain ⟨f, hf, hLf⟩ := hall L hL
    refine ⟨fun x => if f x = [true] then yes else no, ?_, ?_⟩
    · exact FP.branch hf (FP.const [true]) (FP.const yes) (FP.const no)
    · intro x
      show L x ↔ A (if f x = [true] then yes else no)
      by_cases h : f x = [true]
      · rw [if_pos h]
        exact ⟨fun _ => hyes, fun _ => (hLf x).mpr h⟩
      · rw [if_neg h]
        exact ⟨fun hx => absurd ((hLf x).mp hx) h, fun hx => absurd hx hno⟩
  · -- part 2
    intro A hA
    obtain ⟨⟨vA, ⟨hvA, hverA⟩, d, hdA⟩, hredA⟩ := hA
    let N : W → ℕ := fun x => (x.length + 2) ^ (2 * d + 2)
    let pad : W → W := fun x => List.replicate (N x) false ++ true :: x
    have hstrip : ∀ x, strip (pad x) = x := fun x => d219_strip_pad _ x
    have hpadFP : FP (fun x _ => pad x) := by
      have h := FP.seq FP.append (FP.zeros (2 * d + 2)) (FP.seq FP.append (FP.const [true]) FP.fst)
      exact h
    have hpadlen : ∀ x, (pad x).length = N x + 1 + x.length := by
      intro x; simp [pad]; omega
    let B : Lang := fun s => s = pad (strip s) ∧ A (strip s)
    let vB : Op := fun s w =>
      if s = pad (strip s) then
        (if List.replicate ((w.length + 2) ^ 1) false =
            List.replicate (((strip s).length + 2) ^ d) false ++ [false, false, false]
          then vA (strip s) (strip w) else [false])
      else [false]
    have hvB : FP vB := by
      have k1 := FP.seq hpadFP FP.skip FP.fst
      have k2 := FP.seq (FP.zeros 1) FP.snd FP.fst
      have k3 := FP.seq FP.append (FP.seq (FP.zeros d) FP.skip FP.fst)
        (FP.const [false, false, false])
      have k4 := FP.seq hvA FP.skip (FP.seq FP.skip FP.snd FP.fst)
      have k5 := FP.branch k2 k3 k4 (FP.const [false])
      have k6 := FP.branch FP.fst k1 k5 (FP.const [false])
      exact k6
    have hacc : ∀ s w, vB s w = [true] →
        s = pad (strip s) ∧ w.length = ((strip s).length + 2) ^ d + 1 ∧
          vA (strip s) (strip w) = [true] := by
      intro s w h
      simp only [vB] at h
      by_cases h1 : s = pad (strip s)
      · rw [if_pos h1] at h
        by_cases h2 : List.replicate ((w.length + 2) ^ 1) false =
            List.replicate (((strip s).length + 2) ^ d) false ++ [false, false, false]
        · rw [if_pos h2] at h
          refine ⟨h1, ?_, h⟩
          rw [show [false, false, false] = List.replicate 3 false from rfl, ← List.replicate_add,
            d219_rep_eq, pow_one] at h2
          omega
        · rw [if_neg h2] at h; simp at h
      · rw [if_neg h1] at h; simp at h
    have hsqrt : ∀ x, (x.length + 2) ^ d + 1 ≤ (pad x).length.sqrt := by
      intro x
      rw [Nat.le_sqrt, hpadlen]
      have h1 : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
      have h2 : N x = ((x.length + 2) ^ d * (x.length + 2)) * ((x.length + 2) ^ d * (x.length + 2)) := by
        show (x.length + 2) ^ (2 * d + 2) = _
        rw [show 2 * d + 2 = (d + 1) + (d + 1) by omega, pow_add, pow_succ]
      rw [h2]
      have h5 : (x.length + 2) ^ d * 2 ≤ (x.length + 2) ^ d * (x.length + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : (x.length + 2) ^ d + 1 ≤ (x.length + 2) ^ d * (x.length + 2) := by omega
      exact le_trans (Nat.mul_le_mul h3 h3) ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ _))
    have hverB : ∀ s, B s ↔ ∃ w, vB s w = [true] := by
      intro s
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, hw⟩ := (hverA (strip s)).mp h2
        have hwl := hdA _ _ hw
        refine ⟨List.replicate (((strip s).length + 2) ^ d - w.length) false ++ true :: w, ?_⟩
        simp only [vB]
        rw [if_pos h1, if_pos, d219_strip_pad]
        · exact hw
        · rw [show [false, false, false] = List.replicate 3 false from rfl, ← List.replicate_add,
            d219_rep_eq]
          simp only [List.length_append, List.length_replicate, List.length_cons, pow_one]
          omega
      · rintro ⟨w, hw⟩
        obtain ⟨h1, _, h3⟩ := hacc s w hw
        exact ⟨h1, (hverA (strip s)).mpr ⟨strip w, h3⟩⟩
    have hNPB : NP B := by
      refine ⟨vB, ⟨hvB, hverB⟩, 1, ?_⟩
      intro s w hw
      obtain ⟨h1, h2, _⟩ := hacc s w hw
      have h3 := hsqrt (strip s)
      rw [← h1] at h3
      have h4 := Nat.sqrt_le_self s.length
      rw [pow_one]
      omega
    have hRedAB : Red A B := by
      refine ⟨pad, hpadFP, ?_⟩
      intro x
      constructor
      · intro hx
        exact ⟨by rw [hstrip], by rw [hstrip]; exact hx⟩
      · rintro ⟨_, h2⟩
        rw [hstrip] at h2; exact h2
    refine ⟨B, ⟨hNPB, ?_⟩, hRedAB, ?_, ⟨vB, ⟨hvB, hverB⟩, ?_⟩⟩
    · intro L hL
      obtain ⟨f, hf, hLf⟩ := hredA L hL
      have kf := FP.seq hpadFP hf FP.fst
      refine ⟨fun x => pad (f x), kf, ?_⟩
      intro x
      rw [hLf x]
      constructor
      · intro hx
        exact ⟨by rw [hstrip], by rw [hstrip]; exact hx⟩
      · rintro ⟨_, h2⟩
        rw [hstrip] at h2; exact h2
    · intro n S hS
      have hmap : ∀ s ∈ S, strip s ∈ d219_allW n.sqrt := by
        intro s hs
        obtain ⟨⟨h1, _⟩, h2⟩ := hS s hs
        apply d219_allW_mem
        rw [Nat.le_sqrt]
        have h3 : (pad (strip s)).length ≤ n := by rw [← h1]; exact h2
        rw [hpadlen] at h3
        have h4 : (strip s).length * (strip s).length ≤ N (strip s) := by
          simp only [N]
          calc (strip s).length * (strip s).length
              ≤ ((strip s).length + 2) * ((strip s).length + 2) :=
                Nat.mul_le_mul (by omega) (by omega)
            _ = ((strip s).length + 2) ^ 2 := (pow_two _).symm
            _ ≤ ((strip s).length + 2) ^ (2 * d + 2) :=
              Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h4 (by omega)
      have hinj : Set.InjOn strip (S : Set W) := by
        intro s1 hs1 s2 hs2 h
        have e1 := (hS s1 hs1).1.1
        have e2 := (hS s2 hs2).1.1
        rw [e1, e2, h]
      have := Finset.card_le_card_of_injOn strip (fun s hs => hmap s hs) hinj
      have := d219_allW_card n.sqrt
      omega
    · intro s w hw
      obtain ⟨h1, h2, _⟩ := hacc s w hw
      have h3 := hsqrt (strip s)
      rw [← h1] at h3
      omega
