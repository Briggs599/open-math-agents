import OMAStatements.S_mo_287146

namespace OMA.S_mo_287146

theorem d206_sumSq_nonneg : ∀ l : List Nat, 0 ≤ sumSq l
  | [] => by simp [sumSq]
  | m :: ms => by
    have h1 := d206_sumSq_nonneg ms
    have h2 : 0 ≤ (m : Int) * (m : Int) := Int.mul_nonneg (by omega) (by omega)
    show 0 ≤ (m : Int) * (m : Int) + sumSq ms
    omega

theorem d206_sumSq_zero : ∀ l : List Nat, sumSq l = 0 → ∀ m ∈ l, m = 0
  | [] => by intro _ m hm; cases hm
  | k :: ks => by
    intro h m hm
    have h1 := d206_sumSq_nonneg ks
    have h2 : 0 ≤ (k : Int) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
    have h' : (k : Int) * (k : Int) + sumSq ks = 0 := h
    have hk : (k : Int) * (k : Int) = 0 := by omega
    have hks : sumSq ks = 0 := by omega
    cases hm with
    | head => rcases Int.mul_eq_zero.mp hk with h3 | h3 <;> omega
    | tail _ hm' => exact d206_sumSq_zero ks hks m hm'

theorem d206_part1 (S : SurfaceDivisorRing) (C : CanonicalTypeSetup S) :
      IsNef S (deltaDiv S C) ∧
      S.intPair (deltaDiv S C) (deltaDiv S C) = 0 ∧
      S.intPair (deltaDiv S C) C.D = 0 ∧
      S.intPair (deltaDiv S C) C.D' = 0 := by
  have hΔ : ∀ x, S.intPair (deltaDiv S C) x =
      2 * (S.intPair C.K x + (S.intPair C.D x + S.intPair C.D' x)) := by
    intro x
    unfold deltaDiv
    rw [S.int_smul_left, S.int_add_left, S.int_add_left]
  have hK : S.intPair (deltaDiv S C) C.K = 0 := by
    rw [hΔ, S.int_symm C.D C.K, S.int_symm C.D' C.K, C.K_sq, C.K_D, C.K_D']
    rfl
  have hD : S.intPair (deltaDiv S C) C.D = 0 := by
    rw [hΔ, S.int_symm C.D' C.D, C.D_sq, C.K_D, C.D_D']
    rfl
  have hD' : S.intPair (deltaDiv S C) C.D' = 0 := by
    rw [hΔ, C.D'_sq, C.K_D', C.D_D']
    rfl
  refine ⟨?_, ?_, hD, hD'⟩
  · intro c
    rw [hΔ]
    have h1 := C.K_nef c
    have h2 := C.D_nef c
    have h3 := C.D'_nef c
    omega
  · rw [hΔ, S.int_symm C.K, S.int_symm C.D, S.int_symm C.D', hK, hD, hD']
    rfl

theorem d206_part2 (S : SurfaceDivisorRing) (Dmf : MovingFixedDecomp S) :
      S.intPair Dmf.M Dmf.M = 0 ∧
      S.intPair Dmf.Delta Dmf.Phi = 0 ∧
      S.intPair Dmf.M Dmf.Phi = 0 ∧
      S.intPair Dmf.Phi Dmf.Phi = 0 ∧
      (∀ m ∈ Dmf.mults, m = 0) ∧
      (∀ D : S.Div,
        S.intPair D Dmf.Delta = 0 →
        0 ≤ S.intPair D Dmf.M →
        0 ≤ S.intPair D Dmf.Phi →
        S.intPair D Dmf.M = 0) := by
  have e1 := Dmf.delta_eq Dmf.Delta
  have e2 : S.intPair Dmf.M Dmf.Delta = S.intPair Dmf.M Dmf.M + S.intPair Dmf.Phi Dmf.M := by
    rw [S.int_symm Dmf.M Dmf.Delta, Dmf.delta_eq]
  have e3 : S.intPair Dmf.Phi Dmf.Delta = S.intPair Dmf.Delta Dmf.Phi := S.int_symm _ _
  have e4 : S.intPair Dmf.Phi Dmf.M = S.intPair Dmf.M Dmf.Phi := S.int_symm _ _
  have e5 := Dmf.delta_eq Dmf.Phi
  have h0 := Dmf.delta_sq_zero
  have h1 := Dmf.delta_nef_Phi
  have h2 := Dmf.M_nef_Phi
  have h3 := Dmf.blowup_formula
  have h4 := Dmf.mtilde_sq_zero
  have h5 := d206_sumSq_nonneg Dmf.mults
  have hMM : S.intPair Dmf.M Dmf.M = 0 := by omega
  refine ⟨hMM, by omega, by omega, by omega, ?_, ?_⟩
  · exact d206_sumSq_zero Dmf.mults (by omega)
  · intro D hD hM hP
    have f1 : S.intPair D Dmf.Delta = S.intPair Dmf.Delta D := S.int_symm _ _
    have f2 := Dmf.delta_eq D
    have f3 : S.intPair D Dmf.M = S.intPair Dmf.M D := S.int_symm _ _
    have f4 : S.intPair D Dmf.Phi = S.intPair Dmf.Phi D := S.int_symm _ _
    omega

/-! finite sums -/

theorem d206_fs_succ {m : Nat} (f : Fin (m + 1) → Int) :
    finSum f = finSum (fun i : Fin m => f i.castSucc) + f (Fin.last m) := rfl

theorem d206_fs_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h
  rw [this]

theorem d206_fs_add : ∀ (n : Nat) (f g : Fin n → Int),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [d206_fs_succ, d206_fs_succ f, d206_fs_succ g,
      d206_fs_add m (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem d206_fs_sub : ∀ (n : Nat) (f g : Fin n → Int),
    finSum (fun i => f i - g i) = finSum f - finSum g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [d206_fs_succ, d206_fs_succ f, d206_fs_succ g,
      d206_fs_sub m (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem d206_fs_mul : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    finSum (fun i => c * f i) = c * finSum f
  | 0, c, _ => by show (0 : Int) = c * 0; rw [Int.mul_zero]
  | m + 1, c, f => by
    rw [d206_fs_succ, d206_fs_succ f, d206_fs_mul m c (fun i => f i.castSucc), Int.mul_add]

theorem d206_fs_zero : ∀ (n : Nat), finSum (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by
    rw [d206_fs_succ, d206_fs_zero m]
    rfl

theorem d206_fs_comm : ∀ (n m : Nat) (f : Fin n → Fin m → Int),
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, m, f => by
    show (0 : Int) = finSum (fun _ : Fin m => (0 : Int))
    rw [d206_fs_zero m]
  | n + 1, m, f => by
    rw [d206_fs_succ]
    have : (fun j => finSum (fun i => f i j)) =
        (fun j => finSum (fun i : Fin n => f i.castSucc j) + f (Fin.last n) j) := by
      funext j
      rfl
    rw [this, d206_fs_add m (fun j => finSum (fun i : Fin n => f i.castSucc j))
      (fun j => f (Fin.last n) j), d206_fs_comm n m (fun i j => f i.castSucc j)]

theorem d206_fs_nonneg : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ finSum f
  | 0, _, _ => by show (0 : Int) ≤ 0; omega
  | m + 1, f, h => by
    rw [d206_fs_succ]
    have h1 := d206_fs_nonneg m (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last m)
    omega

theorem d206_fs_eq_zero : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 0 ≤ f i) →
    finSum f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, f, h, hs, i => by
    rw [d206_fs_succ] at hs
    have h1 := d206_fs_nonneg m (fun i => f i.castSucc) (fun i => h _)
    have h2 := h (Fin.last m)
    have hl : f (Fin.last m) = 0 := by omega
    have hr : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
    by_cases hi : i.val < m
    · have hii : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hii]
      exact d206_fs_eq_zero m (fun i => f i.castSucc) (fun i => h _) hr ⟨i.val, hi⟩
    · have hii : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hii]
      exact hl

theorem d206_prod_pos : ∀ (n : Nat) (a : Fin n → Nat), (∀ i, 0 < a i) → 0 < finProd a
  | 0, _, _ => by show (0 : Int) < 1; omega
  | m + 1, a, h => by
    show 0 < finProd (fun i : Fin m => a i.castSucc) * (a (Fin.last m) : Int)
    have h1 := d206_prod_pos m (fun i => a i.castSucc) (fun i => h _)
    have h2 := h (Fin.last m)
    exact Int.mul_pos h1 (by omega)

theorem d206_prodExcept : ∀ (n : Nat) (a : Fin n → Nat) (i : Fin n),
    (a i : Int) * prodExcept a i = finProd a
  | 0, _, i => Fin.elim0 i
  | m + 1, a, i => by
    by_cases hi : i.val < m
    · have e : prodExcept a i =
          prodExcept (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩ * (a (Fin.last m) : Int) := by
        show (if hi : i.val < m then _ else _) = _
        rw [dif_pos hi]
      have ih := d206_prodExcept m (fun j => a j.castSucc) ⟨i.val, hi⟩
      have hii : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
      show _ = finProd (fun i : Fin m => a i.castSucc) * (a (Fin.last m) : Int)
      have hai : a i = a (⟨i.val, hi⟩ : Fin m).castSucc := congrArg a hii
      rw [e, ← ih, ← Int.mul_assoc, hai]
    · have e : prodExcept a i = finProd (fun j : Fin m => a j.castSucc) := by
        show (if hi : i.val < m then _ else _) = _
        rw [dif_neg hi]
      have hii : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      show _ = finProd (fun i : Fin m => a i.castSucc) * (a (Fin.last m) : Int)
      rw [e, Int.mul_comm, hii]

theorem d206_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem d206_part3 (n : Nat) (w : Fin n → Fin n → Int) (a : Fin n → Nat) (z : Fin n → Int)
    (hw : ∀ i j, w i j = w j i) (hw0 : ∀ i j, i ≠ j → 0 ≤ w i j) (ha : ∀ i, 0 < a i)
    (hf : ∀ i, finSum (fun j => w i j * (a j : Int)) = 0) :
      2 * finProd a * finProd a * fibSelf w z = -(fibEnergy w a z) ∧
      fibSelf w z ≤ 0 ∧
      (fibSelf w z = 0 → ∀ i j, i ≠ j → 0 < w i j →
        (a j : Int) * z i = (a i : Int) * z j) := by
  -- notation
  have hu : ∀ i, (a i : Int) * (prodExcept a i * z i) = finProd a * z i := by
    intro i
    rw [← Int.mul_assoc, d206_prodExcept]
  have hT : ∀ i j,
      w i j * (a i : Int) * (a j : Int) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) =
      ((a i : Int) * (prodExcept a i * z i) * (prodExcept a i * z i)) * (w i j * (a j : Int))
      + ((a j : Int) * (prodExcept a j * z j) * (prodExcept a j * z j)) * (w j i * (a i : Int))
      - (2 * finProd a * finProd a) * (w i j * z i * z j) := by
    intro i j
    have h1 := hu i
    have h2 := hu j
    have h3 := hw i j
    grind
  have hE : fibEnergy w a z = -(2 * finProd a * finProd a * fibSelf w z) := by
    unfold fibEnergy fibSelf
    rw [d206_fs_congr (fun i => d206_fs_congr (fun j => hT i j))]
    have hin : ∀ i, finSum (fun j =>
        ((a i : Int) * (prodExcept a i * z i) * (prodExcept a i * z i)) * (w i j * (a j : Int))
        + ((a j : Int) * (prodExcept a j * z j) * (prodExcept a j * z j)) * (w j i * (a i : Int))
        - (2 * finProd a * finProd a) * (w i j * z i * z j)) =
        finSum (fun j =>
          ((a j : Int) * (prodExcept a j * z j) * (prodExcept a j * z j)) * (w j i * (a i : Int)))
        - (2 * finProd a * finProd a) * finSum (fun j => w i j * z i * z j) := by
      intro i
      rw [d206_fs_sub, d206_fs_add, d206_fs_mul, d206_fs_mul, hf i, Int.mul_zero, Int.zero_add]
    rw [d206_fs_congr hin, d206_fs_sub, d206_fs_mul, d206_fs_comm]
    have hB : ∀ j, finSum (fun i =>
        ((a j : Int) * (prodExcept a j * z j) * (prodExcept a j * z j)) * (w j i * (a i : Int))) = 0 := by
      intro j
      rw [d206_fs_mul, hf j, Int.mul_zero]
    rw [d206_fs_congr hB, d206_fs_zero]
    omega
  have hP := d206_prod_pos n a ha
  have hPP : 0 < 2 * finProd a * finProd a := Int.mul_pos (Int.mul_pos (by omega) hP) hP
  have hTnn : ∀ i j, 0 ≤ w i j * (a i : Int) * (a j : Int) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) := by
    intro i j
    rw [Int.mul_assoc]
    by_cases hij : i = j
    · subst hij
      rw [Int.sub_self, Int.mul_zero, Int.mul_zero]
      exact Int.le_refl 0
    · have h1 := hw0 i j hij
      have h2 := ha i
      have h3 := ha j
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg h1 (by omega)) (by omega))
        (d206_sq_nonneg _)
  have hrow : ∀ i, 0 ≤ finSum (fun j => w i j * (a i : Int) * (a j : Int) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j)) :=
    fun i => d206_fs_nonneg n _ (hTnn i)
  have hEnn : 0 ≤ fibEnergy w a z := d206_fs_nonneg n _ hrow
  have hle : fibSelf w z ≤ 0 := by
    apply Classical.byContradiction
    intro hc
    have : 0 < 2 * finProd a * finProd a * fibSelf w z := Int.mul_pos hPP (by omega)
    omega
  refine ⟨by omega, hle, ?_⟩
  intro h0 i j hij hwij
  have hE0 : fibEnergy w a z = 0 := by rw [hE, h0, Int.mul_zero]; rfl
  have hr := d206_fs_eq_zero n _ hrow hE0 i
  have ht := d206_fs_eq_zero n _ (hTnn i) hr j
  rw [Int.mul_assoc] at ht
  have hc : 0 < w i j * (a i : Int) * (a j : Int) :=
    Int.mul_pos (Int.mul_pos hwij (by have := ha i; omega)) (by have := ha j; omega)
  rcases Int.mul_eq_zero.mp ht with h1 | h1
  · omega
  · have hd : prodExcept a i * z i = prodExcept a j * z j := by
      rcases Int.mul_eq_zero.mp h1 with h2 | h2 <;> omega
    have hPne : finProd a ≠ 0 := by omega
    apply Int.eq_of_mul_eq_mul_left hPne
    have e1 := hu i
    have e2 := hu j
    grind

theorem d206_all : type_of% @main :=
  ⟨d206_part1, d206_part2, fun n w a z hw hw0 ha hf => d206_part3 n w a z hw hw0 ha hf⟩

end OMA.S_mo_287146

theorem OMA.solution : type_of% @OMA.S_mo_287146.main := OMA.S_mo_287146.d206_all
