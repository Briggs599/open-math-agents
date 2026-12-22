import OMAStatements.S_mo_370969

namespace OMA.S_mo_370969

theorem d271_uniq {L : Type*} [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L)
    (c : Fin n → L) : (∃! y : Fin n → L, M.mulVec y = c) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨y, hy, huniq⟩ hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1 : M.mulVec (y + v) = c := by
      rw [Matrix.mulVec_add, hv, add_zero, hy]
    have h2 := huniq (y + v) h1
    apply hv0
    have h3 : y + v - y = y - y := by rw [h2]
    simpa using h3
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
    refine ⟨M⁻¹.mulVec c, ?_, ?_⟩
    · show M.mulVec (M⁻¹.mulVec c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    · intro z hz
      show z = M⁻¹.mulVec c
      rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

end OMA.S_mo_370969

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p _ K _ _ L _ _ _ n a b
  classical
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hp : p.Prime := Fact.out
  have hinj : ∀ (m : ℕ) (u w : L), u ^ p ^ m = w ^ p ^ m → u = w := by
    intro m u w h
    have h1 : (u - w) ^ p ^ m = 0 := by
      rw [sub_pow_char_pow, h, sub_self]
    have h2 : u - w = 0 := (pow_eq_zero_iff (pow_ne_zero m hp.ne_zero)).1 h1
    exact sub_eq_zero.1 h2
  have hsurj : ∀ (m : ℕ) (w : L), ∃ u : L, u ^ p ^ m = w := by
    intro m w
    exact IsAlgClosed.exists_pow_nat_eq w (pow_pos hp.pos m)
  let M : Matrix (Fin n) (Fin n) L :=
    (algebraMap K L).mapMatrix (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ)))
  let c : Fin n → L := fun i => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ))
  have hM : ∀ i j, M i j = algebraMap K L (a i j) ^ p ^ (n - 1 - (i : ℕ)) := by
    intro i j
    show algebraMap K L (a i j ^ p ^ (n - 1 - (i : ℕ))) = _
    rw [map_pow]
  have hrow : ∀ (x : Fin n → L) (i : Fin n),
      (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        (M.mulVec (fun j => x j ^ p ^ (n - 1))) i = c i := by
    intro x i
    have hi : (i : ℕ) + (n - 1 - (i : ℕ)) = n - 1 := by
      have := i.isLt
      omega
    have hexp : ∀ j, (algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) ^ p ^ (n - 1 - (i : ℕ)) =
        M i j * x j ^ p ^ (n - 1) := by
      intro j
      rw [mul_pow, hM, ← pow_mul, ← pow_add, hi]
    have hlhs : (M.mulVec (fun j => x j ^ p ^ (n - 1))) i =
        (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) ^ p ^ (n - 1 - (i : ℕ)) := by
      rw [sum_pow_char_pow]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl (fun j _ => (hexp j).symm)
    rw [hlhs]
    constructor
    · intro h
      exact congrArg (fun z : L => z ^ p ^ (n - 1 - (i : ℕ))) h
    · intro h
      exact hinj (n - 1 - (i : ℕ)) _ (algebraMap K L (b i)) h
  have hsys : ∀ x : Fin n → L,
      (∀ i : Fin n, ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        M.mulVec (fun j => x j ^ p ^ (n - 1)) = c := by
    intro x
    rw [funext_iff]
    exact forall_congr' fun i => hrow x i
  have hdet : M.det ≠ 0 ↔
      (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))).det ≠ 0 := by
    show ((algebraMap K L).mapMatrix _).det ≠ 0 ↔ _
    rw [← RingHom.map_det]
    exact map_ne_zero (algebraMap K L)
  rw [← hdet, ← OMA.S_mo_370969.d271_uniq M c]
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨fun j => x j ^ p ^ (n - 1), (hsys x).1 hx, ?_⟩
    intro y hy
    choose z hz using fun j => hsurj (n - 1) (y j)
    have hzx : z = x := huniq z ((hsys z).2 (by
      have : (fun j => z j ^ p ^ (n - 1)) = y := funext hz
      rw [this]
      exact hy))
    rw [← hzx]
    exact (funext hz).symm
  · rintro ⟨y, hy, huniq⟩
    choose z hz using fun j => hsurj (n - 1) (y j)
    have hzy : (fun j => z j ^ p ^ (n - 1)) = y := funext hz
    refine ⟨z, (hsys z).2 (by rw [hzy]; exact hy), ?_⟩
    intro w hw
    have h1 := huniq _ ((hsys w).1 hw)
    funext j
    apply hinj (n - 1)
    have h2 := congrFun (h1.trans hzy.symm) j
    exact h2
