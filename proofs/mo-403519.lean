import OMAStatements.S_mo_403519

/-! Own disproof of mo-403519. -/

namespace OMA.S_mo_403519.D181

open OMA.S_mo_403519

abbrev V : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × ℤ)

abbrev W : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℕ → ℤ × ℤ)

def vmul : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1))
    (fun a b c => Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun c a b => Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))
    (fun a b c => Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun c a b => Prod.ext (by simp only [Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))

theorem vmul_apply (p q : ℤ × ℤ) : vmul p q = (p.1 * q.1, p.1 * q.2 + p.2 * q.1) := rfl

def P0 : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun p := (p.1, 0)
  map_add' a b := Prod.ext rfl (by simp)
  map_smul' c a := Prod.ext rfl (by simp)

def P1 : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun p := (0, p.2)
  map_add' a b := Prod.ext (by simp) rfl
  map_smul' c a := Prod.ext (by simp) rfl

def vproj (d i : ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := if i = 0 then P0 else if i = d then P1 else 0

theorem vproj_apply (d i : ℤ) (p : ℤ × ℤ) :
    vproj d i p = if i = 0 then (p.1, 0) else if i = d then (0, p.2) else 0 := by
  unfold vproj
  by_cases h0 : i = 0
  · rw [if_pos h0, if_pos h0]; rfl
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : i = d
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1]; rfl

theorem deg_cases (d i : ℤ) (a : ℤ × ℤ) (h : vproj d i a = a) :
    (i = 0 ∧ a.2 = 0) ∨ (i = d ∧ a.1 = 0) ∨ a = 0 := by
  rw [vproj_apply] at h
  by_cases h0 : i = 0
  · rw [if_pos h0] at h
    exact Or.inl ⟨h0, (congrArg Prod.snd h).symm⟩
  · rw [if_neg h0] at h
    by_cases h1 : i = d
    · rw [if_pos h1] at h
      exact Or.inr (Or.inl ⟨h1, (congrArg Prod.fst h).symm⟩)
    · rw [if_neg h1] at h
      exact Or.inr (Or.inr h.symm)

def dk (k : ℕ) : ℤ := ((2 * k + 2 : ℕ) : ℤ)

theorem dk_ne (k : ℕ) : dk k ≠ 0 := by unfold dk; omega

theorem dk_even (k : ℕ) (j : ℤ) : Even (dk k * j) := ⟨(k + 1 : ℤ) * j, by unfold dk; push_cast; ring⟩

noncomputable def KA (k : ℕ) : KoszulAlgebra V where
  mul := vmul
  unit := ((1 : ℤ), (0 : ℤ))
  assoc a b c := by
    show vmul (vmul a b) c = vmul a (vmul b c)
    rw [vmul_apply, vmul_apply, vmul_apply, vmul_apply]
    exact Prod.ext (by ring) (by ring)
  unit_mul a := by
    show vmul ((1 : ℤ), (0 : ℤ)) a = a
    rw [vmul_apply]
    exact Prod.ext (by simp) (by simp)
  mul_unit a := by
    show vmul a ((1 : ℤ), (0 : ℤ)) = a
    rw [vmul_apply]
    exact Prod.ext (by simp) (by simp)
  proj i := vproj (dk k) i
  proj_proj i j a := by
    show vproj (dk k) i (vproj (dk k) j a) = if i = j then vproj (dk k) j a else 0
    have hd := dk_ne k
    simp only [vproj_apply]
    split_ifs <;> (try simp_all)
  finite_sum a := by
    refine ⟨{0, dk k}, fun i hi => ?_, ?_⟩
    · have h1 : i ≠ 0 := fun h => hi (by simp [h])
      have h2 : i ≠ dk k := fun h => hi (by simp [h])
      show vproj (dk k) i a = 0
      rw [vproj_apply, if_neg h1, if_neg h2]
    · rw [Finset.sum_insert (show (0 : ℤ) ∉ ({dk k} : Finset ℤ) by simp [Ne.symm (dk_ne k)]),
        Finset.sum_singleton]
      show vproj (dk k) 0 a + vproj (dk k) (dk k) a = a
      rw [vproj_apply, vproj_apply, if_pos rfl, if_neg (dk_ne k), if_pos rfl]
      exact Prod.ext (by simp) (by simp)
  unit_degree := by
    show vproj (dk k) 0 ((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (0 : ℤ))
    rw [vproj_apply, if_pos rfl]
  mul_degree i j a b ha hb := by
    show vproj (dk k) (i + j) (vmul a b) = vmul a b
    have hd := dk_ne k
    rcases deg_cases _ _ _ ha with ⟨rfl, ha2⟩ | ⟨rfl, ha1⟩ | rfl
    · rcases deg_cases _ _ _ hb with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩ | rfl
      · rw [vproj_apply, vmul_apply, if_pos (show (0 : ℤ) + 0 = 0 by simp), ha2, hb2]
        exact Prod.ext rfl (by simp)
      · rw [vproj_apply, vmul_apply, if_neg (show ¬ ((0 : ℤ) + dk k = 0) by simpa using hd),
          if_pos (show (0 : ℤ) + dk k = dk k by simp), ha2, hb1]
        exact Prod.ext (by simp) rfl
      · simp
    · rcases deg_cases _ _ _ hb with ⟨rfl, hb2⟩ | ⟨rfl, hb1⟩ | rfl
      · rw [vproj_apply, vmul_apply, if_neg (show ¬ (dk k + 0 = 0) by simpa using hd),
          if_pos (show dk k + 0 = dk k by simp), ha1, hb2]
        exact Prod.ext (by simp) rfl
      · rw [vmul_apply, ha1, hb1]
        have : ((0 : ℤ) * 0, 0 * b.2 + a.2 * 0) = (0 : ℤ × ℤ) := Prod.ext (by simp) (by simp)
        rw [this, map_zero]
      · simp
    · simp
  koszul i j a b ha hb := by
    show vmul a b = if Even (i * j) then vmul b a else -vmul b a
    split
    · rw [vmul_apply, vmul_apply]; exact Prod.ext (by ring) (by ring)
    · rename_i he
      rcases deg_cases _ _ _ ha with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
      · exact (he ⟨0, by simp⟩).elim
      · exact (he (dk_even k j)).elim
      · simp

section
variable (D : OperadicDescription ℤ)

noncomputable def Ak (k : ℕ) : Model D.presentation V := (D.identify V).symm (KA k)

noncomputable def prodAct (n : ℕ) (g : D.presentation.Gen n) :
    MultilinearMap ℤ (fun _ : Fin n => W) W :=
  MultilinearMap.pi (fun k : ℕ =>
    ((Ak D k).action n g).compLinearMap (fun _ => (LinearMap.proj k : (ℕ → ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ)))

theorem prodAct_apply (n : ℕ) (g : D.presentation.Gen n) (x : Fin n → W) (k : ℕ) :
    (prodAct D n g x) k = (Ak D k).action n g (fun j => x j k) := rfl

theorem eval_comp (k : ℕ) {n : ℕ} (x : Fin n → W) (t : Tree D.presentation.Gen n) :
    (t.eval (prodAct D) x) k = t.eval (Ak D k).action (fun j => x j k) := by
  induction t with
  | input i => rfl
  | @node m g children ih =>
    show (prodAct D _ g (fun i => (children i).eval (prodAct D) x)) k =
      (Ak D k).action _ g (fun i => (children i).eval (Ak D k).action (fun j => x j k))
    rw [prodAct_apply]
    congr 1
    funext i
    exact ih i

noncomputable def prodModel : Model D.presentation W where
  action := prodAct D
  respects n r x := by
    funext k
    have h := (Ak D k).respects n r (fun j => x j k)
    simp only [Finsupp.sum] at h ⊢
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, eval_comp]
    exact h

end

end OMA.S_mo_403519.D181

open OMA.S_mo_403519 OMA.S_mo_403519.D181 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403519.main) := by
  intro h
  obtain ⟨D⟩ := h ℤ
  have pres : ∀ (k : ℕ) (i : ℤ) (a : W),
      (LinearMap.proj k : (ℕ → ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ) ((D.identify W (prodModel D)).proj i a) =
        (KA k).proj i ((LinearMap.proj k : (ℕ → ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ) a) := by
    intro k i a
    have hA : (prodModel D).Preserves (Ak D k) (LinearMap.proj k : (ℕ → ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ) := by
      intro n g x; rfl
    have h2 := ((D.preserves (prodModel D) (Ak D k) _).1 hA).2.2 i a
    have h3 : D.identify V (Ak D k) = KA k := Equiv.apply_symm_apply _ _
    rw [h3] at h2
    exact h2
  obtain ⟨s, hs, -⟩ := (D.identify W (prodModel D)).finite_sum (fun _ => ((0 : ℤ), (1 : ℤ)))
  have hN : dk (s.sup Int.natAbs) ∉ s := by
    intro hm
    have h1 := Finset.le_sup (f := Int.natAbs) hm
    have h2 : 2 * s.sup Int.natAbs + 2 ≤ s.sup Int.natAbs := h1
    omega
  have h0 := congrArg (LinearMap.proj (s.sup Int.natAbs) : (ℕ → ℤ × ℤ) →ₗ[ℤ] ℤ × ℤ) (hs _ hN)
  rw [pres, map_zero] at h0
  have h4 : (KA (s.sup Int.natAbs)).proj (dk (s.sup Int.natAbs)) ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (1 : ℤ)) := by
    show vproj _ _ _ = _
    rw [vproj_apply, if_neg (dk_ne _), if_pos rfl]
  have h5 : ((0 : ℤ), (1 : ℤ)) = (0 : ℤ × ℤ) := h4.symm.trans h0
  exact absurd (congrArg Prod.snd h5) (by simp)
