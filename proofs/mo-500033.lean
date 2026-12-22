import OMAStatements.S_mo_500033
import Mathlib

namespace OMA.S_mo_500033

theorem d_kron_self (D : PreaddCat) (l : List D.Obj) (i : Fin l.length) :
    kronHom D l i i = D.id (l.get i) := by
  unfold kronHom
  exact dif_pos rfl

theorem d_kron_ne (D : PreaddCat) (l : List D.Obj) (i j : Fin l.length) (h : i ≠ j) :
    kronHom D l i j = D.zero (l.get i) (l.get j) := by
  unfold kronHom
  exact dif_neg h

/-- Finite sum of morphisms indexed by a list of indices. -/
def d_sumL (D : PreaddCat) {X Y : D.Obj} {k : ℕ} (f : Fin k → D.Hom X Y) :
    List (Fin k) → D.Hom X Y
  | [] => D.zero X Y
  | a :: L => D.add (f a) (d_sumL D f L)

theorem d_comp_sumL (D : PreaddCat) {W X Y : D.Obj} {k : ℕ} (g : D.Hom Y W)
    (f : Fin k → D.Hom X Y) (L : List (Fin k)) :
    D.comp g (d_sumL D f L) = d_sumL D (fun j => D.comp g (f j)) L := by
  induction L with
  | nil => exact D.comp_zero g
  | cons a L ih =>
    show D.comp g (D.add (f a) (d_sumL D f L)) =
      D.add (D.comp g (f a)) (d_sumL D (fun j => D.comp g (f j)) L)
    rw [D.comp_add, ih]

theorem d_sumL_comp (D : PreaddCat) {W X Y : D.Obj} {k : ℕ} (h : D.Hom W X)
    (f : Fin k → D.Hom X Y) (L : List (Fin k)) :
    D.comp (d_sumL D f L) h = d_sumL D (fun j => D.comp (f j) h) L := by
  induction L with
  | nil => exact D.zero_comp h
  | cons a L ih =>
    show D.comp (D.add (f a) (d_sumL D f L)) h =
      D.add (D.comp (f a) h) (d_sumL D (fun j => D.comp (f j) h) L)
    rw [D.add_comp, ih]

theorem d_sumL_single (D : PreaddCat) {X Y : D.Obj} {k : ℕ} (f : Fin k → D.Hom X Y)
    (i : Fin k) (hf : ∀ j, j ≠ i → f j = D.zero X Y) (L : List (Fin k)) (hL : L.Nodup) :
    d_sumL D f L = if i ∈ L then f i else D.zero X Y := by
  induction L with
  | nil => simp [d_sumL]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    show D.add (f a) (d_sumL D f L) = _
    rw [ih hL.2]
    by_cases ha : a = i
    · subst ha
      rw [if_neg hL.1, if_pos (List.mem_cons_self ..), D.add_comm, D.zero_add]
    · rw [hf a ha, D.zero_add]
      by_cases hi : i ∈ L
      · rw [if_pos hi, if_pos (List.mem_cons_of_mem _ hi)]
      · rw [if_neg hi, if_neg]
        intro h
        rcases List.mem_cons.1 h with h | h
        · exact ha h.symm
        · exact hi h

theorem d_πN (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj)
    (j : Fin l.length) :
    D.comp (P.proj l j) (normMap D K P l) = K.desc l (l.get j) (fun i => kronHom D l i j) :=
  P.proj_lift _ _ _ _

theorem d_πNι (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj)
    (i j : Fin l.length) :
    D.comp (D.comp (P.proj l j) (normMap D K P l)) (K.inj l i) = kronHom D l i j := by
  rw [d_πN, K.desc_inj]

theorem d_norm_iso (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
    ∃ inv : D.Hom (P.prod l) (K.coprod l),
      D.comp (normMap D K P l) inv = D.id (P.prod l) ∧
      D.comp inv (normMap D K P l) = D.id (K.coprod l) := by
  refine ⟨d_sumL D (fun j => D.comp (K.inj l j) (P.proj l j)) (List.finRange l.length), ?_, ?_⟩
  · apply P.lift_uniq
    intro k
    rw [D.comp_id, D.comp_assoc, d_πN, d_comp_sumL]
    have hf : ∀ j, j ≠ k → D.comp (K.desc l (l.get k) (fun i => kronHom D l i k))
        (D.comp (K.inj l j) (P.proj l j)) = D.zero _ _ := by
      intro j hj
      rw [D.comp_assoc, K.desc_inj, d_kron_ne D l j k hj, D.zero_comp]
    rw [d_sumL_single D _ k hf _ (List.nodup_finRange _), if_pos (List.mem_finRange _),
      D.comp_assoc, K.desc_inj, d_kron_self, D.id_comp]
  · apply K.desc_uniq
    intro i
    rw [D.id_comp, ← D.comp_assoc, d_sumL_comp]
    have hf : ∀ j, j ≠ i → D.comp (D.comp (K.inj l j) (P.proj l j))
        (D.comp (normMap D K P l) (K.inj l i)) = D.zero _ _ := by
      intro j hj
      rw [← D.comp_assoc, D.comp_assoc (P.proj l j), d_πNι,
        d_kron_ne D l i j (fun e => hj e.symm), D.comp_zero]
    rw [d_sumL_single D _ i hf _ (List.nodup_finRange _), if_pos (List.mem_finRange _),
      ← D.comp_assoc, D.comp_assoc (P.proj l i), d_πNι, d_kron_self, D.comp_id]

theorem d_πPM (D : PreaddCat) (P : FinProd D) (l1 l2 : List D.Obj)
    (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩))
    (j : Fin l2.length) :
    D.comp (P.proj l2 j) (prodMap D P l1 l2 hlen φ) =
      D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩) (P.proj l1 ⟨j.val, hlen.symm ▸ j.isLt⟩) :=
  P.proj_lift _ _ _ _

theorem d_CMι (D : PreaddCat) (K : FinCoprod D) (l1 l2 : List D.Obj)
    (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩))
    (i : Fin l1.length) :
    D.comp (coprodMap D K l1 l2 hlen φ) (K.inj l1 i) =
      D.comp (K.inj l2 ⟨i.val, hlen ▸ i.isLt⟩) (φ i) :=
  K.desc_inj _ _ _ _

theorem d_nat_norm (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l1 l2 : List D.Obj)
    (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1) =
      D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ) := by
  apply P.lift_uniq
  intro j
  apply K.desc_uniq
  intro i
  calc D.comp (D.comp (P.proj l2 j) (D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1)))
        (K.inj l1 i)
      = D.comp (φ ⟨j.val, hlen.symm ▸ j.isLt⟩)
          (kronHom D l1 i ⟨j.val, hlen.symm ▸ j.isLt⟩) := by
        rw [D.comp_assoc (P.proj l2 j) (prodMap D P l1 l2 hlen φ) (normMap D K P l1),
          d_πPM, ← D.comp_assoc (φ _) (P.proj l1 _) (normMap D K P l1),
          ← D.comp_assoc (φ _) (D.comp (P.proj l1 _) (normMap D K P l1)) (K.inj l1 i), d_πNι]
    _ = D.comp (kronHom D l2 ⟨i.val, hlen ▸ i.isLt⟩ j) (φ i) := by
        by_cases h : i.val = j.val
        · obtain ⟨iv, hi⟩ := i
          obtain ⟨jv, hj⟩ := j
          change iv = jv at h
          subst h
          rw [d_kron_self, d_kron_self, D.comp_id, D.id_comp]
        · rw [d_kron_ne D l1 i _ (fun e => h (congrArg Fin.val e)),
            d_kron_ne D l2 _ j (fun e => h (congrArg Fin.val e)), D.comp_zero, D.zero_comp]
    _ = D.comp (D.comp (P.proj l2 j) (D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ)))
        (K.inj l1 i) := by
        rw [← D.comp_assoc (P.proj l2 j) (D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ))
            (K.inj l1 i),
          ← D.comp_assoc (normMap D K P l2) (coprodMap D K l1 l2 hlen φ) (K.inj l1 i), d_CMι,
          D.comp_assoc (normMap D K P l2) (K.inj l2 _) (φ i),
          D.comp_assoc (P.proj l2 j) (D.comp (normMap D K P l2) (K.inj l2 _)) (φ i),
          D.comp_assoc (P.proj l2 j) (normMap D K P l2) (K.inj l2 _), d_πNι]

end OMA.S_mo_500033

open OMA.S_mo_500033 in
theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M m D K F G H c
    refine ⟨fun u i => D.comp u (K.inj _ i), fun f => K.desc _ _ f, ?_, ?_⟩
    · intro u
      exact K.desc_uniq _ _ _ _ (fun i => K.desc_inj _ _ _ i)
    · intro f
      funext i
      exact K.desc_inj _ _ _ _
  · intro M m D P F G H c
    refine ⟨fun u i => D.comp (P.proj _ i) u, fun f => P.lift _ _ f, ?_, ?_⟩
    · intro u
      exact P.lift_uniq _ _ _ _ (fun i => P.proj_lift _ _ _ i)
    · intro f
      funext i
      exact P.proj_lift _ _ _ _
  · intro D P
    exact ⟨{ coprod := P.prod
             inj := fun l i => P.proj l i
             desc := fun l Y f => P.lift l Y f
             desc_inj := fun l Y f i => P.proj_lift l Y f i
             desc_uniq := fun l Y u v h => P.lift_uniq l Y u v h }, rfl⟩
  · intro D K P l
    exact d_norm_iso D K P l
  · intro M m D K P F1 F2 G1 G2 α β c
    exact d_nat_norm D.toPreaddCat K P _ _ _ _
  · intro D K P l
    exact d_nat_norm D.toPreaddCat K P _ _ _ _
  · intro M m D K P c
    exact d_norm_iso D.toPreaddCat K P _
  · intro D K P l
    exact d_nat_norm D.toPreaddCat K P _ _ _ _
  · refine ⟨{ decEq := inferInstance
              one := 0
              mul := Nat.add
              mul_assoc := Nat.add_assoc
              mul_comm := Nat.add_comm
              one_mul := Nat.zero_add
              fib := natAddFib
              nodup_fib := ?_
              mem_fib := ?_ }, rfl, rfl, rfl⟩
    · intro c
      unfold natAddFib
      refine List.Nodup.map ?_ (List.nodup_range ..)
      intro a b hab
      exact congrArg Prod.fst hab
    · intro c p
      unfold natAddFib
      rw [List.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        show k + (c - k) = c
        omega
      · intro h
        change p.1 + p.2 = c at h
        refine ⟨p.1, List.mem_range.2 (by omega), Prod.ext rfl ?_⟩
        show c - p.1 = p.2
        omega
