import OMAStatements.S_mo_318966

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_318966.main := by
  refine ⟨?_, ?_⟩
  · intro R _ I hI f hf
    obtain ⟨hsep, hcomp⟩ := hI
    have hI1 : ∀ a, f a - a ∈ I := fun a => Ideal.pow_le_self two_ne_zero (hf a)
    have key : ∀ n : ℕ, ∀ a ∈ I ^ n, f a - a ∈ I ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        intro a _
        rw [zero_add, pow_one]
        exact hI1 a
      | succ n ih =>
        intro a ha
        rw [pow_succ] at ha
        refine Submodule.mul_induction_on ha ?_ ?_
        · intro b hb c hc
          have hfb : f b ∈ I ^ n := by
            have h2 : f b = b + (f b - b) := by ring
            rw [h2]
            exact add_mem hb (Ideal.pow_le_pow_right (Nat.le_succ n) (ih b hb))
          have e : f (b * c) - b * c = f b * (f c - c) + (f b - b) * c := by
            rw [map_mul]; ring
          rw [e]
          apply add_mem
          · have h3 := Ideal.mul_mem_mul hfb (hf c)
            rw [← pow_add] at h3
            exact h3
          · have h3 := Ideal.mul_mem_mul (ih b hb) hc
            rw [← pow_succ] at h3
            exact h3
        · intro x y hx hy
          have e : f (x + y) - (x + y) = (f x - x) + (f y - y) := by rw [map_add]; ring
          rw [e]
          exact add_mem hx hy
    have hfI : ∀ n : ℕ, ∀ a ∈ I ^ n, f a ∈ I ^ n := by
      intro n a ha
      have h2 : f a = a + (f a - a) := by ring
      rw [h2]
      exact add_mem ha (Ideal.pow_le_pow_right (Nat.le_succ n) (key n a ha))
    constructor
    · intro x y hxy
      have hall : ∀ n : ℕ, x - y ∈ I ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h3 := key n (x - y) ih
          rw [map_sub, hxy, sub_self, zero_sub, neg_mem_iff] at h3
          exact h3
      exact sub_eq_zero.1 (hsep _ hall)
    · intro y
      let u : ℕ → R := fun k => Nat.rec (motive := fun _ => R) y (fun _ v => v + (y - f v)) k
      have hus : ∀ k, u (k + 1) = u k + (y - f (u k)) := fun k => rfl
      have he : ∀ k : ℕ, y - f (u k) ∈ I ^ (k + 1) := by
        intro k
        induction k with
        | zero =>
          rw [zero_add, pow_one]
          have h3 := neg_mem (hI1 y)
          rw [neg_sub] at h3
          exact h3
        | succ k ih =>
          have e : y - f (u (k + 1)) = -(f (y - f (u k)) - (y - f (u k))) := by
            rw [hus, map_add]; ring
          rw [e]
          exact neg_mem (key (k + 1) _ ih)
      have hcau : ∀ m n : ℕ, m ≤ n → u n - u m ∈ I ^ m := by
        intro m n hmn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
        induction d with
        | zero => rw [Nat.add_zero, sub_self]; exact Submodule.zero_mem _
        | succ d ih =>
          have e : u (m + (d + 1)) - u m = (u (m + d) - u m) + (y - f (u (m + d))) := by
            rw [← Nat.add_assoc, hus]; ring
          rw [e]
          exact add_mem (ih (Nat.le_add_right m d))
            (Ideal.pow_le_pow_right (by omega) (he (m + d)))
      obtain ⟨x, hx⟩ := hcomp u hcau
      refine ⟨x, sub_eq_zero.1 (hsep _ fun m => ?_)⟩
      have e : f x - y = f (x - u m) + -(y - f (u m)) := by rw [map_sub]; ring
      rw [e]
      exact add_mem (hfI m _ (hx m)) (neg_mem (Ideal.pow_le_pow_right (Nat.le_succ m) (he m)))
  · intro C D E _ _ _ _ _ _ F G _ _ _ _ U V X Y a b L M hLM
    have eF : F.obj (image a) ≅ image (F.map a) := by
      haveI : StrongEpi (F.map (factorThruImage a)) := strongEpi_of_epi _
      exact image.isoStrongEpiMono (F.map (factorThruImage a)) (F.map (image.ι a))
        (by rw [← F.map_comp, image.fac])
    have eG : G.obj (image b) ≅ image (G.map b) := by
      haveI : StrongEpi (G.map (factorThruImage b)) := strongEpi_of_epi _
      exact image.isoStrongEpiMono (G.map (factorThruImage b)) (G.map (image.ι b))
        (by rw [← G.map_comp, image.fac])
    have eFG : image (F.map a) ≅ image (G.map b) := by
      haveI : StrongEpi (L.inv ≫ factorThruImage (F.map a)) := strongEpi_of_epi _
      exact image.isoStrongEpiMono (L.inv ≫ factorThruImage (F.map a)) (image.ι (F.map a) ≫ M.hom)
        (by simp only [Category.assoc, image.fac_assoc, ← hLM, Iso.inv_hom_id_assoc])
    refine ⟨eF ≪≫ eFG ≪≫ eG.symm, fun W _ stalk φ => ?_⟩
    exact (φ.naturality _).symm
