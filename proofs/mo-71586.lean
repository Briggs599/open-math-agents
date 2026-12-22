import OMAStatements.S_mo_71586

open OMA.S_mo_71586

section M71
variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [CommRing k]

theorem m71_c2 (g : G) (F : G → G → k) :
    ∑ a₁ : G, ∑ a₂ : G, (groupHopfAlg G k).comul g a₁ a₂ * F a₁ a₂ = F g g := by
  simp only [groupHopfAlg]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem m71_c4 (g h : G) (F : G → G → G → G → k) :
    ∑ a₁ : G, ∑ a₂ : G, ∑ b₁ : G, ∑ b₂ : G,
      (groupHopfAlg G k).comul g a₁ a₂ * (groupHopfAlg G k).comul h b₁ b₂ * F a₁ a₂ b₁ b₂ =
      F g g h h := by
  simp only [groupHopfAlg]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single h (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single h (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem m71_c2' (g : G) (X Y : G → k) :
    ∑ a₁ : G, ∑ a₂ : G, (groupHopfAlg G k).comul g a₁ a₂ * X a₁ * Y a₂ = X g * Y g := by
  simp only [groupHopfAlg]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem m71_c4' (g h : G) (X Y : G → G → k) :
    ∑ a₁ : G, ∑ a₂ : G, ∑ b₁ : G, ∑ b₂ : G,
      (groupHopfAlg G k).comul g a₁ a₂ * (groupHopfAlg G k).comul h b₁ b₂ * X a₁ b₁ * Y a₂ b₂ =
      X g h * Y g h := by
  simp only [groupHopfAlg]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single h (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single h (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem m71_m1 (a b : G) (F : G → k) :
    ∑ t : G, (groupHopfAlg G k).mul a b t * F t = F (a * b) := by
  simp only [groupHopfAlg]
  rw [Finset.sum_eq_single (a * b) (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
  simp

theorem m71_haar : IsHaar (groupHopfAlg G k) (groupHaar G k) := by
  refine ⟨⟨?_, fun a c => ?_⟩, ⟨?_, fun a b => ?_⟩⟩
  · simp [groupHopfAlg, groupHaar]
  · simp only [groupHopfAlg, groupHaar]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    by_cases hc : c = a
    · subst hc
      by_cases ha : c = 1 <;> simp [ha]
    · by_cases ha : a = 1
      · subst ha
        simp [hc]
      · simp [hc, ha]
  · simp [groupHopfAlg, groupHaar]
  · simp only [groupHopfAlg, groupHaar]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    by_cases hb : b = a
    · subst hb
      by_cases ha : b = 1 <;> simp [ha]
    · by_cases ha : a = 1
      · subst ha
        simp [hb]
      · simp [hb, ha]

theorem m71_haar_unique (h : G → k) (hh : IsHaar (groupHopfAlg G k) h) : h = groupHaar G k := by
  funext g
  by_cases hg : g = 1
  · subst hg
    have e := hh.1.1
    simp only [groupHopfAlg] at e
    rw [Finset.sum_eq_single 1 (fun a _ ha => by simp [ha]) (by simp)] at e
    simp at e
    simp [groupHaar, e]
  · have e := hh.1.2 g g
    simp only [groupHopfAlg] at e
    rw [Finset.sum_eq_single g (fun a _ ha => by simp [ha]) (by simp)] at e
    simp [hg] at e
    simp [groupHaar, hg, e]

theorem m71_cqt_comm [Nontrivial k] (C : Coquasitriangular (groupHopfAlg G k)) (g₁ g₂ : G) :
    g₁ * g₂ = g₂ * g₁ := by
  by_contra hne
  have e := C.braided_comm g₁ g₂ (g₁ * g₂)
  rw [m71_c4' g₁ g₂ C.r (fun a₂ b₂ => (groupHopfAlg G k).mul a₂ b₂ (g₁ * g₂)),
    m71_c4' g₁ g₂ (fun a₁ b₁ => (groupHopfAlg G k).mul b₁ a₁ (g₁ * g₂)) C.r] at e
  have hne' : ¬ (g₂ * g₁ = g₁ * g₂) := fun h => hne h.symm
  simp [groupHopfAlg, hne'] at e
  have e2 := C.conv_right_inv g₁ g₂
  rw [m71_c4' g₁ g₂ C.r C.rInv, e] at e2
  simp [groupHopfAlg] at e2

def m71_triv (hc : ∀ g₁ g₂ : G, g₁ * g₂ = g₂ * g₁) : Coquasitriangular (groupHopfAlg G k) where
  r _ _ := 1
  rInv _ _ := 1
  conv_right_inv a b := by
    rw [m71_c4' a b (fun _ _ => (1 : k)) (fun _ _ => (1 : k))]
    simp [groupHopfAlg]
  conv_left_inv a b := by
    rw [m71_c4' a b (fun _ _ => (1 : k)) (fun _ _ => (1 : k))]
    simp [groupHopfAlg]
  braided_comm a b c := by
    rw [m71_c4' a b (fun _ _ => (1 : k)) (fun a₂ b₂ => (groupHopfAlg G k).mul a₂ b₂ c),
      m71_c4' a b (fun a₁ b₁ => (groupHopfAlg G k).mul b₁ a₁ c) (fun _ _ => (1 : k))]
    simp only [one_mul, mul_one, groupHopfAlg, hc a b]
  hexagon_left a b c := by
    rw [m71_m1 a b (fun _ => (1 : k)), m71_c2' c (fun _ => (1 : k)) (fun _ => (1 : k))]
    try simp
  hexagon_right a b c := by
    rw [m71_m1 b c (fun _ => (1 : k)), m71_c2' a (fun _ => (1 : k)) (fun _ => (1 : k))]
    try simp

end M71

theorem OMA.solution : type_of% @OMA.S_mo_71586.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _ _ k _ H hL hR hl hr
    funext a
    have key : ∑ b, ∑ c, H.comul a b c * hL b * hR c = hL a := by
      rw [Finset.sum_comm]
      have e : ∀ c, ∑ b, H.comul a b c * hL b * hR c = hL a * (H.one c * hR c) := by
        intro c
        rw [← Finset.sum_mul, hl.2 a c, mul_assoc]
      rw [Finset.sum_congr rfl (fun c _ => e c), ← Finset.mul_sum, hr.1, mul_one]
    have key2 : ∑ b, ∑ c, H.comul a b c * hL b * hR c = hR a := by
      have e : ∀ b, ∑ c, H.comul a b c * hL b * hR c = hR a * (H.one b * hL b) := by
        intro b
        calc ∑ c, H.comul a b c * hL b * hR c = (∑ c, H.comul a b c * hR c) * hL b := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun c _ => mul_right_comm _ _ _)
          _ = hR a * (H.one b * hL b) := by rw [hr.2 a b, mul_assoc]
      rw [Finset.sum_congr rfl (fun b _ => e b), ← Finset.mul_sum, hl.1, mul_one]
    exact key.symm.trans key2
  · intro k _ _ h2
    constructor
    · exact ⟨{
        r := fun a b => if a.val = 0 ∧ b.val = 0 then 1 else 0
        rInv := fun a b => if a.val = 0 ∧ b.val = 0 then 1 else 0
        conv_right_inv := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf, Fin.sum_univ_two]
        conv_left_inv := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [dualNumbersHopf, Fin.sum_univ_two]
        braided_comm := by
          intro a b c
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf, Fin.sum_univ_two]
        hexagon_left := by
          intro a b c
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [dualNumbersHopf, Fin.sum_univ_two]
        hexagon_right := by
          intro a b c
          fin_cases a <;> fin_cases b <;> fin_cases c <;>
            simp [dualNumbersHopf, Fin.sum_univ_two] }⟩
    · rintro ⟨h, hh1, hh2⟩
      have e := hh2 1 1
      simp [dualNumbersHopf, Fin.sum_univ_two] at e hh1
      rw [e] at hh1
      exact zero_ne_one hh1
  · intro G _ _ _ k _
    exact ⟨m71_haar, fun h hh => m71_haar_unique h hh⟩
  · intro G _ _ _ x hx
    have hinner : ∀ a : G, ∑ b : G, groupStar x a * x b * (groupHopfAlg G ℚ).mul a b 1 =
        x a⁻¹ * x a⁻¹ := by
      intro a
      rw [Finset.sum_eq_single a⁻¹]
      · simp [groupStar, groupHopfAlg]
      · intro b _ hb
        simp only [groupHopfAlg]
        rw [if_neg (fun hab => hb (eq_inv_of_mul_eq_one_right hab)), mul_zero]
      · simp
    have hval : evalFun (groupHaar G ℚ) (mulVec (groupHopfAlg G ℚ) (groupStar x) x) =
        ∑ a : G, x a⁻¹ * x a⁻¹ := by
      simp only [evalFun, groupHaar, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ (1 : G), if_pos (Finset.mem_univ _)]
      simp only [mulVec]
      exact Finset.sum_congr rfl (fun a _ => hinner a)
    rw [hval]
    obtain ⟨g, hg⟩ := Function.ne_iff.mp hx
    have hnn : 0 ≤ ∑ a ∈ Finset.univ.erase g⁻¹, x a⁻¹ * x a⁻¹ :=
      Finset.sum_induction _ (fun t => 0 ≤ t) (fun a b ha hb => add_nonneg ha hb) le_rfl
        (fun a _ => mul_self_nonneg _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g⁻¹)]
    exact add_pos_of_pos_of_nonneg (by rw [inv_inv]; exact mul_self_pos.mpr hg) hnn
  · intro G _ _ _ k _ _
    constructor
    · rintro ⟨C⟩
      exact m71_cqt_comm C
    · intro hc
      exact ⟨m71_triv hc⟩
  · refine ⟨m71_haar, ⟨fun C => ?_⟩⟩
    have h := m71_cqt_comm C (Equiv.swap 0 1) (Equiv.swap 1 2)
    revert h
    decide
  · have hS : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide
    have hc : ∀ g₁ g₂ : Equiv.Perm (Fin 2), g₁ * g₂ = g₂ * g₁ := by decide
    let s : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 2) → ℚ := fun a b => if a ≠ 1 ∧ b ≠ 1 then -1 else 1
    have hss : ∀ a b, s a b * s a b = 1 := by
      intro a b
      simp only [s]
      split_ifs <;> norm_num
    have hbil1 : ∀ a b c, s (a * b) c = s a c * s b c := by
      intro a b c
      rcases hS a with rfl | rfl <;> rcases hS b with rfl | rfl <;> rcases hS c with rfl | rfl <;>
        simp [s] <;> decide
    have hbil2 : ∀ a b c, s a (b * c) = s a c * s a b := by
      intro a b c
      rcases hS a with rfl | rfl <;> rcases hS b with rfl | rfl <;> rcases hS c with rfl | rfl <;>
        simp [s] <;> decide
    let C₂ : Coquasitriangular (groupHopfAlg (Equiv.Perm (Fin 2)) ℚ) :=
      { r := s
        rInv := s
        conv_right_inv := fun a b => by
          rw [m71_c4' a b s s, hss]
          simp [groupHopfAlg]
        conv_left_inv := fun a b => by
          rw [m71_c4' a b s s, hss]
          simp [groupHopfAlg]
        braided_comm := fun a b c => by
          rw [m71_c4' a b s (fun a₂ b₂ => (groupHopfAlg _ ℚ).mul a₂ b₂ c),
            m71_c4' a b (fun a₁ b₁ => (groupHopfAlg _ ℚ).mul b₁ a₁ c) s]
          simp only [groupHopfAlg, hc a b]
          rw [mul_comm]
        hexagon_left := fun a b c => by
          rw [m71_m1 a b (fun t => s t c), m71_c2' c (fun c₁ => s a c₁) (fun c₂ => s b c₂)]
          exact hbil1 a b c
        hexagon_right := fun a b c => by
          rw [m71_m1 b c (fun t => s a t), m71_c2' a (fun a₁ => s a₁ c) (fun a₂ => s a₂ b)]
          exact hbil2 a b c }
    refine ⟨m71_triv hc, C₂, fun hr => ?_, fun h hh => m71_haar_unique h hh⟩
    have e := congrFun (congrFun hr (Equiv.swap 0 1)) (Equiv.swap 0 1)
    revert e
    simp [m71_triv, C₂, s]
    decide
