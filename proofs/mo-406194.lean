import OMAStatements.S_mo_406194

open CategoryTheory OMA.S_mo_406194 in
theorem OMA.solution : type_of% @OMA.S_mo_406194.main := by
  intro G _ P n hp z hz
  obtain ⟨hz0, hfund⟩ := hz
  unfold HasProjectiveImage at hp
  let e := compareBar P
  let H := e.homotopyHomInvId
  have hchain : ∀ x : (down P).X n, (down P).d n (n-1) x = 0 →
      e.inv.f n (e.hom.f n x) = x + (down P).d (n+1) n (H.hom n (n+1) x) := by
    intro x hx
    have hc : e.inv.f n (e.hom.f n x) =
        (dNext n H.hom) x + (prevD n H.hom) x + x :=
      congrArg (fun φ : (down P).X n ⟶ (down P).X n => φ x) (H.comm n)
    rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (n+1) n from rfl), ModuleCat.comp_apply] at hc
    have hd : (dNext n H.hom) x = 0 := by
      cases n with
      | zero =>
        rw [dNext_eq_zero H.hom 0 (by simp)]
        rfl
      | succ m =>
        rw [dNext_eq H.hom (show (ComplexShape.down ℕ).Rel (m+1) m from rfl), ModuleCat.comp_apply]
        have hx' : (down P).d (m+1) m x = 0 := by simpa using hx
        rw [hx', map_zero]
    rw [hc, hd, zero_add, add_comm]
  -- the projective section
  obtain ⟨sl, hsl⟩ := @Module.projective_lifting_property ℤ _
    (LinearMap.range ((down P).d n (n-1)).hom) _ (LinearMap.range ((down P).d n (n-1)).hom).module
    ((down P).X n) _ _ (LinearMap.range ((down P).d n (n-1)).hom) _
    (LinearMap.range ((down P).d n (n-1)).hom).module hp
    ((down P).d n (n-1)).hom.rangeRestrict
    (@LinearMap.id ℤ (LinearMap.range ((down P).d n (n-1)).hom) _ _
      (LinearMap.range ((down P).d n (n-1)).hom).module)
    (LinearMap.surjective_rangeRestrict _)
  have hs : ∀ y, (down P).d n (n-1) (sl.toAddMonoidHom y) = y.val := by
    intro y
    have := DFunLike.congr_fun hsl y
    exact congrArg Subtype.val this
  let cyc : (Bar G).X n → (down P).X n := fun x =>
    e.inv.f n x - sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n x))
  have hcyc : ∀ x, (down P).d n (n-1) (cyc x) = 0 := by
    intro x
    show (down P).d n (n-1) (e.inv.f n x -
      sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n x))) = 0
    rw [map_sub, hs]
    exact sub_self _
  have hex : ∀ x, ∃! k : ℤ, ∃ y : (down P).X (n+1), cyc x = k • z + (down P).d (n+1) n y :=
    fun x => hfund _ (hcyc x)
  let wf : (Bar G).X n → ℤ := fun x => (hex x).exists.choose
  have hwf : ∀ x, ∃ y : (down P).X (n+1), cyc x = wf x • z + (down P).d (n+1) n y :=
    fun x => (hex x).exists.choose_spec
  have cyc_add : ∀ x x', cyc (x + x') = cyc x + cyc x' := by
    intro x x'
    show e.inv.f n (x + x') - sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n (x + x')))
      = (e.inv.f n x - sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n x)))
        + (e.inv.f n x' - sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n x')))
    rw [map_add, map_add, map_add]
    abel
  have wadd : ∀ x x', wf (x + x') = wf x + wf x' := by
    intro x x'
    obtain ⟨y, hy⟩ := hwf x
    obtain ⟨y', hy'⟩ := hwf x'
    apply (hex (x + x')).unique (hwf (x + x'))
    refine ⟨y + y', ?_⟩
    rw [cyc_add, hy, hy', map_add]
    first
      | (rw [add_smul]; abel)
      | (rw [add_zsmul]; abel)
      | abel
  let W : (Bar G).X n →+ ℤ := AddMonoidHom.mk' wf wadd
  refine ⟨?_, ⟨H.hom n (n+1) z, hchain z hz0⟩, sl.toAddMonoidHom, W, hs, hwf, ?_, ?_⟩
  · have hcomm : (Bar G).d n (n-1) (e.hom.f n z) = e.hom.f (n-1) ((down P).d n (n-1) z) :=
      congrArg (fun φ : (down P).X n ⟶ (Bar G).X (n-1) => φ z) (e.hom.comm n (n-1))
    rw [hcomm, hz0, map_zero]
  · intro t
    show wf ((Bar G).d (n+1) n t) = 0
    have hinv : e.inv.f n ((Bar G).d (n+1) n t) = (down P).d (n+1) n (e.inv.f (n+1) t) :=
      (congrArg (fun φ : (Bar G).X (n+1) ⟶ (down P).X n => φ t) (e.inv.comm (n+1) n)).symm
    have hdd : ∀ u : (down P).X (n+1), (down P).d n (n-1) ((down P).d (n+1) n u) = 0 := by
      intro u
      have := congrArg (fun φ : (down P).X (n+1) ⟶ (down P).X (n-1) => φ u)
        ((down P).d_comp_d (n+1) n (n-1))
      exact this
    have hrr : ((down P).d n (n-1)).hom.rangeRestrict ((down P).d (n+1) n (e.inv.f (n+1) t)) = 0 :=
      Subtype.ext (hdd _)
    apply (hex _).unique (hwf _)
    refine ⟨e.inv.f (n+1) t, ?_⟩
    show e.inv.f n ((Bar G).d (n+1) n t) -
      sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n ((Bar G).d (n+1) n t)))
        = (0 : ℤ) • z + (down P).d (n+1) n (e.inv.f (n+1) t)
    rw [hinv, hrr, map_zero, sub_zero]
    simp only [zero_smul, zero_zsmul, zero_add]
  · show wf (e.hom.f n z) = 1
    have h1 := hchain z hz0
    have hrr : ((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n (e.hom.f n z)) = 0 := by
      apply Subtype.ext
      show (down P).d n (n-1) (e.inv.f n (e.hom.f n z)) = 0
      rw [h1, map_add, hz0, zero_add]
      have := congrArg (fun φ : (down P).X (n+1) ⟶ (down P).X (n-1) => φ (H.hom n (n+1) z))
        ((down P).d_comp_d (n+1) n (n-1))
      exact this
    apply (hex _).unique (hwf _)
    refine ⟨H.hom n (n+1) z, ?_⟩
    show e.inv.f n (e.hom.f n z) -
      sl.toAddMonoidHom (((down P).d n (n-1)).hom.rangeRestrict (e.inv.f n (e.hom.f n z)))
        = (1 : ℤ) • z + (down P).d (n+1) n (H.hom n (n+1) z)
    rw [hrr, map_zero, sub_zero, h1]
    simp only [one_smul, one_zsmul]
