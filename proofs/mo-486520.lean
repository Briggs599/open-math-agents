import OMAStatements.S_mo_486520

open OMA.S_mo_486520
section D486
variable {d : ℕ} {M : Type} [AddCommGroup M] (S : CyclicMod d M)

theorem m486_iter_succ (k : ℕ) (x : M) : iterAct S (k + 1) x = S.act (iterAct S k x) := by
  unfold iterAct
  rw [Function.iterate_succ_apply']

theorem m486_iter_succ' (k : ℕ) (x : M) : iterAct S (k + 1) x = iterAct S k (S.act x) := rfl

theorem m486_iter_add (k : ℕ) (x y : M) :
    iterAct S k (x + y) = iterAct S k x + iterAct S k y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [m486_iter_succ, m486_iter_succ, m486_iter_succ, ih, S.map_add]

theorem m486_iter_zero (k : ℕ) : iterAct S k (0 : M) = 0 := by
  have h := m486_iter_add S k 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem m486_iter_sub (k : ℕ) (x y : M) :
    iterAct S k (x - y) = iterAct S k x - iterAct S k y := by
  apply eq_sub_of_add_eq
  rw [← m486_iter_add, sub_add_cancel]

theorem m486_iter_comp (j k : ℕ) (x : M) : iterAct S (j + k) x = iterAct S j (iterAct S k x) := by
  unfold iterAct
  rw [Function.iterate_add_apply]

theorem m486_iter_fix (x : M) (hx : S.act x = x) (k : ℕ) : iterAct S k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [m486_iter_succ, ih, hx]

theorem m486_ns_succ (k : ℕ) (x : M) : normSum S (k + 1) x = normSum S k x + iterAct S k x := rfl

theorem m486_ns_zero (x : M) : normSum S 0 x = 0 := rfl

theorem m486_ns_one (x : M) : normSum S 1 x = x := by
  rw [m486_ns_succ, m486_ns_zero, zero_add]
  rfl

theorem m486_ns_add (k : ℕ) (x y : M) : normSum S k (x + y) = normSum S k x + normSum S k y := by
  induction k with
  | zero => exact (add_zero (0 : M)).symm
  | succ k ih => rw [m486_ns_succ, m486_ns_succ, m486_ns_succ, ih, m486_iter_add, add_add_add_comm]

theorem m486_ns_zero' (k : ℕ) : normSum S k (0 : M) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [m486_ns_succ, ih, m486_iter_zero, add_zero]

theorem m486_ns_len (p q : ℕ) (x : M) :
    normSum S (p + q) x = normSum S p x + iterAct S p (normSum S q x) := by
  induction q with
  | zero =>
    show normSum S p x = normSum S p x + iterAct S p (normSum S 0 x)
    rw [m486_ns_zero, m486_iter_zero, add_zero]
  | succ q ih =>
    show normSum S (p + q) x + iterAct S (p + q) x =
      normSum S p x + iterAct S p (normSum S q x + iterAct S q x)
    rw [ih, m486_iter_add, m486_iter_comp, add_assoc]

theorem m486_ns_tele (k : ℕ) (x : M) : normSum S k (S.act x - x) = iterAct S k x - x := by
  induction k with
  | zero => exact (sub_self x).symm
  | succ k ih =>
    rw [m486_ns_succ, ih, m486_iter_sub, m486_iter_succ' S k x, add_comm, sub_add_sub_cancel]

theorem m486_solve {G : Type} [AddCommGroup G] (x y z : G) (h : 0 = x - y + z) : y = x + z := by
  rw [sub_add_eq_add_sub] at h
  have h2 := sub_add_cancel (x + z) y
  rw [← h, zero_add] at h2
  exact h2

theorem m486_fin_eq {X : Type} (f : Fin d → X) (n m : ℕ) (h1 : n < d) (h2 : m < d) (h : n = m) :
    f ⟨n, h1⟩ = f ⟨m, h2⟩ := by
  subst h
  rfl

theorem m486_cocycle (hd : 0 < d) (y : M) (hy : normSum S d y = 0) :
    IsCocycle1 S (fun a => normSum S a.1 y) := by
  intro a b
  show normSum S ((a.1 + b.1) % d) y = normSum S a.1 y + iterAct S a.1 (normSum S b.1 y)
  rw [← m486_ns_len]
  by_cases h : a.1 + b.1 < d
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : a.1 + b.1 = (a.1 + b.1 - d) + d := by omega
    have h4 := m486_ns_len S (a.1 + b.1 - d) d y
    rw [hy, m486_iter_zero, add_zero] at h4
    exact (h4.symm.trans (congrArg (fun n => normSum S n y) h3).symm)

theorem m486_cob_norm (hd : 0 < d) (π : M)
    (h : IsCoboundary2 S (kalethaCocycle π)) : ∃ u : M, normSum S d u = π := by
  obtain ⟨f, hf⟩ := h
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨π, m486_ns_one S π⟩
  · have h1 : 1 < d := by omega
    have hf0 : f ⟨0, hd⟩ = 0 := by
      have key : kalethaCocycle (d := d) π ⟨0, hd⟩ ⟨0, hd⟩ =
          iterAct S 0 (f ⟨0, hd⟩) - f ⟨0, hd⟩ + f ⟨0, hd⟩ := by
        have k0 := hf ⟨0, hd⟩ ⟨0, hd⟩
        rwa [m486_fin_eq f ((0 + 0) % d) 0 _ hd (by simp)] at k0
      have e : kalethaCocycle (d := d) π ⟨0, hd⟩ ⟨0, hd⟩ = 0 := if_pos (by show 0 + 0 < d; omega)
      rw [e] at key
      have k2 := m486_solve _ _ _ key
      have k3 : f ⟨0, hd⟩ = f ⟨0, hd⟩ + f ⟨0, hd⟩ := k2
      exact (add_left_cancel ((add_zero _).trans k3)).symm
    have hrec : ∀ n (hn : n < d), f ⟨n, hn⟩ = normSum S n (f ⟨1, h1⟩) := by
      intro n
      induction n with
      | zero => intro hn; exact hf0
      | succ n ih =>
        intro hn
        have key : kalethaCocycle (d := d) π ⟨n, by omega⟩ ⟨1, h1⟩ =
            iterAct S n (f ⟨1, h1⟩) - f ⟨n + 1, hn⟩ + f ⟨n, by omega⟩ := by
          have k0 := hf ⟨n, by omega⟩ ⟨1, h1⟩
          rwa [m486_fin_eq f ((n + 1) % d) (n + 1) _ hn (Nat.mod_eq_of_lt hn)] at k0
        have e : kalethaCocycle (d := d) π ⟨n, by omega⟩ ⟨1, h1⟩ = 0 := if_pos hn
        rw [e, ih (by omega)] at key
        rw [m486_ns_succ, add_comm]
        exact m486_solve _ _ _ key
    refine ⟨f ⟨1, h1⟩, ?_⟩
    have key : kalethaCocycle (d := d) π ⟨d - 1, by omega⟩ ⟨1, h1⟩ =
        iterAct S (d - 1) (f ⟨1, h1⟩) - f ⟨0, hd⟩ + f ⟨d - 1, by omega⟩ := by
      have k0 := hf ⟨d - 1, by omega⟩ ⟨1, h1⟩
      rwa [m486_fin_eq f ((d - 1 + 1) % d) 0 _ hd
        (by rw [Nat.sub_add_cancel (by omega), Nat.mod_self])] at k0
    have e : kalethaCocycle (d := d) π ⟨d - 1, by omega⟩ ⟨1, h1⟩ = π :=
      if_neg (by show ¬ (d - 1 + 1 < d); omega)
    rw [e, hf0, hrec (d - 1) (by omega)] at key
    have k2 : iterAct S (d - 1) (f ⟨1, h1⟩) - 0 + normSum S (d - 1) (f ⟨1, h1⟩) =
        normSum S (d - 1 + 1) (f ⟨1, h1⟩) := by
      rw [sub_zero, m486_ns_succ, add_comm]
    have hdd : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    calc normSum S d (f ⟨1, h1⟩) = normSum S (d - 1 + 1) (f ⟨1, h1⟩) := by rw [hdd]
      _ = _ := k2.symm
      _ = π := key.symm

end D486

theorem OMA.solution : type_of% @OMA.S_mo_486520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd A _ SA π hπ
    refine ⟨?_, ?_⟩
    · intro a b c
      have ha := a.2
      have hb := b.2
      have hc := c.2
      show iterAct SA a.1 (if b.1 + c.1 < d then 0 else π) +
          (if a.1 + (b.1 + c.1) % d < d then 0 else π) =
          (if (a.1 + b.1) % d + c.1 < d then 0 else π) + (if a.1 + b.1 < d then 0 else π)
      rcases Nat.lt_or_ge (b.1 + c.1) d with h1 | h1 <;>
        rcases Nat.lt_or_ge (a.1 + b.1) d with h2 | h2
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
        repeat' split
        all_goals first | omega | simp [m486_iter_zero, m486_iter_fix SA π hπ, add_zero, zero_add]
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : a.1 + b.1 - d < d)]
        repeat' split
        all_goals first | omega | simp [m486_iter_zero, m486_iter_fix SA π hπ, add_zero, zero_add]
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : b.1 + c.1 - d < d), Nat.mod_eq_of_lt h2]
        repeat' split
        all_goals first | omega | simp [m486_iter_zero, m486_iter_fix SA π hπ, add_zero, zero_add]
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega : b.1 + c.1 - d < d),
          Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega : a.1 + b.1 - d < d)]
        repeat' split
        all_goals first | omega | simp [m486_iter_zero, m486_iter_fix SA π hπ, add_zero, zero_add]
    · constructor
      · exact m486_cob_norm SA hd π
      · rintro ⟨u, hu⟩
        refine ⟨fun a => normSum SA a.1 u, ?_⟩
        intro a b
        show (if a.1 + b.1 < d then 0 else π) = iterAct SA a.1 (normSum SA b.1 u) -
          normSum SA ((a.1 + b.1) % d) u + normSum SA a.1 u
        have hl := m486_ns_len SA a.1 b.1 u
        by_cases h : a.1 + b.1 < d
        · rw [if_pos h, Nat.mod_eq_of_lt h, hl, add_comm (normSum SA a.1 u), sub_add_cancel_left,
            neg_add_cancel]
        · rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have h3 : a.1 + b.1 = (a.1 + b.1 - d) + d := by omega
          have h4 := m486_ns_len SA (a.1 + b.1 - d) d u
          rw [hu, m486_iter_fix SA π hπ] at h4
          have e : normSum SA a.1 u + iterAct SA a.1 (normSum SA b.1 u) =
              normSum SA (a.1 + b.1 - d) u + π :=
            hl.symm.trans ((congrArg (fun n => normSum SA n u) h3).trans h4)
          calc π = normSum SA (a.1 + b.1 - d) u + π - normSum SA (a.1 + b.1 - d) u :=
                (add_sub_cancel_left _ _).symm
            _ = normSum SA a.1 u + iterAct SA a.1 (normSum SA b.1 u) -
                normSum SA (a.1 + b.1 - d) u := by rw [e]
            _ = _ := by rw [sub_add_eq_add_sub, add_comm (iterAct SA a.1 (normSum SA b.1 u))]
  · intro d hd A _ SA π v hadd hinv hv1 hcob
    obtain ⟨u, hu⟩ := m486_cob_norm SA (by omega) π hcob
    have hv0 : v 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      omega
    have hvit : ∀ k x, v (iterAct SA k x) = v x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [m486_iter_succ, hinv, ih]
    have hvn : ∀ k : ℕ, v (normSum SA k u) = (k : ℤ) * v u := by
      intro k
      induction k with
      | zero =>
        show v 0 = ((0 : ℕ) : ℤ) * v u
        rw [hv0]
        simp
      | succ k ih =>
        rw [m486_ns_succ, hadd, ih, hvit]
        simp [Int.add_mul]
    have h1 : (d : ℤ) * v u = 1 := by rw [← hvn d, hu, hv1]
    have h2 : (d : ℤ) ∣ 1 := ⟨v u, h1.symm⟩
    have h3 := Int.eq_one_of_dvd_one (by omega) h2
    omega
  · intro d hd M A T _ _ _ SM SA ST P π hπ
    have hpair0 : ∀ u, P.pair 0 u = 0 := fun u => by
      have h := P.map_add_left 0 0 u
      rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    have hpit : ∀ k m, iterAct ST k (P.pair m π) = P.pair (iterAct SM k m) π := by
      intro k
      induction k with
      | zero => intro m; rfl
      | succ k ih => intro m; rw [m486_iter_succ, ih, P.equivariant, hπ, ← m486_iter_succ]
    have hpn : ∀ k m, normSum ST k (P.pair m π) = P.pair (normSum SM k m) π := by
      intro k
      induction k with
      | zero => intro m; exact (hpair0 π).symm
      | succ k ih => intro m; rw [m486_ns_succ, m486_ns_succ, ih, hpit, P.map_add_left]
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      exact m486_cocycle ST hd (P.pair m π) (by rw [hpn, hm, hpair0])
    · intro m₁ m₂ a
      show normSum ST a.1 (P.pair (m₁ + m₂) π) =
        normSum ST a.1 (P.pair m₁ π) + normSum ST a.1 (P.pair m₂ π)
      rw [P.map_add_left, m486_ns_add]
    · intro x
      refine ⟨P.pair x π, fun a => ?_⟩
      show normSum ST a.1 (P.pair (SM.act x - x) π) = iterAct ST a.1 (P.pair x π) - P.pair x π
      have hs : P.pair (SM.act x - x) π = ST.act (P.pair x π) - P.pair x π := by
        apply eq_sub_of_add_eq
        rw [← P.map_add_left, sub_add_cancel, P.equivariant, hπ]
      rw [hs, m486_ns_tele]
  · intro d hd M _ SM
    refine ⟨fun m hm => m486_cocycle SM hd m hm, ?_, ?_⟩
    · intro c hc
      have hc0 : c ⟨0, hd⟩ = 0 := by
        have k0 := hc ⟨0, hd⟩ ⟨0, hd⟩
        rw [m486_fin_eq c ((0 + 0) % d) 0 _ hd (by simp)] at k0
        have k1 : c ⟨0, hd⟩ = c ⟨0, hd⟩ + c ⟨0, hd⟩ := k0
        exact (add_left_cancel ((add_zero _).trans k1)).symm
      by_cases hd1 : d = 1
      · subst hd1
        refine ⟨0, ⟨m486_ns_zero' SM 1, fun a => ?_⟩, ?_⟩
        · have ha : a = ⟨0, hd⟩ := Fin.ext (by show a.1 = 0; have := a.2; omega)
          rw [ha, hc0, m486_ns_zero']
        · rintro m' ⟨hm', -⟩
          rw [m486_ns_one] at hm'
          exact hm'
      · have h1 : 1 < d := by omega
        have hrec : ∀ n (hn : n < d), c ⟨n, hn⟩ = normSum SM n (c ⟨1, h1⟩) := by
          intro n
          induction n with
          | zero => intro hn; exact hc0
          | succ n ih =>
            intro hn
            have k0 := hc ⟨n, by omega⟩ ⟨1, h1⟩
            rw [m486_fin_eq c ((n + 1) % d) (n + 1) _ hn (Nat.mod_eq_of_lt hn)] at k0
            rw [k0, ih (by omega)]
            try rfl
        have hN : normSum SM d (c ⟨1, h1⟩) = 0 := by
          have k0 := hc ⟨d - 1, by omega⟩ ⟨1, h1⟩
          rw [m486_fin_eq c ((d - 1 + 1) % d) 0 _ hd
            (by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]), hc0, hrec (d - 1) (by omega)] at k0
          have hdd : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
          calc normSum SM d (c ⟨1, h1⟩) = normSum SM (d - 1 + 1) (c ⟨1, h1⟩) := by rw [hdd]
            _ = 0 := k0.symm
        refine ⟨c ⟨1, h1⟩, ⟨hN, fun a => hrec a.1 a.2⟩, ?_⟩
        rintro m' ⟨-, hm'⟩
        have h2 : c ⟨1, h1⟩ = normSum SM 1 m' := hm' ⟨1, h1⟩
        rw [m486_ns_one] at h2
        exact h2.symm
    · intro m hm
      constructor
      · rintro ⟨x, hx⟩
        by_cases hd1 : d = 1
        · subst hd1
          refine ⟨0, ?_⟩
          rw [m486_ns_one] at hm
          rw [hm, sub_zero]
          exact (m486_iter_zero SM 1).symm
        · have h1 : 1 < d := by omega
          have h2 : normSum SM 1 m = iterAct SM 1 x - x := hx ⟨1, h1⟩
          rw [m486_ns_one] at h2
          exact ⟨x, h2⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, fun a => m486_ns_tele SM a.1 x⟩
