import OMAStatements.S_mo_482152

namespace Z482
open OMA.S_mo_482152

def v (i : Nat) : PATerm := PATerm.var i
def mu0 : PAForm :=
  .and (.and (.eq (v 0) (.add .one .one)) (.lt (v 1) (v 0)))
    (.or (.and (.eq (v 1) .zero) (.eq (v 3) .zero)) (.and (.eq (v 1) .one) (.eq (v 3) (v 2))))

def tup (a b c : Nat) : PAForm := .and (.eq (v 1) (v a)) (.and (.eq (v 2) (v b)) (.eq (v 3) (v c)))

def step (m : PAForm) : PAForm :=
  .ex 4 (.ex 5 (.ex 6 (.ex 7 (.ex 8 (.ex 9 (.ex 10 (.ex 11 (.ex 12 (.ex 13 (.ex 14 (
    .and (.and (.and (.and (.and (.and
      (.eq (.add (v 5) .one) (v 4))
      (.eq (v 0) (.add (v 9) (v 4))))
      (.eq (v 1) (.add (v 10) (v 7))))
      (.eq (v 8) (.add (v 11) (v 14))))
      (.eq (v 3) (.add (v 12) (v 13))))
      (.eq (v 14) (v 2)))
    (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.and (.eq (v 0) (v 4))
      (.or (tup 5 4 9) (.or (tup 6 4 10) (.or (tup 5 14 11) (.or (tup 6 8 12) (tup 7 14 13))))))
      m))))))))))))))))

def mu : Nat → PAForm
  | 0 => mu0
  | k + 1 => step (mu k)

theorem mu0_len : mu0.bitLen = 36 := by decide


end Z482
namespace Z482
open OMA.S_mo_482152

def S (k : Nat) (ρ : Nat → Nat) : Prop := ρ 0 = 2 ^ (2 ^ k) ∧ ρ 1 < 2 ^ (2 ^ k) ∧ ρ 3 = ρ 1 * ρ 2

theorem mu0_spec (ρ : Nat → Nat) : mu0.eval ρ ↔ S 0 ρ := by
  simp only [mu0, v, PAForm.eval, PATerm.eval, S]
  constructor
  · rintro ⟨⟨h0, h1⟩, h | h⟩
    · refine ⟨by simp only [h0, Nat.reduceAdd, Nat.pow_zero, Nat.pow_one], by simp only [Nat.pow_zero, Nat.pow_one]; omega, by rw [h.1, h.2]; simp only [Nat.zero_mul, Nat.one_mul]⟩
    · refine ⟨by simp only [h0, Nat.reduceAdd, Nat.pow_zero, Nat.pow_one], by simp only [Nat.pow_zero, Nat.pow_one]; omega, by rw [h.1, h.2]; simp only [Nat.zero_mul, Nat.one_mul]⟩
  · rintro ⟨h0, h1, h3⟩
    simp only [Nat.pow_zero, Nat.pow_one] at h0 h1
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : ρ 1 = 0 ∨ ρ 1 = 1 := by omega
    rcases this with h | h
    · left; rw [h] at h3 ⊢; simp only [Nat.zero_mul] at h3; exact ⟨rfl, h3⟩
    · right; rw [h] at h3 ⊢; simp only [Nat.one_mul] at h3; exact ⟨rfl, h3⟩

theorem pow_succ_sq (k : Nat) : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
  rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two]

theorem step_spec (k : Nat) (m : PAForm) (hm : ∀ ρ, m.eval ρ ↔ S k ρ) (ρ : Nat → Nat) :
    (step m).eval ρ ↔ S (k + 1) ρ := by
  simp only [step, tup, v, PAForm.eval, PATerm.eval, hm, S, envUpdate]
  simp only [Nat.reduceEqDiff, ↓reduceIte, reduceCtorEq, Nat.zero_ne_one, Nat.succ_ne_self, and_imp]
  have hNpos : 0 < 2 ^ 2 ^ k := Nat.two_pow_pos _
  rw [pow_succ_sq]
  generalize 2 ^ 2 ^ k = N at hNpos ⊢
  constructor
  · rintro ⟨N', w, u, vv, s, t1, t2, t3, t4, t5, y2, ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, H⟩
    have q1 := H N' w N' t1 rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    have q2 := H N' u N' t2 rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have q3 := H N' w y2 t3 rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have q4 := H N' u s t4 rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    have q5 := H N' vv y2 t5 rfl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    obtain ⟨hN, hw, ht1⟩ := q1
    obtain ⟨-, hu, ht2⟩ := q2
    obtain ⟨-, -, ht3⟩ := q3
    obtain ⟨-, -, ht4⟩ := q4
    obtain ⟨-, hv, ht5⟩ := q5
    subst hN
    refine ⟨?_, ?_, ?_⟩
    · rw [e2, ht1, ← e1]; grind
    · rw [e3, ht2]
      have : (u + 1) * N' ≤ N' * N' := Nat.mul_le_mul_right N' (by omega)
      rw [Nat.succ_mul] at this
      omega
    · rw [e5, ht4, ht5, e4, ht3, e3, ht2, ← e6, ← e1]; grind
  · rintro ⟨h0, h1, h3⟩
    have hdm : ρ 1 / N * N + ρ 1 % N = ρ 1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hlt : ρ 1 / N < N := (Nat.div_lt_iff_lt_mul hNpos).2 h1
    have hml : ρ 1 % N < N := Nat.mod_lt _ hNpos
    refine ⟨N, N - 1, ρ 1 / N, ρ 1 % N, N * ρ 2, (N - 1) * N, ρ 1 / N * N, (N - 1) * ρ 2,
      ρ 1 / N * (N * ρ 2), ρ 1 % N * ρ 2, ρ 2, ⟨⟨⟨⟨⟨by omega, ?_⟩, hdm.symm⟩, ?_⟩, ?_⟩, rfl⟩, ?_⟩
    · rw [h0, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_self N)]
    · have := Nat.mul_le_mul_right (ρ 2) (show 1 ≤ N by omega)
      rw [Nat.sub_mul, Nat.one_mul]; omega
    · rw [h3, ← hdm]; grind
    · intro a b c d ha h
      subst ha
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, by omega, rfl⟩
      · exact ⟨rfl, hlt, rfl⟩
      · exact ⟨rfl, by omega, rfl⟩
      · exact ⟨rfl, hlt, rfl⟩
      · exact ⟨rfl, hml, rfl⟩

theorem mu_spec : ∀ k ρ, (mu k).eval ρ ↔ S k ρ := by
  intro k
  induction k with
  | zero => exact mu0_spec
  | succ k ih => exact step_spec k (mu k) ih

theorem step_len (m : PAForm) : (step m).bitLen = m.bitLen + 306 := by
  simp only [step, tup, v, PAForm.bitLen, PATerm.bitLen, bitWidth,
    show Nat.log2 0 = 0 by decide, show Nat.log2 1 = 0 by decide, show Nat.log2 2 = 1 by decide,
    show Nat.log2 3 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 5 = 2 by decide,
    show Nat.log2 6 = 2 by decide, show Nat.log2 7 = 2 by decide, show Nat.log2 8 = 3 by decide,
    show Nat.log2 9 = 3 by decide, show Nat.log2 10 = 3 by decide, show Nat.log2 11 = 3 by decide,
    show Nat.log2 12 = 3 by decide, show Nat.log2 13 = 3 by decide, show Nat.log2 14 = 3 by decide]
  omega

theorem mu_len : ∀ k, (mu k).bitLen ≤ 320 * k + 40 := by
  intro k
  induction k with
  | zero => show mu0.bitLen ≤ 40; rw [mu0_len]; omega
  | succ k ih => show (step (mu k)).bitLen ≤ _; rw [step_len]; omega

theorem part1 : ∀ k : Nat, ∃ μ : PAForm,
      μ.bitLen ≤ 320 * k + 40 ∧
      ∀ ρ : Nat → Nat, μ.eval ρ ↔ ρ 0 = 2 ^ (2 ^ k) ∧ ρ 1 < 2 ^ (2 ^ k) ∧ ρ 3 = ρ 1 * ρ 2 :=
  fun k => ⟨mu k, mu_len k, mu_spec k⟩

end Z482
namespace Z482
open OMA.S_mo_482152

def Dm (m : PAForm) : PAForm := .all 5 (.ex 6 (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.and (.eq (v 0) (v 4))
  (.or (.and (.eq (v 1) .zero) (.and (.eq (v 2) .zero) (.eq (v 3) .zero)))
    (.and (.lt (.add (v 5) .one) (v 4)) (.and (.eq (v 1) (.add (v 5) .one)) (.and (.eq (v 2) (v 6)) (.eq (v 3) (v 7))))))) m))))))

def Mm (m : PAForm) : PAForm := .all 8 (.imp (.lt (v 8) (v 7)) (.or (.eq (v 8) .zero) (.ex 9 (.and (.lt (.add (v 9) .one) (v 4))
  (.all 10 (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.and (.eq (v 0) (v 4)) (.and (.eq (v 1) (.add (v 9) .one))
    (.and (.eq (v 2) (v 10)) (.eq (v 3) (v 8))))) (.not m)))))))))))

def Phi (m : PAForm) : PAForm := .and (.lt .zero (v 0)) (.ex 4 (.ex 7 (.and (.eq (v 7) (v 0)) (.and (Dm m) (Mm m)))))

def good (N x : Nat) : Prop := 0 < x ∧ (∀ d, 0 < d → d < N → d ∣ x) ∧ ∀ y, y < x → 0 < y → ∃ d, 0 < d ∧ d < N ∧ ¬ d ∣ y

theorem phi_spec (k : Nat) (m : PAForm) (hm : ∀ ρ, m.eval ρ ↔ S k ρ) (x : Nat) :
    (Phi m).eval (singleEnv x) ↔ good (2 ^ 2 ^ k) x := by
  simp only [Phi, Dm, Mm, v, PAForm.eval, PATerm.eval, hm, S, envUpdate, singleEnv, good]
  simp only [↓reduceIte, reduceCtorEq, Nat.zero_ne_one, Nat.succ_ne_self, Nat.reduceEqDiff, and_imp, not_and,
    exists_eq_left, and_congr_right_iff]
  have hNpos : 0 < 2 ^ 2 ^ k := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ k = N at hNpos ⊢
  intro hx
  constructor
  · rintro ⟨a, hD, hM⟩
    have ha : a = N := by
      obtain ⟨b, hb⟩ := hD 0
      exact (hb a 0 0 0 rfl (Or.inl ⟨rfl, rfl, rfl⟩)).1
    subst ha
    refine ⟨?_, ?_⟩
    · intro d hd hdN
      obtain ⟨b, hb⟩ := hD (d - 1)
      have := (hb a d b x rfl (Or.inr ⟨by omega, by omega, rfl, rfl⟩)).2.2
      exact ⟨b, this⟩
    · intro y hy hy0
      rcases hM y hy with h | ⟨j, hj, H⟩
      · omega
      · refine ⟨j + 1, by omega, hj, ?_⟩
        rintro ⟨q, hq⟩
        exact H q a (j + 1) q y rfl rfl rfl rfl rfl hj hq
  · rintro ⟨hD, hM⟩
    refine ⟨N, ?_, ?_⟩
    · intro j
      by_cases hj : j + 1 < N
      · obtain ⟨q, hq⟩ := hD (j + 1) (by omega) hj
        refine ⟨q, ?_⟩
        rintro a b c d rfl (⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩)
        · exact ⟨rfl, hNpos, rfl⟩
        · exact ⟨rfl, hj, hq⟩
      · refine ⟨0, ?_⟩
        rintro a b c d rfl (⟨rfl, rfl, rfl⟩ | ⟨h, -⟩)
        · exact ⟨rfl, hNpos, rfl⟩
        · exact absurd h hj
    · intro y hy
      by_cases hy0 : y = 0
      · exact Or.inl hy0
      · obtain ⟨d, hd, hdN, hnd⟩ := hM y hy (by omega)
        refine Or.inr ⟨d - 1, by omega, ?_⟩
        intro q a b c e h1 h2 h3 h4 _ _ hq
        subst h1 h2 h3 h4
        rw [Nat.sub_add_cancel hd] at hq
        exact hnd ⟨_, hq⟩
end Z482
namespace Z482
open OMA.S_mo_482152

def up : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (up n) (n + 1)

theorem up_pos : ∀ n, 0 < up n := by
  intro n
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

theorem dvd_up : ∀ n d, 0 < d → d ≤ n → d ∣ up n := by
  intro n
  induction n with
  | zero => intro d h1 h2; omega
  | succ n ih =>
    intro d h1 h2
    by_cases h : d = n + 1
    · subst h; exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih d h1 (by omega)) (Nat.dvd_lcm_left _ _)

theorem up_dvd (x : Nat) : ∀ n, (∀ d, 0 < d → d ≤ n → d ∣ x) → up n ∣ x := by
  intro n
  induction n with
  | zero => intro _; exact Nat.one_dvd x
  | succ n ih =>
    intro h
    exact Nat.lcm_dvd (ih (fun d h1 h2 => h d h1 (by omega))) (h (n + 1) (Nat.succ_pos n) (Nat.le_refl _))

theorem good_iff (N x : Nat) (hN : 0 < N) : good N x ↔ x = up (N - 1) := by
  constructor
  · rintro ⟨hx, hD, hM⟩
    have h1 : up (N - 1) ∣ x := up_dvd x _ (fun d h1 h2 => hD d h1 (by omega))
    have h2 : up (N - 1) ≤ x := Nat.le_of_dvd hx h1
    refine Classical.byContradiction (fun hne => ?_)
    obtain ⟨d, hd, hdN, hnd⟩ := hM (up (N - 1)) (by omega) (up_pos _)
    exact hnd (dvd_up _ d hd (by omega))
  · rintro rfl
    refine ⟨up_pos _, fun d h1 h2 => dvd_up _ d h1 (by omega), ?_⟩
    intro y hy hy0
    refine Classical.byContradiction (fun h => ?_)
    have : up (N - 1) ∣ y := up_dvd y _ (fun d h1 h2 =>
      Classical.byContradiction (fun h3 => h ⟨d, h1, by omega, h3⟩))
    have := Nat.le_of_dvd hy0 this
    omega

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

theorem fac_pos : ∀ n, 0 < fac n := by
  intro n
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem key (n : Nat) : ∀ m a, a + m + 1 ≤ n → fac (a + m + 1) ∣ up n * fac m * fac a := by
  intro m
  induction m with
  | zero =>
    intro a h
    show (a + 1) * fac a ∣ up n * 1 * fac a
    rw [Nat.mul_one]
    exact Nat.mul_dvd_mul (dvd_up n (a + 1) (Nat.succ_pos a) (by omega)) (Nat.dvd_refl _)
  | succ m ih =>
    intro a h
    have h1 := ih a (by omega)
    have h2 := ih (a + 1) (by omega)
    have e2 : up n * fac m * fac (a + 1) = (a + 1) * (up n * fac m * fac a) := by
      show up n * fac m * ((a + 1) * fac a) = _
      rw [Nat.mul_left_comm]
    rw [e2, show a + 1 + m + 1 = (a + m + 1) + 1 by omega] at h2
    have h3 : fac (a + m + 1 + 1) ∣ (a + m + 2) * (up n * fac m * fac a) :=
      Nat.mul_dvd_mul (Nat.dvd_refl _) h1
    have h4 := Nat.dvd_sub h3 h2
    rw [← Nat.sub_mul, show a + m + 2 - (a + 1) = m + 1 by omega] at h4
    rw [show a + (m + 1) + 1 = a + m + 1 + 1 by omega]
    have e : up n * fac (m + 1) * fac a = (m + 1) * (up n * fac m * fac a) := by
      show up n * ((m + 1) * fac m) * fac a = _
      grind
    rw [e]; exact h4

theorem fac_bound : ∀ m, 2 ^ m * (fac m * fac m) ≤ fac (m + m + 1) := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m + 1 + (m + 1) + 1 = (m + m + 1) + 1 + 1 by omega]
    show 2 ^ (m + 1) * ((m + 1) * fac m * ((m + 1) * fac m)) ≤ (m + m + 1 + 1 + 1) * ((m + m + 1 + 1) * fac (m + m + 1))
    have : 2 ^ (m + 1) * ((m + 1) * fac m * ((m + 1) * fac m)) = (2 * (m + 1) * (m + 1)) * (2 ^ m * (fac m * fac m)) := by
      rw [Nat.pow_succ]; grind
    rw [this, ← Nat.mul_assoc (m + m + 1 + 1 + 1)]
    have hc : 2 * (m + 1) * (m + 1) ≤ (m + m + 1 + 1 + 1) * (m + m + 1 + 1) :=
      calc 2 * (m + 1) * (m + 1) = (m + 1) * (m + m + 1 + 1) := by grind
        _ ≤ (m + m + 1 + 1 + 1) * (m + m + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.mul_le_mul hc ih

theorem up_lower (n m : Nat) (h : m + m + 1 ≤ n) : 2 ^ m ≤ up n := by
  have h1 := key n m m (by omega)
  have hp : 0 < up n * fac m * fac m := Nat.mul_pos (Nat.mul_pos (up_pos n) (fac_pos m)) (fac_pos m)
  have h2 := Nat.le_of_dvd hp h1
  have h3 := fac_bound m
  have hf : 0 < fac m * fac m := Nat.mul_pos (fac_pos m) (fac_pos m)
  rw [Nat.mul_assoc] at h2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h2) hf

end Z482
namespace Z482
open OMA.S_mo_482152

theorem bw_lt (n : Nat) : n < 2 ^ bitWidth n := Nat.lt_log2_self

theorem term_lin : ∀ t : QFTerm, ∃ a c, a < 2 ^ t.bitLen ∧ c < 2 ^ t.bitLen ∧
    ∀ x, t.eval (singleEnv x) = a + c * x := by
  intro t
  induction t with
  | const n =>
    refine ⟨n, 0, ?_, Nat.two_pow_pos _, fun x => by simp only [QFTerm.eval, Nat.zero_mul, Nat.add_zero]⟩
    have := bw_lt n
    have : 2 ^ bitWidth n ≤ 2 ^ (1 + bitWidth n) := Nat.pow_le_pow_right (by omega) (by omega)
    show n < 2 ^ (1 + bitWidth n); omega
  | var i =>
    have h1 : 2 ≤ 2 ^ (1 + bitWidth i) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ 1 + bitWidth i by omega)
      simpa only [ge_iff_le, Nat.pow_one] using this
    by_cases hi : i = 0
    · subst hi
      exact ⟨0, 1, Nat.two_pow_pos _, by show 1 < 2 ^ (1 + bitWidth 0); omega,
        fun x => by simp only [QFTerm.eval, singleEnv, ↓reduceIte, Nat.one_mul, Nat.zero_add]⟩
    · exact ⟨0, 0, Nat.two_pow_pos _, Nat.two_pow_pos _,
        fun x => by simp only [QFTerm.eval, singleEnv, hi, ↓reduceIte, Nat.zero_mul, Nat.add_zero]⟩
  | add s t ihs iht =>
    obtain ⟨a, c, ha, hc, h⟩ := ihs
    obtain ⟨a', c', ha', hc', h'⟩ := iht
    have e1 : 2 ^ s.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ t.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : 2 ^ (1 + s.bitLen + t.bitLen) = 2 ^ (1 + s.bitLen + t.bitLen - 1) * 2 := by
      rw [← Nat.pow_succ]; congr 1; omega
    refine ⟨a + a', c + c', ?_, ?_, fun x => ?_⟩
    · show a + a' < 2 ^ (1 + s.bitLen + t.bitLen); omega
    · show c + c' < 2 ^ (1 + s.bitLen + t.bitLen); omega
    · show s.eval _ + t.eval _ = _; rw [h, h']; grind
  | smul b t ih =>
    obtain ⟨a, c, ha, hc, h⟩ := ih
    have hb := bw_lt b
    have e : 2 ^ (1 + bitWidth b + t.bitLen) = 2 * (2 ^ bitWidth b * 2 ^ t.bitLen) := by
      rw [← Nat.pow_add, ← Nat.pow_succ']; congr 1; omega
    have hb' : b * a < 2 ^ bitWidth b * 2 ^ t.bitLen ∨ b = 0 := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact Or.inr h0
      · left; exact Nat.mul_lt_mul_of_le_of_lt (by omega) ha (Nat.two_pow_pos _)
    have hb'' : b * c < 2 ^ bitWidth b * 2 ^ t.bitLen ∨ b = 0 := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact Or.inr h0
      · left; exact Nat.mul_lt_mul_of_le_of_lt (by omega) hc (Nat.two_pow_pos _)
    have hp : 0 < 2 ^ bitWidth b * 2 ^ t.bitLen := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    refine ⟨b * a, b * c, ?_, ?_, fun x => ?_⟩
    · show b * a < 2 ^ (1 + bitWidth b + t.bitLen); rw [e]
      rcases hb' with h | h
      · omega
      · subst h; simp only [Nat.zero_mul, Nat.zero_lt_succ, Nat.mul_pos_iff_of_pos_left]; omega
    · show b * c < 2 ^ (1 + bitWidth b + t.bitLen); rw [e]
      rcases hb'' with h | h
      · omega
      · subst h; simp only [Nat.zero_mul, Nat.zero_lt_succ, Nat.mul_pos_iff_of_pos_left]; omega
    · show b * t.eval _ = _; rw [h]; grind

def per : QFPForm → Nat
  | .eq _ _ => 1
  | .lt _ _ => 1
  | .dvd m _ => if m = 0 then 1 else m
  | .not φ => per φ
  | .and φ ψ => per φ * per ψ
  | .or φ ψ => per φ * per ψ
  | .imp φ ψ => per φ * per ψ

theorem per_pos : ∀ φ, 0 < per φ := by
  intro φ
  induction φ with
  | eq => exact Nat.one_pos
  | lt => exact Nat.one_pos
  | dvd m t => show 0 < (if m = 0 then 1 else m); split <;> omega
  | not φ ih => exact ih
  | and φ ψ h1 h2 => exact Nat.mul_pos h1 h2
  | or φ ψ h1 h2 => exact Nat.mul_pos h1 h2
  | imp φ ψ h1 h2 => exact Nat.mul_pos h1 h2

theorem cmp_lt (a c a' c' y : Nat) (ha : a < y) (h : c < c') : a + c * y < a' + c' * y := by
  have : (c + 1) * y ≤ c' * y := Nat.mul_le_mul_right y h
  rw [Nat.succ_mul] at this; omega

theorem atom (a c a' c' K x Q : Nat) (ha : a < K) (ha' : a' < K) (hx : K ≤ x) :
    (a + c * x = a' + c' * x ↔ a + c * (x + Q) = a' + c' * (x + Q)) ∧
    (a + c * x < a' + c' * x ↔ a + c * (x + Q) < a' + c' * (x + Q)) := by
  rcases Nat.lt_trichotomy c c' with h | h | h
  · have h1 := cmp_lt a c a' c' x (by omega) h
    have h2 := cmp_lt a c a' c' (x + Q) (by omega) h
    exact ⟨⟨fun e => by omega, fun e => by omega⟩, ⟨fun _ => h2, fun _ => h1⟩⟩
  · subst h; omega
  · have h1 := cmp_lt a' c' a c x (by omega) h
    have h2 := cmp_lt a' c' a c (x + Q) (by omega) h
    exact ⟨⟨fun e => by omega, fun e => by omega⟩, ⟨fun e => by omega, fun e => by omega⟩⟩

theorem form_per : ∀ φ : QFPForm, ∀ x Q, 2 ^ φ.bitLen ≤ x → per φ ∣ Q →
    (φ.eval (singleEnv x) ↔ φ.eval (singleEnv (x + Q))) := by
  intro φ
  induction φ with
  | eq s t =>
    intro x Q hx _
    obtain ⟨a, c, ha, -, h⟩ := term_lin s
    obtain ⟨a', c', ha', -, h'⟩ := term_lin t
    have e1 : 2 ^ s.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ t.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    show s.eval _ = t.eval _ ↔ s.eval _ = t.eval _
    rw [h, h, h', h']
    exact (atom a c a' c' (2 ^ (1 + s.bitLen + t.bitLen)) x Q (by omega) (by omega) hx).1
  | lt s t =>
    intro x Q hx _
    obtain ⟨a, c, ha, -, h⟩ := term_lin s
    obtain ⟨a', c', ha', -, h'⟩ := term_lin t
    have e1 : 2 ^ s.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ t.bitLen ≤ 2 ^ (1 + s.bitLen + t.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    show s.eval _ < t.eval _ ↔ s.eval _ < t.eval _
    rw [h, h, h', h']
    exact (atom a c a' c' (2 ^ (1 + s.bitLen + t.bitLen)) x Q (by omega) (by omega) hx).2
  | dvd m t =>
    intro x Q hx hQ
    obtain ⟨a, c, ha, -, h⟩ := term_lin t
    have e2 : 2 ^ t.bitLen ≤ 2 ^ (1 + bitWidth m + t.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    show m ∣ t.eval _ ↔ m ∣ t.eval _
    rw [h, h]
    have hx' : 2 ^ t.bitLen ≤ x := Nat.le_trans e2 hx
    have hx1 : 1 ≤ x := Nat.le_trans (Nat.one_le_two_pow) hx'
    by_cases hm : m = 0
    · subst hm
      rw [Nat.zero_dvd, Nat.zero_dvd]
      cases c with
      | zero => simp only [Nat.zero_mul, Nat.add_zero]
      | succ c =>
        have : x ≤ (c + 1) * x := Nat.le_mul_of_pos_left x (Nat.succ_pos c)
        have : x + Q ≤ (c + 1) * (x + Q) := Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
        omega
    · have hQ' : m ∣ Q := by
        have : per (QFPForm.dvd m t) = m := by simp only [per, hm, ↓reduceIte]
        rw [this] at hQ; exact hQ
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact (Nat.dvd_add_left (Nat.dvd_trans hQ' (Nat.dvd_mul_left Q c))).symm
  | not φ ih =>
    intro x Q hx hQ
    have : 2 ^ φ.bitLen ≤ 2 ^ (1 + φ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    exact not_congr (ih x Q (Nat.le_trans this hx) hQ)
  | and φ ψ h1 h2 =>
    intro x Q hx hQ
    have e1 : 2 ^ φ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ ψ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    exact and_congr (h1 x Q (Nat.le_trans e1 hx) (Nat.dvd_trans (Nat.dvd_mul_right _ _) hQ))
      (h2 x Q (Nat.le_trans e2 hx) (Nat.dvd_trans (Nat.dvd_mul_left _ _) hQ))
  | or φ ψ h1 h2 =>
    intro x Q hx hQ
    have e1 : 2 ^ φ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ ψ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    exact or_congr (h1 x Q (Nat.le_trans e1 hx) (Nat.dvd_trans (Nat.dvd_mul_right _ _) hQ))
      (h2 x Q (Nat.le_trans e2 hx) (Nat.dvd_trans (Nat.dvd_mul_left _ _) hQ))
  | imp φ ψ h1 h2 =>
    intro x Q hx hQ
    have e1 : 2 ^ φ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : 2 ^ ψ.bitLen ≤ 2 ^ (1 + φ.bitLen + ψ.bitLen) := Nat.pow_le_pow_right (by omega) (by omega)
    exact imp_congr (h1 x Q (Nat.le_trans e1 hx) (Nat.dvd_trans (Nat.dvd_mul_right _ _) hQ))
      (h2 x Q (Nat.le_trans e2 hx) (Nat.dvd_trans (Nat.dvd_mul_left _ _) hQ))

theorem qf_bound (ψ : QFPForm) (L : Nat) (h : ∀ x, ψ.eval (singleEnv x) ↔ x = L) : L < 2 ^ ψ.bitLen := by
  refine Classical.byContradiction (fun hL => ?_)
  have h1 := (h L).2 rfl
  have h2 := (form_per ψ L (per ψ) (by omega) (Nat.dvd_refl _)).1 h1
  have := (h _).1 h2
  have := per_pos ψ
  omega

theorem chain_le (ch : AddChain) : ∀ i, ch.evalAt i ≤ 2 ^ i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    cases i with
    | zero =>
      rw [AddChain.evalAt]
      split <;> simp only [Nat.pow_zero, Nat.le_refl, Nat.zero_le]
    | succ i =>
      rw [AddChain.evalAt]
      split
      · exact Nat.zero_le _
      · exact Nat.one_le_two_pow
      · rename_i a b _
        have ha : (if a ≤ i then ch.evalAt a else 0) ≤ 2 ^ i := by
          split
          · exact Nat.le_trans (ih a (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
          · exact Nat.zero_le _
        have hb : (if b ≤ i then ch.evalAt b else 0) ≤ 2 ^ i := by
          split
          · exact Nat.le_trans (ih b (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
          · exact Nat.zero_le _
        rw [Nat.pow_succ]; omega
      · exact Nat.zero_le _

theorem chain_bound (ch : AddChain) (h : 0 < ch.output) : ch.output ≤ 2 ^ (ch.length - 1) := by
  unfold AddChain.output at h ⊢
  split at h
  · omega
  · rename_i n hn
    rw [hn] at *
    exact chain_le ch n

end Z482
namespace Z482
open OMA.S_mo_482152

theorem mu_len_eq : ∀ k, (mu k).bitLen = 306 * k + 36 := by
  intro k
  induction k with
  | zero => exact mu0_len
  | succ k ih => show (step (mu k)).bitLen = _; rw [step_len, ih]; omega

theorem phi_len (m : PAForm) : (Phi m).bitLen = m.bitLen + m.bitLen + 217 := by
  simp only [Phi, Dm, Mm, v, PAForm.bitLen, PATerm.bitLen, bitWidth,
    show Nat.log2 0 = 0 by decide, show Nat.log2 1 = 0 by decide, show Nat.log2 2 = 1 by decide,
    show Nat.log2 3 = 1 by decide, show Nat.log2 4 = 2 by decide, show Nat.log2 5 = 2 by decide,
    show Nat.log2 6 = 2 by decide, show Nat.log2 7 = 2 by decide, show Nat.log2 8 = 3 by decide,
    show Nat.log2 9 = 3 by decide, show Nat.log2 10 = 3 by decide]
  omega

theorem part2 : ∀ n : Nat, 5000 ≤ n →
      ∃ Φ : PAForm, ∃ L : Nat,
        Φ.bitLen ≤ n ∧
        (∀ x : Nat, Φ.eval (singleEnv x) ↔ x = L) ∧
        2 ^ (2 ^ (2 ^ (n / 1000))) ≤ L ∧
        (∀ ψ : QFPForm, (∀ x : Nat, ψ.eval (singleEnv x) ↔ Φ.eval (singleEnv x)) →
          2 ^ (2 ^ (n / 1000)) ≤ ψ.bitLen) ∧
        (∀ ch : AddChain, ch.output = L →
          2 ^ (2 ^ (n / 1000)) ≤ ch.length) := by
  intro n hn
  have hspec : ∀ x, (Phi (mu (n / 1000 + 1))).eval (singleEnv x) ↔ x = up (2 ^ 2 ^ (n / 1000 + 1) - 1) :=
    fun x => (phi_spec _ _ (mu_spec _) x).trans (good_iff _ _ (Nat.two_pow_pos _))
  have hT : 4 ≤ 2 ^ 2 ^ (n / 1000) := by
    have : 2 ≤ 2 ^ (n / 1000) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ n / 1000 by omega); simpa only [ge_iff_le, Nat.pow_one] using this
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) this; simpa only [ge_iff_le, Nat.reducePow] using this
  have hL : 2 ^ (2 ^ (2 ^ (n / 1000))) ≤ up (2 ^ 2 ^ (n / 1000 + 1) - 1) := by
    apply up_lower
    rw [pow_succ_sq]
    generalize 2 ^ 2 ^ (n / 1000) = T at hT ⊢
    have : 4 * T ≤ T * T := Nat.mul_le_mul_right T hT
    omega
  refine ⟨Phi (mu (n / 1000 + 1)), up (2 ^ 2 ^ (n / 1000 + 1) - 1), ?_, hspec, hL, ?_, ?_⟩
  · have e1 := phi_len (mu (n / 1000 + 1))
    have e2 := mu_len_eq (n / 1000 + 1)
    omega
  · intro ψ hψ
    have h1 := qf_bound ψ _ (fun x => (hψ x).trans (hspec x))
    have h2 := (Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 (Nat.lt_of_le_of_lt hL h1)
    exact Nat.le_of_lt h2
  · intro ch hch
    have hp : 0 < ch.output := by rw [hch]; exact up_pos _
    have h1 := chain_bound ch hp
    rw [hch] at h1
    have h2 := (Nat.pow_le_pow_iff_right (show 1 < 2 by omega)).1 (Nat.le_trans hL h1)
    omega

end Z482

theorem OMA.solution : type_of% @OMA.S_mo_482152.main := ⟨Z482.part1, Z482.part2⟩
