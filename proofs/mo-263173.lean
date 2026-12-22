import OMAStatements.S_mo_263173
import Mathlib

namespace OMA.S_mo_263173.Proof
open OMA.S_mo_263173
lemma Q0 (F : Type) [Field F] (A : Type) [AddCommGroup A] (s : F → F → A) (hs : IsSteinbergSymbol F A s) : (∀ a : F,a ≠ 0 → s a (-a) = 0) ∧ (∀ a b : F,a ≠ 0 → b ≠ 0 → s a b + s b a = 0) ∧ (∀ a : F,a ≠ 0 → s a a = s a (-1)) ∧ ((∀ x : A,x + x = 0) → ∀ a b x y : F,a ≠ 0 → b ≠ 0 → a * x ^ 2 + b * y ^ 2 = 1 → s a b = 0) := by
  obtain ⟨hl,hr,hst⟩ := hs
  have h1l : ∀ c : F,c ≠ 0 → s 1 c = 0 := by
    intro c hc; have h := hl 1 1 c one_ne_zero one_ne_zero hc; rw [one_mul] at h
    have h' : s 1 c + s 1 c = s 1 c + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have h1r : ∀ c : F,c ≠ 0 → s c 1 = 0 := by
    intro c hc; have h := hr c 1 1 hc one_ne_zero one_ne_zero; rw [one_mul] at h
    have h' : s c 1 + s c 1 = s c 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  have hR : ∀ a c : F,a ≠ 0 → c ≠ 0 → s a⁻¹ c = - s a c := by
    intro a c ha hc; rw [eq_neg_iff_add_eq_zero,add_comm,← hl a a⁻¹ c ha (inv_ne_zero ha) hc,mul_inv_cancel₀ ha,h1l c hc]
  have hT : ∀ a c : F,a ≠ 0 → c ≠ 0 → s a c⁻¹ = - s a c := by
    intro a c ha hc; rw [eq_neg_iff_add_eq_zero,add_comm,← hr a c c⁻¹ ha hc (inv_ne_zero hc),mul_inv_cancel₀ hc,h1r a ha]
  have hG : ∀ a : F,a ≠ 0 → s a (-a) = 0 := by
    intro a ha; by_cases h1 : a = 1
    . subst h1; exact h1l _ (neg_ne_zero.2 one_ne_zero)
    . have h1a : (1 : F) - a ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      have hai : a⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.1 h)
      have hK : (1 : F) - a⁻¹ ≠ 0 := sub_ne_zero.2 (Ne.symm hai)
      have key : -a = (1 - a) * (1 - a⁻¹)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hK]; have h' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha; linear_combination h'
      have h0 : s a (1 - a⁻¹) = 0 := by
        have h' := hst a⁻¹ (inv_ne_zero ha) hai; rw [hR a _ ha hK] at h'; exact neg_eq_zero.1 h'
      rw [key,hr a (1 - a) (1 - a⁻¹)⁻¹ ha h1a (inv_ne_zero hK),hst a ha h1,hT a _ ha hK,h0]; simp
  refine ⟨hG,?_,?_,?_⟩
  . intro a b ha hb; have hF : a * b ≠ 0 := mul_ne_zero ha hb; have h := hG (a * b) hF
    have e1 : s a (-(a * b)) = s a b := by
      rw [show -(a * b) = (-a) * b by ring,hr a (-a) b ha (neg_ne_zero.2 ha) hb,hG a ha,
        zero_add]
    have Q8 : s b (-(a * b)) = s b a := by
      rw [show -(a * b) = a * (-b) by ring,hr b a (-b) hb ha (neg_ne_zero.2 hb),hG b hb,
        add_zero]
    rw [hl a b (-(a * b)) ha hb (neg_ne_zero.2 hF),e1,Q8] at h; exact h
  . intro a ha; have e := hr a (-1) (-a) ha (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 ha); rw [show (-1 : F) * (-a) = a by ring,hG a ha,add_zero] at e; exact e
  . intro h2 a b x y ha hb hxy
    have sql : ∀ t c : F,t ≠ 0 → c ≠ 0 → s (t * t) c = 0 := by
      intro t c ht hc; rw [hl t t c ht ht hc]; exact h2 _
    have sqr : ∀ c t : F,c ≠ 0 → t ≠ 0 → s c (t * t) = 0 := by
      intro c t hc ht; rw [hr c t t hc ht ht]; exact h2 _
    by_cases hx : x = 0
    . subst hx
      have hy : y ≠ 0 := by
        rintro rfl; simp at hxy
      have hb' : b = y⁻¹ * y⁻¹ := by
        field_simp; linear_combination hxy
      rw [hb']; exact sqr a y⁻¹ ha (inv_ne_zero hy)
    by_cases hy : y = 0
    . subst hy
      have ha' : a = x⁻¹ * x⁻¹ := by
        field_simp; linear_combination hxy
      rw [ha']; exact sql x⁻¹ b (inv_ne_zero hx) hb
    have hu : a * (x * x) ≠ 0 := mul_ne_zero ha (mul_ne_zero hx hx); have hv : b * (y * y) ≠ 0 := mul_ne_zero hb (mul_ne_zero hy hy)
    have hu1 : a * (x * x) ≠ 1 := by
      intro h; apply hv; linear_combination hxy - h
    have e1 := hst (a * (x * x)) hu hu1
    rw [show 1 - a * (x * x) = b * (y * y) by linear_combination -hxy,
      hl a (x * x) _ ha (mul_ne_zero hx hx) hv,sql x _ hx hv,add_zero,
      hr a b (y * y) ha hb (mul_ne_zero hy hy),sqr a y ha hy,add_zero] at e1
    exact e1
lemma Q1 (G : Type) [Group G] (χ₁ χ₁' χ₂ χ₂' : G → Bool) (h1 : IsZ2Char G χ₁) (h1' : IsZ2Char G χ₁') (h2 : IsZ2Char G χ₂) (h2' : IsZ2Char G χ₂') : IsGrp2Cocycle2 G (grpCup2 χ₁ χ₂) ∧ (∀ g h,grpCup2 (fun t => xor (χ₁ t) (χ₁' t)) χ₂ g h = xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁' χ₂ g h)) ∧ (∀ g h,grpCup2 χ₁ (fun t => xor (χ₂ t) (χ₂' t)) g h = xor (grpCup2 χ₁ χ₂ g h) (grpCup2 χ₁ χ₂' g h)) ∧ Grp2Cohomologous2 G (grpCup2 χ₁ χ₂) (grpCup2 χ₂ χ₁) := by
  refine ⟨?_,?_,?_,?_⟩
  . intro x y z; simp only [grpCup2,h1 x y,h2 y z]; cases χ₁ x <;> cases χ₁ y <;> cases χ₂ y <;> cases χ₂ z <;> rfl
  . intro g h; simp only [grpCup2]; cases χ₁ g <;> cases χ₁' g <;> cases χ₂ h <;> rfl
  . intro g h; simp only [grpCup2]; cases χ₁ g <;> cases χ₂ h <;> cases χ₂' h <;> rfl
  . refine ⟨fun g => χ₁ g && χ₂ g,fun x y => ?_⟩; simp only [grpCup2,grpDelta2,h1 x y,h2 x y]; cases χ₁ x <;> cases χ₁ y <;> cases χ₂ x <;> cases χ₂ y <;> rfl
lemma Q2 (c : ℤ) : realSignChar c 1 = false := by
  first
  | rfl
  | simp [realSignChar]
  | (unfold realSignChar; rw [toAdd_one]; decide)
lemma Q3 (c : ℤ) : realSignChar c (Multiplicative.ofAdd (1 : ZMod 2)) = decide (c < 0) := by
  unfold realSignChar; rw [toAdd_ofAdd]; simp
lemma Q4 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  first
  | decide
  | rfl
lemma Q5 (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : (IsGrp2Coboundary2 (Multiplicative (ZMod 2)) (grpCup2 (realSignChar a) (realSignChar b)) ↔ hilbertSymZ Place.inf a b = 1) := by
  by_cases hF : a < 0 ∧ b < 0
  . have hH : hilbertSymZ Place.inf a b = -1 := by
      simp only [hilbertSymZ]; rw [if_pos hF]
    rw [hH]; constructor
    . rintro ⟨η,hη⟩; have e1 := hη 1 1; have Q8 := hη (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd (1 : ZMod 2)); simp only [grpCup2,grpDelta2] at e1 Q8; rw [Q4] at Q8; simp only [Q2,Q3,mul_one,decide_eq_true hF.1,decide_eq_true hF.2] at e1 Q8; cases hx : η 1 <;> cases hy : η (Multiplicative.ofAdd (1 : ZMod 2)) <;>
        simp [hx,hy] at e1 Q8
    . intro h; norm_num at h
  . have hH : hilbertSymZ Place.inf a b = 1 := by
      simp only [hilbertSymZ]; rw [if_neg hF]
    rw [hH]; refine ⟨fun _ => rfl,fun _ => ⟨fun _ => false,fun x y => ?_⟩⟩
    have hz : realSignChar a x = false ∨ realSignChar b y = false := by
      by_cases ha' : a < 0
      . right
        have hb' : ¬ b < 0 := fun hb' => hF ⟨ha',hb'⟩
        unfold realSignChar; simp [hb']
      . left; unfold realSignChar; simp [ha']
    rcases hz with hz | hz <;> simp [grpCup2,grpDelta2,hz]
def Q6 (u : ℤ) : ℤ := if u % 4 = 1 then 1 else -1
def Q7 (u : ℤ) : ℤ := if u % 8 = 1 ∨ u % 8 = 7 then 1 else -1
def Q8 (u w : ℤ) : ℤ := if Q6 u = -1 ∧ Q6 w = -1 then -1 else 1
lemma Q9 (u : ℤ) (hu : u % 2 = 1) : ZMod.χ₄ (u : ZMod 4) = Q6 u := by
  rw [ZMod.χ₄_int_eq_if_mod_four,if_neg (show ¬ (u % 2 = 0) by omega)]; rfl
lemma Q10 (u : ℤ) (hu : u % 2 = 1) : ZMod.χ₈ (u : ZMod 8) = Q7 u := by
  rw [ZMod.χ₈_int_eq_if_mod_eight,if_neg (show ¬ (u % 2 = 0) by omega)]; rfl
lemma Q11 (u : ℤ) : Q6 u = 1 ∨ Q6 u = -1 := by
  unfold Q6; split_ifs
  . left; rfl
  . right; rfl
lemma Q12 (u : ℤ) : Q7 u = 1 ∨ Q7 u = -1 := by
  unfold Q7; split_ifs
  . left; rfl
  . right; rfl
lemma Q13 (u w : ℤ) : Q8 u w = 1 ∨ Q8 u w = -1 := by
  unfold Q8; split_ifs
  . right; rfl
  . left; rfl
lemma Q14 (u w : ℤ) : Q8 u w = if Q6 w = -1 then Q6 u else 1 := by
  unfold Q8; rcases Q11 u with h | h <;> rcases Q11 w with h' | h' <;> simp [h,h']
lemma Q15 (u w : ℤ) : Q8 u w = Q8 w u := by
  unfold Q8; by_cases h : Q6 u = -1 ∧ Q6 w = -1
  . rw [if_pos h,if_pos ⟨h.2,h.1⟩]
  . rw [if_neg h,if_neg (fun h' => h ⟨h'.2,h'.1⟩)]
lemma Q16 (x : ℤ) (hx : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by omega
lemma Q17 (x : ℤ) (hx : x % 2 = 1) : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
lemma Q18 (x : ℤ) (hx : x % 2 = 1) : (x % 8 = 1 ∧ x % 4 = 1) ∨ (x % 8 = 3 ∧ x % 4 = 3) ∨ (x % 8 = 5 ∧ x % 4 = 1) ∨ (x % 8 = 7 ∧ x % 4 = 3) := by omega
lemma Q19 {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h; have := Int.eq_one_of_dvd_one (by positivity) h; exact hp.one_lt.ne' (by exact_mod_cast this)
lemma Q20 {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) : Q6 (u * v) = Q6 u * Q6 v := by
  have h := Int.mul_emod u v 4; have hu4 := Q16 u hu; have hv4 := Q16 v hv; unfold Q6; rcases hu4 with h1 | h1 <;> rcases hv4 with h2 | h2 <;> rw [h1,h2] at h <;>
    simp [h,h1,h2]
lemma Q21 {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) : Q7 (u * v) = Q7 u * Q7 v := by
  have h := Int.mul_emod u v 8; have hu8 := Q17 u hu; have hv8 := Q17 v hv; unfold Q7; rcases hu8 with h1 | h1 | h1 | h1 <;> rcases hv8 with h2 | h2 | h2 | h2 <;> rw [h1,h2] at h <;>
    simp [h,h1,h2]
lemma Q22 {u v w : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) : Q8 (u * v) w = Q8 u w * Q8 v w := by
  rw [Q14,Q14,Q14,Q20 hu hv]; split_ifs <;> ring
lemma Q23 {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
lemma Q24 {x : ℤ} (hx : x = 1 ∨ x = -1) (k : ℕ) : x ^ k = 1 ∨ x ^ k = -1 := by
  rcases hx with rfl | rfl
  . left; exact one_pow k
  . exact neg_one_pow_eq_or ℤ k
lemma Q25 {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num
lemma Q26 {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) : ∃ (k : ℕ) (u : ℤ),¬ (p : ℤ) ∣ u ∧ a = (p : ℤ) ^ k * u := by
  obtain ⟨e,n',hn',hn⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 ha) p hp.one_lt.ne'
  rcases Int.natAbs_eq a with h | h
  . refine ⟨e,n',fun hd => hn' (Int.natCast_dvd_natCast.1 hd),?_⟩; rw [h,hn,Nat.cast_mul,Nat.cast_pow]
  . refine ⟨e,-(n' : ℤ),fun hd => hn' (Int.natCast_dvd_natCast.1 (dvd_neg.1 hd)),?_⟩; rw [h,hn,Nat.cast_mul,Nat.cast_pow]; ring
lemma Q27 {p : ℕ} (hp : p.Prime) {a : ℤ} {k : ℕ} {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (h : a = (p : ℤ) ^ k * u) : a.natAbs.factorization p = k ∧ pFreePart p a = u := by
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hu (dvd_zero _)
  have hpk : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have habs : a.natAbs = p ^ k * u.natAbs := by
    rw [h,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  have hfk : a.natAbs.factorization p = k := by
    rw [habs,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Int.natAbs_ne_zero.2 hu0),Finsupp.add_apply,Nat.Prime.factorization_pow hp,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd (fun hd => hu (Int.ofNat_dvd_left.2 hd)),add_zero]
  refine ⟨hfk,?_⟩; unfold pFreePart; rw [hfk,h,Int.mul_ediv_cancel_left _ hpk]
lemma Q28 {p : ℕ} (hp : p.Prime) {u v : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hv : ¬ (p : ℤ) ∣ v) : ¬ (p : ℤ) ∣ u * v := by
  intro h; rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h' | h'
  . exact hu h'
  . exact hv h'
lemma Q29 {u : ℤ} (hu : ¬ ((2 : ℕ) : ℤ) ∣ u) : u % 2 = 1 := by
  have h : ¬ (2 : ℤ) ∣ u := by exact_mod_cast hu
  omega
lemma Q30 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a b : ℤ} {m n : ℕ} {u w : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hw : ¬ (p : ℤ) ∣ w) (ha : a = (p : ℤ) ^ m * u) (hb : b = (p : ℤ) ^ n * w) : hilbertSymZ (Place.fin p) a b = (-1) ^ (m * n * (p / 2)) * (@legendreSym p ⟨hp⟩ u) ^ n * (@legendreSym p ⟨hp⟩ w) ^ m := by
  obtain ⟨hm,hu'⟩ := Q27 hp hu ha; obtain ⟨hn,hw'⟩ := Q27 hp hw hb; simp only [hilbertSymZ,dif_pos hp,if_neg h2,hm,hn,hu',hw']
lemma Q31 {a b : ℤ} {m n : ℕ} {u w : ℤ} (hu : ¬ ((2 : ℕ) : ℤ) ∣ u) (hw : ¬ ((2 : ℕ) : ℤ) ∣ w) (ha : a = ((2 : ℕ) : ℤ) ^ m * u) (hb : b = ((2 : ℕ) : ℤ) ^ n * w) : hilbertSymZ (Place.fin 2) a b = Q8 u w * Q7 w ^ m * Q7 u ^ n := by
  obtain ⟨hm,hu'⟩ := Q27 Nat.prime_two hu ha; obtain ⟨hn,hw'⟩ := Q27 Nat.prime_two hw hb; simp only [hilbertSymZ,dif_pos Nat.prime_two,if_pos rfl,hm,hn,hu',hw']; rw [Q9 u (Q29 hu),Q9 w (Q29 hw),Q10 u (Q29 hu),Q10 w (Q29 hw)]; rfl
lemma Q32 {p : ℕ} (hp : ¬ p.Prime) (a b : ℤ) : hilbertSymZ (Place.fin p) a b = 1 := by
  simp only [hilbertSymZ,dif_neg hp]
lemma Q33 {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) : @legendreSym p ⟨hp⟩ u = 1 ∨ @legendreSym p ⟨hp⟩ u = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩; exact legendreSym.eq_one_or_neg_one p (fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).1 h))
lemma Q34 (v : Place) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSymZ v a b = 1 ∨ hilbertSymZ v a b = -1 := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]; split_ifs
    . right; rfl
    . left; rfl
  | fin p =>
    by_cases hp : p.Prime
    . obtain ⟨m,u,hu,rfl⟩ := Q26 hp ha; obtain ⟨n,w,hw,rfl⟩ := Q26 hp hb; by_cases h2 : p = 2
      . subst h2; rw [Q31 hu hw rfl rfl]; exact Q23 (Q23 (Q13 u w) (Q24 (Q12 w) m)) (Q24 (Q12 u) n)
      . rw [Q30 hp h2 hu hw rfl rfl]; exact Q23 (Q23 (Q24 (Or.inr rfl) _) (Q24 (Q33 hp hu) n))
          (Q24 (Q33 hp hw) m)
    . left; exact Q32 hp a b
lemma Q35 (v : Place) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSymZ v a b = hilbertSymZ v b a := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]; split_ifs <;> first | rfl | omega
  | fin p =>
    by_cases hp : p.Prime
    . obtain ⟨m,u,hu,rfl⟩ := Q26 hp ha; obtain ⟨n,w,hw,rfl⟩ := Q26 hp hb; by_cases h2 : p = 2
      . subst h2; rw [Q31 hu hw rfl rfl,Q31 hw hu rfl rfl,Q15]; ring
      . rw [Q30 hp h2 hu hw rfl rfl,Q30 hp h2 hw hu rfl rfl,Nat.mul_comm m n]; ring
    . rw [Q32 hp,Q32 hp]
lemma Q36 (v : Place) (a₁ a₂ b : ℤ) (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hb : b ≠ 0) : hilbertSymZ v (a₁ * a₂) b = hilbertSymZ v a₁ b * hilbertSymZ v a₂ b := by
  cases v with
  | inf =>
    simp only [hilbertSymZ]; have hm : a₁ * a₂ < 0 ↔ (0 < a₁ ∧ a₂ < 0 ∨ a₁ < 0 ∧ 0 < a₂) := mul_neg_iff; split_ifs <;> omega
  | fin p =>
    by_cases hp : p.Prime
    . obtain ⟨m₁,u₁,hu₁,rfl⟩ := Q26 hp h1; obtain ⟨m₂,u₂,hu₂,rfl⟩ := Q26 hp h2; obtain ⟨n,w,hw,rfl⟩ := Q26 hp hb; have hu : ¬ (p : ℤ) ∣ u₁ * u₂ := Q28 hp hu₁ hu₂
      have e : (p : ℤ) ^ m₁ * u₁ * ((p : ℤ) ^ m₂ * u₂) = (p : ℤ) ^ (m₁ + m₂) * (u₁ * u₂) := by
        ring
      by_cases hp2 : p = 2
      . subst hp2; rw [Q31 hu hw e rfl,Q31 hu₁ hw rfl rfl,Q31 hu₂ hw rfl rfl,Q22 (Q29 hu₁) (Q29 hu₂),Q21 (Q29 hu₁) (Q29 hu₂)]; ring
      . rw [Q30 hp hp2 hu hw e rfl,Q30 hp hp2 hu₁ hw rfl rfl,Q30 hp hp2 hu₂ hw rfl rfl]; rw [@legendreSym.mul p ⟨hp⟩ u₁ u₂]; ring
    . rw [Q32 hp,Q32 hp,Q32 hp,mul_one]
lemma Q37 (v : Place) (a b₁ b₂ : ℤ) (ha : a ≠ 0) (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0) : hilbertSymZ v a (b₁ * b₂) = hilbertSymZ v a b₁ * hilbertSymZ v a b₂ := by
  rw [Q35 v a _ ha (mul_ne_zero h1 h2),Q36 v b₁ b₂ a h1 h2 ha,Q35 v b₁ a h1 ha,Q35 v b₂ a h2 ha]
lemma Q38 {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  have h := Int.mul_emod a b 2; rw [ha,hb] at h; simpa using h
lemma Q39 {z : ℤ} (hz : z ≠ 0) : ∃ (k : ℕ) (t : ℤ),t % 2 = 1 ∧ z = 2 ^ k * t := by
  obtain ⟨k,t,ht,h⟩ := Q26 Nat.prime_two hz; exact ⟨k,t,Q29 ht,by rw [h,Nat.cast_ofNat]⟩
lemma Q40 {a b : ℤ} {m n : ℕ} {u w : ℤ} (hu : u % 2 = 1) (hw : w % 2 = 1) (ha : a = 2 ^ m * u) (hb : b = 2 ^ n * w) : hilbertSymZ (Place.fin 2) a b = Q8 u w * Q7 w ^ m * Q7 u ^ n :=
  Q31 (by rw [Nat.cast_ofNat]; omega) (by rw [Nat.cast_ofNat]; omega)
    (by rw [ha,Nat.cast_ofNat]) (by rw [hb,Nat.cast_ofNat])
lemma Q41 (u w : ℤ) (hu : u % 2 = 1) (hw : w % 2 = 1) : hilbertSymZ (Place.fin 2) u w = Q8 u w := by
  rw [Q40 (a := u) (b := w) (u := u) (w := w) (m := 0) (n := 0) hu hw (by ring) (by ring)]; simp
lemma Q42 {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : @legendreSym p ⟨hp⟩ (a * a) = 1 := by
  rw [@legendreSym.mul p ⟨hp⟩]; exact Q25 (Q33 hp ha)
lemma Q43 {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a - b) : @legendreSym p ⟨hp⟩ a = @legendreSym p ⟨hp⟩ b := by
  have hm : a % (p : ℤ) = b % (p : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)
  rw [@legendreSym.mod p ⟨hp⟩ a,@legendreSym.mod p ⟨hp⟩ b,hm]
lemma Q44 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {A B : ℤ} (hA : ¬ (p : ℤ) ∣ A) (hB : ¬ (p : ℤ) ∣ B) : hilbertSymZ (Place.fin p) A B = 1 := by
  rw [Q30 hp h2 hA hB (a := A) (b := B) (m := 0) (n := 0) (by ring) (by ring)]; simp
lemma Q45 {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ -1 := by
  rw [dvd_neg]; exact Q19 hp
lemma Q46 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : ¬ (p : ℤ) ∣ q := by
  intro h; exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (Int.natCast_dvd_natCast.1 h))
lemma Q47 {a b : ℤ} (hb : 0 < b) : hilbertSymZ Place.inf a b = 1 := by
  simp only [hilbertSymZ]; rw [if_neg (show ¬ (a < 0 ∧ b < 0) by omega)]
lemma Q48 : Q6 (-1) = -1 := by
  unfold Q6; norm_num
lemma Q49 : Q6 1 = 1 := by
  unfold Q6; norm_num
lemma Q50 : Q7 1 = 1 := by
  unfold Q7; norm_num
lemma Q51 (w : ℤ) : Q8 (-1) w = Q6 w := by
  rw [Q14,Q48]; rcases Q11 w with h | h <;> rw [h] <;> norm_num
lemma Q52 (w : ℤ) : Q8 1 w = 1 := by
  rw [Q14,Q49]; split_ifs <;> rfl
lemma Q53 (u : ℤ) : Q8 u u = Q6 u := by
  rw [Q14]; rcases Q11 u with h | h <;> rw [h] <;> norm_num
lemma Q54 (q : ℕ) (hq : q % 2 = 1) : ZMod.χ₄ (q : ZMod 4) = Q6 q := by
  rw [← Q9 (q : ℤ) (by omega),Int.cast_natCast]
lemma Q55 (q : ℕ) (hq : q % 2 = 1) : ZMod.χ₈ (q : ZMod 8) = Q7 q := by
  rw [← Q10 (q : ℤ) (by omega),Int.cast_natCast]
lemma Q56 (q : ℕ) (hq : q % 2 = 1) : Q6 q = (-1) ^ (q / 2) := by
  rw [← Q54 q hq,ZMod.χ₄_eq_neg_one_pow hq]
lemma Q57 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : hilbertSymZ (Place.fin p) (p : ℤ) b = @legendreSym p ⟨hp⟩ b := by
  have h1 := Q19 hp; rw [Q30 hp h2 h1 hb (a := (p : ℤ)) (b := b) (m := 1) (n := 0) (by ring) (by ring)]; simp
lemma Q58 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : hilbertSymZ (Place.fin p) a (p : ℤ) = @legendreSym p ⟨hp⟩ a := by
  have h1 := Q19 hp; rw [Q30 hp h2 ha h1 (a := a) (b := (p : ℤ)) (m := 0) (n := 1) (by ring) (by ring)]; simp
lemma Q59 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : hilbertSymZ (Place.fin p) (p : ℤ) (p : ℤ) = (-1) ^ (p / 2) := by
  have h1 := Q19 hp; rw [Q30 hp h2 h1 h1 (a := (p : ℤ)) (b := (p : ℤ)) (m := 1) (n := 1) (by ring) (by ring)]; simp [@legendreSym.at_one p ⟨hp⟩]
lemma Q60 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : q % 2 = 1 :=
  hq.eq_two_or_odd.resolve_left h2
lemma Q61 (v : Place) (g A B : ℤ) (hg : g ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) : hilbertSymZ v (g * g * A) B = hilbertSymZ v A B := by
  rw [Q36 v (g * g) A B (mul_ne_zero hg hg) hA hB,Q36 v g g B hg hg hB,Q25 (Q34 v g B hg hB),one_mul]
lemma Q62 (v : Place) (A g B : ℤ) (hA : A ≠ 0) (hg : g ≠ 0) (hB : B ≠ 0) : hilbertSymZ v A (g * g * B) = hilbertSymZ v A B := by
  rw [Q35 v A _ hA (mul_ne_zero (mul_ne_zero hg hg) hB),Q61 v g B A hg hB hA,Q35 v B A hB hA]
lemma Q63 (x y z : ℤ) (hC : x + y = z) : hilbertSymZ Place.inf (x * z) (y * z) = 1 := by
  simp only [hilbertSymZ]; apply if_neg; rintro ⟨h1,h2⟩
  have e : x * z + y * z = z * z := by rw [← hC]; ring
  nlinarith [mul_self_nonneg z]
lemma Q64 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {x y z : ℤ} (hx : x ≠ 0) (hC : x + y = z) (hpx : (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : ¬ (p : ℤ) ∣ z) : hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  obtain ⟨k,u,hu,rfl⟩ := Q26 hp hx; have huz : ¬ (p : ℤ) ∣ u * z := Q28 hp hu hpz; have hyz : ¬ (p : ℤ) ∣ y * z := Q28 hp hpy hpz; rw [Q30 hp h2 huz hyz (a := (p : ℤ) ^ k * u * z) (b := y * z) (m := k) (n := 0) (by ring) (by ring)]
  have hL : @legendreSym p ⟨hp⟩ (y * z) = 1 := by
    rw [Q43 hp (a := y * z) (b := z * z) ?_]
    . exact Q42 hp hpz
    . have e : y * z - z * z = -((p : ℤ) ^ k * u) * z := by rw [← hC]; ring
      rw [e]; exact Dvd.dvd.mul_right (dvd_neg.2 hpx) z
  rw [hL]; simp
lemma Q65 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {x y z : ℤ} (hz : z ≠ 0) (hC : x + y = z) (hpx : ¬ (p : ℤ) ∣ x) (hpy : ¬ (p : ℤ) ∣ y) (hpz : (p : ℤ) ∣ z) : hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  obtain ⟨k,t,ht,rfl⟩ := Q26 hp hz
  have hk : k ≠ 0 := by
    rintro rfl; rw [pow_zero,one_mul] at hpz; exact ht hpz
  have hxt : ¬ (p : ℤ) ∣ x * t := Q28 hp hpx ht; have hyt : ¬ (p : ℤ) ∣ y * t := Q28 hp hpy ht; rw [Q30 hp h2 hxt hyt (a := x * ((p : ℤ) ^ k * t)) (b := y * ((p : ℤ) ^ k * t)) (m := k) (n := k) (by ring) (by ring)]
  have hU : @legendreSym p ⟨hp⟩ (x * t) * @legendreSym p ⟨hp⟩ (y * t) = (-1) ^ (p / 2) := by
    rw [← @legendreSym.mul p ⟨hp⟩,Q43 hp (a := x * t * (y * t)) (b := -1 * (y * t * (y * t))) ?_,@legendreSym.mul p ⟨hp⟩,Q42 hp hyt,mul_one]
    . haveI : Fact p.Prime := ⟨hp⟩; rw [legendreSym.at_neg_one h2,ZMod.χ₄_eq_neg_one_pow (hp.eq_two_or_odd.resolve_left h2)]
    . have e : x * t * (y * t) - -1 * (y * t * (y * t)) = y * t * t * (x + y) := by ring
      rw [e,hC]; exact Dvd.dvd.mul_left (dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) hk) t) _
  rw [mul_assoc,← mul_pow,hU,← pow_mul,← pow_add,
    show k * k * (p / 2) + p / 2 * k = p / 2 * (k * (k + 1)) by ring]
  exact ((Nat.even_mul_succ_self k).mul_left (p / 2)).neg_one_pow
lemma Q66 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hC : x + y = z) (hI : Int.gcd x y = 1) : hilbertSymZ (Place.fin p) (x * z) (y * z) = 1 := by
  have nxy : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := by
    rintro ⟨h1,h1'⟩; have h := Int.dvd_gcd h1 h1'; rw [hI,Nat.dvd_one] at h; exact hp.one_lt.ne' h
  by_cases hpx : (p : ℤ) ∣ x
  . have hpy : ¬ (p : ℤ) ∣ y := fun h => nxy ⟨hpx,h⟩
    have hpz : ¬ (p : ℤ) ∣ z := by
      intro h; apply hpy
      have e : y = z - x := by linarith
      rw [e]; exact dvd_sub h hpx
    exact Q64 hp h2 hx hC hpx hpy hpz
  . by_cases hpy : (p : ℤ) ∣ y
    . have hpz : ¬ (p : ℤ) ∣ z := by
        intro h; apply hpx
        have e : x = z - y := by linarith
        rw [e]; exact dvd_sub h hpy
      rw [Q35 _ _ _ (mul_ne_zero hx hz) (mul_ne_zero hy hz)]; exact Q64 hp h2 hy (by linarith) hpy hpx hpz
    . by_cases hpz : (p : ℤ) ∣ z
      . exact Q65 hp h2 hz hC hpx hpy hpz
      . exact Q44 hp h2 (Q28 hp hpx hpz) (Q28 hp hpy hpz)
lemma Q67 (x y t : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (ht : t % 2 = 1) (h : x + y = 2 * t) : (if Q6 y * Q6 t = -1 then Q6 x * Q6 t else 1) * (Q7 x * Q7 y) = 1 := by
  have hx8 := Q18 x hx; have hy8 := Q18 y hy; have ht8 := Q18 t ht; unfold Q6 Q7; rcases hx8 with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩ <;>
  rcases hy8 with ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ <;>
  rcases ht8 with ⟨d1,d2⟩ | ⟨d1,d2⟩ | ⟨d1,d2⟩ | ⟨d1,d2⟩ <;>
  first
  | omega
  | (simp only [a1,a2,b1,b2,d1,d2]; norm_num)
lemma Q68 (x y t : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (h : (4 : ℤ) ∣ x + y) : (if Q6 y * Q6 t = -1 then Q6 x * Q6 t else 1) = 1 := by
  have hx4 := Q16 x hx; have hy4 := Q16 y hy; rcases Q11 t with ht | ht <;> rw [ht] <;> unfold Q6 <;>
  rcases hx4 with a1 | a1 <;> rcases hy4 with b1 | b1 <;>
  first
  | omega
  | (simp only [a1,b1]; norm_num)
lemma Q69 (x y : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) (h : (8 : ℤ) ∣ x + y) : Q7 x * Q7 y = 1 := by
  have hx8 := Q17 x hx; have hy8 := Q17 y hy; unfold Q7; rcases hx8 with a1 | a1 | a1 | a1 <;> rcases hy8 with b1 | b1 | b1 | b1 <;>
  first
  | omega
  | (simp only [a1,b1]; norm_num)
lemma Q70 (y s z : ℤ) (hy : y % 2 = 1) (hs : s % 2 = 1) (hz : z % 2 = 1) (h : z = y + 2 * s) : (if Q6 y * Q6 z = -1 then Q6 s * Q6 z else 1) * (Q7 y * Q7 z) = 1 := by
  have hy8 := Q18 y hy; have hs8 := Q18 s hs; have hz8 := Q18 z hz; unfold Q6 Q7; rcases hy8 with ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩ | ⟨a1,a2⟩ <;>
  rcases hs8 with ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ | ⟨b1,b2⟩ <;>
  rcases hz8 with ⟨d1,d2⟩ | ⟨d1,d2⟩ | ⟨d1,d2⟩ | ⟨d1,d2⟩ <;>
  first
  | omega
  | (simp only [a1,a2,b1,b2,d1,d2]; norm_num)
lemma Q71 (y z : ℤ) (hy : y % 2 = 1) (hz : z % 2 = 1) (h : (4 : ℤ) ∣ z - y) : Q6 y * Q6 z = 1 := by
  have hy4 := Q16 y hy; have hz4 := Q16 z hz; unfold Q6; rcases hy4 with a1 | a1 <;> rcases hz4 with b1 | b1 <;>
  first
  | omega
  | (simp only [a1,b1]; norm_num)
lemma Q72 (y z : ℤ) (hy : y % 2 = 1) (hz : z % 2 = 1) (h : (8 : ℤ) ∣ z - y) : Q7 y * Q7 z = 1 := by
  have hy8 := Q17 y hy; have hz8 := Q17 z hz; unfold Q7; rcases hy8 with a1 | a1 | a1 | a1 <;> rcases hz8 with b1 | b1 | b1 | b1 <;>
  first
  | omega
  | (simp only [a1,b1]; norm_num)
lemma Q73 {k j : ℕ} (h : j ≤ k) : (2 : ℤ) ^ j ∣ 2 ^ k := pow_dvd_pow 2 h
lemma Q74 {x y z : ℤ} (hz : z ≠ 0) (hC : x + y = z) (hx : x % 2 = 1) (hy : y % 2 = 1) : hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  obtain ⟨k,t,ht,rfl⟩ := Q39 hz
  have hk : k ≠ 0 := by
    rintro rfl; rw [pow_zero,one_mul] at hC; omega
  rw [Q40 (a := x * (2 ^ k * t)) (b := y * (2 ^ k * t)) (u := x * t) (w := y * t) (m := k) (n := k) (Q38 hx ht) (Q38 hy ht) (by ring) (by ring)]; rw [Q14,Q20 hx ht,Q20 hy ht,Q21 hy ht,Q21 hx ht]
  have hsq : (Q7 y * Q7 t) ^ k * (Q7 x * Q7 t) ^ k = (Q7 x * Q7 y) ^ k := by
    rw [← mul_pow,show Q7 y * Q7 t * (Q7 x * Q7 t) = Q7 x * Q7 y * (Q7 t * Q7 t) by ring,
      Q25 (Q12 t),mul_one]
  rw [mul_assoc,hsq]; rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  . rw [pow_one]; rw [pow_one] at hC; exact Q67 x y t hx hy ht hC
  . have h4 : (4 : ℤ) ∣ x + y := ⟨t,by rw [hC]; norm_num⟩; rw [Q68 x y t hx hy h4,one_mul,pow_two,Q25 (Q23 (Q12 x) (Q12 y))]
  . have h8 : (8 : ℤ) ∣ x + y := by
      rw [hC]; exact Dvd.dvd.mul_right (by simpa using Q73 hk3) t
    have h4 : (4 : ℤ) ∣ x + y := dvd_trans ⟨2,by norm_num⟩ h8; rw [Q68 x y t hx hy h4,one_mul,Q69 x y hx hy h8,one_pow]
lemma Q75 {x y z : ℤ} (hx : x ≠ 0) (hC : x + y = z) (hy : y % 2 = 1) (hz : z % 2 = 1) : hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  obtain ⟨k,s,hs,rfl⟩ := Q39 hx
  have hk : k ≠ 0 := by
    rintro rfl; rw [pow_zero,one_mul] at hC; omega
  rw [Q40 (a := 2 ^ k * s * z) (b := y * z) (u := s * z) (w := y * z) (m := k) (n := 0) (Q38 hs hz) (Q38 hy hz) (by ring) (by ring)]; rw [pow_zero,mul_one,Q14,Q20 hs hz,Q20 hy hz,Q21 hy hz]; rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  . rw [pow_one]; rw [pow_one] at hC; exact Q70 y s z hy hs hz (by linarith)
  . have e : z - y = 2 ^ k * s := by linarith
    have h4 : (4 : ℤ) ∣ z - y := by
      rw [e]; exact Dvd.dvd.mul_right (by simpa using Q73 hk2) s
    rw [Q71 y z hy hz h4,if_neg (show (1 : ℤ) ≠ -1 by norm_num),one_mul]; rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
    . rw [pow_two,Q25 (Q23 (Q12 y) (Q12 z))]
    . have h8 : (8 : ℤ) ∣ z - y := by
        rw [e]; exact Dvd.dvd.mul_right (by simpa using Q73 hk3) s
      rw [Q72 y z hy hz h8,one_pow]
lemma Q76 {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hC : x + y = z) (hI : Int.gcd x y = 1) : hilbertSymZ (Place.fin 2) (x * z) (y * z) = 1 := by
  have n2 : ¬ ((2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y) := by
    rintro ⟨h1,h1'⟩; have h := Int.dvd_gcd (a := x) (b := y) (c := 2) (by exact_mod_cast h1) (by exact_mod_cast h1'); rw [hI] at h; omega
  by_cases h2x : x % 2 = 0
  . exact Q75 hx hC (by omega) (by omega)
  . by_cases h2y : y % 2 = 0
    . rw [Q35 _ _ _ (mul_ne_zero hx hz) (mul_ne_zero hy hz)]; exact Q75 hy (by linarith) (by omega) (by omega)
    . exact Q74 hz hC (by omega) (by omega)
lemma Q77 (v : Place) (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hC : x + y = z) : hilbertSymZ v (x * z) (y * z) = 1 := by
  obtain ⟨g,x',y',hg,hI,rfl,rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx); subst hC
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hx' : x' ≠ 0 := by
    rintro rfl; simp at hx
  have hy' : y' ≠ 0 := by
    rintro rfl; simp at hy
  have hz' : x' + y' ≠ 0 := by
    intro h; apply hz; rw [← add_mul,h,zero_mul]
  rw [show x' * (g : ℤ) * (x' * g + y' * g) = g * g * (x' * (x' + y')) by ring,
    show y' * (g : ℤ) * (x' * g + y' * g) = g * g * (y' * (x' + y')) by ring,
    Q61 v g _ _ hg0 (mul_ne_zero hx' hz') (mul_ne_zero (mul_ne_zero hg0 hg0) (mul_ne_zero hy' hz')),
    Q62 v _ g _ (mul_ne_zero hx' hz') hg0 (mul_ne_zero hy' hz')]
  cases v with
  | inf => exact Q63 x' y' (x' + y') rfl
  | fin p =>
    by_cases hp : p.Prime
    . by_cases h2 : p = 2
      . subst h2; exact Q76 hx' hy' hz' rfl hI
      . exact Q66 hp h2 hx' hy' hz' rfl hI
    . exact Q32 hp _ _
noncomputable def Q78 (P : Finset ℕ) (a b : ℤ) : ℤ :=
  hilbertSymZ Place.inf a b * ∏ p ∈ P,hilbertSymZ (Place.fin p) a b
lemma Q79 (P : Finset ℕ) (a₁ a₂ b : ℤ) (h1 : a₁ ≠ 0) (h2 : a₂ ≠ 0) (hb : b ≠ 0) : Q78 P (a₁ * a₂) b = Q78 P a₁ b * Q78 P a₂ b := by
  unfold Q78; rw [Q36 Place.inf a₁ a₂ b h1 h2 hb,Finset.prod_congr rfl (fun p _ => Q36 (Place.fin p) a₁ a₂ b h1 h2 hb),Finset.prod_mul_distrib]; ring
lemma Q80 (P : Finset ℕ) (a b₁ b₂ : ℤ) (ha : a ≠ 0) (h1 : b₁ ≠ 0) (h2 : b₂ ≠ 0) : Q78 P a (b₁ * b₂) = Q78 P a b₁ * Q78 P a b₂ := by
  unfold Q78; rw [Q37 Place.inf a b₁ b₂ ha h1 h2,Finset.prod_congr rfl (fun p _ => Q37 (Place.fin p) a b₁ b₂ ha h1 h2),Finset.prod_mul_distrib]; ring
lemma Q81 (P : Finset ℕ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : Q78 P a b = Q78 P b a := by
  unfold Q78; rw [Q35 Place.inf a b ha hb,Finset.prod_congr rfl (fun p _ => Q35 (Place.fin p) a b ha hb)]
lemma Q82 (v : Place) (b : ℤ) (hb : b ≠ 0) : hilbertSymZ v 1 b = 1 := by
  rcases Q34 v 1 b one_ne_zero hb with h | h
  . exact h
  . have e := Q36 v 1 1 b one_ne_zero one_ne_zero hb; rw [mul_one,h] at e; norm_num at e
lemma Q83 (P : Finset ℕ) (b : ℤ) (hb : b ≠ 0) : Q78 P 1 b = 1 := by
  unfold Q78; rw [Q82 Place.inf b hb,Finset.prod_eq_one (fun p _ => Q82 (Place.fin p) b hb),mul_one]
lemma Q84 (M : ℤ → Prop) (h1 : M 1) (hG : M (-1)) (hp : ∀ q : ℕ,q.Prime → M q) (hV : ∀ a b : ℤ,a ≠ 0 → b ≠ 0 → M a → M b → M (a * b)) : ∀ a : ℤ,a ≠ 0 → M a := by
  have hW : ∀ n : ℕ,n ≠ 0 → M (n : ℤ) := by
    intro n; induction n using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _; rw [Nat.cast_one]; exact h1
    | prime p hp' => intro _; exact hp p hp'
    | mul a b iha ihb =>
      intro hF
      have ha : a ≠ 0 := fun h => hF (by rw [h,zero_mul])
      have hb : b ≠ 0 := fun h => hF (by rw [h,mul_zero])
      rw [Nat.cast_mul]; exact hV a b (by exact_mod_cast ha) (by exact_mod_cast hb) (iha ha) (ihb hb)
  intro a ha; rcases Int.natAbs_eq a with h | h
  . rw [h]; exact hW _ (Int.natAbs_ne_zero.2 ha)
  . rw [h,show -((a.natAbs : ℕ) : ℤ) = -1 * (a.natAbs : ℤ) by ring]; exact hV _ _ (by norm_num) (by exact_mod_cast Int.natAbs_ne_zero.2 ha) hG
      (hW _ (Int.natAbs_ne_zero.2 ha))
def Q85 (P : Finset ℕ) (a : ℤ) : Prop := ∀ p ∈ a.natAbs.primeFactors,p ∈ P
lemma Q86 {P : Finset ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Q85 P (a * b)) : Q85 P a := by
  intro p hp; apply h; rw [Nat.mem_primeFactors] at hp ⊢; refine ⟨hp.1,?_,?_⟩
  . rw [Int.natAbs_mul]; exact dvd_mul_of_dvd_left hp.2.1 _
  . rw [Int.natAbs_mul]; exact mul_ne_zero (Int.natAbs_ne_zero.2 ha) (Int.natAbs_ne_zero.2 hb)
lemma Q87 {P : Finset ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (h : Q85 P (a * b)) : Q85 P b := by
  rw [mul_comm] at h; exact Q86 hb ha h
lemma Q88 {P : Finset ℕ} {q : ℕ} (hq : q.Prime) (h : Q85 P (q : ℤ)) : q ∈ P := by
  apply h; rw [Int.natAbs_natCast,Nat.mem_primeFactors]; exact ⟨hq,dvd_rfl,hq.ne_zero⟩
lemma Q89 (P S : Finset ℕ) (a b : ℤ) (hS : S ⊆ P) (h2 : 2 ∈ S) (hX : ∀ p : ℕ,p.Prime → p ∉ S → ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b) : ∏ p ∈ P,hilbertSymZ (Place.fin p) a b = ∏ p ∈ S,hilbertSymZ (Place.fin p) a b := by
  refine (Finset.prod_subset hS ?_).symm; intro p _ hE; by_cases hp : p.Prime
  . have hp2 : p ≠ 2 := fun h => hE (by rw [h]; exact h2)
    exact Q44 hp hp2 (hX p hp hE).1 (hX p hp hE).2
  . exact Q32 hp a b
lemma Q90 (q r : ℕ) (hq : q % 2 = 1) (hr : r % 2 = 1) : Q8 q r = (-1) ^ (q / 2 * (r / 2)) := by
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
  unfold Q8 Q6; rcases hq4 with h1 | h1
  . have hev : Even (q / 2 * (r / 2)) := (Nat.even_iff.2 (by omega)).mul_right _
    have h1' : (q : ℤ) % 4 = 1 := by omega
    rw [hev.neg_one_pow,h1']; norm_num
  . rcases hr4 with h2 | h2
    . have hev : Even (q / 2 * (r / 2)) := (Nat.even_iff.2 (by omega)).mul_left _
      have h2' : (r : ℤ) % 4 = 1 := by omega
      rw [hev.neg_one_pow,h2']; norm_num
    . have hod : Odd (q / 2 * (r / 2)) := (Nat.odd_iff.2 (by omega)).mul (Nat.odd_iff.2 (by omega))
      have h1' : (q : ℤ) % 4 = 3 := by omega
      have h2' : (r : ℤ) % 4 = 3 := by omega
      rw [hod.neg_one_pow,h1',h2']; norm_num
lemma Q91 {P : Finset ℕ} {q : ℕ} (h2 : 2 ∈ P) (hN : q ∈ P) : ({2,q} : Finset ℕ) ⊆ P := by
  intro x hx; rw [Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl | rfl
  . exact h2
  . exact hN
lemma Q92 (P : Finset ℕ) (h2 : 2 ∈ P) : Q78 P (-1) (-1) = 1 := by
  unfold Q78; rw [Q89 P {2} (-1) (-1) (Finset.singleton_subset_iff.2 h2) (Finset.mem_singleton_self 2) (fun p hp _ => ⟨Q45 hp,Q45 hp⟩),Finset.prod_singleton,Q41 (-1) (-1) (by norm_num) (by norm_num),Q51,Q48]; simp [hilbertSymZ]
lemma Q93 (P : Finset ℕ) (h2 : 2 ∈ P) : Q78 P (-1) 2 = 1 := by
  unfold Q78; rw [Q89 P {2} (-1) 2 (Finset.singleton_subset_iff.2 h2) (Finset.mem_singleton_self 2)
    (fun p hp hE => ⟨Q45 hp,by
      have := Q46 hp Nat.prime_two (fun h => hE (by rw [h]; exact Finset.mem_singleton_self 2)); exact_mod_cast this⟩),Finset.prod_singleton,
    Q40 (a := -1) (b := 2) (u := -1) (w := 1) (m := 0) (n := 1) (by norm_num) (by norm_num)
      (by ring) (by ring),Q47 (by norm_num)]
  simp [Q8,Q6,Q7]
lemma Q94 (P : Finset ℕ) (h2 : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : q ∈ P) : Q78 P (-1) q = 1 := by
  have hS := Q91 h2 hN; have hD := Q60 hq hq2; unfold Q78; rw [Q89 P {2,q} (-1) q hS (Finset.mem_insert_self 2 _)
    (fun p hp hE => ⟨Q45 hp,Q46 hp hq (fun h => hE (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))⟩),
    Finset.prod_pair (Ne.symm hq2),
    Q41 (-1) q (by norm_num) (by omega),Q51,
    Q58 hq hq2 (Q45 hq),Q47 (by exact_mod_cast hq.pos)]
  haveI : Fact q.Prime := ⟨hq⟩; rw [legendreSym.at_neg_one hq2,Q54 q hD]; simp only [pow_zero,mul_one,one_mul]; exact Q25 (Q11 _)
lemma Q95 (P : Finset ℕ) (h2 : 2 ∈ P) : Q78 P 2 2 = 1 := by
  unfold Q78; rw [Q89 P {2} 2 2 (Finset.singleton_subset_iff.2 h2) (Finset.mem_singleton_self 2)
    (fun p hp hE => by
      have := Q46 hp Nat.prime_two (fun h => hE (by rw [h]; exact Finset.mem_singleton_self 2))
      have this' : ¬ (p : ℤ) ∣ 2 := by exact_mod_cast this
      exact ⟨this',this'⟩),Finset.prod_singleton,
    Q40 (a := 2) (b := 2) (u := 1) (w := 1) (m := 1) (n := 1) (by norm_num) (by norm_num)
      (by ring) (by ring),Q47 (by norm_num)]
  simp [Q8,Q6,Q7]
lemma Q96 (P : Finset ℕ) (h2 : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : q ∈ P) : Q78 P 2 q = 1 := by
  have hS := Q91 h2 hN; have hD := Q60 hq hq2
  have h2q : ¬ (q : ℤ) ∣ 2 := by
    have := Q46 hq Nat.prime_two hq2; exact_mod_cast this
  unfold Q78; rw [Q89 P {2,q} 2 q hS (Finset.mem_insert_self 2 _)
    (fun p hp hE => ⟨by
      have := Q46 hp Nat.prime_two (fun h => hE (by rw [h]; exact Finset.mem_insert_self 2 _))
      exact_mod_cast this,Q46 hp hq (fun h => hE (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))⟩),
    Finset.prod_pair (Ne.symm hq2),
    Q40 (a := 2) (b := q) (u := 1) (w := q) (m := 1) (n := 0) (by norm_num) (by omega)
      (by ring) (by ring),Q52,
    Q58 hq hq2 h2q,Q47 (by exact_mod_cast hq.pos)]
  haveI : Fact q.Prime := ⟨hq⟩; rw [legendreSym.at_two hq2,Q55 q hD]; simp only [pow_zero,pow_one,mul_one,one_mul]; exact Q25 (Q12 _)
lemma Q97 (P : Finset ℕ) (h2 : 2 ∈ P) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : q ∈ P) : Q78 P q q = 1 := by
  have hS := Q91 h2 hN; have hD := Q60 hq hq2
  have hn : ∀ p : ℕ,p.Prime → p ∉ ({2,q} : Finset ℕ) → ¬ (p : ℤ) ∣ q := fun p hp hE =>
    Q46 hp hq (fun h => hE (by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
  unfold Q78; rw [Q89 P {2,q} q q hS (Finset.mem_insert_self 2 _) (fun p hp hE => ⟨hn p hp hE,hn p hp hE⟩),Finset.prod_pair (Ne.symm hq2),Q41 q q (by omega) (by omega),Q53,Q59 hq hq2,← Q56 q hD,Q47 (by exact_mod_cast hq.pos)]; simp only [pow_zero,mul_one,one_mul]; exact Q25 (Q11 _)
lemma Q98 (P : Finset ℕ) (h2 : 2 ∈ P) {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∈ P) (hQ : q ≠ r) : Q78 P q r = 1 := by
  have hS : ({2,q,r} : Finset ℕ) ⊆ P := by
    intro x hx; rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    . exact h2
    . exact hN
    . exact hrP
  have hqo := Q60 hq hq2; have hro := Q60 hr hr2; have hn : ∀ p : ℕ,p.Prime → p ∉ ({2,q,r} : Finset ℕ) → ¬ (p : ℤ) ∣ q ∧ ¬ (p : ℤ) ∣ r :=
    fun p hp hE => ⟨Q46 hp hq (fun h => hE (by simp [h])),Q46 hp hr (fun h => hE (by simp [h]))⟩
  unfold Q78; rw [Q89 P {2,q,r} q r hS (Finset.mem_insert_self 2 _) hn,Finset.prod_insert (by simp [Ne.symm hq2,Ne.symm hr2]),Finset.prod_pair hQ,Q41 q r (by omega) (by omega),Q90 q r hqo hro,Q57 hq hq2 (Q46 hq hr hQ),Q58 hr hr2 (Q46 hr hq (Ne.symm hQ)),Q47 (by exact_mod_cast hr.pos)]; have qr := @legendreSym.quadratic_reciprocity q r ⟨hq⟩ ⟨hr⟩ hq2 hr2 hQ; simp only [pow_zero,mul_one,one_mul]; rw [mul_comm (@legendreSym q ⟨hq⟩ r),qr,← pow_add,← two_mul,pow_mul]; norm_num
lemma Q99 (b : ℤ) (hb : b = -1 ∨ ∃ r : ℕ,r.Prime ∧ b = r) : ∀ a : ℤ,a ≠ 0 → ∀ P : Finset ℕ,2 ∈ P → Q85 P a → Q85 P b → Q78 P a b = 1 := by
  have hb0 : b ≠ 0 := by
    rcases hb with rfl | ⟨r,hr,rfl⟩
    . norm_num
    . exact_mod_cast hr.ne_zero
  refine Q84 (fun a => ∀ P : Finset ℕ,2 ∈ P → Q85 P a → Q85 P b → Q78 P a b = 1) ?_ ?_ ?_ ?_
  . intro P _ _ _; exact Q83 P b hb0
  . intro P h2 _ hPb; rcases hb with rfl | ⟨r,hr,rfl⟩
    . exact Q92 P h2
    . by_cases hr2 : r = 2
      . subst hr2; exact Q93 P h2
      . exact Q94 P h2 hr hr2 (Q88 hr hPb)
  . intro q hq P h2 hPa hPb; rcases hb with rfl | ⟨r,hr,rfl⟩
    . rw [Q81 P (q : ℤ) (-1) (by exact_mod_cast hq.ne_zero) (by norm_num)]; by_cases hq2 : q = 2
      . subst hq2; exact Q93 P h2
      . exact Q94 P h2 hq hq2 (Q88 hq hPa)
    . by_cases hq2 : q = 2
      . subst hq2; by_cases hr2 : r = 2
        . subst hr2; exact Q95 P h2
        . exact Q96 P h2 hr hr2 (Q88 hr hPb)
      . by_cases hr2 : r = 2
        . subst hr2; rw [Q81 P (q : ℤ) ((2 : ℕ) : ℤ) (by exact_mod_cast hq.ne_zero) (by norm_num)]; exact Q96 P h2 hq hq2 (Q88 hq hPa)
        . by_cases hQ : q = r
          . subst hQ; exact Q97 P h2 hq hq2 (Q88 hq hPa)
          . exact Q98 P h2 hq hq2 (Q88 hq hPa) hr hr2 (Q88 hr hPb) hQ
  . intro a₁ a₂ h1 h2 ih1 ih2 P hP2 hPa hPb; rw [Q79 P a₁ a₂ b h1 h2 hb0,ih1 P hP2 (Q86 h1 h2 hPa) hPb,ih2 P hP2 (Q87 h1 h2 hPa) hPb,one_mul]
lemma Q100 (a b : ℤ) (P : Finset ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (h2 : 2 ∈ P) (hPa : ∀ p ∈ a.natAbs.primeFactors,p ∈ P) (hPb : ∀ p ∈ b.natAbs.primeFactors,p ∈ P) : hilbertSymZ Place.inf a b * ∏ p ∈ P,hilbertSymZ (Place.fin p) a b = 1 := by
  show Q78 P a b = 1; revert hPb; revert P; refine Q84 (fun b => ∀ P : Finset ℕ,2 ∈ P → Q85 P a → Q85 P b → Q78 P a b = 1) ?_ ?_ ?_ ?_ b hb
  . intro P _ _ _; rw [Q81 P a 1 ha one_ne_zero]; exact Q83 P a ha
  . intro P h2 hPa hPb; exact Q99 (-1) (Or.inl rfl) a ha P h2 hPa hPb
  . intro q hq P h2 hPa hPb; exact Q99 q (Or.inr ⟨q,hq,rfl⟩) a ha P h2 hPa hPb
  . intro b₁ b₂ h1 h2 ih1 ih2 P hP2 hPa hPb; rw [Q80 P a b₁ b₂ ha h1 h2,ih1 P hP2 hPa (Q86 h1 h2 hPb),ih2 P hP2 hPa (Q87 h1 h2 hPb),one_mul]
lemma Q101 (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : ∃ (s_inf : Bool) (S : Finset ℕ),(∀ p ∈ S,Nat.Prime p) ∧ (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = ε := by
  rcases hε with rfl | rfl
  . exact ⟨false,∅,by simp,by simp⟩
  . exact ⟨true,∅,by simp,by simp⟩
lemma Q102 {p : ℕ} (hp : p.Prime) : ∀ n : ℕ,n ≠ 0 → (∀ q : ℕ,q.Prime → q ∣ n → @legendreSym p ⟨hp⟩ q = 1) → @legendreSym p ⟨hp⟩ n = 1 := by
  intro n; induction n using Nat.recOnMul with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; rw [Nat.cast_one]; exact @legendreSym.at_one p ⟨hp⟩
  | prime q hq => intro _ h; exact h q hq dvd_rfl
  | mul a b iha ihb =>
    intro hF h
    have ha : a ≠ 0 := fun h' => hF (by rw [h',zero_mul])
    have hb : b ≠ 0 := fun h' => hF (by rw [h',mul_zero])
    rw [Nat.cast_mul,@legendreSym.mul p ⟨hp⟩,iha ha (fun q hq hqa => h q hq (dvd_mul_of_dvd_left hqa b)),ihb hb (fun q hq hqb => h q hq (dvd_mul_of_dvd_right hqb a)),mul_one]
lemma Q103 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ∃ q : ℕ,q.Prime ∧ q < p ∧ @legendreSym p ⟨hp⟩ q = -1 := by
  haveI : Fact p.Prime := ⟨hp⟩; haveI : NeZero p := ⟨hp.ne_zero⟩; obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact h2)
  have ha0 : a ≠ 0 := by
    rintro rfl; exact ha ⟨0,by ring⟩
  have hnp : a.val < p := ZMod.val_lt a
  have hn0 : a.val ≠ 0 := fun h => ha0 ((ZMod.val_eq_zero a).1 h)
  have hL : legendreSym p (a.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff',ZMod.natCast_zmod_val]; exact ha
  by_contra hY; push_neg at hY
  have hall : ∀ q : ℕ,q.Prime → q ∣ a.val → @legendreSym p ⟨hp⟩ q = 1 := by
    intro q hq hqn; have hO : q < p := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn) hnp
    have hnd : ¬ (p : ℤ) ∣ q := fun h =>
      absurd (Nat.le_of_dvd hq.pos (Int.natCast_dvd_natCast.1 h)) (not_le.2 hO)
    rcases Q33 hp hnd with h | h
    . exact h
    . exact absurd h (hY q hq hO)
  have h1 := Q102 hp a.val hn0 hall; rw [h1] at hL; norm_num at hL
noncomputable def Q104 (L : List (ℤ × ℤ)) : ℤ :=
  (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod
noncomputable def Q105 (r : ℕ) (L : List (ℤ × ℤ)) : ℤ :=
  (L.map fun ab => hilbertSymZ (Place.fin r) ab.1 ab.2).prod
lemma Q106 (a b : ℤ) (L : List (ℤ × ℤ)) : Q104 ((a,b) :: L) = hilbertSymZ Place.inf a b * Q104 L := by
  unfold Q104; rw [List.map_cons,List.prod_cons]
lemma Q107 (r : ℕ) (a b : ℤ) (L : List (ℤ × ℤ)) : Q105 r ((a,b) :: L) = hilbertSymZ (Place.fin r) a b * Q105 r L := by
  unfold Q105; rw [List.map_cons,List.prod_cons]
lemma Q108 (M L : List (ℤ × ℤ)) : Q104 (M ++ L) = Q104 M * Q104 L := by
  unfold Q104; rw [List.map_append,List.prod_append]
lemma Q109 (r : ℕ) (M L : List (ℤ × ℤ)) : Q105 r (M ++ L) = Q105 r M * Q105 r L := by
  unfold Q105; rw [List.map_append,List.prod_append]
def Q110 (p : ℕ) (L : List (ℤ × ℤ)) : Prop :=
  (∀ ab ∈ L,ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧ Q104 L = -1 ∧
    ∀ r : ℕ,r.Prime → Q105 r L = if r = p then -1 else 1
lemma Q111 : Q110 2 [(-1,-1)] := by
  refine ⟨?_,?_,?_⟩
  . intro ab hF; rw [List.mem_singleton] at hF; subst hF; norm_num
  . rw [Q106]; simp [Q104,hilbertSymZ]
  . intro r hr; rw [Q107]; simp only [Q105,List.map_nil,List.prod_nil,mul_one]; by_cases h2 : r = 2
    . subst h2; rw [Q41 (-1) (-1) (by norm_num) (by norm_num),Q51,Q48]; try simp
    . rw [Q44 hr h2 (Q45 hr) (Q45 hr),if_neg h2]
lemma Q112 {p q : ℕ} (hpq : p ≠ q) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hinf : hilbertSymZ Place.inf a b = 1) (hfin : ∀ r : ℕ,r.Prime → hilbertSymZ (Place.fin r) a b = if r = p ∨ r = q then -1 else 1) {L : List (ℤ × ℤ)} (hL : Q110 q L) : Q110 p ((a,b) :: L) := by
  obtain ⟨h0,h1,h2⟩ := hL; refine ⟨?_,?_,?_⟩
  . intro ab hF; rcases List.mem_cons.1 hF with rfl | h
    . exact ⟨ha,hb⟩
    . exact h0 ab h
  . rw [Q106,hinf,h1,one_mul]
  . intro r hr; rw [Q107,hfin r hr,h2 r hr]; split_ifs <;> omega
lemma Q113 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h4 : p % 4 = 3) (r : ℕ) (hr : r.Prime) : hilbertSymZ (Place.fin r) (-1) p = if r = p ∨ r = 2 then -1 else 1 := by
  have hD := Q60 hp h2
  have hc : Q6 (p : ℤ) = -1 := by
    unfold Q6; rw [if_neg (show ¬ ((p : ℤ) % 4 = 1) by omega)]
  by_cases hr2 : r = 2
  . subst hr2; rw [Q41 (-1) p (by norm_num) (by omega),Q51,hc,if_pos (Or.inr rfl)]; try simp
  . by_cases hJ : r = p
    . subst hJ; haveI : Fact r.Prime := ⟨hp⟩; rw [Q58 hp h2 (Q45 hp),legendreSym.at_neg_one h2,Q54 r hD,hc,if_pos (Or.inl rfl)]
    . rw [Q44 hr hr2 (Q45 hr) (Q46 hr hp hJ),if_neg (show ¬ (r = p ∨ r = 2) by omega)]
lemma Q114 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h8 : p % 8 = 5) (r : ℕ) (hr : r.Prime) : hilbertSymZ (Place.fin r) 2 p = if r = p ∨ r = 2 then -1 else 1 := by
  have hD := Q60 hp h2
  have hc : Q7 (p : ℤ) = -1 := by
    unfold Q7; rw [if_neg (show ¬ ((p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 7) by omega)]
  by_cases hr2 : r = 2
  . subst hr2; rw [Q40 (a := 2) (b := p) (u := 1) (w := p) (m := 1) (n := 0) (by norm_num) (by omega) (by ring) (by ring),Q52,hc,if_pos (Or.inr rfl)]; simp
  . have h2r : ¬ (r : ℤ) ∣ 2 := by
      have := Q46 hr Nat.prime_two hr2; exact_mod_cast this
    by_cases hJ : r = p
    . subst hJ; haveI : Fact r.Prime := ⟨hp⟩; rw [Q58 hp h2 h2r,legendreSym.at_two h2,Q55 r hD,hc,if_pos (Or.inl rfl)]
    . rw [Q44 hr hr2 h2r (Q46 hr hp hJ),if_neg (show ¬ (r = p ∨ r = 2) by omega)]
lemma Q115 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hO : q ≠ p) (h4 : p % 4 = 1) (hL : @legendreSym p ⟨hp⟩ q = -1) (r : ℕ) (hr : r.Prime) : hilbertSymZ (Place.fin r) q p = if r = p ∨ r = q then -1 else 1 := by
  have hpo := Q60 hp hp2; have hqo := Q60 hq hq2
  have hc : Q6 (p : ℤ) = 1 := by
    unfold Q6; rw [if_pos (show (p : ℤ) % 4 = 1 by omega)]
  by_cases hr2 : r = 2
  . subst hr2; rw [Q41 q p (by omega) (by omega),Q14,hc,if_neg (show (1 : ℤ) ≠ -1 by norm_num),if_neg (show ¬ (2 = p ∨ 2 = q) by omega)]; try simp
  . by_cases hJ : r = p
    . subst hJ; rw [Q58 hp hp2 (Q46 hp hq (Ne.symm hO)),hL,if_pos (Or.inl rfl)]
    . by_cases hrq : r = q
      . subst hrq; rw [Q57 hq hq2 (Q46 hq hp hO),@legendreSym.quadratic_reciprocity_one_mod_four p r ⟨hp⟩ ⟨hq⟩ h4 hq2,hL,if_pos (Or.inr rfl)]
      . rw [Q44 hr hr2 (Q46 hr hq hrq) (Q46 hr hp hJ),if_neg (show ¬ (r = p ∨ r = q) by omega)]
lemma Q116 : ∀ p : ℕ,p.Prime → ∃ L : List (ℤ × ℤ),Q110 p L := by
  intro p; induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro hp; by_cases h2 : p = 2
  . subst h2; exact ⟨_,Q111⟩
  have hD := Q60 hp h2
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hM : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨L2,hL2⟩ := ih 2 (lt_of_le_of_ne hp.two_le (Ne.symm h2)) Nat.prime_two
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h | h | h | h
  . obtain ⟨q,hq,hO,hLq⟩ := Q103 hp h2
    have hq2 : q ≠ 2 := by
      rintro rfl; haveI : Fact p.Prime := ⟨hp⟩
      have hc : Q7 (p : ℤ) = 1 := by
        unfold Q7; rw [if_pos (show (p : ℤ) % 8 = 1 ∨ (p : ℤ) % 8 = 7 by omega)]
      have h2' : legendreSym p 2 = 1 := by
        rw [legendreSym.at_two h2,Q55 p hD,hc]
      have e : ((2 : ℕ) : ℤ) = 2 := by norm_num
      rw [e] at hLq; rw [h2'] at hLq; norm_num at hLq
    obtain ⟨Lq,hLq'⟩ := ih q hO hq; exact ⟨_,Q112 (Ne.symm (ne_of_lt hO)) (by exact_mod_cast hq.ne_zero) hp0 (Q47 hM) (fun r hr => Q115 hp hq h2 hq2 (ne_of_lt hO) (by omega) hLq r hr) hLq'⟩
  . exact ⟨_,Q112 h2 (by norm_num) hp0 (Q47 hM) (Q113 hp h2 (by omega)) hL2⟩
  . exact ⟨_,Q112 h2 (by norm_num) hp0 (Q47 hM) (Q114 hp h2 h) hL2⟩
  . exact ⟨_,Q112 h2 (by norm_num) hp0 (Q47 hM) (Q113 hp h2 (by omega)) hL2⟩
lemma Q117 : ∀ S : Finset ℕ,(∀ p ∈ S,p.Prime) → ∃ L : List (ℤ × ℤ),(∀ ab ∈ L,ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧ Q104 L = (-1) ^ S.card ∧ ∀ r : ℕ,r.Prime → Q105 r L = if r ∈ S then -1 else 1 := by
  intro S; induction S using Finset.induction_on with
  | empty =>
    intro _; exact ⟨[],by simp,by simp [Q104],fun r _ => by simp [Q105]⟩
  | insert p S hE ih =>
    intro hS; obtain ⟨L,h0,h1,h2⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)); obtain ⟨M,m0,m1,m2⟩ := Q116 p (hS p (Finset.mem_insert_self p S)); refine ⟨M ++ L,?_,?_,?_⟩
    . intro ab hF; rcases List.mem_append.1 hF with h | h
      . exact m0 ab h
      . exact h0 ab h
    . rw [Q108,m1,h1,Finset.card_insert_of_notMem hE,pow_succ]; ring
    . intro r hr; rw [Q109,m2 r hr,h2 r hr]; by_cases hJ : r = p
      . subst hJ; rw [if_pos rfl,if_neg hE,if_pos (Finset.mem_insert_self r S)]; norm_num
      . rw [if_neg hJ,one_mul]; simp only [Finset.mem_insert,hJ,false_or]
lemma Q118 (s_inf : Bool) (S : Finset ℕ) (hS : ∀ p ∈ S,Nat.Prime p) (hZ : (if s_inf then -1 else 1) * (-1 : ℤ) ^ S.card = 1) : ∃ L : List (ℤ × ℤ),(∀ ab ∈ L,ab.1 ≠ 0 ∧ ab.2 ≠ 0) ∧ (L.map fun ab => hilbertSymZ Place.inf ab.1 ab.2).prod = (if s_inf then -1 else 1) ∧ (∀ p : ℕ,Nat.Prime p → (L.map fun ab => hilbertSymZ (Place.fin p) ab.1 ab.2).prod = if p ∈ S then -1 else 1) := by
  obtain ⟨L,h0,h1,h2⟩ := Q117 S hS; refine ⟨L,h0,?_,h2⟩; show Q104 L = _; rw [h1]; rcases neg_one_pow_eq_or ℤ S.card with h | h <;> rw [h] at hZ ⊢ <;> cases s_inf <;>
    simp at hZ ⊢
end OMA.S_mo_263173.Proof
open OMA.S_mo_263173.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_263173.main :=
  ⟨Q0,Q1,Q5,fun v a b ha hb => ⟨Q34 v a b ha hb,Q35 v a b ha hb⟩,Q36,Q77,Q100,Q101,Q118⟩

