import OMAStatements.S_mo_260008
import Mathlib


namespace OMA.S_mo_260008

def encF : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, α => 2 * encF m (fun i => α (i + 1)) + (if α 0 then 1 else 0)

def decF : Nat → Nat → (Nat → Bool)
  | 0, _ => fun _ => false
  | m + 1, x => fun i =>
    match i with
    | 0 => decide (x % 2 = 1)
    | i + 1 => decF m (x / 2) i

theorem bitLem (e : Nat) (b : Bool) :
    decide ((2 * e + (if b then 1 else 0)) % 2 = 1) = b := by
  cases b <;> simp <;> omega

theorem encDec : ∀ (m : Nat) (α : Nat → Bool), (∀ i, m ≤ i → α i = false) →
    encF m α < 2 ^ m ∧ decF m (encF m α) = α
  | 0, α, h => by
    refine ⟨by simp [encF], ?_⟩
    funext i
    exact (h i (Nat.zero_le i)).symm
  | m + 1, α, h => by
    have ih := encDec m (fun i => α (i + 1)) (fun i hi => h (i + 1) (by omega))
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    refine ⟨?_, ?_⟩
    · simp only [encF]
      cases α 0 <;> simp <;> omega
    · funext i
      cases i with
      | zero =>
        show decide (encF (m + 1) α % 2 = 1) = α 0
        have e : encF (m + 1) α = 2 * encF m (fun i => α (i + 1)) + (if α 0 then 1 else 0) := rfl
        rw [e]
        exact bitLem _ _
      | succ i =>
        simp only [encF, decF]
        have hd : (2 * encF m (fun i => α (i + 1)) + (if α 0 then 1 else 0)) / 2 =
            encF m (fun i => α (i + 1)) := by
          cases α 0 <;> simp <;> omega
        rw [hd, ih.2]

theorem decEnc : ∀ (m x : Nat), x < 2 ^ m →
    (∀ i, m ≤ i → decF m x i = false) ∧ encF m (decF m x) = x
  | 0, x, hx => by
    refine ⟨fun _ _ => rfl, ?_⟩
    simp only [encF]
    simp at hx
    omega
  | m + 1, x, hx => by
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have ih := decEnc m (x / 2) (by omega)
    refine ⟨?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => exact ih.1 i (by omega)
    · have e : (fun i => decF (m + 1) x (i + 1)) = decF m (x / 2) := rfl
      simp only [encF]
      rw [e, ih.2]
      by_cases h2 : x % 2 = 1
      · simp [decF, h2]; omega
      · simp [decF, h2]; omega

theorem xorCongr : ∀ (m : Nat) (f g : Nat → Bool), (∀ j, j < m → f j = g j) →
    xorList m f = xorList m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
    simp only [xorList]
    rw [xorCongr m f g (fun j hj => h j (by omega)), h m (by omega)]

theorem xorFalse : ∀ m : Nat, xorList m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by simp only [xorList]; rw [xorFalse m]; rfl

theorem xorInd (c : Nat) : ∀ m : Nat, xorList m (fun j => decide (j = c)) = decide (c < m)
  | 0 => by simp [xorList]
  | m + 1 => by
    simp only [xorList]
    rw [xorInd c m]
    by_cases h1 : c < m
    · have : m ≠ c := by omega
      have : c < m + 1 := by omega
      simp [*]
    · by_cases h2 : m = c
      · subst h2; simp
      · have : ¬ c < m + 1 := by omega
        simp [*]

theorem tn (z : Int) (m : Nat) (h : z = (m : Int)) : z.toNat = m := by
  subst h; rfl

theorem card0 (n : Nat) : HasCard (IsH1Class n 0) (2 ^ n) := by
  refine ⟨encF n, decF n, ?_, ?_⟩
  · intro α hα
    exact encDec n α (fun i hi => hα.1 i (by omega))
  · intro x hx
    have hb := decEnc n x hx
    exact ⟨⟨fun i hi => hb.1 i (by omega), rfl⟩, hb.2⟩

theorem cardK (n k : Nat) : HasCard (IsH1Class n (k + 1)) (2 ^ (n + k)) := by
  refine ⟨fun α => encF (n + k) (fun i => decide (i < n + k) && α i),
    fun x i => if i = n + k then xorList k (fun j => decF (n + k) x (n + j))
      else decF (n + k) x i, ?_, ?_⟩
  · intro α hα
    obtain ⟨hs, hc⟩ := hα
    have hA := encDec (n + k) (fun i => decide (i < n + k) && α i) (by
      intro i hi
      have : ¬ i < n + k := by omega
      simp [this])
    refine ⟨hA.1, ?_⟩
    dsimp only
    rw [hA.2]
    funext i
    by_cases hi : i = n + k
    · subst hi
      simp only [if_pos rfl]
      have hc' : xor (xorList k (fun j => α (n + j))) (α (n + k)) = false := hc
      have hx : xorList k (fun j => decide (n + j < n + k) && α (n + j)) =
          xorList k (fun j => α (n + j)) := by
        apply xorCongr
        intro j hj
        have : n + j < n + k := by omega
        simp [this]
      rw [hx]
      revert hc'
      cases xorList k (fun j => α (n + j)) <;> cases α (n + k) <;> simp
    · simp only [if_neg hi]
      by_cases hlt : i < n + k
      · simp [hlt]
      · have : α i = false := hs i (by omega)
        simp [hlt, this]
  · intro x hx
    have hb := decEnc (n + k) x hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have : i ≠ n + k := by omega
      simp only [if_neg this]
      exact hb.1 i (by omega)
    · show xor (xorList k (fun j => (if n + j = n + k then
          xorList k (fun j => decF (n + k) x (n + j)) else decF (n + k) x (n + j))))
        (if n + k = n + k then xorList k (fun j => decF (n + k) x (n + j))
          else decF (n + k) x (n + k)) = false
      have hx : xorList k (fun j => (if n + j = n + k then
          xorList k (fun j => decF (n + k) x (n + j)) else decF (n + k) x (n + j))) =
          xorList k (fun j => decF (n + k) x (n + j)) := by
        apply xorCongr
        intro j hj
        have : n + j ≠ n + k := by omega
        simp only [if_neg this]
      rw [hx, if_pos rfl]
      cases xorList k (fun j => decF (n + k) x (n + j)) <;> rfl
    · have hf : (fun i => decide (i < n + k) && (if i = n + k then
          xorList k (fun j => decF (n + k) x (n + j)) else decF (n + k) x i)) =
          decF (n + k) x := by
        funext i
        by_cases hlt : i < n + k
        · have : i ≠ n + k := by omega
          simp [hlt, this]
        · have : decF (n + k) x i = false := hb.1 i (by omega)
          simp [hlt, this]
      show encF (n + k) (fun i => decide (i < n + k) && (if i = n + k then
          xorList k (fun j => decF (n + k) x (n + j)) else decF (n + k) x i)) = x
      rw [hf, hb.2]

end OMA.S_mo_260008

theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  have e0 : (2 - OMA.S_mo_260008.eulerChar n 0).toNat = n :=
    OMA.S_mo_260008.tn _ _ (by unfold OMA.S_mo_260008.eulerChar; omega)
  have e01 : (1 - OMA.S_mo_260008.eulerChar n 1).toNat = n :=
    OMA.S_mo_260008.tn _ _ (by unfold OMA.S_mo_260008.eulerChar; omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨α, _, h⟩
    have h' : OMA.S_mo_260008.xorList 0 (fun j => α (n + j)) = true := h
    exact Bool.false_ne_true h'
  · rw [e0]
    exact OMA.S_mo_260008.card0 n
  · intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 : (1 - OMA.S_mo_260008.eulerChar n (k + 1)).toNat = n + k :=
      OMA.S_mo_260008.tn _ _ (by unfold OMA.S_mo_260008.eulerChar; omega)
    have e2 : (2 - OMA.S_mo_260008.eulerChar n (k + 1)).toNat = n + k + 1 :=
      OMA.S_mo_260008.tn _ _ (by unfold OMA.S_mo_260008.eulerChar; omega)
    have e3 : (1 - OMA.S_mo_260008.eulerChar n (k + 1 + 1)).toNat = n + k + 1 :=
      OMA.S_mo_260008.tn _ _ (by unfold OMA.S_mo_260008.eulerChar; omega)
    rw [e1, e2, e3]
    have hp : 2 ^ (n + k + 1) = 2 ^ (n + k) * 2 := by rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ (n + k) := Nat.two_pow_pos (n + k)
    refine ⟨?_, OMA.S_mo_260008.cardK n k, by omega, by omega, ?_, ?_, by omega⟩
    · refine ⟨fun i => decide (i = n + k), fun i hi => ?_, ?_⟩
      · have : i ≠ n + k := by omega
        simp [this]
      · show OMA.S_mo_260008.xorList (k + 1) (fun j => decide (n + j = n + k)) = true
        rw [OMA.S_mo_260008.xorCongr (k + 1) (fun j => decide (n + j = n + k))
          (fun j => decide (j = k)) (fun j _ => by simp)]
        rw [OMA.S_mo_260008.xorInd k (k + 1)]
        simp
    · intro α hα
      refine ⟨fun i hi => ?_, ?_⟩
      · have : ¬ i < n := by omega
        simp [OMA.S_mo_260008.restrictClass, this]
      · show OMA.S_mo_260008.xorList (k + 1) (fun j => OMA.S_mo_260008.restrictClass n α (n + j)) = false
        rw [OMA.S_mo_260008.xorCongr (k + 1) _ (fun _ => false) (fun j _ => by
          have : ¬ n + j < n := by omega
          simp [OMA.S_mo_260008.restrictClass, this])]
        exact OMA.S_mo_260008.xorFalse (k + 1)
    · intro α β hα hβ h
      funext i
      by_cases hi : i < n
      · have := congrFun h i
        simp [OMA.S_mo_260008.restrictClass, hi] at this
        exact this
      · rw [hα.1 i (by omega), hβ.1 i (by omega)]
  · intro β hβ
    obtain ⟨hs, hc⟩ := hβ
    have hn : β n = false := by
      have h' : xor false (β n) = false := hc
      simpa using h'
    refine ⟨β, ⟨fun i hi => ?_, rfl⟩, ?_⟩
    · by_cases h : i = n
      · subst h; exact hn
      · exact hs i (by omega)
    · funext i
      by_cases hi : i < n
      · simp [OMA.S_mo_260008.restrictClass, hi]
      · by_cases h : i = n
        · subst h; simp [OMA.S_mo_260008.restrictClass, hn]
        · simp [OMA.S_mo_260008.restrictClass, hi, hs i (by omega)]
  · rw [e01, e0]
