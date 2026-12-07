import OMAStatements.S_mo_298790
import Mathlib

open OMA.S_mo_298790

theorem OMA.solution : type_of% @OMA.S_mo_298790.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z; funext i; fin_cases i <;> simp [mul] <;> ring
  · intro x; constructor <;> funext i <;> fin_cases i <;> simp [mul, oneV]
  · intro x y z; constructor <;> funext i <;> fin_cases i <;> simp [mul] <;> ring
  · intro x y; constructor <;> funext i <;> fin_cases i <;> simp [d, mul] <;> ring
  · intro x; funext i; fin_cases i <;> simp [d]
  · intro i j x y hx hy
    unfold homogeneous at *
    rcases hx with ⟨rfl, hx3⟩ | ⟨rfl, hx0, hx1, hx2⟩ | rfl <;>
    rcases hy with ⟨rfl, hy3⟩ | ⟨rfl, hy0, hy1, hy2⟩ | rfl <;>
    first
      | (right; right; funext k; fin_cases k <;> simp [mul, *]; done)
      | (left; refine ⟨?_, ?_⟩ <;> simp [mul, *]; done)
      | (right; left; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mul, *]; done)
  · intro i x hx
    unfold homogeneous at *
    rcases hx with ⟨rfl, hx3⟩ | ⟨rfl, hx0, hx1, hx2⟩ | rfl
    · exact Or.inr (Or.inl ⟨by norm_num, by simp [d], by simp [d], by simp [d]⟩)
    · exact Or.inr (Or.inr (by funext k; fin_cases k <;> simp [d, hx2]))
    · exact Or.inr (Or.inr (by funext k; fin_cases k <;> simp [d]))
  · intro x y; constructor <;> funext i <;> fin_cases i <;> simp [proj, mul]
  · intro x; funext i; fin_cases i <;> simp [proj, d]
  · intro w
    refine ⟨![w 0, w 1, 0, 0], ?_, ?_⟩
    · funext k; fin_cases k <;> simp [d]
    · funext k; fin_cases k <;> simp [proj]
  · intro x hd hp
    have h2 : x 2 = 0 := by
      have := congrFun hd 3
      simpa [d] using this
    have h0 : x 0 = 0 := by
      have := congrFun hp 0
      simpa [proj] using this
    have h1 : x 1 = 0 := by
      have := congrFun hp 1
      simpa [proj] using this
    refine ⟨![0, 0, x 3, 0], ?_⟩
    funext k; fin_cases k <;> simp [d, h0, h1, h2]
  · refine ⟨![1, 0], fun z => mul_comm _ _, ?_⟩
    rintro ⟨x, ⟨_, hc⟩, hp⟩
    have e := congrFun (hc ![0, 0, 1, 0]) 2
    simp [mul] at e
    have h0 : x 0 = 1 := by
      have := congrFun hp 0
      simpa [proj] using this
    have h1 : x 1 = 0 := by
      have := congrFun hp 1
      simpa [proj] using this
    rw [h0, h1] at e
    exact one_ne_zero e
