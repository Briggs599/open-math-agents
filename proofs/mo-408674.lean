import OMAStatements.S_mo_408674
import Mathlib

open OMA.S_mo_408674

theorem OMA.solution : type_of% @OMA.S_mo_408674.main := by
  refine ⟨fun x y z t => ?_, fun l a h => ?_, fun l b h => ?_⟩
  · unfold Q P
    ring
  · unfold Sing Q Qx Qy Qz Qt P
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (4*a^2*l^2 + 8*a*l^2 + a*l + 4*l^2) * h
    · linear_combination (16*a*l^2 + 2*a*l + 16*l^2 + 2*l) * h
    · linear_combination (16*a*l^2 + 2*a*l + 16*l^2 + 2*l) * h
    · linear_combination (16*a*l^2 + 2*a*l + 16*l^2) * h
    · linear_combination (16*a*l^2 + 16*l^2 + 2*l) * h
  · unfold Sing Q Qx Qy Qz Qt P
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (4*b^3*l^2 + 36*b^2*l^2 + 5*b^2*l + 108*b*l^2 + 18*b*l + b + 108*l^2 + 9*l) * h
    · linear_combination (16*b^2*l^2 + 96*b*l^2 + 14*b*l + 144*l^2 + 18*l + 1) * h
    · linear_combination (16*b^2*l^2 + 2*b^2*l + 96*b*l^2 + 18*b*l + b + 144*l^2 + 12*l) * h
    · linear_combination (16*b^2*l^2 + 2*b^2*l + 96*b*l^2 + 18*b*l + b + 144*l^2 + 12*l) * h
    · linear_combination (16*b^2*l^2 + 2*b^2*l + 96*b*l^2 + 18*b*l + b + 144*l^2 + 12*l) * h
