import OMAStatements.S_mo_248009

open OMA.S_mo_248009 in
theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η left right cl pull eps alb ha0 hR0 hS0 hcomm hchart hcl hpe hpa hinj
  apply hinj
  rw [hpe, hpa]
  apply hcl
  intro t x
  have h := congrArg Prod.snd (hchart t (x, zeroR))
  simp only [changeChart, liftMap] at h
  rw [ha0, hS0, hR0] at h
  rw [hcomm]
  exact h
