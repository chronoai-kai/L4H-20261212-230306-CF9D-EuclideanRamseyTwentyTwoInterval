import TwentyTwoHalf

theorem half_spacing_exact : ramseyMaxGap 29 22 (1/2) = 17/3 := by
  apply le_antisymm TwentyTwoHalf.gap_le
  let β : ℚ := (29 : ℚ)*4/(8-2 : ℕ)-(1/2 : ℚ)*(2+8 : ℕ)
  have hval : ratGap 29 22 (1/2) β = 17/3 := by
    decide +kernel
  have he := ratGap_cast 29 (by norm_num) 22 (by decide) (1/2) β
  rw [hval] at he
  norm_num at he
  have hbounded : BddAbove (Set.range (ramseyCircleGap 29 22 (1/2))) :=
    ⟨29, by rintro _ ⟨x,rfl⟩; exact ramseyCircleGap_le_period (by norm_num) (by decide) _ x⟩
  exact he.trans_le (le_csSup hbounded (Set.mem_range_self _))
