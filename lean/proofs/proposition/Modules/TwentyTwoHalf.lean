import IntegerMaximum

namespace TwentyTwoHalf

private theorem column0 : collisionColumnCheck 29 22 1 2 17 3 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 29 22 1 2 17 3 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 29 22 1 2 17 3 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 29 22 1 2 17 3 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 29 22 1 2 17 3 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 29 22 1 2 17 3 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 29 22 1 2 17 3 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 29 22 1 2 17 3 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 29 22 1 2 17 3 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 29 22 1 2 17 3 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 29 22 1 2 17 3 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 29 22 1 2 17 3 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 29 22 1 2 17 3 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 29 22 1 2 17 3 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 29 22 1 2 17 3 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 29 22 1 2 17 3 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 29 22 1 2 17 3 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 29 22 1 2 17 3 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 29 22 1 2 17 3 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 29 22 1 2 17 3 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 29 22 1 2 17 3 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 29 22 1 2 17 3 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 29 22 ((1 : ℝ)/2) ≤ (17 : ℝ)/3 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 29 1 17
      2 3 (by decide) (by decide) (by decide) (by
        intro j
        fin_cases j
        · exact column0
        · exact column1
        · exact column2
        · exact column3
        · exact column4
        · exact column5
        · exact column6
        · exact column7
        · exact column8
        · exact column9
        · exact column10
        · exact column11
        · exact column12
        · exact column13
        · exact column14
        · exact column15
        · exact column16
        · exact column17
        · exact column18
        · exact column19
        · exact column20
        · exact column21
))

end TwentyTwoHalf
