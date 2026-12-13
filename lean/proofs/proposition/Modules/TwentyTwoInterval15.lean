import IntegerMaximum
import TwentyTwoInterval14

namespace TwentyTwoInterval15

private theorem column0 : collisionColumnCheck 33 22 379 800 563 80 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 33 22 379 800 563 80 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 33 22 379 800 563 80 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 33 22 379 800 563 80 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 33 22 379 800 563 80 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 33 22 379 800 563 80 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 33 22 379 800 563 80 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 33 22 379 800 563 80 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 33 22 379 800 563 80 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 33 22 379 800 563 80 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 33 22 379 800 563 80 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 33 22 379 800 563 80 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 33 22 379 800 563 80 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 33 22 379 800 563 80 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 33 22 379 800 563 80 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 33 22 379 800 563 80 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 33 22 379 800 563 80 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 33 22 379 800 563 80 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 33 22 379 800 563 80 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 33 22 379 800 563 80 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 33 22 379 800 563 80 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 33 22 379 800 563 80 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 33 22 ((379 : ℝ)/800) ≤ (563 : ℝ)/80 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 33 379 563
      800 80 (by decide) (by decide) (by decide) (by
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

end TwentyTwoInterval15
