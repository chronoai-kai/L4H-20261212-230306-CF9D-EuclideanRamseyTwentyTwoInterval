import IntegerMaximum
import TwentyTwoInterval03

namespace TwentyTwoInterval04

private theorem column0 : collisionColumnCheck 33 22 2479 6400 5043 640 0 = true := by
  decide +kernel

private theorem column1 : collisionColumnCheck 33 22 2479 6400 5043 640 1 = true := by
  decide +kernel

private theorem column2 : collisionColumnCheck 33 22 2479 6400 5043 640 2 = true := by
  decide +kernel

private theorem column3 : collisionColumnCheck 33 22 2479 6400 5043 640 3 = true := by
  decide +kernel

private theorem column4 : collisionColumnCheck 33 22 2479 6400 5043 640 4 = true := by
  decide +kernel

private theorem column5 : collisionColumnCheck 33 22 2479 6400 5043 640 5 = true := by
  decide +kernel

private theorem column6 : collisionColumnCheck 33 22 2479 6400 5043 640 6 = true := by
  decide +kernel

private theorem column7 : collisionColumnCheck 33 22 2479 6400 5043 640 7 = true := by
  decide +kernel

private theorem column8 : collisionColumnCheck 33 22 2479 6400 5043 640 8 = true := by
  decide +kernel

private theorem column9 : collisionColumnCheck 33 22 2479 6400 5043 640 9 = true := by
  decide +kernel

private theorem column10 : collisionColumnCheck 33 22 2479 6400 5043 640 10 = true := by
  decide +kernel

private theorem column11 : collisionColumnCheck 33 22 2479 6400 5043 640 11 = true := by
  decide +kernel

private theorem column12 : collisionColumnCheck 33 22 2479 6400 5043 640 12 = true := by
  decide +kernel

private theorem column13 : collisionColumnCheck 33 22 2479 6400 5043 640 13 = true := by
  decide +kernel

private theorem column14 : collisionColumnCheck 33 22 2479 6400 5043 640 14 = true := by
  decide +kernel

private theorem column15 : collisionColumnCheck 33 22 2479 6400 5043 640 15 = true := by
  decide +kernel

private theorem column16 : collisionColumnCheck 33 22 2479 6400 5043 640 16 = true := by
  decide +kernel

private theorem column17 : collisionColumnCheck 33 22 2479 6400 5043 640 17 = true := by
  decide +kernel

private theorem column18 : collisionColumnCheck 33 22 2479 6400 5043 640 18 = true := by
  decide +kernel

private theorem column19 : collisionColumnCheck 33 22 2479 6400 5043 640 19 = true := by
  decide +kernel

private theorem column20 : collisionColumnCheck 33 22 2479 6400 5043 640 20 = true := by
  decide +kernel

private theorem column21 : collisionColumnCheck 33 22 2479 6400 5043 640 21 = true := by
  decide +kernel

theorem gap_le :
    ramseyMaxGap 33 22 ((2479 : ℝ)/6400) ≤ (5043 : ℝ)/640 := by
  simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_one, Nat.cast_one] using
    (twentyTwo_integer_maximum_le 33 2479 5043
      6400 640 (by decide) (by decide) (by decide) (by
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

end TwentyTwoInterval04
