import WideInterval
import TwentyTwoInterval31

namespace TwentyTwo

private theorem interval00 :
    ∀ u ∈ Set.Icc ( (9/25) : ℝ) (59/160), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (583/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval00.gap_le

private theorem interval01 :
    ∀ u ∈ Set.Icc ( (59/160) : ℝ) (151/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (597/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval01.gap_le

private theorem interval02 :
    ∀ u ∈ Set.Icc ( (151/400) : ℝ) (611/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (243/640)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval02.gap_le

private theorem interval03 :
    ∀ u ∈ Set.Icc ( (611/1600) : ℝ) (309/800), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (1229/3200)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval03.gap_le

private theorem interval04 :
    ∀ u ∈ Set.Icc ( (309/800) : ℝ) (1243/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (2479/6400)) (bound := (5043/640))
    (by norm_num) (by norm_num) TwentyTwoInterval04.gap_le

private theorem interval05 :
    ∀ u ∈ Set.Icc ( (1243/3200) : ℝ) (25/64), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (2493/6400)) (bound := (5043/640))
    (by norm_num) (by norm_num) TwentyTwoInterval05.gap_le

private theorem interval06 :
    ∀ u ∈ Set.Icc ( (25/64) : ℝ) (1257/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (2507/6400)) (bound := (5043/640))
    (by norm_num) (by norm_num) TwentyTwoInterval06.gap_le

private theorem interval07 :
    ∀ u ∈ Set.Icc ( (1257/3200) : ℝ) (79/200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (2521/6400)) (bound := (5043/640))
    (by norm_num) (by norm_num) TwentyTwoInterval07.gap_le

private theorem interval08 :
    ∀ u ∈ Set.Icc ( (79/200) : ℝ) (639/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (1271/3200)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval08.gap_le

private theorem interval09 :
    ∀ u ∈ Set.Icc ( (639/1600) : ℝ) (323/800), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (257/640)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval09.gap_le

private theorem interval10 :
    ∀ u ∈ Set.Icc ( (323/800) : ℝ) (33/80), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (653/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval10.gap_le

private theorem interval11 :
    ∀ u ∈ Set.Icc ( (33/80) : ℝ) (43/100), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (337/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval11.gap_le

private theorem interval12 :
    ∀ u ∈ Set.Icc ( (43/100) : ℝ) (179/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (351/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval12.gap_le

private theorem interval13 :
    ∀ u ∈ Set.Icc ( (179/400) : ℝ) (73/160), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (723/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval13.gap_le

private theorem interval14 :
    ∀ u ∈ Set.Icc ( (73/160) : ℝ) (93/200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (737/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval14.gap_le

private theorem interval15 :
    ∀ u ∈ Set.Icc ( (93/200) : ℝ) (193/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (379/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval15.gap_le

private theorem interval16 :
    ∀ u ∈ Set.Icc ( (193/400) : ℝ) (1/2), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (393/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval16.gap_le

private theorem interval17 :
    ∀ u ∈ Set.Icc ( (1/2) : ℝ) (207/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (407/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval17.gap_le

private theorem interval18 :
    ∀ u ∈ Set.Icc ( (207/400) : ℝ) (107/200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (421/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval18.gap_le

private theorem interval19 :
    ∀ u ∈ Set.Icc ( (107/200) : ℝ) (221/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (87/160)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval19.gap_le

private theorem interval20 :
    ∀ u ∈ Set.Icc ( (221/400) : ℝ) (57/100), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (449/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval20.gap_le

private theorem interval21 :
    ∀ u ∈ Set.Icc ( (57/100) : ℝ) (47/80), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (463/800)) (bound := (563/80))
    (by norm_num) (by norm_num) TwentyTwoInterval21.gap_le

private theorem interval22 :
    ∀ u ∈ Set.Icc ( (47/80) : ℝ) (477/800), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (947/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval22.gap_le

private theorem interval23 :
    ∀ u ∈ Set.Icc ( (477/800) : ℝ) (961/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (383/640)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval23.gap_le

private theorem interval24 :
    ∀ u ∈ Set.Icc ( (961/1600) : ℝ) (121/200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (1929/3200)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval24.gap_le

private theorem interval25 :
    ∀ u ∈ Set.Icc ( (121/200) : ℝ) (491/800), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (39/64)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval25.gap_le

private theorem interval26 :
    ∀ u ∈ Set.Icc ( (491/800) : ℝ) (249/400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (989/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval26.gap_le

private theorem interval27 :
    ∀ u ∈ Set.Icc ( (249/400) : ℝ) (101/160), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (1003/1600)) (bound := (1203/160))
    (by norm_num) (by norm_num) TwentyTwoInterval27.gap_le

private theorem interval28 :
    ∀ u ∈ Set.Icc ( (101/160) : ℝ) (1017/1600), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (2027/3200)) (bound := (2483/320))
    (by norm_num) (by norm_num) TwentyTwoInterval28.gap_le

private theorem interval29 :
    ∀ u ∈ Set.Icc ( (1017/1600) : ℝ) (2041/3200), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (163/256)) (bound := (5043/640))
    (by norm_num) (by norm_num) TwentyTwoInterval29.gap_le

private theorem interval30 :
    ∀ u ∈ Set.Icc ( (2041/3200) : ℝ) (4089/6400), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (8171/12800)) (bound := (10163/1280))
    (by norm_num) (by norm_num) TwentyTwoInterval30.gap_le

private theorem interval31 :
    ∀ u ∈ Set.Icc ( (4089/6400) : ℝ) (16/25), ramseyMaxGap 33 22 u ≤ 8 :=
  interval_bound_from_center (v := (1637/2560)) (bound := (10163/1280))
    (by norm_num) (by norm_num) TwentyTwoInterval31.gap_le

theorem wide : ∀ u ∈ Set.Icc (9/25 : ℝ) (16/25), ramseyMaxGap 33 22 u ≤ 8 :=
  (interval_combine
    (interval_combine
      (interval_combine
        (interval_combine
          (interval_combine
            interval00
            interval01)
          (interval_combine
            interval02
            interval03))
        (interval_combine
          (interval_combine
            interval04
            interval05)
          (interval_combine
            interval06
            interval07)))
      (interval_combine
        (interval_combine
          (interval_combine
            interval08
            interval09)
          (interval_combine
            interval10
            interval11))
        (interval_combine
          (interval_combine
            interval12
            interval13)
          (interval_combine
            interval14
            interval15))))
    (interval_combine
      (interval_combine
        (interval_combine
          (interval_combine
            interval16
            interval17)
          (interval_combine
            interval18
            interval19))
        (interval_combine
          (interval_combine
            interval20
            interval21)
          (interval_combine
            interval22
            interval23)))
      (interval_combine
        (interval_combine
          (interval_combine
            interval24
            interval25)
          (interval_combine
            interval26
            interval27))
        (interval_combine
          (interval_combine
            interval28
            interval29)
          (interval_combine
            interval30
            interval31)))))

end TwentyTwo
