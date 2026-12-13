import GapStability

theorem interval_bound_from_center {l r v bound : ℝ}
    (center : v = (l+r)/2) (margin : bound + 55*(r-l) ≤ 8)
    (hgap : ramseyMaxGap 33 22 v ≤ bound) :
    ∀ u ∈ Set.Icc l r, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  have h := ramseyMaxGap_le_shift (by norm_num : (0 : ℝ) < 33) (by decide : 0 < 22) u v
  norm_num at h
  have hd : |u-v| ≤ (r-l)/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  linarith

theorem interval_combine {l m r : ℝ}
    (left : ∀ u ∈ Set.Icc l m, ramseyMaxGap 33 22 u ≤ 8)
    (right : ∀ u ∈ Set.Icc m r, ramseyMaxGap 33 22 u ≤ 8) :
    ∀ u ∈ Set.Icc l r, ramseyMaxGap 33 22 u ≤ 8 := by
  intro u hu
  by_cases h : u ≤ m
  · exact left u ⟨hu.1,h⟩
  · exact right u ⟨le_of_not_ge h,hu.2⟩
