import CollisionInt
import CollisionMaximum
import RatGap

def collisionColumnCheck (p m : ℕ) (U : ℤ) (D : ℕ) (boundNum : ℤ) (boundDen j : ℕ) : Bool :=
  (List.range j).all fun i =>
    (List.range (j-i)).all fun h =>
      decide (intCollisionGap p m U D i j h * boundDen ≤ boundNum * collisionDenominator D i j)

theorem twentyTwo_integer_maximum_le (p : ℕ) (U boundNum : ℤ) (D boundDen : ℕ)
    (hp : 0 < p) (hD : 0 < D) (hb : 0 < boundDen)
    (checked : ∀ j : Fin 22, collisionColumnCheck p 22 U D boundNum boundDen j.val = true) :
    ramseyMaxGap p 22 ((U : ℝ)/D) ≤ (boundNum : ℝ)/boundDen := by
  obtain ⟨i,j,h,hij,hj,hh,hmax⟩ :=
    ramsey_at_collision p 22 hp (by decide) ((U : ℚ)/D)
  push_cast only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at hmax
  rw [hmax]
  have hpq : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have heq := (ratGap_cast p hpq 22 (by decide) ((U : ℚ)/D)
    ((p : ℚ)*h/(j-i : ℕ)-(U : ℚ)/D*(i+j : ℕ))).symm
  have hscaled := intCollisionGap_scale p 22 U D i j h hD hij
  simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] at heq
  change ramseyCircleGap (p : ℝ) 22 ((U : ℝ)/D) _ = _ at heq
  rw [heq]
  have hcross := checked ⟨j,hj⟩
  simp only [collisionColumnCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hcross
  have hproof := hcross i hij h hh
  have hDij : 0 < collisionDenominator D i j := Nat.mul_pos hD (Nat.sub_pos_of_lt hij)
  have hDij' : (0 : ℚ) < collisionDenominator D i j := Nat.cast_pos.mpr hDij
  have hb' : (0 : ℚ) < boundDen := Nat.cast_pos.mpr hb
  have hq : ratGap p 22 ((U : ℚ)/D) ((p : ℚ)*h/(j-i : ℕ)-(U : ℚ)/D*(i+j : ℕ)) ≤
      (boundNum : ℚ)/boundDen := by
    rw [hscaled]
    apply (div_le_div_iff₀ hDij' hb').mpr
    exact_mod_cast hproof
  have hr := Rat.cast_le (K:=ℝ).mpr hq
  simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using hr
