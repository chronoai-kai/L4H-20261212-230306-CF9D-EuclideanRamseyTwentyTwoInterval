import IntGap

def collisionDenominator (D i j : ℕ) : ℕ := D*(j-i)

def intCollisionGap (p m : ℕ) (U : ℤ) (D i j h : ℕ) : ℤ :=
  intGap (p*collisionDenominator D i j : ℕ) m
    (U*(j-i : ℕ)) ((p : ℤ)*h*D-U*(i+j : ℕ)*(j-i : ℕ))

theorem intCollisionGap_scale (p m : ℕ) (U : ℤ) (D i j h : ℕ)
    (hD : 0 < D) (hij : i < j) :
    ratGap p m ((U : ℚ)/D) ((p : ℚ)*h/(j-i : ℕ)-(U : ℚ)/D*(i+j : ℕ)) =
      (intCollisionGap p m U D i j h : ℚ)/collisionDenominator D i j := by
  have hd : 0 < j-i := Nat.sub_pos_of_lt hij
  have hprod : 0 < collisionDenominator D i j := Nat.mul_pos hD hd
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hd' : ((j-i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold intCollisionGap
  rw [← intGap_scale _ _ _ hprod]
  congr 1 <;> push_cast <;> simp only [collisionDenominator, Nat.cast_mul] <;>
    field_simp <;> ring
