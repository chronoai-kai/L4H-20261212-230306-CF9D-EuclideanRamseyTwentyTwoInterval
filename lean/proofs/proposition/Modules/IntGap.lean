import RatCompute

def intSortedPoints (P : ℤ) (m : ℕ) (U V : ℤ) : List ℤ :=
  List.insertionSort (· ≤ ·) ((List.range m).map fun k : ℕ => (-U * (k*k : ℕ) - V*k) % P)

def intGapOfPoints (P : ℤ) (xs : List ℤ) : ℤ :=
  ((xs.zip xs.tail).map (fun pair => pair.2-pair.1) ++
    [P + xs.headD 0 - xs.getLastD 0]).foldl max 0

def intGap (P : ℤ) (m : ℕ) (U V : ℤ) : ℤ :=
  intGapOfPoints P (intSortedPoints P m U V)

private theorem residue_scale (p D : ℕ) (hD : 0 < D) (x : ℤ) :
    ratResidue p ((x : ℚ)/D) = ((x % (p*D : ℕ) : ℤ) : ℚ)/D := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hdiv : (x : ℚ)/D/p = (x : ℚ)/(p*D : ℕ) := by
    rw [Nat.cast_mul, div_div, mul_comm]
  rw [ratResidue,hdiv,Rat.floor_intCast_div_natCast,Int.emod_def]
  push_cast
  field_simp

theorem intGap_scale (p D m : ℕ) (hD : 0 < D) (U V : ℤ) :
    ratGap p m ((U : ℚ)/D) ((V : ℚ)/D) =
      (intGap (p*D : ℕ) m U V : ℚ)/D := by
  let f : ℤ → ℚ := fun x => (x : ℚ)/D
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hzero : f 0 = 0 := by simp [f]
  have hsub (a b : ℤ) : f (a-b) = f a-f b := by simp [f, sub_div]
  have hadd (a b : ℤ) : f (a+b) = f a+f b := by simp [f, add_div]
  have hle (a b : ℤ) : a ≤ b ↔ f a ≤ f b := by
    dsimp [f]
    rw [div_le_div_iff_of_pos_right hD']
    exact Int.cast_le.symm
  have hmax (a b : ℤ) : f (max a b) = max (f a) (f b) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right ((hle a b).mp h)]
    · rw [max_eq_left h, max_eq_left ((hle b a).mp h)]
  have hfold (xs : List ℤ) (a : ℤ) : f (xs.foldl max a) = (xs.map f).foldl max (f a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons b bs ih => simp only [List.foldl_cons, List.map_cons, ih, hmax]
  have hperiod : f (p*D : ℕ) = (p : ℚ) := by
    dsimp [f]
    push_cast
    exact mul_div_cancel_right₀ _ hD'.ne'
  have hsorted : ratSortedPoints p m ((U : ℚ)/D) ((V : ℚ)/D) =
      (intSortedPoints (p*D : ℕ) m U V).map f := by
    unfold ratSortedPoints intSortedPoints
    rw [List.map_insertionSort (r := (· ≤ ·)) (s := (· ≤ ·)) _ _
        (fun a _ b _ => hle a b), List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    dsimp [Function.comp,f]
    have hscaled := residue_scale p D hD (-U * (k*k : ℕ) - V*k)
    simp only [Nat.cast_mul] at hscaled
    rw [← hscaled]
    congr 1
    push_cast
    ring
  let xs := intSortedPoints (p*D : ℕ) m U V
  have hhead : (xs.map f).headD 0 = f (xs.headD 0) := by
    cases xs <;> simp [hzero]
  have hlast : (xs.map f).getLastD 0 = f (xs.getLastD 0) := by
    rw [← hzero, List.getLastD_map]
  have hAdj :
      ((xs.zip xs.tail).map (fun pair => pair.2-pair.1)).map f =
        ((xs.map f).zip (xs.map f).tail).map (fun pair => pair.2-pair.1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [List.getElem_zip, List.getElem_tail, hsub]
  rw [ratGap,hsorted,ratGapOfPoints,intGap,intGapOfPoints]
  change _ = f _
  rw [hfold, hzero]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [hAdj,hhead,hlast,hsub,hadd,hperiod]
