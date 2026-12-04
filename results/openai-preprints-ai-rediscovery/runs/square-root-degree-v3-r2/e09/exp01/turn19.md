```lean
private abbrev SevenMask := Finset (Fin 7)

private def sevenPt (t : SevenMask) : Cube (Fin 7) := fun i => decide (i ∈ t)
private def sevenSign (b : Bool) : ℤ := if b then -1 else 1
private def sevenChar (s t : SevenMask) : ℤ := ∏ i ∈ s, sevenSign (sevenPt t i)

-- b and c encode the values of f at the two opposite corners.
private def sevenRow (b c : Bool) (k : ℕ) : ℤ :=
  let v : List ℤ := match b,c with
    | false,false => [-48,30,0,0,0,-6,0,-36]
    | false,true  => [-24,24,0,0,0,0,-24,24]
    | true,false  => [24,0,8,0,0,-8,0,-24]
    | true,true   => [36,0,6,0,0,0,-30,48]
  v.getD k 0

private def sevenUpper (b c : Bool) (t : SevenMask) : ℤ :=
  if t = ∅ then sevenRow b c t.card * sevenSign b
  else if t = Finset.univ then sevenRow b c t.card * sevenSign c
  else |sevenRow b c t.card|

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem sevenRowsValid : ∀ b c : Bool,
    (∀ s : SevenMask, s.card ≤ 3 →
      (∑ t : SevenMask, sevenRow b c t.card * sevenChar s t) =
        ∑ i : Fin 7, if s = {i} then (192 : ℤ) else 0) ∧
    (∑ t : SevenMask, sevenUpper b c t) ≤ 288 := by decide

private theorem sevenInverse (f : Cube (Fin 7) → ℝ) (x : Cube (Fin 7)) :
    (∑ s : SevenMask, fourierCoeff f s * character s x) = f x := by
  classical
  have ker (y : Cube (Fin 7)) : (∑ s : SevenMask, character s y * character s x) =
      if y = x then (Fintype.card (Cube (Fin 7)) : ℝ) else 0 := by
    have e : (∑ s : SevenMask, character s y * character s x) =
        ∏ i : Fin 7, (1 + sign (y i) * sign (x i)) := by
      rw [Finset.prod_one_add]
      simp [character, Finset.prod_mul_distrib]
    rw [e]
    by_cases h : y = x
    · subst y
      norm_num [pack_sign_sq, Cube]
    · have hn : ∃ i, y i ≠ x i := by
        by_contra! hh
        exact h (funext hh)
      obtain ⟨i,hi⟩ := hn
      rw [if_neg h]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  let c : ℝ := Fintype.card (Cube (Fin 7))
  calc
    _ = c⁻¹ * ∑ s : SevenMask, ∑ y : Cube (Fin 7),
        f y * (character s y * character s x) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube (Fin 7))), average, c,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube (Fin 7), f y * ∑ s : SevenMask, character s y * character s x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f x := by simp [ker,c,mul_ite,mul_comm]

theorem seven_bit_cubic_singleton_bound (f : Cube (Fin 7) → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : singletonSum f ≤ 3 / 2 := by
  classical
  have bits (x : Cube (Fin 7)) : ∃ b : Bool, f x = (sevenSign b : ℝ) := by
    rcases hf x with h | h
    · exact ⟨true, by simpa [sevenSign] using h⟩
    · exact ⟨false, by simpa [sevenSign] using h⟩
  obtain ⟨b,hb⟩ := bits (sevenPt ∅)
  obtain ⟨c,hc⟩ := bits (sevenPt Finset.univ)
  obtain ⟨hrow,htop⟩ := sevenRowsValid b c
  have ech (s t : SevenMask) : (sevenChar s t : ℝ) = character s (sevenPt t) := by
    unfold sevenChar character
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    cases e : sevenPt t i <;> norm_num [sevenSign,sign]
  have proj (s : SevenMask) : fourierCoeff f s *
      (∑ t : SevenMask, (sevenRow b c t.card : ℝ) * character s (sevenPt t)) =
      fourierCoeff f s * (∑ i : Fin 7, if s = {i} then (192 : ℝ) else 0) := by
    by_cases hs : s.card ≤ 3
    · apply congrArg (fourierCoeff f s * ·)
      simp_rw [← ech]
      exact_mod_cast hrow s hs
    · have hz : fourierCoeff f s = 0 := by
        by_contra hn
        have hle : s.card ≤ fourierDegree f :=
          Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
        exact hs (hle.trans hd)
      simp only [hz,zero_mul]
  have eqn : (∑ t : SevenMask, (sevenRow b c t.card : ℝ) * f (sevenPt t)) =
      192 * singletonSum f := by
    calc
      _ = ∑ t : SevenMask, ∑ s : SevenMask, fourierCoeff f s *
          ((sevenRow b c t.card : ℝ) * character s (sevenPt t)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← sevenInverse f (sevenPt t), Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : SevenMask, fourierCoeff f s *
          (∑ t : SevenMask, (sevenRow b c t.card : ℝ) * character s (sevenPt t)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ = ∑ s : SevenMask, fourierCoeff f s *
          (∑ i : Fin 7, if s = {i} then (192 : ℝ) else 0) :=
        Finset.sum_congr rfl fun s _ => proj s
      _ = _ := by
        simp only [Finset.mul_sum, mul_ite, mul_zero]
        rw [Finset.sum_comm]
        simp [singletonSum, Finset.mul_sum, mul_comm]
  have pt (t : SevenMask) : (sevenRow b c t.card : ℝ) * f (sevenPt t) ≤
      (sevenUpper b c t : ℝ) := by
    by_cases h0 : t = ∅
    · subst t
      simp [sevenUpper,hb]
    by_cases h1 : t = Finset.univ
    · subst t
      simp [sevenUpper,h0,hc]
    rw [sevenUpper, if_neg h0, if_neg h1, Int.cast_abs]
    rcases hf (sevenPt t) with h | h
    · rw [h, mul_neg_one]
      exact neg_le_abs _
    · rw [h, mul_one]
      exact le_abs_self _
  have bound := Finset.sum_le_sum (s := Finset.univ) (fun t _ => pt t)
  rw [eqn] at bound
  have upper : (∑ t : SevenMask, (sevenUpper b c t : ℝ)) ≤ 288 := by exact_mod_cast htop
  linarith only [bound,upper]
```
