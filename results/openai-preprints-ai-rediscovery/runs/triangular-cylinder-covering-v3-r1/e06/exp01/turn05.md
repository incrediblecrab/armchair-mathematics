```lean
theorem twoBand_cone_aperture {t : ℝ} (ht : |t| ≤ 1) :
    let X := 1+t
    let Y := 1-t
    let L := t-X/2
    let R := t+X/2
    0 ≤ X ∧ 0 ≤ Y ∧ L = -Y/2 ∧
      (t ≤ 0 → R ≤ Y/2) ∧ (0 ≤ t → Y/2 ≤ R) := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  dsimp only
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · ring
  constructor <;> intro h <;> linarith

theorem twoBand_cone_line_quadratic (p q a b t : ℝ) :
    ((1+t)/2)^2-(a+p*t)^2-(b+q*t-t)^2 =
      (1/4-a^2-b^2)+(1/2-2*a*p-2*b*(q-1))*t -
      (p^2+(q-1)^2-1/4)*t^2 := by ring

theorem twoBand_cone_single_price {p q : ℝ} (hq : q ≤ 1/8) :
    1/Real.sqrt (p^2+(q-1)^2-1/4) ≤ 1/Real.sqrt (p^2+q^2+1/2) := by
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_le_sqrt
  linarith only [hq] <;> ring_nf at * <;> linarith

theorem twoBand_cone_pair_price {p q : ℝ} (hq : 15*q^2 ≤ p^2+3/4) :
    (1/Real.sqrt (p^2+(q-1)^2-1/4) +
     1/Real.sqrt (p^2+(q+1)^2-1/4))/2 ≤
      1/Real.sqrt (p^2+q^2+1/2) := by
  let R := p^2+q^2+1/2
  let A := R+1/4-2*q
  let B := R+1/4+2*q
  have hr : 0 < R := by dsimp [R]; positivity
  have hbudget : 4*q^2 ≤ (R+1/4)/4 := by dsimp [R]; linarith only [hq]
  have hprod : R*(A+B) ≤ 2*(A*B) := by
    dsimp [A,B]
    nlinarith only [hbudget]
  have hsum : 0 < A+B := by dsimp [A,B]; linarith
  have hpos : 0 < A*B := by linarith only [mul_pos hr hsum,hprod]
  obtain ⟨ha,hb⟩ : 0 < A ∧ 0 < B := by
    rcases mul_pos_iff.mp hpos with h | h
    · exact h
    · linarith [h.1,h.2]
  let a := Real.sqrt A
  let b := Real.sqrt B
  let r := Real.sqrt R
  have ha' : 0 < a := Real.sqrt_pos.mpr ha
  have hb' : 0 < b := Real.sqrt_pos.mpr hb
  have hr' : 0 < r := Real.sqrt_pos.mpr hr
  have h₁ : a^2 = A := Real.sq_sqrt ha.le
  have h₂ : b^2 = B := Real.sq_sqrt hb.le
  have h₃ : r^2 = R := Real.sq_sqrt hr.le
  have h : ((a+b)*r)^2 ≤ (2*a*b)^2 := by
    have H := mul_nonneg (sq_nonneg (a-b)) hr.le
    rw [← h₁, ← h₂] at hprod
    rw [mul_pow,h₃]
    nlinarith only [hprod,H]
  have h' : (a+b)*r ≤ 2*a*b := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
  have heA : p^2+(q-1)^2-1/4 = A := by dsimp [A,R]; ring
  have heB : p^2+(q+1)^2-1/4 = B := by dsimp [B,R]; ring
  rw [heA,heB]
  change (1/a+1/b)/2 ≤ 1/r
  rw [div_add_div _ _ ha'.ne' hb'.ne', div_div,
    div_le_div_iff₀ (by positivity) hr']
  linarith only [h']
```
