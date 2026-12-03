```lean
theorem twoBand_diamond_aperture (a b t : ℝ) (hc : |a| + |b| = 1)
    (ht : |t| ≤ 1) :
    let W := 1 + (|b| - |a|) * t
    let aperture := fun (c L : ℝ) => Icc (c - L/2) (c + L/2)
    0 ≤ W ∧
    (t ≤ 0 → aperture 0 (1+t) ⊆ aperture (a*t) W ∧
      aperture (b*t) W ⊆ aperture 0 (1-t)) ∧
    (0 ≤ t → aperture (a*t) W ⊆ aperture 0 (1+t) ∧
      aperture 0 (1-t) ⊆ aperture (b*t) W) := by
  intro W aperture
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hW : W = |a|*(1-t) + |b|*(1+t) := by
    dsimp [W]
    linarith only [hc]
  have nest {x y L M : ℝ} (h : 2*|x-y|+L ≤ M) :
      aperture x L ⊆ aperture y M := by
    intro z hz
    obtain ⟨hl,hr⟩ : x-L/2 ≤ z ∧ z ≤ x+L/2 := hz
    have H₁ := le_abs_self (x-y)
    have H₂ := neg_le_abs (x-y)
    constructor <;> linarith
  have h₁ : W = 1+t-2*|a| * t := by
    dsimp [W]
    linear_combination t*hc
  have h₂ : W = 1-t+2*|b| * t := by
    dsimp [W]
    linear_combination -t*hc
  refine ⟨?_,?_,?_⟩
  · rw [hW]
    obtain ⟨hl,hr⟩ := abs_le.mp ht
    exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hb (by linarith))
  · intro hn
    constructor
    · apply nest
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonpos hn, h₁]
      linarith
    · apply nest
      rw [sub_zero, abs_mul, abs_of_nonpos hn, h₂]
      linarith
  · intro hp
    constructor
    · apply nest
      rw [sub_zero, abs_mul, abs_of_nonneg hp, h₁]
      linarith
    · apply nest
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg hp, h₂]
      linarith

theorem twoBand_diamond_price (a b p q : ℝ) (hc : |a| + |b| = 1)
    (hside : 2*(a*p + b*q) ≤ (|b|-|a|)^2/4) :
    let A := (p-a)^2 + (q-b)^2 - (|b|-|a|)^2/4
    0 < A ∧ 1/Real.sqrt A ≤ 1/Real.sqrt (p^2+q^2+1/2) := by
  intro A
  have hsq : (|a|+|b|)^2 = 1 := by rw [hc]; norm_num
  have he : a^2+b^2 = (1+(|b|-|a|)^2)/2 := by
    nlinarith only [hsq, sq_abs a, sq_abs b]
  have h : p^2+q^2+1/2 ≤ A := by
    dsimp [A]
    nlinarith only [hside,he]
  have hr : 0 < p^2+q^2+1/2 := by positivity
  exact ⟨hr.trans_le h,one_div_le_one_div_of_le (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt h)⟩

theorem twoBand_halfplane_cone {ι : Type*} (p q : ι → ℝ)
    (u v : ℝ) (hu : 0 < |u|+|v|) (h : ∀ i, u*p i + v*q i ≤ 0) :
    ∃ a b : ℝ, |a|+|b| = 1 ∧ ∀ i,
      let A := (p i-a)^2+(q i-b)^2-(|b|-|a|)^2/4
      0 < A ∧ 1/Real.sqrt A ≤ 1/Real.sqrt ((p i)^2+(q i)^2+1/2) := by
  let d := |u|+|v|
  have hd : 0 < d := hu
  have hc : |u/d|+|v/d| = 1 := by
    rw [abs_div,abs_div,abs_of_pos hd,← add_div]
    exact div_self hd.ne'
  refine ⟨u/d,v/d,hc,fun i => twoBand_diamond_price _ _ _ _ hc ?_⟩
  have H := div_nonpos_of_nonpos_of_nonneg (h i) hd.le
  have he : u/d*p i + v/d*q i = (u*p i+v*q i)/d := by ring
  rw [he]
  nlinarith only [H,sq_nonneg (|v/d|-|u/d|)]
```
