```lean
namespace MovingMark

noncomputable section

def p : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2

def e : Fin 3 → ℝ := ![1, 0, 0]

def L (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, c; b, a, 0; c, 0, a]

def U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 0; 0, 1]

def J (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t^2, 0, t; 0, t^2 - 1, 0; t, 0, t^2]

def K (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := U.transpose * J t * U

private theorem line_eval (x : Fin 3 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e x) =
      (t - (x 0 : ℂ))^2 - (x 1 : ℂ)^2 - (x 2 : ℂ)^2 := by
  let F := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 3 => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  have hX (i : Fin 3) : F (MvPolynomial.X i) =
      Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i) := by simp [F]
  change Polynomial.aeval t
    (F (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)) = _
  simp [map_sub, map_pow, hX, e] <;> ring

private theorem roots_iff (x : Fin 3 → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e x) = 0 ↔
      t = ((x 0 - Real.sqrt ((x 1)^2 + (x 2)^2) : ℝ) : ℂ) ∨
      t = ((x 0 + Real.sqrt ((x 1)^2 + (x 2)^2) : ℝ) : ℂ) := by
  let r := Real.sqrt ((x 1)^2 + (x 2)^2)
  have hs : r^2 = (x 1)^2 + (x 2)^2 := Real.sq_sqrt (by positivity)
  have hc : (r : ℂ)^2 = (x 1 : ℂ)^2 + (x 2 : ℂ)^2 := by exact_mod_cast hs
  have hf : (t - (x 0 : ℂ))^2 - (x 1 : ℂ)^2 - (x 2 : ℂ)^2 =
      (t - ((x 0 : ℂ) - r)) * (t - ((x 0 : ℂ) + r)) := by linear_combination hc
  change _ ↔ t = ((x 0 - r : ℝ) : ℂ) ∨ t = ((x 0 + r : ℝ) : ℂ)
  simp only [line_eval, hf, Complex.ofReal_sub, Complex.ofReal_add, mul_eq_zero, sub_eq_zero]

private theorem hyp : IsHyperbolic p e := by
  refine ⟨⟨2, ?_⟩, ?_, ?_⟩
  · have hX (i : Fin 3) : (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
      first | apply MvPolynomial.isHomogeneous_X | exact?
    have hsq (i : Fin 3) : ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ)^2).IsHomogeneous 2 := by
      simpa [pow_two] using (hX i).mul (hX i)
    exact ((hsq 0).sub (hsq 1)).sub (hsq 2)
  · simp [p, e]
  · intro x t ht
    rcases (roots_iff x t).mp ht with rfl | rfl <;> simp

private theorem cone_iff (x : Fin 3 → ℝ) :
    x ∈ hyperbolicityCone p e ↔ Real.sqrt ((x 1)^2 + (x 2)^2) ≤ x 0 := by
  constructor
  · intro hx
    have hh := (hx _ ((roots_iff x _).mpr (Or.inl rfl))).2
    simpa only [Complex.ofReal_re, sub_nonneg] using hh
  · intro hx t ht
    have hr := Real.sqrt_nonneg ((x 1)^2 + (x 2)^2)
    rcases (roots_iff x t).mp ht with rfl | rfl
    · exact ⟨by simp, by simpa only [Complex.ofReal_re] using sub_nonneg.mpr hx⟩
    · exact ⟨by simp, by simpa only [Complex.ofReal_re] using add_nonneg (hr.trans hx) hr⟩

private theorem qform (a b c : ℝ) (v : Fin 3 → ℝ) :
    dotProduct (star v) ((L a b c).mulVec v) =
      a * ((v 0)^2 + (v 1)^2 + (v 2)^2) + 2 * v 0 * (b*v 1 + c*v 2) := by
  simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem psd_iff (a b c : ℝ) :
    (L a b c).PosSemidef ↔ Real.sqrt (b^2 + c^2) ≤ a := by
  let r := Real.sqrt (b^2 + c^2)
  change _ ↔ r ≤ a
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : r^2 = b^2 + c^2 := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    have test (u v w : ℝ) : 0 ≤ a*(u^2 + v^2 + w^2) + 2*u*(b*v+c*w) := by
      have hh := h.dotProduct_mulVec_nonneg (![u,v,w] : Fin 3 → ℝ)
      rw [qform] at hh
      simpa using hh
    by_cases hz : r = 0
    · rw [hz]
      simpa using test 1 0 0
    · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      have hh := test r (-b) (-c)
      have he : a*(r^2 + (-b)^2 + (-c)^2) + 2*r*(b*(-b)+c*(-c)) =
          (2*r^2)*(a-r) := by linear_combination (2*r-a)*hs
      rw [he] at hh
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))
  · intro hx
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro v
      rw [qform]
      rcases (hr.trans hx).eq_or_lt with ha | ha
      · have hz : r = 0 := le_antisymm (hx.trans_eq ha.symm) hr
        have hbc : b^2 + c^2 = 0 := by simpa [hz] using hs.symm
        have hb₂ : b^2 = 0 := by linarith [sq_nonneg b, sq_nonneg c]
        have hc₂ : c^2 = 0 := by linarith
        have hb : b = 0 := by simpa using hb₂
        have hc : c = 0 := by simpa using hc₂
        simp [← ha, hb, hc]
      · have hd : 0 ≤ a^2 - (b^2 + c^2) := by
          nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hx) (add_nonneg ha.le hr)]
        have hh : 0 ≤ a * (a*((v 0)^2 + (v 1)^2 + (v 2)^2) +
              2*v 0*(b*v 1 + c*v 2)) := by
          nlinarith only [sq_nonneg (a*v 1 + b*v 0), sq_nonneg (a*v 2 + c*v 0),
            mul_nonneg hd (sq_nonneg (v 0))]
        exact nonneg_of_mul_nonneg_right hh ha

private def coeff : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![L 1 0 0, L 0 1 0, L 0 0 1]

private theorem pencil_sum (x : Fin 3 → ℝ) :
    (∑ i, x i • coeff i) = L (x 0) (x 1) (x 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, coeff, L, Matrix.add_apply, Matrix.smul_apply]

private theorem K_eq (t : ℝ) : K t = !![2*t^2-1, t; t, t^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, U, J, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring

/-- An exact cone pencil need not have a constant marked eigenvector.
On the slice `L t 0 (-1) - s • (U * U.transpose)`, the boundary factor is
`t² - 1 - 2ts`. Clearing the resolvent denominator `t(t²-1)` gives the
marked branch `2t²`. Its complementary gap is `t²+1`, and even on `t > 1`
the branch has no common nonzero eigenvector. -/
theorem exact_pencil_with_moving_mark :
    IsHyperbolic p e ∧ IsSpectrahedral (hyperbolicityCone p e) ∧
    (∀ x, x ∈ hyperbolicityCone p e ↔ (L (x 0) (x 1) (x 2)).PosSemidef) ∧
    U * U.transpose = L 1 1 0 ∧
    (∀ t s : ℝ, MvPolynomial.eval (![t-s,-s,-1] : Fin 3 → ℝ) p = t^2-1-2*t*s) ∧
    (∀ t : ℝ, L t 0 (-1) * J t = (t*(t^2-1)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ t : ℝ, (K t).mulVec ![t,1] = (2*t^2) • (![t,1] : Fin 2 → ℝ) ∧
      (K t).mulVec ![1,-t] = (t^2-1) • (![1,-t] : Fin 2 → ℝ)) ∧
    (∀ v : Fin 2 → ℝ, (∀ t : ℝ, 1 < t → (K t).mulVec v = (2*t^2) • v) → v = 0) := by
  have hcone (x : Fin 3 → ℝ) :
      x ∈ hyperbolicityCone p e ↔ (L (x 0) (x 1) (x 2)).PosSemidef :=
    (cone_iff x).trans (psd_iff _ _ _).symm
  refine ⟨hyp, ⟨3, by decide, coeff, ?_, ?_⟩, hcone, ?_, ?_, ?_, ?_, ?_⟩
  · have symm (a b c : ℝ) : (L a b c).IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro i
    fin_cases i <;> exact symm _ _ _
  · apply Set.ext
    intro x
    change x ∈ hyperbolicityCone p e ↔ (∑ i, x i • coeff i).PosSemidef
    rw [pencil_sum]
    exact hcone x
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, L, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  · intro t s
    simp [p] <;> ring
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, J, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;>
      ring
  · intro t
    rw [K_eq]
    constructor <;> funext i <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · intro v hv
    have row (t : ℝ) (ht : 1 < t) :
        (2*t^2-1)*v 0 + t*v 1 = (2*t^2)*v 0 := by
      have hh := congrFun (hv t ht) 0
      rw [K_eq] at hh
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hh
    have h₂ := row 2 (by norm_num)
    have h₃ := row 3 (by norm_num)
    funext i
    fin_cases i <;> change v _ = 0 <;> linarith only [h₂, h₃]

end
end MovingMark
```
