```lean
noncomputable section

def fm4Diag (a b c d : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![(a:ℂ)+M 0 0, M 0 1, M 0 2, M 0 3;
     M 1 0, (b:ℂ)+M 1 1, M 1 2, M 1 3;
     M 2 0, M 2 1, (c:ℂ)+M 2 2, M 2 3;
     M 3 0, M 3 1, M 3 2, (d:ℂ)+M 3 3]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem fm4Slice (a b : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (fm4Diag a b 1 1 M).det - (fm4Diag a b 1 0 M).det -
      (fm4Diag a b 0 1 M).det + (fm4Diag a b 0 0 M).det =
      ((a:ℂ)+M 0 0)*((b:ℂ)+M 1 1) - M 0 1*M 1 0 := by
  unfold fm4Diag
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, Matrix.det_isEmpty, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero]
  dsimp
  simp (config := { decide := true }) [Fin.succAbove] <;> ring!

-- The fully polarized quartic restricted to w = (s,t,u,0).
def fm4Target (a b c d s t u : ℂ) : ℂ :=
  a*b*c*d + (a*b*c+a*b*d+a*c*d+b*c*d)*(s+t+u)/4 +
    (a*b+a*c+a*d+b*c+b*d+c*d)*(s*t+s*u+t*u)/6 +
    (a+b+c+d)*s*t*u/4

def fm4Linear (A B C : Matrix (Fin 4) (Fin 4) ℂ) (s t u : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (s:ℂ)*A i j + (t:ℂ)*B i j + (u:ℂ)*C i j

theorem fm4OffProduct {A B C D S T : ℂ}
    (h : ∀ a b : ℝ, ((a:ℂ)+A)*((b:ℂ)+B)-C*D =
      (a:ℂ)*b + ((a:ℂ)+b)*S + T) : C*D = S^2-T := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h00 h01 h10
  have ha : A = S := by linear_combination h01 - h00
  have hb : B = S := by linear_combination h10 - h00
  rw [ha, hb] at h00
  linear_combination -h00

-- Even arbitrary complex coefficient matrices for w cannot repair this ansatz.
theorem fm4_no_diag_linear :
    ¬ ∃ A B C : Matrix (Fin 4) (Fin 4) ℂ, ∀ a b c d s t u : ℝ,
      (fm4Diag a b c d (fm4Linear A B C s t u)).det = fm4Target a b c d s t u := by
  rintro ⟨A, B, C, h⟩
  have hv (s t u : ℝ) :
      fm4Linear A B C s t u 0 1 * fm4Linear A B C s t u 1 0 =
        (((s:ℂ)+t+u)/4)^2 - ((s:ℂ)*t+(s:ℂ)*u+(t:ℂ)*u)/6 := by
    apply fm4OffProduct (A := fm4Linear A B C s t u 0 0)
      (B := fm4Linear A B C s t u 1 1)
    intro a b
    rw [← fm4Slice a b (fm4Linear A B C s t u)]
    simp only [h, fm4Target, Complex.ofReal_zero, Complex.ofReal_one]
    ring
  have h1 := hv 1 0 0
  have h2 := hv 0 1 0
  have h3 := hv 0 0 1
  have h12 := hv 1 1 0
  have h13 := hv 1 0 1
  have h23 := hv 0 1 1
  norm_num [fm4Linear] at h1 h2 h3 h12 h13 h23
  have e12 : A 0 1*B 1 0 + B 0 1*A 1 0 = -(1/24) := by
    linear_combination h12 - h1 - h2
  have e13 : A 0 1*C 1 0 + C 0 1*A 1 0 = -(1/24) := by
    linear_combination h13 - h1 - h3
  have e23 : B 0 1*C 1 0 + C 0 1*B 1 0 = -(1/24) := by
    linear_combination h23 - h2 - h3
  have rankTwo (a b c d e f : ℂ) :
      (2*(a*d))*(2*(b*e))*(2*(c*f)) + 2*(a*e+b*d)*(a*f+c*d)*(b*f+c*e) -
      (2*(a*d))*(b*f+c*e)^2 - (2*(b*e))*(a*f+c*d)^2 -
      (2*(c*f))*(a*e+b*d)^2 = 0 := by ring
  have hg := rankTwo (A 0 1) (B 0 1) (C 0 1) (A 1 0) (B 1 0) (C 1 0)
  rw [h1, h2, h3, e12, e13, e23] at hg
  norm_num at hg

end
```
