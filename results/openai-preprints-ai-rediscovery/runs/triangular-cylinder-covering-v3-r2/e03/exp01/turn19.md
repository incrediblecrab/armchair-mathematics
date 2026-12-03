```lean
-- The layer comparison gives three inequalities. These are precisely the
-- nonnegativity tests for the three old vertex weights; the apex weight is r.
theorem capPyramid_mem_of_layer (H : Set (Fin 3 → ℝ)) (hH : Convex ℝ H)
    (A B C e r y t : ℝ) (hs : A+B+C = 1) (hr : 0 ≤ r)
    (hU : r*A ≤ 1-t) (hV : r*B ≤ (t+y)/2) (hW : r*C ≤ (t-y)/2)
    (h₀ : ![1,0,0] ∈ H) (h₁ : ![0,1,1] ∈ H) (h₂ : ![0,-1,1] ∈ H)
    (h₃ : ![A+e,B-C,B+C] ∈ H) :
    ![1-t+e*r,y,t] ∈ H := by
  let Z : Fin 4 → (Fin 3 → ℝ) :=
    ![![1,0,0], ![0,1,1], ![0,-1,1], ![A+e,B-C,B+C]]
  let w : Fin 4 → ℝ := ![1-t-r*A, (t+y)/2-r*B, (t-y)/2-r*C, r]
  have hw (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith
  have hZ (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : Z i ∈ H := by
    fin_cases i <;> simp [Z,h₀,h₁,h₂,h₃]
  have hsum : ∑ i : Fin 4, w i = 1 := by
    have hh : r*(A+B+C) = r := by rw [hs,mul_one]
    simp [Fin.sum_univ_four,w] <;> linarith only [hh]
  have hvec : ∑ i : Fin 4, w i • Z i = ![1-t+e*r,y,t] := by
    funext j
    fin_cases j <;>
      simp [Fin.sum_univ_four,w,Z,Pi.smul_apply,smul_eq_mul] <;> ring
  rw [← hvec]
  exact hH.sum_mem hw hsum hZ

-- The reference tetrahedron extends the two positive axial endpoints by e.
-- Its whole lower projected triangle lies in the disk, and every ball chord
-- above that triangle fits between its x-faces. Swapping x,y and t,1-t
-- gives the upper half.
theorem capReference_lower_chords (e t y : ℝ) (he : 0 ≤ e)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hy : -t ≤ y) (hy' : y ≤ (1+e)*t) :
    (y-e/4)^2+(t-1/2)^2 ≤ (1/2+e/4)^2 ∧
    ∀ x : ℝ, |x-e/4| ≤ 1/2+e/4 →
      -(1-t) ≤ x ∧ x ≤ (1+e)*(1-t) := by
  have het := mul_le_mul_of_nonneg_left ht' he
  have hsq : (y-e/4)^2 ≤ (t+e/4)^2 :=
    sq_le_sq' (by linarith) (by linarith)
  constructor
  · have hh := mul_nonpos_of_nonpos_of_nonneg
      (show t-1/2 ≤ 0 by linarith) (show 0 ≤ 2*t+e/2 by linarith)
    nlinarith only [hsq,hh]
  · intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    have hh := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1-t by linarith) (show 0 ≤ 1+e by linarith)
    exact ⟨by linarith, by linarith⟩
```
