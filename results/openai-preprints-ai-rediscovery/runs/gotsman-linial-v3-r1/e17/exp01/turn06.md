```lean
noncomputable def frMix (w a b : ℝ) : ℝ := w*a + (1-w)*b

private theorem frCov (w a b c e : ℝ) :
    frMix w (a*c) (b*e) - frMix w a b * frMix w c e =
      w*(1-w)*(a-b)*(c-e) := by
  unfold frMix
  ring

-- A degree-four identity in the first and second pivot moments.
-- It holds for signed weights as well as probability weights.
theorem frCovRankOne {I : Type*} (w : ℝ) (a b : I → ℝ)
    (i j k : I) (ha : a i * a i = 1) (hb : b i * b i = 1) :
    (1 - (frMix w (a i) (b i))^2) *
      (frMix w (a j * a k) (b j * b k) -
        frMix w (a j) (b j) * frMix w (a k) (b k)) =
    (frMix w (a i * a j) (b i * b j) -
        frMix w (a i) (b i) * frMix w (a j) (b j)) *
      (frMix w (a i * a k) (b i * b k) -
        frMix w (a i) (b i) * frMix w (a k) (b k)) := by
  have h : frMix w (a i * a i) (b i * b i) = 1 := by
    rw [ha, hb]
    unfold frMix
    ring
  rw [← h, pow_two]
  simp only [frCov]
  ring

-- With all first moments frozen, unequal nonzero weights determine both
-- decoded points, in order, not merely their unordered pair.
theorem frUnequalPin {w a b c e : ℝ}
    (h₀ : w ≠ 0) (h₁ : w ≠ 1) (h₂ : 2*w ≠ 1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1)
    (h : frMix w a b = frMix w c e) : a = c ∧ b = e := by
  unfold frMix at h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;>
    constructor <;> first
      | rfl
      | (exfalso; first
          | exact h₀ (by linarith only [h])
          | exact h₁ (by linarith only [h])
          | exact h₂ (by linarith only [h])
          | linarith only [h])

-- On an equal-weight frozen assignment pick i with A_i=0. On active
-- coordinates A_j=0 the decoded signs are ±M_ij. The rank identity gives
-- M_ij M_ik = M_jk, so two active factors cost degree two, not four.
theorem frActivePair (A : ℝ) (u v t : ℝ) (hA : A = 0)
    (h : (1-A^2)*(t-0*0) = (u-A*0)*(v-A*0)) : u*v = t := by
  simpa [hA] using h.symm

noncomputable def frPairedPoly {I : Type*} {m : ℕ}
    (M : I → I → MvPolynomial (Fin m) ℝ) :
    List I → MvPolynomial (Fin m) ℝ
  | [] => 1
  | [_] => 0
  | i :: j :: l => M i j * frPairedPoly M l

theorem frPairedDegree {I : Type*} {m : ℕ}
    (M : I → I → MvPolynomial (Fin m) ℝ) (hM : ∀ i j, (M i j).totalDegree ≤ 2) :
    ∀ l : List I, (frPairedPoly M l).totalDegree ≤ l.length
  | [] => by simp [frPairedPoly]
  | [_] => by simp [frPairedPoly]
  | i :: j :: l => by
    change (M i j * frPairedPoly M l).totalDegree ≤ l.length + 1 + 1
    have hm : (M i j * frPairedPoly M l).totalDegree ≤
        (M i j).totalDegree + (frPairedPoly M l).totalDegree := by exact?
    have ht := frPairedDegree M hM l
    have hp := hM i j
    omega

-- This is the exact normalized decoded pivot moment on a list of active
-- coordinates. Pinned coordinates only multiply it by a constant sign.
theorem frPairedValue {I : Type*} {m : ℕ}
    (M : I → I → MvPolynomial (Fin m) ℝ) (x : Cube m) (u : I → ℝ)
    (hM : ∀ i j, polynomialValue (M i j) x = u i * u j) :
    ∀ l : List I, polynomialValue (frPairedPoly M l) x =
      ((l.map u).prod + (l.map (fun i => -u i)).prod)/2
  | [] => by norm_num [frPairedPoly, polynomialValue]
  | [_] => by simp [frPairedPoly, polynomialValue]
  | i :: j :: l => by
    have h := frPairedValue M x u hM l
    change MvPolynomial.eval (cubeCoord x) (M i j * frPairedPoly M l) = _
    rw [map_mul]
    change polynomialValue (M i j) x * polynomialValue (frPairedPoly M l) x = _
    rw [hM, h]
    simp only [List.map_cons, List.prod_cons]
    ring
```
