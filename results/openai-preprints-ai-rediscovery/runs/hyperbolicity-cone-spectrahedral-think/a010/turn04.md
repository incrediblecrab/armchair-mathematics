```lean
def markedVec {ι : Type} (x : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

noncomputable def markedLinearForm {ι : Type} (a b : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

noncomputable def markedValue {ι : Type} (e x : ι → ℝ) (t : ℂ) :
    MvPolynomial ι ℝ →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) (fun i => (e i : ℂ) * t - (x i : ℂ))

theorem marked_line_value {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (t : ℂ) :
    Polynomial.aeval t (linePolynomial p e x) = markedValue e x t p := by
  let L : MvPolynomial ι ℝ →+* Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
  change Polynomial.aeval t (L p) = markedValue e x t p
  have hx (i : ι) : Polynomial.aeval t (L (MvPolynomial.X i)) =
      markedValue e x t (MvPolynomial.X i) := by simp [L, markedValue]
  induction p using MvPolynomial.induction_on
  · simp [L, markedValue]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p i hp
    simp only [map_mul, hp, hx]

theorem marked_form_value {ι : Type} (a b : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (u s : ℝ) (t : ℂ) :
    markedValue (markedVec e u) (markedVec x s) t (markedLinearForm a b) =
      markedValue e x t b + ((u : ℂ) * t - (s : ℂ)) * markedValue e x t a := by
  have ren (p : MvPolynomial ι ℝ) :
      markedValue (markedVec e u) (markedVec x s) t (MvPolynomial.rename some p) =
        markedValue e x t p := by
    induction p using MvPolynomial.induction_on
    · simp [markedValue]
    · rename_i p q hp hq
      simp only [map_add, hp, hq]
    · rename_i p i hp
      simp only [map_mul, hp, MvPolynomial.rename_X]
      simp [markedValue, markedVec]
  simp only [markedLinearForm, map_add, map_mul, ren]
  simp [markedValue, markedVec]

noncomputable def markedRatio {ι : Type} (a b : MvPolynomial ι ℝ) (e x : ι → ℝ)
    (t : ℂ) : ℂ :=
  t + markedValue e x t b / markedValue e x t a

theorem marked_value_ne_of_nonreal {ι : Type} {a : MvPolynomial ι ℝ} {e : ι → ℝ}
    (ha : IsHyperbolic a e) (x : ι → ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    markedValue e x t a ≠ 0 := by
  intro hz
  exact ht (ha.2.2 x t (by rwa [marked_line_value]))

theorem marked_ratio_im_ne {ι : Type} {a b : MvPolynomial ι ℝ} {e : ι → ℝ}
    (hF : IsHyperbolic (markedLinearForm a b) (markedVec e 1))
    (ha : IsHyperbolic a e) (x : ι → ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    (markedRatio a b e x t).im ≠ 0 := by
  intro hi
  let q := markedRatio a b e x t
  have hq : (q.re : ℂ) = q := by
    apply Complex.ext
    · simp
    · change 0 = (markedRatio a b e x t).im
      exact hi.symm
  have hn := marked_value_ne_of_nonreal ha x ht
  apply ht
  apply hF.2.2 (markedVec x q.re) t
  rw [marked_line_value, marked_form_value, Complex.ofReal_one, one_mul, hq]
  change markedValue e x t b +
    (t - (t + markedValue e x t b / markedValue e x t a)) * markedValue e x t a = 0
  rw [show t - (t + markedValue e x t b / markedValue e x t a) =
      -(markedValue e x t b / markedValue e x t a) by ring, neg_mul, div_mul_cancel₀ _ hn]
  ring

theorem marked_value_continuous {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ)
    (y : ℝ → ι → ℝ) (w : ℝ → ℂ) (hy : ∀ i, Continuous (fun s => y s i))
    (hw : Continuous w) : Continuous (fun s => markedValue e (y s) (w s) p) := by
  induction p using MvPolynomial.induction_on
  · rename_i r
    simpa [markedValue] using (continuous_const : Continuous (fun _ : ℝ => (r : ℂ)))
  · rename_i p q hp hq
    simpa only [map_add] using hp.add hq
  · rename_i p i hp
    have hx : Continuous (fun s => markedValue e (y s) (w s) (MvPolynomial.X i)) := by
      simpa [markedValue] using
        (show Continuous (fun s => (e i : ℂ) * w s - ((y s i : ℝ) : ℂ)) from
          (continuous_const.mul hw).sub (Complex.continuous_ofReal.comp (hy i)))
    simpa only [map_mul] using hp.mul hx

theorem marked_aeval_conjugate (p : Polynomial ℝ) (t : ℂ) :
    Polynomial.aeval (star t) p = star (Polynomial.aeval t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Complex.star_def, mul_comm]

theorem marked_glued_roots_of_seed {ι : Type} (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ)
    (hF : IsHyperbolic (markedLinearForm a b) (markedVec e 1))
    (hG : IsHyperbolic (markedLinearForm c d) (markedVec e 1))
    (ha : IsHyperbolic a e) (hc : IsHyperbolic c e)
    (hseed : 0 < (markedRatio a b e 0 Complex.I).im * (markedRatio c d e 0 Complex.I).im) :
    ∀ (x : ι → ℝ) (z : ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial
      (markedLinearForm (a * c) (b * c + a * d)) (markedVec e 2) (markedVec x z)) = 0 →
      t.im = 0 := by
  have upper (x : ι → ℝ) (z : ℝ) (t : ℂ) (ht : 0 < t.im)
      (hz : Polynomial.aeval t (linePolynomial
        (markedLinearForm (a * c) (b * c + a * d)) (markedVec e 2) (markedVec x z)) = 0) :
      False := by
    let w (s : ℝ) : ℂ := (((1 - s) ^ 2 : ℝ) : ℂ) * Complex.I + ((s ^ 2 : ℝ) : ℂ) * t
    let y (s : ℝ) (i : ι) : ℝ := s * x i
    have hw (s : ℝ) : 0 < (w s).im := by
      simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, mul_one, zero_mul, add_zero]
      by_cases hs : s = 0
      · simp [hs]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_ne_zero hs) ht)
    have cw : Continuous w := by dsimp [w]; fun_prop
    have cy (i : ι) : Continuous (fun s => y s i) := by dsimp [y]; fun_prop
    have cv (p : MvPolynomial ι ℝ) := marked_value_continuous p e y w cy cw
    have cr (A B : MvPolynomial ι ℝ) (hA : IsHyperbolic A e) :
        Continuous (fun s => (markedRatio A B e (y s) (w s)).im) :=
      Complex.continuous_im.comp (cw.add ((cv B).div (cv A)
        (fun s => marked_value_ne_of_nonreal hA (y s) (hw s).ne')))
    let k (s : ℝ) := (markedRatio a b e (y s) (w s)).im * (markedRatio c d e (y s) (w s)).im
    have ck : Continuous k := (cr a b ha).mul (cr c d hc)
    have h0 : 0 < k 0 := by simpa [k, w, y] using hseed
    have h1 : 0 < k 1 := by
      by_contra! hh
      have hi : (0 : ℝ) ∈ Set.Icc (-(k 0)) (-(k 1)) := ⟨by linarith, by linarith⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        ck.neg.continuousOn hi
      have hn : k s ≠ 0 := mul_ne_zero
        (marked_ratio_im_ne hF ha (y s) (hw s).ne') (marked_ratio_im_ne hG hc (y s) (hw s).ne')
      exact hn (neg_eq_zero.mp hs)
    have hpos : 0 < (markedRatio a b e x t).im * (markedRatio c d e x t).im := by
      simpa [k, w, y] using h1
    have hna := marked_value_ne_of_nonreal ha x ht.ne'
    have hnc := marked_value_ne_of_nonreal hc x ht.ne'
    rw [marked_line_value, marked_form_value] at hz
    simp only [map_add, map_mul] at hz
    push_cast at hz
    have he : markedRatio a b e x t + markedRatio c d e x t = (z : ℂ) := by
      unfold markedRatio
      field_simp [hna, hnc]
      linear_combination hz
    have him := congrArg Complex.im he
    simp only [Complex.add_im, Complex.ofReal_im] at him
    rw [show (markedRatio a b e x t).im = -(markedRatio c d e x t).im by linarith only [him],
      neg_mul] at hpos
    exact (not_lt_of_ge (mul_self_nonneg _)) (neg_pos.mp hpos)
  intro x z t hz
  rcases lt_trichotomy t.im 0 with h | h | h
  · have hs : 0 < (star t).im := by simpa [Complex.star_def] using neg_pos.mpr h
    exact (upper x z (star t) hs (by rw [marked_aeval_conjugate, hz, star_zero])).elim
  · exact h
  · exact (upper x z t h hz).elim
```
