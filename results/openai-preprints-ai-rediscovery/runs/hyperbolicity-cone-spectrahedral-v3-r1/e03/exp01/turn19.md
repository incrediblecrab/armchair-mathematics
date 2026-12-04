```lean
open scoped BigOperators

def hpStable {ι : Type} (p : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.eval₂ Complex.ofRealHom z p ≠ 0

private theorem hp_line_eval {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) (z : ℂ) :
    Polynomial.aeval z (linePolynomial p e x) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun i => (e i : ℂ) * z - (x i : ℂ)) p := by
  classical
  unfold linePolynomial
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  simp

private theorem hp_eval_complex_smul {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval₂ Complex.ofRealHom (c • z) p =
      c ^ d * MvPolynomial.eval₂ Complex.ofRealHom z p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hpow (s : Finset ι) : (∏ i ∈ s, c ^ m i) = c ^ (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [hi, ih, pow_add]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, hpow,
    ← hd.degree_eq_sum_deg_support hm]
  ring

private theorem hpStable_root_rotation {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (hs : hpStable p) {z : ι → ℂ}
    (hz : MvPolynomial.eval₂ Complex.ofRealHom z p = 0) (c : ℂ) :
    ∃ i, (c * z i).im ≤ 0 := by
  by_contra! h
  have hn := hs (c • z) (fun i => by
    change 0 < (c * z i).im
    exact h i)
  apply hn
  rw [hp_eval_complex_smul hd, hz, mul_zero]

theorem hpStable_root_interval {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (hs : hpStable p) (e x : ι → ℝ)
    (he : ∀ i, 0 < e i) (t : ℂ) (ht : Polynomial.aeval t (linePolynomial p e x) = 0) :
    t.im = 0 ∧ (∃ i, x i / e i ≤ t.re) ∧ (∃ j, t.re ≤ x j / e j) := by
  let z (i : ι) := (e i : ℂ) * t - (x i : ℂ)
  have hz : MvPolynomial.eval₂ Complex.ofRealHom z p = 0 :=
    (hp_line_eval p e x t).symm.trans ht
  obtain ⟨i, hi⟩ := hpStable_root_rotation hd hs hz 1
  obtain ⟨j, hj⟩ := hpStable_root_rotation hd hs hz (-1)
  have hip : e i * t.im ≤ 0 := by simpa [z, Complex.mul_im] using hi
  have hjp : 0 ≤ e j * t.im := by simpa [z, Complex.mul_im] using hj
  have him : t.im = 0 := by
    rcases lt_trichotomy t.im 0 with h | h | h
    · exact False.elim ((not_lt_of_ge hjp) (mul_neg_of_pos_of_neg (he j) h))
    · exact h
    · exact False.elim ((not_lt_of_ge hip) (mul_pos (he i) h))
  obtain ⟨k, hk⟩ := hpStable_root_rotation hd hs hz (-Complex.I)
  obtain ⟨l, hl⟩ := hpStable_root_rotation hd hs hz Complex.I
  refine ⟨him, ⟨k, (div_le_iff₀ (he k)).mpr ?_⟩, ⟨l, (le_div_iff₀ (he l)).mpr ?_⟩⟩
  · simp [z, Complex.mul_im, Complex.mul_re] at hk
    linarith
  · simp [z, Complex.mul_im, Complex.mul_re] at hl
    linarith

theorem hpStable_orthant_subset {ι : Type} {p : MvPolynomial ι ℝ} {d : ℕ}
    (hd : p.IsHomogeneous d) (hs : hpStable p) (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    {x : ι → ℝ | ∀ i, 0 ≤ x i} ⊆ hyperbolicityCone p e := by
  intro x hx t ht
  obtain ⟨hi, ⟨i, hlo⟩, _⟩ := hpStable_root_interval hd hs e x he t ht
  exact ⟨hi, (div_nonneg (hx i) (he i).le).trans hlo⟩

theorem hpStable_pencil_coefficients_psd {ι : Type} [Fintype ι] {p : MvPolynomial ι ℝ}
    {d : ℕ} (hd : p.IsHomogeneous d) (hs : hpStable p) (e : ι → ℝ)
    (he : ∀ i, 0 < e i) {N : ℕ} (A : ι → Matrix (Fin N) (Fin N) ℝ)
    (hrep : hyperbolicityCone p e = {x : ι → ℝ | (∑ j, x j • A j).PosSemidef}) :
    ∀ i, (A i).PosSemidef := by
  classical
  intro i
  let x : ι → ℝ := Pi.single i 1
  have hx : ∀ j, 0 ≤ x j := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [x]
    · simp [x, hj, Ne.symm hj]
  have hcone : x ∈ hyperbolicityCone p e := hpStable_orthant_subset hd hs e he hx
  rw [hrep] at hcone
  change (∑ j, x j • A j).PosSemidef at hcone
  have heq : ∑ j, x j • A j = A i := by
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hj
      simp [x, hj, Ne.symm hj]
    · simp
  simpa only [heq] using hcone
```
