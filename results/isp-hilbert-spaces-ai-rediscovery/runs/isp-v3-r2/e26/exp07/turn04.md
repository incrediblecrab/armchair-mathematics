```lean
open Filter Topology
open scoped BigOperators

theorem finite_mixture_extract_pinned_budget
    {ι : Type*} [Fintype ι] (w pin energy loss : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp1 : ∀ i, pin i ≤ 1) (hE0 : ∀ i, 0 ≤ energy i) (hL0 : ∀ i, 0 ≤ loss i)
    {δ C ε : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hε : 0 < ε)
    (hp : δ ≤ ∑ i, w i * pin i) (hE : ∑ i, w i * energy i ≤ C)
    (hL : ∑ i, w i * loss i ≤ ε) :
    ∃ i, δ / 4 ≤ pin i ∧ energy i ≤ (4 / δ) * C ∧ loss i ≤ (4 / δ) * ε := by
  classical
  let s (i : ι) := energy i / C + loss i / ε
  have havg : (∑ i, w i * s i) ≤ 2 := by
    simp only [s, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
    linarith [(div_le_one hC).mpr hE, (div_le_one hε).mpr hL]
  have hcharge : (∑ i, w i * (δ / 4 * s i)) ≤ δ / 2 := calc
    _ = δ / 4 * (∑ i, w i * s i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ δ / 4 * 2 := mul_le_mul_of_nonneg_left havg (by positivity)
    _ = _ := by ring
  have hex : ∃ i, δ / 4 + δ / 4 * s i ≤ pin i := by
    by_contra! h
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hw i))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul] at hh
    linarith
  obtain ⟨i, hi⟩ := hex
  have h₁ := div_nonneg (hE0 i) hC.le
  have h₂ := div_nonneg (hL0 i) hε.le
  have hpos : 0 ≤ δ / 4 * s i := mul_nonneg (by positivity) (add_nonneg h₁ h₂)
  have hsi : s i ≤ 4 / δ := (le_div_iff₀ hδ).mpr (by nlinarith [hp1 i])
  dsimp only [s] at hsi
  exact ⟨i, by linarith, (div_le_iff₀ hC).mp (by linarith),
    (div_le_iff₀ hε).mp (by linarith)⟩

theorem compact_joint_pin_moments_give_invariant
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {K : Set H} (hK : IsCompact K)
    (u v : ℕ → H) (huK : ∀ n, u n ∈ K)
    (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1)
    (a e : H) (ha : ‖a‖ ≤ 1) (he : ‖e‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hpin : ∀ n, δ ≤ ‖inner ℂ a (u n)‖ * ‖inner ℂ (v n) e‖)
    (hm : ∀ k : ℕ, Tendsto
      (fun n => inner ℂ (v n) (((ContinuousLinearMap.adjoint T) ^ k) (u n)))
      atTop (𝓝 0)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M := by
  let A := ContinuousLinearMap.adjoint T
  have hleft (n : ℕ) : ‖inner ℂ a (u n)‖ ≤ ‖u n‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have htest (n : ℕ) (w : H) : ‖inner ℂ (v n) w‖ ≤ ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv n))
  have hupin (n : ℕ) : δ ≤ ‖u n‖ :=
    (hpin n).trans ((mul_le_of_le_one_right (norm_nonneg _) ((htest n e).trans he)).trans
      (hleft n))
  have hvpin (n : ℕ) : δ ≤ ‖inner ℂ (v n) e‖ :=
    (hpin n).trans (mul_le_of_le_one_left (norm_nonneg _) ((hleft n).trans (hu n)))
  have hpoly (p : Polynomial ℂ) : Tendsto
      (fun n => inner ℂ (v n) ((Polynomial.aeval A p) (u n))) atTop (𝓝 0) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, add_apply, inner_add_right, add_zero] using hp.add hq
    | monomial k c =>
      simpa [A, ← Polynomial.C_mul_X_pow_eq_monomial, mul_apply_eq_comp,
        ContinuousLinearMap.algebraMap_apply, inner_smul_right] using (hm k).const_mul c
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq huK
  have hx : δ ≤ ‖x‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim.norm
    (fun n => hupin (φ n))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hδ.not_ge (by simpa only [norm_zero] using hx)
  refine adjoint_polynomial_gap_gives_invariant T e x hx0 hδ ?_
  intro p
  let B : H →L[ℂ] H := Polynomial.aeval A p
  have hbound (n : ℕ) : δ ≤ ‖e - B (u n)‖ + ‖inner ℂ (v n) (B (u n))‖ := calc
    δ ≤ ‖inner ℂ (v n) e‖ := hvpin n
    _ = ‖inner ℂ (v n) (e - B (u n)) + inner ℂ (v n) (B (u n))‖ := by
      rw [inner_sub_right, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (htest n _) le_rfl)
  have h₁ : Tendsto (fun n => ‖e - B (u (φ n))‖) atTop (𝓝 ‖e - B x‖) :=
    (tendsto_const_nhds.sub (B.continuous.continuousAt.tendsto.comp hlim)).norm
  have hc : Tendsto (fun n => inner ℂ (v (φ n)) (B (u (φ n)))) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, B] using (hpoly p).comp hφ.tendsto_atTop
  have h₂ : Tendsto (fun n => ‖inner ℂ (v (φ n)) (B (u (φ n)))‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hc.norm
  simpa only [add_zero] using
    le_of_tendsto_of_tendsto' tendsto_const_nhds (h₁.add h₂) (fun n => hbound (φ n))
```
