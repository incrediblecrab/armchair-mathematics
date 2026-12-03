```lean
open Filter Topology

section EndpointEnergy

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def endpointK (T : H →L[ℂ] H) (u : H) (a b : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ ((fun j : ℕ => ((T : H → H)^[j]) u) '' Set.Icc a b)

def endpointProjectsOnto (E : H →L[ℂ] H) (K : Submodule ℂ H) : Prop :=
  ∀ x : H, E x ∈ K ∧ ∀ y ∈ K, inner ℂ y (x - E x) = 0

theorem endpoint_projector_bounds (T A : H →L[ℂ] H)
    (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (A y))
    (u : H) (a b : ℕ) (E : ℕ → H →L[ℂ] H)
    (hP : ∀ i, endpointProjectsOnto (E i) (endpointK T u a (b+i))) :
    (∀ i x, ‖E i x‖ ≤ ‖x‖) ∧
    (∀ i x, ‖E i (A x)‖ ≤ ‖A‖ * ‖E (i+1) x‖) := by
  have hstep (i : ℕ) : endpointK T u a (b+i) ≤
      (endpointK T u a (b+(i+1))).comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change a ≤ j ∧ j ≤ b+i at hj
    change T (((T : H → H)^[j]) u) ∈ endpointK T u a (b+(i+1))
    rw [← Function.iterate_succ_apply' (T : H → H) j u]
    apply Submodule.subset_span
    exact ⟨j+1, ⟨by omega, by omega⟩, rfl⟩
  have hentry (i : ℕ) (x y : H) (hy : y ∈ endpointK T u a (b+i)) :
      inner ℂ y (E i x) = inner ℂ y x := by
    have h := (hP i x).2 y hy
    rw [inner_sub_right, sub_eq_zero] at h
    exact h.symm
  have hnorm (y z : H) (he : inner ℂ y y = inner ℂ y z) : ‖y‖ ≤ ‖z‖ := by
    have h := norm_inner_le_norm y z
    rw [← he, inner_self_eq_norm_sq_to_K] at h
    have hh : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖z‖ := by simpa [sq, norm_mul] using h
    by_contra! hlt
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hlt ((norm_nonneg z).trans_lt hlt))
  constructor
  · intro i x
    exact hnorm _ _ (hentry i x _ (hP i x).1)
  · intro i x
    let y := E i (A x)
    have hy : y ∈ endpointK T u a (b+i) := (hP i (A x)).1
    have hTy : T y ∈ endpointK T u a (b+(i+1)) := hstep i hy
    have he : inner ℂ y y = inner ℂ y (A (E (i+1) x)) := calc
      _ = inner ℂ y (A x) := hentry i (A x) y hy
      _ = inner ℂ (T y) x := (hadj y x).symm
      _ = inner ℂ (T y) (E (i+1) x) := (hentry (i+1) x (T y) hTy).symm
      _ = _ := hadj _ _
    exact (hnorm _ _ he).trans (A.le_opNorm _)

noncomputable def endpointEnergy (E : ℕ → H →L[ℂ] H) (L : ℕ) (x : H) : ℝ :=
  (∑ i ∈ Finset.range L, ‖E i x‖ ^ 2) / (L : ℝ)

theorem endpointEnergy_step (T A : H →L[ℂ] H)
    (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (A y))
    (u : H) (a b : ℕ) (E : ℕ → H →L[ℂ] H)
    (hP : ∀ i, endpointProjectsOnto (E i) (endpointK T u a (b+i)))
    (L : ℕ) (x : H) :
    endpointEnergy E L (A x) ≤
      ‖A‖^2 * (endpointEnergy E L x + (L : ℝ)⁻¹ * ‖x‖^2) := by
  obtain ⟨hc, hs⟩ := endpoint_projector_bounds T A hadj u a b E hP
  let f (i : ℕ) := ‖E i x‖^2
  have tel (m : ℕ) : (∑ i ∈ Finset.range m, f (i+1)) + f 0 =
      (∑ i ∈ Finset.range m, f i) + f m := by
    induction m with
    | zero => simp
    | succ m ih => simp only [Finset.sum_range_succ]; linarith
  have hb : (∑ i ∈ Finset.range L, f (i+1)) ≤ (∑ i ∈ Finset.range L, f i) + ‖x‖^2 := by
    have h0 : 0 ≤ f 0 := sq_nonneg _
    have hl : f L ≤ ‖x‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hc L x) 2
    linarith [tel L]
  calc
    _ ≤ (∑ i ∈ Finset.range L, ‖A‖^2 * f (i+1)) / (L : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      simpa only [f, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hs i x) 2
    _ = ‖A‖^2 * ((∑ i ∈ Finset.range L, f (i+1)) / (L : ℝ)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ‖A‖^2 * (((∑ i ∈ Finset.range L, f i) + ‖x‖^2) / (L : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (by positivity)) (sq_nonneg _)
    _ = _ := by unfold endpointEnergy; dsimp only [f]; ring

theorem endpointEnergy_limit_le (T A : H →L[ℂ] H)
    (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (A y))
    (u : H) (a b L : ℕ → ℕ) (E : ℕ → ℕ → H →L[ℂ] H)
    (hP : ∀ n i, endpointProjectsOnto (E n i) (endpointK T u (a n) (b n+i)))
    (hL : Tendsto (fun n => (L n : ℝ)⁻¹) atTop (𝓝 0))
    (q : H → ℝ) (hq : ∀ x, Tendsto (fun n => endpointEnergy (E n) (L n) x) atTop (𝓝 (q x)))
    (x : H) : q (A x) ≤ ‖A‖^2 * q x := by
  have h : Tendsto (fun n => ‖A‖^2 *
      (endpointEnergy (E n) (L n) x + (L n : ℝ)⁻¹ * ‖x‖^2)) atTop (𝓝 (‖A‖^2 * q x)) := by
    simpa using ((hq x).add (hL.mul_const (‖x‖^2))).const_mul (‖A‖^2)
  exact le_of_tendsto_of_tendsto' (hq (A x)) h
    (fun n => endpointEnergy_step T A hadj u (a n) (b n) (E n) (hP n) (L n) x)

end EndpointEnergy
```
