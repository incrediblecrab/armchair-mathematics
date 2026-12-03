import Mathlib

namespace Problem

def P : Prop := ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H,
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M


open Set Filter Topology
open scoped BigOperators

theorem finite_stage_gap_stable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ F] (e x : H)
    (hinj : ∀ A : F, (A : H →L[ℂ] H) x = 0 → A = 0)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ A : F, c ≤ ‖e - (A : H →L[ℂ] H) x‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : H, ‖y - x‖ < δ →
      ∀ A : F, c / 2 ≤ ‖e - (A : H →L[ℂ] H) y‖ := by
  classical
  let f (A : F) : ℝ := ‖(A : H →L[ℂ] H) x‖
  let u (A : F) : F := (‖A‖ : ℂ)⁻¹ • A
  have hu (A : F) (hA : A ≠ 0) : u A ∈ Metric.sphere (0 : F) 1 := by
    simp [u, norm_smul] <;> exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA : ‖A‖ ≠ 0)
  have hcoerc : ∃ k : ℝ, 0 < k ∧ ∀ A : F, k * ‖A‖ ≤ f A := by
    by_cases hs : (Metric.sphere (0 : F) 1).Nonempty
    · have hf : Continuous f := by
        dsimp [f]
        fun_prop
      obtain ⟨B, hB, hmin⟩ :=
        (isCompact_sphere (0 : F) 1).exists_isMinOn hs hf.continuousOn
      have hp : 0 < f B := norm_pos_iff.mpr fun hz => by
        have hb := hinj B hz
        simp [hb] at hB
      refine ⟨f B, hp, fun A => ?_⟩
      by_cases hA : A = 0
      · simp [hA, f]
      have hm : f B ≤ f (u A) := by
        first
        | exact hmin (hu A hA)
        | exact hmin _ (hu A hA)
        | exact hmin.le (hu A hA)
        | exact (isMinOn_iff.mp hmin) _ (hu A hA)
      change f B ≤ ‖(‖A‖ : ℂ)⁻¹ • ((A : H →L[ℂ] H) x)‖ at hm
      apply (le_div_iff₀ (norm_pos_iff.mpr hA)).mp
      simpa [f, norm_smul, inv_mul_eq_div] using hm
    · refine ⟨1, zero_lt_one, fun A => ?_⟩
      by_cases hA : A = 0
      · simp [hA, f]
      · exact (hs ⟨u A, hu A hA⟩).elim
  obtain ⟨k, hk, hlow⟩ := hcoerc
  have hL : 0 < ‖e‖ + c := add_pos_of_nonneg_of_pos (norm_nonneg _) hc
  have hd : 0 < 2 * (‖e‖ + c) := by positivity
  refine ⟨c * k / (2 * (‖e‖ + c)), div_pos (mul_pos hc hk) hd, ?_⟩
  intro y hy A
  let a : H →L[ℂ] H := A
  have hg : c ≤ ‖e - a x‖ := hgap A
  have hl : k * ‖A‖ ≤ ‖e‖ + ‖e - a x‖ := calc
    _ ≤ ‖a x‖ := hlow A
    _ = ‖e - (e - a x)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
  have ht : c * (k * ‖A‖) ≤ (‖e‖ + c) * ‖e - a x‖ := by
    nlinarith only [mul_le_mul_of_nonneg_left hl hc.le,
      mul_le_mul_of_nonneg_left hg (norm_nonneg e)]
  have hm : ‖a y - a x‖ ≤ ‖A‖ * (c * k / (2 * (‖e‖ + c))) := calc
    _ = ‖a (y - x)‖ := by rw [map_sub]
    _ ≤ ‖A‖ * ‖y - x‖ := a.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  rw [← mul_div_assoc] at hm
  have hm' := (le_div_iff₀ hd).mp hm
  have hdist : ‖a y - a x‖ * 2 ≤ ‖e - a x‖ := by
    apply (mul_le_mul_iff_left₀ hL).mp
    nlinarith only [hm', ht]
  have htri := norm_add_le (e - a y) (a y - a x)
  rw [sub_add_sub_cancel] at htri
  change c / 2 ≤ ‖e - a y‖
  linarith only [hg, hdist, htri]

theorem weighted_prefix_mean_le {a w : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hs : HasSum a 1) (hw : Monotone w) {C : ℝ}
    (hC : ∀ s : Finset ℕ, ∑ i ∈ s, w i * a i ≤ C) (N : ℕ) :
    (∑ i ∈ Finset.range N, w i * a i) ≤ C * (∑ i ∈ Finset.range N, a i) := by
  classical
  by_cases hn : w N ≤ C
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right ((hw (Finset.mem_range.mp hi).le).trans hn) (ha i)
  · let I := Finset.range N
    let W := ∑ i ∈ I, w i * a i
    let U := ∑ i ∈ I, a i
    have hlim : Tendsto (fun s : Finset ℕ => ∑ i ∈ s, a i) atTop (𝓝 (1 : ℝ)) := hs
    have hh : W + C * (1 - U) ≤ C := by
      apply le_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim.sub_const U)))
      filter_upwards [eventually_ge_atTop I] with s hIs
      have hsum : (∑ i ∈ s \ I, a i) = (∑ i ∈ s, a i) - U :=
        eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hIs)
      change W + C * ((∑ i ∈ s, a i) - U) ≤ C
      rw [← hsum, Finset.mul_sum]
      have htail : (∑ i ∈ s \ I, C * a i) ≤ ∑ i ∈ s \ I, w i * a i := by
        apply Finset.sum_le_sum
        intro i hi
        have hNi : N ≤ i := by simpa [I] using (Finset.mem_sdiff.mp hi).2
        exact mul_le_mul_of_nonneg_right ((lt_of_not_ge hn).le.trans (hw hNi)) (ha i)
      calc
        _ ≤ W + ∑ i ∈ s \ I, w i * a i := add_le_add le_rfl htail
        _ = ∑ i ∈ s, w i * a i := by
          rw [add_comm]
          exact Finset.sum_sdiff hIs
        _ ≤ C := hC s
    change W ≤ C * U
    linarith only [hh]

theorem compact_stage_gaps_give_invariant {H : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : H) (S : Set H) (hS : IsCompact S)
    (hnz : ∀ x ∈ S, x ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ∃ x ∈ S, ∀ p : Polynomial ℂ, p.natDegree ≤ n →
      c ≤ ‖e - (Polynomial.aeval T p) x‖) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  choose v hv hd using h
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hS.tendsto_subseq hv
  have hgap (p : Polynomial ℂ) : c ≤ ‖e - (Polynomial.aeval T p) x‖ := by
    have hclosed : IsClosed {z : H | c ≤ ‖e - (Polynomial.aeval T p) z‖} :=
      isClosed_le continuous_const (continuous_const.sub (Polynomial.aeval T p).continuous).norm
    apply hclosed.mem_of_tendsto hlim
    filter_upwards [eventually_ge_atTop p.natDegree] with k hk
    exact hd (φ k) p (hk.trans (hφ.id_le k))
  let O : Submodule ℂ H := {
    carrier := Set.range fun p : Polynomial ℂ => (Polynomial.aeval T p) x
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, by simp⟩
    smul_mem' := by
      rintro a _ ⟨p, rfl⟩
      exact ⟨a • p, by simp⟩ }
  have hxO : x ∈ O := ⟨1, by simp⟩
  have hxM : x ∈ O.topologicalClosure := subset_closure hxO
  have hmap : Set.MapsTo T (O : Set H) (O : Set H) := by
    rintro _ ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by simp⟩
  have hclosed : IsClosed {z : H | c ≤ ‖e - z‖} :=
    isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hsub : (O : Set H) ⊆ {z : H | c ≤ ‖e - z‖} := by
    rintro _ ⟨p, rfl⟩
    exact hgap p
  refine ⟨O.topologicalClosure, isClosed_closure, ?_, ?_, hmap.closure T.continuous⟩
  · intro heq
    rw [heq] at hxM
    exact hnz x hx hxM
  · intro heq
    have he : e ∈ O.topologicalClosure := by rw [heq]; trivial
    have hbad : c ≤ ‖e - e‖ := closure_minimal hsub hclosed he
    exact (not_le_of_gt hc) (by simpa using hbad)



end Problem
