```lean
open Filter Topology
open scoped BigOperators

-- A full Schur flag cannot pass both probes in one rank-one step.
-- For an orthonormal Schur basis f, E r i is the squared norm of the
-- projection of e i onto the first r Schur vectors.
theorem schur_cut_two_probe_balance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : Fin 2 → H) (he : Orthonormal ℂ e)
    (f : ℕ → H) (hf : ∀ k, ‖f k‖ ≤ 1) (N : ℕ) :
    let E := fun (r : ℕ) (i : Fin 2) =>
      ∑ k ∈ Finset.range r, ‖inner ℂ (e i) (f k)‖ ^ 2
    (1 / 2 : ℝ) ≤ E N 0 + E N 1 →
      ∃ r ≤ N, (∃ i : Fin 2, (1 / 4 : ℝ) ≤ E r i) ∧
        (∃ i : Fin 2, E r i ≤ (3 / 4 : ℝ)) := by
  classical
  intro E hN
  let t := fun r => E r 0 + E r 1
  have step (k : ℕ) : t (k + 1) ≤ t k + 1 := by
    have hb : (∑ i : Fin 2, ‖inner ℂ (e i) (f k)‖ ^ 2) ≤ ‖f k‖ ^ 2 :=
      Orthonormal.sum_inner_products_le (f k) he
    rw [Fin.sum_univ_two] at hb
    have hb' : ‖f k‖ ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf k) 2
    dsimp [t, E]
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j => ‖inner ℂ (e 1) (f j)‖ ^ 2)]
    linarith
  have hex : ∃ r : ℕ, (1 / 2 : ℝ) ≤ t r := ⟨N, hN⟩
  let r := Nat.find hex
  have hr : (1 / 2 : ℝ) ≤ t r := Nat.find_spec hex
  have hzero : t 0 = 0 := by simp [t, E]
  have hpos : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hz
    rw [hr0, hzero] at hr
    norm_num at hr
  have hprev : ¬ (1 / 2 : ℝ) ≤ t (r - 1) := Nat.find_min hex (by omega : r - 1 < r)
  have hs := step (r - 1)
  rw [show r - 1 + 1 = r by omega] at hs
  have hupper : t r < 3 / 2 := by linarith
  refine ⟨r, Nat.find_min' hex hN, ?_, ?_⟩
  · by_cases hi : (1 / 4 : ℝ) ≤ E r 0
    · exact ⟨0, hi⟩
    · refine ⟨1, ?_⟩
      change (1 / 2 : ℝ) ≤ E r 0 + E r 1 at hr
      linarith
  · by_cases hi : E r 0 ≤ (3 / 4 : ℝ)
    · exact ⟨0, hi⟩
    · refine ⟨1, ?_⟩
      change E r 0 + E r 1 < (3 / 2 : ℝ) at hupper
      linarith

-- Choose the retained probe in ran K*: then its overlap bounds ‖K v_j‖
-- from below. Compactness converts this weak pin into a strong path.
theorem compact_transport_schur_subsequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (F : ℕ → Submodule ℂ H) (v w : ℕ → H)
    (b : H) (S : Set H) (hS : IsCompact S) (hKv : ∀ j, K (v j) ∈ S)
    {c : ℝ} (hc : 0 < c)
    (hpin : ∀ j, c ≤ ‖inner ℂ (ContinuousLinearMap.adjoint K b) (v j)‖)
    (hw : ∀ j, w j ∈ F j) (herr : Tendsto (fun j => w j - K (v j)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (x : H), StrictMono φ ∧ x ≠ 0 ∧
      (∀ j, w (φ j) ∈ F (φ j)) ∧ Tendsto (fun j => w (φ j)) atTop (𝓝 x) := by
  obtain ⟨x, _, φ, hφ, hlim⟩ := hS.tendsto_subseq hKv
  have hclosed : IsClosed {y : H | c ≤ ‖inner ℂ b y‖} := by
    apply isClosed_le continuous_const
    exact ((InnerProductSpace.toDual ℂ H) b).continuous.norm
  have hx : c ≤ ‖inner ℂ b x‖ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun j => by
      have hh := hpin (φ j)
      rwa [ContinuousLinearMap.adjoint_inner_left] at hh)
  refine ⟨φ, x, hφ, ?_, fun j => hw _, ?_⟩
  · rintro rfl
    exact hc.not_ge (by simpa using hx)
  · simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (herr.comp hφ.tendsto_atTop).add hlim
```
