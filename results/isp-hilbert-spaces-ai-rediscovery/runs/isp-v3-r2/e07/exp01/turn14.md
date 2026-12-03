```lean
open Filter Topology

theorem finite_isometry_cut_power_lift
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H →ₗ[ℂ] H) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (F : ℕ → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (F j)]
    (A : (j : ℕ) → F j →ₗ[ℂ] F j) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 ≤ ε j ∧ ε j ≤ 1 / 2)
    (herr : ∀ j (v : F j), ‖U (v : H) - (A j v : H)‖ ≤ ε j * ‖(v : H)‖)
    (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j (y : F j), ∃ v : F j,
      ‖(U ^ k) (v : H) - (y : H)‖ ≤ c * ε j * ‖(y : H)‖ := by
  have lower (j : ℕ) (v : F j) : ‖(v : H)‖ ≤ 2 * ‖(A j v : H)‖ := by
    have ht := norm_add_le (U (v : H) - (A j v : H)) (A j v : H)
    rw [sub_add_cancel, hU] at ht
    have he := mul_le_mul_of_nonneg_right (hε j).2 (norm_nonneg (v : H))
    linarith [herr j v]
  have sur (j : ℕ) : Function.Surjective (A j) := by
    apply (LinearMap.injective_iff_surjective (f := A j)).mp
    intro v w he
    have hv := lower j (v - w)
    rw [map_sub, he, sub_self] at hv
    have hn : ‖v - w‖ ≤ 0 := by simpa using hv
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  induction k with
  | zero =>
    exact ⟨0, le_rfl, fun j y => ⟨y, by simp⟩⟩
  | succ k ih =>
    obtain ⟨c, hc, hprev⟩ := ih
    refine ⟨2 * (c + 1), by positivity, ?_⟩
    intro j y
    obtain ⟨w, he⟩ := sur j y
    obtain ⟨v, hv⟩ := hprev j w
    have hw := lower j w
    have hwerr := herr j w
    rw [he] at hw hwerr
    refine ⟨v, ?_⟩
    rw [pow_succ' U]
    change ‖U ((U ^ k) (v : H)) - (y : H)‖ ≤ _
    calc
      _ ≤ ‖U ((U ^ k) (v : H)) - U (w : H)‖ + ‖U (w : H) - (y : H)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (U ((U ^ k) (v : H))) (U (w : H)) (y : H)
      _ ≤ c * ε j * ‖(w : H)‖ + ε j * ‖(w : H)‖ := by
        rw [← U.map_sub, hU]
        exact add_le_add hv hwerr
      _ = ((c + 1) * ε j) * ‖(w : H)‖ := by ring
      _ ≤ ((c + 1) * ε j) * (2 * ‖(y : H)‖) :=
        mul_le_mul_of_nonneg_left hw (mul_nonneg (by linarith) (hε j).1)
      _ = _ := by ring

-- In particular, for the unilateral shift the intersection of these closed
-- ranges is zero: every subsequence of cuts with vanishing norm leakage
-- fails to have a stabilizing unit vector, regardless of the exhaustion.
theorem stable_isometry_cuts_lie_in_all_power_ranges
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (U : H →ₗ[ℂ] H) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (F : ℕ → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (F j)]
    (A : (j : ℕ) → F j →ₗ[ℂ] F j) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 ≤ ε j ∧ ε j ≤ 1 / 2)
    (herr : ∀ j (v : F j), ‖U (v : H) - (A j v : H)‖ ≤ ε j * ‖(v : H)‖)
    (hlim : Tendsto ε atTop (𝓝 0))
    (y : (j : ℕ) → F j) (x : H) (hy : Tendsto (fun j => (y j : H)) atTop (𝓝 x)) :
    ∀ k : ℕ, x ∈ closure (Set.range fun v : H => (U ^ k) v) := by
  intro k
  obtain ⟨c, _, hc⟩ := finite_isometry_cut_power_lift U hU F A ε hε herr k
  choose v hv using fun j => hc j (y j)
  have hmaj : Tendsto (fun j => c * ε j * ‖(y j : H)‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hlim.const_mul c).mul hy.norm
  have hd : Tendsto (fun j => (U ^ k) (v j : H) - (y j : H)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using squeeze_zero (fun j => norm_nonneg _) hv hmaj
  have ht : Tendsto (fun j => (U ^ k) (v j : H)) atTop (𝓝 x) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hy
  exact isClosed_closure.mem_of_tendsto ht (Eventually.of_forall fun j =>
    subset_closure ⟨(v j : H), rfl⟩)
```
