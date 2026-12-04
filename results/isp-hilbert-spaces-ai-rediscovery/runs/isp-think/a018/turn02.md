```lean
open Filter Topology in
theorem schur_atom_limit_forces_eigenfunctional_on_orbit
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H) (C : ℝ)
    (hA : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (T z)))
    (hbound : ∀ n z, ‖A n z‖ ≤ C * ‖z‖)
    (M : ℕ → Submodule ℂ H) (v : ℕ → H) (u : H)
    (hv : Tendsto v atTop (𝓝 u)) (hunit : ∀ n, ‖v n‖ = 1)
    (hinv : ∀ n z, z ∈ M n → A n z ∈ M n)
    (horth : ∀ n z, z ∈ M n → inner ℂ (v n) z = 0)
    (hline : ∀ n, ∃ c : ℂ, A n (v n) - c • v n ∈ M n) :
    ∀ y ∈ orbitClosure T u,
      inner ℂ u (T y) = inner ℂ u (T u) * inner ℂ u y := by
  have applyLim {s : ℕ → H} {z : H} (hs : Tendsto s atTop (𝓝 z)) :
      Tendsto (fun n => A n (s n)) atTop (𝓝 (T z)) := by
    have herr : Tendsto (fun n => ‖s n - z‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        (hs.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => z) atTop (𝓝 z))).norm
    have hz : Tendsto (fun n => A n (s n - z)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) (fun n => hbound n (s n - z))
      simpa only [mul_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul herr
    simpa only [map_sub, sub_add_cancel, zero_add] using hz.add (hA z)
  have pairLim {s t : ℕ → H} {x y : H}
      (hs : Tendsto s atTop (𝓝 x)) (ht : Tendsto t atTop (𝓝 y)) :
      Tendsto (fun n => inner ℂ (s n) (t n)) atTop (𝓝 (inner ℂ x y)) := by
    have hc : Continuous (fun p : H × H => inner ℂ p.1 p.2) := by fun_prop
    exact (hc.tendsto (x, y)).comp (hs.prodMk_nhds ht)
  let c := inner ℂ u (T u)
  let B : H →L[ℂ] H := T - c • ContinuousLinearMap.id ℂ H
  let d (n : ℕ) := A n (v n) - inner ℂ (v n) (A n (v n)) • v n
  have hd : Tendsto d atTop (𝓝 (B u)) :=
    (applyLim hv).sub ((pairLim hv (applyLim hv)).smul hv)
  have hdM (n : ℕ) : d n ∈ M n := by
    obtain ⟨a, ha⟩ := hline n
    have hone : inner ℂ (v n) (v n) = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hunit n]
    have he := horth n _ ha
    rw [inner_sub_right, inner_smul_right, hone, mul_one, sub_eq_zero] at he
    simpa only [d, he] using ha
  have hBT (z : H) : B (T z) = T (B z) := by
    change T (T z) - c • T z = T (T z - c • z)
    simp
  have powers (k : ℕ) :
      Tendsto (fun n => ((A n : H → H)^[k]) (d n)) atTop
        (𝓝 (B (((T : H → H)^[k]) u))) ∧
      ∀ n, ((A n : H → H)^[k]) (d n) ∈ M n := by
    induction k with
    | zero => exact ⟨hd, hdM⟩
    | succ k ih =>
      constructor
      · simpa only [Function.iterate_succ_apply', hBT] using applyLim ih.1
      · intro n
        rw [Function.iterate_succ_apply']
        exact hinv n _ (ih.2 n)
  let f : H →L[ℂ] ℂ := (innerSL ℂ u).comp B
  have hker : orbitClosure T u ≤ LinearMap.ker f.toLinearMap := by
    apply orbitClosure_le_of_iterates_mem T u _ f.isClosed_ker
    intro k
    obtain ⟨hl, hm⟩ := powers k
    have h := pairLim hv hl
    have he : (fun n => inner ℂ (v n) (((A n : H → H)^[k]) (d n))) =
        (fun _ : ℕ => (0 : ℂ)) := funext fun n => horth n _ (hm n)
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  intro y hy
  have hz : inner ℂ u (T y - c • y) = 0 := hker hy
  simpa only [inner_sub_right, inner_smul_right, sub_eq_zero, c] using hz
```
