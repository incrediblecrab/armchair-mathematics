```lean
open Filter Topology

section WindowCollapse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def windowNull (R : ℕ → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | Tendsto (fun n => R n x) atTop (𝓝 0)}
  zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun n => R n x) atTop (𝓝 0) at hx
    change Tendsto (fun n => R n y) atTop (𝓝 0) at hy
    simpa using hx.add hy
  smul_mem' := by
    intro c x hx
    change Tendsto (fun n => R n x) atTop (𝓝 0) at hx
    simpa using hx.const_smul c

theorem windowNull_closed (R : ℕ → H →L[ℂ] H)
    (hR : ∀ n x, ‖R n x‖ ≤ ‖x‖) : IsClosed (windowNull R : Set H) := by
  have hc : closure (windowNull R : Set H) ⊆ (windowNull R : Set H) := by
    intro x hx
    change Tendsto (fun n => R n x) atTop (𝓝 0)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
    change Tendsto (fun n => R n y) atTop (𝓝 0) at hy
    filter_upwards [Metric.tendsto_nhds.mp hy (ε / 2) (half_pos hε)] with n hn
    have hdiff : dist (R n x) (R n y) ≤ dist x y := by
      simpa only [dist_eq_norm, map_sub] using hR n (x - y)
    exact (dist_triangle (R n x) (R n y) 0).trans_lt (by linarith)
  exact (closure_eq_iff_isClosed.mp (Set.Subset.antisymm hc subset_closure))

-- happrox is exactly the conclusion of endpointWindow_near_id_approx,
-- for every seed z. For averaged projections Q_n take R_n = I - Q_n.
theorem endpoint_collapse_of_approx (T : H →L[ℂ] H) (u : H)
    (happrox : ∀ (z : H) (a m : ℕ),
      ∃ v ∈ Submodule.span ℂ ((fun j : ℕ => ((T : H → H)^[j]) z) '' Set.Icc a (a + m)),
        ‖z - v‖ ≤ (4 : ℝ) ^ a * (1 / 8 : ℝ) ^ m * ‖z‖)
    (R : ℕ → H →L[ℂ] H) (hR : ∀ n x, ‖R n x‖ ≤ ‖x‖)
    (hzero : ∀ n j : ℕ, n + 1 ≤ j → j ≤ 2 * n + 1 →
      R n (((T : H → H)^[j]) u) = 0) :
    orbitClosure T u ≤ windowNull R := by
  apply orbitClosure_le_of_iterates_mem T u _ (windowNull_closed R hR)
  intro k
  let z := ((T : H → H)^[k]) u
  change Tendsto (fun n => R n z) atTop (𝓝 0)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => (4 * ‖z‖) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using hpow.const_mul (4 * ‖z‖)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop k, Metric.tendsto_nhds.mp hlim ε hε] with n hn hnε
  obtain ⟨v, hv, herr⟩ := happrox z (n + 1 - k) n
  have hker : Submodule.span ℂ
      ((fun j : ℕ => ((T : H → H)^[j]) z) '' Set.Icc (n + 1 - k) (n + 1 - k + n))
      ≤ LinearMap.ker (R n).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩
    change R n (((T : H → H)^[j]) (((T : H → H)^[k]) u)) = 0
    rw [← Function.iterate_add_apply]
    exact hzero n (j + k) (by omega) (by omega)
  have hvzero : R n v = 0 := hker hv
  have hexp : (4 : ℝ) ^ (n + 1 - k) ≤ 4 ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hnorm : ‖R n z‖ ≤ (4 * ‖z‖) * (1 / 2 : ℝ) ^ n := calc
    ‖R n z‖ = ‖R n (z - v)‖ := by rw [map_sub, hvzero, sub_zero]
    _ ≤ ‖z - v‖ := hR _ _
    _ ≤ _ := herr
    _ ≤ (4 : ℝ) ^ (n + 1) * (1 / 8 : ℝ) ^ n * ‖z‖ := by gcongr
    _ = (4 * ‖z‖) * ((4 : ℝ) ^ n * (1 / 8 : ℝ) ^ n) := by rw [pow_succ]; ring
    _ = _ := by rw [← mul_pow]; norm_num
  have hsmall : (4 * ‖z‖) * (1 / 2 : ℝ) ^ n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (4 * ‖z‖) * (1 / 2 : ℝ) ^ n by positivity)]
      using hnε
  simpa using hnorm.trans_lt hsmall

end WindowCollapse
```
