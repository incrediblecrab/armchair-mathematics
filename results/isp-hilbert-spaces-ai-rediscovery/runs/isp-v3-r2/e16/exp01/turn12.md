```lean
open Filter Topology

-- The decoder may depend on the cut. Only its error on u must tend
-- to zero; the operators need not converge, even weakly.
theorem cut_moving_decoder
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (u b : H) (hb : b ∈ M) (R : ℕ → H →L[ℂ] H)
    (hR : ∀ n, ‖R n‖ ≤ (1 / 2 : ℝ))
    (hpres : ∀ n z, z ∈ M → R n z ∈ M)
    (herr : Tendsto (fun n => u - (b + R n u)) atTop (𝓝 0)) :
    u ∈ M := by
  let v (n : ℕ) : ℕ → H := Nat.rec 0 (fun _ z => b + R n z)
  have hmem (n j : ℕ) : v n j ∈ M := by
    induction j with
    | zero => exact M.zero_mem
    | succ j ih => exact M.add_mem hb (hpres n _ ih)
  let e (n : ℕ) := ‖u - (b + R n u)‖
  have he (n j : ℕ) :
      ‖u - v n j‖ ≤ (1 / 2 : ℝ) ^ j * ‖u‖ + 2 * e n := by
    induction j with
    | zero =>
      change ‖u - 0‖ ≤ (1 / 2 : ℝ) ^ 0 * ‖u‖ + 2 * e n
      simp only [sub_zero, pow_zero, one_mul]
      linarith [show 0 ≤ e n from norm_nonneg _]
    | succ j ih =>
      have hid : u - v n (j + 1) = (u - (b + R n u)) + R n (u - v n j) := by
        change u - (b + R n (v n j)) = _
        rw [map_sub]
        abel
      calc
        ‖u - v n (j + 1)‖ ≤ e n + ‖R n (u - v n j)‖ := by
          rw [hid]
          exact norm_add_le _ _
        _ ≤ e n + (1 / 2 : ℝ) * ‖u - v n j‖ := by
          exact add_le_add le_rfl (((R n).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hR n) (norm_nonneg _)))
        _ ≤ e n + (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * ‖u‖ + 2 * e n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = _ := by rw [pow_succ]; ring
  have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he0 : Tendsto e atTop (𝓝 0) := by simpa [e] using herr.norm
  have hd : Tendsto (fun n => ‖u - v n n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => he n n)
      (by simpa using (hgeom.mul_const ‖u‖).add (he0.const_mul 2))
  have hv : Tendsto (fun n => v n n) atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [norm_sub_rev (v _ _) u] using hd
  exact hM.mem_of_tendsto hv (Eventually.of_forall fun n => hmem n n)

-- If B_n is a polynomial prefix transfer taking the first product u
-- toward the second product v, this isolates u from their sum.
theorem cut_two_products_moving_prefix
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (u v : H) (hs : u + v ∈ M) (B : ℕ → H →L[ℂ] H)
    (hB : ∀ n, ‖1 - B n‖ ≤ 1) (hp : ∀ n z, z ∈ M → B n z ∈ M)
    (hv : Tendsto (fun n => B n u) atTop (𝓝 v)) :
    u ∈ M ∧ v ∈ M := by
  let t : ℂ := (2 : ℂ)⁻¹
  have ht : ‖t‖ = (1 / 2 : ℝ) := by norm_num [t]
  have htu : t • u + t • u = u := by rw [← add_smul]; norm_num [t]
  let R (n : ℕ) : H →L[ℂ] H := t • (1 - B n)
  have hR (n : ℕ) : ‖R n‖ ≤ (1 / 2 : ℝ) := by
    change ‖t • (1 - B n)‖ ≤ _
    rw [norm_smul, ht]
    simpa using mul_le_mul_of_nonneg_left (hB n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpres (n : ℕ) (z : H) (hz : z ∈ M) : R n z ∈ M :=
    M.smul_mem t (M.sub_mem hz (hp n z hz))
  have heq (n : ℕ) : u - (t • (u + v) + R n u) = t • (B n u - v) := by
    change u - (t • (u + v) + t • (u - B n u)) = _
    rw [smul_add, smul_sub, smul_sub, ← htu] <;> abel
  have herr : Tendsto (fun n => u - (t • (u + v) + R n u)) atTop (𝓝 0) := by
    simp_rw [heq]
    simpa using (hv.sub (tendsto_const_nhds (x := v))).const_smul t
  have hu := cut_moving_decoder M hM u _ (M.smul_mem t hs) R hR hpres herr
  exact ⟨hu, by simpa using M.sub_mem hs hu⟩
```
