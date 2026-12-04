```lean
open Filter Topology
open scoped BigOperators

theorem cube_defect_estimate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] H) (hS : ‖S‖ ≤ 3) (z : H) :
    ‖z‖ ≤ 13 * ‖z - S z‖ + ‖S ^ 3‖ * ‖z‖ := by
  let w := z - S z
  have he : z = w + S w + S (S w) + (S ^ 3) z := by
    change z = (z - S z) + S (z - S z) + S (S (z - S z)) + S (S (S z))
    simp only [map_sub]
    abel
  have hb (v : H) : ‖S v‖ ≤ 3 * ‖v‖ :=
    (S.le_opNorm v).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg v))
  calc
    ‖z‖ = ‖w + S w + S (S w) + (S ^ 3) z‖ := congrArg norm he
    _ ≤ 13 * ‖w‖ + ‖S ^ 3‖ * ‖z‖ := by
      linarith [norm_add_le w (S w), norm_add_le (w + S w) (S (S w)),
        norm_add_le (w + S w + S (S w)) ((S ^ 3) z), hb w, hb (S w),
        (S ^ 3).le_opNorm z]

theorem cube_collapse_commuter_bound_of_defect_limit
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H)
    (hb : ∀ n, ‖S n‖ ≤ 3)
    (hc : Tendsto (fun n => ‖S n ^ 3‖) atTop (𝓝 0))
    (hcomm : ∀ n, Commute B (S n))
    (hK : ∀ x : H, Tendsto (fun n => ‖K (x - S n x)‖) atTop (𝓝 0)) :
    ‖B‖ ≤ 52 * ‖B - K‖ := by
  apply B.opNorm_le_bound (by positivity)
  intro x
  have h (n : ℕ) :
      ‖B x‖ ≤ 52 * ‖B - K‖ * ‖x‖ + 13 * ‖K (x - S n x)‖ +
        ‖S n ^ 3‖ * ‖B x‖ := by
    let u := x - S n x
    have hu : ‖u‖ ≤ 4 * ‖x‖ := by
      dsimp [u]
      linarith [norm_sub_le x (S n x), ((S n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))]
    have he : B x - S n (B x) = B u := by
      have hh : B (S n x) = S n (B x) :=
        congrArg (fun A : H →L[ℂ] H => A x) (hcomm n).eq
      simp only [u, map_sub, hh]
    have hsplit : B u = (B - K) u + K u := by simp
    have hv : ‖B u‖ ≤ ‖B - K‖ * (4 * ‖x‖) + ‖K u‖ := by
      calc
        ‖B u‖ = ‖(B - K) u + K u‖ := congrArg norm hsplit
        _ ≤ ‖(B - K) u‖ + ‖K u‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (((B - K).le_opNorm u).trans
          (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) le_rfl
    have hz := cube_defect_estimate (S n) (hb n) (B x)
    rw [he] at hz
    change ‖B x‖ ≤ 52 * ‖B - K‖ * ‖x‖ + 13 * ‖K u‖ + ‖S n ^ 3‖ * ‖B x‖
    linarith
  have hlim := ((tendsto_const_nhds
    (x := 52 * ‖B - K‖ * ‖x‖)).add ((hK x).const_mul 13)).add
      (hc.mul_const ‖B x‖)
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim h

theorem compact_defect_norm_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → H →L[ℂ] H) (K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hb : ∀ n, ‖S n‖ ≤ 3)
    (hw : ∀ x y : H, Tendsto (fun n => inner ℂ y (S n x)) atTop (𝓝 (inner ℂ y x)))
    (x : H) : Tendsto (fun n => ‖K (x - S n x)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, hsub⟩ := hK.image_closedBall_subset_compact
    (f := K.toLinearMap) (4 * ‖x‖)
  have hmem (n : ℕ) : K (x - S n x) ∈ C := by
    apply hsub
    refine ⟨x - S n x, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_sub_le x (S n x), ((S n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x))]
  have hi (y : H) : Tendsto (fun n => inner ℂ y (K (x - S n x))) atTop (𝓝 0) := by
    simp_rw [← ContinuousLinearMap.adjoint_inner_left K, inner_sub_right]
    simpa using (tendsto_const_nhds (x := inner ℂ (K.adjoint y) x)).sub
      (hw x (K.adjoint y))
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨v, _, φ, hφ, hlim⟩ := hC.tendsto_subseq (fun n => hmem (ns n))
  refine ⟨φ, ?_⟩
  have hl : Tendsto (fun n => inner ℂ v (K (x - S (ns (φ n)) x)))
      atTop (𝓝 (inner ℂ v v)) := tendsto_const_nhds.inner hlim
  have hz : inner ℂ v v = 0 :=
    tendsto_nhds_unique hl ((hi v).comp (hns.comp hφ.tendsto_atTop))
  have hv : v = 0 := by simpa using hz
  simpa [hv] using hlim.norm

theorem compact_commuter_distance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hb : ∀ n, ‖S n‖ ≤ 3)
    (hw : ∀ x y : H, Tendsto (fun n => inner ℂ y (S n x)) atTop (𝓝 (inner ℂ y x)))
    (hc : Tendsto (fun n => ‖S n ^ 3‖) atTop (𝓝 0))
    (hcomm : ∀ n, Commute B (S n)) : ‖B‖ ≤ 52 * ‖B - K‖ :=
  cube_collapse_commuter_bound_of_defect_limit S B K hb hc hcomm
    (compact_defect_norm_limit S K hK hb hw)

def ternaryPowerExponent (m : ℕ) : ℕ :=
  3 ^ m + ∑ j ∈ Finset.range m, 2 * 3 ^ j * (3 ^ m / 3 ^ (j + 1))

theorem ternaryPowerExponent_succ (m : ℕ) :
    ternaryPowerExponent (m + 1) = 3 * ternaryPowerExponent m + 2 * 3 ^ m := by
  have he : (∑ j ∈ Finset.range m, 2 * 3 ^ j * ((3 : ℕ) ^ (m+1) / 3 ^ (j+1))) =
      3 * ∑ j ∈ Finset.range m, 2 * 3 ^ j * (3 ^ m / 3 ^ (j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd : (3 : ℕ) ^ (j + 1) ∣ 3 ^ m := pow_dvd_pow _ (Finset.mem_range.mp hj)
    rw [pow_succ' (3 : ℕ) m, Nat.mul_div_assoc 3 hd]
    ring
  unfold ternaryPowerExponent
  rw [Finset.sum_range_succ, he, Nat.div_self (by positivity), pow_succ]
  ring

theorem ternary_power_norm_ratio (m : ℕ) :
    ((2 : ℝ) ^ ternaryPowerExponent (m+1))⁻¹ /
      (((2 : ℝ) ^ ternaryPowerExponent m)⁻¹)^3 = ((2 : ℝ) ^ (2*3^m))⁻¹ := by
  rw [ternaryPowerExponent_succ, pow_add, Nat.mul_comm 3 (ternaryPowerExponent m), pow_mul]
  field_simp

theorem ternary_compact_commutant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : H →L[ℂ] H) (c : ℕ → ℂ)
    (hW : ∀ m : ℕ, ‖W ^ ((3 : ℕ)^m)‖ = ((2 : ℝ)^ternaryPowerExponent m)⁻¹)
    (hc : ∀ m : ℕ, ‖c m‖ = ‖W ^ ((3 : ℕ)^m)‖) :
    let X := fun m : ℕ => (c m)⁻¹ • W ^ ((3 : ℕ)^m)
    let S := fun m : ℕ => (-3 : ℂ) • (X m)^2
    (∀ x y : H, Tendsto (fun m => inner ℂ y (S m x)) atTop (𝓝 (inner ℂ y x))) →
    ∀ B : H →L[ℂ] H, Commute B W →
      (∀ K : H →L[ℂ] H, IsCompactOperator K → ‖B‖ ≤ 52 * ‖B - K‖) ∧
      (IsCompactOperator B → B = 0) := by
  let X := fun m : ℕ => (c m)⁻¹ • W ^ ((3 : ℕ)^m)
  let S := fun m : ℕ => (-3 : ℂ) • (X m)^2
  have hnz (m : ℕ) : ‖W ^ ((3 : ℕ)^m)‖ ≠ 0 := by
    rw [hW]
    positivity
  have hx (m : ℕ) : ‖X m‖ = 1 := by
    change ‖(c m)⁻¹ • W ^ ((3 : ℕ)^m)‖ = 1
    rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ (hnz m)]
  have hx3 (m : ℕ) : ‖(X m)^3‖ = ((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹ := by
    calc
      _ = (‖W ^ ((3 : ℕ)^m)‖⁻¹)^3 * ‖W ^ ((3 : ℕ)^(m+1))‖ := by
        change ‖((c m)⁻¹ • W ^ ((3 : ℕ)^m))^3‖ = _
        rw [smul_pow, norm_smul, norm_pow, norm_inv, hc, ← pow_mul, pow_succ (3 : ℕ) m]
      _ = _ := by
        simpa only [hW, div_eq_mul_inv, inv_pow, mul_comm] using ternary_power_norm_ratio m
  have hsq (A : H →L[ℂ] H) : ‖A^2‖ ≤ ‖A‖^2 := by
    simpa only [pow_two] using norm_mul_le A A
  have hb (m : ℕ) : ‖S m‖ ≤ 3 := by
    have hh := hsq (X m)
    rw [hx, one_pow] at hh
    calc
      ‖S m‖ = 3 * ‖(X m)^2‖ := by norm_num [S, norm_smul]
      _ ≤ 3 := by linarith
  have hdec (m : ℕ) : ‖(S m)^3‖ ≤ 27 * (((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹)^2 := by
    have he : ((X m)^2)^3 = ((X m)^3)^2 := by simp only [← pow_mul] <;> rfl
    calc
      ‖(S m)^3‖ = 27 * ‖((X m)^3)^2‖ := by
        norm_num [S, smul_pow, norm_smul, norm_pow, he]
      _ ≤ 27 * ‖(X m)^3‖^2 := mul_le_mul_of_nonneg_left (hsq _) (by norm_num)
      _ = _ := by rw [hx3]
  have hg (m : ℕ) : m ≤ 2 * (3 : ℕ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hpos : 0 < (3 : ℕ)^m := by positivity
      omega
  have ht : Tendsto (fun m : ℕ => ((2 : ℝ) ^ (2 * (3 : ℕ)^m))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (tendsto_atTop_mono hg tendsto_id)
  have hlim : Tendsto (fun m => ‖(S m)^3‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => norm_nonneg ((S m)^3)) hdec
    simpa using (ht.pow 2).const_mul 27
  intro hw B hB
  have hscale (t : ℂ) (A : H →L[ℂ] H) (hA : Commute B A) : Commute B (t • A) := by
    change B * (t • A) = (t • A) * B
    rw [mul_smul_comm, smul_mul_assoc, hA.eq]
  have hcomm (m : ℕ) : Commute B (S m) :=
    hscale _ _ ((hscale _ _ (hB.pow_right ((3 : ℕ)^m))).pow_right 2)
  have hdist (K : H →L[ℂ] H) (hK : IsCompactOperator K) : ‖B‖ ≤ 52 * ‖B - K‖ :=
    compact_commuter_distance S B K hK hb hw hlim hcomm
  refine ⟨hdist, fun hKB => ?_⟩
  exact norm_eq_zero.mp (le_antisymm (by simpa using hdist B hKB) (norm_nonneg B))
```
