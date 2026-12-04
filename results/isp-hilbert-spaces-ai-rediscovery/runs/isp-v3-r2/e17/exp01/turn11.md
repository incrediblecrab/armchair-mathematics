```lean
open Filter Topology

theorem ternary_weak_escape_of_dense_cylinders
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set H} (hS : Dense S) (D : ℕ → H →L[ℂ] H)
    (hD : ∀ n, ‖D n‖ ≤ 4)
    (hcyl : ∀ u ∈ S, ∀ v ∈ S, ∀ᶠ n in atTop, inner ℂ v (D n u) = 0) :
    ∀ x y : H, Tendsto (fun n => inner ℂ y (D n x)) atTop (𝓝 0) := by
  intro x y
  rw [Metric.tendsto_atTop]
  intro ε hε
  have approx (z : H) (r : ℝ) (hr : 0 ≤ r) :
      ∃ u ∈ S, ‖z - u‖ < ε / (8 * (r + 1)) := by
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp (hS z)
      (ε / (8 * (r + 1))) (by positivity)
    exact ⟨u, hu, by simpa only [dist_eq_norm] using hd⟩
  obtain ⟨u, hu, hxu⟩ := approx x ‖y‖ (norm_nonneg _)
  obtain ⟨v, hv, hyv⟩ := approx y ‖u‖ (norm_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcyl u hu v hv)
  refine ⟨N, fun n hn => ?_⟩
  have split : inner ℂ y (D n x) =
      inner ℂ y (D n (x - u)) + inner ℂ (y - v) (D n u) := by
    rw [map_sub, inner_sub_right, inner_sub_left, hN n hn]
    abel
  have hop (t : H) : ‖D n t‖ ≤ 4 * ‖t‖ :=
    ((D n).le_opNorm t).trans (mul_le_mul_of_nonneg_right (hD n) (norm_nonneg t))
  have small (r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
      (h : e < ε / (8 * (r + 1))) : r * (4 * e) < ε / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 8 * (r + 1))).mp h
    nlinarith only [hh, he]
  rw [dist_zero_right, split]
  calc
    _ ≤ ‖inner ℂ y (D n (x - u))‖ + ‖inner ℂ (y - v) (D n u)‖ := norm_add_le _ _
    _ ≤ ‖y‖ * (4 * ‖x - u‖) + ‖y - v‖ * (4 * ‖u‖) := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hop _) (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hop _) (norm_nonneg _)))
    _ < ε := by
      nlinarith only [small _ _ (norm_nonneg _) (norm_nonneg _) hxu,
        small _ _ (norm_nonneg _) (norm_nonneg _) hyv]

theorem ternary_centered_power_commutes
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B W : H →L[ℂ] H) (hBW : Commute B W) (s : ℂ) (k : ℕ) :
    Commute B (s • W ^ k - 1) := by
  change B * (s • W ^ k - 1) = (s • W ^ k - 1) * B
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    (hBW.pow_right k).eq, mul_one, one_mul]

theorem commutant_essential_norm_and_compactness
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H)
    (h : ∀ K : H →L[ℂ] H, IsCompactOperator K → ‖B‖ ≤ ‖B - K‖) :
    sInf (Set.range (fun K : {K : H →L[ℂ] H // IsCompactOperator K} => ‖B - K.val‖)) = ‖B‖ ∧
    (IsCompactOperator B ↔ B = 0) := by
  have hzero : IsCompactOperator (0 : H →L[ℂ] H) := by
    refine ⟨{0}, isCompact_singleton, ?_⟩
    filter_upwards with x
    simp
  let S := Set.range (fun K : {K : H →L[ℂ] H // IsCompactOperator K} => ‖B - K.val‖)
  have least : IsLeast S ‖B‖ := by
    constructor
    · exact ⟨⟨0, hzero⟩, by simp⟩
    · rintro _ ⟨⟨K, hK⟩, rfl⟩
      exact h K hK
  refine ⟨le_antisymm (csInf_le ⟨‖B‖, least.2⟩ least.1)
    (le_csInf ⟨‖B‖, least.1⟩ least.2), ?_⟩
  constructor
  · intro hB
    have hn : ‖B‖ ≤ 0 := by simpa using h B hB
    exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  · rintro rfl
    exact hzero
```
