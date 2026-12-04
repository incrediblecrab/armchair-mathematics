```lean
open scoped BigOperators

def momentSynthesis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (c : Fin n → ℂ) : E := ∑ i, c i • a i

def momentBudget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) : Set E :=
  momentSynthesis a '' {c : Fin n → ℂ | ∑ i, ‖c i‖ ≤ L}

theorem momentBudget_compact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) (hL : 0 ≤ L) : IsCompact (momentBudget a L) := by
  let S := {c : Fin n → ℂ | ∑ i, ‖c i‖ ≤ L}
  have hc : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hb : S ⊆ Metric.closedBall (0 : Fin n → ℂ) L := by
    intro c h
    change ∑ i, ‖c i‖ ≤ L at h
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro i
    exact (Finset.single_le_sum (f := fun j => ‖c j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans h
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hc hb
  apply hS.image
  unfold momentSynthesis
  fun_prop

theorem momentBudget_convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) : Convex ℝ (momentBudget a L) := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ s t hs ht hst
  refine ⟨fun i => s • c i + t • d i, ?_, ?_⟩
  · change ∑ i, ‖c i‖ ≤ L at hc
    change ∑ i, ‖d i‖ ≤ L at hd
    change ∑ i, ‖s • c i + t • d i‖ ≤ L
    calc
      _ ≤ ∑ i, (s * ‖c i‖ + t * ‖d i‖) := by
        apply Finset.sum_le_sum
        intro i _
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
          using norm_add_le (s • c i) (t • d i)
      _ = s * (∑ i, ‖c i‖) + t * (∑ i, ‖d i‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ s * L + t * L := add_le_add (mul_le_mul_of_nonneg_left hc hs)
        (mul_le_mul_of_nonneg_left hd ht)
      _ = L := by rw [← add_mul, hst, one_mul]
  · simp only [momentSynthesis, add_smul, Finset.smul_sum, Finset.sum_add_distrib,
      smul_assoc]

theorem momentBudget_support_vertex
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (L : ℝ) (hL : 0 ≤ L) (y : E) (i : Fin n) :
    ∃ w ∈ momentBudget a L, (inner ℂ y w).re = L * ‖inner ℂ y (a i)‖ := by
  let q := inner ℂ y (a i)
  let c : ℂ := ((L * ‖q‖ : ℝ) : ℂ) / q
  have hc : ‖c‖ ≤ L := by
    by_cases h : q = 0
    · simpa [c, h] using hL
    · change ‖((L * ‖q‖ : ℝ) : ℂ) / q‖ ≤ L
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hL (norm_nonneg _))]
      exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr le_rfl
  have hcq : c * q = ((L * ‖q‖ : ℝ) : ℂ) := by
    by_cases h : q = 0
    · simp [c, h]
    · exact div_mul_cancel₀ _ h
  refine ⟨c • a i, ⟨(fun j => if j = i then c else 0), ?_, ?_⟩, ?_⟩
  · change (∑ j : Fin n, ‖if j = i then c else 0‖) ≤ L
    simpa [apply_ite] using hc
  · simp [momentSynthesis, ite_smul]
  · rw [inner_smul_right]
    exact congrArg Complex.re hcq

theorem momentBudget_attained_dual
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (u : E) (L : ℝ) (hL : 0 ≤ L) :
    ∃ b ∈ momentBudget a L, ∃ y : E, y = (‖u - b‖⁻¹ : ℝ) • (u - b) ∧ ‖y‖ ≤ 1 ∧
      (∀ w ∈ momentBudget a L, ‖u - b‖ ≤ ‖u - w‖) ∧
      ∀ i : Fin n, ‖u - b‖ + L * ‖inner ℂ y (a i)‖ ≤ (inner ℂ y u).re := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let S := momentBudget a L
  have hne : S.Nonempty := by
    refine ⟨_, ⟨(fun _ => 0), ?_, rfl⟩⟩
    change (∑ _ : Fin n, ‖(0 : ℂ)‖) ≤ L
    simpa using hL
  obtain ⟨b, hb, hmin⟩ := (momentBudget_compact a L hL).exists_isMinOn hne
    (f := fun w => ‖u - w‖) (by fun_prop)
  have hlo : ∀ w ∈ S, ‖u - b‖ ≤ ‖u - w‖ := by
    intro w hw
    first | exact hmin hw | exact hmin w hw | exact (isMinOn_iff.mp hmin) w hw
  have heq : ‖u - b‖ = ⨅ w : S, ‖u - (w : E)‖ := by
    letI : Nonempty S := ⟨⟨b, hb⟩⟩
    apply le_antisymm
    · exact le_ciInf (fun w : S => hlo w.val w.property)
    · exact ciInf_le (show BddBelow (Set.range fun w : S => ‖u - (w : E)‖) from
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩) ⟨b, hb⟩
  have hnormal := (norm_eq_iInf_iff_real_inner_le_zero (momentBudget_convex a L) hb).mp heq
  let y := (‖u - b‖⁻¹ : ℝ) • (u - b)
  refine ⟨b, hb, y, rfl, ?_, hlo, ?_⟩
  · by_cases h : ‖u - b‖ = 0
    · simp [y, h]
    · simp [y, norm_smul, h]
  · have hid : inner ℝ y (u - b) = ‖u - b‖ := by
      change inner ℝ ((‖u - b‖⁻¹ : ℝ) • (u - b)) (u - b) = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      by_cases h : ‖u - b‖ = 0
      · simp [h]
      · simp [sq, h]
    rw [inner_sub_right] at hid
    intro i
    obtain ⟨w, hw, hwval⟩ := momentBudget_support_vertex a L hL y i
    have hs : inner ℝ y (w - b) ≤ 0 := by
      change inner ℝ ((‖u - b‖⁻¹ : ℝ) • (u - b)) (w - b) ≤ 0
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) (hnormal w hw)
    rw [inner_sub_right] at hs
    have hsep : ‖u - b‖ + inner ℝ y w ≤ inner ℝ y u := by linarith
    simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, hwval] using hsep

theorem momentBudget_weak_duality
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin n → E) (u y : E) (L t : ℝ) (ht : 0 ≤ t)
    (hy : ‖y‖ ≤ 1) (hm : ∀ i, ‖inner ℂ y (a i)‖ ≤ t) :
    ∀ w ∈ momentBudget a L, (inner ℂ y u).re - L * t ≤ ‖u - w‖ := by
  rintro w ⟨c, hc, rfl⟩
  change ∑ i, ‖c i‖ ≤ L at hc
  let w := momentSynthesis a c
  have he : inner ℂ y w = ∑ i, c i * inner ℂ y (a i) := by
    change (innerSL ℂ y) (∑ i, c i • a i) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hw : (inner ℂ y w).re ≤ L * t := calc
    _ ≤ ‖inner ℂ y w‖ := Complex.re_le_norm _
    _ = _ := congrArg norm he
    _ ≤ ∑ i, ‖c i * inner ℂ y (a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * t := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm i) (norm_nonneg _)
    _ = (∑ i, ‖c i‖) * t := (Finset.sum_mul ..).symm
    _ ≤ L * t := mul_le_mul_of_nonneg_right hc ht
  have hd : (inner ℂ y (u - w)).re ≤ ‖u - w‖ := calc
    _ ≤ ‖inner ℂ y (u - w)‖ := Complex.re_le_norm _
    _ ≤ ‖y‖ * ‖u - w‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖u - w‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = _ := one_mul _
  rw [inner_sub_right, Complex.sub_re] at hd
  change (inner ℂ y u).re - L * t ≤ ‖u - w‖
  linarith

theorem momentBudget_exact_residual
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (a : Fin (n+1) → E) (u : E) (L : ℝ) (hL : 0 ≤ L) :
    ∃ b ∈ momentBudget a L, (∀ w ∈ momentBudget a L, ‖u - b‖ ≤ ‖u - w‖) ∧
      IsGreatest {r : ℝ | ∃ (y : E) (t : ℝ), ‖y‖ ≤ 1 ∧ 0 ≤ t ∧
        (∀ i, ‖inner ℂ y (a i)‖ ≤ t) ∧ r = (inner ℂ y u).re - L * t} ‖u - b‖ := by
  obtain ⟨b, hb, y, _, hy, hlo, hdual⟩ := momentBudget_attained_dual a u L hL
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖inner ℂ y (a j)‖) Finset.univ_nonempty
  have hmax j := hi j (Finset.mem_univ j)
  refine ⟨b, hb, hlo, ?_, ?_⟩
  · refine ⟨y, _, hy, norm_nonneg _, hmax, le_antisymm ?_ ?_⟩
    · linarith [hdual i]
    · exact momentBudget_weak_duality a u y L _ (norm_nonneg _) hy hmax b hb
  · rintro r ⟨z, t, hz, ht, hm, rfl⟩
    exact momentBudget_weak_duality a u z L t ht hz hm b hb

#check Metric.totallyBounded_iff
#check isCompact_iff_totallyBounded_isComplete
#check TotallyBounded.closure
#check Metric.finite_approx_of_totallyBounded
#check IsCompact.totallyBounded
```
