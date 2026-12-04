```lean
open scoped BigOperators

theorem weighted_family_entropy
    {V : Type*} [DecidableEq V] (W : Finset V) (F : Finset (Finset V))
    (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (t : V → ℝ) (ht : ∀ v ∈ W, 0 < t v) :
    (F.card : ℝ) * Real.log (F.card : ℝ) ≤
      (F.card : ℝ) * (∑ v ∈ W, t v) +
        ∑ S ∈ F, ∑ v ∈ S, -Real.log (t v) := by
  classical
  have hZ : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  let m := ∑ v ∈ W, t v
  let b (S : Finset V) := ∑ v ∈ S, Real.log (t v)
  have hpart : (∑ S ∈ F, Real.exp (b S)) ≤ Real.exp m := by
    calc
      _ = ∑ S ∈ F, ∏ v ∈ S, t v := by
        apply Finset.sum_congr rfl
        intro S hS
        simp only [b, Real.exp_sum]
        exact Finset.prod_congr rfl fun v hv =>
          Real.exp_log (ht v ((Finset.mem_powerset.mp (hFW hS)) hv))
      _ ≤ ∑ S ∈ W.powerset, ∏ v ∈ S, t v :=
        Finset.sum_le_sum_of_subset_of_nonneg hFW fun S hS _ =>
          Finset.prod_nonneg fun v hv => (ht v ((Finset.mem_powerset.mp hS) hv)).le
      _ = ∏ v ∈ W, (t v + 1) := by
        first
        | solve | simp [Finset.prod_add]
        | solve | simp [add_comm, Finset.prod_one_add]
        | symm; exact?
      _ ≤ ∏ v ∈ W, Real.exp (t v) :=
        Finset.prod_le_prod (fun v hv => add_nonneg (ht v hv).le zero_le_one)
          (fun v _ => Real.add_one_le_exp (t v))
      _ = Real.exp m := by simp only [m, Real.exp_sum]
  have hlin :
      (∑ S ∈ F, (Real.log (F.card : ℝ) + b S - m + 1)) ≤ (F.card : ℝ) := by
    calc
      _ ≤ ∑ S ∈ F, Real.exp (Real.log (F.card : ℝ) + b S - m) :=
        Finset.sum_le_sum fun S _ => Real.add_one_le_exp _
      _ = ((F.card : ℝ) / Real.exp m) * ∑ S ∈ F, Real.exp (b S) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hZ]
        ring
      _ ≤ ((F.card : ℝ) / Real.exp m) * Real.exp m :=
        mul_le_mul_of_nonneg_left hpart (div_nonneg hZ.le (Real.exp_pos _).le)
      _ = _ := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, b, m] at hlin
  simp only [Finset.sum_neg_distrib]
  linarith

open Classical in
theorem fractional_witness_link_entropy
    {V A : Type*} [DecidableEq V] [Fintype A]
    (W : Finset V) (F : Finset (Finset V)) (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (R : A → Finset V) (μ : A → ℝ) (q : V → ℝ)
    (hind : ∀ i, (R i).powerset ⊆ F)
    (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hq : ∀ v ∈ W, 0 < q v)
    (hcover : ∀ v ∈ W, q v ≤ ∑ i, if v ∈ R i then μ i else 0) :
    (F.card : ℝ) * Real.log (F.card : ℝ) ≤
      2 * ∑ S ∈ F, ∑ v ∈ S, -Real.log ((Real.log 2 / 2) * q v) := by
  classical
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hRW (i : A) : R i ⊆ W := Finset.mem_powerset.mp
    (hFW (hind i (Finset.mem_powerset.mpr (fun _ hv => hv))))
  have hsize (i : A) : ((R i).card : ℝ) * Real.log 2 ≤ Real.log (F.card : ℝ) := by
    have hc := Finset.card_le_card (hind i)
    rw [Finset.card_powerset] at hc
    have hc' : (2 : ℝ) ^ (R i).card ≤ (F.card : ℝ) := by exact_mod_cast hc
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hc'
  have count (i : A) :
      (∑ v ∈ W, if v ∈ R i then μ i else 0) = ((R i).card : ℝ) * μ i := by
    have he : W.filter (fun v => v ∈ R i) = R i := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv => ⟨hRW i hv, hv⟩⟩
    rw [← Finset.sum_filter, he]
    simp
  have hQ : Real.log 2 * (∑ v ∈ W, q v) ≤ Real.log (F.card : ℝ) := by
    calc
      _ ≤ Real.log 2 * (∑ v ∈ W, ∑ i, if v ∈ R i then μ i else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcover) htwo.le
      _ = ∑ i, μ i * (((R i).card : ℝ) * Real.log 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [count]
        ring
      _ ≤ ∑ i, μ i * Real.log (F.card : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hsize i) (hμ i)
      _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]
  have hb : (∑ v ∈ W, (Real.log 2 / 2) * q v) ≤ Real.log (F.card : ℝ) / 2 := by
    rw [← Finset.mul_sum]
    linarith
  have he := weighted_family_entropy W F hFW hF (fun v => (Real.log 2 / 2) * q v)
    (fun v hv => mul_pos (half_pos htwo) (hq v hv))
  have hz : 0 ≤ (F.card : ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hb hz]
```
