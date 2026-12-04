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
  have hprod (S : Finset V) : S ⊆ W →
      (∏ v ∈ S, (t v + 1)) ≤ ∏ v ∈ S, Real.exp (t v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      intro hsub
      have hSW : S ⊆ W := fun _ hv => hsub (Finset.mem_insert_of_mem hv)
      simp only [Finset.prod_insert ha]
      exact mul_le_mul (Real.add_one_le_exp _) (ih hSW)
        (Finset.prod_nonneg fun v hv => add_nonneg (ht v (hSW hv)).le zero_le_one)
        (Real.exp_pos _).le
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
      _ ≤ ∏ v ∈ W, Real.exp (t v) := hprod W (fun _ hv => hv)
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

open Classical in
theorem fractional_witness_root_budget
    {V A : Type*} [DecidableEq V] [Fintype A]
    (W : Finset V) (F : Finset (Finset V)) (hFW : F ⊆ W.powerset) (hF : F.Nonempty)
    (R : A → Finset V) (μ : A → ℝ) (q : V → ℝ)
    (hind : ∀ i, (R i).powerset ⊆ F)
    (hμ : ∀ i, 0 ≤ μ i) (htotal : ∑ i, μ i = 1)
    (hq : ∀ v ∈ W, 0 < q v)
    (hcover : ∀ v ∈ W, q v ≤ ∑ i, if v ∈ R i then μ i else 0)
    (D : ℝ) (hD : 0 < D) :
    (1 + (F.card : ℝ)) * Real.log D ≤
      D + 2 * ∑ S ∈ F, ∑ v ∈ S, -Real.log ((Real.log 2 / 2) * q v) := by
  have hz : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hhalf (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 2 := by
    have he := Real.log_le_sub_one_of_pos (half_pos hx)
    rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at he
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : Real.log D - Real.log (F.card : ℝ) ≤ (D / 2) / (F.card : ℝ) := by
    calc
      _ = Real.log (D / (F.card : ℝ)) := (Real.log_div hD.ne' hz.ne').symm
      _ ≤ (D / (F.card : ℝ)) / 2 := hhalf _ (div_pos hD hz)
      _ = _ := by ring
  have he := fractional_witness_link_entropy W F hFW hF R μ q hind hμ htotal hq hcover
  linarith only [he, (le_div_iff₀ hz).mp hu, hhalf D hD]
```
