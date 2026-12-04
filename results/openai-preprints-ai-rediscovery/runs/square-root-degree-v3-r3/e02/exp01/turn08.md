```lean
noncomputable section

def hlPoint {ι : Type*} [DecidableEq ι] (s : Finset ι) : Cube ι :=
  fun i => decide (i ∈ s)

def hlPoints {ι : Type*} [Fintype ι] [DecidableEq ι] : Finset ι ≃ Cube ι where
  toFun := hlPoint
  invFun x := Finset.univ.filter (fun i => x i = true)
  left_inv s := by ext i; simp [hlPoint]
  right_inv x := by funext i; cases h : x i <;> simp [hlPoint, h]

def hlLayerRaw {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, f (hlPoint s)

def hlLevel {n : ℕ} (f : Cube (Fin n) → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, fourierCoeff f s

theorem hlPoint_prod {n : ℕ} (s : Finset (Fin n)) (z : ℝ) :
    (∏ i, (sign (hlPoint s i) * z + 1)) =
      (1 - z) ^ s.card * (1 + z) ^ (n - s.card) := by
  classical
  let g := fun i => sign (hlPoint s i) * z + 1
  have ha : (∏ i ∈ s, g i) = (1-z)^s.card := by
    calc
      _ = ∏ _i ∈ s, (1-z) := Finset.prod_congr rfl (fun i hi => by simp [g, hlPoint, hi, sign]; ring)
      _ = _ := by simp
  have hb : (∏ i ∈ Finset.univ \ s, g i) = (1+z)^(n-s.card) := by
    calc
      _ = ∏ _i ∈ Finset.univ \ s, (1+z) := Finset.prod_congr rfl (fun i hi => by
        have hn := (Finset.mem_sdiff.mp hi).2
        simp [g, hlPoint, hn, sign, add_comm])
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
  change (∏ i, g i) = _
  rw [← Finset.prod_sdiff (Finset.subset_univ s), ha, hb, mul_comm]

theorem hl_all_layers {n : ℕ} (g : Finset (Fin n) → ℝ) :
    ∑ s, g s = ∑ t ∈ Finset.range (n+1),
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard t, g s := by
  have h : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext; simp
  simpa only [h, Finset.card_univ, Fintype.card_fin] using
    Finset.sum_powerset (Finset.univ : Finset (Fin n)) g

theorem hl_layer_diag {n : ℕ} (f : Cube (Fin n) → ℝ) (z : ℝ) :
    (∑ t ∈ Finset.range (n+1), hlLayerRaw f t * ((1-z)^t * (1+z)^(n-t))) =
      (2:ℝ)^n * ∑ t ∈ Finset.range (n+1), hlLevel f t * z^t := by
  classical
  have hl : (∑ x : Cube (Fin n), f x * ∏ i, (sign (x i)*z+1)) =
      ∑ t ∈ Finset.range (n+1), hlLayerRaw f t * ((1-z)^t * (1+z)^(n-t)) := by
    rw [← Fintype.sum_equiv (hlPoints (ι := Fin n))
      (fun s => f (hlPoint s) * ∏ i, (sign (hlPoint s i)*z+1)) _ (fun _ => rfl)]
    rw [hl_all_layers]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hlLayerRaw, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s hs => by rw [hlPoint_prod, (Finset.mem_powersetCard.mp hs).2])
  have hr : (∑ s : Finset (Fin n), fourierCoeff f s * z^s.card) =
      ∑ t ∈ Finset.range (n+1), hlLevel f t * z^t := by
    rw [hl_all_layers]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hlLevel, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2])
  have h := feedback_diagonal_expansion f z
  unfold average at h
  dsimp only at h
  rw [hl, hr] at h
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) = 2^n := by simp [Cube]
  rw [hc] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem hl_level_zero {n t : ℕ} {f : Cube (Fin n) → ℝ} (h : fourierDegree f < t) :
    hlLevel f t = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s hs
  exact feedback_coeff_zero f s (by rwa [(Finset.mem_powersetCard.mp hs).2])

theorem hl_negative_count {n : ℕ} (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) (t : ℕ) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ (n.choose t : ℤ) ∧
      hlLayerRaw f t = (n.choose t : ℝ) - 2 * (a : ℝ) := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powersetCard t
  let N := S.filter (fun s => f (hlPoint s) = -1)
  have hc : S.card = n.choose t := by simp [S, Finset.card_powersetCard]
  have hb : N.card ≤ n.choose t := hc ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hN : (∑ s ∈ S, if f (hlPoint s) = -1 then (1:ℝ) else 0) = (N.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [N]
  refine ⟨(N.card : ℤ), by positivity, by exact_mod_cast hb, ?_⟩
  calc
    hlLayerRaw f t = ∑ s ∈ S, (1 - 2 * (if f (hlPoint s) = -1 then (1:ℝ) else 0)) := by
      exact Finset.sum_congr rfl (fun s _ => by rcases hf (hlPoint s) with h | h <;> norm_num [h])
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hN]; simp [hc]

set_option maxHeartbeats 0 in
theorem hl_moments_four (f : Cube (Fin 4) → ℝ) :
    let v := hlLayerRaw f
    let l := hlLevel f
    16*l 0 = v 0 + v 1 + v 2 + v 3 + v 4 ∧
    16*l 1 = 4*v 0 + 2*v 1 - 2*v 3 - 4*v 4 ∧
    16*l 2 = 6*v 0 - 2*v 2 + 6*v 4 ∧
    16*l 3 = 4*v 0 - 2*v 1 + 2*v 3 - 4*v 4 ∧
    16*l 4 = v 0 - v 1 + v 2 - v 3 + v 4 := by
  dsimp only
  have a := hl_layer_diag f (-2)
  have b := hl_layer_diag f (-1)
  have c := hl_layer_diag f 0
  have d := hl_layer_diag f 1
  have e := hl_layer_diag f 2
  norm_num [Finset.sum_range_succ] at a b c d e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [a,b,c,d,e]

end
```
