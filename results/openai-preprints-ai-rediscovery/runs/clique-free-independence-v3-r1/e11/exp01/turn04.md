```lean
noncomputable section

def hpIndicator {V : Type*} [DecidableEq V] (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

def hpCenter {V : Type*} [DecidableEq V] (U S : Finset V) (v : V) : ℝ :=
  hpIndicator S v - (S.card : ℝ) / U.card

theorem hp_sum_indicator {V : Type*} [DecidableEq V] {U S : Finset V} (hs : S ⊆ U) :
    ∑ v ∈ U, hpIndicator S v = (S.card : ℝ) := by
  have hf : U.filter (fun v => v ∈ S) = S := by
    ext v
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hs h, h⟩⟩
  simp only [hpIndicator, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem hp_center_dot {V : Type*} [DecidableEq V] {U S T : Finset V}
    (hu : U.Nonempty) (hs : S ⊆ U) (ht : T ⊆ U) :
    ∑ v ∈ U, hpCenter U S v * hpCenter U T v =
      ((S ∩ T).card : ℝ) - (S.card : ℝ) * T.card / U.card := by
  have hi : S ∩ T ⊆ U := fun _ h => hs (Finset.mem_inter.mp h).1
  have prod (v : V) : hpIndicator S v * hpIndicator T v = hpIndicator (S ∩ T) v := by
    by_cases h : v ∈ S <;> by_cases k : v ∈ T <;> simp [hpIndicator, h, k]
  have hD : (U.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hu).ne'
  simp only [hpCenter, sub_mul, mul_sub, prod, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hp_sum_indicator hi, hp_sum_indicator hs,
    hp_sum_indicator ht, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

def hpScale (d a : ℝ) : ℝ := Real.sqrt (a * (d - a))

def hpWeight (d a : ℝ) : ℝ := a / hpScale d a

def hpBlock {V : Type*} [DecidableEq V] (U S : Finset V) (v : V) : ℝ :=
  hpCenter U S v / hpScale U.card S.card

theorem hp_weight_sq {d a : ℝ} (ha : 0 < a) (had : a < d) :
    hpWeight d a ^ 2 = a / (d - a) := by
  rw [hpWeight, div_pow, hpScale, Real.sq_sqrt (mul_nonneg ha.le (sub_nonneg.mpr had.le))]
  field_simp [ha.ne', (sub_pos.mpr had).ne'] <;> ring

theorem hp_block_norm {V : Type*} [DecidableEq V] {U S : Finset V}
    (hs : S ⊆ U) (hpos : 0 < S.card) (hlt : S.card < U.card) :
    ∑ v ∈ U, hpBlock U S v * hpBlock U S v = 1 / (U.card : ℝ) := by
  have hu := Finset.card_pos.mp (hpos.trans hlt)
  have ha : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hd : (S.card : ℝ) < U.card := by exact_mod_cast hlt
  simp only [hpBlock, div_mul_div_comm, ← Finset.sum_div, hp_center_dot hu hs hs,
    Finset.inter_self, hpScale, Real.mul_self_sqrt (mul_nonneg ha.le (sub_nonneg.mpr hd.le))]
  field_simp [ha.ne', (ha.trans hd).ne', (sub_pos.mpr hd).ne'] <;> ring

theorem hp_block_disjoint_dot {V : Type*} [DecidableEq V] {U S T : Finset V}
    (hu : U.Nonempty) (hs : S ⊆ U) (ht : T ⊆ U) (hst : S ∩ T = ∅) :
    ∑ v ∈ U, hpBlock U S v * hpBlock U T v =
      -(hpWeight U.card S.card * hpWeight U.card T.card) / U.card := by
  simp only [hpBlock, div_mul_div_comm, ← Finset.sum_div, hp_center_dot hu hs ht,
    hst, Finset.card_empty, Nat.cast_zero, zero_sub, hpWeight, div_eq_mul_inv, mul_inv_rev]
  ring

end
```
