```lean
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
  field_simp <;> ring

theorem hp_center_sq {V : Type*} [DecidableEq V] {U S : Finset V}
    (hu : U.Nonempty) (hs : S ⊆ U) :
    ∑ v ∈ U, hpCenter U S v * hpCenter U S v =
      (S.card : ℝ) * (1 - (S.card : ℝ) / U.card) := by
  rw [hp_center_dot hu hs hs, Finset.inter_self]
  ring

#check SimpleGraph.isClique_insert
#check SimpleGraph.isClique_pair
#check SimpleGraph.CliqueFree
#check SimpleGraph.mem_neighborFinset
#check Finset.card_lt_card
#check Real.sqrt_mul_self
#check Real.sq_sqrt
```
