```lean
namespace BiasPin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def atom (t : Finset ι) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∏ i, if i ∈ t then b i + r i * sign (x i) else 1

noncomputable def table (a : Finset ι → ℝ) (b r : ι → ℝ) (x : Cube ι) : ℝ :=
  ∑ t, a t * atom t b r x

noncomputable def raw (a : Finset ι → ℝ) : Cube ι → ℝ :=
  table a (fun _ => 0) (fun _ => 1)

noncomputable def gradient (a : Finset ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ t : Finset ι, if i ∈ t then a t * ∏ j ∈ t.erase i, b j else 0

def factor (s t : Finset ι) (i : ι) (b r : ℝ) : ℝ :=
  if i ∈ s then (if i ∈ t then r else 0) else (if i ∈ t then b else 1)

noncomputable def moment (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ t, a t * ∏ i, factor s t i (b i) (r i)

private theorem mask_character (s : Finset ι) (x : Cube ι) :
    (∏ i, if i ∈ s then sign (x i) else 1) = character s x := by
  calc
    _ = ∏ i ∈ s, (if i ∈ s then sign (x i) else 1) := by
      symm
      exact Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => if_neg hi)
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos hi)

private theorem coeff_atom (s t : Finset ι) (b r : ι → ℝ) :
    fourierCoeff (atom t b r) s = ∏ i, factor s t i (b i) (r i) := by
  classical
  have bit (i : ι) :
      (∑ u : Bool, (if i ∈ t then b i + r i * sign u else 1) *
        (if i ∈ s then sign u else 1)) = 2 * factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hs, ht, factor, Fintype.sum_bool, sign] <;> ring
  have H : (∑ x : Cube ι, atom t b r x * character s x) =
      (2 : ℝ)^Fintype.card ι * ∏ i, factor s t i (b i) (r i) := by
    calc
      _ = ∑ x : Cube ι, ∏ i, ((if i ∈ t then b i + r i * sign (x i) else 1) *
          (if i ∈ s then sign (x i) else 1)) := by
        simp only [atom, Finset.prod_mul_distrib, mask_character]
      _ = ∏ i, ∑ u : Bool, ((if i ∈ t then b i + r i * sign u else 1) *
          (if i ∈ s then sign u else 1)) := by rw [Fintype.prod_sum]
      _ = _ := by simp only [bit, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  unfold fourierCoeff average
  rw [H, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem coeff_table (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    fourierCoeff (table a b r) s = moment a b r s := by
  classical
  calc
    _ = ∑ t, a t * fourierCoeff (atom t b r) s := by
      unfold fourierCoeff average table
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by simp only [moment, coeff_atom]

theorem degree_table (a : Finset ι → ℝ) (b r : ι → ℝ) (d : ℕ)
    (hd : ∀ t, a t ≠ 0 → t.card ≤ d) : fourierDegree (table a b r) ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! big
  apply hn
  rw [coeff_table]
  unfold moment
  apply Finset.sum_eq_zero
  intro t _
  by_cases hz : a t = 0
  · simp [hz]
  have bad : ∃ i ∈ s, i ∉ t := by
    by_contra! h
    exact (not_le_of_gt big) ((Finset.card_le_card (show s ⊆ t by
      intro i hi
      exact h i hi)).trans (hd t hz))
  obtain ⟨i, his, hit⟩ := bad
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (show factor s t i (b i) (r i) = 0 by
    simp [factor, his, hit]), mul_zero]

theorem singleton_moment (a : Finset ι → ℝ) (b r : ι → ℝ) (i : ι) :
    moment a b r {i} = r i * gradient a b i := by
  classical
  unfold moment gradient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  let z (j : ι) := factor {i} t j (b j) (r j)
  by_cases hi : i ∈ t
  · have H : (∏ j, z j) = r i * ∏ j ∈ t.erase i, b j := by
      calc
        _ = ∏ j ∈ t, z j := by
          symm
          apply Finset.prod_subset (Finset.subset_univ t)
          intro j _ hj
          have hji : j ≠ i := fun e => hj (e ▸ hi)
          simp [z, factor, hj, hji]
        _ = z i * ∏ j ∈ t.erase i, z j := (Finset.mul_prod_erase t z hi).symm
        _ = _ := by
          rw [show z i = r i by simp [z, factor, hi]]
          congr 1
          apply Finset.prod_congr rfl
          intro j hj
          obtain ⟨hne, ht⟩ := Finset.mem_erase.mp hj
          simp [z, factor, hne, ht]
    change a t * (∏ j, z j) = _
    rw [H, if_pos hi]
    ring
  · have H : (∏ j, z j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, factor, hi])
    change a t * (∏ j, z j) = _
    rw [H, if_neg hi, mul_zero, mul_zero]

abbrev Ends := Bool × Bool

noncomputable def base (e : Ends) : ℝ := (sign e.1 + sign e.2) / 2
noncomputable def response (e : Ends) : ℝ := (sign e.1 - sign e.2) / 2

noncomputable def prob (b r : ℝ) (e : Ends) : ℝ :=
  (1 + sign e.1 * (b+r)) * (1 + sign e.2 * (b-r)) / 4

private theorem prob_nonneg (b r : ℝ) (h : |b| + |r| ≤ 1) (e : Ends) :
    0 ≤ prob b r e := by
  have H (v : Bool) (x : ℝ) (h₁ : -1 ≤ x) (h₂ : x ≤ 1) : 0 ≤ 1 + sign v * x := by
    cases v <;> simp [sign] <;> linarith
  have hb₁ := neg_abs_le b
  have hb₂ := le_abs_self b
  have hr₁ := neg_abs_le r
  have hr₂ := le_abs_self r
  exact div_nonneg (mul_nonneg (H e.1 _ (by linarith) (by linarith))
    (H e.2 _ (by linarith) (by linarith))) (by norm_num)

private theorem prob_mass (b r : ℝ) : ∑ e : Ends, prob b r e = 1 := by
  simp [Ends, Fintype.sum_prod_type, Fintype.sum_bool, prob, sign] <;> ring

private theorem prob_base (b r : ℝ) : ∑ e : Ends, prob b r e * base e = b := by
  simp [Ends, Fintype.sum_prod_type, Fintype.sum_bool, prob, base, sign] <;> ring

private theorem prob_response (b r : ℝ) : ∑ e : Ends, prob b r e * response e = r := by
  simp [Ends, Fintype.sum_prod_type, Fintype.sum_bool, prob, response, sign] <;> ring

noncomputable def pinned (a : Finset ι → ℝ) (v : ι → Ends) : Cube ι → ℝ :=
  table a (fun i => base (v i)) (fun i => response (v i))

theorem pinned_boolean (a : Finset ι → ℝ) (hb : IsBoolean (raw a)) (v : ι → Ends) :
    IsBoolean (pinned a v) := by
  have act (e : Ends) (u : Bool) :
      base e + response e * sign u = sign (if u then e.2 else e.1) := by
    cases u <;> simp [base, response, sign] <;> ring
  intro x
  let y : Cube ι := fun i => if x i then (v i).2 else (v i).1
  have H : pinned a v x = raw a y := by
    simp only [pinned, raw, table, atom, act, zero_add, one_mul, y]
  rw [H]
  exact hb y

private theorem moment_mix (a : Finset ι → ℝ) (b r : ι → ℝ) (s : Finset ι) :
    (∑ v : ι → Ends, (∏ i, prob (b i) (r i) (v i)) *
      moment a (fun i => base (v i)) (fun i => response (v i)) s) = moment a b r s := by
  classical
  have localEq (t : Finset ι) (i : ι) :
      (∑ e : Ends, prob (b i) (r i) e * factor s t i (base e) (response e)) =
        factor s t i (b i) (r i) := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [factor, hs, ht, prob_mass, prob_base, prob_response]
  unfold moment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    _ = a t * ∑ v : ι → Ends, ∏ i, (prob (b i) (r i) (v i) *
        factor s t i (base (v i)) (response (v i))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp only [localEq]

/-- Purification of a biased directional gain. Even with irrational, different
biases at every leaf, only four deterministic maps per leaf need be searched:
identity, reflection, and the two pins. There is no loss from bias rounding. -/
theorem realize_direction (a : Finset ι → ℝ) (hb : IsBoolean (raw a))
    (d : ℕ) (hd : ∀ t, a t ≠ 0 → t.card ≤ d)
    (b r : ι → ℝ) (hr : ∀ i, |b i| + |r i| ≤ 1) :
    ∃ v : ι → Ends, IsBoolean (pinned a v) ∧ fourierDegree (pinned a v) ≤ d ∧
      (∑ i, r i * gradient a b i) ≤ singletonSum (pinned a v) := by
  classical
  let W (v : ι → Ends) := ∏ i, prob (b i) (r i) (v i)
  let score (v : ι → Ends) :=
    ∑ i : ι, moment a (fun j => base (v j)) (fun j => response (v j)) {i}
  have mass : (∑ v, W v) = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum]
    simp [prob_mass]
  have avg : (∑ v, W v * score v) = ∑ i, moment a b r {i} := by
    dsimp only [score, W]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => moment_mix a b r {i}
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → Ends))
    score Finset.univ_nonempty
  refine ⟨v, pinned_boolean a hb v, degree_table a _ _ d hd, ?_⟩
  calc
    _ = ∑ i, moment a b r {i} := by simp only [singleton_moment]
    _ = ∑ u, W u * score u := avg.symm
    _ ≤ ∑ u, W u * score v := Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hmax u hu)
        (Finset.prod_nonneg fun i _ => prob_nonneg _ _ (hr i) (u i))
    _ = score v := by rw [← Finset.sum_mul, mass, one_mul]
    _ = singletonSum (pinned a v) := by simp only [score, singletonSum, pinned, coeff_table]

end BiasPin
```
