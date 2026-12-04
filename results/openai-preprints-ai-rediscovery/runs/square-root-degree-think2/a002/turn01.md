```lean
namespace CornerLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem kernel (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (x i) * sign (y i)) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add]
    _ = _ := by
      split_ifs with h
      · subst y
        have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases hx : x i <;> norm_num [sign]
        simp [bit]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! he
          exact h (funext he)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c = (2 : ℝ) ^ Fintype.card ι := by
    simp [c, Cube, Fintype.card_pi]
  change (∑ s : Finset ι, (c⁻¹ * ∑ y : Cube ι, f y * character s y) *
    character s x) = f x
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι,
          f y * (character s y * character s x) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * ∑ s : Finset ι,
          character s y * character s x := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset ι)))
        (t := (Finset.univ : Finset (Cube ι)))]
      simp only [Finset.mul_sum]
    _ = f x := by
      simp [kernel, hc, mul_ite] <;> field_simp <;> ring

private def toggle (x : Cube ι) (i : ι) : Cube ι :=
  fun k => if k = i then !(x k) else x k

private theorem character_toggle (s : Finset ι) (x : Cube ι) (i : ι) :
    character s (toggle x i) =
      if i ∈ s then -(character s x) else character s x := by
  classical
  have bit (k : ι) : sign (toggle x i k) =
      (if k = i then (-1 : ℝ) else 1) * sign (x k) := by
    by_cases h : k = i
    · subst k
      cases hx : x i <;> norm_num [toggle, hx, sign]
    · simp [toggle, h]
  simp only [character, bit, Finset.prod_mul_distrib]
  by_cases h : i ∈ s <;> simp [Finset.prod_ite_eq', h]

noncomputable def moment (f : Cube ι → ℝ) (u : Finset ι) (j : ℕ)
    (x : Cube ι) : ℝ :=
  ∑ s : Finset ι, (((u ∩ s).card.choose j : ℕ) : ℝ) *
    (fourierCoeff f s * character s x)

private theorem zeroth (f : Cube ι → ℝ) (u : Finset ι) (x : Cube ι) :
    moment f u 0 x = f x := by
  simpa [moment] using inversion f x

private theorem moment_insert (f : Cube ι → ℝ) (u : Finset ι) (i : ι)
    (hi : i ∉ u) (j : ℕ) (x : Cube ι) :
    (2 : ℝ)^(j+1) * moment f (insert i u) (j+1) x =
      (2 : ℝ)^(j+1) * moment f u (j+1) x + 2^j * moment f u j x -
        2^j * moment f u j (toggle x i) := by
  classical
  simp only [moment, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [character_toggle]
  by_cases h : i ∈ s
  · have he : insert i u ∩ s = insert i (u ∩ s) := by
      ext k
      by_cases hk : k = i <;> simp [hk, h]
    have hn : i ∉ u ∩ s := fun hh => hi (Finset.mem_inter.mp hh).1
    have hc : (insert i u ∩ s).card = (u ∩ s).card + 1 := by simp [he, hn]
    simp only [hc, Nat.choose_succ_succ, Nat.cast_add, if_pos h, pow_succ]
    ring
  · have he : insert i u ∩ s = u ∩ s := by
      ext k
      by_cases hk : k = i <;> simp [hk, h]
    rw [he, if_neg h]
    ring

/-- The nonconstant binomial moments on every face have an extra factor of two
    in their dyadic numerators. No degree assumption is needed. -/
theorem moment_lattice (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ι) (j : ℕ) (x : Cube ι) :
    ∃ z : ℤ, (2 : ℝ)^j * moment f u j x =
      2 * (z : ℝ) + (if j = 0 then 1 else 0) := by
  classical
  have base (v : Finset ι) (y : Cube ι) :
      ∃ z : ℤ, (2 : ℝ)^0 * moment f v 0 y =
        2 * (z : ℝ) + (if (0 : ℕ) = 0 then 1 else 0) := by
    rcases hf y with h | h
    · exact ⟨-1, by rw [zeroth, h]; norm_num⟩
    · exact ⟨0, by rw [zeroth, h]; norm_num⟩
  induction u using Finset.induction_on generalizing j x with
  | empty =>
    cases j with
    | zero => exact base _ _
    | succ j => exact ⟨0, by simp [moment, Nat.choose]⟩
  | insert i u hi ih =>
    cases j with
    | zero => exact base _ _
    | succ j =>
      obtain ⟨a, ha⟩ := ih (j+1) x
      obtain ⟨b, hb⟩ := ih j x
      obtain ⟨c, hc⟩ := ih j (toggle x i)
      refine ⟨a+b-c, ?_⟩
      rw [moment_insert f u i hi j x, ha, hb, hc]
      push_cast <;> ring

/-- Signed sum of the two indicated levels in the coordinates `u`, keeping
    the coordinates outside `u` fixed at `x`. -/
noncomputable def pairedLevel (f : Cube ι → ℝ) (u : Finset ι)
    (k : ℕ) (x : Cube ι) : ℝ :=
  ∑ s : Finset ι, (if (u ∩ s).card = k ∨ (u ∩ s).card = k+1
    then (1 : ℝ) else 0) * (fourierCoeff f s * character s x)

/-- In particular, for an odd quintic on the full cube, the two expressions
    here are `8*A` and `4*A + 2*B` for the signed singleton and cubic sums
    at any corner. The paired version also applies to nonodd restrictions. -/
theorem quintic_corner_lattice (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 5) (u : Finset ι) (x : Cube ι) :
    (∃ z : ℤ, 8 * pairedLevel f u 0 x = (z : ℝ)) ∧
    (∃ z : ℤ, 4 * pairedLevel f u 0 x + 2 * pairedLevel f u 2 x = (z : ℝ)) := by
  classical
  have cap (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : (u ∩ s).card ≤ 5 := by
    have h : s.card ≤ fourierDegree f := by
      unfold fourierDegree
      apply Finset.le_sup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    exact (Finset.card_le_card (show u ∩ s ⊆ s from
      fun _ hh => (Finset.mem_inter.mp hh).2)).trans (h.trans hd)
  have integral (j : ℕ) : ∃ z : ℤ, (2 : ℝ)^j * moment f u (j+1) x = z := by
    obtain ⟨z, hz⟩ := moment_lattice f hf u (j+1) x
    refine ⟨z, ?_⟩
    simp only [pow_succ, Nat.succ_ne_zero, if_false, add_zero] at hz
    linear_combination hz / 2
  obtain ⟨v, hv⟩ : ∃ v : ℤ, moment f u 0 x = v := by
    simp only [zeroth]
    rcases hf x with h | h
    · exact ⟨-1, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  obtain ⟨a, ha⟩ := integral 1
  obtain ⟨b, hb⟩ := integral 2
  obtain ⟨c, hc⟩ := integral 3
  obtain ⟨d, he⟩ := integral 4
  norm_num at ha hb hc he
  have proj :
      8 * pairedLevel f u 0 x =
        8 * moment f u 0 x - 4 * (2 * moment f u 2 x) +
        4 * (4 * moment f u 3 x) - 3 * (8 * moment f u 4 x) +
        2 * (16 * moment f u 5 x) ∧
      4 * pairedLevel f u 0 x + 2 * pairedLevel f u 2 x =
        4 * moment f u 0 x - 2 * moment f u 2 x + 4 * moment f u 3 x -
        8 * moment f u 4 x + 16 * moment f u 5 x := by
    constructor
    all_goals
      simp only [pairedLevel, moment, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hz : fourierCoeff f s = 0
      · simp [hz]
      · obtain ⟨k, hk, hk5⟩ : ∃ k : ℕ, (u ∩ s).card = k ∧ k ≤ 5 :=
          ⟨_, rfl, cap s hz⟩
        rw [hk]
        interval_cases k <;> norm_num [Nat.choose] <;> ring
  refine ⟨⟨8*v-4*a+4*b-3*c+2*d, ?_⟩, ⟨4*v-a+b-c+d, ?_⟩⟩
  · rw [proj.1, hv, ha, hb, hc, he]
    push_cast <;> ring
  · rw [proj.2, hv, ha, hb, hc, he]
    push_cast <;> ring

end CornerLattice
```
