```lean
namespace CornerLattice

variable {ι : Type*} [Fintype ι]

private theorem kernel (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (x i) * sign (y i)) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by rw [Finset.prod_one_add]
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

set_option maxHeartbeats 2000000 in
private theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c = (2 : ℝ) ^ Fintype.card ι := by simp [c, Cube, Fintype.card_pi]
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  unfold fourierCoeff average
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι,
          f y * (character s y * character s x) := by
      dsimp only [c]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * ∑ s : Finset ι,
          character s y * character s x := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (f x * c) := by
      congr 1
      simp [kernel, hc, mul_ite]
    _ = f x := by field_simp [hc0]

variable [DecidableEq ι]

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

private theorem cap_card (f : Cube ι → ℝ) (u s : Finset ι)
    (hs : fourierCoeff f s ≠ 0) : (u ∩ s).card ≤ fourierDegree f := by
  classical
  refine (Finset.card_le_card (show u ∩ s ⊆ s from
    fun _ hh => (Finset.mem_inter.mp hh).2)).trans ?_
  unfold fourierDegree
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩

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
    | succ j => exact ⟨0, by simp [moment]⟩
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

noncomputable def pairedLevel (f : Cube ι → ℝ) (u : Finset ι)
    (k : ℕ) (x : Cube ι) : ℝ :=
  ∑ s : Finset ι, (if (u ∩ s).card = k ∨ (u ∩ s).card = k+1
    then (1 : ℝ) else 0) * (fourierCoeff f s * character s x)

theorem quintic_corner_lattice (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 5) (u : Finset ι) (x : Cube ι) :
    (∃ z : ℤ, 8 * pairedLevel f u 0 x = (z : ℝ)) ∧
    (∃ z : ℤ, 4 * pairedLevel f u 0 x + 2 * pairedLevel f u 2 x = (z : ℝ)) := by
  classical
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
          ⟨_, rfl, (cap_card f u s hz).trans hd⟩
        rw [hk]
        interval_cases k <;> norm_num [Nat.choose] <;> ring
  refine ⟨⟨8*v-4*a+4*b-3*c+2*d, ?_⟩, ⟨4*v-a+b-c+d, ?_⟩⟩
  · rw [proj.1, hv, ha, hb, hc, he]
    push_cast <;> ring
  · rw [proj.2, hv, ha, hb, hc, he]
    push_cast <;> ring

private def flip (x : Cube ι) (u : Finset ι) : Cube ι :=
  fun i => if i ∈ u then !(x i) else x i

private theorem character_flip (s u : Finset ι) (x : Cube ι) :
    character s (flip x u) = (-1 : ℝ)^(u ∩ s).card * character s x := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext i; simp [flip]
    simp [he]
  | insert i u hi ih =>
    have he : flip x (insert i u) = toggle (flip x u) i := by
      funext k
      by_cases h : k = i <;> simp [flip, toggle, h, hi]
    rw [he, character_toggle]
    by_cases h : i ∈ s
    · have he' : insert i u ∩ s = insert i (u ∩ s) := by
        ext k
        by_cases hk : k = i <;> simp [hk, h]
      have hn : i ∉ u ∩ s := fun hh => hi (Finset.mem_inter.mp hh).1
      rw [if_pos h, ih, he', Finset.card_insert_of_notMem hn, pow_succ]
      ring
    · have he' : insert i u ∩ s = u ∩ s := by
        ext k
        by_cases hk : k = i <;> simp [hk, h]
      rw [if_neg h, he', ih]

noncomputable def live (f : Cube ι → ℝ) (u : Finset ι) (x : Cube ι) : Finset ι := by
  classical
  exact u.filter fun i => f (toggle x i) ≠ f x

private theorem opposite {a b : ℝ} (ha : a = -1 ∨ a = 1)
    (hb : b = -1 ∨ b = 1) (hne : a ≠ b) : a = -b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at *

private theorem first_eq (f : Cube ι → ℝ) (hf : IsBoolean f) (u : Finset ι)
    (x : Cube ι) : moment f u 1 x = f x * ((live f u x).card : ℝ) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [moment, live]
  | insert i u hi ih =>
    have H := moment_insert f u i hi 0 x
    norm_num [zeroth] at H
    by_cases h : f (toggle x i) = f x
    · have hs : live f (insert i u) x = live f u x := by
        ext k
        by_cases hk : k = i <;> simp [live, hk, h]
      rw [hs, ← ih]
      linarith
    · have ho := opposite (hf _) (hf _) h
      have hs : live f (insert i u) x = insert i (live f u x) := by
        ext k
        by_cases hk : k = i <;> simp [live, hk, h]
      have hn : i ∉ live f u x := by simp [live, hi]
      rw [hs, Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, ← ih]
      linarith

private theorem first_signed (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ι) (x : Cube ι) :
    f x * moment f u 1 x = ((live f u x).card : ℝ) := by
  rw [first_eq f hf]
  rcases hf x with h | h <;> rw [h] <;> ring

private theorem live_eq (f : Cube ι → ℝ) (u : Finset ι) (x : Cube ι)
    (hu : ∀ i ∈ u, f (toggle x i) ≠ f x) : live f u x = u := by
  classical
  ext i
  exact ⟨fun h => (Finset.mem_filter.mp h).1,
    fun h => Finset.mem_filter.mpr ⟨h, hu i h⟩⟩

private theorem second_lower (f : Cube ι → ℝ) (hf : IsBoolean f)
    (u : Finset ι) (x : Cube ι) (hu : ∀ i ∈ u, f (toggle x i) ≠ f x) :
    (u.card : ℝ) * ((u.card : ℝ) - 1) ≤ 4 * (f x * moment f u 2 x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [moment]
  | insert i u hi ih =>
    have small (k : ι) (hk : k ∈ u) := hu k (Finset.mem_insert_of_mem hk)
    have bound := ih small
    have p := first_signed f hf u x
    rw [live_eq f u x small] at p
    have ho := opposite (hf _) (hf _) (hu i (Finset.mem_insert_self _ _))
    have q := first_signed f hf u (toggle x i)
    rw [ho, neg_mul] at q
    have nn : (0 : ℝ) ≤ ((live f u (toggle x i)).card : ℝ) := by positivity
    have H := moment_insert f u i hi 1 x
    norm_num at H
    have H' := congrArg (fun z : ℝ => f x * z) H
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    nlinarith only [bound, p, q, nn, H']

private theorem cubic_endpoints (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 3)
    (u : Finset ι) (x : Cube ι) :
    4 * moment f u 2 x =
      4 * moment f u 1 x - 2 * moment f u 1 (flip x u) +
        3 * (f (flip x u) - f x) := by
  classical
  rw [← zeroth f u (flip x u), ← zeroth f u x]
  simp only [moment, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [character_flip]
  by_cases hz : fourierCoeff f s = 0
  · simp [hz]
  · obtain ⟨k, hk, hk3⟩ : ∃ k : ℕ, (u ∩ s).card = k ∧ k ≤ 3 :=
      ⟨_, rfl, (cap_card f u s hz).trans hd⟩
    rw [hk]
    interval_cases k <;> norm_num [Nat.choose] <;> ring

private theorem all_live_le_six (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) (u : Finset ι) (x : Cube ι)
    (hu : ∀ i ∈ u, f (toggle x i) ≠ f x) : u.card ≤ 6 := by
  classical
  have hp := first_signed f hf u x
  rw [live_eq f u x hu] at hp
  have hq := first_signed f hf u (flip x u)
  have lb := second_lower f hf u x hu
  have hh := congrArg (fun z : ℝ => f x * z) (cubic_endpoints f hd u x)
  have sq : f x * f x = 1 := by rcases hf x with h | h <;> rw [h] <;> norm_num
  have hn : (0 : ℝ) ≤ ((live f u (flip x u)).card : ℝ) := by positivity
  have upper : (live f u (flip x u)).card ≤ u.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have up : ((live f u (flip x u)).card : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast upper
  by_contra! bad
  have hb : (7 : ℝ) ≤ (u.card : ℝ) := by
    exact_mod_cast (show 7 ≤ u.card by omega)
  have prod := mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℝ) ≤ (u.card : ℝ) by positivity)
  by_cases h : f (flip x u) = f x
  · rw [h] at hh hq
    nlinarith only [lb, hh, hp, hq, hn, hb, prod]
  · have ho := opposite (hf _) (hf _) h
    rw [ho] at hh hq
    nlinarith only [lb, hh, hp, hq, up, prod, sq]

theorem cubic_sensitivity_le_six (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) (u : Finset ι) (x : Cube ι) :
    (live f u x).card ≤ 6 := by
  classical
  apply all_live_le_six f hf hd (live f u x) x
  intro i hi
  exact (Finset.mem_filter.mp hi).2

noncomputable def line (f : Cube ι → ℝ) (u : Finset ι) (x : Cube ι) : ℝ :=
  ∑ s : Finset ι, if (u ∩ s).card = 1 then fourierCoeff f s * character s x else 0

private theorem line_endpoints (f : Cube ι → ℝ) (hd : fourierDegree f ≤ 4)
    (u : Finset ι) (x : Cube ι) :
    4 * line f u x =
      (3 * f x - moment f u 1 x) - (3 * f (flip x u) - moment f u 1 (flip x u)) := by
  classical
  rw [← zeroth f u x, ← zeroth f u (flip x u)]
  simp only [line, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [character_flip]
  by_cases hz : fourierCoeff f s = 0
  · simp [hz]
  · obtain ⟨k, hk, hk4⟩ : ∃ k : ℕ, (u ∩ s).card = k ∧ k ≤ 4 :=
      ⟨_, rfl, (cap_card f u s hz).trans hd⟩
    rw [hk]
    interval_cases k <;> norm_num [Nat.choose] <;> ring

theorem cubic_face_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) (u : Finset ι) (x : Cube ι) :
    |line f u x| ≤ 3 / 2 := by
  classical
  have bd (y : Cube ι) : |3 * f y - moment f u 1 y| ≤ 3 := by
    rw [first_eq f hf]
    have hi : ((live f u y).card : ℝ) ≤ 6 := by
      exact_mod_cast cubic_sensitivity_le_six f hf hd u y
    have lo : (0 : ℝ) ≤ ((live f u y).card : ℝ) := by positivity
    rcases hf y with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  have eqn := line_endpoints f (by omega) u x
  obtain ⟨l₁, h₁⟩ := abs_le.mp (bd x)
  obtain ⟨l₂, h₂⟩ := abs_le.mp (bd (flip x u))
  rw [abs_le]
  constructor <;> linarith only [eqn, l₁, h₁, l₂, h₂]

private theorem quarter (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) (u : Finset ι) (x : Cube ι) :
    ∃ k : ℤ, 4 * line f u x = (k : ℝ) := by
  have h (y : Cube ι) : ∃ k : ℤ, 3 * f y - moment f u 1 y = (k : ℝ) := by
    rw [first_eq f hf]
    rcases hf y with hh | hh
    · refine ⟨(live f u y).card - (3 : ℤ), ?_⟩
      rw [hh]; push_cast; ring
    · refine ⟨(3 : ℤ) - (live f u y).card, ?_⟩
      rw [hh]; push_cast; ring
  obtain ⟨a, ha⟩ := h x
  obtain ⟨b, hb⟩ := h (flip x u)
  exact ⟨a-b, by rw [line_endpoints f hd, ha, hb, Int.cast_sub]⟩

private def bit (s : Finset ι) (i : ι) : ℝ := if i ∈ s then -1 else 1

private theorem bitsum (u s : Finset ι) :
    (∑ i ∈ u, bit s i) = (u.card : ℝ) - 2 * ((u ∩ s).card : ℝ) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    by_cases h : i ∈ s
    · have he : insert i u ∩ s = insert i (u ∩ s) := by
        ext k
        by_cases hk : k = i <;> simp [hk, h]
      have hn : i ∉ u ∩ s := fun hh => hi (Finset.mem_inter.mp hh).1
      simp [Finset.sum_insert, hi, ih, he, hn, bit, h]
      <;> ring
    · have he : insert i u ∩ s = u ∩ s := by
        ext k
        by_cases hk : k = i <;> simp [hk, h]
      simp [Finset.sum_insert, hi, ih, he, bit, h]
      <;> ring

/-- Deleting and fixing one free variable gives two faces. Averaged over
    all such deletions, each singleton survives exactly `u.card - 1` times. -/
theorem deletion_sum (f : Cube ι → ℝ) (u : Finset ι) (x : Cube ι) :
    (∑ i ∈ u, (line f (u.erase i) x + line f (u.erase i) (toggle x i))) =
      (2 * ((u.card : ℝ) - 1)) * line f u x := by
  classical
  let t (s : Finset ι) := if (u ∩ s).card = 1 then fourierCoeff f s * character s x else 0
  have one (i : ι) :
      line f (u.erase i) x + line f (u.erase i) (toggle x i) =
        ∑ s : Finset ι, (1 + bit s i) * t s := by
    simp only [line, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [character_toggle]
    by_cases h : i ∈ s
    · simp only [if_pos h, bit, add_neg_cancel, zero_mul]
      split_ifs <;> ring
    · have he : u.erase i ∩ s = u ∩ s := by
        ext k
        by_cases hk : k = i <;> simp [hk, h]
      simp only [he, if_neg h, t, bit]
      split_ifs <;> ring
  calc
    _ = ∑ s : Finset ι, (∑ i ∈ u, (1 + bit s i)) * t s := by
      simp only [one, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, bitsum,
        line, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : (u ∩ s).card = 1 <;> simp [t, h] <;> ring

/-- Two distinct flips among eight directions, padded by idle directions
    when necessary. The odd part on a quartic face has only levels 1 and 3. -/
set_option maxHeartbeats 1500000 in
private theorem small_face (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) (u : Finset ι) (hn : u.card ≤ 8) (x : Cube ι) :
    32 * line f u x ≤ 60 := by
  classical
  let J := (↥u) ⊕ Fin (8 - u.card)
  have hJ : Fintype.card J = 8 := by simp [J]; omega
  let move : J → Cube ι → Cube ι
    | .inl i, y => toggle y i.val
    | .inr _, y => y
  let w (s : Finset ι) : J → ℝ
    | .inl i => bit s i.val
    | .inr _ => 1
  have effect (s : Finset ι) (i : J) (y : Cube ι) :
      character s (move i y) = w s i * character s y := by
    cases i with
    | inl i => by_cases h : i.val ∈ s <;> simp [move, w, bit, character_toggle, h]
    | inr i => simp [move, w]
  have undo (i : J) : move i (move i x) = x := by
    cases i with
    | inr i => rfl
    | inl i =>
      funext k
      by_cases hk : k = i.val <;> simp [move, toggle, hk]
  have hw (s : Finset ι) : (∑ j : J, w s j) = 8 - 2 * ((u ∩ s).card : ℝ) := by
    have sub : (∑ i : ↥u, bit s i.val) = ∑ i ∈ u, bit s i := by
      exact Finset.sum_attach u (bit s)
    have hc : ((8-u.card : ℕ) : ℝ) = 8 - (u.card : ℝ) := by
      rw [Nat.cast_sub hn]; norm_num
    change (∑ j : (↥u) ⊕ Fin (8-u.card), w s j) = _
    rw [Fintype.sum_sum_type]
    simp only [w, sub, bitsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hc]
    ring
  let g (y : Cube ι) := (f y - f (flip y u)) / 2
  have bound (y : Cube ι) : g y ≤ 1 := by
    rcases hf y with h | h <;> rcases hf (flip y u) with k | k <;> norm_num [g, h, k]
  let a (s : Finset ι) := (1 - (-1 : ℝ)^(u ∩ s).card) / 2 * fourierCoeff f s
  have expansion (y : Cube ι) : g y = ∑ s : Finset ι, a s * character s y := by
    dsimp only [g]
    rw [← inversion f y, ← inversion f (flip y u), ← Finset.sum_sub_distrib,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [character_flip]
    dsimp only [a]
    ring
  let c (s : Finset ι) := a s * character s x
  have twice (i j : J) : g (move i (move j x)) = ∑ s : Finset ι, c s * (w s i * w s j) := by
    rw [expansion]
    apply Finset.sum_congr rfl
    intro s _
    rw [effect, effect]
    dsimp only [c]
    ring
  let K (s : Finset ι) := 8 - 2 * ((u ∩ s).card : ℝ)
  have total : (∑ i : J, ∑ j : J, g (move i (move j x))) =
      ∑ s : Finset ι, (K s)^2 * c s := by
    calc
      _ = ∑ i : J, ∑ s : Finset ι, (c s * w s i) * (∑ j : J, w s j) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [twice, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = ∑ s : Finset ι, ∑ i : J, (c s * K s) * w s i := by
        rw [Finset.sum_comm]
        simp only [hw, K]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [← Finset.mul_sum, hw, K]
        apply Finset.sum_congr rfl
        intro s _
        ring
  have ub : (∑ i : J, ∑ j : J, g (move i (move j x))) ≤ 8 * g x + 56 := by
    calc
      _ ≤ ∑ i : J, ∑ j : J, ((1 : ℝ) + if j = i then g x - 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j; rw [undo, if_pos rfl]; linarith
        · simpa [h] using bound (move i (move j x))
      _ = _ := by simp [Finset.sum_add_distrib, hJ]; ring
  have identity : (∑ s : Finset ι, (K s)^2 * c s) - 4 * g x = 32 * line f u x := by
    rw [expansion]
    simp only [line, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [K, c, a]
    by_cases hz : fourierCoeff f s = 0
    · simp [hz]
    · obtain ⟨k, hk, hk4⟩ : ∃ k : ℕ, (u ∩ s).card = k ∧ k ≤ 4 :=
        ⟨_, rfl, (cap_card f u s hz).trans hd⟩
      rw [hk]
      interval_cases k <;> norm_num <;> ring
  rw [total] at ub
  linarith only [identity, ub, bound x]

theorem quartic_face_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) (u : Finset ι) (x : Cube ι) :
    line f u x ≤ 7 / 4 := by
  classical
  induction u using Finset.strongInductionOn generalizing x
  rename_i u ih
  by_contra! bad
  obtain ⟨k, hk⟩ := quarter f hf hd u x
  have h7 : (7 : ℝ) < (k : ℝ) := by linarith
  have hk7 : (7 : ℤ) < k := by exact_mod_cast h7
  have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (8 : ℤ) ≤ k by omega)
  have hlo : 2 ≤ line f u x := by linarith
  by_cases hn : u.card ≤ 8
  · linarith only [small_face f hf hd u hn x, hlo]
  · have h9 : (9 : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast (show 9 ≤ u.card by omega)
    have hsum : (∑ i ∈ u, (line f (u.erase i) x + line f (u.erase i) (toggle x i))) ≤
        ∑ _i ∈ u, (7 / 4 + 7 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact add_le_add (ih _ (Finset.erase_ssubset hi) x) (ih _ (Finset.erase_ssubset hi) _)
    rw [deletion_sum] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith only [hsum, h9,
      mul_nonneg (show 0 ≤ (u.card : ℝ) - 1 by linarith) (sub_nonneg.mpr hlo)]

private theorem line_univ (f : Cube ι → ℝ) :
    line f Finset.univ (fun _ => false) = singletonSum f := by
  classical
  have one (s : Finset ι) :
      (if s.card = 1 then fourierCoeff f s else 0) =
        ∑ i : ι, if s = {i} then fourierCoeff f {i} else 0 := by
    by_cases h : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      simp
    · have hn (i : ι) : s ≠ {i} := fun he => h (by simp [he])
      simp [h, hn]
  simp only [line, Finset.univ_inter, character, sign, Bool.false_eq_true, ite_false,
    Finset.prod_const_one, mul_one]
  simp_rw [one]
  rw [Finset.sum_comm]
  simp [singletonSum]

theorem cubic_singletonSum (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 3) : |singletonSum f| ≤ 3 / 2 := by
  rw [← line_univ]
  exact cubic_face_bound f hf hd _ _

theorem quartic_singletonSum (f : Cube ι → ℝ) (hf : IsBoolean f)
    (hd : fourierDegree f ≤ 4) : singletonSum f ≤ 7 / 4 := by
  rw [← line_univ]
  exact quartic_face_bound f hf hd _ _

end CornerLattice
```
