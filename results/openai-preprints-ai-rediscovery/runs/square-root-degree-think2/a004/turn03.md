```lean
namespace FoldedShell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem coeff_eq (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = average (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact congrArg (fun I : Fintype (Cube ι) =>
    @average (Cube ι) I (fun x => f x * character s x)) (Subsingleton.elim _ _)

private theorem kernel (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  calc
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by
      rw [Finset.prod_one_add, hu]
      simp only [character, Finset.prod_mul_distrib]
    _ = _ := by
      split_ifs with h
      · subst y
        have hb (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases hi : x i <;> norm_num [sign, hi]
        simp [hb]
      · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hh
          exact h (funext hh)
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y, f y * (character s y * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [coeff_eq, average, mul_assoc, Finset.sum_mul]
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * (∑ s, character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (2 ^ Fintype.card ι : ℝ)⁻¹ * (f x * 2 ^ Fintype.card ι) := by
      simp [hc, kernel, mul_ite]
    _ = _ := by
      have hn : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
      field_simp

private def flip (i : ι) (x : Cube ι) : Cube ι :=
  fun j => if j = i then !(x j) else x j

private theorem flip_char (i : ι) (s : Finset ι) (x : Cube ι) :
    character s (flip i x) = (if i ∈ s then -1 else 1) * character s x := by
  have hb (j : ι) :
      sign (flip i x j) = (if j = i then (-1 : ℝ) else 1) * sign (x j) := by
    by_cases h : j = i
    · subst j
      cases hx : x i <;> norm_num [flip, sign, hx]
    · simp [flip, h]
  have hp : (∏ j ∈ s, if j = i then (-1 : ℝ) else 1) =
      if i ∈ s then -1 else 1 := by
    by_cases h : i ∈ s
    · rw [if_pos h, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hn => (hn h).elim
    · rw [if_neg h]
      apply Finset.prod_eq_one
      intro j hj
      exact if_neg (by rintro rfl; exact h hj)
  simp only [character, hb, Finset.prod_mul_distrib, hp]

-- Sample k distinct coordinates of B without replacement and flip them.
private noncomputable def draw : ℕ → Finset ι → (Cube ι → ℝ) → Cube ι → ℝ
  | 0, _, f, x => f x
  | k+1, B, f, x => (∑ i ∈ B, draw k (B.erase i) f (flip i x)) / B.card

private def moment : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | k+1, n, a =>
    (((n-a : ℕ) : ℚ) * moment k (n-1) a -
      (a : ℚ) * moment k (n-1) (a-1)) / n

private theorem count_split (B s : Finset ι) (u v : ℝ) :
    (∑ i ∈ B, if i ∈ s then u else v) =
      ((B ∩ s).card : ℝ)*u + ((B.card-(B ∩ s).card : ℕ) : ℝ)*v := by
  have h₁ : B.filter (fun i => i ∈ s) = B ∩ s := by ext; simp
  have h₂ : B.filter (fun i => i ∉ s) = B \ s := by ext; simp
  calc
    _ = (∑ _i ∈ B.filter (fun i => i ∈ s), u) +
        ∑ _i ∈ B.filter (fun i => i ∉ s), v := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = _ := by simp [h₁, h₂, Finset.card_sdiff, Finset.inter_comm s B]

private theorem draw_exp (c : Finset ι → ℝ) (k : ℕ) (B : Finset ι) (x : Cube ι) :
    draw k B (fun y => ∑ s, c s * character s y) x =
      ∑ s, c s * (moment k B.card (B ∩ s).card : ℝ) * character s x := by
  induction k generalizing B x with
  | zero => simp [draw, moment]
  | succ k ih =>
    simp only [draw, ih]
    rw [Finset.sum_comm, ← Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    let a := (B ∩ s).card
    let n := B.card
    let U := c s * (moment k (n-1) (a-1) : ℝ) * (-character s x)
    let V := c s * (moment k (n-1) a : ℝ) * character s x
    have step (i : ι) (hi : i ∈ B) :
        c s * (moment k (B.erase i).card ((B.erase i) ∩ s).card : ℝ) *
          character s (flip i x) = if i ∈ s then U else V := by
      have he : B.erase i ∩ s = (B ∩ s).erase i := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_erase]
        tauto
      rw [he, Finset.card_erase_of_mem hi, flip_char]
      by_cases hs : i ∈ s
      · simp [hs, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi,hs⟩), U, n, a]
      · have hn : i ∉ B ∩ s := fun h => hs (Finset.mem_inter.mp h).2
        simp [hs, Finset.erase_eq_of_notMem hn, V, n, a]
    rw [Finset.sum_congr rfl step, count_split]
    dsimp only [U, V, n, a]
    simp only [moment, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
    ring

private theorem draw_bounds (f : Cube ι → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (k : ℕ) (B : Finset ι) (x : Cube ι) :
    -1 ≤ draw k B f x ∧ draw k B f x ≤ 1 := by
  induction k generalizing B x with
  | zero => exact hf x
  | succ k ih =>
    by_cases hz : B.card = 0
    · simp [draw, hz]
    have hn : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hz
    constructor
    · apply (le_div_iff₀ hn).mpr
      calc
        _ = ∑ _i ∈ B, (-1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).1
    · apply (div_le_iff₀ hn).mpr
      calc
        _ ≤ ∑ _i ∈ B, (1 : ℝ) := Finset.sum_le_sum fun i _ => (ih (B.erase i) (flip i x)).2
        _ = _ := by simp

private def row (k l a b : ℕ) : ℚ :=
  moment k 3 a * moment l 8 b * (1 - (-1)^(a+b)) / 2

private def dual (a b : ℕ) : ℚ :=
  56 * row 0 3 a b + 24 * row 1 1 a b + 42 * row 1 2 a b +
  3 * row 2 0 a b + 7 * row 0 4 a b

private theorem dual_check :
    ∀ a : Fin 4, ∀ b : Fin 9, 9*a.val + 4*b.val ≤ 22 →
      dual a.val b.val =
        (if a.val+b.val = 1 then (28 : ℚ)*(3*(a.val : ℚ)+2*(b.val : ℚ)) else 0) := by
  decide +kernel

private theorem singles (f : Cube ι → ℝ) (B : Finset ι) :
    (∑ i ∈ B, fourierCoeff f {i}) =
      ∑ s : Finset ι, if s.card = 1 then ((B ∩ s).card : ℝ)*fourierCoeff f s else 0 := by
  classical
  calc
    _ = ∑ i ∈ B, ∑ s : Finset ι, if s = {i} then fourierCoeff f s else 0 := by simp
    _ = ∑ s : Finset ι, ∑ i ∈ B, if s = {i} then fourierCoeff f s else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp h
        by_cases hj : j ∈ B
        · have hb : B ∩ {j} = {j} := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
        · have hb : B ∩ {j} = ∅ := by ext i; by_cases he : i = j <;> simp [he, hj]
          simp [hb, hj]
      · have hn (i : ι) : s ≠ {i} := by rintro rfl; simp at h
        simp [h, hn]

-- This bound uses no lattice assumption or block symmetry of f. Coordinates
-- outside H and L may remain in the ambient cube after a fold.
theorem three_eight_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (H L : Finset ι) (hH : H.card = 3) (hL : L.card = 8)
    (shape : ∀ s, fourierCoeff f s ≠ 0 →
      s.card = (H ∩ s).card + (L ∩ s).card ∧
      9*(H ∩ s).card + 4*(L ∩ s).card ≤ 22) :
    3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i}) ≤ 33/7 := by
  classical
  let c := fourierCoeff f
  let A (s : Finset ι) := (H ∩ s).card
  let B (s : Finset ι) := (L ∩ s).card
  let D (k l : ℕ) (x : Cube ι) := draw k H (draw l L f) x
  let M (k l : ℕ) := (D k l (fun _ => false) - D k l (fun _ => true))/2
  have hf' (x : Cube ι) : -1 ≤ f x ∧ f x ≤ 1 := by
    rcases hf x with h | h <;> norm_num [h]
  have upper (k l : ℕ) : M k l ≤ 1 := by
    have h := draw_bounds (draw l L f) (draw_bounds f hf' l L) k H
    dsimp only [M,D]
    linarith only [(h (fun _ => false)).2, (h (fun _ => true)).1]
  have inn (l : ℕ) : draw l L f =
      fun x => ∑ s, (c s * (moment l 8 (B s) : ℝ)) * character s x := by
    have eq : f = fun y => ∑ s, c s * character s y := funext fun y => (reconstruct f y).symm
    conv_lhs => rw [eq]
    funext x
    simpa only [hL] using draw_exp c l L x
  have expansion (k l : ℕ) (x : Cube ι) :
      D k l x = ∑ s, ((c s * (moment l 8 (B s) : ℝ)) *
        (moment k 3 (A s) : ℝ)) * character s x := by
    dsimp only [D]
    rw [inn, draw_exp, hH]
  have shell (k l : ℕ) : M k l =
      ∑ s, c s * (row k l (A s) (B s) : ℝ) := by
    dsimp only [M]
    rw [expansion, expansion, ← Finset.sum_sub_distrib, ← Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · simp [hz]
    · have h := (shape s hz).1
      simp [character, sign, row, h, A, B]
      <;> ring
  have certificate :
      56*M 0 3 + 24*M 1 1 + 42*M 1 2 + 3*M 2 0 + 7*M 0 4 =
      28*(3*(∑ i ∈ H, fourierCoeff f {i}) + 2*(∑ i ∈ L, fourierCoeff f {i})) := by
    rw [singles f H, singles f L]
    simp only [shell, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hz : c s = 0
    · change fourierCoeff f s = 0 at hz
      simp [c, hz]
    have hs := shape s hz
    have ha : A s ≤ 3 := hH ▸ Finset.card_le_card (Finset.inter_subset_left : H ∩ s ⊆ H)
    have hb : B s ≤ 8 := hL ▸ Finset.card_le_card (Finset.inter_subset_left : L ∩ s ⊆ L)
    let a : Fin 4 := ⟨A s, by omega⟩
    let b : Fin 9 := ⟨B s, by omega⟩
    have hd := dual_check a b hs.2
    change dual (A s) (B s) =
      (if A s + B s = 1 then (28:ℚ)*(3*(A s : ℚ)+2*(B s : ℚ)) else 0) at hd
    have hc : s.card = A s + B s := hs.1
    by_cases he : A s + B s = 1
    · rw [if_pos he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hd'
      simp only [hc, he, if_true]
      dsimp only [A, B, c] at *
      linear_combination (fourierCoeff f s) * hd'
    · rw [if_neg he] at hd
      have hd' := congrArg (fun q : ℚ => (q : ℝ)) hd
      simp only [dual, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_zero] at hd'
      simp only [hc, if_neg he, mul_zero, add_zero]
      linear_combination (c s) * hd'
  linarith only [certificate, upper 0 3, upper 1 1, upper 1 2, upper 2 0, upper 0 4]

end FoldedShell
```
