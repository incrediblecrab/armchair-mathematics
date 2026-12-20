import ConvertibleGoods.SmallAlpha

/-!
# Four conversions for small α

`four_suffice_small` (four conversions always suffice when `0 < α` and `3α^3 - 3α^2 + 17α - 1 ≥ 0`), the instance `V5 α` with `needs_five`, `threshold4` (four conversions always suffice iff `3α^3 - 3α^2 + 17α - 1 ≥ 0`, for every `0 < α`) and `worst_case4` (the exact worst case for `α₄ ≤ α < 1/2`), with the core `core4`. The base cases `base5k` … `base8k` are case splits found by computation and checked by `linarith`; they are the slowest part of the package to elaborate (heartbeat limits up to 16,000,000, and 64,000,000 for `needs_five`). The proof text is that of the single file compiled in run 50569583528, with the namespace renamed.
-/

open Finset

namespace ConvertibleGoods

/-! ## Four conversions down to `α₄ ≈ 0.0594094`, the real root of `3α^3 - 3α^2 + 17α - 1`

Added December 19, 2026.

`Good4 α S v M`: at most four conversions, AND the converted value is at least `1/2 · M` (`M` = the largest value).
The same reductions as for three conversions carry it: merging the smallest good into the largest when
`(1 - 3α)·y ≤ α·M` (`merge4`), setting aside a signed set of non-maximal goods whose signed sum is at most
`α · 1/2 · M` (`drop4`), and, for ten or more goods, a pigeonhole on the 512 subset sums of nine goods (`bucket9`; the
subset-sum cancellation idea is the one alvinhhh/solved-conjectures uses for the asymptotics). Nine goods are reduced
by dropping two consecutive goods that differ by at most `α · 1/2 · M` (`drop_pair`) or else by a pigeonhole on the 256
subset sums of the eight non-maximal goods, whose total is then small (`bucket8`). What is left is an irreducible list
of 5 to 8 goods (`base5k` … `base8k`), closed by case splits found by computation and checked here by `linarith`;
the cubic enters only in `base5k` (`quintic_contra`, `quintic_contra2`).

Lower bound: `V5 α = (8, 3α^2 - 2α + 7, 4α + 4, 3 + 5α - 16α^2 + 3α^3 - 3α^4, 2 - 2α)` needs five conversions whenever
`3α^3 - 3α^2 + 17α - 1 < 0` (`needs_five`). Its fourth value is `α^2 + 4α + 3 - α·p₄(α)`: without the `-α·p₄` term three
constraints are tight for every `α` and one conversion would do. -/

section FourConv

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {ι : Type*} [DecidableEq ι]

/-- At most four conversions, converted value at least `1/2 · M`. -/
def Good4 (α : ℝ) (S : Finset ι) (v : ι → ℝ) (M : ℝ) : Prop :=
  ∃ D ⊆ S, D.card ≤ 4 ∧ 1 / 2 * M ≤ ∑ i ∈ D, v i ∧ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    |∑ i ∈ S \ D, s i * v i| ≤ α * ∑ i ∈ D, v i

lemma good4_goodK (α M : ℝ) (S : Finset ι) (v : ι → ℝ) (h : Good4 α S v M) : GoodK α 4 S v := by
  obtain ⟨D, hD, hc, -, s, hs, hb⟩ := h
  exact ⟨D, hD, hc, s, hs, hb⟩

lemma good4_of (α M : ℝ) (S D : Finset ι) (v s : ι → ℝ) (hDS : D ⊆ S) (hc : D.card ≤ 4)
    (hM : 1 / 2 * M ≤ ∑ i ∈ D, v i) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : |∑ i ∈ S, s i * v i - ∑ i ∈ D, s i * v i| ≤ α * ∑ i ∈ D, v i) : Good4 α S v M :=
  ⟨D, hDS, hc, hM, s, hs, by rwa [sum_sdiff_eq_sub hDS]⟩

/-- Set aside a signed set `Q` of goods (none of them in the converted set of the rest) whose signed sum is at most
`α · 1/2 · M` in absolute value. -/
lemma drop4 (α M : ℝ) (hα : 0 ≤ α) (S Q : Finset ι) (v : ι → ℝ) (hQS : Q ⊆ S)
    (σ : ι → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hQ : |∑ i ∈ Q, σ i * v i| ≤ α * (1 / 2 * M)) (hG : Good4 α (S \ Q) v M) : Good4 α S v M := by
  obtain ⟨D, hDS, hc, hM, s, hs, hg⟩ := hG
  set g := ∑ i ∈ (S \ Q) \ D, s i * v i with hgdef
  set δ := ∑ i ∈ Q, σ i * v i with hδdef
  obtain ⟨τ, hτ, hτb⟩ := pick_abs g δ
  have hDQ : ∀ x ∈ D, x ∉ Q := fun x hx hxQ => (mem_sdiff.mp (hDS hx)).2 hxQ
  refine ⟨D, fun x hx => (mem_sdiff.mp (hDS hx)).1, hc, hM, fun i => if i ∈ Q then τ * σ i else s i, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ Q
    · simp only [if_pos h]
      rcases hτ with h1 | h1 <;> rcases hσ i with h2 | h2 <;> rw [h1, h2] <;> norm_num
    · simp only [if_neg h]; exact hs i
  · have hsplit : S \ D = ((S \ Q) \ D) ∪ Q := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx, hxD⟩
        by_cases hxQ : x ∈ Q
        · exact Or.inr hxQ
        · exact Or.inl ⟨⟨hx, hxQ⟩, hxD⟩
      · rintro (⟨⟨hx, _⟩, hxD⟩ | hxQ)
        · exact ⟨hx, hxD⟩
        · exact ⟨hQS hxQ, fun hxD => hDQ x hxD hxQ⟩
    have hdisj : Disjoint ((S \ Q) \ D) Q := by
      rw [Finset.disjoint_left]; intro x hx hxQ
      exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxQ
    rw [hsplit, sum_union hdisj]
    have h1 : ∑ i ∈ (S \ Q) \ D, (if i ∈ Q then τ * σ i else s i) * v i = g := by
      apply sum_congr rfl; intro i hi
      have : i ∉ Q := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
      simp only [if_neg this]
    have h2 : ∑ i ∈ Q, (if i ∈ Q then τ * σ i else s i) * v i = τ * δ := by
      rw [hδdef, mul_sum]
      apply sum_congr rfl; intro i hi
      simp only [if_pos hi]; ring
    rw [h1, h2]
    refine hτb.trans (max_le hg ?_)
    exact hQ.trans (mul_le_mul_of_nonneg_left hM hα)

/-- Merge the smallest non-maximal good `iy` into the largest `ia` when `(1 - 3α)·v(iy) ≤ α·v(ia)`. -/
lemma merge4 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (ia iy : ι) (hia : ia ∈ S) (hiy : iy ∈ S) (hne : iy ≠ ia) (hmin : ∀ u ∈ S, v iy ≤ v u)
    (hR : (1 - 3 * α) * v iy ≤ α * v ia)
    (hG : Good4 α (S.erase iy) (fun j => v j + if j = ia then v iy else 0)
      (v ia + if ia = ia then v iy else 0)) : Good4 α S v (v ia) := by
  obtain ⟨D, hDS, hDc, hM, s, hs, hg⟩ := hG
  beta_reduce at hg hM
  rw [if_pos (rfl : ia = ia)] at hM
  have hy0 : 0 ≤ v iy := hv iy hiy
  have hsum_w : ∀ (T : Finset ι) (f : ι → ℝ),
      ∑ j ∈ T, f j * (v j + if j = ia then v iy else 0)
        = ∑ j ∈ T, f j * v j + if ia ∈ T then f ia * v iy else 0 := by
    intro T f
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq']
  have hsumD : ∑ j ∈ D, (v j + if j = ia then v iy else 0)
      = ∑ j ∈ D, v j + if ia ∈ D then v iy else 0 := by
    have := hsum_w D (fun _ => 1); simpa using this
  rw [hsumD] at hM
  have hiyD : iy ∉ D := fun h => by simpa using hDS h
  have hDS' : D ⊆ S := hDS.trans (erase_subset _ _)
  have hnotin : iy ∉ (S.erase iy) \ D := by simp
  have hsplit : S \ D = insert iy ((S.erase iy) \ D) := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx, hxD⟩
      by_cases h : x = iy
      · exact Or.inl h
      · exact Or.inr ⟨⟨h, hx⟩, hxD⟩
    · rintro (rfl | ⟨⟨_, hx⟩, hxD⟩)
      · exact ⟨hiy, hiyD⟩
      · exact ⟨hx, hxD⟩
  by_cases hiaD : ia ∈ D
  · have hia' : ia ∉ (S.erase iy) \ D := by simp [hiaD]
    rw [hsum_w, if_neg hia', add_zero, hsumD, if_pos hiaD] at hg
    rw [if_pos hiaD] at hM
    by_cases hc2 : D.card ≤ 3
    · refine ⟨insert iy D, insert_subset hiy hDS', (card_insert_le _ _).trans (by omega), ?_, s, hs, ?_⟩
      · rw [sum_insert hiyD]; linarith
      · have hset : S \ insert iy D = (S.erase iy) \ D := by
          ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
        rw [hset, sum_insert hiyD]
        linarith [hg]
    · have hcard : (D.erase ia).card = 3 := by rw [card_erase_of_mem hiaD]; omega
      obtain ⟨u, w, z, huw, huz, hwz, hu⟩ := card_eq_three.mp hcard
      have huD : u ∈ D.erase ia := by rw [hu]; simp
      have hwD : w ∈ D.erase ia := by rw [hu]; simp
      have hzD : z ∈ D.erase ia := by rw [hu]; simp
      have huS : u ∈ S := hDS' (mem_of_mem_erase huD)
      have hwS : w ∈ S := hDS' (mem_of_mem_erase hwD)
      have hzS : z ∈ S := hDS' (mem_of_mem_erase hzD)
      have hsumD2 : ∑ j ∈ D, v j = v ia + (v u + v w + v z) := by
        rw [← add_sum_erase D v hiaD, hu, sum3 _ u w z huw huz hwz]
      set g := ∑ j ∈ (S.erase iy) \ D, s j * v j with hgdef
      obtain ⟨σ, hσ, hσb⟩ := pick g (v iy) hy0
      refine ⟨D, hDS', hDc, ?_, fun i => if i = iy then σ else s i, ?_, ?_⟩
      · rw [hsumD2]; linarith [hv u huS, hv w hwS, hv z hzS, hv ia hia]
      · intro i; by_cases h : i = iy
        · simp only [if_pos h]; exact hσ
        · simp only [if_neg h]; exact hs i
      · beta_reduce
        rw [hsplit, sum_insert hnotin, if_pos rfl]
        have hrest : ∑ j ∈ (S.erase iy) \ D, (if j = iy then σ else s j) * v j = g := by
          apply sum_congr rfl; intro j hj
          have : j ≠ iy := fun h => hnotin (h ▸ hj)
          simp [this]
        rw [hrest, hsumD2]
        have hyu := hmin u huS
        have hyw := hmin w hwS
        have hyz := hmin z hzS
        have e1 : |σ * v iy + g| = |g + σ * v iy| := by rw [add_comm]
        rw [e1]
        refine hσb.trans (max_le ?_ ?_)
        · rw [hsumD2] at hg
          nlinarith [mul_le_mul_of_nonneg_right hα1 hy0]
        · nlinarith [mul_le_mul_of_nonneg_left hyu hα0, mul_le_mul_of_nonneg_left hyw hα0,
            mul_le_mul_of_nonneg_left hyz hα0]
  · have hia' : ia ∈ (S.erase iy) \ D := by simp [hiaD, hia, hne.symm]
    rw [hsum_w, if_pos hia', hsumD, if_neg hiaD, add_zero] at hg
    rw [if_neg hiaD, add_zero] at hM
    refine ⟨D, hDS', hDc, by linarith, fun i => if i = iy then s ia else s i, ?_, ?_⟩
    · intro i; by_cases h : i = iy
      · simp only [if_pos h]; exact hs ia
      · simp only [if_neg h]; exact hs i
    · beta_reduce
      rw [hsplit, sum_insert hnotin, if_pos rfl]
      have hrest : ∑ j ∈ (S.erase iy) \ D, (if j = iy then s ia else s j) * v j
          = ∑ j ∈ (S.erase iy) \ D, s j * v j := by
        apply sum_congr rfl; intro j hj
        have : j ≠ iy := fun h => hnotin (h ▸ hj)
        simp [this]
      rw [hrest]
      have e1 : s ia * v iy + ∑ j ∈ (S.erase iy) \ D, s j * v j
          = ∑ j ∈ (S.erase iy) \ D, s j * v j + s ia * v iy := by ring
      rw [e1]; exact hg

/-- Pigeonhole on the 512 subset sums of nine goods with values in `[0, M]`: if `9M < 511δ`, two distinct subsets
have sums less than `δ` apart, which gives a nonempty signed set with `|signed sum| ≤ δ`. -/
lemma bucket9 (T : Finset ι) (hT : T.card = 9) (v : ι → ℝ) (M δ : ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i ∧ v i ≤ M) (hδ : 0 < δ) (hMδ : 9 * M < 511 * δ) :
    ∃ Q ⊆ T, Q.Nonempty ∧ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ |∑ i ∈ Q, σ i * v i| ≤ δ := by
  have hsumT : ∑ i ∈ T, v i ≤ 9 * M := by
    have := sum_le_card_nsmul T v M (fun i hi => (hv i hi).2)
    rw [hT, nsmul_eq_mul] at this; push_cast at this; linarith
  have hnn : ∀ A ∈ T.powerset, 0 ≤ ∑ i ∈ A, v i := by
    intro A hA; rw [mem_powerset] at hA; exact sum_nonneg (fun i hi => (hv i (hA hi)).1)
  have hmaps : ∀ A ∈ T.powerset, (fun A : Finset ι => ⌊(∑ i ∈ A, v i) / δ⌋₊) A ∈ range 511 := by
    intro A hA
    have h0 := hnn A hA
    rw [mem_powerset] at hA
    simp only [mem_range]
    have h1 : ∑ i ∈ A, v i ≤ ∑ i ∈ T, v i :=
      sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => (hv i hi).1)
    have h2 : (∑ i ∈ A, v i) / δ < 511 := by rw [div_lt_iff₀ hδ]; linarith
    exact (Nat.floor_lt (div_nonneg h0 hδ.le)).mpr (by exact_mod_cast h2)
  have hcard : (range 511).card < T.powerset.card := by rw [card_range, card_powerset, hT]; norm_num
  obtain ⟨A, hA, B, hB, hAB, hfl⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hA0 := hnn A hA
  have hB0 := hnn B hB
  rw [mem_powerset] at hA hB
  beta_reduce at hfl
  set x := ∑ i ∈ A, v i with hx
  set y := ∑ i ∈ B, v i with hy
  have k1 := Nat.floor_le (div_nonneg hA0 hδ.le)
  have k2 := Nat.lt_floor_add_one (x / δ)
  have k3 := Nat.floor_le (div_nonneg hB0 hδ.le)
  have k4 := Nat.lt_floor_add_one (y / δ)
  rw [hfl] at k1 k2
  have hxy : x - y < δ := by
    have : (x - y) / δ < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this
  have hyx : y - x < δ := by
    have : (y - x) / δ < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this
  refine ⟨(A \ B) ∪ (B \ A), ?_, ?_, fun i => if i ∈ A then 1 else -1, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · exact hA (mem_sdiff.mp h).1
    · exact hB (mem_sdiff.mp h).1
  · by_contra hne
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hne
    exact hAB (Subset.antisymm hne.1 hne.2)
  · intro i; by_cases h : i ∈ A <;> simp [h]
  · have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    rw [sum_union hdisj]
    have e1 : ∑ i ∈ A \ B, (if i ∈ A then (1 : ℝ) else -1) * v i = ∑ i ∈ A \ B, v i := by
      apply sum_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).1]
    have e2 : ∑ i ∈ B \ A, (if i ∈ A then (1 : ℝ) else -1) * v i = -∑ i ∈ B \ A, v i := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).2]
    rw [e1, e2, ← sub_eq_add_neg, sum_sdiff_sub_sum_sdiff, abs_le]
    constructor <;> linarith

/-- Pigeonhole on the 256 subset sums of eight goods whose total is at most `X`: if `X < 255δ`, two distinct subsets
have sums less than `δ` apart, which gives a nonempty signed set with `|signed sum| ≤ δ`. -/
lemma bucket8 (T : Finset ι) (hT : T.card = 8) (v : ι → ℝ) (X δ : ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i) (hsumT : ∑ i ∈ T, v i ≤ X) (hδ : 0 < δ) (hXδ : X < 255 * δ) :
    ∃ Q ⊆ T, Q.Nonempty ∧ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ |∑ i ∈ Q, σ i * v i| ≤ δ := by
  have hnn : ∀ A ∈ T.powerset, 0 ≤ ∑ i ∈ A, v i := by
    intro A hA; rw [mem_powerset] at hA; exact sum_nonneg (fun i hi => hv i (hA hi))
  have hmaps : ∀ A ∈ T.powerset, (fun A : Finset ι => ⌊(∑ i ∈ A, v i) / δ⌋₊) A ∈ range 255 := by
    intro A hA
    have h0 := hnn A hA
    rw [mem_powerset] at hA
    simp only [mem_range]
    have h1 : ∑ i ∈ A, v i ≤ ∑ i ∈ T, v i :=
      sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => hv i hi)
    have h2 : (∑ i ∈ A, v i) / δ < 255 := by rw [div_lt_iff₀ hδ]; linarith
    exact (Nat.floor_lt (div_nonneg h0 hδ.le)).mpr (by exact_mod_cast h2)
  have hcard : (range 255).card < T.powerset.card := by rw [card_range, card_powerset, hT]; norm_num
  obtain ⟨A, hA, B, hB, hAB, hfl⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hA0 := hnn A hA
  have hB0 := hnn B hB
  rw [mem_powerset] at hA hB
  beta_reduce at hfl
  set x := ∑ i ∈ A, v i with hx
  set y := ∑ i ∈ B, v i with hy
  have k1 := Nat.floor_le (div_nonneg hA0 hδ.le)
  have k2 := Nat.lt_floor_add_one (x / δ)
  have k3 := Nat.floor_le (div_nonneg hB0 hδ.le)
  have k4 := Nat.lt_floor_add_one (y / δ)
  rw [hfl] at k1 k2
  have hxy : x - y < δ := by
    have : (x - y) / δ < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this
  have hyx : y - x < δ := by
    have : (y - x) / δ < 1 := by rw [sub_div]; linarith
    rwa [div_lt_one hδ] at this
  refine ⟨(A \ B) ∪ (B \ A), ?_, ?_, fun i => if i ∈ A then 1 else -1, ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h | h
    · exact hA (mem_sdiff.mp h).1
    · exact hB (mem_sdiff.mp h).1
  · by_contra hne
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hne
    exact hAB (Subset.antisymm hne.1 hne.2)
  · intro i; by_cases h : i ∈ A <;> simp [h]
  · have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    rw [sum_union hdisj]
    have e1 : ∑ i ∈ A \ B, (if i ∈ A then (1 : ℝ) else -1) * v i = ∑ i ∈ A \ B, v i := by
      apply sum_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).1]
    have e2 : ∑ i ∈ B \ A, (if i ∈ A then (1 : ℝ) else -1) * v i = -∑ i ∈ B \ A, v i := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).2]
    rw [e1, e2, ← sub_eq_add_neg, sum_sdiff_sub_sum_sdiff, abs_le]
    constructor <;> linarith

/-- Set aside two goods whose values differ by at most `α · 1/2 · M`. -/
lemma drop_pair (α M : ℝ) (hα : 0 ≤ α) (S : Finset ι) (v : ι → ℝ) (x y : ι) (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (h1 : v y ≤ v x) (h2 : v x - v y ≤ α * (1 / 2 * M)) (hG : Good4 α (S \ {x, y}) v M) :
    Good4 α S v M := by
  refine drop4 α M hα S {x, y} v (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (fun i => if i = x then 1 else -1) (fun i => by split_ifs <;> simp) ?_ hG
  rw [sum_pair hxy, if_pos rfl, if_neg hxy.symm, abs_le]
  constructor <;> linarith

lemma sum7 (f : ι → ℝ) (x1 x2 x3 x4 x5 x6 x7 : ι) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7) (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) :
    ∑ x ∈ ({x1, x2, x3, x4, x5, x6, x7} : Finset ι), f x = f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 := by
  rw [sum_insert (by simp [h12, h13, h14, h15, h16, h17]), sum_insert (by simp [h23, h24, h25, h26, h27]), sum_insert (by simp [h34, h35, h36, h37]), sum_insert (by simp [h45, h46, h47]), sum_insert (by simp [h56, h57]), sum_pair h67]; ring

lemma sum8 (f : ι → ℝ) (x1 x2 x3 x4 x5 x6 x7 x8 : ι) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h18 : x1 ≠ x8) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h28 : x2 ≠ x8) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h38 : x3 ≠ x8) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7) (h48 : x4 ≠ x8) (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h58 : x5 ≠ x8) (h67 : x6 ≠ x7) (h68 : x6 ≠ x8) (h78 : x7 ≠ x8) :
    ∑ x ∈ ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset ι), f x = f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 := by
  rw [sum_insert (by simp [h12, h13, h14, h15, h16, h17, h18]), sum_insert (by simp [h23, h24, h25, h26, h27, h28]), sum_insert (by simp [h34, h35, h36, h37, h38]), sum_insert (by simp [h45, h46, h47, h48]), sum_insert (by simp [h56, h57, h58]), sum_insert (by simp [h67, h68]), sum_pair h78]; ring

lemma sum9 (f : ι → ℝ) (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ι) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h18 : x1 ≠ x8) (h19 : x1 ≠ x9) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h28 : x2 ≠ x8) (h29 : x2 ≠ x9) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h38 : x3 ≠ x8) (h39 : x3 ≠ x9) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7) (h48 : x4 ≠ x8) (h49 : x4 ≠ x9) (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h58 : x5 ≠ x8) (h59 : x5 ≠ x9) (h67 : x6 ≠ x7) (h68 : x6 ≠ x8) (h69 : x6 ≠ x9) (h78 : x7 ≠ x8) (h79 : x7 ≠ x9) (h89 : x8 ≠ x9) :
    ∑ x ∈ ({x1, x2, x3, x4, x5, x6, x7, x8, x9} : Finset ι), f x = f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 + f x9 := by
  rw [sum_insert (by simp [h12, h13, h14, h15, h16, h17, h18, h19]), sum_insert (by simp [h23, h24, h25, h26, h27, h28, h29]), sum_insert (by simp [h34, h35, h36, h37, h38, h39]), sum_insert (by simp [h45, h46, h47, h48, h49]), sum_insert (by simp [h56, h57, h58, h59]), sum_insert (by simp [h67, h68, h69]), sum_insert (by simp [h78, h79]), sum_pair h89]; ring

lemma h0594 (α : ℝ) (hα0 : 0 < α) (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) : 297 / 5000 ≤ α := by
  by_contra h; push_neg at h
  have k : 0 < (297 / 5000 - α) * (3 * (α ^ 2 + α * (297 / 5000) + (297 / 5000) ^ 2) - 3 * (α + 297 / 5000) + 17) := by
    apply mul_pos
    · linarith
    · nlinarith
  nlinarith [k]
/-- The tight case of five goods: failing `D = {c}`, `{a,e}`, `{a,b}`, `{b,e}`, `{a,b,e}` (with the signs below) forces
`3α^3 - 3α^2 + 17α - 1 < 0`. With `s = (1+α)(3+α^2)`, the multipliers `(1+α)(1+3α^2)`, `1 - 3α - 5α^2 - α^3`,
`(1+α)(1+4α-α^2)`, `s(1-3α)/2`, `s(1+3α)/2` combine the five failures into `-(1+α)^2 · p₄(α) · a / 2 > 0`. -/
lemma quintic_contra (α a b c d e : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 7)
    (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) (ha : 0 ≤ a)
    (f1 : α * c < b + d - a - e) (f3 : α * (a + e) < c + d - b) (f4 : α * (a + b) < d + e - c)
    (f5 : α * (b + e) < a - c - d) (f6 : α * (a + b + e) < c - d) : False := by
  have q2 : α ^ 2 ≤ 1 / 49 := by nlinarith
  have q3 : α ^ 3 ≤ 1 / 343 := by nlinarith [mul_le_mul_of_nonneg_left q2 hα0.le]
  have l1 : 0 < (1 + α) * (1 + 3 * α ^ 2) := by positivity
  have l3 : 0 < 1 - 3 * α - 5 * α ^ 2 - α ^ 3 := by linarith
  have l4 : 0 < (1 + α) * (1 + 4 * α - α ^ 2) := by
    apply mul_pos <;> linarith
  have l5 : 0 < (1 + α) * (3 + α ^ 2) * (1 - 3 * α) / 2 := by
    apply div_pos _ two_pos; apply mul_pos (by positivity); linarith
  have l6 : 0 < (1 + α) * (3 + α ^ 2) * (1 + 3 * α) / 2 := by positivity
  have k := mul_nonneg (mul_nonneg hc (sq_nonneg (1 + α))) ha
  nlinarith [mul_pos l1 (sub_pos.mpr f1), mul_pos l3 (sub_pos.mpr f3), mul_pos l4 (sub_pos.mpr f4),
    mul_pos l5 (sub_pos.mpr f5), mul_pos l6 (sub_pos.mpr f6)]

/-- The second tight case of five goods: failing `D = {a,b,c}`, `{a,d}`, `{a,c}`, `{a,b}`, `{c}` (with the signs below)
is impossible once `α^3 + α^2 + 7α - 1 < 0 ≤ 3α^3 - 3α^2 + 17α - 1`: the multipliers `2(1-α)^2(1+α^2)`,
`2(1+4α-α^2)(1-α)`, `2(1-α^4) + (1-α)^2(1+4α-α^2)`, `2(1-α^4)`, `-(α^3+α^2+7α-1)(1-α)` combine the five failures
into `-(1-α^2) · p₄(α) · a > 0`. -/
lemma quintic_contra2 (α a b c d e : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 7)
    (h3 : α ^ 3 + α ^ 2 + 7 * α - 1 < 0) (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) (ha : 0 ≤ a)
    (f1 : α * (a + b + c) < d - e) (f2 : α * (a + d) < c + e - b) (f3 : α * (a + c) < b - d - e)
    (f4 : α * (a + b) < d + e - c) (f5 : α * c < a - b - d + e) : False := by
  have q2 : α ^ 2 ≤ 1 / 49 := by nlinarith
  have q4 : α ^ 4 ≤ 1 / 2401 := by
    have h := mul_le_mul q2 q2 (sq_nonneg α) (by norm_num)
    nlinarith [h]
  have h1a : 0 < 1 - α := by linarith
  have l1 : 0 < 2 * (1 - α) ^ 2 * (1 + α ^ 2) := mul_pos (mul_pos two_pos (pow_pos h1a 2)) (by positivity)
  have l2 : 0 < 2 * (1 + 4 * α - α ^ 2) * (1 - α) := mul_pos (mul_pos two_pos (by linarith)) h1a
  have l4 : 0 < 2 * (1 - α ^ 4) := by linarith
  have l3 : 0 < 2 * (1 - α ^ 4) + (1 - α) ^ 2 * (1 + 4 * α - α ^ 2) :=
    add_pos_of_pos_of_nonneg l4 (mul_nonneg (sq_nonneg _) (by linarith))
  have l5 : 0 < -(α ^ 3 + α ^ 2 + 7 * α - 1) * (1 - α) := mul_pos (by linarith) h1a
  have k := mul_nonneg (mul_nonneg hc (show (0 : ℝ) ≤ 1 - α ^ 2 by linarith)) ha
  nlinarith [mul_pos l1 (sub_pos.mpr f1), mul_pos l2 (sub_pos.mpr f2), mul_pos l3 (sub_pos.mpr f3),
    mul_pos l4 (sub_pos.mpr f4), mul_pos l5 (sub_pos.mpr f5)]

set_option maxHeartbeats 16000000 in
lemma base5k (α : ℝ) (hα0 : 297 / 5000 ≤ α) (hα1 : α ≤ 1 / 7) (hp3 : α ^ 3 + α ^ 2 + 7 * α - 1 < 0)
    (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) (v : ι → ℝ) (a b c d e : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h0 : 0 ≤ v e) (hR : α * v a < (1 - 3 * α) * v e) :
    Good4 α {a, b, c, d, e} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  by_cases o1 : |v b - v c - v d + v e| ≤ α * v a
  · refine good4_of α (v a) _ {a} v (fun x => if x = b ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (by simp) (by rw [sum_singleton]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_singleton, sum_singleton]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v d + v e| := by congr 1; ring
      _ ≤ _ := o1
  by_cases o2 : 1 / 2 * v a ≤ v c ∧ |v a - v b - v d + v e| ≤ α * v c
  · refine good4_of α (v a) _ {c} v (fun x => if x = a ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (by simp) (by rw [sum_singleton]; exact o2.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_singleton, sum_singleton]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v b - v d + v e| := by congr 1; ring
      _ ≤ _ := o2.2
  by_cases o3 : |v c - v d - v e| ≤ α * (v a + v b)
  · refine good4_of α (v a) _ {a, b} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hab]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hab, sum_pair hab]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e| := by congr 1; ring
      _ ≤ _ := o3
  by_cases o4 : |v b - v d - v e| ≤ α * (v a + v c)
  · refine good4_of α (v a) _ {a, c} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hac]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hac, sum_pair hac]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e| := by congr 1; ring
      _ ≤ _ := o4
  by_cases o5 : |v b - v c - v e| ≤ α * (v a + v d)
  · refine good4_of α (v a) _ {a, d} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair had]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair had, sum_pair had]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v e| := by congr 1; ring
      _ ≤ _ := o5
  by_cases o6 : |v b - v c - v d| ≤ α * (v a + v e)
  · refine good4_of α (v a) _ {a, e} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hae]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hae, sum_pair hae]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v d| := by congr 1; ring
      _ ≤ _ := o6
  by_cases o7 : 1 / 2 * v a ≤ v b + v c ∧ |v a - v d - v e| ≤ α * (v b + v c)
  · refine good4_of α (v a) _ {b, c} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hbc]; exact o7.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hbc, sum_pair hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v d - v e| := by congr 1; ring
      _ ≤ _ := o7.2
  by_cases o8 : 1 / 2 * v a ≤ v b + v d ∧ |v a - v c - v e| ≤ α * (v b + v d)
  · refine good4_of α (v a) _ {b, d} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hbd]; exact o8.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hbd, sum_pair hbd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v c - v e| := by congr 1; ring
      _ ≤ _ := o8.2
  by_cases o9 : 1 / 2 * v a ≤ v b + v e ∧ |v a - v c - v d| ≤ α * (v b + v e)
  · refine good4_of α (v a) _ {b, e} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hbe]; exact o9.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hbe, sum_pair hbe]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v c - v d| := by congr 1; ring
      _ ≤ _ := o9.2
  by_cases o10 : 1 / 2 * v a ≤ v c + v d ∧ |v a - v b - v e| ≤ α * (v c + v d)
  · refine good4_of α (v a) _ {c, d} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hcd]; exact o10.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hcd, sum_pair hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v b - v e| := by congr 1; ring
      _ ≤ _ := o10.2
  by_cases o11 : 1 / 2 * v a ≤ v c + v e ∧ |v a - v b - v d| ≤ α * (v c + v e)
  · refine good4_of α (v a) _ {c, e} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hce]; exact o11.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_pair hce, sum_pair hce]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v b - v d| := by congr 1; ring
      _ ≤ _ := o11.2
  by_cases o12 : v d - v e ≤ α * (v a + v b + v c)
  · refine good4_of α (v a) _ {a, b, c} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b c hab hac hbc]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o12, h1, h2, h3, h4, h0]
  by_cases o13 : v c - v d ≤ α * (v a + v b + v e)
  · refine good4_of α (v a) _ {a, b, e} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b e hab hae hbe]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a b e hab hae hbe, sum3 _ a b e hab hae hbe]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o13, h1, h2, h3, h4, h0]
  by_cases o14 : v b - v c ≤ α * (v a + v d + v e)
  · refine good4_of α (v a) _ {a, d, e} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a d e had hae hde]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a d e had hae hde, sum3 _ a d e had hae hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o14, h1, h2, h3, h4, h0]
  by_cases o15 : 1 / 2 * v a ≤ v c + v d + v e ∧ v a - v b ≤ α * (v c + v d + v e)
  · refine good4_of α (v a) _ {c, d, e} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ c d e hcd hce hde]; exact o15.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ c d e hcd hce hde, sum3 _ c d e hcd hce hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o15.2, h1, h2, h3, h4, h0]
  by_cases o16 : v e ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o16, h1, h2, h3, h4, h0]
  push_neg at o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 297 / 5000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have wR : 297 / 5000 * v a < (1 - 3 * (297 / 5000)) * v e := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  have w1 := lt_abs.mp o1
  have w2 := (lt_or_ge (v c) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o2 h))
  have w3 := lt_abs.mp o3
  have w4 := lt_abs.mp o4
  have w5 := lt_abs.mp o5
  have w6 := lt_abs.mp o6
  have w7 := (lt_or_ge (v b + v c) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o7 h))
  have w8 := (lt_or_ge (v b + v d) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o8 h))
  have w9 := (lt_or_ge (v b + v e) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o9 h))
  have w10 := (lt_or_ge (v c + v d) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o10 h))
  have w11 := (lt_or_ge (v c + v e) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o11 h))
  have w12 := hw _ _ (by linarith only [hna, hnb, hnc]) o12
  have w13 := hw _ _ (by linarith only [hna, hnb, h0]) o13
  have w14 := hw _ _ (by linarith only [hna, hnd, h0]) o14
  have w15 := (lt_or_ge (v c + v d + v e) (1 / 2 * v a)).imp_right o15
  have w16 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o16
  rcases w15 with w15 | w15
  · linarith only [w13, w12, w14, w15, w16, wR, h0, h1, h2, h3, h4]
  · rcases w5 with w5 | w5
    · rcases w3 with w3 | w3
      · rcases w9 with w9 | w9 | w9
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, w9, wR, h0, h1, h2, h3, h4]
        · rcases w2 with w2 | w2 | w2
          · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, w2, wR, h0, h1, h2, h3, h4]
          · rcases w10 with w10 | w10 | w10
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, w10, wR, h0, h1, h2, h3, h4]
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, hw _ _ (by linarith only [hnc, hnd]) w10, wR, h0, h1, h2, h3, h4]
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, hw _ _ (by linarith only [hnc, hnd]) w10, wR, h0, h1, h2, h3, h4]
          · rcases w6 with w6 | w6
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, hw _ _ (by linarith only [hna, h0]) w6, wR, h0, h1, h2, h3, h4]
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, hw _ _ (by linarith only [hna, h0]) w6, wR, h0, h1, h2, h3, h4]
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, wR, h0, h1, h2, h3, h4]
      · rcases w9 with w9 | w9 | w9
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, w9, wR, h0, h1, h2, h3, h4]
        · rcases w6 with w6 | w6
          · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hna, h0]) w6, wR, h0, h1, h2, h3, h4]
          · rcases w2 with w2 | w2 | w2
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hna, h0]) w6, w2, wR, h0, h1, h2, h3, h4]
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hna, h0]) w6, hw _ _ (by linarith only [hnc]) w2, wR, h0, h1, h2, h3, h4]
            · exact (quintic_contra α (v a) (v b) (v c) (v d) (v e) (by linarith) hα1 hc hna (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith)).elim
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w16, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnb, h0]) w9, wR, h0, h1, h2, h3, h4]
    · rcases w8 with w8 | w8 | w8
      · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, w8, wR, h0, h1, h2, h3, h4]
      · rcases w4 with w4 | w4
        · rcases w3 with w3 | w3
          · rcases w10 with w10 | w10 | w10
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, w10, wR, h0, h1, h2, h3, h4]
            · rcases w9 with w9 | w9 | w9
              · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, w9, wR, h0, h1, h2, h3, h4]
              · rcases w11 with w11 | w11 | w11
                · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, w11, wR, h0, h1, h2, h3, h4]
                · rcases w1 with w1 | w1
                  · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc, h0]) w11, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
                  · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc, h0]) w11, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
                · rcases w1 with w1 | w1
                  · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc, h0]) w11, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
                  · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc, h0]) w11, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
              · rcases w2 with w2 | w2 | w2
                · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, w2, wR, h0, h1, h2, h3, h4]
                · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, wR, h0, h1, h2, h3, h4]
                · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hnb, h0]) w9, hw _ _ (by linarith only [hnc]) w2, wR, h0, h1, h2, h3, h4]
            · rcases w1 with w1 | w1
              · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
              · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc, hnd]) w10, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
          · rcases w2 with w2 | w2 | w2
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, w2, wR, h0, h1, h2, h3, h4]
            · exact (quintic_contra2 α (v a) (v b) (v c) (v d) (v e) (by linarith) hα1 hp3 hc hna (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith)).elim
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, hw _ _ (by linarith only [hnc]) w2, wR, h0, h1, h2, h3, h4]
        · rcases w1 with w1 | w1
          · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
          · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna]) w1, wR, h0, h1, h2, h3, h4]
      · rcases w7 with w7 | w7 | w7
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, w7, wR, h0, h1, h2, h3, h4]
        · rcases w4 with w4 | w4
          · rcases w3 with w3 | w3
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hnb, hnc]) w7, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, wR, h0, h1, h2, h3, h4]
            · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hnb, hnc]) w7, hw _ _ (by linarith only [hna, hnc]) w4, hw _ _ (by linarith only [hna, hnb]) w3, wR, h0, h1, h2, h3, h4]
          · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hnb, hnc]) w7, hw _ _ (by linarith only [hna, hnc]) w4, wR, h0, h1, h2, h3, h4]
        · linarith only [w13, w12, w14, hw _ _ (by linarith only [hnc, hnd, h0]) w15, hw _ _ (by linarith only [hna, hnd]) w5, hw _ _ (by linarith only [hnb, hnd]) w8, hw _ _ (by linarith only [hnb, hnc]) w7, wR, h0, h1, h2, h3, h4]

set_option maxHeartbeats 16000000 in
lemma base6k (α : ℝ) (hα0 : 297 / 5000 ≤ α) (v : ι → ℝ) (a b c d e f : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h5 : v f ≤ v e) (h0 : 0 ≤ v f) (hR : α * v a < (1 - 3 * α) * v f) :
    Good4 α {a, b, c, d, e, f} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  have hne : 0 ≤ v e := by linarith
  by_cases o1 : |v c - v d - v e - v f| ≤ α * (v a + v b)
  · refine good4_of α (v a) _ {a, b} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hab]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair hab, sum_pair hab]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e - v f| := by congr 1; ring
      _ ≤ _ := o1
  by_cases o2 : |v c - v d - v e + v f| ≤ α * (v a + v b)
  · refine good4_of α (v a) _ {a, b} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hab]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair hab, sum_pair hab]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o2
  by_cases o3 : |v b - v d - v e - v f| ≤ α * (v a + v c)
  · refine good4_of α (v a) _ {a, c} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hac]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair hac, sum_pair hac]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e - v f| := by congr 1; ring
      _ ≤ _ := o3
  by_cases o4 : |v c - v d - v e| ≤ α * (v a + v b + v f)
  · refine good4_of α (v a) _ {a, b, f} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b f hab haf hbf]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a b f hab haf hbf, sum3 _ a b f hab haf hbf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e| := by congr 1; ring
      _ ≤ _ := o4
  by_cases o5 : |v b - v d - v e| ≤ α * (v a + v c + v f)
  · refine good4_of α (v a) _ {a, c, f} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a c f hac haf hcf]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a c f hac haf hcf, sum3 _ a c f hac haf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e| := by congr 1; ring
      _ ≤ _ := o5
  by_cases o6 : |v b - v c - v f| ≤ α * (v a + v d + v e)
  · refine good4_of α (v a) _ {a, d, e} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a d e had hae hde]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a d e had hae hde, sum3 _ a d e had hae hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v f| := by congr 1; ring
      _ ≤ _ := o6
  by_cases o7 : 1 / 2 * v a ≤ v b + v c + v f ∧ |v a - v d - v e| ≤ α * (v b + v c + v f)
  · refine good4_of α (v a) _ {b, c, f} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ b c f hbc hbf hcf]; exact o7.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ b c f hbc hbf hcf, sum3 _ b c f hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v d - v e| := by congr 1; ring
      _ ≤ _ := o7.2
  by_cases o8 : v e - v f ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o8, h1, h2, h3, h4, h5, h0]
  by_cases o9 : v d - v e ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o9, h1, h2, h3, h4, h5, h0]
  by_cases o10 : v c - v d ≤ α * (v a + v b + v e + v f)
  · refine good4_of α (v a) _ {a, b, e, f} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e f hab hae haf hbe hbf hef]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum4 _ a b e f hab hae haf hbe hbf hef, sum4 _ a b e f hab hae haf hbe hbf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o10, h1, h2, h3, h4, h5, h0]
  by_cases o11 : v b - v c ≤ α * (v a + v d + v e + v f)
  · refine good4_of α (v a) _ {a, d, e, f} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a d e f had hae haf hde hdf hef]; linarith only [hna, hnb, hnc, hnd, hne, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum4 _ a d e f had hae haf hde hdf hef, sum4 _ a d e f had hae haf hde hdf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o11, h1, h2, h3, h4, h5, h0]
  by_cases o12 : 1 / 2 * v a ≤ v c + v d + v e + v f ∧ v a - v b ≤ α * (v c + v d + v e + v f)
  · refine good4_of α (v a) _ {c, d, e, f} v (fun x => if x = a then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ c d e f hcd hce hcf hde hdf hef]; exact o12.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum4 _ c d e f hcd hce hcf hde hdf hef, sum4 _ c d e f hcd hce hcf hde hdf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o12.2, h1, h2, h3, h4, h5, h0]
  push_neg at o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 297 / 5000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have wR : 297 / 5000 * v a < (1 - 3 * (297 / 5000)) * v f := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  have w1 := lt_abs.mp o1
  have w2 := lt_abs.mp o2
  have w3 := lt_abs.mp o3
  have w4 := lt_abs.mp o4
  have w5 := lt_abs.mp o5
  have w6 := lt_abs.mp o6
  have w7 := (lt_or_ge (v b + v c + v f) (1 / 2 * v a)).imp_right (fun h => lt_abs.mp (o7 h))
  have w8 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o8
  have w9 := hw _ _ (by linarith only [hna, hnb, hnc, h0]) o9
  have w10 := hw _ _ (by linarith only [hna, hnb, hne, h0]) o10
  have w11 := hw _ _ (by linarith only [hna, hnd, hne, h0]) o11
  have w12 := (lt_or_ge (v c + v d + v e + v f) (1 / 2 * v a)).imp_right o12
  rcases w12 with w12 | w12
  · linarith only [w8, w9, w10, w11, w12, wR, h0, h1, h2, h3, h4, h5]
  · rcases w5 with w5 | w5
    · rcases w3 with w3 | w3
      · rcases w2 with w2 | w2
        · rcases w4 with w4 | w4
          · rcases w1 with w1 | w1
            · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hna, hnc]) w3, hw _ _ (by linarith only [hna, hnb]) w2, hw _ _ (by linarith only [hna, hnb, h0]) w4, hw _ _ (by linarith only [hna, hnb]) w1, wR, h0, h1, h2, h3, h4, h5]
            · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hna, hnc]) w3, hw _ _ (by linarith only [hna, hnb]) w2, hw _ _ (by linarith only [hna, hnb, h0]) w4, hw _ _ (by linarith only [hna, hnb]) w1, wR, h0, h1, h2, h3, h4, h5]
          · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hna, hnc]) w3, hw _ _ (by linarith only [hna, hnb]) w2, hw _ _ (by linarith only [hna, hnb, h0]) w4, wR, h0, h1, h2, h3, h4, h5]
        · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hna, hnc]) w3, hw _ _ (by linarith only [hna, hnb]) w2, wR, h0, h1, h2, h3, h4, h5]
      · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hna, hnc]) w3, wR, h0, h1, h2, h3, h4, h5]
    · rcases w7 with w7 | w7 | w7
      · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, w7, wR, h0, h1, h2, h3, h4, h5]
      · rcases w6 with w6 | w6
        · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hnb, hnc, h0]) w7, hw _ _ (by linarith only [hna, hnd, hne]) w6, wR, h0, h1, h2, h3, h4, h5]
        · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hnb, hnc, h0]) w7, hw _ _ (by linarith only [hna, hnd, hne]) w6, wR, h0, h1, h2, h3, h4, h5]
      · linarith only [w8, w9, w10, w11, hw _ _ (by linarith only [hnc, hnd, hne, h0]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w5, hw _ _ (by linarith only [hnb, hnc, h0]) w7, wR, h0, h1, h2, h3, h4, h5]

set_option maxHeartbeats 16000000 in
lemma base7k (α : ℝ) (hα0 : 297 / 5000 ≤ α) (v : ι → ℝ) (a b c d e f g : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h5 : v f ≤ v e) (h6 : v g ≤ v f) (h0 : 0 ≤ v g) (hR : α * v a < (1 - 3 * α) * v g) :
    Good4 α {a, b, c, d, e, f, g} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  have hne : 0 ≤ v e := by linarith
  have hnf : 0 ≤ v f := by linarith
  by_cases o1 : |v d - v e - v f - v g| ≤ α * (v a + v b + v c)
  · refine good4_of α (v a) _ {a, b, c} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b c hab hac hbc]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f - v g| := by congr 1; ring
      _ ≤ _ := o1
  by_cases o2 : v d - v e + v f - v g ≤ α * (v a + v b + v c)
  · refine good4_of α (v a) _ {a, b, c} v (fun x => if x = d ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b c hab hac hbc]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o2, h1, h2, h3, h4, h5, h6, h0]
  by_cases o3 : |v d - v e - v f + v g| ≤ α * (v a + v b + v c)
  · refine good4_of α (v a) _ {a, b, c} v (fun x => if x = d ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b c hab hac hbc]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f + v g| := by congr 1; ring
      _ ≤ _ := o3
  by_cases o4 : |v c - v e - v f + v g| ≤ α * (v a + v b + v d)
  · refine good4_of α (v a) _ {a, b, d} v (fun x => if x = c ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b d hab had hbd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b d hab had hbd, sum3 _ a b d hab had hbd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v e - v f + v g| := by congr 1; ring
      _ ≤ _ := o4
  by_cases o5 : |v c - v d - v f - v g| ≤ α * (v a + v b + v e)
  · refine good4_of α (v a) _ {a, b, e} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b e hab hae hbe]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b e hab hae hbe, sum3 _ a b e hab hae hbe]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v f - v g| := by congr 1; ring
      _ ≤ _ := o5
  by_cases o6 : v c - v d + v f - v g ≤ α * (v a + v b + v e)
  · refine good4_of α (v a) _ {a, b, e} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b e hab hae hbe]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b e hab hae hbe, sum3 _ a b e hab hae hbe]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o6, h1, h2, h3, h4, h5, h6, h0]
  by_cases o7 : |v c - v d - v e - v g| ≤ α * (v a + v b + v f)
  · refine good4_of α (v a) _ {a, b, f} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b f hab haf hbf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b f hab haf hbf, sum3 _ a b f hab haf hbf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e - v g| := by congr 1; ring
      _ ≤ _ := o7
  by_cases o8 : |v c - v d - v e + v g| ≤ α * (v a + v b + v f)
  · refine good4_of α (v a) _ {a, b, f} v (fun x => if x = c ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b f hab haf hbf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b f hab haf hbf, sum3 _ a b f hab haf hbf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e + v g| := by congr 1; ring
      _ ≤ _ := o8
  by_cases o9 : v c + v d - v e - v f ≤ α * (v a + v b + v g)
  · refine good4_of α (v a) _ {a, b, g} v (fun x => if x = c ∨ x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b g hab hag hbg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b g hab hag hbg, sum3 _ a b g hab hag hbg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o9, h1, h2, h3, h4, h5, h6, h0]
  by_cases o10 : v c - v d + v e - v f ≤ α * (v a + v b + v g)
  · refine good4_of α (v a) _ {a, b, g} v (fun x => if x = c ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b g hab hag hbg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b g hab hag hbg, sum3 _ a b g hab hag hbg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o10, h1, h2, h3, h4, h5, h6, h0]
  by_cases o11 : |v c - v d - v e + v f| ≤ α * (v a + v b + v g)
  · refine good4_of α (v a) _ {a, b, g} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a b g hab hag hbg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a b g hab hag hbg, sum3 _ a b g hab hag hbg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o11
  by_cases o12 : |v b - v e - v f + v g| ≤ α * (v a + v c + v d)
  · refine good4_of α (v a) _ {a, c, d} v (fun x => if x = b ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a c d hac had hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a c d hac had hcd, sum3 _ a c d hac had hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v e - v f + v g| := by congr 1; ring
      _ ≤ _ := o12
  by_cases o13 : |v b - v d - v e + v f| ≤ α * (v a + v c + v g)
  · refine good4_of α (v a) _ {a, c, g} v (fun x => if x = b ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a c g hac hag hcg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a c g hac hag hcg, sum3 _ a c g hac hag hcg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o13
  by_cases o14 : v b - v c + v f - v g ≤ α * (v a + v d + v e)
  · refine good4_of α (v a) _ {a, d, e} v (fun x => if x = b ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a d e had hae hde]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a d e had hae hde, sum3 _ a d e had hae hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o14, h1, h2, h3, h4, h5, h6, h0]
  by_cases o15 : v b - v c + v e - v f ≤ α * (v a + v d + v g)
  · refine good4_of α (v a) _ {a, d, g} v (fun x => if x = b ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a d g had hag hdg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a d g had hag hdg, sum3 _ a d g had hag hdg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o15, h1, h2, h3, h4, h5, h6, h0]
  by_cases o16 : v b + v c - v d - v g ≤ α * (v a + v e + v f)
  · refine good4_of α (v a) _ {a, e, f} v (fun x => if x = b ∨ x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a e f hae haf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a e f hae haf hef, sum3 _ a e f hae haf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o16, h1, h2, h3, h4, h5, h6, h0]
  by_cases o17 : v b + v c - v d - v e ≤ α * (v a + v f + v g)
  · refine good4_of α (v a) _ {a, f, g} v (fun x => if x = b ∨ x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a f g haf hag hfg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a f g haf hag hfg, sum3 _ a f g haf hag hfg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o17, h1, h2, h3, h4, h5, h6, h0]
  by_cases o18 : v b - v c + v d - v e ≤ α * (v a + v f + v g)
  · refine good4_of α (v a) _ {a, f, g} v (fun x => if x = b ∨ x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      (card_le_three.trans (by norm_num)) (by rw [sum3 _ a f g haf hag hfg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum3 _ a f g haf hag hfg, sum3 _ a f g haf hag hfg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o18, h1, h2, h3, h4, h5, h6, h0]
  by_cases o19 : |v e - v f - v g| ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v e - v f - v g| := by congr 1; ring
      _ ≤ _ := o19
  by_cases o20 : v e + v f - v g ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o20, h1, h2, h3, h4, h5, h6, h0]
  by_cases o21 : v e - v f + v g ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o21, h1, h2, h3, h4, h5, h6, h0]
  by_cases o22 : |v d - v f - v g| ≤ α * (v a + v b + v c + v e)
  · refine good4_of α (v a) _ {a, b, c, e} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c e hab hac hae hbc hbe hce]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c e hab hac hae hbc hbe hce, sum4 _ a b c e hab hac hae hbc hbe hce]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v f - v g| := by congr 1; ring
      _ ≤ _ := o22
  by_cases o23 : |v d - v e - v g| ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v g| := by congr 1; ring
      _ ≤ _ := o23
  by_cases o24 : v d - v e + v g ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o24, h1, h2, h3, h4, h5, h6, h0]
  by_cases o25 : |v d - v e - v f| ≤ α * (v a + v b + v c + v g)
  · refine good4_of α (v a) _ {a, b, c, g} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c g hab hac hag hbc hbg hcg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b c g hab hac hag hbc hbg hcg, sum4 _ a b c g hab hac hag hbc hbg hcg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f| := by congr 1; ring
      _ ≤ _ := o25
  by_cases o26 : |v c - v f - v g| ≤ α * (v a + v b + v d + v e)
  · refine good4_of α (v a) _ {a, b, d, e} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b d e hab had hae hbd hbe hde]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b d e hab had hae hbd hbe hde, sum4 _ a b d e hab had hae hbd hbe hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v f - v g| := by congr 1; ring
      _ ≤ _ := o26
  by_cases o27 : |v c - v e - v g| ≤ α * (v a + v b + v d + v f)
  · refine good4_of α (v a) _ {a, b, d, f} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b d f hab had haf hbd hbf hdf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b d f hab had haf hbd hbf hdf, sum4 _ a b d f hab had haf hbd hbf hdf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v e - v g| := by congr 1; ring
      _ ≤ _ := o27
  by_cases o28 : |v c - v d - v g| ≤ α * (v a + v b + v e + v f)
  · refine good4_of α (v a) _ {a, b, e, f} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e f hab hae haf hbe hbf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b e f hab hae haf hbe hbf hef, sum4 _ a b e f hab hae haf hbe hbf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v g| := by congr 1; ring
      _ ≤ _ := o28
  by_cases o29 : v c - v d + v g ≤ α * (v a + v b + v e + v f)
  · refine good4_of α (v a) _ {a, b, e, f} v (fun x => if x = c ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e f hab hae haf hbe hbf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b e f hab hae haf hbe hbf hef, sum4 _ a b e f hab hae haf hbe hbf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o29, h1, h2, h3, h4, h5, h6, h0]
  by_cases o30 : |v c - v d - v f| ≤ α * (v a + v b + v e + v g)
  · refine good4_of α (v a) _ {a, b, e, g} v (fun x => if x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e g hab hae hag hbe hbg heg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a b e g hab hae hag hbe hbg heg, sum4 _ a b e g hab hae hag hbe hbg heg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v f| := by congr 1; ring
      _ ≤ _ := o30
  by_cases o31 : |v b - v f - v g| ≤ α * (v a + v c + v d + v e)
  · refine good4_of α (v a) _ {a, c, d, e} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c d e hac had hae hcd hce hde]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a c d e hac had hae hcd hce hde, sum4 _ a c d e hac had hae hcd hce hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v f - v g| := by congr 1; ring
      _ ≤ _ := o31
  by_cases o32 : |v b - v e - v g| ≤ α * (v a + v c + v d + v f)
  · refine good4_of α (v a) _ {a, c, d, f} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c d f hac had haf hcd hcf hdf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a c d f hac had haf hcd hcf hdf, sum4 _ a c d f hac had haf hcd hcf hdf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v e - v g| := by congr 1; ring
      _ ≤ _ := o32
  by_cases o33 : |v b - v d - v g| ≤ α * (v a + v c + v e + v f)
  · refine good4_of α (v a) _ {a, c, e, f} v (fun x => if x = b then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c e f hac hae haf hce hcf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum7 _ a b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg, sum4 _ a c e f hac hae haf hce hcf hef, sum4 _ a c e f hac hae haf hce hcf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hef, hef.symm, heg, heg.symm, hfg, hfg.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v g| := by congr 1; ring
      _ ≤ _ := o33
  push_neg at o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27 o28 o29 o30 o31 o32 o33
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 297 / 5000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have wR : 297 / 5000 * v a < (1 - 3 * (297 / 5000)) * v g := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  have w1 := lt_abs.mp o1
  have w2 := hw _ _ (by linarith only [hna, hnb, hnc]) o2
  have w3 := lt_abs.mp o3
  have w4 := lt_abs.mp o4
  have w5 := lt_abs.mp o5
  have w6 := hw _ _ (by linarith only [hna, hnb, hne]) o6
  have w7 := lt_abs.mp o7
  have w8 := lt_abs.mp o8
  have w9 := hw _ _ (by linarith only [hna, hnb, h0]) o9
  have w10 := hw _ _ (by linarith only [hna, hnb, h0]) o10
  have w11 := lt_abs.mp o11
  have w12 := lt_abs.mp o12
  have w13 := lt_abs.mp o13
  have w14 := hw _ _ (by linarith only [hna, hnd, hne]) o14
  have w15 := hw _ _ (by linarith only [hna, hnd, h0]) o15
  have w16 := hw _ _ (by linarith only [hna, hne, hnf]) o16
  have w17 := hw _ _ (by linarith only [hna, hnf, h0]) o17
  have w18 := hw _ _ (by linarith only [hna, hnf, h0]) o18
  have w19 := lt_abs.mp o19
  have w20 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o20
  have w21 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o21
  have w22 := lt_abs.mp o22
  have w23 := lt_abs.mp o23
  have w24 := hw _ _ (by linarith only [hna, hnb, hnc, hnf]) o24
  have w25 := lt_abs.mp o25
  have w26 := lt_abs.mp o26
  have w27 := lt_abs.mp o27
  have w28 := lt_abs.mp o28
  have w29 := hw _ _ (by linarith only [hna, hnb, hne, hnf]) o29
  have w30 := lt_abs.mp o30
  have w31 := lt_abs.mp o31
  have w32 := lt_abs.mp o32
  have w33 := lt_abs.mp o33
  rcases w26 with w26 | w26
  · rcases w25 with w25 | w25
    · rcases w19 with w19 | w19
      · rcases w5 with w5 | w5
        · rcases w8 with w8 | w8
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne]) w5, hw _ _ (by linarith only [hna, hnb, hnf]) w8, wR, h0, h1, h2, h3, h4, h5, h6]
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne]) w5, hw _ _ (by linarith only [hna, hnb, hnf]) w8, wR, h0, h1, h2, h3, h4, h5, h6]
        · rcases w28 with w28 | w28
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne]) w5, hw _ _ (by linarith only [hna, hnb, hne, hnf]) w28, wR, h0, h1, h2, h3, h4, h5, h6]
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne]) w5, hw _ _ (by linarith only [hna, hnb, hne, hnf]) w28, wR, h0, h1, h2, h3, h4, h5, h6]
      · rcases w1 with w1 | w1
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hnc]) w1, wR, h0, h1, h2, h3, h4, h5, h6]
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, w20, w21, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hnc]) w1, wR, h0, h1, h2, h3, h4, h5, h6]
    · rcases w19 with w19 | w19
      · rcases w33 with w33 | w33
        · rcases w27 with w27 | w27
          · rcases w23 with w23 | w23
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, w24, w29, hw _ _ (by linarith only [hna, hnb, hnd, hnf]) w27, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w23, wR, h0, h1, h2, h3, h4, h5, h6]
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, w24, w29, hw _ _ (by linarith only [hna, hnb, hnd, hnf]) w27, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w23, wR, h0, h1, h2, h3, h4, h5, h6]
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, w24, w29, hw _ _ (by linarith only [hna, hnb, hnd, hnf]) w27, wR, h0, h1, h2, h3, h4, h5, h6]
        · rcases w23 with w23 | w23
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w23, wR, h0, h1, h2, h3, h4, h5, h6]
          · rcases w12 with w12 | w12
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w23, hw _ _ (by linarith only [hna, hnc, hnd]) w12, wR, h0, h1, h2, h3, h4, h5, h6]
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, w18, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w33, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w23, hw _ _ (by linarith only [hna, hnc, hnd]) w12, wR, h0, h1, h2, h3, h4, h5, h6]
      · rcases w30 with w30 | w30
        · rcases w3 with w3 | w3
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne, h0]) w30, hw _ _ (by linarith only [hna, hnb, hnc]) w3, wR, h0, h1, h2, h3, h4, h5, h6]
          · rcases w7 with w7 | w7
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne, h0]) w30, hw _ _ (by linarith only [hna, hnb, hnc]) w3, hw _ _ (by linarith only [hna, hnb, hnf]) w7, wR, h0, h1, h2, h3, h4, h5, h6]
            · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne, h0]) w30, hw _ _ (by linarith only [hna, hnb, hnc]) w3, hw _ _ (by linarith only [hna, hnb, hnf]) w7, wR, h0, h1, h2, h3, h4, h5, h6]
        · rcases w22 with w22 | w22
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne, h0]) w30, hw _ _ (by linarith only [hna, hnb, hnc, hne]) w22, wR, h0, h1, h2, h3, h4, h5, h6]
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w14, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w25, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w19, hw _ _ (by linarith only [hna, hnb, hne, h0]) w30, hw _ _ (by linarith only [hna, hnb, hnc, hne]) w22, wR, h0, h1, h2, h3, h4, h5, h6]
  · rcases w4 with w4 | w4
    · rcases w3 with w3 | w3
      · rcases w31 with w31 | w31
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnb, hnc]) w3, hw _ _ (by linarith only [hna, hnc, hnd, hne]) w31, wR, h0, h1, h2, h3, h4, h5, h6]
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnb, hnc]) w3, hw _ _ (by linarith only [hna, hnc, hnd, hne]) w31, wR, h0, h1, h2, h3, h4, h5, h6]
      · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnb, hnc]) w3, wR, h0, h1, h2, h3, h4, h5, h6]
    · rcases w12 with w12 | w12
      · rcases w32 with w32 | w32
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnc, hnd]) w12, hw _ _ (by linarith only [hna, hnc, hnd, hnf]) w32, wR, h0, h1, h2, h3, h4, h5, h6]
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnc, hnd]) w12, hw _ _ (by linarith only [hna, hnc, hnd, hnf]) w32, wR, h0, h1, h2, h3, h4, h5, h6]
      · rcases w13 with w13 | w13
        · rcases w11 with w11 | w11
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnc, hnd]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w13, hw _ _ (by linarith only [hna, hnb, h0]) w11, wR, h0, h1, h2, h3, h4, h5, h6]
          · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnc, hnd]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w13, hw _ _ (by linarith only [hna, hnb, h0]) w11, wR, h0, h1, h2, h3, h4, h5, h6]
        · linarith only [w16, w2, w6, w9, w15, w17, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w26, w10, w18, hw _ _ (by linarith only [hna, hnb, hnd]) w4, hw _ _ (by linarith only [hna, hnc, hnd]) w12, hw _ _ (by linarith only [hna, hnc, h0]) w13, wR, h0, h1, h2, h3, h4, h5, h6]

set_option maxHeartbeats 16000000 in
lemma base8k (α : ℝ) (hα0 : 297 / 5000 ≤ α) (v : ι → ℝ) (a b c d e f g k : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g) (hak : a ≠ k) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g) (hbk : b ≠ k) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g) (hck : c ≠ k) (hde : d ≠ e) (hdf : d ≠ f) (hdg : d ≠ g) (hdk : d ≠ k) (hef : e ≠ f) (heg : e ≠ g) (hek : e ≠ k) (hfg : f ≠ g) (hfk : f ≠ k) (hgk : g ≠ k)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h5 : v f ≤ v e) (h6 : v g ≤ v f) (h7 : v k ≤ v g) (h0 : 0 ≤ v k) (hR : α * v a < (1 - 3 * α) * v k) :
    Good4 α {a, b, c, d, e, f, g, k} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  have hne : 0 ≤ v e := by linarith
  have hnf : 0 ≤ v f := by linarith
  have hng : 0 ≤ v g := by linarith
  by_cases o1 : |v e - v f - v g - v k| ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v e - v f - v g - v k| := by congr 1; ring
      _ ≤ _ := o1
  by_cases o2 : v e + v f - v g - v k ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o2, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o3 : v e - v f + v g - v k ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o3, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o4 : |v e - v f - v g + v k| ≤ α * (v a + v b + v c + v d)
  · refine good4_of α (v a) _ {a, b, c, d} v (fun x => if x = e ∨ x = k then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c d hab hac had hbc hbd hcd]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c d hab hac had hbc hbd hcd, sum4 _ a b c d hab hac had hbc hbd hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v e - v f - v g + v k| := by congr 1; ring
      _ ≤ _ := o4
  by_cases o5 : |v d - v f - v g - v k| ≤ α * (v a + v b + v c + v e)
  · refine good4_of α (v a) _ {a, b, c, e} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c e hab hac hae hbc hbe hce]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c e hab hac hae hbc hbe hce, sum4 _ a b c e hab hac hae hbc hbe hce]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v f - v g - v k| := by congr 1; ring
      _ ≤ _ := o5
  by_cases o6 : |v d - v e - v g - v k| ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v g - v k| := by congr 1; ring
      _ ≤ _ := o6
  by_cases o7 : v d + v e - v g - v k ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o7, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o8 : v d - v e + v g - v k ≤ α * (v a + v b + v c + v f)
  · refine good4_of α (v a) _ {a, b, c, f} v (fun x => if x = d ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c f hab hac haf hbc hbf hcf]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c f hab hac haf hbc hbf hcf, sum4 _ a b c f hab hac haf hbc hbf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o8, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o9 : |v d - v e - v f + v k| ≤ α * (v a + v b + v c + v g)
  · refine good4_of α (v a) _ {a, b, c, g} v (fun x => if x = d ∨ x = k then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c g hab hac hag hbc hbg hcg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c g hab hac hag hbc hbg hcg, sum4 _ a b c g hab hac hag hbc hbg hcg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f + v k| := by congr 1; ring
      _ ≤ _ := o9
  by_cases o10 : v d + v e - v f - v g ≤ α * (v a + v b + v c + v k)
  · refine good4_of α (v a) _ {a, b, c, k} v (fun x => if x = d ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c k hab hac hak hbc hbk hck]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c k hab hac hak hbc hbk hck, sum4 _ a b c k hab hac hak hbc hbk hck]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o10, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o11 : v d - v e + v f - v g ≤ α * (v a + v b + v c + v k)
  · refine good4_of α (v a) _ {a, b, c, k} v (fun x => if x = d ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c k hab hac hak hbc hbk hck]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c k hab hac hak hbc hbk hck, sum4 _ a b c k hab hac hak hbc hbk hck]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o11, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o12 : |v d - v e - v f + v g| ≤ α * (v a + v b + v c + v k)
  · refine good4_of α (v a) _ {a, b, c, k} v (fun x => if x = d ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b c k hab hac hak hbc hbk hck]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b c k hab hac hak hbc hbk hck, sum4 _ a b c k hab hac hak hbc hbk hck]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f + v g| := by congr 1; ring
      _ ≤ _ := o12
  by_cases o13 : |v c - v f - v g + v k| ≤ α * (v a + v b + v d + v e)
  · refine good4_of α (v a) _ {a, b, d, e} v (fun x => if x = c ∨ x = k then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b d e hab had hae hbd hbe hde]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b d e hab had hae hbd hbe hde, sum4 _ a b d e hab had hae hbd hbe hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v f - v g + v k| := by congr 1; ring
      _ ≤ _ := o13
  by_cases o14 : v c - v d + v g - v k ≤ α * (v a + v b + v e + v f)
  · refine good4_of α (v a) _ {a, b, e, f} v (fun x => if x = c ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e f hab hae haf hbe hbf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b e f hab hae haf hbe hbf hef, sum4 _ a b e f hab hae haf hbe hbf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o14, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o15 : |v c - v d - v f + v k| ≤ α * (v a + v b + v e + v g)
  · refine good4_of α (v a) _ {a, b, e, g} v (fun x => if x = c ∨ x = k then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e g hab hae hag hbe hbg heg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b e g hab hae hag hbe hbg heg, sum4 _ a b e g hab hae hag hbe hbg heg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v f + v k| := by congr 1; ring
      _ ≤ _ := o15
  by_cases o16 : v c - v d + v f - v g ≤ α * (v a + v b + v e + v k)
  · refine good4_of α (v a) _ {a, b, e, k} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e k hab hae hak hbe hbk hek]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b e k hab hae hak hbe hbk hek, sum4 _ a b e k hab hae hak hbe hbk hek]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o16, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o17 : |v c - v d - v f + v g| ≤ α * (v a + v b + v e + v k)
  · refine good4_of α (v a) _ {a, b, e, k} v (fun x => if x = c ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b e k hab hae hak hbe hbk hek]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b e k hab hae hak hbe hbk hek, sum4 _ a b e k hab hae hak hbe hbk hek]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v f + v g| := by congr 1; ring
      _ ≤ _ := o17
  by_cases o18 : v c - v d + v e - v f ≤ α * (v a + v b + v g + v k)
  · refine good4_of α (v a) _ {a, b, g, k} v (fun x => if x = c ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b g k hab hag hak hbg hbk hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b g k hab hag hak hbg hbk hgk, sum4 _ a b g k hab hag hak hbg hbk hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o18, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o19 : |v c - v d - v e + v f| ≤ α * (v a + v b + v g + v k)
  · refine good4_of α (v a) _ {a, b, g, k} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a b g k hab hag hak hbg hbk hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a b g k hab hag hak hbg hbk hgk, sum4 _ a b g k hab hag hak hbg hbk hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o19
  by_cases o20 : v b - v d + v g - v k ≤ α * (v a + v c + v e + v f)
  · refine good4_of α (v a) _ {a, c, e, f} v (fun x => if x = b ∨ x = g then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c e f hac hae haf hce hcf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a c e f hac hae haf hce hcf hef, sum4 _ a c e f hac hae haf hce hcf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o20, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o21 : |v b - v d - v g + v k| ≤ α * (v a + v c + v e + v f)
  · refine good4_of α (v a) _ {a, c, e, f} v (fun x => if x = b ∨ x = k then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c e f hac hae haf hce hcf hef]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a c e f hac hae haf hce hcf hef, sum4 _ a c e f hac hae haf hce hcf hef]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v g + v k| := by congr 1; ring
      _ ≤ _ := o21
  by_cases o22 : |v b - v d - v e + v f| ≤ α * (v a + v c + v g + v k)
  · refine good4_of α (v a) _ {a, c, g, k} v (fun x => if x = b ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a c g k hac hag hak hcg hck hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a c g k hac hag hak hcg hck hgk, sum4 _ a c g k hac hag hak hcg hck hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o22
  by_cases o23 : v b - v c + v f - v g ≤ α * (v a + v d + v e + v k)
  · refine good4_of α (v a) _ {a, d, e, k} v (fun x => if x = b ∨ x = f then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a d e k had hae hak hde hdk hek]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a d e k had hae hak hde hdk hek, sum4 _ a d e k had hae hak hde hdk hek]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o23, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o24 : v b - v c + v e - v f ≤ α * (v a + v d + v g + v k)
  · refine good4_of α (v a) _ {a, d, g, k} v (fun x => if x = b ∨ x = e then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a d g k had hag hak hdg hdk hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a d g k had hag hak hdg hdk hgk, sum4 _ a d g k had hag hak hdg hdk hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o24, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o25 : v b + v c - v d - v k ≤ α * (v a + v e + v f + v g)
  · refine good4_of α (v a) _ {a, e, f, g} v (fun x => if x = b ∨ x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a e f g hae haf hag hef heg hfg]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a e f g hae haf hag hef heg hfg, sum4 _ a e f g hae haf hag hef heg hfg]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o25, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o26 : v b + v c - v d - v e ≤ α * (v a + v f + v g + v k)
  · refine good4_of α (v a) _ {a, f, g, k} v (fun x => if x = b ∨ x = c then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a f g k haf hag hak hfg hfk hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a f g k haf hag hak hfg hfk hgk, sum4 _ a f g k haf hag hak hfg hfk hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o26, h1, h2, h3, h4, h5, h6, h7, h0]
  by_cases o27 : v b - v c + v d - v e ≤ α * (v a + v f + v g + v k)
  · refine good4_of α (v a) _ {a, f, g, k} v (fun x => if x = b ∨ x = d then 1 else -1)
      (by simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton, eq_self_iff_true,
        true_or, or_true, and_self])
      card_le_four (by rw [sum4 _ a f g k haf hag hak hfg hfk hgk]; linarith only [hna, hnb, hnc, hnd, hne, hnf, hng, h0]) (fun i => by split_ifs <;> simp) ?_
    rw [sum8 _ a b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk, sum4 _ a f g k haf hag hak hfg hfk hgk, sum4 _ a f g k haf hag hak hfg hfk hgk]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hag, hag.symm, hak, hak.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hbg, hbg.symm, hbk, hbk.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hcg, hcg.symm, hck, hck.symm, hde, hde.symm, hdf, hdf.symm, hdg, hdg.symm, hdk, hdk.symm, hef, hef.symm, heg, heg.symm, hek, hek.symm, hfg, hfg.symm, hfk, hfk.symm, hgk, hgk.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith only [o27, h1, h2, h3, h4, h5, h6, h7, h0]
  push_neg at o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25 o26 o27
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 297 / 5000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have wR : 297 / 5000 * v a < (1 - 3 * (297 / 5000)) * v k := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  have w1 := lt_abs.mp o1
  have w2 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o2
  have w3 := hw _ _ (by linarith only [hna, hnb, hnc, hnd]) o3
  have w4 := lt_abs.mp o4
  have w5 := lt_abs.mp o5
  have w6 := lt_abs.mp o6
  have w7 := hw _ _ (by linarith only [hna, hnb, hnc, hnf]) o7
  have w8 := hw _ _ (by linarith only [hna, hnb, hnc, hnf]) o8
  have w9 := lt_abs.mp o9
  have w10 := hw _ _ (by linarith only [hna, hnb, hnc, h0]) o10
  have w11 := hw _ _ (by linarith only [hna, hnb, hnc, h0]) o11
  have w12 := lt_abs.mp o12
  have w13 := lt_abs.mp o13
  have w14 := hw _ _ (by linarith only [hna, hnb, hne, hnf]) o14
  have w15 := lt_abs.mp o15
  have w16 := hw _ _ (by linarith only [hna, hnb, hne, h0]) o16
  have w17 := lt_abs.mp o17
  have w18 := hw _ _ (by linarith only [hna, hnb, hng, h0]) o18
  have w19 := lt_abs.mp o19
  have w20 := hw _ _ (by linarith only [hna, hnc, hne, hnf]) o20
  have w21 := lt_abs.mp o21
  have w22 := lt_abs.mp o22
  have w23 := hw _ _ (by linarith only [hna, hnd, hne, h0]) o23
  have w24 := hw _ _ (by linarith only [hna, hnd, hng, h0]) o24
  have w25 := hw _ _ (by linarith only [hna, hne, hnf, hng]) o25
  have w26 := hw _ _ (by linarith only [hna, hnf, hng, h0]) o26
  have w27 := hw _ _ (by linarith only [hna, hnf, hng, h0]) o27
  rcases w4 with w4 | w4
  · rcases w1 with w1 | w1
    · rcases w6 with w6 | w6
      · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w20, w14, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w1, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w6, wR, h0, h1, h2, h3, h4, h5, h6, h7]
      · rcases w21 with w21 | w21
        · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w20, w14, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w1, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w6, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w21, wR, h0, h1, h2, h3, h4, h5, h6, h7]
        · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w20, w14, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w1, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w6, hw _ _ (by linarith only [hna, hnc, hne, hnf]) w21, wR, h0, h1, h2, h3, h4, h5, h6, h7]
    · rcases w5 with w5 | w5
      · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w20, w14, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w1, hw _ _ (by linarith only [hna, hnb, hnc, hne]) w5, wR, h0, h1, h2, h3, h4, h5, h6, h7]
      · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w20, w14, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w1, hw _ _ (by linarith only [hna, hnb, hnc, hne]) w5, wR, h0, h1, h2, h3, h4, h5, h6, h7]
  · rcases w9 with w9 | w9
    · rcases w6 with w6 | w6
      · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w6, wR, h0, h1, h2, h3, h4, h5, h6, h7]
      · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, hnf]) w6, wR, h0, h1, h2, h3, h4, h5, h6, h7]
    · rcases w12 with w12 | w12
      · rcases w13 with w13 | w13
        · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, wR, h0, h1, h2, h3, h4, h5, h6, h7]
        · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, wR, h0, h1, h2, h3, h4, h5, h6, h7]
      · rcases w13 with w13 | w13
        · rcases w15 with w15 | w15
          · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, hw _ _ (by linarith only [hna, hnb, hne, hng]) w15, wR, h0, h1, h2, h3, h4, h5, h6, h7]
          · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, hw _ _ (by linarith only [hna, hnb, hne, hng]) w15, wR, h0, h1, h2, h3, h4, h5, h6, h7]
        · rcases w17 with w17 | w17
          · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, w26, w27, hw _ _ (by linarith only [hna, hnb, hne, h0]) w17, wR, h0, h1, h2, h3, h4, h5, h6, h7]
          · rcases w22 with w22 | w22
            · rcases w19 with w19 | w19
              · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, w26, w27, hw _ _ (by linarith only [hna, hnb, hne, h0]) w17, hw _ _ (by linarith only [hna, hnc, hng, h0]) w22, hw _ _ (by linarith only [hna, hnb, hng, h0]) w19, wR, h0, h1, h2, h3, h4, h5, h6, h7]
              · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, w26, w27, hw _ _ (by linarith only [hna, hnb, hne, h0]) w17, hw _ _ (by linarith only [hna, hnc, hng, h0]) w22, hw _ _ (by linarith only [hna, hnb, hng, h0]) w19, wR, h0, h1, h2, h3, h4, h5, h6, h7]
            · linarith only [w25, w7, w8, w2, w18, w16, w10, w23, w3, w11, hw _ _ (by linarith only [hna, hnb, hnc, hnd]) w4, w24, hw _ _ (by linarith only [hna, hnb, hnc, hng]) w9, hw _ _ (by linarith only [hna, hnb, hnc, h0]) w12, hw _ _ (by linarith only [hna, hnb, hnd, hne]) w13, w26, w27, hw _ _ (by linarith only [hna, hnb, hne, h0]) w17, hw _ _ (by linarith only [hna, hnc, hng, h0]) w22, wR, h0, h1, h2, h3, h4, h5, h6, h7]

/-- The combinatorial core for four conversions: if `0 < α`, `α^3 + α^2 + 7α - 1 < 0` and `3α^3 - 3α^2 + 17α - 1 ≥ 0`, every finite list
of nonnegative values (with a largest element `ia`) can be split with at most four conversions, converting value at
least `1/2 · v(ia)`. -/
theorem core4 (α : ℝ) (hα0 : 0 < α) (h3 : α ^ 3 + α ^ 2 + 7 * α - 1 < 0)
    (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) :
    ∀ n : ℕ, ∀ (S : Finset ι) (v : ι → ℝ), S.card = n → (∀ i ∈ S, 0 ≤ v i) →
      ∀ ia ∈ S, (∀ i ∈ S, v i ≤ v ia) → Good4 α S v (v ia) := by
  have hα' := h0594 α hα0 hc
  have hα1 : α ≤ 1 / 7 := by nlinarith [pow_pos hα0 2, pow_pos hα0 3]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v hS hv ia hia hmax
  by_cases hsmall : n ≤ 4
  · refine ⟨S, subset_refl _, by omega, ?_, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    · have := single_le_sum hv hia
      linarith [hv ia hia]
    · simp only [sdiff_self, sum_empty, abs_zero]; exact mul_nonneg hα0.le (sum_nonneg hv)
  push_neg at hsmall
  have hT : (S.erase ia).Nonempty := card_pos.mp (by rw [card_erase_of_mem hia]; omega)
  obtain ⟨iy, hiyT, hminT⟩ := (S.erase ia).exists_min_image v hT
  have hiy : iy ∈ S := mem_of_mem_erase hiyT
  have hne : iy ≠ ia := ne_of_mem_erase hiyT
  have hmin : ∀ u ∈ S, v iy ≤ v u := by
    intro u hu
    by_cases h : u = ia
    · rw [h]; exact hmax iy hiy
    · exact hminT u (mem_erase.mpr ⟨h, hu⟩)
  have hy0 : 0 ≤ v iy := hv iy hiy
  by_cases hR1 : (1 - 3 * α) * v iy ≤ α * v ia
  · apply merge4 α hα0.le (by linarith) S v hv ia iy hia hiy hne hmin hR1
    refine ih (n - 1) (by omega) (S.erase iy) (fun j => v j + if j = ia then v iy else 0)
      (by rw [card_erase_of_mem hiy]; omega) ?_ ia (mem_erase.mpr ⟨hne.symm, hia⟩) ?_
    · intro i hi
      have := hv i (mem_of_mem_erase hi)
      beta_reduce
      split_ifs <;> linarith
    · intro i hi
      have := hmax i (mem_of_mem_erase hi)
      beta_reduce
      rw [if_pos (rfl : ia = ia)]
      split_ifs <;> linarith
  push_neg at hR1
  by_cases h10 : 10 ≤ n
  · by_cases hva : v ia = 0
    · have hz : ∀ i ∈ S, v i = 0 := fun i hi => le_antisymm (by linarith [hmax i hi]) (hv i hi)
      refine ⟨∅, empty_subset _, by simp, by simp [hva], fun _ => 1, fun _ => Or.inl rfl, ?_⟩
      rw [sum_eq_zero (fun i hi => by rw [hz i (mem_sdiff.mp hi).1, mul_zero])]
      simp
    have hva' : 0 < v ia := lt_of_le_of_ne (hv ia hia) (Ne.symm hva)
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 9 ≤ (S.erase ia).card by
      rw [card_erase_of_mem hia]; omega)
    obtain ⟨Q, hQT, hQne, σ, hσ, hQ⟩ := bucket9 T hTc v (v ia) (α * (1 / 2 * v ia))
      (fun i hi => ⟨hv i (mem_of_mem_erase (hTS hi)), hmax i (mem_of_mem_erase (hTS hi))⟩)
      (by positivity) (by nlinarith [mul_pos hva' (show (0 : ℝ) < 511 / 2 * α - 9 by linarith)])
    have hQS : Q ⊆ S := fun x hx => mem_of_mem_erase (hTS (hQT hx))
    have hiaQ : ia ∉ Q := fun h => by simpa using hTS (hQT h)
    apply drop4 α (v ia) hα0.le S Q v hQS σ hσ hQ
    exact ih (S \ Q).card (by rw [← hS]; exact card_lt_card (sdiff_ssubset hQS hQne)) (S \ Q) v rfl
      (fun i hi => hv i (mem_sdiff.mp hi).1) ia (mem_sdiff.mpr ⟨hia, hiaQ⟩)
      (fun i hi => hmax i (mem_sdiff.mp hi).1)
  push_neg at h10
  obtain ⟨b, mb, hmb, hS1⟩ := peel v (S.erase ia) (n - 2) (by rw [card_erase_of_mem hia]; omega)
  have mb' := mb
  simp only [mem_erase] at mb'
  have hab : ia ≠ b := fun h => mb'.1 h.symm
  have hv1 : v b ≤ v ia := hmax b mb'.2
  have hSb : b ∈ S := mb'.2
  obtain ⟨c, mc, hmc, hS2⟩ := peel v ((S.erase ia).erase b) (n - 3) (by omega)
  have mc' := mc
  simp only [mem_erase] at mc'
  have hac : ia ≠ c := fun h => mc'.2.1 h.symm
  have hbc : b ≠ c := fun h => mc'.1 h.symm
  have hv2 : v c ≤ v b := hmb c (mem_of_mem_erase mc)
  have hSc : c ∈ S := mc'.2.2
  obtain ⟨d, md, hmd, hS3⟩ := peel v (((S.erase ia).erase b).erase c) (n - 4) (by omega)
  have md' := md
  simp only [mem_erase] at md'
  have had : ia ≠ d := fun h => md'.2.2.1 h.symm
  have hbd : b ≠ d := fun h => md'.2.1 h.symm
  have hcd : c ≠ d := fun h => md'.1 h.symm
  have hv3 : v d ≤ v c := hmc d (mem_of_mem_erase md)
  have hSd : d ∈ S := md'.2.2.2
  obtain ⟨e, me, hme, hS4⟩ := peel v ((((S.erase ia).erase b).erase c).erase d) (n - 5) (by omega)
  have me' := me
  simp only [mem_erase] at me'
  have hae : ia ≠ e := fun h => me'.2.2.2.1 h.symm
  have hbe : b ≠ e := fun h => me'.2.2.1 h.symm
  have hce : c ≠ e := fun h => me'.2.1 h.symm
  have hde : d ≠ e := fun h => me'.1 h.symm
  have hv4 : v e ≤ v d := hmd e (mem_of_mem_erase me)
  have hSe : e ∈ S := me'.2.2.2.2
  rcases (by omega : n = 5 ∨ 6 ≤ n) with hn5 | hn5
  · have hE : (((((S.erase ia).erase b).erase c).erase d).erase e) = ∅ := by
      rw [← card_eq_zero, hS4]; omega
    have hSeq : S = {ia, b, c, d, e} := by
      rw [← insert_erase hia, ← insert_erase mb, ← insert_erase mc, ← insert_erase md, ← insert_erase me, hE, insert_empty]
    have hRl : α * v ia < (1 - 3 * α) * v e := by
      have := mul_le_mul_of_nonneg_left (hmin e hSe) (by linarith : (0 : ℝ) ≤ 1 - 3 * α)
      linarith
    rw [hSeq]
    exact base5k α hα' hα1 h3 hc v ia b c d e hab hac had hae hbc hbd hbe hcd hce hde
      hv1 hv2 hv3 hv4 (hv e hSe) hRl
  obtain ⟨f, mf, hmf, hS5⟩ := peel v (((((S.erase ia).erase b).erase c).erase d).erase e) (n - 6) (by omega)
  have mf' := mf
  simp only [mem_erase] at mf'
  have haf : ia ≠ f := fun h => mf'.2.2.2.2.1 h.symm
  have hbf : b ≠ f := fun h => mf'.2.2.2.1 h.symm
  have hcf : c ≠ f := fun h => mf'.2.2.1 h.symm
  have hdf : d ≠ f := fun h => mf'.2.1 h.symm
  have hef : e ≠ f := fun h => mf'.1 h.symm
  have hv5 : v f ≤ v e := hme f (mem_of_mem_erase mf)
  have hSf : f ∈ S := mf'.2.2.2.2.2
  rcases (by omega : n = 6 ∨ 7 ≤ n) with hn6 | hn6
  · have hE : ((((((S.erase ia).erase b).erase c).erase d).erase e).erase f) = ∅ := by
      rw [← card_eq_zero, hS5]; omega
    have hSeq : S = {ia, b, c, d, e, f} := by
      rw [← insert_erase hia, ← insert_erase mb, ← insert_erase mc, ← insert_erase md, ← insert_erase me, ← insert_erase mf, hE, insert_empty]
    have hRl : α * v ia < (1 - 3 * α) * v f := by
      have := mul_le_mul_of_nonneg_left (hmin f hSf) (by linarith : (0 : ℝ) ≤ 1 - 3 * α)
      linarith
    rw [hSeq]
    exact base6k α hα' v ia b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
      hv1 hv2 hv3 hv4 hv5 (hv f hSf) hRl
  obtain ⟨g, mg, hmg, hS6⟩ := peel v ((((((S.erase ia).erase b).erase c).erase d).erase e).erase f) (n - 7) (by omega)
  have mg' := mg
  simp only [mem_erase] at mg'
  have hag : ia ≠ g := fun h => mg'.2.2.2.2.2.1 h.symm
  have hbg : b ≠ g := fun h => mg'.2.2.2.2.1 h.symm
  have hcg : c ≠ g := fun h => mg'.2.2.2.1 h.symm
  have hdg : d ≠ g := fun h => mg'.2.2.1 h.symm
  have heg : e ≠ g := fun h => mg'.2.1 h.symm
  have hfg : f ≠ g := fun h => mg'.1 h.symm
  have hv6 : v g ≤ v f := hmf g (mem_of_mem_erase mg)
  have hSg : g ∈ S := mg'.2.2.2.2.2.2
  rcases (by omega : n = 7 ∨ 8 ≤ n) with hn7 | hn7
  · have hE : (((((((S.erase ia).erase b).erase c).erase d).erase e).erase f).erase g) = ∅ := by
      rw [← card_eq_zero, hS6]; omega
    have hSeq : S = {ia, b, c, d, e, f, g} := by
      rw [← insert_erase hia, ← insert_erase mb, ← insert_erase mc, ← insert_erase md, ← insert_erase me, ← insert_erase mf, ← insert_erase mg, hE, insert_empty]
    have hRl : α * v ia < (1 - 3 * α) * v g := by
      have := mul_le_mul_of_nonneg_left (hmin g hSg) (by linarith : (0 : ℝ) ≤ 1 - 3 * α)
      linarith
    rw [hSeq]
    exact base7k α hα' v ia b c d e f g hab hac had hae haf hag hbc hbd hbe hbf hbg hcd hce hcf hcg hde hdf hdg hef heg hfg
      hv1 hv2 hv3 hv4 hv5 hv6 (hv g hSg) hRl
  obtain ⟨k, mk, hmk, hS7⟩ := peel v (((((((S.erase ia).erase b).erase c).erase d).erase e).erase f).erase g) (n - 8) (by omega)
  have mk' := mk
  simp only [mem_erase] at mk'
  have hak : ia ≠ k := fun h => mk'.2.2.2.2.2.2.1 h.symm
  have hbk : b ≠ k := fun h => mk'.2.2.2.2.2.1 h.symm
  have hck : c ≠ k := fun h => mk'.2.2.2.2.1 h.symm
  have hdk : d ≠ k := fun h => mk'.2.2.2.1 h.symm
  have hek : e ≠ k := fun h => mk'.2.2.1 h.symm
  have hfk : f ≠ k := fun h => mk'.2.1 h.symm
  have hgk : g ≠ k := fun h => mk'.1 h.symm
  have hv7 : v k ≤ v g := hmg k (mem_of_mem_erase mk)
  have hSk : k ∈ S := mk'.2.2.2.2.2.2.2
  rcases (by omega : n = 8 ∨ 9 ≤ n) with hn8 | hn8
  · have hE : ((((((((S.erase ia).erase b).erase c).erase d).erase e).erase f).erase g).erase k) = ∅ := by
      rw [← card_eq_zero, hS7]; omega
    have hSeq : S = {ia, b, c, d, e, f, g, k} := by
      rw [← insert_erase hia, ← insert_erase mb, ← insert_erase mc, ← insert_erase md, ← insert_erase me, ← insert_erase mf, ← insert_erase mg, ← insert_erase mk, hE, insert_empty]
    have hRl : α * v ia < (1 - 3 * α) * v k := by
      have := mul_le_mul_of_nonneg_left (hmin k hSk) (by linarith : (0 : ℝ) ≤ 1 - 3 * α)
      linarith
    rw [hSeq]
    exact base8k α hα' v ia b c d e f g k hab hac had hae haf hag hak hbc hbd hbe hbf hbg hbk hcd hce hcf hcg hck hde hdf hdg hdk hef heg hek hfg hfk hgk
      hv1 hv2 hv3 hv4 hv5 hv6 hv7 (hv k hSk) hRl
  obtain ⟨l, ml, hml, hS8⟩ := peel v ((((((((S.erase ia).erase b).erase c).erase d).erase e).erase f).erase g).erase k) (n - 9) (by omega)
  have ml' := ml
  simp only [mem_erase] at ml'
  have hal : ia ≠ l := fun h => ml'.2.2.2.2.2.2.2.1 h.symm
  have hbl : b ≠ l := fun h => ml'.2.2.2.2.2.2.1 h.symm
  have hcl : c ≠ l := fun h => ml'.2.2.2.2.2.1 h.symm
  have hdl : d ≠ l := fun h => ml'.2.2.2.2.1 h.symm
  have hel : e ≠ l := fun h => ml'.2.2.2.1 h.symm
  have hfl : f ≠ l := fun h => ml'.2.2.1 h.symm
  have hgl : g ≠ l := fun h => ml'.2.1 h.symm
  have hkl : k ≠ l := fun h => ml'.1 h.symm
  have hv8 : v l ≤ v k := hmk l (mem_of_mem_erase ml)
  have hSl : l ∈ S := ml'.2.2.2.2.2.2.2.2
  have hn9 : n = 9 := by omega
  have hE : (((((((((S.erase ia).erase b).erase c).erase d).erase e).erase f).erase g).erase k).erase l) = ∅ := by
    rw [← card_eq_zero, hS8]; omega
  have hSeq : S = {ia, b, c, d, e, f, g, k, l} := by
    rw [← insert_erase hia, ← insert_erase mb, ← insert_erase mc, ← insert_erase md, ← insert_erase me, ← insert_erase mf, ← insert_erase mg, ← insert_erase mk, ← insert_erase ml, hE, insert_empty]
  have hdrop : ∀ x y : ι, x ∈ S → y ∈ S → x ≠ y → x ≠ ia → y ≠ ia → v y ≤ v x →
      v x - v y ≤ α * (1 / 2 * v ia) → Good4 α S v (v ia) := by
    intro x y hx hy hxy hxa hya h1 h2
    apply drop_pair α (v ia) hα0.le S v x y hx hy hxy h1 h2
    have hsub : ({x, y} : Finset ι) ⊆ S := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hiaQ : ia ∉ ({x, y} : Finset ι) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxa.symm, hya.symm⟩
    exact ih (S \ {x, y}).card (by rw [← hS]; exact card_lt_card (sdiff_ssubset hsub (insert_nonempty _ _)))
      (S \ {x, y}) v rfl (fun i hi => hv i (mem_sdiff.mp hi).1) ia (mem_sdiff.mpr ⟨hia, hiaQ⟩)
      (fun i hi => hmax i (mem_sdiff.mp hi).1)
  by_cases g1 : v b - v c ≤ α * (1 / 2 * v ia)
  · exact hdrop b c hSb hSc hbc (Ne.symm hab) (Ne.symm hac) hv2 g1
  by_cases g2 : v c - v d ≤ α * (1 / 2 * v ia)
  · exact hdrop c d hSc hSd hcd (Ne.symm hac) (Ne.symm had) hv3 g2
  by_cases g3 : v d - v e ≤ α * (1 / 2 * v ia)
  · exact hdrop d e hSd hSe hde (Ne.symm had) (Ne.symm hae) hv4 g3
  by_cases g4 : v e - v f ≤ α * (1 / 2 * v ia)
  · exact hdrop e f hSe hSf hef (Ne.symm hae) (Ne.symm haf) hv5 g4
  by_cases g5 : v f - v g ≤ α * (1 / 2 * v ia)
  · exact hdrop f g hSf hSg hfg (Ne.symm haf) (Ne.symm hag) hv6 g5
  by_cases g6 : v g - v k ≤ α * (1 / 2 * v ia)
  · exact hdrop g k hSg hSk hgk (Ne.symm hag) (Ne.symm hak) hv7 g6
  by_cases g7 : v k - v l ≤ α * (1 / 2 * v ia)
  · exact hdrop k l hSk hSl hkl (Ne.symm hak) (Ne.symm hal) hv8 g7
  push_neg at g1 g2 g3 g4 g5 g6 g7
  have hva' : 0 < v ia := by
    by_contra hneg; push_neg at hneg
    have h0' : v ia = 0 := le_antisymm hneg (hv ia hia)
    rw [h0'] at g1 hv1
    linarith [hv c hSc]
  have hS9 : ∑ x ∈ S, v x = v ia + v b + v c + v d + v e + v f + v g + v k + v l := by
    rw [hSeq, sum9 _ ia b c d e f g k l hab hac had hae haf hag hak hal hbc hbd hbe hbf hbg hbk hbl hcd hce hcf hcg hck hcl hde hdf hdg hdk hdl hef heg hek hel hfg hfk hfl hgk hgl hkl]
  have hsumT : ∑ i ∈ S.erase ia, v i ≤ 8 * v ia - 14 * (α * v ia) := by linarith [add_sum_erase S v hia]
  obtain ⟨Q, hQT, hQne, σ, hσ, hQ⟩ := bucket8 (S.erase ia) (by rw [card_erase_of_mem hia]; omega) v
    (8 * v ia - 14 * (α * v ia)) (α * (1 / 2 * v ia)) (fun i hi => hv i (mem_of_mem_erase hi)) hsumT
    (by positivity) (by nlinarith [mul_pos hva' (show (0 : ℝ) < 283 / 2 * α - 8 by linarith)])
  have hQS : Q ⊆ S := fun x hx => mem_of_mem_erase (hQT hx)
  have hiaQ : ia ∉ Q := fun h => by simpa using hQT h
  apply drop4 α (v ia) hα0.le S Q v hQS σ hσ hQ
  exact ih (S \ Q).card (by rw [← hS]; exact card_lt_card (sdiff_ssubset hQS hQne)) (S \ Q) v rfl
    (fun i hi => hv i (mem_sdiff.mp hi).1) ia (mem_sdiff.mpr ⟨hia, hiaQ⟩)
    (fun i hi => hmax i (mem_sdiff.mp hi).1)

/-- **Four conversions suffice** for two agents whenever `0 < α` and `3α^3 - 3α^2 + 17α - 1 ≥ 0` (that is,
`α ≥ α₄ ≈ 0.0594094`). Any number of goods, any nonnegative valuations. -/
theorem four_suffice_small (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α)
    (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 4 ∧ EF α V d o p := by
  by_cases h3 : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1
  · obtain ⟨d, o, p, hp, hD, hEF⟩ := three_suffice_small m V hV α hα0 h3
    exact ⟨d, o, p, hp, by omega, hEF⟩
  push_neg at h3
  apply cut_choose m V hV α hα0 4
  rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | hne
  · exact ⟨∅, empty_subset _, by simp, fun _ => 1, fun _ => Or.inl rfl, by simp [he]⟩
  · obtain ⟨ia, hia, hmax⟩ := (univ : Finset (Fin m)).exists_max_image (V true) hne
    exact good4_goodK α _ _ _
      (core4 α hα0 h3 hc _ univ (V true) rfl (fun i _ => hV true i) ia hia hmax)

/-- The witness for five conversions: identical valuations `(8, 3α^2 - 2α + 7, 4α + 4, 3 + 5α - 16α^2 + 3α^3 - 3α^4, 2 - 2α)`. -/
noncomputable def V5 (α : ℝ) : Bool → Fin 5 → ℝ :=
  fun _ g => ![8, 3 * α ^ 2 - 2 * α + 7, 4 * α + 4, 3 + 5 * α - 16 * α ^ 2 + 3 * α ^ 3 - 3 * α ^ 4, 2 - 2 * α] g

lemma lt16 (α : ℝ) (hα : 0 < α) (hp : 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1 < 0) : α < 1 / 16 := by
  by_contra h; push_neg at h
  have k : 0 < 3 * α ^ 2 - 45 / 16 * α + (3 / 256 - 3 / 16 + 17) := by nlinarith [sq_nonneg (α - 1 / 2)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) k.le]

set_option maxHeartbeats 64000000 in
/-- For every `0 < α` with `3α^3 - 3α^2 + 17α - 1 < 0` (that is, `α < α₄`), every allocation of `V5 α` converting
at most four goods fails envy-freeness. -/
theorem needs_five (α : ℝ) (hα : 0 < α) (hp : 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1 < 0)
    (d o : Fin 5 → Bool) (p : Fin 5 → ℝ) (hp01 : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 4) : ¬ EF α (V5 α) d o p := by
  intro hEF
  have h16 := lt16 α hα hp
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true ∧ d 3 = true ∧ d 4 = true) := by
    rintro ⟨a, b, c, e, f⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c, e, f]
    rw [this] at hD; simp at hD
  have e0 : V5 α true 0 = 8 := rfl
  have e1 : V5 α true 1 = 3 * α ^ 2 - 2 * α + 7 := rfl
  have e2 : V5 α true 2 = 4 * α + 4 := rfl
  have e3 : V5 α true 3 = 3 + 5 * α - 16 * α ^ 2 + 3 * α ^ 3 - 3 * α ^ 4 := rfl
  have e4 : V5 α true 4 = 2 - 2 * α := rfl
  have hx2p := pow_pos hα 2
  have hx3p := pow_pos hα 3
  have hx4p := pow_pos hα 4
  have hx5p := pow_pos hα 5
  have hy2 : α ^ 2 < α / 16 := by nlinarith [mul_lt_mul_of_pos_left h16 hα]
  have hy3 : α ^ 3 < α ^ 2 / 16 := by nlinarith [mul_lt_mul_of_pos_left h16 hx2p]
  have hy4 : α ^ 4 < α ^ 3 / 16 := by nlinarith [mul_lt_mul_of_pos_left h16 hx3p]
  have hy5 : α ^ 5 < α ^ 4 / 16 := by nlinarith [mul_lt_mul_of_pos_left h16 hx4p]
  have hx2 : α ^ 2 < 1 / 256 := by linarith
  have hx3 : α ^ 3 < 1 / 4096 := by linarith
  have hx4 : α ^ 4 < 1 / 65536 := by linarith
  have hnn : ∀ g, 0 ≤ V5 α true g := by
    intro g; fin_cases g
    · rw [show ((⟨0, by norm_num⟩ : Fin 5)) = 0 from rfl, e0]; norm_num
    · rw [show ((⟨1, by norm_num⟩ : Fin 5)) = 1 from rfl, e1]; linarith [hx2p]
    · rw [show ((⟨2, by norm_num⟩ : Fin 5)) = 2 from rfl, e2]; linarith
    · rw [show ((⟨3, by norm_num⟩ : Fin 5)) = 3 from rfl, e3]; linarith [hx2, hx3p, hx4]
    · rw [show ((⟨4, by norm_num⟩ : Fin 5)) = 4 from rfl, e4]; linarith
  have h := ef_identical α hα.le (V5 α true) hnn d o p hp01 hEF
  have hq1 : 0 < -(3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) := by linarith
  have hq2 : 0 < α * -(3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) := mul_pos hα hq1
  have hq3 : 0 < (1 - α) * -(3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) := mul_pos (by linarith) hq1
  rw [Fin.sum_univ_five, Fin.sum_univ_five, e0, e1, e2, e3, e4] at h
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;> cases hd3 : d 3 <;> cases hd4 : d 4 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;> cases ho3 : o 3 <;> cases ho4 : o 4 <;>
  simp only [hd0, hd1, hd2, hd3, hd4, ho0, ho1, ho2, ho3, ho4, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h hall <;>
  first
  | (simp at hall; done)
  | (rw [abs_le] at h; obtain ⟨h1, h2⟩ := h
     first
     | linarith [hp, hq1, hq2, hq3, hx2, hx3, hx4, hx2p, hx3p, hx4p, hx5p, hy2, hy3, hy4, hy5, h16, hα]
     | nlinarith [hp, hq1, hq2, hq3, hx2, hx3, hx4, hx2p, hx3p, hx4p, hx5p, hy2, hy3, hy4, hy5, h16, hα])

/-- **The exact threshold for four conversions**: for `0 < α`, every two-agent instance (any `m`, nonnegative
valuations) has an envy-free allocation converting at most four goods iff `3α^3 - 3α^2 + 17α - 1 ≥ 0`. -/
theorem threshold4 (α : ℝ) (h0 : 0 < α) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 4 ∧ EF α V d o p)
    ↔ 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1 := by
  constructor
  · intro hall
    by_contra hneg
    push_neg at hneg
    have h16 := lt16 α h0 hneg
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 5 (V5 α) (by
      intro i g; fin_cases g <;> simp [V5] <;> nlinarith [pow_pos h0 2, pow_pos h0 3])
    exact needs_five α h0 hneg d o p hp hD hEF
  · intro hc m V hV
    exact four_suffice_small m V hV α h0 hc

/-- **Exact two-agent worst case** for `α₄ ≤ α < 1/2`: "every instance has an envy-free allocation with at most `K`
conversions" holds iff `K ≥ 4`, or `K ≥ 3` and `α^3 + α^2 + 7α - 1 ≥ 0`, or `K ≥ 2` and `α^3 + α^2 + 3α - 1 ≥ 0`.
So the worst case is exactly 4 on `[α₄, α₃)`. -/
theorem worst_case4 (α : ℝ) (h0 : 0 < α) (h2 : α < 1 / 2) (hc : 0 ≤ 3 * α ^ 3 - 3 * α ^ 2 + 17 * α - 1) (K : ℕ) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p)
    ↔ (4 ≤ K ∨ (3 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) ∨ (2 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)) := by
  constructor
  · intro hall
    by_cases hK : 4 ≤ K
    · exact Or.inl hK
    right
    have h3 : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1 := by
      rw [← threshold3 α h0]
      intro m V hV
      obtain ⟨d, o, p, hp, hD, hEF⟩ := hall m V hV
      exact ⟨d, o, p, hp, by omega, hEF⟩
    rcases (worst_case_small α h0 h2 h3 K).mp hall with h | h
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr h
  · rintro (hK | ⟨hK, h3⟩ | ⟨hK, h2'⟩) m V hV
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := four_suffice_small m V hV α h0 hc
      exact ⟨d, o, p, hp, by omega, hEF⟩
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := three_suffice_small m V hV α h0 h3
      exact ⟨d, o, p, hp, by omega, hEF⟩
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := two_suffice m V hV α h0 (by linarith) h2'
      exact ⟨d, o, p, hp, by omega, hEF⟩

end FourConv

end ConvertibleGoods
