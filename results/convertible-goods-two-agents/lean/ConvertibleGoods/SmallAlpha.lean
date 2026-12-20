import ConvertibleGoods.Headline

/-!
# Three conversions for small α

`three_suffice_small` (three conversions always suffice when `0 < α` and `α^3 + α^2 + 7α - 1 ≥ 0`), the instance `V4 α` with `needs_four`, `threshold3` (three conversions always suffice iff `α^3 + α^2 + 7α - 1 ≥ 0`, for every `0 < α`) and `worst_case_small` (the exact worst case for `α₃ ≤ α < 1/2`), with the helpers `cut_choose` (cut and choose for any number of conversions), `ef_identical` and `core3`. The proof text is that of the single file compiled in runs 50550996957 and 50569583528, with the namespace renamed.
-/

open Finset

namespace ConvertibleGoods

/-! ## Three conversions down to `α₃ ≈ 0.13968`, the real root of `α^3 + α^2 + 7α - 1`

Added December 19, 2026.

`Good3 α S v M`: at most three conversions, AND the converted value is at least `3/4 · M` (`M` = the largest value).
This stronger statement survives three reductions: merging the smallest good into the largest (`merge3`), setting
aside a signed set of non-maximal goods whose signed sum is at most `α · 3/4 · M` (`drop3`), and, for seven or more
goods, a pigeonhole on the 64 subset sums of six goods that produces such a set (`bucket`; the subset-sum
cancellation idea is the one alvinhhh/solved-conjectures uses for the asymptotics). What is left is an irreducible list
of 4, 5 or 6 goods (`base4'`, `base5'`, `base6'`). The cubic enters only in `base4'` (`quartic_contra`).

Lower bound: `V4 α = (4, α^2 + 3, 2α + 2, (5 + α + 3α^2 - α^3)/4)` needs four conversions whenever
`α^3 + α^2 + 7α - 1 < 0` (`needs_four`). -/

section SmallAlpha

variable {ι : Type*} [DecidableEq ι]

/-- At most three conversions, converted value at least `3/4 · M`. -/
def Good3 (α : ℝ) (S : Finset ι) (v : ι → ℝ) (M : ℝ) : Prop :=
  ∃ D ⊆ S, D.card ≤ 3 ∧ 3 / 4 * M ≤ ∑ i ∈ D, v i ∧ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    |∑ i ∈ S \ D, s i * v i| ≤ α * ∑ i ∈ D, v i

lemma good3_goodK (α M : ℝ) (S : Finset ι) (v : ι → ℝ) (h : Good3 α S v M) : GoodK α 3 S v := by
  obtain ⟨D, hD, hc, -, s, hs, hb⟩ := h
  exact ⟨D, hD, hc, s, hs, hb⟩

lemma good3_of (α M : ℝ) (S D : Finset ι) (v s : ι → ℝ) (hDS : D ⊆ S) (hc : D.card ≤ 3)
    (hM : 3 / 4 * M ≤ ∑ i ∈ D, v i) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : |∑ i ∈ S, s i * v i - ∑ i ∈ D, s i * v i| ≤ α * ∑ i ∈ D, v i) : Good3 α S v M :=
  ⟨D, hDS, hc, hM, s, hs, by rwa [sum_sdiff_eq_sub hDS]⟩

lemma pick_abs (g δ : ℝ) : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ |g + τ * δ| ≤ max |g| |δ| := by
  rcases le_total 0 g with hg | hg <;> rcases le_total 0 δ with hd | hd
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg hg, abs_of_nonneg hd, abs_le]
    constructor <;> linarith [le_max_left g δ, le_max_right g δ]
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonneg hg, abs_of_nonpos hd, abs_le]
    constructor <;> linarith [le_max_left g (-δ), le_max_right g (-δ)]
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonpos hg, abs_of_nonneg hd, abs_le]
    constructor <;> linarith [le_max_left (-g) δ, le_max_right (-g) δ]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_nonpos hg, abs_of_nonpos hd, abs_le]
    constructor <;> linarith [le_max_left (-g) (-δ), le_max_right (-g) (-δ)]

/-- Set aside a signed set `Q` of goods (none of them in the converted set of the rest) whose signed sum is at most
`α · 3/4 · M` in absolute value. -/
lemma drop3 (α M : ℝ) (hα : 0 ≤ α) (S Q : Finset ι) (v : ι → ℝ) (hQS : Q ⊆ S)
    (σ : ι → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hQ : |∑ i ∈ Q, σ i * v i| ≤ α * (3 / 4 * M)) (hG : Good3 α (S \ Q) v M) : Good3 α S v M := by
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

/-- Merge the smallest non-maximal good `iy` into the largest `ia` when `(1 - 2α)·v(iy) ≤ α·v(ia)`. -/
lemma merge3 (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (ia iy : ι) (hia : ia ∈ S) (hiy : iy ∈ S) (hne : iy ≠ ia) (hmin : ∀ u ∈ S, v iy ≤ v u)
    (hR : (1 - 2 * α) * v iy ≤ α * v ia)
    (hG : Good3 α (S.erase iy) (fun j => v j + if j = ia then v iy else 0)
      (v ia + if ia = ia then v iy else 0)) : Good3 α S v (v ia) := by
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
    by_cases hc2 : D.card ≤ 2
    · refine ⟨insert iy D, insert_subset hiy hDS', (card_insert_le _ _).trans (by omega), ?_, s, hs, ?_⟩
      · rw [sum_insert hiyD]; linarith
      · have hset : S \ insert iy D = (S.erase iy) \ D := by
          ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
        rw [hset, sum_insert hiyD]
        linarith [hg]
    · have hcard : (D.erase ia).card = 2 := by rw [card_erase_of_mem hiaD]; omega
      obtain ⟨u, w, huw, hu⟩ := card_eq_two.mp hcard
      have huD : u ∈ D.erase ia := by rw [hu]; simp
      have hwD : w ∈ D.erase ia := by rw [hu]; simp
      have huS : u ∈ S := hDS' (mem_of_mem_erase huD)
      have hwS : w ∈ S := hDS' (mem_of_mem_erase hwD)
      have hsumD2 : ∑ j ∈ D, v j = v ia + (v u + v w) := by
        rw [← add_sum_erase D v hiaD, hu, sum_pair huw]
      set g := ∑ j ∈ (S.erase iy) \ D, s j * v j with hgdef
      obtain ⟨σ, hσ, hσb⟩ := pick g (v iy) hy0
      refine ⟨D, hDS', hDc, ?_, fun i => if i = iy then σ else s i, ?_, ?_⟩
      · rw [hsumD2]; linarith [hv u huS, hv w hwS, hv ia hia]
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
        have e1 : |σ * v iy + g| = |g + σ * v iy| := by rw [add_comm]
        rw [e1]
        refine hσb.trans (max_le ?_ ?_)
        · rw [hsumD2] at hg
          nlinarith [mul_le_mul_of_nonneg_right hα1 hy0]
        · nlinarith [mul_le_mul_of_nonneg_left hyu hα0, mul_le_mul_of_nonneg_left hyw hα0]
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

/-- Pigeonhole on the 64 subset sums of six goods with values in `[0, M]`: if `6M < 63δ`, two distinct subsets have
sums less than `δ` apart, which gives a nonempty signed set with `|signed sum| ≤ δ`. -/
lemma bucket (T : Finset ι) (hT : T.card = 6) (v : ι → ℝ) (M δ : ℝ)
    (hv : ∀ i ∈ T, 0 ≤ v i ∧ v i ≤ M) (hδ : 0 < δ) (hMδ : 6 * M < 63 * δ) :
    ∃ Q ⊆ T, Q.Nonempty ∧ ∃ σ : ι → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ |∑ i ∈ Q, σ i * v i| ≤ δ := by
  have hsumT : ∑ i ∈ T, v i ≤ 6 * M := by
    have := sum_le_card_nsmul T v M (fun i hi => (hv i hi).2)
    rw [hT, nsmul_eq_mul] at this; push_cast at this; linarith
  have hnn : ∀ A ∈ T.powerset, 0 ≤ ∑ i ∈ A, v i := by
    intro A hA; rw [mem_powerset] at hA; exact sum_nonneg (fun i hi => (hv i (hA hi)).1)
  have hmaps : ∀ A ∈ T.powerset, (fun A : Finset ι => ⌊(∑ i ∈ A, v i) / δ⌋₊) A ∈ range 63 := by
    intro A hA
    have h0 := hnn A hA
    rw [mem_powerset] at hA
    simp only [mem_range]
    have h1 : ∑ i ∈ A, v i ≤ ∑ i ∈ T, v i :=
      sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => (hv i hi).1)
    have h2 : (∑ i ∈ A, v i) / δ < 63 := by rw [div_lt_iff₀ hδ]; linarith
    exact (Nat.floor_lt (div_nonneg h0 hδ.le)).mpr (by exact_mod_cast h2)
  have hcard : (range 63).card < T.powerset.card := by rw [card_range, card_powerset, hT]; norm_num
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

lemma sum6 (f : ι → ℝ) (a b c d e g : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hag : a ≠ g) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g) (hcd : c ≠ d) (hce : c ≠ e)
    (hcg : c ≠ g) (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    ∑ x ∈ ({a, b, c, d, e, g} : Finset ι), f x = f a + f b + f c + f d + f e + f g := by
  rw [sum_insert (by simp [hab, hac, had, hae, hag]), sum_insert (by simp [hbc, hbd, hbe, hbg]),
    sum_insert (by simp [hcd, hce, hcg]), sum_insert (by simp [hde, hdg]), sum_pair heg]; ring

/-- The tight case of four goods: failing `D = {b}`, `{a,b}`, `{a,d}`, `{a,b,c}` (with the signs below) forces
`α^3 + α^2 + 7α - 1 < 0`. -/
lemma quartic_contra (α a b c d : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 5) (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1)
    (hb : 0 ≤ b) (f5 : α * b < a - c - d) (f2 : α * (a + b) < c - d) (f3 : α * (a + d) < b - c)
    (f4 : α * (a + b + c) < d) : False := by
  have e1 : 0 < (1 - α) * a - 2 * d - 2 * α * b := by linarith
  have e2 : 0 < (1 - α) * b - 2 * α * a - (1 + α) * d := by linarith
  have e3 : 0 < (1 - α) * d - α * (1 + α) * (a + b) := by
    have := mul_lt_mul_of_pos_left f2 hα0
    nlinarith
  have h1a : 0 < 1 - α := by linarith
  have h1b : 0 < 1 + α := by linarith
  have P : 0 < (1 - 3 * α - α ^ 2 - α ^ 3) * b - (3 * α + α ^ 3) * a := by
    nlinarith [mul_pos h1a e2, mul_pos h1b e3]
  have Q : 0 < (1 - 4 * α - α ^ 2) * a - 4 * α * b := by
    nlinarith [mul_pos h1a e1, e3]
  have hA2 : 0 < 1 - 4 * α - α ^ 2 := by nlinarith
  have hA1 : 0 < 3 * α + α ^ 3 := by positivity
  have k := mul_nonneg (mul_nonneg (by nlinarith : (0 : ℝ) ≤ 1 - α ^ 2) hc) hb
  nlinarith [mul_pos hA2 P, mul_pos hA1 Q, k]

lemma h1395 (α : ℝ) (hα0 : 0 < α) (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) : 279 / 2000 ≤ α := by
  by_contra h; push_neg at h
  have a2 : α ^ 2 ≤ (279 / 2000) ^ 2 := by nlinarith
  have a3 : α ^ 3 ≤ (279 / 2000) ^ 3 := by nlinarith
  norm_num at a2 a3; linarith

set_option maxHeartbeats 4000000 in
lemma base4' (α : ℝ) (hα0 : 279 / 2000 ≤ α) (hα1 : α ≤ 1 / 5) (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) (v : ι → ℝ) (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h0 : 0 ≤ v d) :
    Good3 α {a, b, c, d} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  by_cases o1 : v c - v d ≤ α * (v a + v b)
  · refine good3_of α (v a) _ {a, b} v (fun x => if x = c then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hab]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair hab, sum_pair hab]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o1]
  by_cases o2 : v b - v c ≤ α * (v a + v d)
  · refine good3_of α (v a) _ {a, d} v (fun x => if x = b then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair had]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair had, sum_pair had]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o2]
  by_cases o3 : v d ≤ α * (v a + v b + v c)
  · refine good3_of α (v a) _ {a, b, c} v (fun x => if x = d then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a b c hab hac hbc]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o3]
  by_cases o4 : 3 / 4 * v a ≤ v b ∧ |v a - v c - v d| ≤ α * v b
  · refine good3_of α (v a) _ {b} v (fun x => if x = a then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp) (by rw [sum_singleton]; exact o4.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_singleton, sum_singleton]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v a - v c - v d| := by congr 1; ring
      _ ≤ _ := o4.2
  by_cases o5 : 3 / 4 * v a ≤ v c + v d ∧ v a - v b ≤ α * (v c + v d)
  · refine good3_of α (v a) _ {c, d} v (fun x => if x = a then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hcd]; exact o5.1) (fun i => by split_ifs <;> simp) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair hcd, sum_pair hcd]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o5.2]
  push_neg at o1 o2 o3 o4 o5
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 279 / 2000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  rcases lt_or_ge (v b) (3 / 4 * v a) with hb | hb
  · -- the case b < 3a/4 closes at the fixed rate 279/2000 (it is feasible only up to about 0.13919)
    have w1 := hw _ _ (by linarith) o1
    have w2 := hw _ _ (by linarith) o2
    have w3 := hw _ _ (by linarith) o3
    linarith
  · rcases lt_abs.mp (o4 hb) with f5 | f5
    · exact (quartic_contra α (v a) (v b) (v c) (v d) (by linarith) hα1 hc hnb f5 o1 o2 o3).elim
    · have f6 := o5 (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) hnb])
      have w1 := hw _ _ (by linarith) o1
      have w2 := hw _ _ (by linarith) o2
      have w5 := hw _ _ (by linarith) f5
      have w6 := hw _ _ (by linarith) f6
      linarith

lemma base5' (α : ℝ) (hα0 : 279 / 2000 ≤ α) (v : ι → ℝ) (a b c d e : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h0 : 0 ≤ v e) (hR : α * v a < (1 - 2 * α) * v e) :
    Good3 α {a, b, c, d, e} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  by_cases o1 : v d - v e ≤ α * (v a + v b + v c)
  · refine good3_of α (v a) _ {a, b, c} v (fun x => if x = d then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a b c hab hac hbc]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o1]
  by_cases o2 : v c - v d ≤ α * (v a + v b + v e)
  · refine good3_of α (v a) _ {a, b, e} v (fun x => if x = c then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a b e hab hae hbe]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a b e hab hae hbe, sum3 _ a b e hab hae hbe]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o2]
  by_cases o3 : v b - v c ≤ α * (v a + v d + v e)
  · refine good3_of α (v a) _ {a, d, e} v (fun x => if x = b then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a d e had hae hde]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum3 _ a d e had hae hde, sum3 _ a d e had hae hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm, hde, hde.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    rw [abs_le]; constructor <;> linarith [o3]
  push_neg at o1 o2 o3
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 279 / 2000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have w1 := hw _ _ (by linarith) o1
  have w2 := hw _ _ (by linarith) o2
  have w3 := hw _ _ (by linarith) o3
  have wR : 279 / 2000 * v a < (1 - 2 * (279 / 2000)) * v e := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  linarith

set_option maxHeartbeats 4000000 in
lemma base6' (α : ℝ) (hα0 : 279 / 2000 ≤ α) (v : ι → ℝ) (a b c d e f : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h4 : v e ≤ v d) (h5 : v f ≤ v e) (h0 : 0 ≤ v f) (hR : α * v a < (1 - 2 * α) * v f) :
    Good3 α {a, b, c, d, e, f} v (v a) := by
  have hna : 0 ≤ v a := by linarith
  have hnb : 0 ≤ v b := by linarith
  have hnc : 0 ≤ v c := by linarith
  have hnd : 0 ≤ v d := by linarith
  have hne : 0 ≤ v e := by linarith
  by_cases o1 : |v c - v d - v e + v f| ≤ α * (v a + v b)
  · refine good3_of α (v a) _ {a, b} v (fun x => if x = c ∨ x = f then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hab]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair hab, sum_pair hab]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v c - v d - v e + v f| := by congr 1; ring
      _ ≤ _ := o1
  by_cases o2 : |v b - v c - v d + v f| ≤ α * (v a + v e)
  · refine good3_of α (v a) _ {a, e} v (fun x => if x = b ∨ x = f then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair hae]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair hae, sum_pair hae]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v d + v f| := by congr 1; ring
      _ ≤ _ := o2
  by_cases o3 : |v b - v c - v d + v e| ≤ α * (v a + v f)
  · refine good3_of α (v a) _ {a, f} v (fun x => if x = b ∨ x = e then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (by rw [sum_pair haf]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum_pair haf, sum_pair haf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v d + v e| := by congr 1; ring
      _ ≤ _ := o3
  by_cases o4 : |v d - v e - v f| ≤ α * (v a + v b + v c)
  · refine good3_of α (v a) _ {a, b, c} v (fun x => if x = d then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a b c hab hac hbc]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a b c hab hac hbc, sum3 _ a b c hab hac hbc]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v d - v e - v f| := by congr 1; ring
      _ ≤ _ := o4
  by_cases o5 : |v b - v d - v e| ≤ α * (v a + v c + v f)
  · refine good3_of α (v a) _ {a, c, f} v (fun x => if x = b then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a c f hac haf hcf]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a c f hac haf hcf, sum3 _ a c f hac haf hcf]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v d - v e| := by congr 1; ring
      _ ≤ _ := o5
  by_cases o6 : |v b - v c - v f| ≤ α * (v a + v d + v e)
  · refine good3_of α (v a) _ {a, d, e} v (fun x => if x = b then 1 else -1)
      (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      card_le_three (by rw [sum3 _ a d e had hae hde]; linarith) (fun i => by split_ifs <;> simp) ?_
    rw [sum6 _ a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef, sum3 _ a d e had hae hde, sum3 _ a d e had hae hde]
    simp only [hab, hab.symm, hac, hac.symm, had, had.symm, hae, hae.symm, haf, haf.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hbf, hbf.symm, hcd, hcd.symm, hce, hce.symm, hcf, hcf.symm, hde, hde.symm, hdf, hdf.symm, hef, hef.symm, eq_self_iff_true, true_or, or_true, false_or, or_false, if_true,
      if_false, ↓reduceIte]
    calc _ = |v b - v c - v f| := by congr 1; ring
      _ ≤ _ := o6
  push_neg at o1 o2 o3 o4 o5 o6
  have hw : ∀ X Y : ℝ, 0 ≤ X → α * X < Y → 279 / 2000 * X < Y := fun X Y hX h =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hα0 hX) h
  have w1 := hw _ _ (by linarith) o1
  have w2 := hw _ _ (by linarith) o2
  have w3 := hw _ _ (by linarith) o3
  have w4 := hw _ _ (by linarith) o4
  have w5 := hw _ _ (by linarith) o5
  have w6 := hw _ _ (by linarith) o6
  have wR : 279 / 2000 * v a < (1 - 2 * (279 / 2000)) * v f := by
    nlinarith [mul_le_mul_of_nonneg_right hα0 hna, mul_le_mul_of_nonneg_right hα0 h0]
  rcases lt_abs.mp w1 with w1 | w1 <;> rcases lt_abs.mp w2 with w2 | w2 <;>
  rcases lt_abs.mp w3 with w3 | w3 <;> rcases lt_abs.mp w4 with w4 | w4 <;>
  rcases lt_abs.mp w5 with w5 | w5 <;> rcases lt_abs.mp w6 with w6 | w6 <;> linarith

/-- The combinatorial core for three conversions: if `0 < α ≤ 1/5` and `α^3 + α^2 + 7α - 1 ≥ 0`, every finite list of
nonnegative values (with a largest element `ia`) can be split with at most three conversions, converting value at
least `3/4 · v(ia)`. -/
theorem core3 (α : ℝ) (hα1 : α ≤ 1 / 5) (hα0 : 0 < α) (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) :
    ∀ n : ℕ, ∀ (S : Finset ι) (v : ι → ℝ), S.card = n → (∀ i ∈ S, 0 ≤ v i) →
      ∀ ia ∈ S, (∀ i ∈ S, v i ≤ v ia) → Good3 α S v (v ia) := by
  have hα' := h1395 α hα0 hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v hS hv ia hia hmax
  by_cases hsmall : n ≤ 3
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
  by_cases hR1 : (1 - 2 * α) * v iy ≤ α * v ia
  · apply merge3 α hα0.le (by linarith) S v hv ia iy hia hiy hne hmin hR1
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
  by_cases h7 : 7 ≤ n
  · by_cases hva : v ia = 0
    · have hz : ∀ i ∈ S, v i = 0 := fun i hi => le_antisymm (by linarith [hmax i hi]) (hv i hi)
      refine ⟨∅, empty_subset _, by simp, by simp [hva], fun _ => 1, fun _ => Or.inl rfl, ?_⟩
      rw [sum_eq_zero (fun i hi => by rw [hz i (mem_sdiff.mp hi).1, mul_zero])]
      simp
    have hva' : 0 < v ia := lt_of_le_of_ne (hv ia hia) (Ne.symm hva)
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 6 ≤ (S.erase ia).card by
      rw [card_erase_of_mem hia]; omega)
    obtain ⟨Q, hQT, hQne, σ, hσ, hQ⟩ := bucket T hTc v (v ia) (α * (3 / 4 * v ia))
      (fun i hi => ⟨hv i (mem_of_mem_erase (hTS hi)), hmax i (mem_of_mem_erase (hTS hi))⟩)
      (by positivity) (by nlinarith [mul_pos hva' (show (0 : ℝ) < 189 / 4 * α - 6 by linarith)])
    have hQS : Q ⊆ S := fun x hx => mem_of_mem_erase (hTS (hQT hx))
    have hiaQ : ia ∉ Q := fun h => by simpa using hTS (hQT h)
    apply drop3 α (v ia) hα0.le S Q v hQS σ hσ hQ
    exact ih (S \ Q).card (by rw [← hS]; exact card_lt_card (sdiff_ssubset hQS hQne)) (S \ Q) v rfl
      (fun i hi => hv i (mem_sdiff.mp hi).1) ia (mem_sdiff.mpr ⟨hia, hiaQ⟩)
      (fun i hi => hmax i (mem_sdiff.mp hi).1)
  push_neg at h7
  obtain ⟨b, hb, hmb, hS2⟩ := peel v (S.erase ia) (n - 2) (by rw [card_erase_of_mem hia]; omega)
  obtain ⟨c, hc', hmc, hS3⟩ := peel v ((S.erase ia).erase b) (n - 3) (by omega)
  obtain ⟨d, hd', hmd, hS4⟩ := peel v (((S.erase ia).erase b).erase c) (n - 4) (by omega)
  have hb' := hb; have hc'' := hc'; have hd'' := hd'
  simp only [mem_erase] at hb' hc'' hd''
  have hab : ia ≠ b := fun h => hb'.1 h.symm
  have hac : ia ≠ c := fun h => hc''.2.1 h.symm
  have hbc : b ≠ c := fun h => hc''.1 h.symm
  have had : ia ≠ d := fun h => hd''.2.2.1 h.symm
  have hbd : b ≠ d := fun h => hd''.2.1 h.symm
  have hcd : c ≠ d := fun h => hd''.1 h.symm
  have hvb : v b ≤ v ia := hmax b hb'.2
  have hvc : v c ≤ v b := hmb c (mem_of_mem_erase hc')
  have hvd : v d ≤ v c := hmc d (mem_of_mem_erase hd')
  have hSd := hd''.2.2.2
  rcases (by omega : n = 4 ∨ 5 ≤ n) with h4 | h5n
  · have hd1 : (((S.erase ia).erase b).erase c).erase d = ∅ := by
      rw [← card_eq_zero, hS4]; omega
    have hSeq : S = {ia, b, c, d} := by
      rw [← insert_erase hia, ← insert_erase hb, ← insert_erase hc', ← insert_erase hd', hd1, insert_empty]
    rw [hSeq]
    exact base4' α hα' hα1 hc v ia b c d hab hac had hbc hbd hcd hvb hvc hvd (hv d hSd)
  obtain ⟨e, he', hme, hS5⟩ := peel v ((((S.erase ia).erase b).erase c).erase d) (n - 5) (by omega)
  have he'' := he'
  simp only [mem_erase] at he''
  have hae : ia ≠ e := fun h => he''.2.2.2.1 h.symm
  have hbe : b ≠ e := fun h => he''.2.2.1 h.symm
  have hce : c ≠ e := fun h => he''.2.1 h.symm
  have hde : d ≠ e := fun h => he''.1 h.symm
  have hve : v e ≤ v d := hmd e (mem_of_mem_erase he')
  have hSe := he''.2.2.2.2
  have hRe : α * v ia < (1 - 2 * α) * v e := by
    have := mul_le_mul_of_nonneg_left (hmin e hSe) (by linarith : (0 : ℝ) ≤ 1 - 2 * α)
    linarith
  rcases (by omega : n = 5 ∨ n = 6) with h5 | h6
  · have he1 : ((((S.erase ia).erase b).erase c).erase d).erase e = ∅ := by
      rw [← card_eq_zero, hS5]; omega
    have hSeq : S = {ia, b, c, d, e} := by
      rw [← insert_erase hia, ← insert_erase hb, ← insert_erase hc', ← insert_erase hd', ← insert_erase he',
        he1, insert_empty]
    rw [hSeq]
    exact base5' α hα' v ia b c d e hab hac had hae hbc hbd hbe hcd hce hde hvb hvc hvd hve (hv e hSe) hRe
  obtain ⟨f, hf', hmf, hS6⟩ :=
    peel v (((((S.erase ia).erase b).erase c).erase d).erase e) (n - 6) (by omega)
  have hf'' := hf'
  simp only [mem_erase] at hf''
  have haf : ia ≠ f := fun h => hf''.2.2.2.2.1 h.symm
  have hbf : b ≠ f := fun h => hf''.2.2.2.1 h.symm
  have hcf : c ≠ f := fun h => hf''.2.2.1 h.symm
  have hdf : d ≠ f := fun h => hf''.2.1 h.symm
  have hef : e ≠ f := fun h => hf''.1 h.symm
  have hvf : v f ≤ v e := hme f (mem_of_mem_erase hf')
  have hSf := hf''.2.2.2.2.2
  have hRf : α * v ia < (1 - 2 * α) * v f := by
    have := mul_le_mul_of_nonneg_left (hmin f hSf) (by linarith : (0 : ℝ) ≤ 1 - 2 * α)
    linarith
  have hf1 : (((((S.erase ia).erase b).erase c).erase d).erase e).erase f = ∅ := by
    rw [← card_eq_zero, hS6]; omega
  have hSeq : S = {ia, b, c, d, e, f} := by
    rw [← insert_erase hia, ← insert_erase hb, ← insert_erase hc', ← insert_erase hd', ← insert_erase he',
      ← insert_erase hf', hf1, insert_empty]
  rw [hSeq]
  exact base6' α hα' v ia b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
    hvb hvc hvd hve hvf (hv f hSf) hRf

/-- Cut and choose, factored out of `k_suffice`: a `K`-split of agent `true`'s valuation gives an envy-free
allocation with at most `K` conversions. -/
theorem cut_choose (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α) (K : ℕ)
    (hGood : GoodK α K (univ : Finset (Fin m)) (V true)) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p := by
  obtain ⟨D, -, hDc, s, hs, hg⟩ := hGood
  set W := ∑ i ∈ D, V true i with hW
  set G := ∑ i ∈ univ \ D, s i * V true i with hG
  have hW0 : 0 ≤ W := sum_nonneg (fun i _ => hV true i)
  set p0 : ℝ := 1 / 2 - G / (2 * α * W) with hp0
  let d : Fin m → Bool := fun i => decide (i ∈ D)
  let o : Fin m → Bool := fun i => decide (s i = 1)
  let p : Fin m → ℝ := fun _ => p0
  have hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1 := by
    intro g
    rcases hW0.eq_or_lt with h | h
    · have : G / (2 * α * W) = 0 := by rw [← h]; simp
      simp only [p, hp0, this]; constructor <;> norm_num
    · have hb : |G / (2 * α * W)| ≤ 1 / 2 := by
        have hpos : 0 < 2 * α * W := mul_pos (mul_pos two_pos hα0) h
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; linarith
      rw [abs_le] at hb
      simp only [p, hp0]; constructor <;> linarith [hb.1, hb.2]
  have hcard : (univ.filter (fun g => d g = true)).card ≤ K := by
    have : univ.filter (fun g => d g = true) = D := by ext g; simp [d]
    rw [this]; exact hDc
  have hsplit : ∀ f h : Fin m → ℝ, ∑ g, (if g ∈ D then f g else h g) = ∑ g ∈ D, f g + ∑ g ∈ univ \ D, h g := by
    intro f h
    rw [← sum_sdiff (subset_univ D), add_comm]
    congr 1
    · apply sum_congr rfl; intro g hg; simp [hg]
    · apply sum_congr rfl; intro g hg; simp only [mem_sdiff] at hg; simp [hg.2]
  have hdiff : bundleVal α V d o p true true - bundleVal α V d o p true false
      = ∑ g, (if g ∈ D then α * V true g * (2 * p0 - 1) else s g * V true g) := by
    unfold bundleVal
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hgD : g ∈ D
    · simp [d, p, hgD, share]; ring
    · rcases hs g with h | h
      · simp [d, o, p, hgD, h]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp [d, o, p, hgD, h, this]
  have hcut : bundleVal α V d o p true true = bundleVal α V d o p true false := by
    have h0 : ∑ g, (if g ∈ D then α * V true g * (2 * p0 - 1) else s g * V true g) = 0 := by
      rw [hsplit]
      have e : ∑ g ∈ D, α * V true g * (2 * p0 - 1) = α * (2 * p0 - 1) * W := by
        rw [hW, mul_sum]; apply sum_congr rfl; intro g _; ring
      rw [e, ← hG]
      rcases hW0.eq_or_lt with h | h
      · rw [← h] at hg ⊢
        simp only [mul_zero, abs_nonpos_iff] at hg
        rw [hg]; ring
      · have hWne : W ≠ 0 := ne_of_gt h
        have hαne : α ≠ 0 := ne_of_gt hα0
        rw [hp0]; field_simp; ring
    linarith [hdiff, h0]
  by_cases hch : bundleVal α V d o p false true ≤ bundleVal α V d o p false false
  · refine ⟨d, o, p, hp, hcard, ?_⟩
    intro i j
    cases i <;> cases j
    · exact le_rfl
    · exact hch
    · exact hcut.symm.le
    · exact le_rfl
  · push_neg at hch
    refine ⟨d, fun g => !o g, fun g => 1 - p g,
      fun g => ⟨by show 0 ≤ 1 - p g; linarith [(hp g).2], by show 1 - p g ≤ 1; linarith [(hp g).1]⟩,
      hcard, ?_⟩
    intro i j
    rw [swap_val, swap_val]
    cases i <;> cases j
    · exact le_rfl
    · exact hch.le
    · exact hcut.le
    · exact le_rfl

/-- **Three conversions suffice** for two agents whenever `0 < α` and `α^3 + α^2 + 7α - 1 ≥ 0` (that is,
`α ≥ α₃ ≈ 0.13968`). Any number of goods, any nonnegative valuations. -/
theorem three_suffice_small (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α)
    (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p := by
  by_cases h5 : 1 / 5 ≤ α
  · exact three_conv m V hV α h5
  push_neg at h5
  apply cut_choose m V hV α hα0 3
  rcases (univ : Finset (Fin m)).eq_empty_or_nonempty with he | hne
  · exact ⟨∅, empty_subset _, by simp, fun _ => 1, fun _ => Or.inl rfl, by simp [he]⟩
  · obtain ⟨ia, hia, hmax⟩ := (univ : Finset (Fin m)).exists_max_image (V true) hne
    exact good3_goodK α _ _ _
      (core3 α h5.le hα0 hc _ univ (V true) rfl (fun i _ => hV true i) ia hia hmax)

/-- With identical valuations `v`, an envy-free allocation balances the two bundles exactly, so the signed sum of the
unconverted goods is at most `α` times the converted value. -/
lemma ef_identical {m : ℕ} (α : ℝ) (hα : 0 ≤ α) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (d o : Fin m → Bool) (p : Fin m → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hEF : EF α (fun _ => v) d o p) :
    |∑ g, (if d g = true then 0 else (if o g = true then 1 else -1) * v g)|
      ≤ α * ∑ g, (if d g = true then v g else 0) := by
  have h1 := hEF true false
  have h2 := hEF false true
  have hsame : ∀ j, bundleVal α (fun _ => v) d o p false j = bundleVal α (fun _ => v) d o p true j :=
    fun j => rfl
  rw [hsame, hsame] at h2
  have heq : bundleVal α (fun _ => v) d o p true true - bundleVal α (fun _ => v) d o p true false = 0 := by
    linarith
  have hdiff : bundleVal α (fun _ => v) d o p true true - bundleVal α (fun _ => v) d o p true false
      = ∑ g, ((if d g = true then 0 else (if o g = true then 1 else -1) * v g)
              + (if d g = true then α * v g * (2 * p g - 1) else 0)) := by
    unfold bundleVal
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro g _
    cases hd : d g <;> cases ho : o g <;> simp [share] <;> ring
  have key : ∑ g, (if d g = true then 0 else (if o g = true then 1 else -1) * v g)
      = - ∑ g, (if d g = true then α * v g * (2 * p g - 1) else 0) := by
    rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib, ← hdiff]; exact heq
  rw [key, abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro g _
  cases hd : d g
  · simp
  · rw [if_pos rfl, if_pos rfl]
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (hv g)]
    have h21 : |2 * p g - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hp g).1, (hp g).2]
    have := mul_le_mul_of_nonneg_left h21 (mul_nonneg hα (hv g))
    linarith

/-- The witness for four conversions: identical valuations `(4, α^2 + 3, 2α + 2, (5 + α + 3α^2 - α^3)/4)`. -/
noncomputable def V4 (α : ℝ) : Bool → Fin 4 → ℝ :=
  fun _ g => ![4, α ^ 2 + 3, 2 * α + 2, (5 + α + 3 * α ^ 2 - α ^ 3) / 4] g

set_option maxHeartbeats 8000000 in
/-- For every `0 < α` with `α^3 + α^2 + 7α - 1 < 0` (that is, `α < α₃`), every allocation of `V4 α` converting at
most three goods fails envy-freeness. -/
theorem needs_four (α : ℝ) (hα : 0 < α) (hp : α ^ 3 + α ^ 2 + 7 * α - 1 < 0)
    (d o : Fin 4 → Bool) (p : Fin 4 → ℝ) (hp01 : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 3) : ¬ EF α (V4 α) d o p := by
  intro hEF
  have h17 : α < 1 / 7 := by nlinarith [pow_pos hα 2, pow_pos hα 3]
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true ∧ d 3 = true) := by
    rintro ⟨a, b, c, e⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c, e]
    rw [this] at hD; simp at hD
  have e0 : V4 α true 0 = 4 := rfl
  have e1 : V4 α true 1 = α ^ 2 + 3 := rfl
  have e2 : V4 α true 2 = 2 * α + 2 := rfl
  have e3 : V4 α true 3 = (5 + α + 3 * α ^ 2 - α ^ 3) / 4 := rfl
  have hnn : ∀ g, 0 ≤ V4 α true g := by
    intro g; fin_cases g
    · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, e0]; norm_num
    · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, e1]; positivity
    · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, e2]; linarith
    · rw [show ((⟨3, by norm_num⟩ : Fin 4)) = 3 from rfl, e3]; nlinarith [pow_pos hα 2, pow_pos hα 3]
  have h := ef_identical α hα.le (V4 α true) hnn d o p hp01 hEF
  have hx2 : α ^ 2 < 1 / 49 := by nlinarith
  have hx3 : α ^ 3 < 1 / 343 := by nlinarith [pow_pos hα 2]
  have hx2p := pow_pos hα 2
  have hx3p := pow_pos hα 3
  have hx4p := pow_pos hα 4
  have hx4 : α ^ 4 < 1 / 2401 := by nlinarith
  have hq : 0 < (α - 4) * (α ^ 3 + α ^ 2 + 7 * α - 1) := mul_pos_of_neg_of_neg (by linarith) hp
  rw [Fin.sum_univ_four, Fin.sum_univ_four, e0, e1, e2, e3] at h
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;> cases hd3 : d 3 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;> cases ho3 : o 3 <;>
  simp only [hd0, hd1, hd2, hd3, ho0, ho1, ho2, ho3, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h hall <;>
  first
  | (simp at hall; done)
  | (rw [abs_le] at h; obtain ⟨h1, h2⟩ := h
     first
     | linarith [hp, hq, hx2, hx3, hx4, hx2p, hx3p, hx4p, h17, hα]
     | nlinarith [hp, hq, hx2, hx3, hx4, hx2p, hx3p, hx4p, h17, hα])

/-- **The exact threshold for three conversions**: for `0 < α`, every two-agent instance (any `m`, nonnegative
valuations) has an envy-free allocation converting at most three goods iff `α^3 + α^2 + 7α - 1 ≥ 0`. -/
theorem threshold3 (α : ℝ) (h0 : 0 < α) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p)
    ↔ 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1 := by
  constructor
  · intro hall
    by_contra hneg
    push_neg at hneg
    have h17 : α < 1 / 7 := by nlinarith [pow_pos h0 2, pow_pos h0 3]
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 4 (V4 α) (by
      intro i g; fin_cases g <;> simp [V4] <;> nlinarith [pow_pos h0 2, pow_pos h0 3])
    exact needs_four α h0 hneg d o p hp hD hEF
  · intro hc m V hV
    exact three_suffice_small m V hV α h0 hc

/-- **Exact two-agent worst case** for `α₃ ≤ α < 1/2` (extends `worst_case_exact` from `[1/5, 1/2)`):
"every instance has an envy-free allocation with at most `K` conversions" holds iff `K ≥ 3`, or `K ≥ 2` and
`α^3 + α^2 + 3α - 1 ≥ 0`. So the worst case is exactly 3 on `[α₃, t)`. -/
theorem worst_case_small (α : ℝ) (h0 : 0 < α) (h2 : α < 1 / 2) (hc : 0 ≤ α ^ 3 + α ^ 2 + 7 * α - 1) (K : ℕ) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p)
    ↔ (3 ≤ K ∨ (2 ≤ K ∧ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)) := by
  constructor
  · intro hall
    by_cases hK3 : 3 ≤ K
    · exact Or.inl hK3
    right
    have hK2 : 2 ≤ K := by
      by_contra hlt
      obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 2 V2 (by intro i g; fin_cases g <;> norm_num [V2])
      exact needs_two α h0 h2 d o p hp (by omega) hEF
    refine ⟨hK2, ?_⟩
    rw [← threshold α h0 (by linarith)]
    intro m V hV
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall m V hV
    exact ⟨d, o, p, hp, by omega, hEF⟩
  · rintro (hK | ⟨hK, hc2⟩) m V hV
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := three_suffice_small m V hV α h0 hc
      exact ⟨d, o, p, hp, by omega, hEF⟩
    · obtain ⟨d, o, p, hp, hD, hEF⟩ := two_suffice m V hV α h0 (by linarith) hc2
      exact ⟨d, o, p, hp, by omega, hEF⟩

end SmallAlpha

end ConvertibleGoods
