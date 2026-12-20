import ConvertibleGoods.Model

/-!
# The combinatorial core: identical valuations, at most two conversions

`Good α S v`: some `D ⊆ S` with `|D| ≤ 2` and signs `±1` on `S \ D` whose signed sum is at most `α · v(D)` in absolute value. `core`: if `0 < α ≤ 1` and `α^3 + α^2 + 3α - 1 ≥ 0`, every finite family of nonnegative values is `Good`, by strong induction (merge and pair reductions, then the irreducible cases with 3, 4 and 5 items).
-/

open Finset

namespace ConvertibleGoods

/-! ## The combinatorial core: identical valuations -/

section Core

variable {ι : Type*} [DecidableEq ι]

/-- `S` (values `v`) can be split with at most two conversions: some `D ⊆ S`, `|D| ≤ 2`, and signs `s = ±1` on the
rest whose signed sum is at most `α · v(D)` in absolute value. -/
def Good (α : ℝ) (S : Finset ι) (v : ι → ℝ) : Prop :=
  ∃ D ⊆ S, D.card ≤ 2 ∧ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    |∑ i ∈ S \ D, s i * v i| ≤ α * ∑ i ∈ D, v i

lemma pick (g y : ℝ) (hy : 0 ≤ y) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |g + σ * y| ≤ max (|g| - y) y := by
  have h1 := le_max_left (|g| - y) y
  have h2 := le_max_right (|g| - y) y
  rcases le_total 0 g with hg | hg
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg hg] at h1 h2 ⊢
    rw [abs_le]; constructor <;> linarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonpos hg] at h1 h2 ⊢
    rw [abs_le]; constructor <;> linarith

lemma good_small (α : ℝ) (hα : 0 ≤ α) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (h : S.card ≤ 2) : Good α S v :=
  ⟨S, subset_refl _, h, fun _ => 1, fun _ => Or.inl rfl, by
    simp only [sdiff_self, sum_empty, abs_zero]; exact mul_nonneg hα (sum_nonneg hv)⟩

lemma good_of (α : ℝ) (S D : Finset ι) (v s : ι → ℝ) (hDS : D ⊆ S) (hc : D.card ≤ 2)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : |∑ i ∈ S, s i * v i - ∑ i ∈ D, s i * v i| ≤ α * ∑ i ∈ D, v i) : Good α S v :=
  ⟨D, hDS, hc, s, hs, by rwa [sum_sdiff_eq_sub hDS]⟩

/-- Reduction R1: merge the smallest item `iy` into the largest `ia` when `(1-α)·v(iy) ≤ α·v(ia)`. -/
lemma merge (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (ia iy : ι) (hia : ia ∈ S) (hiy : iy ∈ S) (hne : iy ≠ ia) (hmin : ∀ u ∈ S, v iy ≤ v u)
    (hR : (1 - α) * v iy ≤ α * v ia)
    (hG : Good α (S.erase iy) (fun j => v j + if j = ia then v iy else 0)) : Good α S v := by
  obtain ⟨D, hDS, hDc, s, hs, hg⟩ := hG
  beta_reduce at hg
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
    by_cases hc1 : D.card ≤ 1
    · refine ⟨insert iy D, insert_subset hiy hDS', (card_insert_le _ _).trans (by omega), s, hs, ?_⟩
      have hset : S \ insert iy D = (S.erase iy) \ D := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
      rw [hset, sum_insert hiyD]
      linarith [hg]
    · have hcard : (D.erase ia).card = 1 := by rw [card_erase_of_mem hiaD]; omega
      obtain ⟨u, hu⟩ := card_eq_one.mp hcard
      have huD : u ∈ D.erase ia := by rw [hu]; exact mem_singleton_self u
      have huS : u ∈ S := hDS' (mem_of_mem_erase huD)
      have hsumD2 : ∑ j ∈ D, v j = v ia + v u := by
        rw [← add_sum_erase D v hiaD, hu, sum_singleton]
      set g := ∑ j ∈ (S.erase iy) \ D, s j * v j with hgdef
      obtain ⟨σ, hσ, hσb⟩ := pick g (v iy) hy0
      refine ⟨D, hDS', hDc, fun i => if i = iy then σ else s i, ?_, ?_⟩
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
        have e1 : |σ * v iy + g| = |g + σ * v iy| := by rw [add_comm]
        rw [e1]
        refine hσb.trans (max_le ?_ ?_)
        · rw [hsumD2] at hg
          nlinarith [mul_le_mul_of_nonneg_right hα1 hy0]
        · nlinarith [mul_le_mul_of_nonneg_left hyu hα0]
  · have hia' : ia ∈ (S.erase iy) \ D := by simp [hiaD, hia, hne.symm]
    rw [hsum_w, if_pos hia', hsumD, if_neg hiaD, add_zero] at hg
    refine ⟨D, hDS', hDc, fun i => if i = iy then s ia else s i, ?_, ?_⟩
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

/-- Reduction R2: two items `p, q` with `v p - v q ≤ α·v u` for every other item `u` go to opposite sides. -/
lemma pair (α : ℝ) (hα0 : 0 ≤ α) (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i)
    (p q : ι) (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hle : v q ≤ v p)
    (hclose : ∀ u ∈ S, u ≠ p → u ≠ q → v p - v q ≤ α * v u)
    (hG : Good α ((S.erase p).erase q) v) : Good α S v := by
  obtain ⟨D, hDS, hDc, s, hs, hg⟩ := hG
  have hpD : p ∉ D := fun h => by simpa using hDS h
  have hqD : q ∉ D := fun h => by simpa using hDS h
  have hDS' : D ⊆ S := hDS.trans ((erase_subset _ _).trans (erase_subset _ _))
  rcases D.eq_empty_or_nonempty with hD | ⟨u, hu⟩
  · subst hD
    refine ⟨{p, q}, insert_subset hp (singleton_subset_iff.mpr hq), (card_pair hne).le, s, hs, ?_⟩
    have hset : S \ {p, q} = (S.erase p).erase q \ ∅ := by
      rw [sdiff_empty]; ext x; simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]; tauto
    rw [hset]
    simp only [sum_empty, mul_zero] at hg
    rw [sum_pair hne]
    exact hg.trans (mul_nonneg hα0 (add_nonneg (hv p hp) (hv q hq)))
  · have huS2 := hDS hu
    simp only [mem_erase] at huS2
    obtain ⟨huq, hup, huS⟩ := huS2
    have hvD : ∀ i ∈ D, 0 ≤ v i := fun i hi => hv i (hDS' hi)
    have hδ : v p - v q ≤ α * ∑ i ∈ D, v i :=
      (hclose u huS hup huq).trans (mul_le_mul_of_nonneg_left (single_le_sum hvD hu) hα0)
    set g := ∑ i ∈ (S.erase p).erase q \ D, s i * v i with hgdef
    obtain ⟨σ, hσ, hσb⟩ := pick g (v p - v q) (by linarith)
    refine ⟨D, hDS', hDc, fun i => if i = p then σ else if i = q then -σ else s i, ?_, ?_⟩
    · intro i
      by_cases h1 : i = p
      · simp only [if_pos h1]; exact hσ
      · by_cases h2 : i = q
        · simp only [if_neg h1, if_pos h2]; rcases hσ with h | h <;> simp [h]
        · simp only [if_neg h1, if_neg h2]; exact hs i
    · beta_reduce
      have hpn : p ∉ insert q ((S.erase p).erase q \ D) := by
        simp [hne]
      have hqn : q ∉ (S.erase p).erase q \ D := by simp
      have hsplit : S \ D = insert p (insert q ((S.erase p).erase q \ D)) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨hx, hxD⟩
          by_cases h1 : x = p
          · exact Or.inl h1
          · by_cases h2 : x = q
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨⟨h2, h1, hx⟩, hxD⟩)
        · rintro (rfl | rfl | ⟨⟨_, _, hx⟩, hxD⟩)
          · exact ⟨hp, hpD⟩
          · exact ⟨hq, hqD⟩
          · exact ⟨hx, hxD⟩
      rw [hsplit, sum_insert hpn, sum_insert hqn, if_pos rfl, if_neg hne.symm, if_pos rfl]
      have hrest : ∑ i ∈ (S.erase p).erase q \ D,
          (if i = p then σ else if i = q then -σ else s i) * v i = g := by
        apply sum_congr rfl; intro i hi
        simp only [mem_sdiff, mem_erase] at hi
        simp [hi.1.1, hi.1.2.1]
      rw [hrest]
      have e1 : σ * v p + (-σ * v q + g) = g + σ * (v p - v q) := by ring
      rw [e1]
      refine hσb.trans (max_le ?_ hδ)
      have : 0 ≤ v p - v q := by linarith
      linarith

lemma sum3 (f : ι → ℝ) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x ∈ ({a, b, c} : Finset ι), f x = f a + f b + f c := by
  rw [sum_insert (by simp [hab, hac]), sum_pair hbc]; ring

lemma sum4 (f : ι → ℝ) (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ x ∈ ({a, b, c, d} : Finset ι), f x = f a + f b + f c + f d := by
  rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]), sum_pair hcd]; ring

lemma sum5 (f : ι → ℝ) (a b c d e : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∑ x ∈ ({a, b, c, d, e} : Finset ι), f x = f a + f b + f c + f d + f e := by
  rw [sum_insert (by simp [hab, hac, had, hae]), sum_insert (by simp [hbc, hbd, hbe]),
    sum_insert (by simp [hcd, hce]), sum_pair hde]; ring

/-- The algebra behind the cubic: these three strict inequalities are incompatible once `α ≥ t`. -/
lemma cubic_contra (α a b c d : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h1 : α * (a + b) < c - d) (h2 : α * (a + d) < b - c) (h3 : α * (c + d) < a - b) : False := by
  have e1 : 0 < b * (1 - α) - 2 * α * a - d * (1 + α) := by nlinarith
  have e2 : 0 < a * (1 - α ^ 2) - b * (1 + α ^ 2) - 2 * α * d := by
    nlinarith [mul_lt_mul_of_pos_left h1 hα0]
  have f1 := mul_pos (by positivity : (0 : ℝ) < 1 + α ^ 2) e1
  have f2 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - α) e2.le
  have f3 := mul_nonneg ha hc
  have f4 := mul_nonneg hd (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + α ^ 2) (by linarith : (0 : ℝ) ≤ 1 + α))
  have f5 := mul_nonneg hd (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * α) (by linarith : (0 : ℝ) ≤ 1 - α))
  nlinarith [f1, f2, f3, f4, f5]

lemma base3 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)
    (v : ι → ℝ) (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h0 : 0 ≤ v c) : Good α {a, b, c} v := by
  by_cases o1 : v b - v c ≤ α * v a
  · refine good_of α _ {a} v (fun x => if x = b then 1 else -1) (by simp) (by simp)
      (fun i => by by_cases h : i = b <;> simp [h]) ?_
    rw [sum3 _ a b c hab hac hbc, sum_singleton, sum_singleton]
    simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hab, if_neg hbc.symm]
    rw [abs_le]; constructor <;> linarith
  by_cases o2 : v a - v b ≤ α * v c
  · refine good_of α _ {c} v (fun x => if x = a then 1 else -1) (by simp) (by simp)
      (fun i => by by_cases h : i = a <;> simp [h]) ?_
    rw [sum3 _ a b c hab hac hbc, sum_singleton, sum_singleton]
    simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hab.symm, if_neg hac.symm]
    rw [abs_le]; constructor <;> linarith
  by_cases o3 : v c ≤ α * (v a + v b)
  · refine good_of α _ {a, b} v (fun _ => 1) (by intro x hx; simp at hx ⊢; tauto)
      ((card_insert_le _ _).trans (by simp)) (fun _ => Or.inl rfl) ?_
    rw [sum3 _ a b c hab hac hbc, sum_pair hab, sum_pair hab]
    simp only [one_mul]
    rw [abs_le]; constructor <;> linarith
  push_neg at o1 o2 o3
  exact (cubic_contra α (v a) (v b) (v c) 0 hα0 hα1 hc (by linarith) le_rfl
    (by linarith) (by linarith) (by linarith)).elim

lemma base4 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1)
    (v : ι → ℝ) (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : v b ≤ v a) (h2 : v c ≤ v b) (h3 : v d ≤ v c) (h0 : 0 ≤ v d) : Good α {a, b, c, d} v := by
  by_cases o1 : v c - v d ≤ α * (v a + v b)
  · refine good_of α _ {a, b} v (fun x => if x = c then 1 else -1)
      (by intro x hx; simp at hx ⊢; tauto) ((card_insert_le _ _).trans (by simp))
      (fun i => by by_cases h : i = c <;> simp [h]) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair hab, sum_pair hab]
    simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hac, if_neg hbc, if_neg hcd.symm]
    rw [abs_le]; constructor <;> linarith
  by_cases o2 : v b - v c ≤ α * (v a + v d)
  · refine good_of α _ {a, d} v (fun x => if x = b then 1 else -1)
      (by intro x hx; simp at hx ⊢; tauto) ((card_insert_le _ _).trans (by simp))
      (fun i => by by_cases h : i = b <;> simp [h]) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair had, sum_pair had]
    simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hab, if_neg hbc.symm, if_neg hbd.symm]
    rw [abs_le]; constructor <;> linarith
  by_cases o3 : v a - v b ≤ α * (v c + v d)
  · refine good_of α _ {c, d} v (fun x => if x = a then 1 else -1)
      (by intro x hx; simp at hx ⊢; tauto) ((card_insert_le _ _).trans (by simp))
      (fun i => by by_cases h : i = a <;> simp [h]) ?_
    rw [sum4 _ a b c d hab hac had hbc hbd hcd, sum_pair hcd, sum_pair hcd]
    simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hab.symm, if_neg hac.symm, if_neg had.symm]
    rw [abs_le]; constructor <;> linarith
  push_neg at o1 o2 o3
  exact (cubic_contra α (v a) (v b) (v c) (v d) hα0 hα1 hc (by linarith) h0 o1 o2 o3).elim

lemma base5 (α : ℝ) (hα0 : 0 < α) (h3 : 0 ≤ 3 * α ^ 2 + 3 * α - 1)
    (v : ι → ℝ) (a b c d e : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (y : ℝ) (hy0 : 0 ≤ y) (hye : y ≤ v e) (hR : α * v a < (1 - α) * y)
    (g1 : α * y < v a - v b) (g2 : α * y < v b - v c) (g3 : α * y < v c - v d)
    (g4 : α * y < v d - v e) : Good α {a, b, c, d, e} v := by
  refine good_of α _ {a} v (fun x => if x = b then 1 else if x = e then 1 else -1) (by simp) (by simp)
    (fun i => by by_cases h : i = b <;> by_cases h' : i = e <;> simp [h, h']) ?_
  rw [sum5 _ a b c d e hab hac had hae hbc hbd hbe hcd hce hde, sum_singleton, sum_singleton]
  simp only [eq_self_iff_true, if_true, ↓reduceIte, if_neg hab, if_neg hae, if_neg hbc.symm, if_neg hce, if_neg hbd.symm, if_neg hde,
    if_neg hbe.symm]
  have hαy : 0 ≤ α * y := mul_nonneg hα0.le hy0
  have hva0 : 0 ≤ v a := by linarith
  have hα1 : α < 1 := by
    by_contra h; push_neg at h
    nlinarith [mul_nonneg hy0 (by linarith : (0:ℝ) ≤ α - 1), mul_nonneg hα0.le hva0]
  have key : v a * (1 - α) - y * (1 + 4 * α) ≤ 0 := by
    have k1 : α * (v a * (1 - α) - y * (1 + 4 * α)) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hR.le (by linarith : (0:ℝ) ≤ 1 - α), mul_nonneg hy0 h3]
    by_contra hk; push_neg at hk; nlinarith [mul_pos hα0 hk]
  rw [abs_le]; constructor <;> nlinarith

/-- `S` has at least one element: take a maximum and erase it. -/
lemma peel (v : ι → ℝ) (S : Finset ι) (n : ℕ) (h : S.card = n + 1) :
    ∃ a ∈ S, (∀ u ∈ S, v u ≤ v a) ∧ (S.erase a).card = n := by
  obtain ⟨a, ha, hm⟩ := S.exists_max_image v (card_pos.mp (by omega))
  exact ⟨a, ha, hm, by rw [card_erase_of_mem ha, h]; rfl⟩

lemma h295 (α : ℝ) (hα0 : 0 < α) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1) : 59 / 200 < α := by
  by_contra h; push_neg at h
  have a2 : α ^ 2 ≤ (59 / 200) ^ 2 := by nlinarith
  have a3 : α ^ 3 ≤ (59 / 200) ^ 3 := by nlinarith
  norm_num at a2 a3; linarith

theorem core (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1) :
    ∀ n : ℕ, ∀ (S : Finset ι) (v : ι → ℝ), S.card = n → (∀ i ∈ S, 0 ≤ v i) → Good α S v := by
  have hα295 := h295 α hα0 hc
  have h3 : 0 ≤ 3 * α ^ 2 + 3 * α - 1 := by nlinarith
  have h5 : 0 < 5 * α ^ 2 + 2 * α - 1 := by nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S v hS hv
  by_cases hsmall : n ≤ 2
  · exact good_small α hα0.le S v hv (by omega)
  obtain ⟨ia, hia, hmax⟩ := S.exists_max_image v (card_pos.mp (by omega))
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
  by_cases hR1 : (1 - α) * v iy ≤ α * v ia
  · apply merge α hα0.le hα1 S v hv ia iy hia hiy hne hmin hR1
    apply ih (n - 1) (by omega) _ _ (by rw [card_erase_of_mem hiy]; omega)
    intro i hi
    have := hv i (mem_of_mem_erase hi)
    beta_reduce
    split_ifs <;> linarith
  by_cases hR2 : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ v q ≤ v p ∧ v p - v q ≤ α * v iy
  · obtain ⟨p, hp, q, hq, hpq, hle, hcl⟩ := hR2
    apply pair α hα0.le S v hv p q hp hq hpq hle
      (fun u hu _ _ => hcl.trans (mul_le_mul_of_nonneg_left (hmin u hu) hα0.le))
    apply ih (n - 2) (by omega)
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp]; omega
    · intro i hi; exact hv i (mem_of_mem_erase (mem_of_mem_erase hi))
  push_neg at hR1 hR2
  -- irreducible: `α·v(ia) < (1-α)·v(iy)` and all pairwise gaps exceed `α·v(iy)`
  obtain ⟨a, ha, hma, hS1⟩ := peel v S (n - 1) (by omega)
  have hva : v a = v ia := le_antisymm (hmax a ha) (hma ia hia)
  obtain ⟨b, hb, hmb, hS2⟩ := peel v (S.erase a) (n - 2) (by omega)
  obtain ⟨c, hc', hmc, hS3⟩ := peel v ((S.erase a).erase b) (n - 3) (by omega)
  have hb' := hb; have hc'' := hc'
  simp only [mem_erase] at hb' hc''
  have hab : a ≠ b := fun h => hb'.1 h.symm
  have hac : a ≠ c := fun h => hc''.2.1 h.symm
  have hbc : b ≠ c := fun h => hc''.1 h.symm
  have hvb : v b ≤ v a := hma b hb'.2
  have hvc : v c ≤ v b := hmb c (mem_of_mem_erase hc')
  rcases (by omega : n = 3 ∨ 4 ≤ n) with h3n | h4n
  · -- three goods
    have hc1 : ((S.erase a).erase b).erase c = ∅ := by
      rw [← card_eq_zero, hS3]; omega
    have hSeq : S = {a, b, c} := by
      rw [← insert_erase ha, ← insert_erase hb, ← insert_erase hc', hc1, insert_empty]
    rw [hSeq]
    exact base3 α hα0 hα1 hc v a b c hab hac hbc hvb hvc (hv c hc''.2.2)
  obtain ⟨d, hd', hmd, hS4⟩ := peel v (((S.erase a).erase b).erase c) (n - 4) (by omega)
  have hd'' := hd'
  simp only [mem_erase] at hd''
  have had : a ≠ d := fun h => hd''.2.2.1 h.symm
  have hbd : b ≠ d := fun h => hd''.2.1 h.symm
  have hcd : c ≠ d := fun h => hd''.1 h.symm
  have hvd : v d ≤ v c := hmc d (mem_of_mem_erase hd')
  rcases (by omega : n = 4 ∨ 5 ≤ n) with h4 | h5n
  · have hd1 : (((S.erase a).erase b).erase c).erase d = ∅ := by
      rw [← card_eq_zero, hS4]; omega
    have hSeq : S = {a, b, c, d} := by
      rw [← insert_erase ha, ← insert_erase hb, ← insert_erase hc', ← insert_erase hd', hd1, insert_empty]
    rw [hSeq]
    exact base4 α hα0 hα1 hc v a b c d hab hac had hbc hbd hcd hvb hvc hvd (hv d hd''.2.2.2)
  obtain ⟨e, he', hme, hS5⟩ := peel v ((((S.erase a).erase b).erase c).erase d) (n - 5) (by omega)
  have he'' := he'
  simp only [mem_erase] at he''
  have hae : a ≠ e := fun h => he''.2.2.2.1 h.symm
  have hbe : b ≠ e := fun h => he''.2.2.1 h.symm
  have hce : c ≠ e := fun h => he''.2.1 h.symm
  have hde : d ≠ e := fun h => he''.1 h.symm
  have hve : v e ≤ v d := hmd e (mem_of_mem_erase he')
  have hS_a := ha
  have hS_b := hb'.2
  have hS_c := hc''.2.2
  have hS_d := hd''.2.2.2
  have hS_e := he''.2.2.2.2
  have g1 := hR2 a ha b hS_b hab hvb
  have g2 := hR2 b hS_b c hS_c hbc hvc
  have g3 := hR2 c hS_c d hS_d hcd hvd
  have g4 := hR2 d hS_d e hS_e hde hve
  have hRa : α * v a < (1 - α) * v iy := by rw [hva]; exact hR1
  rcases (by omega : n = 5 ∨ 6 ≤ n) with h5 | h6n
  · have he1 : ((((S.erase a).erase b).erase c).erase d).erase e = ∅ := by
      rw [← card_eq_zero, hS5]; omega
    have hSeq : S = {a, b, c, d, e} := by
      rw [← insert_erase ha, ← insert_erase hb, ← insert_erase hc', ← insert_erase hd', ← insert_erase he',
        he1, insert_empty]
    rw [hSeq]
    exact base5 α hα0 h3 v a b c d e hab hac had hae hbc hbd hbe hcd hce hde (v iy) hy0
      (hmin e hS_e) hRa g1 g2 g3 g4
  · -- six or more goods cannot be irreducible
    obtain ⟨f, hf', -, -⟩ := peel v (((((S.erase a).erase b).erase c).erase d).erase e) (n - 6) (by omega)
    have hf'' := hf'
    simp only [mem_erase] at hf''
    have hef : e ≠ f := fun h => hf''.1 h.symm
    have hvf : v f ≤ v e := hme f (mem_of_mem_erase hf')
    have hS_f := hf''.2.2.2.2.2
    have g5 := hR2 e hS_e f hS_f hef hvf
    have hyf := hmin f hS_f
    have hsum : v iy + 5 * (α * v iy) < v a := by linarith
    exfalso
    nlinarith [mul_lt_mul_of_pos_left hsum hα0, mul_nonneg hy0 h5.le]

end Core

end ConvertibleGoods
