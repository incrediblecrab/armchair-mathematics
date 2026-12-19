/-
Pending (December 19, 2026): Prop. 5 of Luan, Li and Bei (arXiv:2612.18418) and the full two-agent answer on [1/5, 1/3): for 1/5 ≤ α ≤ 1, three conversions always suffice, and two fail to always suffice iff α³ + α² + 3α − 1 < 0 (exact_three). Compiled on lean-sandbox.yml (run 50537998012, exit 0, standard axioms; planted defects fail). Contains ConvertibleClose.lean verbatim as its first 650 lines. NOT YET a result: review, hand check and novelty pass under way. Proof and Lean by Claude Opus 5.5; Prop. 5 is the paper's.
-/
import Mathlib

/-!
Fair division with convertible goods (Luan, Li, Bei, arXiv:2612.18418), two agents, goods.
The model definitions `share`, `bundleVal`, `EF` are those of `ConvertibleInterval.lean`, with `Fin 3` replaced by
`Fin m` (any number of goods). Let `t ≈ 0.29560` be the real root of `t^3 + t^2 + 3t - 1 = 0` in `(0, 1/3)`.

* `two_suffice`: if `0 < α ≤ 1` and `α^3 + α^2 + 3α - 1 ≥ 0` (that is, `α ≥ t`), then every two-agent instance
  (any `m`, any nonnegative additive valuations) has an envy-free allocation converting at most two goods.
* `needs_three`: the identical-valuation instance `(1 - t, 2t, t + t^2)` needs three conversions for every `0 < α < t`.
* `threshold`: for `0 < α ≤ 1`, "two conversions always suffice" holds iff `α^3 + α^2 + 3α - 1 ≥ 0`.
* `needs_two`: the instance `(1, 1/2)` needs two conversions for every `0 < α < 1/2`.
-/

open Finset

namespace ConvertibleClose

def share {m : ℕ} (p : Fin m → ℝ) (j : Bool) (g : Fin m) : ℝ := if j then p g else 1 - p g

def bundleVal {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) (i j : Bool) : ℝ :=
  ∑ g, if d g then α * V i g * share p j g else if o g = j then V i g else 0

def EF {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) : Prop :=
  ∀ i j : Bool, bundleVal α V d o p i j ≤ bundleVal α V d o p i i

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

/-! ## Back to the paper's model: cut and choose -/

lemma swap_val {m : ℕ} (α : ℝ) (V : Bool → Fin m → ℝ) (d o : Fin m → Bool) (p : Fin m → ℝ) (i j : Bool) :
    bundleVal α V d (fun g => !o g) (fun g => 1 - p g) i j = bundleVal α V d o p i (!j) := by
  unfold bundleVal
  apply sum_congr rfl
  intro g _
  cases j <;> cases hd : d g <;> cases ho : o g <;> simp [share, ho] <;> ring

/-- Two conversions always suffice when `0 < α ≤ 1` and `α^3 + α^2 + 3α - 1 ≥ 0`. -/
theorem two_suffice (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hc : 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p := by
  obtain ⟨D, -, hDc, s, hs, hg⟩ :=
    core α hα0 hα1 hc _ (univ : Finset (Fin m)) (V true) rfl (fun i _ => hV true i)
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
  have hcard : (univ.filter (fun g => d g = true)).card ≤ 2 := by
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

/-! ## The lower-bound instance -/

noncomputable def Vt (t : ℝ) : Bool → Fin 3 → ℝ := fun _ g => ![1 - t, 2 * t, t + t ^ 2] g

theorem root_exists : ∃ t : ℝ, 0 < t ∧ t < 1 / 3 ∧ t ^ 3 + t ^ 2 + 3 * t - 1 = 0 := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 + t ^ 2 + 3 * t - 1) (Set.Icc 0 (1 / 3)) := by fun_prop
  have := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 3) hcont
  obtain ⟨t, ⟨h0, h1⟩, ht⟩ := this (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  exact ⟨t, h0, h1, ht⟩

/-- For every `0 < α < t`, every allocation converting at most two goods of `Vt t` fails envy-freeness. -/
theorem needs_three (t : ℝ) (ht : t ^ 3 + t ^ 2 + 3 * t - 1 = 0) (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (α : ℝ) (hα : 0 < α) (hαt : α < t)
    (d o : Fin 3 → Bool) (p : Fin 3 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 2) : ¬ EF α (Vt t) d o p := by
  intro hEF
  have ht29 : 29 / 100 < t := by
    by_contra h; push_neg at h
    have a2 : t ^ 2 ≤ (29 / 100) ^ 2 := by nlinarith
    have a3 : t ^ 3 ≤ (29 / 100) ^ 3 := by nlinarith
    norm_num at a2 a3; linarith
  have hall : ¬ (d 0 = true ∧ d 1 = true ∧ d 2 = true) := by
    rintro ⟨a, b, c⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b, c]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have q0 := mul_nonneg hα.le (hp 0).1
  have q1 := mul_nonneg hα.le (hp 1).1
  have q2 := mul_nonneg hα.le (hp 2).1
  have r0 : 0 ≤ α - α * p 0 := by nlinarith [(hp 0).2]
  have r1 : 0 ≤ α - α * p 1 := by nlinarith [(hp 1).2]
  have r2 : 0 ≤ α - α * p 2 := by nlinarith [(hp 2).2]
  have ta : 0 ≤ 1 - t := by linarith
  have tc : 0 ≤ t + t ^ 2 := by positivity
  have k0 := mul_nonneg q0 ta
  have k0' := mul_nonneg r0 ta
  have k1 := mul_nonneg q1 ht0.le
  have k1' := mul_nonneg r1 ht0.le
  have k2 := mul_nonneg q2 tc
  have k2' := mul_nonneg r2 tc
  have hta : 0 < t - α := by linarith
  have m1 := mul_pos hta (by linarith : (0 : ℝ) < 1 - t)
  have m2 := mul_pos hta (by linarith : (0 : ℝ) < 1 + t)
  have m3 := mul_pos hta ht0
  have m4 := mul_pos hta (by positivity : (0 : ℝ) < t + t ^ 2)
  have m5 := mul_pos hta (by positivity : (0 : ℝ) < 1 + t ^ 2)
  have m6 := mul_pos hta (by positivity : (0 : ℝ) < 3 * t + t ^ 2)
  have m7 := mul_pos (by linarith : (0 : ℝ) < 1 / 3 - t) (by linarith : (0 : ℝ) < 1 + t)
  have m8 := mul_pos ht0 (by nlinarith : (0 : ℝ) < 1 - t ^ 2)
  have m9 := sq_nonneg t
  have m10 := mul_pos ht0 (by linarith : (0 : ℝ) < 1 - t)
  simp only [bundleVal, share, Vt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases hd2 : d 2 <;>
  cases ho0 : o 0 <;> cases ho1 : o 1 <;> cases ho2 : o 2 <;>
  simp only [hd0, hd1, hd2, ho0, ho1, ho2, if_true, if_false, Bool.false_eq_true,
    reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | linarith
  | nlinarith

/-- Converting all three goods and splitting each equally is envy-free. -/
theorem three_suffice (t α : ℝ) : EF α (Vt t) (fun _ => true) (fun _ => true) (fun _ => 1 / 2) := by
  intro i j
  cases i <;> cases j <;> simp [bundleVal, share, Vt, Fin.sum_univ_three] <;> nlinarith

/-- The exact threshold for "two conversions always suffice" among `0 < α ≤ 1`. -/
theorem threshold (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p)
    ↔ 0 ≤ α ^ 3 + α ^ 2 + 3 * α - 1 := by
  constructor
  · intro hall
    by_contra hneg
    push_neg at hneg
    obtain ⟨t, ht0, ht1, ht⟩ := root_exists
    have hαt : α < t := by
      by_contra h; push_neg at h
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α - t)
        (by nlinarith [mul_pos h0 ht0, sq_nonneg α, sq_nonneg t] : (0:ℝ) ≤ α ^ 2 + α * t + t ^ 2 + α + t + 3)]
    obtain ⟨d, o, p, hp, hD, hEF⟩ := hall 3 (Vt t) (by
      intro i g; fin_cases g <;> simp [Vt] <;> nlinarith)
    exact needs_three t ht ht0 ht1 α h0 hαt d o p hp hD hEF
  · intro hc
    intro m V hV
    exact two_suffice m V hV α h0 h1 hc

/-! ## Two conversions are needed for `(1, 1/2)` when `α < 1/2` -/

noncomputable def V2 : Bool → Fin 2 → ℝ := fun _ g => ![1, 1 / 2] g

theorem needs_two (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2)
    (d o : Fin 2 → Bool) (p : Fin 2 → ℝ) (hp : ∀ g, 0 ≤ p g ∧ p g ≤ 1)
    (hD : (Finset.univ.filter (fun g => d g = true)).card ≤ 1) : ¬ EF α V2 d o p := by
  intro hEF
  have hall : ¬ (d 0 = true ∧ d 1 = true) := by
    rintro ⟨a, b⟩
    have : (Finset.univ.filter (fun g => d g = true)) = Finset.univ := by
      ext g; fin_cases g <;> simp [a, b]
    rw [this] at hD; simp at hD
  have h1 := hEF true false
  have h2 := hEF false true
  have q0 := mul_nonneg hα.le (hp 0).1
  have q1 := mul_nonneg hα.le (hp 1).1
  have r0 : α * p 0 ≤ α := mul_le_of_le_one_right hα.le (hp 0).2
  have r1 : α * p 1 ≤ α := mul_le_of_le_one_right hα.le (hp 1).2
  simp only [bundleVal, share, V2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h1 h2
  cases hd0 : d 0 <;> cases hd1 : d 1 <;> cases ho0 : o 0 <;> cases ho1 : o 1 <;>
  simp only [hd0, hd1, ho0, ho1, if_true, if_false, Bool.false_eq_true, reduceCtorEq] at h1 h2 hall <;>
  first
  | (simp at hall; done)
  | linarith
  | nlinarith

/-- The paper's two-agent upper bound `⌈(1+α)/(2α)⌉` equals 3 for `1/5 ≤ α < 1/3`. -/
theorem bound_eq_three (α : ℝ) (h1 : 1/5 ≤ α) (h2 : α < 1/3) : ⌈(1 + α) / (2 * α)⌉ = 3 := by
  have hα : 0 < 2 * α := by linarith
  rw [Int.ceil_eq_iff]
  constructor
  · rw [show ((3 : ℤ) : ℝ) - 1 = 2 by norm_num, lt_div_iff₀ hα]; linarith
  · rw [show ((3 : ℤ) : ℝ) = 3 by norm_num, div_le_iff₀ hα]; linarith

/-! ## Proposition 5 (Luan, Li, Bei, Appendix B.1): `K` conversions suffice when `α (2K - 1) ≥ 1`

The paper sorts the goods, reserves the `K` most valuable ones and partitions the rest greedily in decreasing order.
Here the greedy step is order-free (`balance`): signing items of value at most `M` one by one, each against the
current signed sum, keeps the sum in `[-M, M]`. The rest follows the paper's two cases. -/

section PropFive

variable {ι : Type*} [DecidableEq ι]

/-- `Good` with at most `K` conversions instead of two. -/
def GoodK (α : ℝ) (K : ℕ) (S : Finset ι) (v : ι → ℝ) : Prop :=
  ∃ D ⊆ S, D.card ≤ K ∧ ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
    |∑ i ∈ S \ D, s i * v i| ≤ α * ∑ i ∈ D, v i

/-- Greedy balancing in any order: items with values in `[0, M]` can be signed so that the signed sum lies in
`[-M, M]`. -/
lemma balance (T : Finset ι) (v : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ i ∈ T, 0 ≤ v i ∧ v i ≤ M) :
    ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |∑ i ∈ T, s i * v i| ≤ M := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa using hM⟩
  | insert x T hx ih =>
    obtain ⟨s, hs, hb⟩ := ih (fun i hi => hv i (mem_insert_of_mem hi))
    obtain ⟨hx0, hxM⟩ := hv x (mem_insert_self x T)
    obtain ⟨σ, hσ, hσb⟩ := pick (∑ i ∈ T, s i * v i) (v x) hx0
    refine ⟨fun i => if i = x then σ else s i, ?_, ?_⟩
    · intro i; by_cases h : i = x
      · simp only [if_pos h]; exact hσ
      · simp only [if_neg h]; exact hs i
    · beta_reduce
      rw [sum_insert hx, if_pos rfl]
      have hrest : ∑ i ∈ T, (if i = x then σ else s i) * v i = ∑ i ∈ T, s i * v i := by
        apply sum_congr rfl; intro i hi
        have : i ≠ x := fun h => hx (h ▸ hi)
        simp [this]
      rw [hrest]
      have e1 : σ * v x + ∑ i ∈ T, s i * v i = ∑ i ∈ T, s i * v i + σ * v x := by ring
      rw [e1]
      refine hσb.trans (max_le ?_ hxM)
      linarith

/-- If `|g| ≤ y`, putting `y` on the lighter side leaves the gap `y - |g|`. -/
lemma pick_exact (g y : ℝ) (hgy : |g| ≤ y) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ |g + σ * y| ≤ y - |g| := by
  rcases le_total 0 g with hg | hg
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [abs_of_nonneg hg] at hgy ⊢
    rw [abs_le]; constructor <;> linarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [abs_of_nonpos hg] at hgy ⊢
    rw [abs_le]; constructor <;> linarith

/-- For `k ≤ |S|` there is a set of `k` items, each worth at least every item outside it. -/
lemma exists_top (v : ι → ℝ) (S : Finset ι) :
    ∀ k : ℕ, k ≤ S.card → ∃ D ⊆ S, D.card = k ∧ ∀ i ∈ D, ∀ j ∈ S \ D, v j ≤ v i := by
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D, hDS, hDc, hD⟩ := ih (by omega)
    have hne : (S \ D).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      have := card_le_card h
      omega
    obtain ⟨x, hx, hxmax⟩ := (S \ D).exists_max_image v hne
    have hxD : x ∉ D := (mem_sdiff.mp hx).2
    refine ⟨insert x D, insert_subset (mem_sdiff.mp hx).1 hDS, by rw [card_insert_of_notMem hxD, hDc], ?_⟩
    intro i hi j hj
    have hj' : j ∈ S \ D := by
      simp only [mem_sdiff, mem_insert, not_or] at hj ⊢; exact ⟨hj.1, hj.2.2⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact hxmax j hj'
    · exact hD i hi j hj'

/-- The combinatorial core of Proposition 5, identical valuations: if `α (2K - 1) ≥ 1`, every finite list of
nonnegative values can be split with at most `K` conversions. -/
theorem coreK (α : ℝ) (hα0 : 0 < α) (K : ℕ) (hK : 1 ≤ α * (2 * (K : ℝ) - 1))
    (S : Finset ι) (v : ι → ℝ) (hv : ∀ i ∈ S, 0 ≤ v i) : GoodK α K S v := by
  have hK1 : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; push_cast at hK; nlinarith
    · exact h
  by_cases hsmall : S.card ≤ K
  · exact ⟨S, subset_refl _, hsmall, fun _ => 1, fun _ => Or.inl rfl, by
      simp only [sdiff_self, sum_empty, abs_zero]; exact mul_nonneg hα0.le (sum_nonneg hv)⟩
  push_neg at hsmall
  obtain ⟨D, hDS, hDc, hDtop⟩ := exists_top v S K hsmall.le
  have hDne : D.Nonempty := by rw [← card_pos, hDc]; omega
  obtain ⟨y, hyD, hymin⟩ := D.exists_min_image v hDne
  have hyS : y ∈ S := hDS hyD
  have hy0 : 0 ≤ v y := hv y hyS
  obtain ⟨s, hs, hg⟩ := balance (S \ D) v (v y) hy0
    (fun i hi => ⟨hv i (mem_sdiff.mp hi).1, hDtop y hyD i hi⟩)
  set G := ∑ i ∈ S \ D, s i * v i with hG
  -- Case 1 of the paper: convert all `K` reserved goods.
  by_cases hcase : |G| ≤ α * ∑ i ∈ D, v i
  · exact ⟨D, hDS, hDc.le, s, hs, hcase⟩
  push_neg at hcase
  -- Case 2: convert the `K - 1` larger reserved goods and put the smallest one `y` on the lighter side.
  obtain ⟨σ, hσ, hσb⟩ := pick_exact G (v y) hg
  have hsumD : ∑ i ∈ D, v i = v y + ∑ i ∈ D.erase y, v i := (add_sum_erase D v hyD).symm
  have hKD : (K : ℝ) * v y ≤ ∑ i ∈ D, v i := by
    have := card_nsmul_le_sum D v (v y) hymin
    rw [nsmul_eq_mul, hDc] at this; exact this
  refine ⟨D.erase y, (erase_subset _ _).trans hDS, by rw [card_erase_of_mem hyD]; omega,
    fun i => if i = y then σ else s i, ?_, ?_⟩
  · intro i; by_cases h : i = y
    · simp only [if_pos h]; exact hσ
    · simp only [if_neg h]; exact hs i
  · have hnot : y ∉ S \ D := fun h => (mem_sdiff.mp h).2 hyD
    have hsplit : S \ D.erase y = insert y (S \ D) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨hx, hxD⟩
        by_cases h : x = y
        · exact Or.inl h
        · exact Or.inr ⟨hx, fun h' => hxD ⟨h, h'⟩⟩
      · rintro (rfl | ⟨hx, hxD⟩)
        · exact ⟨hyS, fun h => h.1 rfl⟩
        · exact ⟨hx, fun h => hxD h.2⟩
    beta_reduce
    rw [hsplit, sum_insert hnot, if_pos rfl]
    have hrest : ∑ i ∈ S \ D, (if i = y then σ else s i) * v i = G := by
      apply sum_congr rfl; intro i hi
      have : i ≠ y := fun h => hnot (h ▸ hi)
      simp [this]
    rw [hrest]
    have e1 : σ * v y + G = G + σ * v y := by ring
    rw [e1]
    refine hσb.trans ?_
    rw [hsumD] at hcase hKD
    have h1 : (1 + α) * v y ≤ 2 * α * (K : ℝ) * v y := by
      have : 1 + α ≤ 2 * α * K := by linarith
      exact mul_le_mul_of_nonneg_right this hy0
    have h2 : 2 * α * ((K : ℝ) * v y) ≤ 2 * α * (v y + ∑ i ∈ D.erase y, v i) :=
      mul_le_mul_of_nonneg_left hKD (by linarith)
    nlinarith

/-- Back to the paper's model by cut and choose: if `0 < α` and `α (2K - 1) ≥ 1`, every two-agent instance (any `m`,
any nonnegative valuations) has an envy-free allocation converting at most `K` goods. -/
theorem k_suffice (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α)
    (K : ℕ) (hK : 1 ≤ α * (2 * (K : ℝ) - 1)) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ K ∧ EF α V d o p := by
  obtain ⟨D, -, hDc, s, hs, hg⟩ :=
    coreK α hα0 K hK (univ : Finset (Fin m)) (V true) (fun i _ => hV true i)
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

/-- **Proposition 5** of Luan, Li, Bei (arXiv:2612.18418): for two agents and `0 < α` (the paper states `0 < α ≤ 1`),
some envy-free allocation converts at most `⌈(1 + α) / (2α)⌉` goods. Any `m`, any nonnegative valuations. -/
theorem prop5 (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (hα0 : 0 < α) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      ((Finset.univ.filter (fun g => d g = true)).card : ℤ) ≤ ⌈(1 + α) / (2 * α)⌉ ∧ EF α V d o p := by
  set N := ⌈(1 + α) / (2 * α)⌉ with hN
  have hle : (1 + α) / (2 * α) ≤ (N : ℝ) := Int.le_ceil _
  have h2α : 0 < 2 * α := by linarith
  have hN' : 1 + α ≤ 2 * α * (N : ℝ) := by
    rw [div_le_iff₀ h2α] at hle; linarith
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ N := le_trans (div_nonneg (by linarith) h2α.le) hle
    exact_mod_cast this
  have hcast : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN0
  obtain ⟨d, o, p, hp, hc, hEF⟩ := k_suffice m V hV α hα0 N.toNat (by rw [hcast]; linarith)
  refine ⟨d, o, p, hp, ?_, hEF⟩
  calc ((Finset.univ.filter (fun g => d g = true)).card : ℤ) ≤ ((N.toNat : ℕ) : ℤ) := by exact_mod_cast hc
    _ = N := Int.toNat_of_nonneg hN0

/-- Three conversions always suffice for `α ≥ 1/5` (the case `K = 3`). -/
theorem three_conv (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ) (h1 : 1 / 5 ≤ α) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p :=
  k_suffice m V hV α (by linarith) 3 (by push_cast; linarith)

/-- The same through the paper's ceiling and `bound_eq_three`, for `1/5 ≤ α < 1/3`. -/
theorem three_conv_via_ceiling (m : ℕ) (V : Bool → Fin m → ℝ) (hV : ∀ i g, 0 ≤ V i g) (α : ℝ)
    (h1 : 1 / 5 ≤ α) (h2 : α < 1 / 3) :
    ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
      (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p := by
  obtain ⟨d, o, p, hp, hc, hEF⟩ := prop5 m V hV α (by linarith)
  rw [bound_eq_three α h1 h2] at hc
  exact ⟨d, o, p, hp, by exact_mod_cast hc, hEF⟩

/-- The two-agent worst case is exactly 3 for `1/5 ≤ α < t`: every instance has an envy-free allocation with at most
three conversions, and the instance `Vt t` (nonnegative, three goods) has none with at most two. -/
theorem worst_case_three (t : ℝ) (ht : t ^ 3 + t ^ 2 + 3 * t - 1 = 0) (ht0 : 0 < t) (ht1 : t < 1 / 3)
    (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α < t) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p) ∧
    (∀ i g, 0 ≤ Vt t i g) ∧
    (∀ (d o : Fin 3 → Bool) (p : Fin 3 → ℝ), (∀ g, 0 ≤ p g ∧ p g ≤ 1) →
      (Finset.univ.filter (fun g => d g = true)).card ≤ 2 → ¬ EF α (Vt t) d o p) := by
  refine ⟨fun m V hV => three_conv m V hV α h1, ?_,
    fun d o p hp hD => needs_three t ht ht0 ht1 α (by linarith) h2 d o p hp hD⟩
  intro i g; fin_cases g <;> simp [Vt] <;> nlinarith

/-- For `1/5 ≤ α ≤ 1`: three conversions always suffice, and two do not always suffice exactly when
`α^3 + α^2 + 3α - 1 < 0` (that is, `α < t`). -/
theorem exact_three (α : ℝ) (h1 : 1 / 5 ≤ α) (h2 : α ≤ 1) :
    (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 3 ∧ EF α V d o p) ∧
    (¬ (∀ (m : ℕ) (V : Bool → Fin m → ℝ), (∀ i g, 0 ≤ V i g) →
      ∃ d o : Fin m → Bool, ∃ p : Fin m → ℝ, (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧
        (Finset.univ.filter (fun g => d g = true)).card ≤ 2 ∧ EF α V d o p)
      ↔ α ^ 3 + α ^ 2 + 3 * α - 1 < 0) := by
  refine ⟨fun m V hV => three_conv m V hV α h1, ?_⟩
  rw [threshold α (by linarith) h2, not_le]

end PropFive

end ConvertibleClose

#print axioms ConvertibleClose.two_suffice
#print axioms ConvertibleClose.root_exists
#print axioms ConvertibleClose.needs_three
#print axioms ConvertibleClose.three_suffice
#print axioms ConvertibleClose.threshold
#print axioms ConvertibleClose.needs_two
#print axioms ConvertibleClose.bound_eq_three
#print axioms ConvertibleClose.coreK
#print axioms ConvertibleClose.k_suffice
#print axioms ConvertibleClose.prop5
#print axioms ConvertibleClose.three_conv
#print axioms ConvertibleClose.three_conv_via_ceiling
#print axioms ConvertibleClose.worst_case_three
#print axioms ConvertibleClose.exact_three
