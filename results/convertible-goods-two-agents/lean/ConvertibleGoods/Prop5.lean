import ConvertibleGoods.Threshold

/-!
# Proposition 5 of Luan, Li and Bei (Appendix B.1)

`coreK`, `k_suffice` (if `α (2K - 1) ≥ 1`, `K` conversions always suffice), `prop5` (at most `⌈(1 + α) / (2α)⌉` conversions, for every `α > 0`), `three_conv` and `three_conv_via_ceiling`.
-/

open Finset

namespace ConvertibleGoods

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

end PropFive

end ConvertibleGoods
