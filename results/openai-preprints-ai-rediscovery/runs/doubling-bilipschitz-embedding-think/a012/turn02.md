```lean
namespace SparseProfiles

private theorem peak {X I : Type*} [PseudoMetricSpace X]
    (B : Finset I) (v : I → X → ℝ)
    (hv : ∀ i x y, |v i x - v i y| ≤ dist x y) :
    ∃ g : X → ℝ, (∀ x y, |g x - g y| ≤ dist x y) ∧
      (∀ i ∈ B, ∀ x, v i x ≤ g x) ∧
      ∀ x t, 0 ≤ t → (∀ i ∈ B, v i x ≤ t) → g x ≤ t := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun x y => by simpa using (dist_nonneg : 0 ≤ dist x y),
      by simp, fun _ _ ht _ => ht⟩
  | @insert i B _ ih =>
    obtain ⟨g, hg, lo, up⟩ := ih
    have side (x y : X) :
        max (v i x) (g x) - max (v i y) (g y) ≤ dist x y := by
      apply sub_le_iff_le_add.mpr
      apply max_le
      · linarith only [(abs_le.mp (hv i x y)).2, le_max_left (v i y) (g y)]
      · linarith only [(abs_le.mp (hg x y)).2, le_max_right (v i y) (g y)]
    refine ⟨fun x => max (v i x) (g x), fun x y => abs_le.mpr
      ⟨by linarith only [side y x, dist_comm y x], side x y⟩, ?_, ?_⟩
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_max_left .. 
      · exact (lo j hj x).trans (le_max_right ..)
    · intro x t ht H
      exact max_le (H i (Finset.mem_insert_self ..))
        (up x t ht fun j hj => H j (Finset.mem_insert_of_mem hj))

private theorem positiveRanks {X I : Type*} [PseudoMetricSpace X]
    (A : Finset X) (J : Finset I) (s : ℕ) (v : I → X → ℝ)
    (hv : ∀ i ∈ J, ∀ x y, |v i x - v i y| ≤ dist x y)
    (hs : ∀ x ∈ A, (J.filter fun i => v i x ≠ 0).card ≤ s) :
    ∃ g : Fin s → X → ℝ, (∀ r x y, |g r x - g r y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ i ∈ J, 0 < v i x → ∃ r, g r x = v i x := by
  classical
  let large (x : X) (t : ℝ) := J.filter (fun i => t ≤ v i x)
  let B (r : Fin s) := (A ×ˢ J).filter
    (fun z => r.val < (large z.1 (v z.2 z.1)).card)
  let V (z : X × I) (w : X) := v z.2 z.1 - dist w z.1
  have hV (z : X × I) (x y : X) : |V z x - V z y| ≤ dist x y := by
    unfold V
    apply abs_le.mpr
    constructor <;> linarith only [dist_triangle x y z.1, dist_triangle y x z.1,
      dist_comm x y]
  choose g lip lower upper using fun r : Fin s => peak (B r) V hV
  refine ⟨g, lip, ?_⟩
  intro x hx i hi pos
  let T := J.filter (fun j => v i x < v j x)
  have hn : i ∉ T := fun h => (lt_irrefl _) (Finset.mem_filter.mp h).2
  have inc : insert i T ⊆ J.filter (fun j => v j x ≠ 0) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_filter.mpr ⟨hi, pos.ne'⟩
    · obtain ⟨hJ, hgt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hJ, (pos.trans hgt).ne'⟩
  have cnt := (Finset.card_le_card inc).trans (hs x hx)
  have countInsert : (insert i T).card = T.card + 1 := by simp [hn]
  let r : Fin s := ⟨T.card, by omega⟩
  have inc' : insert i T ⊆ large x (v i x) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_filter.mpr ⟨hi, le_rfl⟩
    · obtain ⟨hJ, hgt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hJ, hgt.le⟩
  have hit : (x,i) ∈ B r := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hx, hi⟩, ?_⟩
    change T.card < (large x (v i x)).card
    have H := Finset.card_le_card inc'
    omega
  refine ⟨r, le_antisymm (upper r x _ pos.le ?_) ?_⟩
  · rintro ⟨p,j⟩ hj
    change v j p - dist x p ≤ v i x
    by_contra! H
    have sub : large p (v j p) ⊆ T := by
      intro k hk
      obtain ⟨hkJ,hkV⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hkJ, ?_⟩
      linarith only [H, hkV, (abs_le.mp (hv k hkJ p x)).2, dist_comm p x]
    have hr : T.card < (large p (v j p)).card := (Finset.mem_filter.mp hj).2
    exact (not_lt_of_ge (Finset.card_le_card sub)) hr
  · simpa [V] using lower r (x,i) hit x

/-- Uniform mixed profiles for points with at most `s` nonzero orthogonal
coefficients. Neither the size of the dictionary nor the number of different
supports occurring on the sample enters the dimension or distortion. -/
theorem sparse_orthogonal_mixed_profiles {X E I : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : X → E) (hF : ∀ x y, dist (F x) (F y) = dist x y)
    (A : Finset X) (s : ℕ) (e : I → E)
    (unit : ∀ i, ‖e i‖ ≤ 1)
    (orth : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0)
    (supp : X → Finset I) (hs : ∀ x ∈ A, (supp x).card ≤ s)
    (reprF : ∀ x ∈ A, F x = ∑ i ∈ supp x, inner ℝ (F x) (e i) • e i) :
    ∃ u : Fin (2*s+1) → X → ℝ, (∀ t x y, |u t x - u t y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ i j : Fin (2*s+1),
        dist x y ≤ (2*(s:ℝ)+1)*|u i x - u j y| ∧ |u i x - u j y| ≤ dist x y := by
  classical
  let c (i : I) (x : X) := inner ℝ (F x) (e i)
  have side (i : I) (x y : X) : c i x - c i y ≤ dist x y := calc
    c i x - c i y = inner ℝ (F x - F y) (e i) := by simp [c, inner_sub_left]
    _ ≤ ‖F x - F y‖ * ‖e i‖ := real_inner_le_norm _ _
    _ ≤ ‖F x - F y‖ * 1 := mul_le_mul_of_nonneg_left (unit i) (norm_nonneg _)
    _ = dist x y := by rw [mul_one, ← dist_eq_norm, hF]
  have lip (i : I) (x y : X) : |c i x - c i y| ≤ dist x y :=
    abs_le.mpr ⟨by linarith only [side i y x, dist_comm y x], side i x y⟩
  have outside (x : X) (hx : x ∈ A) (i : I) (hi : i ∉ supp x) : c i x = 0 := by
    change inner ℝ (F x) (e i) = 0
    rw [reprF x hx, sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left, orth j i (fun h => hi (h ▸ hj)), mul_zero]
  let J := A.biUnion supp
  have sparse (x : X) (hx : x ∈ A) : (J.filter fun i => c i x ≠ 0).card ≤ s := by
    apply (Finset.card_le_card (t := supp x) ?_).trans (hs x hx)
    intro i hi
    by_contra H
    exact (Finset.mem_filter.mp hi).2 (outside x hx i H)
  have negate (a b : ℝ) : |-a - -b| = |a-b| := by
    rw [show -a - -b = -(a-b) by ring, abs_neg]
  obtain ⟨p, plip, pval⟩ := positiveRanks A J s c (fun i _ => lip i) sparse
  obtain ⟨q, qlip, qval⟩ := positiveRanks A J s (fun i x => -c i x)
    (fun i _ x y => by simpa only [negate] using lip i x y)
    (fun x hx => by simpa using sparse x hx)
  let W : Option (Fin s ⊕ Fin s) → X → ℝ
    | none => fun _ => 0
    | some (.inl r) => p r
    | some (.inr r) => fun x => -q r x
  have wlip (t) (x y : X) : |W t x - W t y| ≤ dist x y := by
    rcases t with _ | (r | r)
    · simpa [W] using (dist_nonneg : 0 ≤ dist x y)
    · exact plip r x y
    · simpa only [W, negate] using qlip r x y
  have val (x : X) (hx : x ∈ A) (i : I) (hi : i ∈ J) : ∃ t, W t x = c i x := by
    rcases lt_trichotomy 0 (c i x) with h | h | h
    · obtain ⟨r, hr⟩ := pval x hx i hi h
      exact ⟨some (.inl r), hr⟩
    · exact ⟨none, h⟩
    · obtain ⟨r, hr⟩ := qval x hx i hi (neg_pos.mpr h)
      exact ⟨some (.inr r), by change -q r x = c i x; rw [hr, neg_neg]⟩
  let enum : Option (Fin s ⊕ Fin s) ≃ Fin (2*s+1) :=
    Fintype.equivOfCardEq (by simp [two_mul, Nat.add_comm])
  refine ⟨fun t => W (enum.symm t), fun t => wlip _, ?_⟩
  intro x hx y hy hne
  let U := supp x ∪ supp y
  have rep (z : X) (hz : z ∈ A) (hsub : supp z ⊆ U) :
      F z = ∑ i ∈ U, c i z • e i := calc
    F z = ∑ i ∈ supp z, c i z • e i := reprF z hz
    _ = _ := Finset.sum_subset hsub (fun i _ hi => by rw [outside z hz i hi, zero_smul])
  have delta : F x - F y = ∑ i ∈ U, (c i x - c i y) • e i := calc
    _ = (∑ i ∈ U, c i x • e i) - ∑ i ∈ U, c i y • e i :=
      congrArg₂ (· - ·) (rep x hx Finset.subset_union_left) (rep y hy Finset.subset_union_right)
    _ = _ := by simp only [Finset.sum_sub_distrib, sub_smul]
  have nonempty : U.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro H
    have hz : F x - F y = 0 := by simpa [H] using delta
    have hd := hF x y
    rw [dist_eq_norm, hz, norm_zero] at hd
    exact (dist_pos.mpr hne).ne' hd.symm
  obtain ⟨j, hj, largest⟩ := U.exists_max_image (fun i => |c i x - c i y|) nonempty
  have hjJ : j ∈ J := by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_biUnion.mpr ⟨x, hx, h⟩
    · exact Finset.mem_biUnion.mpr ⟨y, hy, h⟩
  obtain ⟨t, ht⟩ := val x hx j hjJ
  obtain ⟨v, hv⟩ := val y hy j hjJ
  refine ⟨enum t, enum v, ?_⟩
  simp only [Equiv.symm_apply_apply, ht, hv]
  refine ⟨?_, lip j x y⟩
  have cardU : U.card ≤ 2*s+1 := by
    have H : U.card ≤ (supp x).card + (supp y).card := Finset.card_union_le _ _
    have a := hs x hx
    have b := hs y hy
    omega
  calc
    dist x y = ‖∑ i ∈ U, (c i x - c i y) • e i‖ := by
      rw [← hF x y, dist_eq_norm, delta]
    _ ≤ ∑ i ∈ U, ‖(c i x - c i y) • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ U, |c j x - c j y| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |c i x - c i y| * 1 := mul_le_mul_of_nonneg_left (unit i) (abs_nonneg _)
        _ = _ := mul_one _
        _ ≤ _ := largest i hi
    _ = (U.card : ℝ) * |c j x - c j y| := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cardU) (abs_nonneg _)

end SparseProfiles
```
