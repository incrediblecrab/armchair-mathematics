```lean
namespace FractionalShift

noncomputable def load {I K : Type} [Fintype K]
    (w : K → ℝ) (B : K → Finset I) (i : I) : ℝ :=
  ∑ k, if i ∈ B k then w k else 0

private noncomputable def vol {I K : Type} [Fintype K]
    (w : K → ℝ) (B : K → Finset I) : ℝ :=
  ∑ k, w k * ((B k).card : ℝ)

noncomputable def edges {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem sum_mask {I : Type} [Fintype I] (T : Finset I) (a : ℝ) :
    (∑ i : I, if i ∈ T then a else 0) = a * (T.card : ℝ) := by
  classical
  have he : Finset.univ.filter (fun i : I => i ∈ T) = T := by
    ext i
    simp
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i : I => i ∈ T), a := by
      rw [Finset.sum_filter]
    _ = _ := by simp [he, nsmul_eq_mul, mul_comm]

private theorem sum_load {I K : Type} [Fintype I] [Fintype K]
    (w : K → ℝ) (B : K → Finset I) :
    (∑ i, load w B i) = vol w B := by
  classical
  unfold load vol
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => sum_mask (B k) (w k)

set_option maxHeartbeats 2000000 in
theorem balanced_pack {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (W : K → Finset I) (w : K → ℝ)
    (hw : ∀ k, 0 < w k) (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (unitLoad : ∀ i, load w W i ≤ 1) :
    ∃ (y : I → Bool) (B : K → Finset I),
      f y = f x ∧ (∀ k, f (flip y (B k)) ≠ f y) ∧
      (∀ i, load w B i ≤ 1) ∧
      (∀ k, B k ⊆ edges f (flip y (B k))) ∧
      ∀ i ∉ edges f y, load w B i ≤
        load w (fun k => edges f (flip y (B k)) \ B k) i := by
  classical
  let S : Finset ((I → Bool) × (K → Finset I)) := Finset.univ.filter fun z =>
    f z.1 = f x ∧ (∀ k, f (flip z.1 (z.2 k)) ≠ f z.1) ∧
      (∀ i, load w z.2 i ≤ 1)
  have hx : (x, W) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hit, unitLoad⟩
  obtain ⟨⟨y, B⟩, hmem, hmin⟩ :=
    S.exists_min_image (fun z => vol w z.2) ⟨(x, W), hx⟩
  have hpack : f y = f x ∧ (∀ k, f (flip y (B k)) ≠ f y) ∧
      (∀ i, load w B i ≤ 1) := (Finset.mem_filter.mp hmem).2
  obtain ⟨color, hy, budget⟩ := hpack
  have opt (z : I → Bool) (V : K → Finset I) (hc : f z = f x)
      (hz : ∀ k, f (flip z (V k)) ≠ f z) (hv : ∀ i, load w V i ≤ 1) :
      vol w B ≤ vol w V :=
    hmin (z, V) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hz, hv⟩)
  refine ⟨y, B, color, hy, budget, ?_, ?_⟩
  · intro k i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have cancel : flip (flip y (B k)) {i} = flip y ((B k).erase i) := by
      funext t
      by_cases ht : t = i
      · subst t; simp [flip, hi]
      · simp [flip, ht]
    rw [cancel]
    suffices he : f (flip y ((B k).erase i)) = f y by
      rw [he]
      exact (hy k).symm
    by_contra hn
    let V (t : K) := if t = k then (B t).erase i else B t
    have sub (t : K) : V t ⊆ B t := by
      dsimp only [V]
      split
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.rfl
    have hv (t : K) : f (flip y (V t)) ≠ f y := by
      by_cases ht : t = k
      · subst t; simpa [V] using hn
      · simpa [V, ht] using hy t
    have hl (j : I) : load w V j ≤ load w B j := by
      unfold load
      apply Finset.sum_le_sum
      intro t _
      by_cases hm : j ∈ V t
      · simp [hm, sub t hm]
      · by_cases hb : j ∈ B t <;> simp [hm, hb, (hw t).le]
    apply not_lt_of_ge (opt y V color hv fun j => (hl j).trans (budget j))
    unfold vol
    apply Finset.sum_lt_sum
    · intro t _
      apply mul_le_mul_of_nonneg_left _ (hw t).le
      exact_mod_cast Finset.card_le_card (sub t)
    · refine ⟨k, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (hw k)⟩
      have ha : i ∉ V k := by simp [V]
      have hlt : (V k).card < (B k).card := lt_of_not_ge fun h =>
        ha ((Finset.eq_of_subset_of_card_le (sub k) h).symm ▸ hi)
      exact_mod_cast hlt
  · let D (k : K) := edges f (flip y (B k)) \ B k
    intro i hi
    change load w B i ≤ load w D i
    by_contra! h
    let V (k : K) := if i ∈ B k then (B k).erase i
      else if i ∈ D k then insert i (B k) else B k
    have other (j : I) (hj : j ≠ i) : load w V j = load w B j := by
      unfold load
      apply Finset.sum_congr rfl
      intro k _
      by_cases hb : i ∈ B k <;> by_cases hd : i ∈ D k <;> simp [V, hb, hd, hj]
    have changed : load w V i = load w D i := by
      unfold load
      apply Finset.sum_congr rfl
      intro k _
      by_cases hb : i ∈ B k
      · have hd : i ∉ D k := fun hm => (Finset.mem_sdiff.mp hm).2 hb
        simp [V, hb, hd]
      · by_cases hd : i ∈ D k <;> simp [V, hb, hd]
    have shrink (j : I) : load w V j ≤ load w B j := by
      by_cases hj : j = i
      · subst j; exact changed.trans_le h.le
      · exact (other j hj).le
    have same : f (flip y {i}) = f y := by simpa [edges] using hi
    have survive (k : K) : f (flip (flip y {i}) (V k)) ≠ f (flip y {i}) := by
      by_cases hb : i ∈ B k
      · have cancel : flip (flip y {i}) ((B k).erase i) = flip y (B k) := by
          funext t
          by_cases ht : t = i
          · subst t; simp [flip, hb]
          · simp [flip, ht]
        simpa only [V, if_pos hb, cancel, same] using hy k
      · by_cases hd : i ∈ D k
        · have cancel : flip (flip y {i}) (insert i (B k)) = flip y (B k) := by
            funext t
            by_cases ht : t = i
            · subst t; simp [flip, hb]
            · simp [flip, ht]
          simpa only [V, if_neg hb, if_pos hd, cancel, same] using hy k
        · have hn : i ∉ edges f (flip y (B k)) :=
            fun hm => hd (Finset.mem_sdiff.mpr ⟨hm, hb⟩)
          have he : f (flip (flip y (B k)) {i}) = f (flip y (B k)) := by
            simpa [edges] using hn
          have comm : flip (flip y {i}) (B k) = flip (flip y (B k)) {i} := by
            funext t
            by_cases ht : t = i
            · subst t; simp [flip, hb]
            · simp [flip, ht]
          simpa only [V, if_neg hb, if_neg hd, comm, he, same] using hy k
    have hm := opt (flip y {i}) V (same.trans color) survive
      (fun j => (shrink j).trans (budget j))
    rw [← sum_load w B, ← sum_load w V] at hm
    exact not_lt_of_ge hm (Finset.sum_lt_sum (fun j _ => shrink j)
      ⟨i, Finset.mem_univ _, changed.trans_lt h⟩)

theorem two_side_cut {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (a b : ℕ)
    (baseCap : ∀ z, f z = f x → sensitivityAt f z ≤ a)
    (oppositeCap : ∀ z, f z ≠ f x → sensitivityAt f z ≤ b)
    (W : K → Finset I) (w : K → ℝ)
    (hw : ∀ k, 0 < w k) (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (unitLoad : ∀ i : I, (∑ k, if i ∈ W k then w k else 0) ≤ 1) :
    4 * (∑ k, w k) ≤ (∑ k, w k) * (b : ℝ) + 3 * (a : ℝ) := by
  classical
  obtain ⟨y, B, color, hy, budget, inside, neutral⟩ :=
    balanced_pack f x W w hw hit unitLoad
  have rootCap : (edges f y).card ≤ a := baseCap y color
  have endCap (k : K) : (edges f (flip y (B k))).card ≤ b :=
    oppositeCap _ (fun h => hy k (h.trans color.symm))
  let D (k : K) := edges f (flip y (B k)) \ B k
  have endpoint (k : K) : (B k).card + (D k).card ≤ b := by
    have hd : Disjoint (B k) (D k) := Finset.disjoint_left.mpr fun j hj hm =>
      (Finset.mem_sdiff.mp hm).2 hj
    rw [← Finset.card_union_of_disjoint hd]
    apply le_trans (Finset.card_le_card ?_) (endCap k)
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact inside k h
    · exact (Finset.mem_sdiff.mp h).1
  have total : vol w B + vol w D ≤ (∑ k, w k) * (b : ℝ) := by
    unfold vol
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw k).le
    exact_mod_cast endpoint k
  have upper : vol w B ≤ vol w D + (a : ℝ) := by
    calc
      _ = ∑ i, load w B i := (sum_load w B).symm
      _ ≤ ∑ i, (load w D i + if i ∈ edges f y then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ edges f y
        · have h0 : 0 ≤ load w D i := by
            unfold load
            apply Finset.sum_nonneg
            intro k _
            split
            · exact (hw k).le
            · exact le_rfl
          rw [if_pos hi]
          linarith only [budget i, h0]
        · simpa only [if_neg hi, add_zero] using neutral i hi
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, sum_load w D, sum_mask, one_mul]
        exact add_le_add (le_refl (vol w D))
          (show ((edges f y).card : ℝ) ≤ (a : ℝ) by exact_mod_cast rootCap)
  let R (k : K) := B k ∩ edges f y
  have two (k : K) : 2 ≤ (B k).card + (R k).card := by
    by_cases h : (B k).card = 1
    · obtain ⟨i, he⟩ := Finset.card_eq_one.mp h
      have hi : i ∈ edges f y := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa only [he] using hy k⟩
      have hp : 0 < (R k).card := Finset.card_pos.mpr
        ⟨i, Finset.mem_inter.mpr ⟨by simp [he], hi⟩⟩
      omega
    · have hn : (B k).card ≠ 0 := by
        intro h0
        have he : B k = ∅ := Finset.card_eq_zero.mp h0
        have hempty : flip y (∅ : Finset I) = y := by
          funext j
          simp [flip]
        exact hy k (by rw [he, hempty])
      omega
  have lower : (∑ k, w k) * 2 ≤ vol w B + vol w R := by
    unfold vol
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw k).le
    exact_mod_cast two k
  have root : vol w R ≤ (a : ℝ) := by
    rw [← sum_load w R]
    calc
      _ ≤ ∑ i : I, if i ∈ edges f y then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ edges f y
        · simpa [load, R, hi] using budget i
        · simp [load, R, hi]
      _ ≤ _ := by rw [sum_mask, one_mul]; exact_mod_cast rootCap
  linarith only [upper, total, lower, root]

theorem mass_le_nine_of_sensitivity_le_three {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hs : sensitivity f ≤ 3)
    (x : I → Bool) (W : K → Finset I) (w : K → ℝ)
    (hw : ∀ k, 0 < w k) (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (unitLoad : ∀ i : I, (∑ k, if i ∈ W k then w k else 0) ≤ 1) :
    (∑ k, w k) ≤ 9 := by
  have cap (z : I → Bool) : sensitivityAt f z ≤ 3 :=
    le_trans (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ z)) hs
  have cut := two_side_cut f x 3 3 (fun z _ => cap z) (fun z _ => cap z)
    W w hw hit unitLoad
  norm_num at cut
  linarith only [cut]

end FractionalShift
```
