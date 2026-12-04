```lean
namespace PairDrift

private noncomputable def E {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem memE {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ E f x ↔ f (flip x {i}) ≠ f x := by
  simp [E]

private theorem stay {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) {i : I} (h : i ∉ E f x) : f (flip x {i}) = f x :=
  not_ne_iff.mp fun hn => h ((memE f x i).mpr hn)

private theorem comm {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext t
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [flip, ha, hb]

private theorem keep {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) (A : Finset I) (i : I)
    (hit : f (flip y A) ≠ f y) (hr : i ∉ E f y) (he : i ∉ E f (flip y A)) :
    f (flip (flip y {i}) A) ≠ f (flip y {i}) := by
  rw [comm, stay f _ he, stay f _ hr]
  exact hit

private def hasOne {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (y : I → Bool) (B : Finset I) : Prop := ∃ j ∈ B, j ∈ E f y

private noncomputable def price {I : Type} [Fintype I] (b : ℝ)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) : ℝ :=
  if hasOne f y B then b else if f (flip y B) ≠ f y then 1 else 0

private noncomputable def drift {I : Type} [Fintype I] (b : ℝ)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) (i : I) : ℝ :=
  if i ∈ E f y then 0 else price b f (flip y {i}) B - price b f y B

private theorem price_nonneg {I : Type} [Fintype I] {b : ℝ} (hb : 0 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) :
    0 ≤ price b f y B := by
  unfold price
  split_ifs <;> linarith

private theorem price_hit {I : Type} [Fintype I] {b : ℝ} (hb : 1 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I)
    (h : f (flip y B) ≠ f y) : 1 ≤ price b f y B := by
  unfold price
  split_ifs <;> simp_all

private theorem mask {I : Type} [Fintype I] (T : Finset I) (a : ℝ) :
    (∑ i : I, if i ∈ T then a else 0) = a * (T.card : ℝ) := by
  classical
  have he : Finset.univ.filter (fun i : I => i ∈ T) = T := by ext i; simp
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i : I => i ∈ T), a := by
      rw [Finset.sum_filter]
    _ = _ := by simp [he, nsmul_eq_mul, mul_comm]

private theorem room {I : Type} (A T : Finset I) (hs : A ⊆ T) :
    (A.card : ℝ) + ((T \ A).card : ℝ) ≤ (T.card : ℝ) := by
  classical
  have hd : Disjoint A (T \ A) := Finset.disjoint_left.mpr fun i hi hm =>
    (Finset.mem_sdiff.mp hm).2 hi
  have hc : A.card + (T \ A).card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint hd]
    apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hs h
    · exact (Finset.mem_sdiff.mp h).1
  exact_mod_cast hc

set_option maxHeartbeats 1000000 in
private theorem row_cut {I : Type} [Fintype I] (b : ℝ) (hb : 1 ≤ b)
    (f : (I → Bool) → Bool) (y : I → Bool) (B : Finset I) (width : B.card ≤ 2)
    (cap : ∀ z, f z ≠ f y → ((E f z).card : ℝ) ≤ b) :
    b * price b f y B ≤ (if hasOne f y B then b * (2*b-1) else 0) +
      ∑ i, drift b f y B i := by
  classical
  have hb0 : 0 ≤ b := by linarith
  by_cases sg : hasOne f y B
  · obtain ⟨j, hj, hjy⟩ := sg
    have old : price b f y B = b := by
      simp [price, show hasOne f y B from ⟨j,hj,hjy⟩]
    have hit := (memE f y j).mp hjy
    have back : flip (flip y {j}) {j} = y := by
      funext t
      by_cases h : t = j <;> simp [flip, h]
    have internal : {j} ⊆ E f (flip y {j}) := by
      apply Finset.singleton_subset_iff.mpr
      exact (memE f _ j).mpr (by rw [back]; exact hit.symm)
    let D := E f (flip y {j}) \ {j}
    have hd : (1 : ℝ) + (D.card : ℝ) ≤ b := by
      simpa [D] using (room {j} _ internal).trans (cap _ hit)
    have point (i : I) : (if i ∈ D then -b else 0) ≤ drift b f y B i := by
      by_cases hr : i ∈ E f y
      · rw [drift, if_pos hr]
        split_ifs <;> linarith
      · rw [drift, if_neg hr, old]
        by_cases hm : i ∈ D
        · rw [if_pos hm]
          linarith only [price_nonneg hb0 f (flip y {i}) B]
        · have ne : i ≠ j := fun e => hr (e ▸ hjy)
          have he : i ∉ E f (flip y {j}) := fun h =>
            hm (Finset.mem_sdiff.mpr ⟨h, by simpa using ne⟩)
          have alive := keep f y {j} i hit hr he
          have sg' : hasOne f (flip y {i}) B := ⟨j,hj,(memE f _ j).mpr alive⟩
          simp [hm, price, sg']
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
    rw [mask] at total
    rw [old, if_pos (show hasOne f y B from ⟨j,hj,hjy⟩)]
    nlinarith only [total, mul_le_mul_of_nonneg_left hd hb0]
  · by_cases hit : f (flip y B) ≠ f y
    · have old : price b f y B = 1 := by simp [price, sg, hit]
      have neutral (i : I) (hi : i ∈ B) : i ∉ E f y := fun h => sg ⟨i,hi,h⟩
      have h2 : B.card = 2 := by
        have h0 : B.card ≠ 0 := by
          intro h
          have he := Finset.card_eq_zero.mp h
          have ef : flip y (∅ : Finset I) = y := by funext t; simp [flip]
          exact hit (by rw [he, ef])
        have h1 : B.card ≠ 1 := by
          intro h
          obtain ⟨j, he⟩ := Finset.card_eq_one.mp h
          apply sg
          refine ⟨j, by simp [he], (memE f _ _).mpr ?_⟩
          simpa only [he] using hit
        omega
      have mate (i : I) (hi : i ∈ B) : ∃ j ∈ B, B.erase i = {j} := by
        have hc : (B.erase i).card = 1 := by rw [Finset.card_erase_of_mem hi, h2]
        obtain ⟨j, he⟩ := Finset.card_eq_one.mp hc
        exact ⟨j, Finset.mem_of_mem_erase (by rw [he]; simp), he⟩
      have internal : B ⊆ E f (flip y B) := by
        intro i hi
        obtain ⟨j, hj, he⟩ := mate i hi
        have cancel : flip (flip y B) {i} = flip y (B.erase i) := by
          funext t
          by_cases ht : t = i
          · subst t; simp [flip, hi]
          · simp [flip, ht]
        apply (memE f _ _).mpr
        rw [cancel, he, stay f y (neutral j hj)]
        exact hit.symm
      let D := E f (flip y B) \ B
      have hd : (2 : ℝ) + (D.card : ℝ) ≤ b := by
        simpa [D, h2] using (room B _ internal).trans (cap _ hit)
      have point (i : I) :
          (if i ∈ B then b-1 else 0) + (if i ∈ D then (-1 : ℝ) else 0) ≤
            drift b f y B i := by
        by_cases hi : i ∈ B
        · obtain ⟨j, hj, he⟩ := mate i hi
          have cancel : flip (flip y {i}) (B.erase i) = flip y B := by
            funext t
            by_cases ht : t = i
            · subst t; simp [flip, hi]
            · simp [flip, ht]
          rw [he] at cancel
          have sg' : hasOne f (flip y {i}) B := by
            refine ⟨j, hj, (memE f _ _).mpr ?_⟩
            rw [cancel, stay f y (neutral i hi)]
            exact hit
          have hm : i ∉ D := fun h => (Finset.mem_sdiff.mp h).2 hi
          simp only [if_pos hi, if_neg hm, add_zero, drift, if_neg (neutral i hi), old]
          simp [price, sg']
        · rw [if_neg hi, zero_add]
          by_cases hr : i ∈ E f y
          · rw [drift, if_pos hr]
            split_ifs <;> norm_num
          · rw [drift, if_neg hr, old]
            by_cases hm : i ∈ D
            · rw [if_pos hm]
              linarith only [price_nonneg hb0 f (flip y {i}) B]
            · have he : i ∉ E f (flip y B) := fun h =>
                hm (Finset.mem_sdiff.mpr ⟨h,hi⟩)
              rw [if_neg hm]
              linarith only [price_hit hb f _ B (keep f y B i hit hr he)]
      have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
      rw [Finset.sum_add_distrib, mask, mask, h2] at total
      norm_num at total
      rw [old, if_neg sg]
      linarith only [total, hd]
    · have old : price b f y B = 0 := by simp [price, sg, hit]
      rw [old, mul_zero, if_neg sg, zero_add]
      apply Finset.sum_nonneg
      intro i _
      unfold drift
      split
      · exact le_rfl
      · rw [old, sub_zero]
        exact price_nonneg hb0 _ _ _

/-- A unit-load fractional packing supported on singletons and pairs has mass
at most `a * (2*b-1)`, with separate sensitivity caps for the two colors. -/
set_option maxHeartbeats 1000000 in
theorem rank_two_product {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (a b : ℝ) (hb : 1 ≤ b)
    (baseCap : ∀ z, f z = f x → (sensitivityAt f z : ℝ) ≤ a)
    (oppCap : ∀ z, f z ≠ f x → (sensitivityAt f z : ℝ) ≤ b)
    (W : K → Finset I) (w : K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (width : ∀ k, (W k).card ≤ 2) (hit : ∀ k, f (flip x (W k)) ≠ f x)
    (load : ∀ i : I, (∑ k, if i ∈ W k then w k else 0) ≤ 1) :
    (∑ k, w k) ≤ (2*b-1)*a := by
  classical
  let score (z : I → Bool) := ∑ k, w k * price b f z (W k)
  let Y : Finset (I → Bool) := Finset.univ.filter fun z => f z = f x
  have hx : x ∈ Y := by simp [Y]
  obtain ⟨y, hy, opt⟩ := Y.exists_max_image score ⟨x,hx⟩
  have color : f y = f x := (Finset.mem_filter.mp hy).2
  have cap (z : I → Bool) (h : f z ≠ f y) : ((E f z).card : ℝ) ≤ b :=
    oppCap z (fun e => h (e.trans color.symm))
  have mass : (∑ k, w k) ≤ score y := by
    apply le_trans _ (opt x hx)
    apply Finset.sum_le_sum
    intro k _
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (price_hit hb f x (W k) (hit k)) (hw k)
  have noGain (i : I) : (∑ k, w k * drift b f y (W k) i) ≤ 0 := by
    by_cases hi : i ∈ E f y
    · simp [drift, hi]
    · simp only [drift, if_neg hi, mul_sub, Finset.sum_sub_distrib, sub_nonpos]
      exact opt _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stay f y hi).trans color⟩)
  have flow : (∑ k, ∑ i, w k * drift b f y (W k) i) ≤ 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos fun i _ => noGain i
  let charge (k : K) (i : I) := if i ∈ E f y ∧ i ∈ W k then w k else 0
  have charge0 (k : K) (i : I) : 0 ≤ charge k i := by
    dsimp [charge]
    split <;> simp [hw]
  have cover : (∑ k, if hasOne f y (W k) then w k else 0) ≤ a := by
    calc
      _ ≤ ∑ k, ∑ i, charge k i := by
        apply Finset.sum_le_sum
        intro k _
        by_cases h : hasOne f y (W k)
        · rw [if_pos h]
          obtain ⟨i, hi, he⟩ := h
          have hu := Finset.single_le_sum (s := Finset.univ)
            (fun j _ => charge0 k j) (Finset.mem_univ i)
          simpa only [charge, if_pos (And.intro he hi)] using hu
        · rw [if_neg h]
          exact Finset.sum_nonneg fun i _ => charge0 k i
      _ = ∑ i, ∑ k, charge k i := Finset.sum_comm
      _ ≤ ∑ i : I, if i ∈ E f y then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ E f y
        · simpa [charge, hi] using load i
        · simp [charge, hi]
      _ ≤ a := by
        rw [mask, one_mul]
        exact baseCap y color
  let c := b*(2*b-1)
  have hc : 0 ≤ c := by dsimp [c]; apply mul_nonneg <;> linarith
  have paid : (∑ k, w k * (if hasOne f y (W k) then c else 0)) ≤ a*c := by
    calc
      _ = ∑ k, (if hasOne f y (W k) then w k else 0)*c := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : hasOne f y (W k) <;> simp [h]
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right cover hc
  have bound : b * score y ≤ a*c := by
    calc
      _ = ∑ k, w k * (b * price b f y (W k)) := by
        dsimp only [score]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ k, w k * ((if hasOne f y (W k) then c else 0) +
          ∑ i, drift b f y (W k) i) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_left (row_cut b hb f y (W k) (width k) cap) (hw k)
      _ ≤ a*c := by
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        linarith only [paid, flow]
  apply mass.trans
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad (show 0 < b by linarith)
  dsimp only [c] at bound
  nlinarith only [strict, bound]

end PairDrift
```
