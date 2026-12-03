```lean
namespace PruneSeparation

private theorem between_sets (L U : Finset ℚ)
    (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ t : ℚ, (∀ l ∈ L, l < t) ∧ ∀ u ∈ U, t < u := by
  by_cases hl : L.Nonempty
  · let l := L.max' hl
    have low (a : ℚ) (ha : a ∈ L) : a ≤ l := L.le_max' a ha
    by_cases hu : U.Nonempty
    · let u := U.min' hu
      have high (a : ℚ) (ha : a ∈ U) : u ≤ a := U.min'_le a ha
      have gap : l < u := h l (L.max'_mem hl) u (U.min'_mem hu)
      exact ⟨(l+u)/2, fun a ha => by linarith [low a ha],
        fun a ha => by linarith [high a ha]⟩
    · exact ⟨l+1, fun a ha => by linarith [low a ha],
        fun a ha => (hu ⟨a, ha⟩).elim⟩
  · by_cases hu : U.Nonempty
    · exact ⟨U.min' hu - 1, fun a ha => (hl ⟨a, ha⟩).elim,
        fun a ha => by linarith [U.min'_le a ha]⟩
    · exact ⟨0, fun a ha => (hl ⟨a, ha⟩).elim, fun a ha => (hu ⟨a, ha⟩).elim⟩

def ev {I : Type} (s : Finset I) (a x : I → ℚ) : ℚ := ∑ j ∈ s, a j * x j

private theorem cone_test {I : Type} (s : Finset I) :
    ∀ C : Set (I → ℚ),
    (∀ a ∈ C, ∀ b ∈ C, ∀ p q : ℚ, 0 < p → 0 < q →
      (fun j => p * a j + q * b j) ∈ C) →
    (∀ a ∈ C, ∃ j ∈ s, a j ≠ 0) →
    ∀ A : Finset (I → ℚ), (∀ a ∈ A, a ∈ C) →
    ∃ x : I → ℚ, ∀ a ∈ A, 0 < ev s a x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro C _ hn A hA
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨j, hj, _⟩ := hn a (hA a ha)
    exact (Finset.notMem_empty j hj).elim
  | @insert i s hi ih =>
    intro C hc hn A hA
    let C' : Set (I → ℚ) := {a | a ∈ C ∧ a i = 0}
    have hc' : ∀ a ∈ C', ∀ b ∈ C', ∀ p q : ℚ, 0 < p → 0 < q →
        (fun j => p*a j + q*b j) ∈ C' := by
      intro a ha b hb p q hp hq
      exact ⟨hc a ha.1 b hb.1 p q hp hq, by simp [ha.2, hb.2]⟩
    have hn' : ∀ a ∈ C', ∃ j ∈ s, a j ≠ 0 := by
      intro a ha
      obtain ⟨j, hj, hj'⟩ := hn a ha.1
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (hj' ha.2).elim
      · exact ⟨j, hs, hj'⟩
    let Z := A.filter (fun a => a i = 0)
    let L := A.filter (fun a => 0 < a i)
    let U := A.filter (fun a => a i < 0)
    let mix (a b : I → ℚ) : I → ℚ := fun j => -b i * a j + a i * b j
    let E := Z ∪ (L ×ˢ U).image (fun t => mix t.1 t.2)
    have hE : ∀ a ∈ E, a ∈ C' := by
      intro a ha
      rcases Finset.mem_union.mp ha with hz | hab
      · obtain ⟨hm, he⟩ := Finset.mem_filter.mp hz
        exact ⟨hA a hm, he⟩
      · obtain ⟨⟨b,c⟩, hbc, rfl⟩ := Finset.mem_image.mp hab
        obtain ⟨hb, hp⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hbc).1
        obtain ⟨hd, hq⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hbc).2
        exact ⟨hc b (hA b hb) c (hA c hd) _ _ (neg_pos.mpr hq) hp, by dsimp [mix]; ring⟩
    obtain ⟨x, hx⟩ := ih C' hc' hn' E hE
    let low (a : I → ℚ) := -ev s a x / a i
    let high (a : I → ℚ) := ev s a x / -a i
    have hcross : ∀ l ∈ L.image low, ∀ u ∈ U.image high, l < u := by
      intro l hl u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      have hm : mix a b ∈ E := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩)
      have evalmix : ev s (mix a b) x = -b i * ev s a x + a i * ev s b x := by
        simp only [ev, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hpos := hx _ hm
      rw [evalmix] at hpos
      apply (div_lt_div_iff₀ (Finset.mem_filter.mp ha).2
        (neg_pos.mpr (Finset.mem_filter.mp hb).2)).mpr
      nlinarith
    obtain ⟨t, htL, htU⟩ := between_sets _ _ hcross
    let y := Function.update x i t
    have hy (a : I → ℚ) : ev (insert i s) a y = a i*t + ev s a x := by
      simp only [ev, Finset.sum_insert hi, y, Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]
    refine ⟨y, fun a ha => ?_⟩
    rw [hy]
    rcases lt_trichotomy (a i) 0 with hneg | he | hpos
    · have h := htU _ (Finset.mem_image_of_mem high (Finset.mem_filter.mpr ⟨ha, hneg⟩))
      have ht := (lt_div_iff₀ (neg_pos.mpr hneg)).mp h
      nlinarith
    · have h := hx a (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, he⟩))
      simpa [he] using h
    · have h := htL _ (Finset.mem_image_of_mem low (Finset.mem_filter.mpr ⟨ha, hpos⟩))
      have ht := (div_lt_iff₀ hpos).mp h
      nlinarith

theorem gordan_rat {I T : Type} [Fintype I] [Fintype T] (A : T → I → ℚ)
    (h : ¬ ∃ x : I → ℚ, ∀ t, 0 < ∑ j, A t j * x j) :
    ∃ y : T → ℚ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧ ∀ j, ∑ t, y t * A t j = 0 := by
  classical
  let C : Set (I → ℚ) := {a | ∃ y : T → ℚ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧
    ∀ j, a j = ∑ t, y t * A t j}
  have hc : ∀ a ∈ C, ∀ b ∈ C, ∀ p q : ℚ, 0 < p → 0 < q →
      (fun j => p*a j + q*b j) ∈ C := by
    rintro a ⟨y, hy, ⟨i, hi⟩, hay⟩ b ⟨z, hz, _, hbz⟩ p q hp hq
    refine ⟨fun t => p*y t + q*z t, fun t => add_nonneg
      (mul_nonneg hp.le (hy t)) (mul_nonneg hq.le (hz t)),
      ⟨i, add_pos_of_pos_of_nonneg (mul_pos hp hi) (mul_nonneg hq.le (hz i))⟩, ?_⟩
    intro j
    simp only [hay, hbz, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  by_contra hn
  have hnz : ∀ a ∈ C, ∃ j ∈ (Finset.univ : Finset I), a j ≠ 0 := by
    rintro a ⟨y, hy, hp, he⟩
    by_contra! hz
    exact hn ⟨y, hy, hp, fun j => by simpa [← he j] using hz j (Finset.mem_univ j)⟩
  let S := Finset.univ.image A
  have hS : ∀ a ∈ S, a ∈ C := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    refine ⟨fun k => if k = t then 1 else 0, fun k => by split <;> norm_num,
      ⟨t, by simp⟩, fun j => ?_⟩
    simp [ite_mul]
  obtain ⟨x, hx⟩ := cone_test Finset.univ C hc hnz S hS
  exact h ⟨x, fun t => hx (A t) (Finset.mem_image_of_mem A (Finset.mem_univ t))⟩

end PruneSeparation
```
