```lean
namespace SlabTrace

-- Form traces using actual sample points, not centers in the projected box.
-- If these components are vertically thin, their endpoints give a packing
-- certificate with no assumption that the projected vertex set is doubling.
theorem make_end_tags {X : Type*} [Fintype X] (t : X → ℝ)
    (E : X → X → Prop) (symmE : ∀ x y, E x y → E y x)
    (r : ℝ) (hr : 0 < r) (jump : ∀ x y, E x y → |t x - t y| < r) :
    ∃ tag : X → X,
      (∀ x y, tag x = tag y ↔ Relation.ReflTransGen E x y) ∧
      (∀ x, tag (tag x) = tag x ∧ t x ≤ t (tag x)) ∧
      (∀ x T, t x ≤ T → T ≤ t (tag x) →
        ∃ z, tag z = tag x ∧ |t z - T| < r) := by
  classical
  have rev {x y : X} (h : Relation.ReflTransGen E x y) :
      Relation.ReflTransGen E y x := by
    induction h with
    | refl => exact .refl
    | tail _ he ih => exact (Relation.ReflTransGen.single (symmE _ _ he)).trans ih
  let C (x : X) := Finset.univ.filter (Relation.ReflTransGen E x)
  have mem (x y : X) : y ∈ C x ↔ Relation.ReflTransGen E x y := by simp [C]
  have ne (x : X) : (C x).Nonempty := ⟨x, (mem x x).mpr .refl⟩
  let best (A : {s : Finset X // s.Nonempty}) :=
    Classical.choose (Finset.exists_max_image A.val t A.property)
  let tag (x : X) := best ⟨C x, ne x⟩
  have spec (x : X) : tag x ∈ C x ∧ ∀ y ∈ C x, t y ≤ t (tag x) :=
    Classical.choose_spec (Finset.exists_max_image (C x) t (ne x))
  have link (x : X) : Relation.ReflTransGen E x (tag x) := (mem ..).mp (spec x).1
  have same {x y : X} (h : Relation.ReflTransGen E x y) : tag x = tag y := by
    apply congrArg best
    apply Subtype.ext
    apply Finset.ext
    intro z
    rw [mem, mem]
    exact ⟨fun hz => (rev h).trans hz, fun hz => h.trans hz⟩
  have cross {a b : X} (path : Relation.ReflTransGen E a b) (T : ℝ) (ha : t a ≤ T) :
      T ≤ t b → ∃ z, Relation.ReflTransGen E a z ∧ |t z - T| < r := by
    induction path with
    | refl =>
      intro hb
      exact ⟨a, .refl, by simpa [le_antisymm ha hb] using hr⟩
    | @tail c d path edge ih =>
      intro hd
      by_cases hc : T ≤ t c
      · exact ih hc
      · obtain ⟨L, U⟩ := abs_lt.mp (jump c d edge)
        exact ⟨d, path.tail edge, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨tag, ?_, ?_, ?_⟩
  · intro x y
    refine ⟨fun he => ?_, same⟩
    exact (link x).trans (he ▸ rev (link y))
  · intro x
    exact ⟨(same (link x)).symm, (spec x).2 x ((mem ..).mpr .refl)⟩
  · intro x T h₁ h₂
    obtain ⟨z, hz, hzt⟩ := cross (link x) T h₁ h₂
    exact ⟨z, (same hz).symm, hzt⟩

theorem thin_component_cap {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ) (tag : S → S)
    (r s : ℝ) (hs : 0 < s) (hr : 2*s ≤ r) (n : ℕ) (hn : 6*r < (2:ℝ)^n*s)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (hadd : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (thin : ∀ x y, tag x = tag y → dist (v x) (v y) ≤ r)
    (short : ∀ x y, dist x y < 2*s → tag x = tag y)
    (endpt : ∀ x, tag (tag x) = tag x ∧ t x ≤ t (tag x))
    (cross : ∀ x T, t x ≤ T → T ≤ t (tag x) →
      ∃ z, tag z = tag x ∧ |t z - T| < r)
    (i : S) (hi : tag i = i) (A : Finset S)
    (later : ∀ j ∈ A, t i ≤ t j ∧
      ∃ x y, tag x = i ∧ tag y = j ∧ dist x y < 2*r) :
    A.card ≤ b^n := by
  classical
  have witness (j : S) (hj : j ∈ A) :
      ∃ z, tag z = j ∧ |t z - t i| ≤ 2*r ∧ dist (v z) (v i) ≤ 4*r := by
    obtain ⟨ord, x, y, hx, hy, near⟩ := later j hj
    have tx := (endpt x).2
    rw [hx] at tx
    have time : ∃ z, tag z = j ∧ |t z - t i| ≤ 2*r := by
      by_cases h : t y ≤ t i
      · obtain ⟨z, hz, hzt⟩ := cross y (t i) h (hy ▸ ord)
        exact ⟨z, hz.trans hy, by linarith⟩
      · refine ⟨y, hy, ?_⟩
        rw [abs_of_nonneg (by linarith : 0 ≤ t y - t i)]
        linarith only [(abs_le.mp (ht x y)).1, tx, near]
    obtain ⟨z, hz, hzt⟩ := time
    refine ⟨z, hz, hzt, ?_⟩
    have hzy := thin z y (hz.trans hy.symm)
    have hxi := thin x i (hx.trans hi.symm)
    have hyx := hv y x
    rw [dist_comm y x] at hyx
    linarith only [hzy, hxi, hyx, near, dist_triangle (v z) (v y) (v i),
      dist_triangle (v y) (v x) (v i)]
  let w (j : S) := if hj : j ∈ A then Classical.choose (witness j hj) else i
  have hw (j : S) (hj : j ∈ A) :
      tag (w j) = j ∧ |t (w j) - t i| ≤ 2*r ∧ dist (v (w j)) (v i) ≤ 4*r := by
    simpa [w, hj] using Classical.choose_spec (witness j hj)
  apply prism_pack_labels hb w s hs n i A
  · intro j hj
    linarith only [hadd (w j) i, (hw j hj).2.1, (hw j hj).2.2, hn]
  · intro j hj k hk hjk
    by_contra! h
    exact hjk ((hw j hj).1.symm.trans ((short _ _ h).trans (hw k hk).1))

end SlabTrace
```
