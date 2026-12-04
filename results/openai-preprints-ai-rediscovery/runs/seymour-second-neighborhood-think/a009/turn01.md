```lean
namespace CollisionPresentation

def Respects {L H : Type} [Mul H] (E : Finset (L × L × L)) (f : L → H) : Prop :=
  ∀ t ∈ E, f t.1 * f t.2.1 = f t.2.2

/-- A collision table gives a counterexample if its weighted row budgets are strict.
Each forbidden equality may be separated in a different finite permutation group. -/
theorem notP_of_collision_table {I L : Type} [Fintype I] [Nonempty I] [Fintype L]
    (A T : I → I → Finset L) (E : Finset (L × L × L))
    (direct : ∀ i j, A i j ⊆ T i j)
    (turn : ∀ i k j, ∀ a ∈ A i k, ∀ b ∈ A k j,
      ∃ c ∈ T i j, (a, b, c) ∈ E)
    (separate : ∀ i j, ∀ a ∈ A i j, ∀ b ∈ A i j, a ≠ b →
      ∃ (n : ℕ) (f : L → Equiv.Perm (Fin n)), Respects E f ∧ f a ≠ f b)
    (noReturn : ∀ i j, ∀ a ∈ A i j, ∀ b ∈ A j i,
      ∃ (n : ℕ) (f : L → Equiv.Perm (Fin n)), Respects E f ∧ f a * f b ≠ 1)
    (x : I → ℕ) (hx : ∀ i, 0 < x i)
    (gap : ∀ i, (∑ j, (T i j).card * x j) < 2 * ∑ j, (A i j).card * x j) :
    ¬ P := by
  classical
  let D := {p : L × L // ∃ i j, p.1 ∈ A i j ∧ p.2 ∈ A i j ∧ p.1 ≠ p.2}
  let B := {p : L × L // ∃ i j, p.1 ∈ A i j ∧ p.2 ∈ A j i}
  have hD (d : D) : ∃ (n : ℕ) (f : L → Equiv.Perm (Fin n)),
      Respects E f ∧ f d.val.1 ≠ f d.val.2 := by
    obtain ⟨i, j, ha, hb, hn⟩ := d.property
    exact separate i j _ ha _ hb hn
  have hB (d : B) : ∃ (n : ℕ) (f : L → Equiv.Perm (Fin n)),
      Respects E f ∧ f d.val.1 * f d.val.2 ≠ 1 := by
    obtain ⟨i, j, ha, hb⟩ := d.property
    exact noReturn i j _ ha _ hb
  choose n f hf hdiff using hD
  choose m g hg hback using hB
  let W := (∀ d : D, Equiv.Perm (Fin (n d))) × (∀ d : B, Equiv.Perm (Fin (m d)))
  let lab (a : L) : W := (fun d => f d a, fun d => g d a)
  have law {a b c : L} (he : (a, b, c) ∈ E) : lab a * lab b = lab c := by
    apply Prod.ext
    · funext d
      exact hf d (a, b, c) he
    · funext d
      exact hg d (a, b, c) he
  have distinct (i j : I) : Set.InjOn lab (A i j : Set L) := by
    intro a ha b hb he
    by_contra hn
    let d : D := ⟨(a, b), i, j, ha, hb, hn⟩
    exact hdiff d (congrFun (congrArg Prod.fst he) d)
  have noBack {i j : I} {a b : L} (ha : a ∈ A i j) (hb : b ∈ A j i) :
      lab a * lab b ≠ 1 := by
    intro he
    let d : B := ⟨(a, b), i, j, ha, hb⟩
    exact hback d (congrFun (congrArg Prod.snd he) d)
  let r (s t : I × W) : Prop := ∃ a ∈ A s.1 t.1, s.2 * lab a = t.2
  have asymm (s t : I × W) : r s t → ¬ r t s := by
    rintro ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    have he : s.2 * (lab a * lab b) = s.2 * 1 := by
      rw [← mul_assoc, ea, eb, mul_one]
    exact noBack ha hb (mul_left_cancel he)
  have hr : IsOriented r :=
    ⟨fun s h => asymm s s h h, fun {_ _} h => asymm _ _ h⟩
  let w (t : I × W) := x t.1
  apply notP_of_weighted_gap hr w (fun t => hx t.1)
  intro s
  let sh (a : L) := s.2 * lab a
  let bag (U : I → Finset L) : Finset (I × W) :=
    Finset.univ.filter fun t => t.2 ∈ (U t.1).image sh
  have mass (U : I → Finset L) :
      (bag U).sum w = ∑ j, ((U j).image sh).card * x j := by
    change (∑ t ∈ Finset.univ.filter (fun t : I × W => t.2 ∈ (U t.1).image sh),
      x t.1) = _
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ z : W, if z ∈ (U j).image sh then x j else 0) = _
    have eqf : Finset.univ.filter (fun z : W => z ∈ (U j).image sh) =
        (U j).image sh := by ext z; simp
    rw [← Finset.sum_filter, eqf, Finset.sum_const, nsmul_eq_mul]
  have firstEq : firstNeighbors r s = bag (A s.1) := by
    ext t
    simp only [firstNeighbors, bag, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, r, sh]
  have firstMass : (firstNeighbors r s).sum w = ∑ j, (A s.1 j).card * x j := by
    rw [firstEq, mass]
    refine Finset.sum_congr rfl fun j _ => ?_
    have inj : Set.InjOn sh (A s.1 j : Set L) := by
      intro a ha b hb h
      exact distinct s.1 j ha hb (mul_left_cancel
        (show s.2 * lab a = s.2 * lab b from h))
    rw [Finset.card_image_of_injOn inj]
  have inc : firstNeighbors r s ∪ secondNeighbors r s ⊆ bag (T s.1) := by
    intro t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
    simp only [Finset.mem_union, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and, r] at ht
    rcases ht with ⟨a, ha, ea⟩ | ⟨_, _, u, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    · exact ⟨a, direct _ _ ha, ea⟩
    · obtain ⟨c, hc, he⟩ := turn s.1 u.1 t.1 a ha b hb
      refine ⟨c, hc, ?_⟩
      change s.2 * lab c = t.2
      rw [← law he, ← mul_assoc, ea, eb]
  have disj : Disjoint (firstNeighbors r s) (secondNeighbors r s) := by
    rw [Finset.disjoint_left]
    intro t ht hs
    simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht hs
    exact hs.2.1 ht
  have bound : (firstNeighbors r s).sum w + (secondNeighbors r s).sum w ≤
      ∑ j, (T s.1 j).card * x j := calc
    _ = (firstNeighbors r s ∪ secondNeighbors r s).sum w := (Finset.sum_union disj).symm
    _ ≤ (bag (T s.1)).sum w :=
      Finset.sum_le_sum_of_subset_of_nonneg inc (fun t _ _ => Nat.zero_le (w t))
    _ = ∑ j, ((T s.1 j).image sh).card * x j := mass _
    _ ≤ _ := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ Finset.card_image_le
  have hs := gap s.1
  rw [← firstMass] at hs
  omega

end CollisionPresentation
```
