```lean
namespace ParentPatternCuts

private theorem skew_row_min {V : Type} (M : Matrix V V ℤ)
    (hM : ∀ i j, M i j = -M j i) (s : Finset V) (hs : s.Nonempty)
    (x : V → ℤ) (hx : ∀ i, 0 ≤ x i) :
    ∃ i ∈ s, (∑ j ∈ s, M i j * x j) ≤ 0 := by
  classical
  by_contra! bad
  have skew_sum : (∑ i ∈ s, x i * (∑ j ∈ s, M i j * x j)) =
      -(∑ i ∈ s, x i * (∑ j ∈ s, M i j * x j)) := by
    calc
      _ = ∑ j ∈ s, ∑ i ∈ s, x i * (M i j * x j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ j ∈ s, ∑ i ∈ s, -(x j * (M j i * x i)) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hM i j]
        ring
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  by_cases hp : ∃ i ∈ s, 0 < x i
  · obtain ⟨i, hi, hxi⟩ := hp
    have hpos : 0 < ∑ k ∈ s, x k * (∑ j ∈ s, M k j * x j) :=
      Finset.sum_pos' (fun k hk => mul_nonneg (hx k) (bad k hk).le)
        ⟨i, hi, mul_pos hxi (bad i hi)⟩
    omega
  · obtain ⟨i, hi⟩ := hs
    have hz (j : V) (hj : j ∈ s) : x j = 0 :=
      le_antisymm (le_of_not_gt fun h => hp ⟨j, hj, h⟩) (hx j)
    have he : (∑ j ∈ s, M i j * x j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
    exact (not_lt_of_ge he.le) (bad i hi)

private theorem skew_glues_bounded (n : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V], Fintype.card V ≤ n →
      ∀ M : Matrix V V ℤ, (∀ i j, M i j = -M j i) → PooledGlue.Glues M := by
  induction n with
  | zero =>
    intro V _ _ hn
    have hp : 0 < Fintype.card V := Fintype.card_pos
    omega
  | succ n ih =>
    intro V _ _ hn M hM
    classical
    have rows (i : V) : ∃ y : V → ℤ, (∀ k, 0 ≤ y k) ∧ (∃ k, 0 < y k) ∧
        ∀ j, j ≠ i → (∑ k, y k * M k j) ≤ 0 := by
      by_cases h : ∃ k : V, k ≠ i
      · obtain ⟨k, hk⟩ := h
        let W := {t : V // t ≠ i}
        letI : Nonempty W := ⟨⟨k, hk⟩⟩
        have hns : ¬ Function.Surjective (fun t : W => t.val) := by
          intro hsur
          obtain ⟨t, ht⟩ := hsur i
          exact t.property ht
        have hsmall : Fintype.card W < Fintype.card V := by
          first
          | exact Fintype.card_lt_of_injective_not_surjective _ Subtype.val_injective hns
          | exact Fintype.card_lt_of_injective_not_surjective Subtype.val_injective hns
          | exact Fintype.card_subtype_lt (x := i) (by simp)
        let N : Matrix W W ℤ := fun a b => M a.val b.val
        obtain ⟨w, hw, ⟨a, ha⟩, hd⟩ :=
          ih W (by omega) N (fun u v => hM u.val v.val)
        let y (v : V) := ∑ t : W, if t.val = v then w t else 0
        have nn (t : W) (v : V) : 0 ≤ (if t.val = v then w t else 0) := by
          split
          · exact hw t
          · exact le_rfl
        refine ⟨y, fun v => Finset.sum_nonneg (fun t _ => nn t v), ?_, ?_⟩
        · refine ⟨a.val, ha.trans_le ?_⟩
          have hb := Finset.single_le_sum (s := Finset.univ)
            (f := fun t : W => if t.val = a.val then w t else 0)
            (fun t _ => nn t a.val) (Finset.mem_univ a)
          simpa only [y, if_pos rfl] using hb
        · intro j hj
          calc
            (∑ k, y k * M k j) =
                ∑ t : W, ∑ k : V, (if t.val = k then w t else 0) * M k j := by
                  simp only [y, Finset.sum_mul]
                  exact Finset.sum_comm
            _ = ∑ t : W, w t * M t.val j := by simp [ite_mul]
            _ ≤ 0 := hd (⟨j, hj⟩ : W)
      · exact ⟨fun _ => 1, fun _ => zero_le_one, ⟨i, zero_lt_one⟩,
          fun j hj => (h ⟨j, hj⟩).elim⟩
    choose y hy hp ho using rows
    let Y : Matrix V V ℤ := fun i j => y i j
    have hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0 := ho
    by_contra hng
    have hn' : ¬ PooledGlue.Glues (Y * M) :=
      fun h => hng ((PooledGlue.glues_iff_global Y M hy hp hoff).mp h)
    obtain ⟨x, d, hd, hx, he⟩ :=
      PooledGlue.weights_of_no_glue Y M hy hp hoff hn'
    obtain ⟨i, _, hi⟩ :=
      skew_row_min M hM Finset.univ Finset.univ_nonempty x (fun j => (hx j).le)
    change M.mulVec x i ≤ 0 at hi
    rw [he i] at hi
    exact hd.not_ge hi

private theorem rectangle_weights {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) :
    ∃ y : V → ℤ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      ∀ S U C : Finset V, U.Nonempty →
        (∀ a ∈ S, ∀ u ∈ U, r a u) →
        (∀ u ∈ U, ∀ a, r u a → a ∉ U → a ∈ C) →
        S.sum y ≤ C.sum y := by
  classical
  let M : Matrix V V ℤ := fun a b =>
    (if r a b then 1 else 0) - (if r b a then 1 else 0)
  have hM (i j : V) : M i j = -M j i := by dsimp only [M]; ring
  obtain ⟨y, hy, hp, hd⟩ := skew_glues_bounded (Fintype.card V) V le_rfl M hM
  refine ⟨y, hy, hp, ?_⟩
  intro S U C hU dom exits
  obtain ⟨k, hk, hmin⟩ := skew_row_min M hM U hU y hy
  have term (a : V) : (if a ∈ S then y a else 0) ≤
      y a * M a k + (if a ∈ U then M k a * y a else 0) +
        (if a ∈ C then y a else 0) := by
    by_cases hu : a ∈ U
    · have hs : a ∉ S := fun ha => hr.loopless a (dom a ha a hu)
      rw [if_neg hs, if_pos hu, hM a k]
      split_ifs <;> nlinarith only [hy a]
    · by_cases hs : a ∈ S
      · have hak := dom a hs k hk
        by_cases hc : a ∈ C <;>
          simp [hu, hs, hc, M, hak, hr.asymmetric hak] <;> linarith [hy a]
      · by_cases hka : r k a
        · have hc := exits k hk a hka hu
          simp [hu, hs, hc, M, hka, hr.asymmetric hka]
        · by_cases hak : r a k <;> by_cases hc : a ∈ C <;>
            simp [hu, hs, hc, M, hka, hak] <;> linarith [hy a]
  have mask (D : Finset V) (f : V → ℤ) :
      (∑ a : V, if a ∈ D then f a else 0) = D.sum f := by
    have hD : Finset.univ.filter (fun a => a ∈ D) = D := by ext a; simp
    simp only [← Finset.sum_filter, hD]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => term a)
  simp only [Finset.sum_add_distrib, mask] at hsum
  have hcol : (∑ a : V, y a * M a k) ≤ 0 := hd k
  linarith only [hsum, hmin, hcol]

/-- On a quasi-transitive support (in particular, on any tournament), a single
integer dual works simultaneously for every choice of a parent subset at every
head. `C` need only contain the predecessors of `S` that lie outside `S`. -/
theorem quasiTransitive_parent_pattern_certificate {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r)
    (hpath : ∀ {s u t}, r s u → r u t → r s t ∨ r t s) :
    ∃ y : V → ℤ, (∀ t, 0 ≤ y t) ∧ (∃ t, 0 < y t) ∧
      ∀ (j : V) (S C : Finset V), (∀ s ∈ S, r s j) →
        (∀ t, t ∉ S → (∃ s ∈ S, r t s) → t ∈ C) →
        S.sum y ≤ C.sum y := by
  classical
  obtain ⟨y, hy, hp, cut⟩ := rectangle_weights r hr
  refine ⟨y, hy, hp, ?_⟩
  intro j S C hj hC
  let U := Finset.univ.filter (fun u => ∀ s ∈ S, r s u)
  have memU (u : V) : u ∈ U ↔ ∀ s ∈ S, r s u := by simp [U]
  apply cut S U C ⟨j, (memU j).mpr hj⟩ (fun s hs u hu => (memU u).mp hu s hs)
  intro u hu t hut htu
  have htS : t ∉ S := fun ht => hr.asymmetric ((memU u).mp hu t ht) hut
  apply hC t htS
  by_contra hn
  apply htu
  apply (memU t).mpr
  intro s hs
  exact (hpath ((memU u).mp hu s hs) hut).resolve_right (fun h => hn ⟨s, hs, h⟩)

end ParentPatternCuts
```
