```lean
/-- In the parent-pattern search, `p j` is the head of column `j` and `D i j`
is its contribution to row `i`. Any strict rational certificate can be thinned
to at most one column per surviving head, preserving each surviving gap exactly.
No assumption on the signs of the individual contributions is needed. -/
theorem thin_parent_pattern_certificate {I J : Type} [Fintype J] [Nonempty J]
    (p : J → I) (D : I → J → ℚ) (w : J → ℚ)
    (hw : ∀ j, 0 < w j) (gap : ∀ a, 0 < ∑ j, w j * D (p a) j) :
    ∃ (s : Finset J) (x : J → ℚ), s.Nonempty ∧ Set.InjOn p (s : Set J) ∧
      (∀ j ∈ s, 0 < x j) ∧ ∀ a ∈ s,
        (∑ j ∈ s, x j * D (p a) j) = ∑ j, w j * D (p a) j := by
  classical
  let g (i : I) := ∑ j, w j * D i j
  let F (s : Finset J) : Prop := s.Nonempty ∧ ∃ x : J → ℚ,
    (∀ j ∈ s, 0 < x j) ∧ ∀ a ∈ s, (∑ j ∈ s, x j * D (p a) j) = g (p a)
  let C := (Finset.univ : Finset (Finset J)).filter F
  have memC (s : Finset J) : s ∈ C ↔ F s := by simp [C]
  have hC : C.Nonempty :=
    ⟨Finset.univ, (memC _).mpr ⟨Finset.univ_nonempty, w,
      fun j _ => hw j, fun _ _ => rfl⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image C (fun t => t.card) hC
  obtain ⟨hsn, x, hx, hrow⟩ := (memC s).mp hs
  refine ⟨s, x, hsn, ?_, hx, hrow⟩
  intro a ha b hb hab
  by_contra hne

  -- Row b repeats row a, so deleting its constraint leaves a nontrivial kernel.
  let K := s.erase b
  let M : Matrix (↥s) (↥K) ℚ := fun t k => D (p k.val) t.val
  let f := Matrix.vecMulLinear M
  have hlt : Fintype.card (↥K) < Fintype.card (↥s) := by
    have h : K.card < s.card := by
      change (s.erase b).card < s.card
      rw [Finset.card_erase_of_mem hb]
      have := Finset.card_pos.mpr hsn
      omega
    simpa using h
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh : Module.finrank ℚ (↥s → ℚ) ≤ Module.finrank ℚ (↥K → ℚ) :=
      LinearMap.finrank_le_finrank_of_injective hi
    exact hlt.not_ge (by simpa using hh)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨u, v, he, huv⟩ := hn
  let l := u - v
  have hl : f l = 0 := by
    change f (u - v) = 0
    rw [map_sub, he, sub_self]
  have hex : ∃ c : ↥s, l c ≠ 0 := by
    by_contra! h
    exact huv (funext fun t => sub_eq_zero.mp (h t))
  obtain ⟨c, hc⟩ := hex
  let d (j : J) : ℚ := if h : j ∈ s then l c * l ⟨j, h⟩ else 0
  have hdc : 0 < d c.val := by
    have h : 0 < l c * l c := by
      rcases lt_or_gt_of_ne hc with h | h
      · exact mul_pos_of_neg_of_neg h h
      · exact mul_pos h h
    simpa [d, c.property] using h
  have zeroK (k : ↥K) : (∑ j ∈ s, d j * D (p k.val) j) = 0 := by
    have ek : (∑ t : ↥s, l t * D (p k.val) t.val) = 0 := congrFun hl k
    calc
      _ = ∑ t : ↥s, d t.val * D (p k.val) t.val := by
        first
        | exact (Finset.sum_attach s (fun j => d j * D (p k.val) j)).symm
        | symm
          refine Finset.sum_bij (fun (t : ↥s) _ => t.val) ?_ ?_ ?_ ?_
          · exact fun t _ => t.property
          · exact fun _ _ _ _ h => Subtype.ext h
          · exact fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
          · exact fun _ _ => rfl
      _ = l c * (∑ t : ↥s, l t * D (p k.val) t.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp [d, t.property, mul_assoc]
      _ = 0 := by rw [ek, mul_zero]
  have dz (k : J) (hk : k ∈ s) : (∑ j ∈ s, d j * D (p k) j) = 0 := by
    by_cases h : k = b
    · subst k
      rw [← hab]
      exact zeroK ⟨a, Finset.mem_erase.mpr ⟨hne, ha⟩⟩
    · exact zeroK ⟨k, Finset.mem_erase.mpr ⟨h, hk⟩⟩

  -- Move along the kernel until the first positive coefficient becomes zero.
  let pos := s.filter fun j => 0 < d j
  have hpos : pos.Nonempty := ⟨c.val, Finset.mem_filter.mpr ⟨c.property, hdc⟩⟩
  obtain ⟨m, hm, hmle⟩ := Finset.exists_min_image pos (fun j => x j / d j) hpos
  have hms : m ∈ s := (Finset.mem_filter.mp hm).1
  have hmd : 0 < d m := (Finset.mem_filter.mp hm).2
  let q := x m / d m
  have hq : 0 < q := div_pos (hx m hms) hmd
  let z (j : J) := x j - q * d j
  have hz (j : J) (hj : j ∈ s) : 0 ≤ z j := by
    apply sub_nonneg.mpr
    by_cases hd : 0 < d j
    · exact (le_div_iff₀ hd).mp (hmle j (Finset.mem_filter.mpr ⟨hj, hd⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hd)).trans (hx j hj).le
  have hzm : z m = 0 := by
    change x m - (x m / d m) * d m = 0
    field_simp [hmd.ne'] <;> ring
  let t := s.filter fun j => 0 < z j
  have hts : t ⊆ s := Finset.filter_subset _ _
  have hmt : m ∉ t := by
    intro hm'
    have h : 0 < z m := (Finset.mem_filter.mp hm').2
    exact h.ne' hzm
  have hnew (k : J) (hk : k ∈ s) :
      (∑ j ∈ t, z j * D (p k) j) = g (p k) := by
    calc
      _ = ∑ j ∈ s, z j * D (p k) j := by
        apply Finset.sum_subset hts
        intro j hj hjt
        have h : z j ≤ 0 := le_of_not_gt fun hp =>
          hjt (Finset.mem_filter.mpr ⟨hj, hp⟩)
        rw [le_antisymm h (hz j hj), zero_mul]
      _ = (∑ j ∈ s, x j * D (p k) j) - q * (∑ j ∈ s, d j * D (p k) j) := by
        simp only [z, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      _ = g (p k) := by rw [dz k hk, mul_zero, sub_zero, hrow k hk]
  have htn : t.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro ht
    have hp : 0 < ∑ j ∈ t, z j * D (p m) j := by
      rw [hnew m hms]
      exact gap m
    simp [ht] at hp
  have htC : t ∈ C := (memC t).mpr ⟨htn, z,
    fun j hj => (Finset.mem_filter.mp hj).2, fun k hk => hnew k (hts hk)⟩
  have hstrict : t.card < s.card :=
    Finset.card_lt_card (show t ⊂ s from ⟨hts, fun h => hmt (h hms)⟩)
  exact hstrict.not_ge (hmin t htC)
```
