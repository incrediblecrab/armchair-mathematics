```lean
/- A counterexample search can use real scores without choosing their thresholds in
advance. In particular, the `p z` can be signed, heavy-tailed linear combinations
of translates of a candidate polynomial. It suffices to make their mean clipped
edge variation exceed `(hi-lo) * 2^n * C * d * sqrt n`. The extracted witness uses
one of those combinations and changes only its constant coefficient. -/
theorem clippedProjectionWitness {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n d : ℕ} (p : Ω → MvPolynomial (Fin n) ℝ)
    (hmulti : ∀ z, IsMultilinear (p z)) (hdeg : ∀ z, (p z).totalDegree ≤ d)
    (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1)
    (lo hi : ℝ) (hwin : lo < hi) :
    ∃ (z : Ω) (t : ℝ), lo < t ∧ t ≤ hi ∧
      IsMultilinear (p z - MvPolynomial.C t) ∧
      (p z - MvPolynomial.C t).totalDegree ≤ d ∧
      (∑ j, w j * ∑ i : Fin n, ∑ x : Cube n,
        |max lo (min hi (polynomialValue (p j) x)) -
         max lo (min hi (polynomialValue (p j) (flipAt i x)))|) ≤
        (hi-lo) * (2 : ℝ)^n *
          averageSensitivity (polynomialThreshold (p z - MvPolynomial.C t)) := by
  classical
  let v (j : Ω) (x : Cube n) := max lo (min hi (polynomialValue (p j) x))
  let V (j : Ω) := ∑ i : Fin n, ∑ x : Cube n, |v j x - v j (flipAt i x)|
  obtain ⟨z, _, hz⟩ :=
    Finset.exists_max_image (Finset.univ : Finset Ω) V Finset.univ_nonempty
  have hbest : (∑ j, w j * V j) ≤ V z := calc
    _ ≤ ∑ j, w j * V z :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hz j hj) (hw j)
    _ = V z := by rw [← Finset.sum_mul, hw1, one_mul]
  let E (s : ℝ) := ∑ i : Fin n, ∑ x : Cube n,
    |min s (v z x) - min s (v z (flipAt i x))|
  let K := V z / (hi-lo)
  have hK : K * (hi-lo) = V z := div_mul_cancel₀ _ (sub_ne_zero.mpr hwin.ne')
  have floor' (x : Cube n) : min lo (v z x) = lo :=
    min_eq_left (le_max_left _ _)
  have ceil' (x : Cube n) : min hi (v z x) = v z x :=
    min_eq_right (max_le hwin.le (min_le_left _ _))
  have hstart : E lo = 0 := by simp [E, floor']
  have hend : E hi = V z := by simp only [E, V, ceil']
  have gap (S : Finset ℝ) : ∀ L R : ℝ, L < R → K * (R-L) ≤ E R - E L →
      ∃ a b : ℝ, L ≤ a ∧ a < b ∧ b ≤ R ∧
        (∀ s ∈ S, ¬ (a < s ∧ s < b)) ∧ K * (b-a) ≤ E b - E a := by
    induction S using Finset.induction_on with
    | empty =>
      intro L R hLR he
      exact ⟨L, R, le_rfl, hLR, le_rfl, by simp, he⟩
    | @insert c S hc ih =>
      intro L R hLR he
      have sub : ∃ L' R' : ℝ, L ≤ L' ∧ L' < R' ∧ R' ≤ R ∧
          ¬ (L' < c ∧ c < R') ∧ K * (R'-L') ≤ E R' - E L' := by
        by_cases hm : L < c ∧ c < R
        · by_cases hleft : K * (c-L) ≤ E c - E L
          · exact ⟨L, c, le_rfl, hm.1, hm.2.le, by simp, hleft⟩
          · exact ⟨c, R, hm.1.le, hm.2, le_rfl, by simp,
              by nlinarith only [he, not_le.mp hleft]⟩
        · exact ⟨L, R, le_rfl, hLR, le_rfl, hm, he⟩
      obtain ⟨L', R', hL, hLR', hR, hc', he'⟩ := sub
      obtain ⟨a, b, ha, hab, hb, hempty, hslope⟩ := ih L' R' hLR' he'
      refine ⟨a, b, hL.trans ha, hab, hb.trans hR, ?_, hslope⟩
      intro s hs hinside
      rcases Finset.mem_insert.mp hs with h | h
      · subst s
        exact hc' ⟨ha.trans_lt hinside.1, hinside.2.trans_le hb⟩
      · exact hempty s h hinside
  let levels := Finset.univ.image (v z)
  obtain ⟨a, b, ha, hab, hb, hempty, hslope⟩ :=
    gap levels lo hi hwin (by simp [hK, hend, hstart])
  have side (x : Cube n) : b ≤ v z x ∨ v z x ≤ a := by
    by_cases h : b ≤ v z x
    · exact Or.inl h
    · have hm : v z x ∈ levels := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      exact Or.inr (le_of_not_gt fun h' => hempty _ hm ⟨h', not_le.mp h⟩)
  let g := polynomialThreshold (p z - MvPolynomial.C b)
  have cut (x : Cube n) : b ≤ v z x ↔ b ≤ polynomialValue (p z) x := by
    simp only [v, le_max_iff, le_min_iff, not_le.mpr (ha.trans_lt hab), hb,
      false_or, true_and]
  have hg (x : Cube n) : g x = if b ≤ v z x then 1 else -1 := by
    rw [cut x]
    simp [g, polynomialThreshold, thresholdSign, polynomialValue, sub_nonneg]
  have atom (s t : ℝ) (hs : b ≤ s ∨ s ≤ a) (ht : b ≤ t ∨ t ≤ a) :
      |min b s - min b t| - |min a s - min a t| =
        (b-a) * (if (if b ≤ s then (1:ℝ) else -1) ≠
          (if b ≤ t then (1:ℝ) else -1) then 1 else 0) := by
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · simp [hs, ht, min_eq_left hs, min_eq_left ht,
        min_eq_left (hab.le.trans hs), min_eq_left (hab.le.trans ht)]
    · have htb := ht.trans_lt hab
      norm_num [hs, not_le.mpr htb, min_eq_left hs, min_eq_left (hab.le.trans hs),
        min_eq_right ht, min_eq_right htb.le, abs_of_nonneg (sub_nonneg.mpr ht),
        abs_of_nonneg (sub_nonneg.mpr htb.le)] <;> ring
    · have hsb := hs.trans_lt hab
      norm_num [not_le.mpr hsb, ht, min_eq_right hs, min_eq_right hsb.le,
        min_eq_left ht, min_eq_left (hab.le.trans ht),
        abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hsb.le)] <;> ring
    · simp [not_le.mpr (hs.trans_lt hab), not_le.mpr (ht.trans_lt hab),
        min_eq_right hs, min_eq_right ht, min_eq_right (hs.trans hab.le),
        min_eq_right (ht.trans hab.le)]
  let bad (i : Fin n) (x : Cube n) : ℝ := if g x ≠ g (flipAt i x) then 1 else 0
  have count (i : Fin n) :
      ∑ x, bad i x = ((sensitiveVertices g i).card : ℝ) := calc
    _ = ∑ _x ∈ sensitiveVertices g i, (1 : ℝ) := by
      simp only [sensitiveVertices, Finset.sum_filter, bad]
    _ = _ := by simp
  have hcount : (2 : ℝ)^n * averageSensitivity g = ∑ i, ∑ x, bad i x := by
    rw [averageSensitivity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [count]
    field_simp
  have hflux : E b - E a = (b-a) * ((2 : ℝ)^n * averageSensitivity g) := by
    rw [hcount]
    simp only [E, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    simpa only [bad, hg] using atom _ _ (side x) (side (flipAt i x))
  rw [mul_comm K, hflux] at hslope
  have hk' := (mul_le_mul_iff_of_pos_left (sub_pos.mpr hab)).mp hslope
  refine ⟨z, b, ha.trans_lt hab, hb, ?_, ?_, ?_⟩
  · intro m hm i
    by_cases h0 : m = 0
    · simp [h0]
    · apply hmulti z m _ i
      simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
        h0, Ne.symm h0] using hm
  · have he : p z - MvPolynomial.C b = p z + MvPolynomial.C (-b) := by
      simp [sub_eq_add_neg]
    rw [he]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simpa using hdeg z)
  · change (∑ j, w j * V j) ≤ (hi-lo) * (2 : ℝ)^n * averageSensitivity g
    calc
      _ ≤ V z := hbest
      _ = (hi-lo) * K := by rw [mul_comm, hK]
      _ ≤ (hi-lo) * ((2 : ℝ)^n * averageSensitivity g) :=
        mul_le_mul_of_nonneg_left hk' (sub_nonneg.mpr hwin.le)
      _ = _ := by ring
```
