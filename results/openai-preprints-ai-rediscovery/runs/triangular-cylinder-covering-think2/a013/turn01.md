```lean
/-- Removing open planks leaves an expanding image of a homothetic core.
In a planar section, this prices the area that transverse cylinders still
have to cover, even when the horizontal cylinders do not cover the section. -/
theorem plank_uncovered_expanding_core
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {K : Set E} (hK : Convex ℝ K)
    (a n : ι → E) (L t d : ι → ℝ)
    (hn : ∀ i, ‖n i‖ = 1) (hL : ∀ i, 0 < L i) (ht : ∀ i, 0 < t i)
    (ha : ∀ i, a i ∈ K) (hb : ∀ i, a i + L i • n i ∈ K)
    (hs : (∑ i, t i / L i) ≤ 1) :
    ∃ F : E → E,
      (∀ x ∈ K, F x ∈ K) ∧
      (∀ x i, t i / 2 ≤ |inner ℝ (n i) (F x) - d i|) ∧
      (∀ x y, (1 - ∑ i, t i / L i) * ‖x - y‖ ≤ ‖F x - F y‖) := by
  classical
  let v (s : Finset ι) : E := ∑ i ∈ s, t i • n i
  let b (s : Finset ι) : ℝ := ∑ i ∈ s, t i * d i
  let Q (z : E) (s : Finset ι) := ‖z + v s‖ ^ 2 - 2 * b s
  have hmax (z : E) : ∃ s : Finset ι, ∀ e : Finset ι, Q z e ≤ Q z s := by
    obtain ⟨s, _, h⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Finset ι)) (Q z) Finset.univ_nonempty
    exact ⟨s, fun e => h e (Finset.mem_univ e)⟩
  choose pick hbest using hmax
  let T (z : E) := z + v (pick z)
  have hcomm (x y : E) : inner ℝ x y = inner ℝ y x := by rw [real_inner_comm]
  have havoid (z : E) (i : ι) :
      t i / 2 ≤ |inner ℝ (n i) (T z) - d i| := by
    have hnorm : ‖t i • n i‖ = t i := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht i), hn i, mul_one]
    by_cases hi : i ∈ pick z
    · have hv : v ((pick z).erase i) + t i • n i = v (pick z) :=
        Finset.sum_erase_add _ _ hi
      have he : z + v ((pick z).erase i) = T z - t i • n i := by
        dsimp only [T]
        rw [← hv]
        abel
      have hc : b ((pick z).erase i) + t i * d i = b (pick z) :=
        Finset.sum_erase_add _ _ hi
      have H := hbest z ((pick z).erase i)
      change ‖z + v ((pick z).erase i)‖ ^ 2 - 2 * b ((pick z).erase i) ≤
        ‖T z‖ ^ 2 - 2 * b (pick z) at H
      rw [he, norm_sub_sq_real, real_inner_smul_right, hcomm (T z) (n i),
        hnorm, ← hc] at H
      apply le_trans ?_ (le_abs_self _)
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_left hbad (ht i)
      nlinarith only [H, hh]
    · have he : z + v (insert i (pick z)) = T z + t i • n i := by
        simp only [T, v, Finset.sum_insert hi]
        abel
      have hc : b (insert i (pick z)) = t i * d i + b (pick z) :=
        Finset.sum_insert hi
      have H := hbest z (insert i (pick z))
      change ‖z + v (insert i (pick z))‖ ^ 2 - 2 * b (insert i (pick z)) ≤
        ‖T z‖ ^ 2 - 2 * b (pick z) at H
      rw [he, norm_add_sq_real, real_inner_smul_right, hcomm (T z) (n i),
        hnorm, hc] at H
      apply le_trans ?_ (neg_le_abs _)
      by_contra! hbad
      have hh := mul_lt_mul_of_pos_left hbad (ht i)
      nlinarith only [H, hh]
  have hexpand (x y : E) : ‖x - y‖ ≤ ‖T x - T y‖ := by
    have H₁ := hbest x (pick y)
    have H₂ := hbest y (pick x)
    simp only [Q, norm_add_sq_real] at H₁ H₂
    have hip : 0 ≤ inner ℝ (x - y) (v (pick x) - v (pick y)) := by
      simp only [inner_sub_left, inner_sub_right]
      linarith only [H₁, H₂]
    have he : T x - T y = (x - y) + (v (pick x) - v (pick y)) := by
      dsimp only [T]
      abel
    have hsq : ‖x - y‖ ^ 2 ≤ ‖T x - T y‖ ^ 2 := by
      rw [he, norm_add_sq_real]
      linarith only [hip, sq_nonneg ‖v (pick x) - v (pick y)‖]
    calc
      ‖x - y‖ = Real.sqrt (‖x - y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖T x - T y‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  let w (i : ι) := t i / L i
  let R := 1 - ∑ i, w i
  have hR : 0 ≤ R := sub_nonneg.mpr hs
  have hw (i : ι) : w i * L i = t i := div_mul_cancel₀ _ (hL i).ne'
  let z (x : E) := R • x + ∑ i, w i • a i
  refine ⟨fun x => T (z x), ?_, fun x i => havoid (z x) i, ?_⟩
  · intro x hx
    let s := pick (z x)
    let p (i : ι) := if i ∈ s then a i + L i • n i else a i
    have hp (i : ι) : p i ∈ K := by
      by_cases hi : i ∈ s
      · simpa only [p, if_pos hi] using hb i
      · simpa only [p, if_neg hi] using ha i
    let w' : Option ι → ℝ
      | none => R
      | some i => w i
    let p' : Option ι → E
      | none => x
      | some i => p i
    have hm : (∑ o : Option ι, w' o • p' o) ∈ K := by
      apply hK.sum_mem
      · intro o _
        cases o with
        | none => exact hR
        | some i => exact (div_pos (ht i) (hL i)).le
      · simp [Fintype.sum_option, w', R] <;> ring
      · intro o _
        cases o with
        | none => exact hx
        | some i => exact hp i
    have hm' : R • x + (∑ i, w i • p i) ∈ K := by
      simpa only [Fintype.sum_option, w', p', add_comm] using hm
    have hpi (i : ι) : w i • p i =
        w i • a i + (if i ∈ s then t i • n i else 0) := by
      by_cases hi : i ∈ s <;> simp [p, hi, smul_add, smul_smul, hw]
    have hsel : (∑ i, if i ∈ s then t i • n i else (0 : E)) = v s := by
      calc
        _ = ∑ i ∈ s, if i ∈ s then t i • n i else (0 : E) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i _ hi
          simp [hi]
        _ = _ := Finset.sum_congr rfl fun i hi => if_pos hi
    have he : (∑ i, w i • p i) = (∑ i, w i • a i) + v s := by
      simp_rw [hpi]
      rw [Finset.sum_add_distrib, hsel]
    rw [he, ← add_assoc] at hm'
    exact hm'
  · intro x y
    have he : z x - z y = R • (x - y) := by
      dsimp only [z]
      rw [smul_sub]
      abel
    have H := hexpand (z x) (z y)
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR] at H
    exact H
```
