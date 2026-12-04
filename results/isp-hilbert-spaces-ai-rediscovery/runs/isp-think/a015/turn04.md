```lean
private theorem column_continuous_sum {Z κ : Type} [TopologicalSpace Z]
    (s : Finset κ) (f : κ → Z → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun z => ∑ j ∈ s, f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (continuous_const : Continuous (fun _ : Z => (0 : ℝ)))
  | @insert j s hj ih =>
    have e : (f j + fun z => ∑ k ∈ s, f k z) =
        (fun z => f j z + ∑ k ∈ s, f k z) := by
      funext z
      simp only [Pi.add_apply]
    simpa only [Finset.sum_insert hj] using
      (congrArg (fun g : Z → ℝ => Continuous g) e).mp ((hf j).add ih)

private theorem finite_column_weights_ge_regularizer
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    (a : ι → κ → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (C : ℝ) (htest : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ j, Real.sqrt (∑ i, p i * a i j)) ≤ C)
    (δ : κ → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ w : κ → ℝ, (∀ j, δ j ≤ w j) ∧ (∑ j, w j) ≤ C + ∑ j, δ j ∧
      ∀ i, (∑ j, a i j / w j) ≤ ∑ j, w j := by
  classical
  let A (i : ι) (j : κ) := a i j + δ j ^ 2
  have mix (v : ι → ℝ) (hv : (∑ i, v i) = 1) (j : κ) :
      (∑ i, v i * A i j) = (∑ i, v i * a i j) + δ j ^ 2 := by
    simp only [A, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]
  let D := Set.Icc (0 : ℝ) 1
  letI : CompactSpace ↥D := isCompact_iff_compactSpace.mp isCompact_Icc
  let E : Set (ι → ↥D) := {p | (∑ i, (p i : ℝ)) = 1}
  let F (p : ι → ↥D) := ∑ j, Real.sqrt (∑ i, (p i : ℝ) * A i j)
  have hcE : IsClosed E := by
    dsimp only [E]
    exact isClosed_eq (by fun_prop) continuous_const
  have hcF : Continuous F := by dsimp only [F]; fun_prop
  let e (i k : ι) : ℝ := if k = i then 1 else 0
  have he (i k : ι) : e i k ∈ D := by
    by_cases h : k = i <;> simp [D, e, h]
  have hsum_e (i : ι) : (∑ k, e i k) = 1 := by simp [e]
  let i₀ := Classical.choice ‹Nonempty ι›
  have hne : E.Nonempty := ⟨fun k => ⟨e i₀ k, he i₀ k⟩, hsum_e i₀⟩
  obtain ⟨p, hp, hmax⟩ := hcE.isCompact.exists_isMaxOn hne hcF.continuousOn
  have hsum : (∑ i, (p i : ℝ)) = 1 := hp
  let r (j : κ) := ∑ i, (p i : ℝ) * A i j
  let w (j : κ) := Real.sqrt (r j)
  have hraw (j : κ) : 0 ≤ ∑ i, (p i : ℝ) * a i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (p i).property.1 (ha i j)
  have hr (j : κ) : 0 < r j := by
    dsimp only [r]
    rw [mix _ hsum]
    exact add_pos_of_nonneg_of_pos (hraw j) (sq_pos_of_pos (hδ j))
  have hw (j : κ) : 0 < w j := Real.sqrt_pos.2 (hr j)
  have hw2 (j : κ) : w j ^ 2 = r j := Real.sq_sqrt (hr j).le
  have hfloor (j : κ) : δ j ≤ w j := by
    calc
      δ j = Real.sqrt (δ j ^ 2) := (Real.sqrt_sq (hδ j).le).symm
      _ ≤ Real.sqrt (r j) := by
        apply Real.sqrt_le_sqrt
        dsimp only [r]
        rw [mix _ hsum]
        linarith [hraw j]
  have hcost (j : κ) : w j ≤ Real.sqrt (∑ i, (p i : ℝ) * a i j) + δ j := by
    have hs := hw2 j
    change w j ^ 2 = ∑ i, (p i : ℝ) * A i j at hs
    rw [mix _ hsum] at hs
    nlinarith [Real.sq_sqrt (hraw j), Real.sqrt_nonneg (∑ i, (p i : ℝ) * a i j),
      mul_nonneg (Real.sqrt_nonneg (∑ i, (p i : ℝ) * a i j)) (hδ j).le, hw j, hδ j]
  refine ⟨w, hfloor, ?_, fun i => ?_⟩
  · calc
      _ ≤ ∑ j, (Real.sqrt (∑ i, (p i : ℝ) * a i j) + δ j) :=
        Finset.sum_le_sum fun j _ => hcost j
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (htest _ (fun i => (p i).property.1) hsum) le_rfl
  · let m (t : ℝ) (j : κ) := (1 - t) * r j + t * A i j
    let b (t : ℝ) (j : κ) := (A i j - r j) / (Real.sqrt (m t j) + w j)
    have hneg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (∑ j, b t j) ≤ 0 := by
      have ht' := sub_nonneg.mpr ht.2.le
      let q (k : ι) := (1 - t) * (p k : ℝ) + t * e i k
      have hq (k : ι) : q k ∈ D := by
        constructor
        · exact add_nonneg (mul_nonneg ht' (p k).property.1)
            (mul_nonneg ht.1.le (he i k).1)
        · calc
            q k ≤ (1 - t) * 1 + t * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (p k).property.2 ht')
              (mul_le_mul_of_nonneg_left (he i k).2 ht.1.le)
            _ = 1 := by ring
      let q' (k : ι) : ↥D := ⟨q k, hq k⟩
      have hqE : q' ∈ E := by
        change (∑ k, ((1 - t) * (p k : ℝ) + t * e i k)) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hsum_e]
        ring
      have hmom (j : κ) : (∑ k, (q' k : ℝ) * A k j) = m t j := by
        change (∑ k, ((1 - t) * (p k : ℝ) + t * e i k) * A k j) = _
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [e, ite_mul, m, r]
      have hle : (∑ j, Real.sqrt (m t j)) ≤ ∑ j, w j := by
        have h : F q' ≤ F p := hmax hqE
        simpa only [F, hmom] using h
      have hb (j : κ) : t * b t j = Real.sqrt (m t j) - w j := by
        have hm₀ : 0 ≤ m t j := add_nonneg (mul_nonneg ht' (hr j).le)
          (mul_nonneg ht.1.le (add_nonneg (ha i j) (sq_nonneg _)))
        have hd := (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (m t j)) (hw j)).ne'
        dsimp only [b]
        rw [← mul_div_assoc, div_eq_iff hd]
        have hid : m t j = (1 - t) * r j + t * A i j := rfl
        nlinarith only [Real.sq_sqrt hm₀, hw2 j, hid]
      have h := sub_nonpos.mpr hle
      rw [← Finset.sum_sub_distrib] at h
      simp_rw [← hb] at h
      rw [← Finset.mul_sum] at h
      by_contra! hpos
      exact (not_lt_of_ge h) (mul_pos ht.1 hpos)
    have hcont (j : κ) : Continuous (fun t => b t j) := by
      have hm : Continuous (fun t => m t j) := by dsimp only [m]; fun_prop
      exact continuous_const.div ((Real.continuous_sqrt.comp hm).add continuous_const)
        (fun t => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (hw j)).ne')
    have hc : IsClosed {t : ℝ | (∑ j, b t j) ≤ 0} :=
      isClosed_le (column_continuous_sum Finset.univ (fun j t => b t j) hcont)
        continuous_const
    have hs : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | (∑ j, b t j) ≤ 0} :=
      fun ⦃t⦄ ht => hneg t ht
    have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hzero : (∑ j, b 0 j) ≤ 0 := closure_minimal hs hc hmem
    have htwo (j : κ) : A i j / w j - w j = 2 * b 0 j := by
      have hz : Real.sqrt (m 0 j) = w j := by simp [m, w]
      dsimp only [b]
      rw [hz, ← hw2 j]
      field_simp [(hw j).ne', (add_pos (hw j) (hw j)).ne'] <;> ring
    calc
      (∑ j, a i j / w j) ≤ ∑ j, A i j / w j := by
        apply Finset.sum_le_sum
        intro j _
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hw j).le
      _ ≤ ∑ j, w j := by
        apply sub_nonpos.mp
        rw [← Finset.sum_sub_distrib]
        simp_rw [htwo]
        rw [← Finset.mul_sum]
        linarith

theorem diagonal_hilbert_weights_of_column_mixtures
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ]
    (a : ι → κ → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (C : ℝ) (htest : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ j, Real.sqrt (∑ i, p i * a i j)) ≤ C)
    (δ : κ → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ w : κ → ℝ, (∀ j, 0 < w j) ∧ (∑ j, w j) ≤ C + ∑ j, δ j ∧
      ∀ i, (∑ j, a i j / w j) ≤ ∑ j, w j := by
  obtain ⟨w, hw, hc, hrow⟩ :=
    finite_column_weights_ge_regularizer a ha C htest δ hδ
  exact ⟨w, fun j => (hδ j).trans_le (hw j), hc, hrow⟩

/-- A uniform mixture bound on finite sections gives a single diagonal scaling
for the countable matrix; the finite-section scalings need not agree. -/
theorem countable_diagonal_weights_of_column_mixtures
    (a : ℕ → ℕ → ℝ) (ha : ∀ i j, 0 ≤ a i j) (C D : ℝ)
    (htest : ∀ (n : ℕ) (p : Fin (n + 1) → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∑ j : Fin (n + 1), Real.sqrt (∑ i, p i * a i.val j.val)) ≤ C)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    (hD : ∀ n : ℕ, (∑ j : Fin (n + 1), δ j.val) ≤ D) :
    ∃ w : ℕ → ℝ, (∀ j, δ j ≤ w j) ∧
      (∀ n, (∑ j ∈ Finset.range (n + 1), w j) ≤ C + D) ∧
      ∀ i n, (∑ j ∈ Finset.range (n + 1), a i j / w j) ≤ C + D := by
  classical
  have finiteWeights (n : ℕ) : ∃ w : Fin (n + 1) → ℝ,
      (∀ j, δ j.val ≤ w j) ∧ (∑ j, w j) ≤ C + D ∧
      ∀ i : Fin (n + 1), (∑ j, a i.val j.val / w j) ≤ C + D := by
    obtain ⟨w, hw, hc, hr⟩ := finite_column_weights_ge_regularizer
      (fun i j : Fin (n + 1) => a i.val j.val) (fun _ _ => ha _ _) C (htest n)
      (fun j => δ j.val) (fun j => hδ _)
    have h := hc.trans (add_le_add (le_refl C) (hD n))
    exact ⟨w, hw, h, fun i => (hr i).trans h⟩
  have hcap (j : ℕ) : δ j ≤ C + D := by
    obtain ⟨w, hw, hc, _⟩ := finiteWeights j
    let k : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
    exact (hw k).trans ((Finset.single_le_sum (f := w)
      (fun t _ => (hδ t.val).le.trans (hw t)) (Finset.mem_univ k)).trans hc)
  let box (j : ℕ) := Set.Icc (δ j) (C + D)
  letI (j : ℕ) : CompactSpace ↥(box j) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Z := (j : ℕ) → ↥(box j)
  let get (z : Z) (j : ℕ) : ℝ := (z j).val
  have ev (j : ℕ) : Continuous (fun z : Z => get z j) :=
    continuous_subtype_val.comp (continuous_apply j)
  let F (q : ℕ × ℕ) : Set Z := {z |
    (∑ j ∈ Finset.range (q.2 + 1), get z j) ≤ C + D ∧
    (∑ j ∈ Finset.range (q.2 + 1), a q.1 j / get z j) ≤ C + D}
  have closedF (q : ℕ × ℕ) : IsClosed (F q) := by
    change IsClosed
      ({z : Z | (∑ j ∈ Finset.range (q.2 + 1), get z j) ≤ C + D} ∩
       {z : Z | (∑ j ∈ Finset.range (q.2 + 1), a q.1 j / get z j) ≤ C + D})
    apply IsClosed.inter
    · exact isClosed_le (column_continuous_sum _ (fun j z => get z j) ev) continuous_const
    · exact isClosed_le (column_continuous_sum _ (fun j (z : Z) => a q.1 j / get z j)
        (fun j => continuous_const.div (ev j)
          (fun z => ((hδ j).trans_le (z j).property.1).ne'))) continuous_const
  have stage (n : ℕ) :
      ∃ z : Z, ∀ q : ℕ × ℕ, q.1 ≤ n → q.2 ≤ n → z ∈ F q := by
    obtain ⟨w, hw, hc, hr⟩ := finiteWeights n
    have upper (k : Fin (n + 1)) : w k ≤ C + D :=
      (Finset.single_le_sum (f := w) (fun t _ => (hδ t.val).le.trans (hw t))
        (Finset.mem_univ k)).trans hc
    let z : Z := fun j => if hj : j < n + 1 then
      ⟨w ⟨j, hj⟩, hw ⟨j, hj⟩, upper ⟨j, hj⟩⟩ else ⟨δ j, le_rfl, hcap j⟩
    have heq (j : Fin (n + 1)) : get z j.val = w j := by
      have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
      simp [get, z, hj, j.isLt]
    have hsum : (∑ j ∈ Finset.range (n + 1), get z j) ≤ C + D := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [heq] using hc
    have hrow (i : Fin (n + 1)) :
        (∑ j ∈ Finset.range (n + 1), a i.val j / get z j) ≤ C + D := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa only [heq] using hr i
    have restrictSum (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (k : ℕ) (hk : k ≤ n) :
        (∑ j ∈ Finset.range (k + 1), f j) ≤ ∑ j ∈ Finset.range (n + 1), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
        (fun j _ _ => hf j)
    have hg (j : ℕ) : 0 ≤ get z j := (hδ j).le.trans (z j).property.1
    refine ⟨z, fun q hi hm => ?_⟩
    exact ⟨(restrictSum _ hg _ hm).trans hsum,
      (restrictSum _ (fun j => div_nonneg (ha q.1 j) (hg j)) _ hm).trans
        (hrow ⟨q.1, Nat.lt_succ_of_le hi⟩)⟩
  by_contra hn
  have cover : Set.univ ⊆ ⋃ q, (F q)ᶜ := by
    intro z _
    by_contra ht
    apply hn
    have hz (q : ℕ × ℕ) : z ∈ F q := by
      by_contra hq
      exact ht (Set.mem_iUnion.mpr ⟨q, hq⟩)
    exact ⟨get z, fun j => (z j).property.1, fun n => (hz (0, n)).1,
      fun i n => (hz (i, n)).2⟩
  obtain ⟨d, hd⟩ := (isCompact_univ : IsCompact (Set.univ : Set Z)).elim_finite_subcover
    (fun q => (F q)ᶜ) (fun q => (closedF q).isOpen_compl) cover
  let n := d.sup (fun q => max q.1 q.2)
  obtain ⟨z, hz⟩ := stage n
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hd (Set.mem_univ z))
  obtain ⟨hdq, hbad⟩ := Set.mem_iUnion.mp hq
  have hqn : max q.1 q.2 ≤ n := Finset.le_sup (f := fun t : ℕ × ℕ => max t.1 t.2) hdq
  exact hbad (hz q ((le_max_left _ _).trans hqn) ((le_max_right _ _).trans hqn))
```
