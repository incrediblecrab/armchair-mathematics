```lean
open scoped ENNReal

/-- Transfer a one-fold line-hitting lower bound to measurable cylinder bases
in a common transverse plane. In direction `i`, the test-line intercepts lie
in `q i` translates of the integer lattice. The same unit-square offset is
used for every direction, so the sampled hitting set is one-fold, not fractional. -/
theorem multiAxis_oneFold_transverse_transfer
    {m n : ℕ} (q : Fin m → ℕ) (N : (i : Fin m) → Fin (q i) → ℕ)
    (o : (i : Fin m) → Fin (q i) → ℝ × ℝ)
    (z : (i : Fin m) → (a : Fin (q i)) → Fin (N i a) → ℤ × ℤ)
    (hz : ∀ i a, Function.Injective (z i a))
    (r : (i : Fin m) → Fin n → Fin (q i))
    (j : (i : Fin m) → (x : Fin n) → Fin (N i (r i x)))
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i))
    (w : Fin m → ℝ≥0∞) (L : ℝ≥0∞)
    (hcover : ∀ t ∈ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1), ∀ x : Fin n, ∃ i,
      t + (o i (r i x) +
        (((z i (r i x) (j i x)).1 : ℝ), ((z i (r i x) (j i x)).2 : ℝ))) ∈ B i)
    (hL : ∀ S : (i : Fin m) → (a : Fin (q i)) → Finset (Fin (N i a)),
      (∀ x : Fin n, ∃ i, j i x ∈ S i (r i x)) →
      L ≤ ∑ i, ∑ a, ∑ _b ∈ S i a, w i) :
    L ≤ ∑ i, ((q i : ℝ≥0∞) * w i) * volume (B i) := by
  classical
  let U := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hU : MeasurableSet U := measurableSet_Ico.prod measurableSet_Ico
  have hvol : volume U = 1 := by
    change (volume.prod volume) (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1
    rw [Measure.prod_prod]
    norm_num [Real.volume_Ico]
  let v (i : Fin m) (a : Fin (q i)) (b : Fin (N i a)) : ℝ × ℝ :=
    o i a + (((z i a b).1 : ℝ), ((z i a b).2 : ℝ))
  let E (i : Fin m) (a : Fin (q i)) (b : Fin (N i a)) :=
    U ∩ (fun t : ℝ × ℝ => t + v i a b) ⁻¹' B i
  let D (i : Fin m) (a : Fin (q i)) (b : Fin (N i a)) :=
    (fun t : ℝ × ℝ => t - v i a b) ⁻¹' U ∩ B i
  have hE (i a b) : MeasurableSet (E i a b) :=
    hU.inter ((hB i).preimage (measurable_id.add measurable_const))
  have hD (i a b) : MeasurableSet (D i a b) :=
    (hU.preimage (measurable_id.sub measurable_const)).inter (hB i)
  have hshift (i a b) : volume (E i a b) = volume (D i a b) := by
    have he : E i a b = (fun t : ℝ × ℝ => t + v i a b) ⁻¹' D i a b := by
      ext t
      simp [E, D]
    have hm : MeasurePreserving (fun t : ℝ × ℝ => t + v i a b) volume volume := by
      first | exact measurePreserving_add_right volume _ | exact?
    rw [he, ← Measure.map_apply hm.measurable (hD i a b), hm.map_eq]
  have coord {u u' : ℤ} {s y : ℝ}
      (h : y - (s + (u : ℝ)) ∈ Ico 0 1)
      (h' : y - (s + (u' : ℝ)) ∈ Ico 0 1) : u = u' := by
    have h₁ : (u : ℝ) < (u' : ℝ) + 1 := by linarith only [h.1, h'.2]
    have h₂ : (u' : ℝ) < (u : ℝ) + 1 := by linarith only [h'.1, h.2]
    have g₁ : u < u' + 1 := by exact_mod_cast h₁
    have g₂ : u' < u + 1 := by exact_mod_cast h₂
    omega
  have hpack (i : Fin m) (a : Fin (q i)) :
      (∑ b, volume (E i a b)) ≤ volume (B i) := by
    have hd : Pairwise (fun b b' => Disjoint (D i a b) (D i a b')) := by
      intro b b' hne
      apply Set.disjoint_left.mpr
      intro t ht ht'
      apply hne
      apply hz i a
      apply Prod.ext
      · exact coord (s := (o i a).1) (y := t.1) ht.1.1 ht'.1.1
      · exact coord (s := (o i a).2) (y := t.2) ht.1.2 ht'.1.2
    calc
      _ = ∑ b, volume (D i a b) := Finset.sum_congr rfl fun b _ => hshift i a b
      _ = volume (⋃ b, D i a b) := by rw [measure_iUnion hd (hD i a), tsum_fintype]
      _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_right)
  let F (i : Fin m) (a : Fin (q i)) (b : Fin (N i a)) :=
    (E i a b).indicator (fun _ => w i)
  have hF (i a b) : Measurable (F i a b) := measurable_const.indicator (hE i a b)
  have hprice (i a b) : (∫⁻ t, F i a b t) = w i * volume (E i a b) := by
    change (∫⁻ t, (E i a b).indicator (fun _ => w i) t) = _
    rw [lintegral_indicator (hE i a b)]
    simp
  have point (t : ℝ × ℝ) :
      U.indicator (fun _ => L) t ≤ ∑ i, ∑ a, ∑ b, F i a b t := by
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht]
      let S (i : Fin m) (a : Fin (q i)) :=
        Finset.univ.filter (fun b : Fin (N i a) => t ∈ E i a b)
      have hs (x : Fin n) : ∃ i, j i x ∈ S i (r i x) := by
        obtain ⟨i, hi⟩ := hcover t ht x
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hi⟩⟩
      simpa only [S, Finset.sum_filter, F, Set.indicator] using hL S hs
    · rw [indicator_of_notMem ht]
      exact zero_le _
  have sumInt {ι : Type*} (s : Finset ι) (f : ι → (ℝ × ℝ) → ℝ≥0∞)
      (hf : ∀ k, Measurable (f k)) :
      Measurable (fun t => ∑ k ∈ s, f k t) ∧
      (∫⁻ t, ∑ k ∈ s, f k t) = ∑ k ∈ s, ∫⁻ t, f k t := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact ⟨(hf k).add ih.1, by rw [lintegral_add_left (hf k), ih.2]⟩
  have innerH (i : Fin m) (a : Fin (q i)) :=
    sumInt Finset.univ (F i a) (hF i a)
  have midH (i : Fin m) :=
    sumInt Finset.univ (fun (a : Fin (q i)) (t : ℝ × ℝ) => ∑ b, F i a b t)
      (fun a => (innerH i a).1)
  have outerH :=
    sumInt Finset.univ (fun (i : Fin m) (t : ℝ × ℝ) => ∑ a, ∑ b, F i a b t)
      (fun i => (midH i).1)
  calc
    L = ∫⁻ t, U.indicator (fun _ => L) t := by rw [lintegral_indicator hU]; simp [hvol]
    _ ≤ ∫⁻ t, ∑ i, ∑ a, ∑ b, F i a b t := lintegral_mono point
    _ = ∑ i, ∑ a, ∑ b, w i * volume (E i a b) := by
      rw [outerH.2]
      apply Finset.sum_congr rfl
      intro i _
      rw [(midH i).2]
      apply Finset.sum_congr rfl
      intro a _
      rw [(innerH i a).2]
      exact Finset.sum_congr rfl fun b _ => hprice i a b
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _a : Fin (q i), w i * volume (B i) := by
          apply Finset.sum_le_sum
          intro a _
          rw [← Finset.mul_sum]
          exact mul_le_mul_left' (hpack i a) _
        _ = _ := by simp [nsmul_eq_mul, mul_assoc]
```
