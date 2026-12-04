```lean
open Filter Topology

def compressionFactorProduct {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (c : ι → ℂ) : List ι → H → H
  | [], x => x
  | i :: l, x =>
      A (compressionFactorProduct A c l x) - c i • compressionFactorProduct A c l x

theorem compression_factor_push
    {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A Q : H →L[ℂ] H) (hpush : ∀ x, Q (A x) = Q (A (Q x))) (c : ι → ℂ)
    (l : List ι) (x : H) :
    Q (compressionFactorProduct A c l x) = compressionFactorProduct (Q.comp A) c l (Q x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [compressionFactorProduct, map_sub, map_smul, ContinuousLinearMap.comp_apply]
    rw [hpush (compressionFactorProduct A c l x), ih]

theorem compression_bounded_factor_range_gap
    {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [Fintype ι]
    (A Q : ℕ → H →L[ℂ] H) (B : H →L[ℂ] H) (w : ℕ → ι → ℂ) (l : List ι)
    (C R : ℝ) (hw : ∀ n, ‖w n‖ ≤ R)
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (B x)))
    (hbound : ∀ n x, ‖A n x‖ ≤ C * ‖x‖)
    (hQ : ∀ n x, ‖Q n x‖ ≤ ‖x‖)
    (hkill : ∀ x, Tendsto (fun n => Q n (compressionFactorProduct (A n) (w n) l x))
      atTop (𝓝 0))
    (a : H) (δ : ℝ) (ha : ∀ n, δ ≤ ‖Q n a‖) :
    ∃ c : ι → ℂ, ‖c‖ ≤ R ∧
      ∀ x : H, δ ≤ ‖a - compressionFactorProduct B c l x‖ := by
  classical
  have hm (n : ℕ) : w n ∈ Metric.closedBall (0 : ι → ℂ) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw n
  obtain ⟨c, hc, φ, hφ, hconv⟩ :=
    (isCompact_closedBall (0 : ι → ℂ) R).tendsto_subseq hm
  refine ⟨c, by simpa only [Metric.mem_closedBall, dist_zero_right] using hc, ?_⟩
  have move (v : ℕ → H) (y : H) (hv : Tendsto v atTop (𝓝 y)) :
      Tendsto (fun n => A (φ n) (v n)) atTop (𝓝 (B y)) := by
    have hz : Tendsto (fun n => ‖v n - y‖) atTop (𝓝 0) := by
      simpa using (hv.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => y) atTop (𝓝 y))).norm
    have he : Tendsto (fun n => A (φ n) (v n - y)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun n => norm_nonneg _) (fun n => hbound (φ n) _)
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hz
    have hy : Tendsto (fun n => A (φ n) y) atTop (𝓝 (B y)) :=
      (hA y).comp hφ.tendsto_atTop
    simpa only [map_sub, sub_add_cancel, zero_add] using he.add hy
  intro x
  have hprod (s : List ι) :
      Tendsto (fun n => compressionFactorProduct (A (φ n)) (w (φ n)) s x)
        atTop (𝓝 (compressionFactorProduct B c s x)) := by
    induction s with
    | nil => exact tendsto_const_nhds
    | cons i s ih =>
      exact (move _ _ ih).sub ((((continuous_apply i).tendsto c).comp hconv).smul ih)
  let v (n : ℕ) := compressionFactorProduct (A (φ n)) (w (φ n)) l x
  have hv : Tendsto v atTop (𝓝 (compressionFactorProduct B c l x)) := hprod l
  have hsmall : Tendsto (fun n => Q (φ n) (v n)) atTop (𝓝 0) :=
    (hkill x).comp hφ.tendsto_atTop
  have hlim : Tendsto (fun n => ‖a - v n‖ + ‖Q (φ n) (v n)‖) atTop
      (𝓝 ‖a - compressionFactorProduct B c l x‖) := by
    simpa using (((tendsto_const_nhds :
      Tendsto (fun _ : ℕ => a) atTop (𝓝 a)).sub hv).norm.add hsmall.norm)
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  calc
    δ ≤ ‖Q (φ n) a‖ := ha _
    _ = ‖Q (φ n) (a - v n) + Q (φ n) (v n)‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖Q (φ n) (a - v n)‖ + ‖Q (φ n) (v n)‖ := norm_add_le _ _
    _ ≤ ‖a - v n‖ + ‖Q (φ n) (v n)‖ := add_le_add (hQ _ _) le_rfl

theorem compression_factor_gap_forces_nondense_shift
    {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H) (c : ι → ℂ) (l : List ι) (a : H) (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ x : H, δ ≤ ‖a - compressionFactorProduct B c l x‖) :
    ∃ i ∈ l, ¬ DenseRange (fun x : H => B x - c i • x) := by
  classical
  by_contra! hall
  have dense (s : List ι) (hs : ∀ i ∈ s, DenseRange (fun x : H => B x - c i • x)) :
      DenseRange (compressionFactorProduct B c s) := by
    induction s with
    | nil => exact fun x => subset_closure ⟨x, rfl⟩
    | cons i s ih =>
      let F : H → H := fun x => B x - c i • x
      have hF : Continuous F := B.continuous.sub (continuous_const.smul continuous_id)
      have hd := ih (fun j hj => hs j (by simp [hj]))
      let K := closure (Set.range (compressionFactorProduct B c (i :: s)))
      have hin (y : H) : F y ∈ K := by
        apply closure_minimal (s := Set.range (compressionFactorProduct B c s))
          (t := F ⁻¹' K) ?_ (isClosed_closure.preimage hF) (hd y)
        rintro _ ⟨x, rfl⟩
        exact subset_closure ⟨x, rfl⟩
      intro y
      apply closure_minimal (s := Set.range F) (t := K) ?_ isClosed_closure
        (hs i (by simp) y)
      rintro _ ⟨x, rfl⟩
      exact hin x
  obtain ⟨y, ⟨x, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (dense l hall a) δ hδ
  exact (not_lt_of_ge (hgap x)) (by simpa only [dist_eq_norm, norm_sub_rev] using hy)
```
