```lean
open Filter Topology

-- On a compression quotient of dimension d, a Schur flag gives d
-- bounded roots whose successive linear factors send the section into the cut.
def cutFactors {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) : (d : ℕ) → (Fin d → ℂ) → H → H
  | 0, _, v => v
  | d + 1, z, v =>
    let w := cutFactors T d (Fin.tail z) v
    T w - z 0 • w

theorem cutFactors_denseRange {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (hd : ∀ a : ℂ, DenseRange fun v : H => T v - a • v)
    (d : ℕ) (z : Fin d → ℂ) : DenseRange (cutFactors T d z) := by
  induction d with
  | zero =>
    intro x
    exact subset_closure ⟨x, rfl⟩
  | succ d ih =>
    let g : H → H := fun v => T v - z 0 • v
    let S := closure (Set.range (cutFactors T (d+1) z))
    have hg : Continuous g := T.continuous.sub (continuous_const.smul continuous_id)
    have hS : IsClosed S := isClosed_closure
    have hpre : Set.range (cutFactors T d (Fin.tail z)) ⊆ g ⁻¹' S := by
      rintro _ ⟨w,rfl⟩
      exact subset_closure ⟨w,rfl⟩
    have hfull : Set.range g ⊆ S := by
      rintro _ ⟨v,rfl⟩
      exact closure_minimal hpre (hS.preimage hg) (ih (Fin.tail z) v)
    intro x
    exact closure_minimal hfull hS (hd (z 0) x)

theorem cutFactors_tendsto {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H) {C : ℝ}
    (hA : ∀ v, Tendsto (fun j => A j v) atTop (𝓝 (T v)))
    (hb : ∀ j v, ‖A j v‖ ≤ C * ‖v‖)
    (d : ℕ) (z : ℕ → Fin d → ℂ) (a : Fin d → ℂ)
    (hz : ∀ i, Tendsto (fun j => z j i) atTop (𝓝 (a i)))
    (v : ℕ → H) (x : H) (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun j => cutFactors (A j) d (z j) (v j)) atTop (𝓝 (cutFactors T d a x)) := by
  have moving (w : ℕ → H) (y : H) (hw : Tendsto w atTop (𝓝 y)) :
      Tendsto (fun j => A j (w j)) atTop (𝓝 (T y)) := by
    have herr : Tendsto (fun j => A j (w j - y)) atTop (𝓝 0) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      apply squeeze_zero (fun j => norm_nonneg _) (fun j => hb j (w j - y))
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hw).const_mul C
    simpa only [map_sub, sub_add_cancel, zero_add] using herr.add (hA y)
  induction d with
  | zero => exact hv
  | succ d ih =>
    have hw := ih (fun j => Fin.tail (z j)) (Fin.tail a) (fun i => hz i.succ)
    exact (moving _ _ hw).sub ((hz 0).smul hw)

theorem pinned_cuts_with_bounded_annihilators_force_nondense_shift
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (A P₀ : ℕ → H →L[ℂ] H) (F : ℕ → Submodule ℂ H)
    (d : ℕ) (z : ℕ → Fin d → ℂ) (h : H) {C B δ : ℝ}
    (hA : ∀ v, Tendsto (fun j => A j v) atTop (𝓝 (T v)))
    (hb : ∀ j v, ‖A j v‖ ≤ C * ‖v‖)
    (hP : ∀ v, Tendsto (fun j => P₀ j v) atTop (𝓝 v))
    (hz : ∀ j, ‖z j‖ ≤ B)
    (hcut : ∀ j v, cutFactors (A j) d (z j) (P₀ j v) ∈ F j)
    (hδ : 0 < δ) (hpin : ∀ j v, v ∈ F j → δ ≤ ‖h - v‖) :
    ∃ a : ℂ, ¬ DenseRange (fun v : H => T v - a • v) := by
  classical
  by_contra! hd
  have hball (j : ℕ) : z j ∈ Metric.closedBall (0 : Fin d → ℂ) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz j
  obtain ⟨a, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin d → ℂ) B).tendsto_subseq hball
  let G := {v : H | δ ≤ ‖h - v‖}
  have hG : IsClosed G := isClosed_le continuous_const (continuous_const.sub continuous_id).norm
  have hr : Set.range (cutFactors T d a) ⊆ G := by
    rintro _ ⟨v,rfl⟩
    have ht := cutFactors_tendsto T (fun j => A (φ j))
      (fun x => (hA x).comp hφ.tendsto_atTop) (fun j => hb (φ j)) d
      (fun j => z (φ j)) a (fun i => (continuous_apply i).continuousAt.tendsto.comp hlim)
      (fun j => P₀ (φ j) v) v ((hP v).comp hφ.tendsto_atTop)
    exact hG.mem_of_tendsto ht (Eventually.of_forall fun j => hpin (φ j) _ (hcut (φ j) v))
  have hh : h ∈ G := closure_minimal hr hG (cutFactors_denseRange T hd d a h)
  exact hδ.not_ge (by simpa [G] using hh)
```
