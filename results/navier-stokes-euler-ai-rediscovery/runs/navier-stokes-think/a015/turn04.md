```lean
section

open ContDiff Set

local notation "V₃" => EuclideanSpace ℝ (Fin 3)
local notation "X₃" => (V₃ × ℝ)

set_option maxHeartbeats 1500000 in
theorem stopped_force_jet_bound {f : V₃ → ℝ → V₃}
    (hf : AdmissibleForce f) {T : ℝ} (hT : 0 ≤ T)
    (hstop : ∀ x t, T ≤ t → f x t = 0) :
    ∀ k m : ℕ, ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → t ≤ T →
      ‖iteratedFDerivWithin ℝ m (↿f) (univ ×ˢ Ici 0) (x, t)‖ ≤
        (C / (1 + ‖x‖) ^ K) * (T - t) ^ k := by
  let S : Set X₃ := univ ×ˢ Ici 0
  let R : Set X₃ := univ ×ˢ Ici T
  let J := fun m : ℕ => iteratedFDerivWithin ℝ m (↿f) S
  have hu (a : ℝ) : UniqueDiffOn ℝ ((univ : Set V₃) ×ˢ Ici a) := by
    first
    | exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici a)
    | exact uniqueDiffOn_univ.prod uniqueDiffOn_Ici
  have hRS : R ⊆ S := fun z hz => ⟨mem_univ _, hT.trans hz.2⟩
  have hd (m : ℕ) : DifferentiableOn ℝ (J m) S := by
    have hs : ContDiffOn ℝ ∞ (↿f) S := hf.smooth
    dsimp only [J]
    first
    | apply hs.differentiableOn_iteratedFDerivWithin <;>
        first | exact hu 0 | simp
    | have h1 : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ m (↿f) S) S := by
        apply hs.contDiffOn_iteratedFDerivWithin <;>
          first | exact hu 0 | simp
      exact h1.differentiableOn (by norm_num)
    | exact ((contDiffOn_iff_continuousOn_differentiableOn (hu 0)).mp hs).2 m (by simp)
  have hn (m : ℕ) (z : X₃) :
      ‖fderivWithin ℝ (J m) S z‖ = ‖J (m + 1) z‖ := by
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => X₃) V₃).symm
    change ‖fderivWithin ℝ (J m) S z‖ = ‖e (fderivWithin ℝ (J m) S z)‖
    exact (e.norm_map _).symm
  have hz : ∀ m : ℕ, ∀ z ∈ R, J m z = 0 := by
    intro m
    induction m with
    | zero =>
        intro z hzR
        apply norm_eq_zero.mp
        have hv : ‖(↿f) z‖ = 0 := by
          change ‖f z.1 z.2‖ = 0
          rw [hstop _ _ hzR.2, norm_zero]
        simpa [J] using hv
    | succ m ih =>
        intro z hzR
        have hc : HasFDerivWithinAt
            (fun _ : X₃ => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => X₃) V₃))
            (fderivWithin ℝ (J m) S z) R z :=
          (((hd m z (hRS hzR)).hasFDerivWithinAt).mono hRS).congr
            (fun y hy => (ih y hy).symm) (ih z hzR).symm
        have hzero : fderivWithin ℝ (J m) S z = 0 := by
          simpa using (hc.fderivWithin (hu T z hzR)).symm
        let e := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (m + 1) => X₃) V₃).symm
        change e (fderivWithin ℝ (J m) S z) = 0
        refine (congrArg (fun L => e L) hzero).trans ?_
        first
        | rfl
        | exact e.toLinearEquiv.map_zero
        | exact map_zero e.toLinearEquiv.toLinearMap
        | apply ContinuousMultilinearMap.ext
          intro args
          rfl
        | ext args : 1 <;> simp [e]
  change ∀ k m : ℕ, ∀ K : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t → t ≤ T →
    ‖J m (x, t)‖ ≤ (C / (1 + ‖x‖) ^ K) * (T - t) ^ k
  intro k
  induction k with
  | zero =>
      intro m K
      obtain ⟨C, hC⟩ := hf.decay m (max K 0)
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      intro x t ht _
      rw [pow_zero, mul_one]
      have hden : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖ + t) ^ max K 0 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x] : 1 ≤ 1 + ‖x‖)
          (le_max_left K 0)).trans
          (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right ht) (le_max_right K 0))
      calc
        ‖J m (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ max K 0 := hC x t ht
        _ ≤ max C 0 / (1 + ‖x‖ + t) ^ max K 0 :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C 0 / (1 + ‖x‖) ^ K :=
          div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hden
  | succ k ih =>
      intro m K
      obtain ⟨C, hC, hb⟩ := ih (m + 1) K
      refine ⟨C, hC, ?_⟩
      intro x t ht htT
      let W : Set X₃ := ({x} : Set V₃) ×ˢ Icc t T
      let D := (C / (1 + ‖x‖) ^ K) * (T - t) ^ k
      have hWS : W ⊆ S := fun y hy => ⟨mem_univ _, ht.trans hy.2.1⟩
      have hconv : Convex ℝ W := (convex_singleton x).prod (convex_Icc t T)
      have hder : ∀ y ∈ W, HasFDerivWithinAt (J m) (fderivWithin ℝ (J m) S y) W y :=
        fun y hy => ((hd m y (hWS hy)).hasFDerivWithinAt).mono hWS
      have hbound : ∀ y ∈ W, ‖fderivWithin ℝ (J m) S y‖ ≤ D := by
        rintro ⟨y, s⟩ ⟨hy, hts, hsT⟩
        change y = x at hy
        subst y
        rw [hn]
        refine (hb x s (ht.trans hts) hsT).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hsT) (sub_le_sub_left hts T) k)
          (div_nonneg hC (Real.rpow_nonneg (by positivity) _))
      have htW : (x, t) ∈ W := ⟨rfl, le_rfl, htT⟩
      have hTW : (x, T) ∈ W := ⟨rfl, htT, le_rfl⟩
      have hmv : ‖J m (x, t) - J m (x, T)‖ ≤ D * ‖((x, t) : X₃) - (x, T)‖ := by
        first
        | exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound hTW htW
        | exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound htW hTW
      have htime : ‖((x, t) : X₃) - (x, T)‖ = T - t := by
        change max ‖x - x‖ ‖t - T‖ = T - t
        rw [sub_self, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr htT)] <;> ring
      have hJT : J m (x, T) = 0 := hz m (x, T) (by simp [R])
      have hsub : J m (x, t) - J m (x, T) = J m (x, t) :=
        (congrArg (fun a => J m (x, t) - a) hJT).trans (sub_zero _)
      rw [hsub, htime] at hmv
      simpa only [D, pow_succ, mul_assoc] using hmv

end
```
