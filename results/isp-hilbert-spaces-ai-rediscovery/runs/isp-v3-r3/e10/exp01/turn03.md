```lean
open Filter Topology

theorem finite_compression_adjoint_bounds
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (E Q : ℕ → H →L[ℂ] H)
    (hE : ∀ x : H, Tendsto (fun n => E n x) atTop (𝓝 x))
    (hEc : ∀ n x, ‖E n x‖ ≤ ‖x‖) (hQc : ∀ n x, ‖Q n x‖ ≤ ‖x‖)
    (hEs : ∀ n, (E n).adjoint = E n) (hQs : ∀ n, (Q n).adjoint = Q n)
    (hinv : ∀ n x, Q n (E n (T (E n (Q n x)))) = E n (T (E n (Q n x)))) :
    (∀ z : H, Tendsto (fun n => E n (T.adjoint (E n z))) atTop (𝓝 (T.adjoint z))) ∧
    ∀ n z, ‖Q n (E n (T.adjoint (E n z)))‖ ≤ ‖T.adjoint‖ * ‖Q n z‖ := by
  constructor
  · have moving (v : ℕ → H) (x : H) (hv : Tendsto v atTop (𝓝 x)) :
        Tendsto (fun n => E n (v n)) atTop (𝓝 x) := by
      have herr : Tendsto (fun n => E n (v n - x)) atTop (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        apply squeeze_zero (fun n => norm_nonneg _) (fun n => hEc n (v n - x))
        simpa using (hv.sub (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => x) atTop (𝓝 x))).norm
      simpa only [map_sub, sub_add_cancel, zero_add] using herr.add (hE x)
    intro z
    exact moving _ _ ((T.adjoint.continuous.tendsto z).comp (hE z))
  · intro n z
    let S := (E n).comp (T.comp (E n))
    have h : (Q n).comp (S.comp (Q n)) = S.comp (Q n) := by
      ext x
      exact hinv n x
    have hh := congrArg (fun B : H →L[ℂ] H => B.adjoint) h
    have hv := congrArg (fun B : H →L[ℂ] H => B z) hh
    have hrewrite : Q n (E n (T.adjoint (E n z))) =
        Q n (E n (T.adjoint (E n (Q n z)))) := by
      simpa only [S, ContinuousLinearMap.adjoint_comp, hEs, hQs,
        ContinuousLinearMap.comp_apply] using hv.symm
    calc
      ‖Q n (E n (T.adjoint (E n z)))‖ =
          ‖Q n (E n (T.adjoint (E n (Q n z))))‖ := congrArg norm hrewrite
      _ ≤ ‖E n (T.adjoint (E n (Q n z)))‖ := hQc n _
      _ ≤ ‖T.adjoint (E n (Q n z))‖ := hEc n _
      _ ≤ ‖T.adjoint‖ * ‖E n (Q n z)‖ := T.adjoint.le_opNorm _
      _ ≤ ‖T.adjoint‖ * ‖Q n z‖ :=
        mul_le_mul_of_nonneg_left (hEc n _) (norm_nonneg _)
```
