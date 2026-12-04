```lean
open Filter Topology in
theorem eigenfunctional_of_locally_bounded_commuting_decoders
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (u : H) (hu : orbitClosure T u = ⊤)
    (a : H) (r : ℝ) (hr : 0 < r)
    (hdecode : ∀ x : H, ‖x - a‖ < r →
      ∃ (C : ℝ) (Q : ℕ → H →L[ℂ] H),
        (∀ n, ‖Q n‖ ≤ C) ∧ (∀ n z, Q n (T z) = T (Q n z)) ∧
        Tendsto (fun n => Q n x) atTop (𝓝 u))
    (c : ℂ) (hc : ¬ ∃ K : ℝ, ∀ z : H, ‖z‖ ≤ K * ‖T z - c • z‖) :
    ∃ f : H →L[ℂ] ℂ, f u = 1 ∧ ∀ v : H, f (T v) = c * f v := by
  apply (proper_linear_seed_iff_normalized_eigenfunctional T u hu c).mp
  intro hd
  let A : H →L[ℂ] H := T - c • ContinuousLinearMap.id ℂ H
  have hA (z : H) : A (T z) = T (A z) := by
    change T (T z) - c • T z = T (T z - c • z)
    simp
  change orbitClosure T (A u) = ⊤ at hd
  let good (F : H →L[ℂ] H) : Prop :=
    ∀ S : H →L[ℂ] H, (∀ z, S (T z) = T (S z)) → ∀ z, F (S z) = S (F z)
  let reach (v : H) : Submodule ℂ H :=
    { carrier := {z | ∃ F : H →L[ℂ] H, good F ∧ F v = z}
      zero_mem' := ⟨0, by intro S _ z; simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
        refine ⟨F + G, ?_, rfl⟩
        intro S hS z
        change F (S z) + G (S z) = S (F z + G z)
        rw [hF S hS, hG S hS, map_add]
      smul_mem' := by
        rintro b _ ⟨F, hF, rfl⟩
        refine ⟨b • F, ?_, rfl⟩
        intro S hS z
        change b • F (S z) = S (b • F z)
        rw [hF S hS, map_smul] }
  have hreach (v : H) : orbitSpan T v ≤ reach v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change ((T : H → H)^[n]) v ∈ reach v
    induction n with
    | zero => exact ⟨ContinuousLinearMap.id ℂ H, fun _ _ _ => rfl, rfl⟩
    | succ n ih =>
      obtain ⟨F, hF, he⟩ := ih
      refine ⟨T.comp F, ?_, ?_⟩
      · intro S hS z
        change T (F (S z)) = S (T (F z))
        rw [hF S hS, hS]
      · change T (F v) = _
        rw [he, Function.iterate_succ_apply']
  have ha : a ∈ closure (orbitSpan T (A u) : Set H) := by
    change a ∈ orbitClosure T (A u)
    rw [hd]
    trivial
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp ha r hr
  have hnear : ‖x - a‖ < r := by
    rw [← dist_eq_norm]
    first | exact hdist | simpa only [dist_comm a x] using hdist
  obtain ⟨R, hR, hRx⟩ := hreach (A u) hx
  obtain ⟨C, Q, hC, hQ, hlim⟩ := hdecode x hnear
  let B := R.comp A
  have hBu : B u = x := hRx
  have hBT (z : H) : B (T z) = T (B z) := by
    change R (A (T z)) = T (R (A z))
    rw [hA, hR T (fun _ => rfl)]
  have htest (F : H →L[ℂ] H) (hF : good F) :
      Tendsto (fun n => Q n (B (F u))) atTop (𝓝 (F u)) := by
    apply ((F.continuous.tendsto u).comp hlim).congr'
    apply Eventually.of_forall
    intro n
    change F (Q n x) = Q n (B (F u))
    rw [← hBu, hF (Q n) (hQ n), hF B hBT]
  have hs : (orbitSpan T u : Set H) ⊆ {z : H | ‖z‖ ≤ C * ‖B z‖} := by
    intro z hz
    obtain ⟨F, hF, rfl⟩ := hreach u hz
    apply le_of_tendsto (htest F hF).norm
    exact Eventually.of_forall fun n => ((Q n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hclosed : IsClosed {z : H | ‖z‖ ≤ C * ‖B z‖} :=
    isClosed_le continuous_norm (continuous_const.mul (continuous_norm.comp B.continuous))
  have hCpos : 0 ≤ C := (norm_nonneg (Q 0)).trans (hC 0)
  apply hc
  refine ⟨C * ‖R‖, fun z => ?_⟩
  have hz : z ∈ orbitClosure T u := by rw [hu]; trivial
  calc
    ‖z‖ ≤ C * ‖B z‖ := closure_minimal hs hclosed hz
    _ ≤ C * (‖R‖ * ‖A z‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) hCpos
    _ = (C * ‖R‖) * ‖T z - c • z‖ := (mul_assoc _ _ _).symm
```
