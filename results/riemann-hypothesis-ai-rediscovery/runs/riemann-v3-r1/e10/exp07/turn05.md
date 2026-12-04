```lean
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

theorem packet_finite_zeros {D : Set ℂ} (hD : IsCompact D)
    (hleft : ∀ z ∈ D, z.re < 1) :
    ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ z ∈ D ∧ riemannZeta z = 0 := by
  classical
  let U (z : ℂ) : Set ℂ := {w | w = z ∨ riemannZeta w ≠ 0}
  have hU (z : ℂ) (hz : z ∈ D) : U z ∈ 𝓝 z := by
    filter_upwards [eventually_nhdsWithin_iff.mp
      (zeta_punctured_nonzero_left (hleft z hz))] with w hw
    by_cases he : w = z
    · exact Or.inl he
    · exact Or.inr (hw he)
  obtain ⟨t, _, hcov⟩ := hD.elim_nhds_subcover U hU
  refine ⟨t.filter (fun z => z ∈ D ∧ riemannZeta z = 0), fun z => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (hcov hz.1)
  obtain ⟨ht, hu⟩ := Set.mem_iUnion.mp hp
  rcases (show z = p ∨ riemannZeta z ≠ 0 from hu) with rfl | hn
  · exact ht
  · exact (hn hz.2).elim

theorem packet_circle_from_regular {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (m : ℂ → ℕ) (F G W : ℂ → ℂ)
    (hS : ∀ p ∈ S, p ∈ ball c R)
    (hG : AnalyticOnNhd ℂ G (closedBall c R))
    (hW : AnalyticOnNhd ℂ W (closedBall c R))
    (hreg : ∀ z ∈ sphere c R, G z = F z - ∑ p ∈ S, (m p : ℂ) / (z-p)) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * circleIntegral (fun z => W z * F z) c R =
      ∑ p ∈ S, (m p : ℂ) * W p := by
  classical
  let α := (2 * (Real.pi : ℂ) * I)⁻¹
  let B (A : Finset ℂ) (z : ℂ) :=
    W z * G z + ∑ p ∈ A, (z-p)⁻¹ * ((m p : ℂ) * W z)
  have incl (z : ℂ) (hz : z ∈ sphere c R) : z ∈ closedBall c R :=
    mem_closedBall.mpr (mem_sphere.mp hz).le
  have ha (z : ℂ) (hz : z ∈ closedBall c R) :
      AnalyticAt ℂ (fun w => W w * G w) z := (hW z hz).mul (hG z hz)
  have aux (A : Finset ℂ) (hi : ∀ p ∈ A, p ∈ ball c R) :
      ContinuousOn (B A) (sphere c R) ∧
        α * circleIntegral (B A) c R = ∑ p ∈ A, (m p : ℂ) * W p := by
    induction A using Finset.induction_on with
    | empty =>
      have hz := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
        (f := fun z => W z * G z) hR.le (s := (∅ : Set ℂ)) Set.countable_empty
        (fun z hz => (ha z hz).continuousAt.continuousWithinAt)
        (fun z hz => (ha z (ball_subset_closedBall hz.1)).differentiableAt)
      constructor
      · simpa only [B, Finset.sum_empty, add_zero] using
          (show ContinuousOn (fun z => W z * G z) (sphere c R) from
            fun z h => (ha z (incl z h)).continuousAt.continuousWithinAt)
      · simp [B, hz]
    | @insert p A hpA ih =>
      have hp := hi p (Finset.mem_insert_self _ _)
      obtain ⟨hAc, hAi⟩ := ih (fun q hq => hi q (Finset.mem_insert_of_mem hq))
      let V (z : ℂ) := (m p : ℂ) * W z
      let k (z : ℂ) := (z-p)⁻¹ * V z
      have hV (z : ℂ) (hz : z ∈ closedBall c R) : AnalyticAt ℂ V z :=
        analyticAt_const.mul (hW z hz)
      have hk : ContinuousOn k (sphere c R) := by
        intro z hz
        have hn : z ≠ p := by
          rintro rfl
          exact (ne_of_lt (mem_ball.mp hp)) (mem_sphere.mp hz)
        exact (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)).mul
          (hV z (incl z hz)).continuousAt).continuousWithinAt
      have hC : α * circleIntegral k c R = (m p : ℂ) * W p :=
        Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          (f := V) (s := (∅ : Set ℂ)) Set.countable_empty hp
          (fun z hz => (hV z hz).continuousAt.continuousWithinAt)
          (fun z hz => (hV z (ball_subset_closedBall hz.1)).differentiableAt)
      have he : B (insert p A) = fun z => B A z + k z := by
        funext z
        simp only [B, k, V, Finset.sum_insert hpA]
        ring
      rw [he]
      refine ⟨hAc.add hk, ?_⟩
      rw [circleIntegral.integral_add (ContinuousOn.circleIntegrable hR.le hAc)
        (ContinuousOn.circleIntegrable hR.le hk), mul_add, hAi, hC, Finset.sum_insert hpA,
        add_comm]
  have hb : EqOn (fun z => W z * F z) (B S) (sphere c R) := by
    intro z hz
    have he : F z = G z + ∑ p ∈ S, (m p : ℂ) / (z-p) := by rw [hreg z hz]; ring
    simp only [B, he, mul_add, Finset.mul_sum, div_eq_mul_inv]
    congr 1
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [circleIntegral.integral_congr hR.le hb]
  exact (aux S hS).2
```
