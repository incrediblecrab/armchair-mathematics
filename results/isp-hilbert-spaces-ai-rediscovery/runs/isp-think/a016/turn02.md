```lean
open Filter Topology in
theorem notP_of_moving_block_polynomial_decoders
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hdim : ¬ FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (a : H) (ha : orbitClosure T a = ⊤)
    (Q R : ℕ → H →L[ℂ] H)
    (hQ : ∀ x : H, Tendsto (fun n => Q n x) atTop (𝓝 x))
    (hR : ∀ x : H, Summable (fun n => ‖R n x‖ ^ 2))
    (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hdiv : ¬ Summable (fun n => w n ^ 2))
    (hstage : ∀ (m : ℕ) (r B ε : ℝ), 0 < r → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ u ∈ LinearMap.range (Q n).toLinearMap, r ≤ ‖Q m u‖ → ‖u‖ ≤ B →
          ∃ p : Polynomial ℂ,
            let d := fun z : H =>
              ∑ k ∈ p.support, p.coeff k • ((T : H → H)^[k]) z
            ‖a - d u‖ < ε ∧ ∀ z : H,
              ‖d (Q n z) - d z‖ ≤ C * (‖z - Q n z‖ + ‖R n z‖ / w n)) :
    ¬ P := by
  classical
  intro hP
  obtain ⟨x, hx, hproper⟩ :=
    (exists_invariant_iff_exists_noncyclic T).mp (hP H hdim T)
  -- A decoder can amplify one moving block by 1 / w n: every vector
  -- still has arbitrarily late stages at which that block costs little.
  have hit (N : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ n ≥ N, ‖R n x‖ / w n < η := by
    by_contra! h
    apply hdiv
    have hs : Summable (fun j : ℕ => ‖R (j + N) x‖ ^ 2) :=
      (summable_nat_add_iff N).2 (hR x)
    apply (summable_nat_add_iff N).1
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left (η⁻¹ ^ 2))
    intro j
    have hb := (le_div_iff₀ (hw (j + N))).mp (h (j + N) (by omega))
    have hle : w (j + N) ≤ η⁻¹ * ‖R (j + N) x‖ := calc
      w (j + N) = η⁻¹ * (η * w (j + N)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hη.le)
    simpa only [mul_pow] using pow_le_pow_left₀ (hw (j + N)).le hle 2

  obtain ⟨m, hm⟩ :=
    ((tendsto_order.mp (hQ x).norm).1 0 (norm_pos_iff.mpr hx)).exists
  let r := ‖Q m x‖ / 2
  have hr : 0 < r := half_pos hm
  have hanchor : ∀ᶠ n : ℕ in atTop, r < ‖Q m (Q n x)‖ :=
    (tendsto_order.mp (((Q m).continuous.tendsto x).comp (hQ x)).norm).1 r
      (half_lt_self hm)
  have hbound : ∀ᶠ n : ℕ in atTop, ‖Q n x‖ < ‖x‖ + 1 :=
    (tendsto_order.mp (hQ x).norm).2 _ (by linarith)

  have haM : a ∈ orbitClosure T x := by
    change a ∈ closure (orbitSpan T x : Set H)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨C, hC, hdec⟩ := hstage m r (‖x‖ + 1) (ε / 2) hr (half_pos hε)
    let η := ε / (4 * C)
    have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hC)
    have hηeq : C * (η + η) = ε / 2 := by
      dsimp [η]
      field_simp [hC.ne'] <;> ring
    have hnear : ∀ᶠ n : ℕ in atTop, ‖x - Q n x‖ < η := by
      filter_upwards [Metric.tendsto_nhds.mp (hQ x) η hη] with n hn
      rwa [← dist_eq_norm, dist_comm]
    obtain ⟨N, hN⟩ :=
      eventually_atTop.1 (hdec.and (hanchor.and (hbound.and hnear)))
    obtain ⟨n, hn, hblock⟩ := hit N η hη
    obtain ⟨hnDec, hnAnchor, hnBound, hnNear⟩ := hN n hn
    obtain ⟨p, hp, ht⟩ :=
      hnDec (Q n x) ⟨x, rfl⟩ hnAnchor.le hnBound.le
    let d := fun z : H => ∑ k ∈ p.support, p.coeff k • ((T : H → H)^[k]) z
    have hmem : d x ∈ orbitSpan T x := by
      apply (orbitSpan T x).sum_mem
      intro k _
      apply (orbitSpan T x).smul_mem
      exact Submodule.subset_span ⟨k, rfl⟩
    have hhead : ‖a - d (Q n x)‖ < ε / 2 := hp
    have htail : ‖d (Q n x) - d x‖ < ε / 2 := calc
      _ ≤ C * (‖x - Q n x‖ + ‖R n x‖ / w n) := ht x
      _ < C * (η + η) := mul_lt_mul_of_pos_left (add_lt_add hnNear hblock) hC
      _ = ε / 2 := hηeq
    have herr : ‖a - d x‖ < ε := calc
      _ = ‖(a - d (Q n x)) + (d (Q n x) - d x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
    rw [← dist_eq_norm] at herr
    exact ⟨d x, hmem, by simpa only [dist_comm] using herr⟩
  have hle := orbitClosure_le_of_invariant T a (orbitClosure T x)
    (orbitClosure_closed T x) (fun _ hy => orbitClosure_invariant T x hy) haM
  rw [ha] at hle
  exact hproper (le_antisymm le_top hle)
```
