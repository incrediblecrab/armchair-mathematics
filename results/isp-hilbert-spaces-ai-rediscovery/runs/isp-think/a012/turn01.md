```lean
open Filter Topology in
theorem hyperinvariant_of_localized_power_ellipsoids
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : H →L[ℂ] H)
    (hsmall : ∀ C : ℝ, 0 < C →
      Tendsto (fun n : ℕ => C ^ n * ‖Q ^ n‖) atTop (𝓝 0))
    (a : H) (r : ℝ) (hr : 0 < r) (ha : r < ‖a‖)
    (hlocal : ∀ (d : ℕ → ℕ) (v : ℕ → H),
      (∀ i, ‖(Q ^ (d i)) (v i) - a‖ ≤ r) →
      ∃ (k : ℕ → ℕ) (w : ℕ → H) (z : H),
        StrictMono k ∧ z ≠ 0 ∧ (∀ i, ‖w i‖ ≤ ‖v (k i)‖) ∧
        Tendsto (fun i => (Q ^ (d (k i) + 1)) (w i)) atTop (𝓝 z)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ T : H →L[ℂ] H, (∀ x : H, T (Q x) = Q (T x)) →
        ∀ x ∈ M, T x ∈ M := by
  classical
  -- A uniform bound on the cost of returning to the ball at the next
  -- power would give an exponential bound on the cost at every power.
  have bad (m : ℕ) : ∃ (d : ℕ) (v : H), ‖(Q ^ d) v - a‖ ≤ r ∧
      ¬ ∃ w : H, ‖w‖ ≤ ((m : ℝ) + 1) * ‖v‖ ∧ ‖(Q ^ (d + 1)) w - a‖ ≤ r := by
    by_contra h
    let C : ℝ := (m : ℝ) + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have step (d : ℕ) (v : H) (hv : ‖(Q ^ d) v - a‖ ≤ r) :
        ∃ w : H, ‖w‖ ≤ C * ‖v‖ ∧ ‖(Q ^ (d + 1)) w - a‖ ≤ r := by
      by_contra hn
      exact h ⟨d, v, hv, hn⟩
    have reach (n : ℕ) :
        ∃ v : H, ‖v‖ ≤ C ^ n * ‖a‖ ∧ ‖(Q ^ n) v - a‖ ≤ r := by
      induction n with
      | zero =>
        refine ⟨a, by simp, ?_⟩
        rw [pow_zero]
        change ‖a - a‖ ≤ r
        simpa using hr.le
      | succ n ih =>
        obtain ⟨v, hv, hb⟩ := ih
        obtain ⟨w, hw, hb'⟩ := step n v hb
        refine ⟨w, ?_, hb'⟩
        calc
          ‖w‖ ≤ C * ‖v‖ := hw
          _ ≤ C * (C ^ n * ‖a‖) := mul_le_mul_of_nonneg_left hv hC.le
          _ = C ^ (n + 1) * ‖a‖ := by rw [pow_succ']; ring
    have lower (n : ℕ) : ‖a‖ - r ≤ (C ^ n * ‖Q ^ n‖) * ‖a‖ := by
      obtain ⟨v, hv, hb⟩ := reach n
      have htri : ‖a‖ ≤ ‖(Q ^ n) v‖ + r := calc
        ‖a‖ = ‖(Q ^ n) v - ((Q ^ n) v - a)‖ := by congr 1 <;> abel
        _ ≤ ‖(Q ^ n) v‖ + ‖(Q ^ n) v - a‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add_left hb _
      calc
        ‖a‖ - r ≤ ‖(Q ^ n) v‖ := by linarith
        _ ≤ ‖Q ^ n‖ * ‖v‖ := (Q ^ n).le_opNorm v
        _ ≤ ‖Q ^ n‖ * (C ^ n * ‖a‖) :=
          mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = _ := by ring
    have hlim : Tendsto (fun n : ℕ => (C ^ n * ‖Q ^ n‖) * ‖a‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hsmall C hC).mul
        (show Tendsto (fun _ : ℕ => ‖a‖) atTop (𝓝 ‖a‖) from tendsto_const_nhds)
    have hev : ∀ᶠ n : ℕ in atTop, (C ^ n * ‖Q ^ n‖) * ‖a‖ < ‖a‖ - r :=
      hlim.eventually (gt_mem_nhds (sub_pos.mpr ha))
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_lt_of_ge (lower n)) hn
  choose d v hv hbad using bad
  obtain ⟨k, w, z, hk, hz, hw, hlim⟩ := hlocal d v hv
  let good (A : H →L[ℂ] H) : Prop := ∀ x : H, A (Q x) = Q (A x)
  let D : Submodule ℂ H :=
    { carrier := {y | ∃ A : H →L[ℂ] H, good A ∧ A z = y}
      zero_mem' := ⟨0, fun x => by change (0 : H) = Q 0; simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        refine ⟨A + B, fun x => ?_, rfl⟩
        change A (Q x) + B (Q x) = Q (A x + B x)
        rw [hA x, hB x, map_add]
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        refine ⟨c • A, fun x => ?_, rfl⟩
        change c • A (Q x) = Q (c • A x)
        rw [hA x, map_smul] }
  let M := D.topologicalClosure
  have hc : IsClosed (M : Set H) := isClosed_closure
  refine ⟨M, hc, ?_, ?_, ?_⟩
  · intro he
    have hm : z ∈ M := subset_closure
      (show z ∈ (D : Set H) from ⟨ContinuousLinearMap.id ℂ H, fun _ => rfl, rfl⟩)
    rw [he] at hm
    exact hz (by simpa using hm)
  · intro he
    have hm : a ∈ closure (D : Set H) := by
      change a ∈ M
      rw [he]
      trivial
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hm r hr
    obtain ⟨S, hS, hSb⟩ : ∃ S : H →L[ℂ] H, good S ∧ S z = b := hb
    have hnear : ‖S z - a‖ < r := by
      rw [hSb, ← dist_eq_norm]
      simpa only [dist_comm] using hdist
    have hcont : Continuous (fun x : H => ‖S x - a‖) :=
      (S.continuous.sub continuous_const).norm
    have hev : ∀ᶠ i in atTop, ‖S ((Q ^ (d (k i) + 1)) (w i)) - a‖ < r :=
      ((hcont.tendsto z).comp hlim).eventually (gt_mem_nhds hnear)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖S‖
    obtain ⟨i, hi, hi'⟩ := ((eventually_ge_atTop N).and hev).exists
    have hid (j : ℕ) : j ≤ k j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j hj => exact Nat.succ_le_of_lt (lt_of_le_of_lt hj (hk (Nat.lt_succ_self j)))
    have hNi : N ≤ k i := hi.trans (hid i)
    have hNi' : (N : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hNi
    have hbound : ‖S‖ ≤ (k i : ℝ) + 1 := by linarith
    apply hbad (k i)
    refine ⟨S (w i), ?_, ?_⟩
    · calc
        ‖S (w i)‖ ≤ ‖S‖ * ‖w i‖ := S.le_opNorm _
        _ ≤ ((k i : ℝ) + 1) * ‖v (k i)‖ :=
          mul_le_mul hbound (hw i) (norm_nonneg _) (by positivity)
    · have hp (j : ℕ) : S ((Q ^ j) (w i)) = (Q ^ j) (S (w i)) := by
        induction j with
        | zero => rw [pow_zero] <;> rfl
        | succ j ih =>
          rw [pow_succ']
          change S (Q ((Q ^ j) (w i))) = Q ((Q ^ j) (S (w i)))
          rw [hS _, ih]
      rw [← hp (d (k i) + 1)]
      exact hi'.le
  · intro T hT x hx
    have hs : (D : Set H) ⊆ T ⁻¹' (M : Set H) := by
      intro y hy
      obtain ⟨A, hA, rfl⟩ : ∃ A : H →L[ℂ] H, good A ∧ A z = y := hy
      change T (A z) ∈ closure (D : Set H)
      apply subset_closure
      refine ⟨T.comp A, fun u => ?_, rfl⟩
      change T (A (Q u)) = Q (T (A u))
      rw [hA u, hT (A u)]
    exact closure_minimal hs (hc.preimage T.continuous) hx
```
