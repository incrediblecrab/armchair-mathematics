```lean
open Filter Topology

/-- Apply with `D j = (I + t_j G_{n_j})⁻¹ᐟ²`. The vectors whose energies
tend to zero form a closed invariant submodule; no cluster point is needed. -/
theorem invariant_of_separating_gram_energies
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (D : ℕ → H →L[ℂ] H)
    (hD : ∀ j (z : H), ‖D j z‖ ≤ ‖z‖)
    (hT : ∀ j (z : H), ‖D j (T z)‖ ≤ ‖D j z‖)
    (x y : H) (hx : x ≠ 0)
    (hzero : Tendsto (fun j => ‖D j x‖ ^ 2) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hy : ∀ j, c ≤ ‖D j y‖ ^ 2) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let M : Submodule ℂ H :=
    { carrier := {z | Tendsto (fun j => D j z) atTop (𝓝 0)}
      zero_mem' := by
        change Tendsto (fun j => D j 0) atTop (𝓝 0)
        simpa only [map_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : H)) atTop (𝓝 0))
      add_mem' := by
        intro a b ha hb
        change Tendsto (fun j => D j a) atTop (𝓝 0) at ha
        change Tendsto (fun j => D j b) atTop (𝓝 0) at hb
        change Tendsto (fun j => D j (a + b)) atTop (𝓝 0)
        simpa only [map_add, zero_add] using ha.add hb
      smul_mem' := by
        intro s a ha
        change Tendsto (fun j => D j a) atTop (𝓝 0) at ha
        change Tendsto (fun j => D j (s • a)) atTop (𝓝 0)
        have hs : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
        simpa only [map_smul, smul_zero] using hs.smul ha }
  refine ⟨M, isClosed_iff_closure_subset.mpr ?_, ?_, ?_, ?_⟩
  · intro z hz
    change Tendsto (fun j => D j z) atTop (𝓝 0)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨v, hv, hzv⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
    change Tendsto (fun j => D j v) atTop (𝓝 0) at hv
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 2) (half_pos hε)
    refine ⟨N, fun j hj => ?_⟩
    have hvj := hN j hj
    rw [dist_zero_right] at hvj ⊢
    rw [dist_eq_norm] at hzv
    have hd := hD j (z - v)
    rw [map_sub] at hd
    calc
      ‖D j z‖ ≤ ‖D j z - D j v‖ + ‖D j v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (D j z - D j v) (D j v)
      _ < ε := by linarith
  · intro hb
    have hxM : x ∈ M := by
      change Tendsto (fun j => D j x) atTop (𝓝 0)
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hzero.sqrt
    rw [hb] at hxM
    exact hx (by simpa using hxM)
  · intro ht
    have hyM : y ∈ M := by simp [ht]
    change Tendsto (fun j => D j y) atTop (𝓝 0) at hyM
    have hp : Tendsto (fun j => ‖D j y‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa using hyM.norm.pow 2
    obtain ⟨j, hj⟩ := (hp.eventually (gt_mem_nhds hc)).exists
    exact (hy j).not_gt hj
  · intro z hz
    change Tendsto (fun j => D j z) atTop (𝓝 0) at hz
    change Tendsto (fun j => D j (T z)) atTop (𝓝 0)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε
    refine ⟨N, fun j hj => ?_⟩
    rw [dist_zero_right]
    exact (hT j z).trans_lt (by simpa only [dist_zero_right] using hN j hj)

/-
Ternary test (analytic): separation is impossible for u = 1, n = 3^m.
In fact, along any m → ∞ and any positive scales t = t_m, vanishing energy
on ONE fixed nonzero x forces vanishing energy on EVERY fixed y.

1. Write d = 3^m, fix s ≥ 0, and put L = 3^(m+s). Let P be the orthogonal
projection onto the span of the indicators of residues h mod L, 0 ≤ h < d.
Then P W^k 1 = 0 for d ≤ k ≤ L. Indeed, at h + Lz the k weights in W^k 1
have offsets h-k through h-1. Exactly one offset is -1 mod L, namely -1.
All other weights are constant in z. The exceptional factor is
w_(m+s)(z-1), of Haar mean zero by the equal masses of the two signs at
each trailing-two depth. This gives exact cancellation on each residue.

For a cylinder f depending on the first m digits, P f is f restricted to
the event that digits m through m+s-1 are zero. Independence gives
‖P f‖ = 3^(-s/2) ‖f‖. Thus by cylinder density and ‖P‖ ≤ 1,
‖P x‖ → 3^(-s/2) ‖x‖ for every fixed x, including non-cylinders.

2. Set B = I + t G_d and q(z) = ‖B^(-1/2) z‖. By the cancellation above,
  ⟨B P x,P x⟩ ≤ (1 + t ‖W^L‖²/(1-‖W‖²)) ‖P x‖²,
since the remaining column norms squared sum to at most
∑_{i≥0} ‖W^L‖² ‖W‖^(2i). Pairing B^(1/2) P x with B^(-1/2) x and using
Cauchy–Schwarz gives
  ‖P x‖² ≤ (1 + t ‖W^L‖²/(1-‖W‖²)) q(x)².
Consequently q(x) → 0 for fixed x ≠ 0 forces t ‖W^(3^(m+s))‖² → ∞
for EACH fixed s.

3. Put l = m+s and F_l = -3 W^(2L) 1 / ‖W^L‖². Here ‖W^L‖ = |β_l| a_l:
each L-step product contains every non-wrap head weight once and one tail
weight. Since W^(2L) 1 is a column of G_d, conjugating its rank-one
lower bound on B by B^(-1/2) gives q(W^(2L) 1) ≤ 1/√t. Therefore
  q(F_l) ≤ 3/(√t ‖W^L‖²) ≤ 3/(√t ‖W^(3L)‖) → 0
by step 2 at s+1. The second inequality uses ‖W^L‖ ≤ 1.

4. In output coordinates h + Lz, F_l equals
-3 w_l(z-2) w_l(z-1)/a_l². It is exactly 3 for z = 2 mod 3 and has
absolute value at most 3 a_(l+1)/a_l = 3 a_l² otherwise. Thus F_l is
within 3 a_l² in sup norm of 3 times the indicator that digit l is 2.
These digit indicators are independent. Their triples have mean 1 and
variance 2, so for every positive integer b,
  ‖1 - (1/b) ∑_{s<b} F_(m+s)‖ ≤ √(2/b) + 3 a_m².
Since q ≤ ‖·‖ and each of the b terms has q tending to zero, first taking
limsup in m and then letting b → ∞ gives q(1) → 0.

5. W B W* ≤ B implies B^(-1/2) W B^(1/2) is a contraction, so
q(Wz) ≤ q(z). Hence q(p(W)1) → 0 for every fixed polynomial p.
The cyclicity of 1 from the research log and q ≤ ‖·‖ give q(y) → 0 for
all fixed y. This rules out the proposed pair for this W and u; it does
not prove either answer_P or answer_notP.
-/
```
