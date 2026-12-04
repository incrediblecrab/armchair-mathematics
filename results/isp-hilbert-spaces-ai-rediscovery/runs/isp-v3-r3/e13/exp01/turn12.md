```lean
open Filter Topology in
theorem krylov_ritz_values_vanish
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (A : ℕ → H →L[ℂ] H)
    (hA : Tendsto A atTop (𝓝 T))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ‖T ^ k‖ < ε ^ k)
    (N : ℕ → ℕ) (lam : ℕ → ℕ → ℂ) (v : ℕ → ℕ → H)
    (hv : ∀ n i, i < N n → ‖v n i‖ = 1)
    (heig : ∀ n i, i < N n → A n (v n i) = lam n i • v n i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i < N n, ‖lam n i‖ < ε := by
  intro ε hε
  obtain ⟨k, hk⟩ := hsmall ε hε
  have he : ∀ᶠ n in atTop, ‖A n ^ k‖ < ε ^ k :=
    (hA.pow k).norm (Iio_mem_nhds hk)
  filter_upwards [he] with n hn
  intro i hi
  have hp (j : ℕ) : (A n ^ j) (v n i) = lam n i ^ j • v n i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' (A n), pow_succ (lam n i)]
      change A n ((A n ^ j) (v n i)) = _
      rw [ih, map_smul, heig n i hi, smul_smul]
  have hb := (A n ^ k).le_opNorm (v n i)
  rw [hp, norm_smul, norm_pow, hv n i hi, mul_one, mul_one] at hb
  by_contra! h
  exact hn.not_ge ((pow_le_pow_left₀ hε.le h k).trans hb)

theorem volterra_balanced_schur_cut
    (N : ℕ) (a : ℕ → ℝ) (R t : ℝ) (hR : 0 ≤ R)
    (ht : 0 < t) (ht1 : t ≤ 1) (ha : ∀ i < N, a i ≤ R)
    (htotal : ∑ i ∈ Finset.range N, a i = 1) :
    ∃ d ≤ N,
      t ≤ ∑ i ∈ Finset.range d, a i ∧
      (∑ i ∈ Finset.range d, a i) ≤ t + R ∧
      t ≤ (d : ℝ) * R ∧ 1 - t - R ≤ ((N - d : ℕ) : ℝ) * R := by
  classical
  let S (k : ℕ) := ∑ i ∈ Finset.range k, a i
  have h0 : S 0 = 0 := by simp [S]
  have hN : S N = 1 := htotal
  have hstep (i : ℕ) : S (i + 1) = S i + a i := Finset.sum_range_succ ..
  have hg (i l : ℕ) (hl : i + l ≤ N) : S (i + l) ≤ S i + (l : ℝ) * R := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hp := ih (by omega)
      have hi := ha (i + l) (by omega)
      rw [show i + l.succ = (i + l) + 1 by omega, hstep, Nat.cast_succ]
      linarith
  have hex : ∃ d : ℕ, d ≤ N ∧ t ≤ S d := ⟨N, le_rfl, hN ▸ ht1⟩
  let d := Nat.find hex
  have hd : d ≤ N ∧ t ≤ S d := Nat.find_spec hex
  have hu : S d ≤ t + R := by
    cases he : d with
    | zero => rw [h0]; linarith
    | succ j =>
      have hj : j < d := by omega
      have hprev : ¬ (j ≤ N ∧ t ≤ S j) := Nat.find_min hex hj
      have hjN : j < N := by omega
      have hlo : S j < t := lt_of_not_ge (fun h => hprev ⟨hjN.le, h⟩)
      rw [hstep]
      linarith [ha j hjN]
  have hleft := hg 0 d (by omega)
  simp only [Nat.zero_add, h0, zero_add] at hleft
  have hright := hg d (N - d) (by omega)
  rw [show d + (N - d) = N by omega, hN] at hright
  exact ⟨d, hd.1, hd.2, hu, hd.2.trans hleft, by linarith⟩
```
