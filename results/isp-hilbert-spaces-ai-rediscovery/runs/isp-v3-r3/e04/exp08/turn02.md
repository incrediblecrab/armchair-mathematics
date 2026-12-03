```lean
theorem disk_preimages_coherent {E : Type} (A : E → E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, (A^[n]) (v n) = x) :
    v 0 = x ∧ ∀ n : ℕ, A (v (n + 1)) = v n := by
  refine ⟨hv 0, fun n => (hA.iterate n) ?_⟩
  calc
    (A^[n]) (A (v (n + 1))) = (A^[n + 1]) (v (n + 1)) := by
      rw [Function.iterate_succ_apply]
    _ = x := hv (n + 1)
    _ = (A^[n]) (v n) := (hv n).symm

theorem disk_series_summable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (d : ℂ) (u : ℕ → E) (C b : ℝ) (hb : 0 ≤ b)
    (hd : ‖d‖ * b < 1) (hu : ∀ n, ‖u n‖ ≤ C * b ^ n) :
    Summable (fun n : ℕ => d ^ n • u n) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg (norm_nonneg d) hb) hd).mul_left C)
  intro n
  calc
    ‖d ^ n • u n‖ = ‖d‖ ^ n * ‖u n‖ := by rw [norm_smul, norm_pow]
    _ ≤ ‖d‖ ^ n * (C * b ^ n) :=
      mul_le_mul_of_nonneg_left (hu n) (pow_nonneg (norm_nonneg d) n)
    _ = C * (‖d‖ * b) ^ n := by rw [mul_pow]; ring

theorem disk_preimages_resolve {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hA : Function.Injective A)
    (x : E) (v : ℕ → E) (hv : ∀ n : ℕ, ((A : E → E)^[n]) (v n) = x)
    (C b : ℝ) (hb : 0 ≤ b) (hn : ∀ n, ‖v n‖ ≤ C * b ^ n)
    (d : ℂ) (hd : ‖d‖ * b < 1) :
    let w := ∑' n : ℕ, d ^ n • v (n + 1)
    A w - d • w = x := by
  obtain ⟨hzero, hstep⟩ := disk_preimages_coherent A hA x v hv
  have hs := disk_series_summable d v C b hb hd hn
  have ht := disk_series_summable d (fun n => v (n + 1)) (C * b) b hb hd (fun n => by
    calc
      ‖v (n + 1)‖ ≤ C * b ^ (n + 1) := hn (n + 1)
      _ = C * b * b ^ n := by rw [pow_succ]; ring)
  let w := ∑' n : ℕ, d ^ n • v (n + 1)
  let B : E →L[ℂ] E := d • ContinuousLinearMap.id ℂ E
  have hscale : d • w = ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := by
    calc
      d • w = B w := rfl
      _ = ∑' n : ℕ, B (d ^ n • v (n + 1)) := B.map_tsum ht
      _ = _ := by
        apply tsum_congr
        intro n
        change d • (d ^ n • v (n + 1)) = _
        rw [smul_smul, pow_succ']
  change A w - d • w = x
  apply sub_eq_iff_eq_add.mpr
  calc
    A w = ∑' n : ℕ, A (d ^ n • v (n + 1)) := A.map_tsum ht
    _ = ∑' n : ℕ, d ^ n • v n := by simp only [map_smul, hstep]
    _ = d ^ 0 • v 0 + ∑' n : ℕ, d ^ (n + 1) • v (n + 1) := hs.tsum_eq_zero_add
    _ = x + d • w := by rw [← hscale, hzero]; simp

theorem disk_scalar_overlap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →L[ℂ] H) (x u : H) (f g : H →L[ℂ] ℂ)
    (hu : A u = x) (hg : g.comp A = f) : f u = g x := by
  rw [← hg, ← hu]
  rfl
```
