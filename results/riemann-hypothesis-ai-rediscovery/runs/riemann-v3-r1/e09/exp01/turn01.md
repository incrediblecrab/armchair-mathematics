```lean
open Filter
open scoped Topology

theorem dyadic_affine_mod_submodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Submodule ℂ V) (f : ℕ → V)
    (h₂ : ∀ k, (f (k+2) - f (k+1)) - (f (k+1) - f k) ∈ M)
    (hhit : ∀ K : ℕ, ∃ k ≥ K, f k ∈ M) : f 0 ∈ M := by
  let d := f 1 - f 0
  have hd (k : ℕ) : f (k+1) - f k - d ∈ M := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have he : f (k+2) - f (k+1) - d =
          ((f (k+2) - f (k+1)) - (f (k+1) - f k)) +
          (f (k+1) - f k - d) := by abel
      rw [he]
      exact M.add_mem (h₂ k) ih
  have hf (k : ℕ) : f k - (f 0 + (k : ℂ) • d) ∈ M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : f (k+1) - (f 0 + ((k+1 : ℕ) : ℂ) • d) =
          (f (k+1) - f k - d) + (f k - (f 0 + (k : ℂ) • d)) := by
        rw [Nat.cast_succ, add_smul, one_smul]
        abel
      rw [he]
      exact M.add_mem (hd k) ih
  have ha (k : ℕ) (hk : f k ∈ M) : f 0 + (k : ℂ) • d ∈ M := by
    rw [show f 0 + (k : ℂ) • d = f k - (f k - (f 0 + (k : ℂ) • d)) by abel]
    exact M.sub_mem hk (hf k)
  obtain ⟨m, _, hm⟩ := hhit 0
  obtain ⟨n, hmn, hn⟩ := hhit (m+1)
  have hne : (n : ℂ) - (m : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show n ≠ m by omega))
  have hdiff : ((n : ℂ) - (m : ℂ)) • d ∈ M := by
    rw [sub_smul, show (n : ℂ) • d - (m : ℂ) • d =
      (f 0 + (n : ℂ) • d) - (f 0 + (m : ℂ) • d) by abel]
    exact M.sub_mem (ha n hn) (ha m hm)
  have hdmem : d ∈ M := by
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
      M.smul_mem ((n : ℂ) - (m : ℂ))⁻¹ hdiff
  simpa only [add_sub_cancel_right] using M.sub_mem (ha m hm) (M.smul_mem (m : ℂ) hdmem)

private def dyadicLimitSpace (l : Filter ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | ∃ b : ℂ, Tendsto f l (𝓝 b)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨b+c, hb.add hc⟩
  smul_mem' := by
    rintro a f ⟨b, hb⟩
    exact ⟨a*b, tendsto_const_nhds.mul hb⟩

noncomputable def dyadicShiftRecip (h : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (riemannZeta (z + (k : ℂ) * h))⁻¹

theorem dyadic_no_pole_of_recurrent_nonzeros {s h : ℂ} (ht : s.re < 1)
    (h1 : ∀ k : ℕ, s + (k : ℂ) * h ≠ 1)
    (hhit : ∀ K : ℕ, ∃ k ≥ K, riemannZeta (s + (k : ℂ) * h) ≠ 0)
    (h₂ : ∀ k : ℕ, ∃ b : ℂ, Tendsto
      ((dyadicShiftRecip h (k+2) - dyadicShiftRecip h (k+1)) -
       (dyadicShiftRecip h (k+1) - dyadicShiftRecip h k))
      (𝓝[≠] s) (𝓝 b)) : riemannZeta s ≠ 0 := by
  let M := dyadicLimitSpace (𝓝[≠] s)
  have hh (K : ℕ) : ∃ k ≥ K, dyadicShiftRecip h k ∈ M := by
    obtain ⟨k, hk, hz⟩ := hhit K
    have hsft : Tendsto (fun z : ℂ => z + (k : ℂ) * h) (𝓝[≠] s)
        (𝓝 (s + (k : ℂ) * h)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    refine ⟨k, hk, (riemannZeta (s + (k : ℂ) * h))⁻¹, ?_⟩
    exact (((differentiableAt_riemannZeta (h1 k)).continuousAt.inv₀ hz).tendsto).comp hsft
  obtain ⟨b, hb⟩ := dyadic_affine_mod_submodule M (dyadicShiftRecip h) h₂ hh
  have hi : Tendsto (fun z => (riemannZeta z)⁻¹) (𝓝[≠] s) (𝓝 b) := by
    simpa only [dyadicShiftRecip, Nat.cast_zero, zero_mul, add_zero] using hb
  have hs1 : s ≠ 1 := by simpa using h1 0
  have hp := ((differentiableAt_riemannZeta hs1).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul hi
  have he : (fun z : ℂ => riemannZeta z * (riemannZeta z)⁻¹) =ᶠ[𝓝[≠] s]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [zeta_punctured_nonzero_left ht] with z hz
    exact mul_inv_cancel₀ hz
  have hone : (1 : ℂ) = riemannZeta s * b :=
    tendsto_nhds_unique tendsto_const_nhds (hp.congr' he)
  intro hz
  simpa [hz] using hone
```
