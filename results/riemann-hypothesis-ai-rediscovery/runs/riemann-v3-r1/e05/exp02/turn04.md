```lean
open Filter
open scoped Topology

theorem hurwitz_half_seed_factor {s : ℂ} (hs : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s =
      (Complex.exp (Complex.log 2 * s) - 1) * riemannZeta s := by
  let Z := fun j : ZMod 2 => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s
  have hfull : (2 : ℂ) ^ (-s) * (∑ j, Z j) = riemannZeta s := by
    simpa [Z, ZMod.LFunction, HurwitzZeta.expZeta_zero] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod 2) (s := s) (Or.inr hs))
  have hsum : (∑ j, Z j) = Z 0 + Z 1 := by
    first
    | exact Fin.sum_univ_two _
    | rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp [show (0 : ZMod 2) ≠ 1 by decide]
  have hzero : Z 0 = riemannZeta s := by simp [Z, HurwitzZeta.hurwitzZeta_zero]
  rw [hsum, hzero] at hfull
  have hinv : Complex.exp (Complex.log 2 * s) * (2 : ℂ) ^ (-s) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), ← Complex.exp_add]
    simp
  change Z 1 = _
  linear_combination Complex.exp (Complex.log 2 * s) * hfull -
    (riemannZeta s + Z 1) * hinv

theorem hurwitz_half_simple_seed {s : ℂ} (hre : s.re = 0)
    (hphase : Complex.exp (Complex.log 2 * s) = 1) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) s = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta s) s ∧
    Complex.log 2 * riemannZeta s ≠ 0 := by
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hre
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    norm_num [Complex.mul_re, Complex.add_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : riemannZeta s ≠ 0 := by
    intro h
    exact riemannZeta_ne_zero_of_one_le_re
      (show 1 ≤ (1 - s).re by simp [Complex.sub_re, hre])
      (reflect_nontrivial_zero h hnt h1)
  have hlog : Complex.log 2 ≠ 0 := by
    intro he
    have h := Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)
    rw [he, Complex.exp_zero] at h
    norm_num at h
  refine ⟨by rw [hurwitz_half_seed_factor h1, hphase, sub_self, zero_mul],
    ?_, mul_ne_zero hlog hz⟩
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (Complex.log 2 * z) - 1)
      (Complex.log 2) s := by
    convert (((Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_id s).const_mul (Complex.log 2))).sub_const 1) using 1 <;> simp [hphase]
  have hp := hd.mul (differentiableAt_riemannZeta h1).hasDerivAt
  simp only [hphase, sub_self, zero_mul, add_zero] at hp
  have heq : HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) =ᶠ[𝓝 s]
      (fun z => (Complex.exp (Complex.log 2 * z) - 1) * riemannZeta z) := by
    filter_upwards [eventually_ne_nhds h1] with z hz1
    exact hurwitz_half_seed_factor hz1
  exact hp.congr_of_eventuallyEq heq

noncomputable def hurwitzHalfSeed (k : ℤ) : ℂ :=
  ((2 * Real.pi * (k : ℝ) / Real.log 2 : ℝ) : ℂ) * Complex.I

theorem hurwitz_half_integer_simple_seed (k : ℤ) :
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)) (hurwitzHalfSeed k) = 0 ∧
    HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle (1 : ZMod 2)))
      (Complex.log 2 * riemannZeta (hurwitzHalfSeed k)) (hurwitzHalfSeed k) ∧
    Complex.log 2 * riemannZeta (hurwitzHalfSeed k) ≠ 0 := by
  apply hurwitz_half_simple_seed
  · simp [hurwitzHalfSeed, Complex.mul_re]
  · have hl : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
      simpa using Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)
    have hcancel : Real.log 2 * (2 * Real.pi * (k : ℝ) / Real.log 2) =
        2 * Real.pi * (k : ℝ) := by
      field_simp [(Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
    rw [Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    rw [hurwitzHalfSeed, ← hl, ← mul_assoc, ← Complex.ofReal_mul, hcancel]
    push_cast
    ring
```
