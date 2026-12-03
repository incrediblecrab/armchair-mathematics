```lean
open scoped BigOperators ComplexConjugate

theorem cayley_factor_is_moment {ρ : ℂ} (hρ : ρ.re = 1 / 2) (n : ℕ) :
    (-3 : ℂ) * (-(1 + ρ) / (2 - ρ))^n / (2 - ρ)^2 =
      (↑(2 * ((2 - ρ)⁻¹).re) : ℂ) * (-(1 + ρ) / (2 - ρ))^(n+1) := by
  let z : ℂ := 2 - ρ
  let q : ℂ := -(1 + ρ) / z
  have hre : z.re = 3 / 2 := by norm_num [z, Complex.sub_re, hρ]
  have hz : z ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hc : 1 + ρ = conj z := by
    apply Complex.ext <;> norm_num [z, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, hρ]
  have hcz : conj z ≠ 0 := by simpa using hz
  have hsum : z + conj z = 3 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, hre]
  have hm : (↑(2 * (z⁻¹).re) : ℂ) = z⁻¹ + conj (z⁻¹) := by
    apply Complex.ext <;> simp <;> ring
  have hb : (↑(2 * (z⁻¹).re) : ℂ) * q = -3 / z^2 := by
    dsimp only [q]
    rw [hc, hm, map_inv₀, ← hsum]
    field_simp [hz, hcz] <;> ring
  change -3 * q^n / z^2 = (↑(2 * (z⁻¹).re) : ℂ) * q^(n+1)
  calc
    _ = (-3 / z^2) * q^n := by ring
    _ = _ := by rw [← hb, pow_succ]; ring

theorem cayley_unit_kernel (u : ℂ) (hu : ‖u‖ = 1) (j k : ℕ) :
    (u^j * conj (u^k)).re = (u^(if k ≤ j then j-k else k-j)).re := by
  have hunit (n : ℕ) : u^n * conj (u^n) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hu]
    simp
  by_cases h : k ≤ j
  · have hp : u^j = u^(j-k) * u^k := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [if_pos h, hp, mul_assoc, hunit, mul_one]
  · have hp : u^k = u^j * u^(k-j) := by rw [← pow_add]; congr 1 <;> omega
    rw [if_neg h, hp, map_mul, ← mul_assoc, hunit, one_mul, Complex.conj_re]

theorem cayley_single_phase_form {κ : Type*} [Fintype κ] (u : ℂ) (hu : ‖u‖ = 1)
    (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let A (j : κ) : ℂ := (a j : ℂ) * u^(e j)
  have ht (j k : κ) : a j * a k * (u^(if e k ≤ e j then e j-e k else e k-e j)).re =
      (A j * conj (A k)).re := by
    rw [← cayley_unit_kernel u hu]
    dsimp only [A]
    rw [map_mul, Complex.conj_ofReal]
    have h : (a j : ℂ) * u^e j * ((a k : ℂ) * conj (u^e k)) =
        (↑(a j * a k) : ℂ) * (u^e j * conj (u^e k)) := by push_cast; ring
    rw [h, Complex.ofReal_mul_re]
  have hid : (∑ j, A j) * conj (∑ k, A k) = ∑ j, ∑ k, A j * conj (A k) := by
    rw [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [ht]
  have hx := congrArg Complex.re hid
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.re_sum] at hx
  rw [← hx]
  exact Complex.normSq_nonneg _

theorem cayley_toeplitz_moment_form {ι κ : Type*} [Fintype κ]
    (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hs : Summable m) (a : κ → ℝ) (e : κ → ℕ) :
    0 ≤ ∑ j, ∑ k, a j * a k *
      ∑' i, m i * ((u i)^(if e k ≤ e j then e j-e k else e k-e j)).re := by
  classical
  let f (n : ℕ) (i : ι) : ℝ := m i * ((u i)^n).re
  let d (j k : κ) := if e k ≤ e j then e j-e k else e k-e j
  let g (j k : κ) (i : ι) := a j * a k * f (d j k) i
  have hf (n : ℕ) : Summable (f n) := by
    apply Summable.of_norm_bounded hs
    intro i
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm i)]
    have h : |((u i)^n).re| ≤ 1 := by
      simpa only [norm_pow, hu, one_pow] using Complex.abs_re_le_norm ((u i)^n)
    simpa using mul_le_mul_of_nonneg_left h (hm i)
  have hg (j k : κ) : HasSum (g j k) (a j * a k * ∑' i, f (d j k) i) :=
    (hf (d j k)).hasSum.mul_left _
  have H : HasSum (fun i => ∑ j, ∑ k, g j k i)
      (∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i) := by
    first
    | exact hasSum_sum (fun j _ => hasSum_sum (fun k _ => hg j k))
    | exact hasSum_sum _ (fun j _ => hasSum_sum _ (fun k _ => hg j k))
    | exact HasSum.sum (fun j _ => HasSum.sum (fun k _ => hg j k))
  change 0 ≤ ∑ j, ∑ k, a j * a k * ∑' i, f (d j k) i
  rw [← H.tsum_eq]
  apply tsum_nonneg
  intro i
  have h := mul_nonneg (hm i) (cayley_single_phase_form (u i) (hu i) a e)
  convert h using 1
  simp only [Finset.mul_sum, g, f, d]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
```
