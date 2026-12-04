```lean
open scoped BigOperators

theorem gram_energy_lower_bound_of_invisible_prefix
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S D P : H →L[ℂ] H) (v : ℕ → H) (N : ℕ) (t C : ℝ)
    (ht : 0 ≤ t)
    (hpair : ∀ a z : H, inner ℂ (S a) (D z) = inner ℂ a z)
    (hproj : ∀ z : H, inner ℂ (P z) z = inner ℂ (P z) (P z))
    (hS : ∀ a : H, ‖S a‖ ^ 2 = ‖a‖ ^ 2 + t * ∑' k, ‖inner ℂ a (v k)‖ ^ 2)
    (hsum : ∀ a : H, Summable (fun k => ‖inner ℂ a (v k)‖ ^ 2))
    (hhead : ∀ (z : H) (k : ℕ), k < N → inner ℂ (P z) (v k) = 0)
    (htail : Summable (fun k : ℕ => ‖v (k + N)‖ ^ 2))
    (hC : (∑' k : ℕ, ‖v (k + N)‖ ^ 2) ≤ C) (x : H) :
    ‖P x‖ ^ 2 ≤ (1 + t * C) * ‖D x‖ ^ 2 := by
  let f (k : ℕ) := ‖inner ℂ (P x) (v k)‖ ^ 2
  have hf : Summable f := hsum (P x)
  have hz : ∑ k ∈ Finset.range N, f k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [f, hhead x k (Finset.mem_range.mp hk)]
  have hsplit := hf.sum_add_tsum_nat_add N
  rw [hz, zero_add] at hsplit
  have hdom (k : ℕ) : f (k + N) ≤ ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2 := by
    have hi : ‖inner ℂ (P x) (v (k + N))‖ ≤ ‖P x‖ * ‖v (k + N)‖ :=
      norm_inner_le_norm _ _
    simpa only [f, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (inner ℂ (P x) (v (k + N)))) hi 2
  have hmajor : Summable (fun k : ℕ => ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2) :=
    htail.mul_left _
  have hb : (∑' k : ℕ, f (k + N)) ≤ ∑' k : ℕ, ‖P x‖ ^ 2 * ‖v (k + N)‖ ^ 2 :=
    Summable.tsum_le_tsum hdom ((summable_nat_add_iff N).2 hf) hmajor
  rw [hsplit, tsum_mul_left] at hb
  have hmass := hb.trans (mul_le_mul_of_nonneg_left hC (sq_nonneg ‖P x‖))
  have hform : ‖S (P x)‖ ^ 2 ≤ (1 + t * C) * ‖P x‖ ^ 2 := by
    rw [hS]
    change ‖P x‖ ^ 2 + t * (∑' k, f k) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hmass ht]
  have hcs : ‖P x‖ ^ 2 ≤ ‖S (P x)‖ * ‖D x‖ := by
    calc
      ‖P x‖ ^ 2 = ‖inner ℂ (P x) (P x)‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ‖inner ℂ (S (P x)) (D x)‖ := by rw [hpair, hproj]
      _ ≤ _ := norm_inner_le_norm _ _
  have hsquare := pow_le_pow_left₀ (sq_nonneg ‖P x‖) hcs 2
  rw [mul_pow] at hsquare
  have hprod := hsquare.trans (mul_le_mul_of_nonneg_right hform (sq_nonneg ‖D x‖))
  by_cases hx : P x = 0
  · have hC₀ : 0 ≤ C := (tsum_nonneg (fun k : ℕ => sq_nonneg ‖v (k + N)‖)).trans hC
    simpa only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (mul_nonneg (show 0 ≤ 1 + t * C by positivity) (sq_nonneg ‖D x‖))
  by_contra! hlt
  have hp := mul_lt_mul_of_pos_left hlt (pow_pos (norm_pos_iff.mpr hx) 2)
  nlinarith only [hprod, hp]

/-
The finite tests admit an exact asymptotic prediction, not just a positive
lower bound. Write d=3^m, r=‖W^d‖, Z=W^d/(β_m a_m), q(z)=‖D_m z‖.
If t r^4 → ∞ and t ‖W^(3d)‖² → 0, then for every fixed x,

                  q(x)² → ‖x‖²/3.

Lower bound: use the invisible-prefix projection at L=3d. Its squared
norm on any fixed cylinder f is eventually ‖f‖²/3. Density and its norm
bound 1 give the same limit on arbitrary fixed x. The tail coefficient
in the theorem above is at most (4/3)t ‖W^(3d)‖² → 0.

Upper bound: put C_m=Z-2Z². The columns W^d 1 and W^(2d) 1 have q ≤ 1/√t.
Hence q(C_m 1) ≤ (r⁻¹ + 2r⁻²)/√t → 0. Since C_m commutes with W and
q(Wz) ≤ q(z), also q(C_m p(W)1) → 0 for fixed p. Cyclicity of 1,
‖C_m‖ ≤ 3 and q ≤ ‖·‖ extend this to every fixed x.

For a fixed cylinder f and m beyond its depth, in output coordinates h+dz
the functions Z f and Z² f are f times w_m(z-1)/a_m and
w_m(z-2)w_m(z-1)/a_m² respectively. If z=2 mod 3 the two factors are
-1,-1. If z=1 mod 3 they are 1 and a quantity of modulus ≤ a_m². If
z=0 mod 3 both have modulus ≤ a_m². Thus (I-C_m)f differs in norm
from f times the indicator of digit m being zero by ≤ 3a_m²‖f‖.
In particular ‖(I-C_m)f‖ → ‖f‖/√3. Uniform boundedness extends this
norm limit to every fixed x. Now q(x) ≤ ‖(I-C_m)x‖ + q(C_m x).

The tested t=1/(‖W^(2d)‖ ‖W^(3d)‖) meets both conditions:
‖W^(2d)‖=r² and ‖W^(3d)‖=r³ a_m². Thus the differing finite
energies for the two normalized probes converge to the SAME value 1/3.
-/
```
