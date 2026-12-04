```lean
#find riemannZeta _ = ∑' n : ℕ, _

namespace EtaCrossings

private theorem accelerated_reindex {a : ℕ → ℂ} {q z : ℂ}
    (ha : HasSum a z) (hscale : ∀ n : ℕ, a (2*n) = q * a n)
    (hzero : a 0 = 0) (hone : a 1 = 1) :
    HasSum (fun j : ℕ => a (2*j+1) - 2*a (2*j+2) + a (2*j+3))
      (2*((1-2*q)*z)-1) := by
  let e : ℕ → ℂ := fun n => a (2*n)
  let b : ℕ → ℂ := fun n => a (2*n+1)
  have he : HasSum e (q*z) := by
    simpa only [e, hscale] using ha.mul_left q
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have hb : Summable b := ha.summable.comp_injective hi
  have hsplit : q*z + (∑' j, b j) = z := by
    calc
      _ = (∑' j, e j) + (∑' j, b j) := by rw [he.tsum_eq]
      _ = ∑' j, a j := by
        change (∑' j, a (2*j)) + (∑' j, a (2*j+1)) = ∑' j, a j
        first
        | exact he.summable.tsum_even_add_odd hb
        | exact ha.summable.tsum_even_add_odd
        | exact (show HasSum a _ from HasSum.even_add_odd he.summable.hasSum hb.hasSum).tsum_eq.symm
        | exact?
      _ = z := ha.tsum_eq
  have tail {f : ℕ → ℂ} {w : ℂ} (hf : HasSum f w) :
      HasSum (fun j => f (j+1)) (w - f 0) := by
    have hinj : Function.Injective (fun j : ℕ => j+1) := fun _ _ h => Nat.succ.inj h
    have ht : Summable (fun j => f (j+1)) := hf.summable.comp_injective hinj
    have hw : f 0 + (∑' j, f (j+1)) = w := by
      rw [← hf.tsum_eq]
      first
      | exact hf.summable.tsum_eq_zero_add.symm
      | simpa using hf.summable.sum_add_tsum_nat_add 1
      | simpa using Summable.sum_add_tsum_nat_add 1 hf.summable
    have hw' : w - f 0 = ∑' j, f (j+1) := by rw [← hw]; abel
    rw [hw']
    exact ht.hasSum
  have hte := tail he
  have htb := tail hb.hasSum
  have he0 : e 0 = 0 := by simpa [e] using hzero
  have hb0 : b 0 = 1 := by simpa [b] using hone
  rw [he0, sub_zero] at hte
  rw [hb0] at htb
  have H := (hb.hasSum.sub (hte.mul_left 2)).add htb
  have hval : 2*((1-2*q)*z)-1 =
      (∑' j, b j) - 2*(q*z) + ((∑' j, b j)-1) := by
    linear_combination -2 * hsplit
  rw [hval]
  simpa only [b, e, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using H

set_option maxHeartbeats 1000000 in
theorem accelerated_eta_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ =>
      ((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s))
      (2 * ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s) - 1) := by
  let a : ℕ → ℂ := fun n => (n : ℂ)^(-s)
  have hdir : riemannZeta s = ∑' n : ℕ, 1 / (n : ℂ)^s := by
    first
    | exact zeta_eq_tsum_one_div_nat_cpow hs
    | exact riemannZeta_eq_tsum_one_div_nat_cpow hs
    | simpa only [one_div] using zeta_eq_tsum_inv_nat_cpow hs
    | exact?
  have hZ : (∑' n, a n) = riemannZeta s := by
    simpa only [a, Complex.cpow_neg, one_div] using hdir.symm
  have hnz : riemannZeta s ≠ 0 := by
    have hle := hs.le
    first
    | exact riemannZeta_ne_zero_of_one_le_re hle
    | exact riemannZeta_ne_zero_of_one_lt_re hs
    | exact?
  have hsum : Summable a := by
    by_contra h
    exact hnz (hZ.symm.trans (tsum_eq_zero_of_not_summable h))
  have ha : HasSum a (riemannZeta s) := by
    rw [← hZ]
    exact hsum.hasSum
  apply accelerated_reindex (a := a) ha
  · intro n
    change ((2*n : ℕ) : ℂ)^(-s) = (2 : ℂ)^(-s) * (n : ℂ)^(-s)
    first
    | exact Complex.natCast_mul_natCast_cpow 2 n (-s)
    | rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    | push_cast; apply Complex.natCast_mul_natCast_cpow
    | have h₂ : (0 : ℝ) ≤ 2 := by norm_num
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have H : (((2 : ℝ) * (n : ℝ) : ℝ) : ℂ)^(-s) =
          ((2 : ℝ) : ℂ)^(-s) * ((n : ℝ) : ℂ)^(-s) := by
        first
        | exact Complex.ofReal_mul_cpow h₂ hn _
        | rw [Complex.ofReal_mul]; apply Complex.mul_cpow_ofReal_nonneg <;> assumption
        | exact?
      simpa using H
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [a, Complex.zero_cpow, hs0]
  · simp [a]

end EtaCrossings
```
