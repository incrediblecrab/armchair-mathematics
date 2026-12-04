```lean
set_option maxHeartbeats 2000000 in
theorem EtaCrossings.accelerated_eta_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ =>
      ((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s))
      (2 * ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s) - 1) := by
  let a : ℕ → ℂ := fun n => (n : ℂ)^(-s)
  let q : ℂ := (2 : ℂ)^(-s)
  let e : ℕ → ℂ := fun n => a (2*n)
  let b : ℕ → ℂ := fun n => a (2*n+1)
  have hZ : (∑' n, a n) = riemannZeta s := by
    dsimp only [a]
    first
    | simpa only [Complex.cpow_neg, one_div] using
        (riemannZeta_eq_tsum_one_div_nat_cpow hs).symm
    | exact (riemannZeta_eq_tsum_natCast_cpow_neg hs).symm
    | symm; exact?
    | simp only [Complex.cpow_neg, ← one_div]; symm; exact?
  have ha : HasSum a (riemannZeta s) := by
    have h : Summable a := by
      by_contra hn
      have hz : riemannZeta s ≠ 0 := by
        have h₁ := hs.le
        first | exact riemannZeta_ne_zero_of_one_le_re h₁ | exact?
      exact hz (hZ.symm.trans (tsum_eq_zero_of_not_summable hn))
    rwa [← hZ] using h.hasSum
  have hscale (n : ℕ) : a (2*n) = q * a n := by
    change ((2*n : ℕ) : ℂ)^(-s) = (2 : ℂ)^(-s) * (n : ℂ)^(-s)
    first
    | simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Complex.natCast_mul_natCast_cpow 2 n (-s))
    | rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    | have h₂ : (0 : ℝ) ≤ 2 := by norm_num
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have H : (((2 : ℝ) * (n : ℝ) : ℝ) : ℂ)^(-s) =
          ((2 : ℝ) : ℂ)^(-s) * ((n : ℝ) : ℂ)^(-s) := by
        first
        | exact Complex.ofReal_mul_cpow h₂ hn _
        | exact?
        | rw [Complex.ofReal_mul]; exact?
      simpa using H
  have he : HasSum e (q * riemannZeta s) := by
    simpa only [e, hscale] using ha.mul_left q
  have hinj : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro i j hij
    change 2*i+1 = 2*j+1 at hij
    omega
  have hb : Summable b := ha.summable.comp_injective hinj
  have hsplit : q * riemannZeta s + (∑' j, b j) = riemannZeta s := by
    calc
      _ = (∑' j, e j) + (∑' j, b j) := by rw [he.tsum_eq]
      _ = ∑' j, a j := by
        first
        | exact he.summable.tsum_even_add_odd hb
        | exact ha.summable.tsum_even_add_odd
        | exact (show HasSum a _ from
            HasSum.even_add_odd he.summable.hasSum hb.hasSum).tsum_eq.symm
        | change (∑' j, a (2*j)) + (∑' j, a (2*j+1)) = ∑' j, a j
          exact?
      _ = riemannZeta s := ha.tsum_eq
  have tail {f : ℕ → ℂ} {z : ℂ} (hf : HasSum f z) :
      HasSum (fun j => f (j+1)) (z - f 0) := by
    have hi : Function.Injective (fun j : ℕ => j+1) := by
      intro i j h
      exact Nat.succ.inj h
    have ht : Summable (fun j => f (j+1)) := hf.summable.comp_injective hi
    have hsum : f 0 + (∑' j, f (j+1)) = z := by
      rw [← hf.tsum_eq]
      first
      | exact hf.summable.tsum_eq_zero_add.symm
      | simpa using hf.summable.sum_add_tsum_nat_add 1
      | simpa using (Summable.sum_add_tsum_nat_add 1 hf.summable)
    have hz : z - f 0 = ∑' j, f (j+1) := by rw [← hsum]; abel
    rw [hz]
    exact ht.hasSum
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have he0 : e 0 = 0 := by simp [e, a, Complex.zero_cpow, hs0]
  have hb0 : b 0 = 1 := by simp [b, a]
  have hte := tail he
  have htb := tail hb.hasSum
  rw [he0, sub_zero] at hte
  rw [hb0] at htb
  have H := (hb.hasSum.sub (hte.mul_left 2)).add htb
  have hval : 2 * ((1 - 2*q) * riemannZeta s) - 1 =
      (∑' j, b j) - 2 * (q * riemannZeta s) + ((∑' j, b j) - 1) := by
    linear_combination -2 * hsplit
  change HasSum (fun j => a (2*j+1) - 2*a (2*j+2) + a (2*j+3))
    (2 * ((1 - 2*q) * riemannZeta s) - 1)
  rw [hval]
  simpa only [b, e, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using H
```
