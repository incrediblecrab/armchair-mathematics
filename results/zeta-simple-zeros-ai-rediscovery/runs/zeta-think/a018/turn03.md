```lean
namespace EtaCrossings

set_option maxHeartbeats 2500000

private theorem accelerated_reindex {a : ℕ → ℂ} {q z : ℂ}
    (ha : HasSum a z) (hscale : ∀ n : ℕ, a (2*n) = q * a n)
    (hzero : a 0 = 0) (hone : a 1 = 1) :
    HasSum (fun j : ℕ => a (2*j+1) - 2*a (2*j+2) + a (2*j+3))
        (2*((1-2*q)*z)-1) ∧
    HasSum (fun j : ℕ => a (2*j+3) - a (2*j+2)) ((1-2*q)*z-1) := by
  let e : ℕ → ℂ := fun n => a (2*n)
  let b : ℕ → ℂ := fun n => a (2*n+1)
  have he : HasSum e (q*z) := by
    simpa only [e, hscale] using ha.mul_left q
  have hi : Function.Injective (fun n : ℕ => 2*n+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have hb : Summable b := ha.summable.comp_injective hi
  have hsplit : q*z + (∑' j, b j) = z :=
    (show HasSum a (q*z + ∑' j, b j) from HasSum.even_add_odd he hb.hasSum).unique ha
  have tail {f : ℕ → ℂ} {w : ℂ} (hf : HasSum f w) :
      HasSum (fun j => f (j+1)) (w - f 0) := by
    have hi' : Function.Injective (fun j : ℕ => j+1) := fun _ _ h => Nat.succ.inj h
    have ht : Summable (fun j => f (j+1)) := hf.summable.comp_injective hi'
    have hw : f 0 + (∑' j, f (j+1)) = w := by
      rw [← hf.tsum_eq]
      exact hf.summable.tsum_eq_zero_add.symm
    rw [show w - f 0 = ∑' j, f (j+1) by rw [← hw]; abel]
    exact ht.hasSum
  have hte := tail he
  have htb := tail hb.hasSum
  have he0 : e 0 = 0 := by simpa [e] using hzero
  have hb0 : b 0 = 1 := by simpa [b] using hone
  rw [he0, sub_zero] at hte
  rw [hb0] at htb
  constructor
  · have H := (hb.hasSum.sub (hte.mul_left 2)).add htb
    rw [show 2*((1-2*q)*z)-1 =
        (∑' j, b j) - 2*(q*z) + ((∑' j, b j)-1) by
      linear_combination -2 * hsplit]
    simpa only [b, e, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using H
  · rw [show (1-2*q)*z-1 = ((∑' j, b j)-1) - q*z by
      linear_combination -1 * hsplit]
    simpa only [b, e, Nat.mul_add, Nat.mul_one, Nat.add_assoc] using htb.sub hte

private theorem accelerated_eta_sums {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ =>
      ((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s))
      (2 * ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s) - 1) ∧
    HasSum (fun j : ℕ => ((2*j+3 : ℕ) : ℂ)^(-s) - ((2*j+2 : ℕ) : ℂ)^(-s))
      ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s - 1) := by
  let a : ℕ → ℂ := fun n => (n : ℂ)^(-s)
  have hZ : (∑' n, a n) = riemannZeta s := by
    simpa only [a, Complex.cpow_neg, one_div] using (zeta_eq_tsum_one_div_nat_cpow hs).symm
  have hnz : riemannZeta s ≠ 0 := by
    have hle := hs.le
    first
    | exact riemannZeta_ne_zero_of_one_le_re hle
    | exact riemannZeta_ne_zero_of_one_lt_re hs
    | exact?
  have hsum : Summable a := by
    by_contra h
    exact hnz (hZ.symm.trans (tsum_eq_zero_of_not_summable h))
  have ha : HasSum a (riemannZeta s) := hZ ▸ hsum.hasSum
  apply accelerated_reindex (a := a) (q := (2 : ℂ)^(-s)) ha
  · intro n
    change ((2*n : ℕ) : ℂ)^(-s) = (2 : ℂ)^(-s) * (n : ℂ)^(-s)
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow] <;> norm_num
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [a, Complex.zero_cpow, hs0]
  · simp [a]

theorem accelerated_eta_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ =>
      ((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s))
      (2 * ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s) - 1) :=
  (accelerated_eta_sums hs).1

private theorem paired_center_bound {a : ℕ → ℂ} {w : ℂ}
    (ht : HasSum (fun j : ℕ => a (2*j+3) - a (2*j+2)) (w-1))
    (ha : ∀ k : ℕ, 0 < k → ‖a k‖ = 1/(k : ℝ)^2) :
    (1/4 : ℝ) ≤ ‖w‖ := by
  let f : ℕ → ℂ := fun j => a (2*j+3) - a (2*j+2)
  have hf (j : ℕ) : ‖f j‖ ≤ 1/(2*(j:ℝ)+3)^2 + 1/(2*(j:ℝ)+2)^2 := by
    calc
      ‖f j‖ ≤ ‖a (2*j+3)‖ + ‖a (2*j+2)‖ := norm_sub_le _ _
      _ = _ := by
        rw [ha (2*j+3) (by omega), ha (2*j+2) (by omega)]
        push_cast <;> ring
  have step (x : ℝ) (hx : 0 < x) : 1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
    have hx' : 0 < x+1 := by linarith
    rw [show 1/x - 1/(x+1) = 1/(x*(x+1)) by
      field_simp [hx.ne', hx'.ne'] <;> ring]
    exact one_div_le_one_div_of_le (mul_pos hx hx') (by nlinarith)
  have pair (x : ℝ) (hx : 0 < x) :
      1/(x+2)^2 + 1/(x+1)^2 ≤ 1/x - 1/(x+2) := by
    have h := step (x+1) (by linarith)
    rw [show x+1+1 = x+2 by ring] at h
    linarith only [step x hx, h]
  have hb (n : ℕ) :
      ‖∑ j ∈ Finset.range (n+1), f j‖ ≤ 3/4 - 1/(2*(n:ℝ)+3) := by
    induction n with
    | zero =>
      have h := hf 0
      norm_num at h ⊢
      linarith
    | succ n ih =>
      have h' : ‖f (n+1)‖ ≤ 1/(2*(n:ℝ)+3) - 1/(2*((n:ℝ)+1)+3) := by
        apply (hf (n+1)).trans
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
        rw [show 2*((n:ℝ)+1)+3 = (2*(n:ℝ)+3)+2 by ring,
          show 2*((n:ℝ)+1)+2 = (2*(n:ℝ)+3)+1 by ring]
        exact pair _ (by positivity)
      rw [Finset.sum_range_succ, Nat.cast_succ]
      exact (norm_add_le _ _).trans (by linarith only [ih, h'])
  have hu (n : ℕ) : ‖∑ j ∈ Finset.range n, f j‖ ≤ 3/4 := by
    cases n with
    | zero => norm_num
    | succ n => exact (hb n).trans (sub_le_self _ (by positivity))
  have hh : HasSum f (w-1) := ht
  have hn : ‖w-1‖ ≤ 3/4 :=
    le_of_tendsto hh.tendsto_sum_nat.norm (Filter.Eventually.of_forall hu)
  have hle := norm_add_le ((1 : ℂ)-w) w
  rw [sub_add_cancel, norm_one, norm_sub_rev] at hle
  linarith

theorem accelerated_eta_center_bound {s : ℂ} (hs : s.re = 2) :
    (1/4 : ℝ) ≤ ‖(1 + (∑' j : ℕ,
      (((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s)))) / 2‖ := by
  obtain ⟨hacc, htail⟩ := accelerated_eta_sums (s := s) (by rw [hs]; norm_num)
  rw [hacc.tsum_eq, show
    (1 + (2 * ((1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s) - 1)) / 2 =
      (1 - 2 * (2 : ℂ)^(-s)) * riemannZeta s by ring]
  apply paired_center_bound (a := fun k : ℕ => (k : ℂ)^(-s)) htail
  intro k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h : ‖((k : ℝ) : ℂ)^(-s)‖ = 1/(k : ℝ)^2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hk', Complex.neg_re, hs, Real.rpow_neg hk'.le]
    norm_num [one_div]
  simpa using h

end EtaCrossings
```
