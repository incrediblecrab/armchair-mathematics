```lean
-- One strict linear budget gives a single realization with BOTH a lower
-- average degree and a lower normalized ratio. No positivity assumption
-- on the expected edge count is needed.
theorem thinning_linear_descent {ι : Type*} (I : Finset ι)
    (w v t x d : ι → ℝ) {a b δ D n s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hD : 1 < D)
    (hn : 0 < n) (hs : 0 < s)
    (hfloor : 1 + D^δ ≤ a) (hcap : 1 ≤ b*D)
    (htarget : n ≤ 4*a*b*δ*s*D)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hv : ∀ i ∈ I, 0 ≤ v i)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hxt : ∀ i ∈ I, x i ≤ t i)
    (hd : ∀ i ∈ I, 0 ≤ d i)
    (hgreedy : ∀ i ∈ I, v i ≤ x i*(1+d i))
    (hbudget : (∑ i ∈ I, w i*(a*t i + b*(v i*d i))) < ∑ i ∈ I, w i*v i) :
    ∃ i ∈ I, 0 < v i ∧ D^δ < d i ∧ d i < D ∧
      x i*d i/(v i*Real.log (d i)) < s*D/(n*Real.log D) := by
  classical
  have hex : ∃ i ∈ I, a*t i + b*(v i*d i) < v i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (h i hi) (hw i hi)))) hbudget
  obtain ⟨i, hi, hlin⟩ := hex
  have ht := (hx i hi).trans (hxt i hi)
  have hat := mul_nonneg ha.le ht
  have hbz := mul_nonneg hb.le (mul_nonneg (hv i hi) (hd i hi))
  have hvi : 0 < v i := lt_of_le_of_lt (add_nonneg hat hbz) hlin
  have hDpos : 0 < D := by linarith
  have hlarge : D^δ < d i := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left
      (show 1+d i ≤ a by linarith only [h, hfloor]) ht
    have h₂ := mul_le_mul_of_nonneg_right (hxt i hi)
      (show 0 ≤ 1+d i by linarith [hd i hi])
    linarith only [hgreedy i hi, h₁, h₂, hlin, hbz]
  have hbd : b*d i < 1 := by
    apply lt_of_mul_lt_mul_right (a := v i) _ hvi.le
    linarith only [hat, hlin]
  have hsmall : d i < D := by
    apply lt_of_mul_lt_mul_left (hbd.trans_le hcap) hb.le
  have hprod : 4*a*b*(x i*d i) < v i := by
    have hsq := mul_self_lt_mul_self (add_nonneg hat hbz) hlin
    have hp : (4*a*b*(t i*d i))*v i < (v i)*(v i) := by
      nlinarith only [hsq, sq_nonneg (a*t i-b*(v i*d i))]
    have h := lt_of_mul_lt_mul_right hp hvi.le
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hxt i hi) (hd i hi))
      (show 0 ≤ 4*a*b by positivity)
    exact h'.trans_lt h
  have hlogD := Real.log_pos hD
  have hlog : δ*Real.log D ≤ Real.log (d i) := by
    simpa only [Real.log_rpow hDpos] using
      Real.log_le_log (Real.rpow_pos_of_pos hDpos δ) hlarge.le
  have hlogd := (mul_pos hδ hlogD).trans_le hlog
  refine ⟨i, hi, hvi, hlarge, hsmall, ?_⟩
  rw [div_lt_div_iff₀ (mul_pos hvi hlogd) (mul_pos hn hlogD)]
  have h₁ := mul_le_mul_of_nonneg_right htarget (mul_nonneg (hx i hi) (hd i hi))
  have h₂ := mul_lt_mul_of_pos_right hprod (show 0 < δ*s*D by positivity)
  have h₃ : n*(x i*d i) < v i*(δ*s*D) := by linarith only [h₁,h₂]
  have h₄ := mul_lt_mul_of_pos_right h₃ hlogD
  have h₅ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ v i*s*D by positivity)
  linarith only [h₄,h₅]

-- For a good vertex with b ≤ k blockers, add an independent private
-- coin of probability q^(k-b). All good vertices then have marginal q^k.
-- Overlap is now the ONLY source of variation in joint edge marginals.
theorem thinning_equalized_edge {L : Type*} [DecidableEq L]
    (U V : Finset L) (k : ℕ) (hU : U.card ≤ k) (hV : V.card ≤ k) {q : ℝ}
    (hq : 0 < q) :
    q^(U ∪ V).card * q^(k-U.card) * q^(k-V.card) =
      (q^k)^2 / q^(U ∩ V).card := by
  rw [eq_div_iff (pow_pos hq _).ne', ← pow_add, ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  have := Finset.card_union_add_card_inter U V
  omega
```
