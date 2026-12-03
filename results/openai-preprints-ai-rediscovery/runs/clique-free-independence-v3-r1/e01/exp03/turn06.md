REPORT:

The two-layer wheel construction gives \(K_4\)-free graphs with average degree tending to \(20/3\) and independence density at most \(13/40+o(1)\), strictly below the single-layer density \(1/3\). The first-moment bound was proved in Lean; the graph construction and deletion argument below are informal. **Neither `answer_P` nor `answer_notP` was proved.**

Let \(m\ge1\), \(n=120m\), and \(s=39m\). The wheel consisting of a 5-cycle and a universal vertex is \(K_4\)-free because its rim is triangle-free. Its only independent pairs are the five nonadjacent rim pairs, and it has no independent triple. Thus its independence polynomial is \(Q(z)=1+6z+5z^2\). One layer of \(20m\) disjoint wheels has exactly
\[
a=[z^{39m}]Q(z)^{20m}
\]
independent \(s\)-sets. Fix one layer and overlay a uniformly relabeled second layer. Each of the first layer’s \(a\) independent \(s\)-sets is independent in the second with probability \(a/\binom ns\). Thus the number \(Y\) of independent \(s\)-sets in the overlay satisfies
\[
\mathbb E Y=\frac{a^2}{\binom ns}< (2/3)^m.
\]
The strict inequality is the Lean result `wheel6_first_moment_rate`. Its ingredients are \(a\,24^{39m}\le Q(24)^{20m}=3025^{20m}\), the bound \(\binom{120m}{39m}\ge\binom{120}{39}^m\) obtained by choosing 39 vertices from each of \(m\) groups of 120, and the exact integer inequality \(3\cdot3025^{40}<2\cdot24^{78}\binom{120}{39}\).

**At most 38 vertex deletions suffice**, uniformly in \(m\). Let \(X\) count unordered vertex pairs sharing a block in both layers. The first layer has \((n/6)\binom62\) same-block pairs, and each shares a second-layer block with probability \(5/(n-1)\). Hence
\[
\mathbb E X=\frac{25n}{2(n-1)}<13.
\]
By Markov’s inequality, \(\Pr(X\ge39)<1/3\) and \(\Pr(Y\ge1)<(2/3)^m\le2/3\). Choose an overlay with \(X<39\) and \(Y=0\). Delete one endpoint of each counted pair, taking the union of the chosen endpoints. No remaining pair shares two blocks. In any triangle two edges come from the same layer; since they meet, they come from the same block. The third edge must also come from that block, since its endpoints already share it and cannot share another. Two triangles of a \(K_4\) sharing an edge would therefore lie in that edge’s unique block, putting the whole \(K_4\) in one wheel. This is impossible.

The remaining graph has \(N\ge120m-38\) vertices and \(\alpha\le39m-1\), since vertex deletion creates no new independent sets among the surviving vertices. The two layers initially have \(10n/3\) edges counted with multiplicity: each wheel has ten edges. Each deletion loses at most ten edges counted with multiplicity, and no duplicate edge survives. Thus \(d\to20/3\) and \(\limsup\alpha/N\le13/40\).

This calibration can only constrain the constant: if \(P\) holds then \(c_4\le 13/(6\log(20/3))\). It cannot refute \(P\): the maximum degree is at most ten, so greedily selecting a vertex and removing its closed neighborhood gives \(\alpha\ge N/11\). In particular \(\alpha d/(N\log d)\) stays bounded away from zero. I did not establish a growing-block family for which that ratio vanishes.

The compiled Lean lemmas, inside `namespace Problem`, were:

```lean
theorem wheel6_calibration :
    16 * (3025 : ℕ)^40 * 13^39 * 27^81 < 24^78 * 40^120 := by
  decide

theorem wheel6_tile_contraction :
    3 * (3025 : ℕ)^40 * Nat.factorial 39 * Nat.factorial 81 <
      2 * 24^78 * Nat.factorial 120 := by
  decide

theorem overlay_choose_product (a b k l : ℕ) :
    a.choose k * b.choose l ≤ (a + b).choose (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by simp)

theorem wheel6_choose_tiles (m : ℕ) :
    (Nat.choose 120 39)^m ≤ (120*m).choose (39*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (overlay_choose_product _ _ _ _)

set_option maxRecDepth 16384 in
theorem wheel6_exponential_certificate (m : ℕ) (hm : m ≠ 0) :
    3^m * (3025 : ℕ)^(40*m) <
      2^m * 24^(78*m) * (120*m).choose (39*m) := by
  have ht : 3 * (3025 : ℕ)^40 < 2 * 24^78 * Nat.choose 120 39 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 39 ≤ 120)]
    decide
  calc
    _ = (3 * (3025 : ℕ)^40)^m := by simp only [mul_pow, pow_mul]
    _ < (2 * 24^78 * Nat.choose 120 39)^m :=
      (Nat.pow_lt_pow_iff_left hm).mpr ht
    _ = 2^m * 24^(78*m) * (Nat.choose 120 39)^m := by
      simp only [mul_pow, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (wheel6_choose_tiles m)

theorem overlay_coeff_bound (p : Polynomial ℕ) (s t : ℕ) :
    p.coeff s * t^s ≤ p.eval t := by
  by_cases hs : s ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun j => p.coeff j * t^j)
      (fun _ _ => Nat.zero_le _) hs
  · have hz : p.coeff s = 0 := by
      simpa only [Polynomial.mem_support_iff, not_not] using hs
    simp [hz]

noncomputable def wheel6Q : Polynomial ℕ :=
  1 + Polynomial.C 6 * Polynomial.X + Polynomial.C 5 * Polynomial.X^2

theorem wheel6_first_moment_numerator (m : ℕ) (hm : m ≠ 0) :
    3^m * ((wheel6Q^(20*m)).coeff (39*m))^2 <
      2^m * (120*m).choose (39*m) := by
  have hv : wheel6Q.eval 24 = 3025 := by norm_num [wheel6Q]
  have hc := overlay_coeff_bound (wheel6Q^(20*m)) (39*m) 24
  rw [Polynomial.eval_pow, hv] at hc
  have hs := pow_le_pow_left' hc 2
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show 39*m*2 = 78*m by omega, show 20*m*2 = 40*m by omega] at hs
  have h := (Nat.mul_le_mul_left (3^m) hs).trans_lt
    (wheel6_exponential_certificate m hm)
  by_contra! hbad
  have hrev := Nat.mul_le_mul_right (24^(78*m)) hbad
  exact (not_lt_of_ge hrev)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

theorem wheel6_first_moment_rate (m : ℕ) (hm : m ≠ 0) :
    (((wheel6Q^(20*m)).coeff (39*m) : ℚ)^2) /
      ((120*m).choose (39*m) : ℚ) < (2/3 : ℚ)^m := by
  have hn : 0 < (120*m).choose (39*m) := Nat.choose_pos (by omega)
  have hden : (0 : ℚ) < ((120*m).choose (39*m) : ℚ) := by exact_mod_cast hn
  have h3 : 0 < (3 : ℚ)^m := by positivity
  rw [div_pow, div_lt_div_iff₀ hden h3, mul_comm _ ((3 : ℚ)^m)]
  exact_mod_cast wheel6_first_moment_numerator m hm
```
