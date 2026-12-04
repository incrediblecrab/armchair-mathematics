REPORT:

Neither `answer_P` nor `answer_notP` is proved. No realizable strict violation was found. The strongest conclusion from this line is a **no-violation result for two unpunctured affine spectral flats**, for arbitrary real weights, translations, and changes of basis. The local estimates and switched Fourier bound compiled in Lean; the argument assembling them into the flat result is given below and was not itself compiled.

**Exact search results.** For an external selector switching between two odd majority gates whose parity-input spans intersect in one dimension, all 588 tested parameter settings were excluded for arbitrary nonnegative real weights. These cover every unordered pair of arities from \(\{3,5,7,9\}\) except \((3,3)\), with every overlap size in each branch and both relative signs. For a two-dimensional overlap, the census was:

| Branch arities | No spectral points cancelled | Cases with cancellations, excluded by exact computation |
|---|---:|---:|
| 3, 7 | 704 | 0 |
| 3, 9 | 1,364 | 0 |
| 5, 5 | 368 | 256 |
| 5, 7 | 2,760 | 0 |
| 7, 7 | 2,084 | 1,396 |

These are parameter counts, not counts of inequivalent Boolean functions. The difficult \(5,5\) cases had two potentially missing points. The key was that a missing point located in the span of the chosen axes is still a point of **both** branch flats: adding an even XOR of axes from either flat produces another point of that flat. Closing under this operation forced enough *surviving* masks to exclude the last 52 settings. Turn 17 used 19 distinct marginal-certificate queries. Numerical optimization only proposed distributions; acceptance required the exact rational inequality
\[
\sum_i \frac{|\widehat f(s_i)|^2}{q_i}\le1,
\]
where \(q_i\) is the inclusion probability of axis \(i\) under a distribution on forced surviving masks. Indeed, if their maximum cost is \(D\), Cauchy–Schwarz bounds the squared gain by \(\sum_i q_i r_i^2\le D\).

**Lean-checked bound.** For a parity selector with mask \(d\), put \(A,B\) equal to the axis lists present on the two masked branches, and define
\[
H_d(A)=\sum_{\substack{i,j\in A\\s_i\mathbin{\triangle}s_j=d}} w_iw_j .
\]
Turn 19 proved, without assuming complete flats or independent axes,
\[
2\left(\sum_i w_i\widehat f(s_i)\right)^2
 \le \sum_{i\in A}w_i^2+\sum_{i\in B}w_i^2+H_d(A)-H_d(B).
\]
Thus a selector pair present on both branch lists contributes **zero** to the correction, not two adverse terms. Here is the compiled theorem and proof, with its helpers as defined in turn 19:

```lean
theorem switched_coeff_bound [Fintype κ] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (sw : Cube ι → Bool) (d : Finset ι) (hp : ∀ x, sign (sw x) = character d x)
    (s : κ → Finset ι) (hs : Function.Injective s) (w : κ → ℝ) (A B : Finset κ)
    (hA : ∀ i, i ∉ A → fourierCoeff (fun x => if sw x then 0 else f x) (s i) = 0)
    (hB : ∀ i, i ∉ B → fourierCoeff (fun x => if sw x then f x else 0) (s i) = 0) :
    2 * (∑ i, w i * fourierCoeff f (s i))^2 ≤
      (∑ i ∈ A, (w i)^2) + (∑ i ∈ B, (w i)^2) +
      (pairTerm d s w A - pairTerm d s w B) := by
  let f₀ : Cube ι → ℝ := fun x => if sw x then 0 else f x
  let f₁ : Cube ι → ℝ := fun x => if sw x then f x else 0
  let Y (x : Cube ι) := if sw x then score s w B x else score s w A x
  have splitCoeff (i : κ) : fourierCoeff f (s i) =
      fourierCoeff f₀ (s i) + fourierCoeff f₁ (s i) := by
    have splitAt (x : Cube ι) : f x * character (s i) x =
        f₀ x * character (s i) x + f₁ x * character (s i) x := by
      cases h : sw x <;> simp [f₀, f₁, h]
    simp only [coeff_as_average, average, splitAt, Finset.sum_add_distrib, mul_add]
  have trim (g : Cube ι → ℝ) (C : Finset κ)
      (hg : ∀ i, i ∉ C → fourierCoeff g (s i) = 0) :
      (∑ i, w i * fourierCoeff g (s i)) = ∑ i ∈ C, w i * fourierCoeff g (s i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ C)
    intro i _ hi
    rw [hg i hi, mul_zero]
  have gain : (∑ i, w i * fourierCoeff f (s i)) = average (fun x => f x * Y x) := by
    simp only [splitCoeff, mul_add, Finset.sum_add_distrib]
    rw [trim f₀ A hA, trim f₁ B hB, coeffs_score f₀, coeffs_score f₁, ← addAvg]
    apply congrArg average
    funext x
    cases h : sw x <;> simp [Y, f₀, f₁, h]
  have sq (x : Cube ι) : (f x * Y x)^2 = (Y x)^2 := by
    rcases hf x with h | h <;> simp [h]
  have H := avgSq (fun x => f x * Y x)
  simp only [sq] at H
  have E : 2 * average (fun x => (Y x)^2) = _ := switched_square sw d hp s hs w A B
  rw [gain]
  linarith only [H, E]
```

**Why two unpunctured flats cannot give a hit.** Suppose the two masked branches have affine Fourier supports \(X,Y\), and every point of \(X\cup Y\) survives in the final spectrum. Both flats are stable under adding the nonzero selector mask \(d\): multiplying either masked branch by \(\chi_d\) reproduces it up to sign.

Fix any realizable axes \(s_i\), positive weights \(r_i\), and affine projection \(\phi\) with \(\phi(s_i)=e_i\). Let \(D\) be the largest weighted cost of a projected surviving mask. Write \(A=\{i:s_i\in X\}\), and similarly \(B\). For a nonempty branch list \(J\), put \(Q_J=\sum_{i\in J}r_i^2\) and \(\delta_J=\min_{i\in J}r_i\). Every odd XOR of points from one affine flat belongs to it, and \(\phi\) carries that XOR to the corresponding odd subset of axes. Consequently \(D\ge C_J\), where
\[
C_J=\begin{cases}Q_J,&|J|\text{ odd},\\ Q_J-\delta_J^2,&|J|\text{ even}.\end{cases}
\]

Align the character signs to make every gain contribution positive. By `SwitchedFlat.switched_gain_le` (turn 13), the gain is at most \((L_A+L_B)/2\), where \(L_J\) is the conditional mean absolute weighted sign sum on that branch. Multiplying all signs by one extra independent fair sign does not change any absolute value. The resulting signs are independent before conditioning: their masks \((s_i,1)\) are linearly independent, since any dependence would be an even relation that \(\phi\) sends to a nonempty XOR of distinct \(e_i\). Conditioning on the selector therefore imposes at most one relation, with even index set \(P\) representing \((d,0)\). A list not containing \(P\) still has independent signs.

Two compiled local estimates supply the needed variance deficit:

- `SwitchedChain.independent_four_loss` (turn 14): for four independent signs of weights at least \(\delta\), arbitrary shift \(z\), and target \(t\), the mean of \((|z+\sum r_i\epsilon_i|-t)^2\) is at least \(\delta^2\).
- `SwitchedBlock.three_one_loss` (turn 15): the same holds for three signs of fixed product and a fourth independent sign, for \(t\ge0\). The compiled version uses product \(+1\); negating all four signs and \(z\) gives the other polarity.

Take \(t=L_J\) and condition on all signs outside such a block. Its deficit subtracts \(\delta_J^2\) from the conditional second-moment bound for \(L_J^2\). Thus independent signs give \(L_J^2\le C_J\): use the second moment for odd size, the four-sign estimate for even size at least four, and \(\mathbb E|a\epsilon+b\eta|=\max(a,b)\) for size two. In particular, if either flat contains **all** selected axes, applying this argument to the unconditional score already proves the claim. Assume henceforth that neither does.

If \(|P|\ge4\), the signs on each slice remain pairwise orthogonal, so the second moment on \(J\) is \(Q_J\). Only an even list containing \(P\) needs attention. If \(J\setminus P\ne\varnothing\), leave three signs of \(P\) and one outside sign unconditioned and apply `three_one_loss`. If \(J=P\), choose an axis \(i\) from the other flat outside \(P\). The surviving point \(s_i+d\) projects to \(P\cup\{i\}\), so \(D\ge Q_J\) directly. This proves \(L_A,L_B\le\sqrt D\) in this case.

It remains to consider \(|P|=2\), with weights \(u\ge v>0\). Put \(R=\sqrt D\) and \(h=2uv\). On a list containing the pair its signs combine to weight \(u+v\) or \(u-v\), with second moment \(Q_J+h\) or \(Q_J-h\). An odd list therefore has \(L_J^2\le D\pm h\); an even list of size at least six has the same bound by leaving four signs outside the pair unconditioned.

For a four-axis list, order the other weights as \(a\le b\). Its exact absolute moment with combined weight \(c\ge0\) is
\[
M(c)=\max\{c,a,b,(c+a+b)/2\},
\]
by averaging \(|c\pm a\pm b|\). The forced triples give \(u^2+a^2+b^2\le R^2\) and \(u^2+v^2+b^2\le R^2\). They imply \(M(u+v)^2\le R^2+h\): for the half-sum term use Cauchy–Schwarz and \(v^2\le h\).

For the destructive polarity, \(M(u-v)\le R-h/(2R)\). The squares of its first three entries are at most \(R^2-h\), which suffices by \(2Rx\le R^2+x^2\). For the last entry one needs
\[
R(u-v+a+b)+2uv\le2R^2.
\]
If \(2u\le R\), drop \(v(2u-R)\) and use \(u+a+b\le\sqrt3R\). Otherwise put \(t=\max(a,v)\); the left side is at most \(R(u+b)+2ut\), and \(u^2+b^2+t^2\le R^2\). The required inequality follows from the identity
\[
2R^2-R(u+b)-2ut
=\tfrac32(R^2-u^2-b^2-t^2)
+\tfrac16\big((3t-2u)^2+(3b-R)^2\big)
+\tfrac1{30}\big((5u-3R)^2+R^2\big).
\]

If both lists contain the pair, their polarities are opposite and neither list has size two, by noncontainment. The constructive moment is at most \(\sqrt{D+h}\le R+h/(2R)\). The destructive moment is at most \(R-h/(2R)\), by the four-axis estimate or the bound \(\sqrt{D-h}\). Their average is at most \(R\).

If only one list contains the pair, the other contains neither member, since the two axis points differ by \(d\). Translating each of the other list’s forced odd masks by \(d\) adds both pair weights to its cost. Its independent-sign moment thus has square at most \(D-u^2-v^2\le D-h\). The paired list has moment at most \(\sqrt{D+h}\) by the preceding bounds; if it consists of just the pair, the same translated masks give \(D\ge u^2+v^2\) directly. Again the average is at most \(R\). This exhausts the cases and excludes a strict weighted gain for the stated class.

**Where the argument stops.** A cancelled spectral point need not pay for its odd subset of axes. That invalidates the first cost bound \(D\ge C_J\), even though the Lean switched-coefficient inequality remains true. The finite computations repair that failure for the punctured majority families listed above, not for general switched gates. The unpunctured-flat construction is therefore exhausted as a source of counterexamples; no bound on arbitrary punctured or nonflat spectra, and no counterexample to \(P\), follows.
