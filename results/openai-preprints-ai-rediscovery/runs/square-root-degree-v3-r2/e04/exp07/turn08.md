REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** Conditional on the reported \(17/8\) bound, the cubic \(3/2\) bound, and the exclusion through seven inputs, the two-exception search rules out the entire degree-\(\le4\) branch. If a degree-\(\le5\) weighted winner exists in this family, a minimum-arity one has **degree exactly five, 12–33 contributing inputs, and some fixing of the two exceptional bits that leaves ordinary degree at least four**. No surviving profile was shown to realize a Boolean gate.

**Numerical pruning.** Write \(p,q,r\) for 16 times the two exceptional singleton coefficients and the sum of the ordinary singleton coefficients, after alignment. Write \(J=(j_0,j_1,j_2,j_{12})\) for the four maximum supported ordinary levels, using \(-1\) for an absent row. A tuple counts \((J,p,q,r,m)\), where \(m\) is the number of ordinary inputs.

| Test | Profiles remaining | Tuples remaining |
|---|---:|---:|
| Singleton grids, Bessel, absolute-moment bounds, sampled minimum-arity fold inequalities | 183 | 29,765 |
| Ordinary-layer inequalities with integer dual certificates | 117 | 7,395 |
| Separate run with exceptional identification, rounded ordinary-pair folds, and layer inequalities | 90 | 5,233 |
| Dedicated degree-\(\le4\) run with ternary corner and layer constraints | 6 | 34 |

The minimum-arity fold test does not assume equal ordinary **coefficients**. For ordinary coordinates \(i\ne j\) of equal composition weight one, the two folded objectives are \(A+T_{ij}\) and \(A-2b_j-T_{ij}\), where \(T_{ij}\) is the weighted sum of cubic coefficients through the pair. Neither fold raises the support cap \(D\). If \(\delta=A-\sqrt D>0\), minimality forces both objectives to be at most \(\sqrt D\), hence \(b_j\ge\delta\) and \(m\delta\le r/16\). Identifying the exceptional bits instead gives exceptional numerators \(p\pm q\) and ordinary numerators \(r\pm X\), where \(X\) is the aggregate numerator of the two-exception, one-ordinary level.

The layer tests apply to the symmetrized **odd part**, not to an assumed symmetric Boolean truth table. In the numerical LP tests, floating point proposed multipliers but did not decide exclusions: for \(Mx\le b\), \(|x_i|\le B_i\), the checked contradiction was an integer \(y\ge0\) with \(y b+\sum_i B_i|(yM)_i|<0\).

**Why the quartic branch closes.** The 34 remaining quartic tuples have 75 possible assignments of the cubic level sums, all at arities 13–16. The following independent argument excludes every one: **a Boolean quartic has at most 12 nonzero singleton coefficients**, whether or not it is balanced. This counts singleton coefficients, not all relevant variables.

1. Reflect coordinates to make \(b_i=\widehat f(\{i\})\ge0\). Put \(h(x)=(f(x)-f(-x))/2\) and \(L(x)=\sum_i b_i x_i\) in sign notation. Then \(h\) is odd, takes values in \(\{-1,0,1\}\), and has only levels one and three. For \(\Delta h(x)=\sum_i(h(x)-h(x^{i}))\), a level-\(k\) character has eigenvalue \(2k\). Consequently \(\Delta h=6h-4L\). In particular \(4L\) is integer-valued; comparing endpoints of an \(i\)-edge gives \(8b_i\in\mathbb Z\).
2. Let \(c_i=1\) when \(b_i>0\), and zero otherwise. Then \(c_i\le8b_i\). Put \(G(x)=\sum_i(8b_i-c_i)x_i\). From any \(h(x)=1\), flip a negative input to positive whenever that preserves \(h=1\). Each step weakly increases \(G\), and the walk terminates. At its endpoint every negative coordinate has \(h(x^i)\le0\), so
   \[
   \sum_i c_i(1-x_i)\le2\sum_i(1-h(x^i))=12-8L(x).
   \]
   Rearranging gives \(G(x)\le12-\sum_i c_i\). Since \(G\) only increased on the walk, the same bound holds at every \(h=1\) point.
3. By oddness of \(h\) and \(G\), if \(\sum_i c_i>12\), then \(hG<0\) wherever \(h\ne0\). This set is nonempty since \(h\) has a positive singleton. But
   \[
   \mathbb E[hG]=\sum_i(8b_i-c_i)b_i\ge0,
   \]
   a contradiction.

Thus none of the six quartic profiles can be a minimum-arity winner. Of the 90 profiles in the separate fold-and-layer run, 16 were quartic and 74 were genuinely quintic. All tuples there at arities 10 and 11 were quartic, and none had arity below 10 or above 33.

**An additional whole-profile exclusion for genuine quintics.** Suppose all four exceptional cofactors have ordinary degree at most three. Averaging the reported mean-inclusive cubic bound gives
\[
r+\max(p,q)\le24.
\]
Indeed, \(r/16\) is at most the average cofactor singleton mass, and each of \(p/16,q/16\) is at most the average absolute cofactor mean. The mean-inclusive cubic bound follows from the ordinary one by the odd lift \(z g(zy)\), still of degree at most three.

A genuine quintic under this hypothesis must have \(j_{12}=3\), so \(D\ge H^2+K^2+3\). Order the positive numerators so \(p\ge q\). Also \(p+q\le16\), since \(\mathbb E|z+w|=1\). Hence \(1\le p\le15\), and
\[
p^2+q^2+r^2/3
\le p^2+\min(p,16-p)^2+(24-p)^2/3
\le253.
\]
For the last inequality the right side is convex on each of \([1,8]\) and \([8,15]\); its endpoint values are \(535/3,640/3,253\). Cauchy–Schwarz now gives
\[
\frac{(pH+qK+r)^2}{256D}\le\frac{253}{256}<1.
\]
This eliminates **every** genuine quintic profile with \(\max J\le3\), without reconstructing a cofactor or assuming any ordinary symmetry.

**Lean status.** The reusable proof text is Turn 7 verbatim from `q4_char_laplacian` through `q4_level1`, together with the independent declaration `q4_grid`. These declarations elaborated without errors; in particular `q4_corner_bound` and `q4_charge_bound` prove the walk and correlation steps under the displayed Laplacian hypothesis. The character identity used there was checked as:

```lean
private theorem q4_char_laplacian {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    ∑ i, (character s x - character s (cutToggle i x)) =
      2 * (s.card : ℝ) * character s x := by
  classical
  have he (i : Fin n) : character s x - character s (cutToggle i x) =
      if i ∈ s then 2 * character s x else 0 := by
    rw [cut_toggle_char]
    by_cases hi : i ∈ s <;> simp [hi] <;> ring
  simp_rw [he]
  simp [nsmul_eq_mul] <;> ring
```

The full submission did **not** compile. The sole reported error was in `q4_quartic_data`: the cardinality-three case left `True ∨ fourierCoeff f s = 0 ∨ character s x = 0`. Its left disjunct is immediate, but no corrected submission was run, so `q4_aligned_count` is not claimed as an end-to-end Lean result. The remaining quintic profiles are candidates for cofactor tests, not certified feasible gates or evidence for either direction of \(P\).
