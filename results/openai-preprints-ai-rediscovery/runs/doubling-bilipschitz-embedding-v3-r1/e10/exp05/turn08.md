REPORT:

Neither `answer_P` nor `answer_notP` is proved. The cyclic-orbit attack produced a **uniform one-annulus chart**, but also a **lower bound ruling out a single sparse character chart across all annuli**. The lower bound applies even to a family with doubling constant at most 24 for which no generator makes the distances monotone.

**The obstruction.** Turn 7 compiled `Problem.CyclicSpectralBudget.sparse_dyadic_lower_bound` without `sorry`. Its exact Lean statement was:

```lean
theorem sparse_dyadic_lower_bound {I : Type*} (s : Finset I)
    (a : I → ℝ) (z : I → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (n : ℕ) (U : ℝ)
    (fit : ∀ j ≤ n,
      (2 : ℝ)^j ≤ ∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2 ∧
      (∑ i ∈ s, (a i * ‖z i ^ (2^j : ℕ) - 1‖)^2) ≤ U * (2 : ℝ)^j) :
    (n : ℝ) ≤ 11 * U * s.card
```

The mechanism is a bound on how many scales **one character** can pay for. Fix \(i\), and set \(p_j=z_i^{2^j}\), \(v_j=a_i^2/2^j\), and \(e_j=v_j|p_j-1|^2\). The fit hypothesis gives \(e_j\le U\) and \(\sum_i e_j\ge1\) at each tested scale. Also \(e_j\le4v_j\), \(v_{j+1}=v_j/2\), and
\[
2e_{j+1}=e_j|p_j+1|^2.
\]
If \(v_j\ge U\), then \(|p_j-1|^2\le1\), so \(|p_j+1|^2=4-|p_j-1|^2\ge3\). Define \(R_j=11U-2e_j\) when \(v_j\ge U\), and \(R_j=8v_j\) otherwise. Then \(e_j+R_{j+1}\le R_j\): above the threshold this is \(3e_j\le2e_{j+1}\); below it this is \(e_j\le4v_j\); at the crossing it follows from \(e_j\le U\) and \(v_{j+1}<U\). Since \(R_n\ge0\) and \(R_0\le11U\), each character pays at most \(11U\) in total. Summing over characters proves the stated bound.

**A uniformly doubling, nonmonotone witness for that obstruction** (mathematical application, not separately Lean-compiled). For \(n\ge1\), take \(N=2^{n+2}\), \(G=\mathbb Z/N\), \(I=\{0,\ldots,N/2-1\}\), and the real Hilbert orbit
\[
X(x)=2^{-1/2}\bigl(\mathbf1_{I+x},\,(-1)^x\bigr)\in\mathbb R^{N+1}.
\]
Write \(t(h)=\min(h,N-h)\) for the cyclic step length, using the representative \(0\le h<N\). Translating the half-cycle interval by \(h\) changes exactly \(2t(h)\) indicator entries. Thus the squared offset distance is
\[
\rho(h)^2=t(h)+2\mathbf1_{\{h\ \mathrm{odd}\}}.
\]
The minimum nonzero squared distance is 2, attained at step 2, whereas every generator is odd and has squared distance at least 3. Thus no generator puts the distances in nondecreasing cyclic-step order.

To check doubling with **open** balls, take a maximal \(r/2\)-separated subset of \(B_r(0)\). Its signed integer representatives lie in \((-r^2,r^2)\), since \(t(h)\le\rho(h)^2\). Since \(\rho(h)^2\le3t(h)\), distinct representatives differ by at least \(r^2/12\). An interval of span strictly less than \(2r^2\) contains at most 24 such representatives. Maximality gives the required open \(r/2\)-cover; translation gives it at every center.

Now \(\rho(2^{j+1})^2=2^{j+1}\) for \(0\le j\le n\). Suppose a chart consisting of \(q\) weighted complex characters has distortion \(D\). Absorb its lower scale into its amplitudes. Apply the compiled lemma with \(z_i=\chi_i(1)^2\), amplitudes divided by \(\sqrt2\), and \(U=D^2\). It gives
\[
\boxed{q\ \ge\ n/(11D^2).}
\]
This allows **arbitrary new characters**, not merely reweightings of the original support. The number of occupied dyadic distance shells is of order \(n\), so the linear dependence on shell count in the proposed all-shell sparsification cannot be removed at fixed distortion.

**What works on one annulus.** Here is the positive construction, including control at arbitrarily small offsets. Let \(\rho\) be a finite cyclic Hilbert character-orbit metric with doubling constant \(b\), write \(B_t=\{h:\rho(h)<t\}\), and fix \(u=2^{-m}r\). Iterated doubling covers \(B_r\) by at most \(b^m\) translates of \(B_u\). Match squared distances at the cover centers and match the one additional quantity \(\sum_{h\in B_{4u}}\rho(h)^2\). These are linear tests on squared character amplitudes. At most \(q=b^m+1\) characters suffice: if more coefficients are positive, take a linear dependence among their test vectors, orient it to have a positive entry, and subtract the largest multiple preserving nonnegativity. This kills a coefficient without changing any test; iterate.

Let \(F\) be the resulting chart and \(L(h)\) its offset distance. For \(h\in B_{2u}\) and \(x\in B_{2u}\), both \(x\) and \(x+h\) belong to \(B_{4u}\). Squaring \(L(h)\le L(x)+L(x+h)\) and summing gives
\[
|B_{2u}|L(h)^2
 \le 4\sum_{B_{4u}}L^2
 =4\sum_{B_{4u}}\rho^2
 \le 64u^2|B_{4u}|.
\]
Doubling and translation invariance give \(|B_{4u}|\le b|B_{2u}|\). Thus \(L(h)\le Ku\) throughout \(B_{2u}\), with \(K=8\sqrt b\).

To turn this additive guard into a *multiplicative* small-offset bound, normalize \(w(y)=(u-\rho(y))_+\) to a probability \(p\), and put \(Y(x)=\sum_y p(y)F(x+y)\). For \(\rho(h)\le u\), the difference \(w(y-h)-w(y)\) is supported in \(B_{2u}\) and bounded in absolute value by \(\rho(h)\). Moreover \(\sum w\ge (u/2)|B_{u/2}|\) and \(|B_{2u}|\le b^2|B_{u/2}|\). Hence
\[
\sum_y|p(y-h)-p(y)|\le 2b^2\rho(h)/u.
\]
These signed differences sum to zero, so in the formula for \(Y(x+h)-Y(x)\) one may multiply them by \(F(x+y)-F(x)\) rather than by \(F(x+y)\). The guard bounds each such vector by \(Ku\). Consequently
\[
\|Y(x+h)-Y(x)\|\le16b^{5/2}\rho(h)\qquad(\rho(h)\le u).
\]
Also \(\|Y(x)-F(x)\|\le Ku\). For \(h\in B_r\), snap to a matched center \(c\) with \(\rho(h-c)<u\). Moving the two endpoints from \(Y\) to \(F\) costs at most \(2Ku\), snapping in \(F\) costs at most \(Ku\), and \(|\rho(c)-\rho(h)|<u\). Thus
\[
\left|\|Y(x+h)-Y(x)\|-\rho(h)\right|\le(1+24\sqrt b)u.
\]
Averaging preserves the character count: each \(\chi_i(x)\) is multiplied by the fixed scalar \(\sum_y p(y)\chi_i(y)\). Taking \(2^m\ge4(1+24\sqrt b)\) gives stretch between \(1/2\) and \(3/2\) on \([r/2,r)\), with \(m\) independent of the number of smaller occupied shells.

In fact the chart can be bounded at **large** offsets as well, by an elementary final fold (not Lean-compiled). For each smoothed amplitude \(A_i\), set \(k_i=\max(1,\lfloor A_i/r\rfloor)\) and replace \(A_i\chi_i\) by \((A_i/k_i)\chi_i^{k_i}\). This never increases a chord, since \(|z^k-1|\le k|z-1|\) for unit \(z\). On \(B_r\) each old chord is at most \(5r/4\). If \(k_i>1\), write \(|\chi_i(h)-1|=2\sin\alpha\), \(0\le\alpha\le\pi/2\). Then
\[
k_i\alpha\le (\pi/4)k_i|\chi_i(h)-1|\le5\pi/16.
\]
Using \(\sin(k_i\alpha)\ge2k_i\alpha/\pi\), the folded chord retains at least \(2/\pi\) of the old one. Every folded amplitude is at most \(2r\), so the diameter is at most \(4r\sqrt q\). The resulting chart has lower stretch at least \(1/\pi\) on the chosen annulus and global upper stretch at most
\[
\max\{16b^{5/2},\ 2+24\sqrt b,\ 4\sqrt q\}.
\]
The three terms cover \(\rho(h)\le u\), \(u<\rho(h)<r\), and \(\rho(h)\ge r\), respectively.

**Lean record and limit.** The full checked proof texts for `CyclicSpectralBudget.sparse_dyadic_lower_bound`, `CyclicAnnularFold.tent_kernel`, and `CyclicAnnularFold.smooth_annulus` are in turn 7 (exit 0). The energy guard is `CyclicGuard.ball_energy_guard` in turn 2; preservation of characters under averaging is `CyclicSmooth.avg_character` in turn 3. The one-annulus construction therefore achieves the requested small-offset control. What fails is combining the annuli into one uniformly sparse character chart: the 24-doubling family proves that impossible. It does **not** obstruct general bi-Lipschitz maps; its metric is itself within a factor \(\sqrt3\) of the square root of the cyclic step metric. No obstruction to arbitrary folds, or construction of such folds for general doubling Hilbert sets, was established.
