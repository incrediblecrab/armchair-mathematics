REPORT:

Neither `answer_P` nor `answer_notP` was proved. The **finite endpoint escape bound** compiled for every real \(p>1\), including the sharper constant at \(p=2\). The full Lean declaration and proof are `Problem.EscapeComplete.finite_endpoint_escape` in turn 7 (`exit 0`). There is also a limitation: even preserving all scalar demand scores, one can make every minimum-cost escape perpendicular to its demand.

**Verified bound.** Let \(d_j=d(x_j,y_j)\), assign each positive-length demand its dyadic scale \(h_j\le d_j<2h_j\), and let \(M\) bound \(\sum_j w_j|g(x_j)-g(y_j)|\) for every scalar 1-Lipschitz \(g\), with \(w_j\ge0\). Write \(Q_p(x,z)\) for the infimum of \(\sum_i d_i^p\) over finite chains from \(x\) to \(z\). Let \(R_{p,h}(x)\) be the infimum of \(Q_p(x,z)/h^p\) over \(d(x,z)\ge h/8\), capped at one and equal to one for an empty escape set. For finite \(b\)-doubling \(S\), the checked Lean conclusion is:

```lean
(∑ j ∈ A, w j * dist (x j) (y j) *
  max (escapeRatio p (h (level j)) (x j)) (escapeRatio p (h (level j)) (y j))) ≤
    2 * ((b^6 : ℕ) : ℝ) * glueConst p * M
```

Here `glueConst 2 = 3`; otherwise it is \(C_p=2+(1-2^{1-p})^{-1}\). Thus the \(p=2\) bound is \(6b^6M\). For any \(\delta>0\), the total demand mass \(\sum w_jd_j\) on pairs where **either** endpoint has \(R_{p,h_j}>\delta\) is at most \(2b^6\,\mathrm{glueConst}(p)M/\delta\).

The factor \(b^6\) comes from coloring an \(h/8\)-separated covering net: the sites within \(3h\) of a site lie in its \(4h\)-ball, and six halvings give open \(h/16\)-balls, each containing at most one site. For each color, take the truncated \(Q_p/h^{p-1}\)-distance to the complement of its open \(h/4\)-balls. At the endpoint with larger \(R\), a net site within \(h/8\) supplies a cut of value at least \(hR\); the other endpoint is outside every ball of that color, so its value is zero. Cut increments are at most \(\min(h,d^p/h^{p-1})\). Below scale \(d\) the dyadic sum is at most \(2d\); above it the bounds decay by \(2^{1-p}\). Sign selection preserves the weighted contribution from each demand’s assigned scale, and summing over colors gives the displayed bound using \(d_j<2h_j\).

**Verified shortcut.** Turn 5 compiled `EscapeChain.close_finite` and `minimum_cost` for attained finite chain minima; turn 6 compiled `EscapeChain.first_exit`. If \(R_{p,h}(x)\le\delta<1\), the cap cannot be responsible for the value, so a minimizing escape chain costs at most \(\delta h^p\). Stop it at its first exit \(z\). Every earlier vertex is at distance \(<h/8\) from \(x\), and each step is at most \(\delta^{1/p}h\). Hence
\[
h/8\le d(x,z)<(1/8+\delta^{1/p})h,\qquad
\Bigl(\sum_{\rm prefix}d_i^p\Bigr)^{1/p}
\le \delta^{1/p}h\le 8\delta^{1/p}d(x,z).
\]
This gives the requested chord-to-chain ratio of at least \(1/(8\delta^{1/p})\) for \(\delta>0\).

**Why alignment does not follow** (argument, not Lean-checked). Take any finite Hilbert demand instance \(X\) with at least one positive-length demand, minimum point separation \(m>0\), and \(H=\max_j h_j/8\). Form \(Y=X\times\{0,\eta,\ldots,N\eta\}\) in the Hilbert product, with \(\eta=H/N\), and put every demand at height zero. The optimal \(M\) is unchanged: every scalar test on \(Y\) restricts to one on \(X\), and every test on \(X\) extends by ignoring height. Doubling stays uniform: the line grid is 5-doubling by interval packing, and two halvings in each factor cover a product ball by at most \(25b^2\) products of radius-\(r/4\) balls, each contained in a radius-\(r/2\) ball.

At demand scale \(h\), a vertical chain first exits at height \(t=\eta\lceil h/(8\eta)\rceil\), at cost \(t\eta^{p-1}\le H\eta^{p-1}\). For fixed \(p>1\) and \(\delta>0\), choose \(N\) so this upper bound is below both \(m^p\) and \(\delta\min_j h_j^p\). Any step changing the \(X\)-coordinate costs at least \(m^p\), so **every minimizing escape stays in its vertical fiber**. Within the fiber, every nonzero step of length \(s\) costs \(s^p\ge\eta^{p-1}s\), and reaching the exterior requires total length at least \(t\); thus the stated vertical cost is exactly minimal. Its exit chord has length in \([h/8,h/8+\eta)\) but zero projection onto the demand.

The filter therefore rules out proposed small-\(M\) instances with expensive endpoint escapes. Cheap escapes alone, even at both endpoints and with chords of comparable length, do not supply directional information or settle \(P\).
