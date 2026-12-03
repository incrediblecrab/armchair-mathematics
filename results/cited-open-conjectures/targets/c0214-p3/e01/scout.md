I don’t know a counterexample to the shifted-skew conjecture. Three classical techniques give exact tests for the proposed families. In particular, finite differences sharpen the long-arm test: **its numerator has degree at most \(s-1\), not just \(s\)**.

1. **Compact shapes: use Stanley’s \(P\)-partition descent formula as an independent certificate.** Label the \(d\) cells in row-major order, and let \(e_j\) count linear extensions with \(j\) descents in those labels. This is a natural labeling, so
   \[
   \Omega(t)=\sum_{j=0}^{d-1}e_j\binom{t+d-1-j}{d},
   \qquad
   [t]\Omega(t)=\frac1d\sum_{j=0}^{d-1}\frac{(-1)^j e_j}{\binom{d-1}{j}}.
   \]
   For \((8,6,5,3,2)/(4,2)\), \(d=18\). The \(e_j\) can be computed on the ideal lattice by adjoining one cell at a time: besides the ideal and descent count, only the **last row** is needed, since a descent occurs exactly when the next cell is in an earlier row. Thus an 18-entry integer vector can cross-check a negative matrix-log entry without using the strict-chain counts that produced it.

2. **Long arm: apply finite-difference cancellation before root isolation.** Write \(N_{k,x}\) for the proposed core count with entry \(x\) at \((1,6)\), and let \(R\) be the \(s\)-cell shape below row one. In \(P(m)=(h)_{s+1}[t]\Omega_m(t)\), the contribution indexed by \(k,x\) contains the factors
   \[
   (k-1)!\binom{m+k-x}{k-x}(h+k)_{s+1-k}.
   \]
   Since \(h=m+6-u\), only \(x=1\) can contribute to degree \(s\), and then the displayed product is monic in \(m\). But \(x=1\) forces the entire core top row to be \(1\), leaving the lower filling unrestricted: \(N_{k,1}=\Omega_R(k)\). Hence
   \[
   [m^s]P(m)=\sum_{k=1}^{s+1}(-1)^{k-1}\binom{s+1}{k}\Omega_R(k)
             =\Omega_R(0)=0.
   \]
   The middle equality is the vanishing \((s+1)\)-st difference of a degree-\(s\) polynomial. This gives an exact check on every parameter choice. For \(m\ge11\), expanding \(P(11+n)\) in the basis \(\binom nj\) gives a quick sufficient positivity test if all its forward differences at \(n=0\) are nonnegative; a negative difference alone is **not** a counterexample.

3. **Single comparison: diagonal slicing gives the marked counts, not just the block totals.** Use classical interlacing patterns and Schur branching. Write \(S_{\nu/q}(a)=s_{\nu/(q)}(1^a)\), taking it as zero if the one-row partition \((q)\) does not fit, and treating \(q=0\) as empty. Then
   \[
   A_x(t)=\sum_{\nu\subseteq((t-1)^{\min(r,w)})}
      S_{\nu/(t-x)}(r-1)\,S_{\nu/0}(w),\qquad
   B_y(t)=\sum_{\nu\subseteq((t-1)^s)}
      S_{\nu/(t-y)}(s-1).
   \]
   To see the marking, replace each entry \(a\) by \(t-a\) and slice along diagonals parallel to the main diagonal \(\nu\). In the rectangle there are two interlacing chains from \(\nu\); the one toward the bottom-left ends at the single entry \(t-x\). The shifted staircase has only the chain toward the top-right, ending at \(t-y\). These formulas give a check on the gluing DP for small parameters. Once the glued counts are known, the linear coefficient needs no full interpolation: it is \(\sum_{k=1}^d(-1)^{k-1}\binom dk\Omega(k)/k\).

**Useful controls:** Proctor’s shifted trapezoid \((a+b-1,a+b-3,\ldots,b-a+1)\), \(b\ge a\), has the same bounded-filling polynomial as the \(a\times b\) rectangle, so it supplies positive controls with stepped boundaries. For a negative control, one minimum below four incomparable maxima gives \(\sum_{j=1}^t j^4\), with linear coefficient \(-1/30\). It tests the sign and \(t-1\) convention, but **is not a shifted-skew counterexample**: a cell can have at most two upper covers.
