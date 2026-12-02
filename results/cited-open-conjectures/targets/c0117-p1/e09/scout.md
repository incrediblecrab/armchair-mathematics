I know no pre-paper counterexample to Conjecture 1.3. Three classical constructions give exact tests for the proposed families; the first also clarifies what a change of mode can and cannot tell you.

1. **Modal shoulders: Gessel’s bounded-LIS determinant (1990).** Let \(T_{s,k}\) count permutations of \(s\) with LIS at most \(k\). Gessel’s identity gives
   \[
   \sum_{s\ge0}T_{s,k}\frac{z^{2s}}{(s!)^2}
   =\det\!\bigl[I_{i-j}(2z)\bigr]_{i,j=1}^{k}.
   \]
   Truncating the series and taking \(P_{s,k}=T_{s,k}-T_{s,k-1}\) gives an exact source for both the modes and the **full** convolution coefficients. Baik–Deift–Johansson (1999) motivates the \(n^{1/6}\) window, but its limit law does not determine an integer mode or a coefficient sign. For ranking candidates, the proposed progress fraction simplifies to
   \[
   1-\frac{mD}{(n-m+1)A(m)},\qquad D=A(m-1)-A(m).
   \]
   Thus neither factorial normalization nor floating-point probabilities are needed.

2. **Diagonal marked model: ordinary Laguerre polynomials.** The marked row satisfies \(b(s,k)=s!\binom{s}{k}/k!\), so its generating polynomial is \(s!L_s(-x)\), including the empty mark at \(k=0\). In particular the full marked coefficient for rows \(u,v\) is
   \[
   C_{u,v}(d)=\frac{u!v!}{d!}\sum_k
      \binom dk\binom uk\binom v{d-k}.
   \]
   This gives an integer benchmark for both parities. At even \(d\), the central split is just one summand; at odd \(d\), there is no fixed central split. Comparing \(A_1C_0\) with \(A_0C_1\) measures the effect of replacing marked counts by exact LIS counts, separately from the sign test \(A_1-A_0\).

3. **Skew crossover: Schensted correspondence and the Frame–Robinson–Thrall hook-length formula.** Write \(a_{N,r}=P_{N,N-r}\). Every contributing shape is \((N-r,\mu)\), with \(\mu\vdash r\) and \(\mu_1\le N-r\). Factoring the hooks in its first row gives
   \[
   a_{N,r}=\binom Nr^2
   \sum_{\substack{\mu\vdash r\\\mu_1\le N-r}}(f^\mu)^2
   \prod_{j=1}^{\mu_1}
   \left(\frac{N-r-j+1}{N-r-j+1+\mu'_j}\right)^2.
   \]
   On the stable long side \(N\ge2r\), dropping the product gives **exactly the marked count**, since \(\sum_{\mu\vdash r}(f^\mu)^2=r!\). The product therefore identifies the correction omitted by the marked crossover estimate. This is an independent small-deficit check on the stable formula, not a practical partition enumeration at \(r=400\). It recovers \(a_{N,0}=1\) and \(a_{N,1}=(N-1)^2\); even an exact crossing of those two short-side contributions does not certify failure without the signed remainder.
