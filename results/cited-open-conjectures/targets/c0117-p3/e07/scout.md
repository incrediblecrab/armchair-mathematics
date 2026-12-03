I know of no pre-paper counterexample. The classical hook formula gives **positive evidence at every fixed distance \(r\ge1\) from the top degree**: the diagonal difference at degree \(2N-r\) is positive for all sufficiently large \(N\), with \(r\) fixed. That does not settle the proposed \(r\approx2\sqrt N\) test. Three pre-paper constructions bear directly on the searches.

1. **Maximum insertions: Young-lattice branching gives an independent exact count.** Write \(f^\lambda\) for the number of standard tableaux of shape \(\lambda\). Then
   \[
   B_t(k)=\sum_{\substack{\lambda\vdash t\\\lambda_1=k}}
      f^\lambda f^{(\lambda_1+1,\lambda_2,\ldots)}.
   \]
   Indeed, after taking the inverse permutation, inserting the maximum becomes appending a letter of specified rank. In the RSK recording tableau, deleting the last box recovers the old shape. For an edge \(\lambda\nearrow\nu\), there are \(f^\lambda\) recording tableaux with that last edge and \(f^\nu\) insertion tableaux. Exactly the first-row edge raises the LIS. This tests the proposed cumulative-difference formula for \(B_t(k)\) without subtracting two large counts. A maximum ratio at most one certifies only the triples actually covered, unless the other triples through \(n=300\) have a separate certificate.

2. **Growing top distance: use the first-row hook formula before interpolating.** Put \(Q_a(t)=P_{t,t-a}\). For \(t\ge2a\), every relevant shape is \((t-a,\mu)\) with \(\mu\vdash a\). Writing \(\ell=\ell(\mu)\), the Frame–Robinson–Thrall formula gives
   \[
   f^{(t-a,\mu)}
   =\frac{f^\mu}{a!}\,(t)_{\underline{a-\ell}}
      \prod_{i=1}^{\ell}(t-a-\mu_i+i),
   \]
   where the underline denotes a falling factorial. Summing the squares gives an independent evaluation using only partitions of \(a\). It also proves that \(Q_a\) has degree \(2a\) and leading coefficient \(1/a!\), since \(\sum_{\mu\vdash a}(f^\mu)^2=a!\).

   In particular, \(H_r(s,t)=\sum_{a+b=r}Q_a(s)Q_b(t)\) is symmetric with leading homogeneous part \((s^2+t^2)^r/r!\). In \(H_r(N-1,N+1)-H_r(N,N)\), symmetry cancels the first-order shift in **every** homogeneous part. Thus the exact leading term of the diagonal difference is \(2^rN^{2r-2}/(r-1)!\). This proves the proposed scaled margin tends to one for fixed \(r\), without assuming that convergence is uniform in \(r\). A simple exact check is \([x^{2N-1}](P_{N-1}P_{N+1}-P_N^2)=2\) for \(N\ge2\).

3. **Off-diagonal crossovers: Gessel’s bounded-subsequence determinant computes the actual rows.** Gessel’s 1990 identity is
   \[
   \sum_{t\ge0}\frac{A_t(k)}{(t!)^2}z^{2t}
      =\det\!\left[I_{i-j}(2z)\right]_{i,j=1}^{k}.
   \]
   Subtract adjacent bounds to recover \(P_{t,k}\). The marked-subsequence crossover is useful for selecting degrees, but \(W(t,k)\) counts a permutation once *per marked subsequence*, not once per permutation of LIS \(k\). For an exact sign certificate, a CRT modulus product exceeding \(321!\) suffices to reconstruct each nonnegative **row entry** through \(t=321\); then form both full convolutions over the integers. That modulus bound need not suffice for reconstructing the product coefficients directly.
