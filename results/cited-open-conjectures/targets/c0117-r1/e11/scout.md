**I have no certified counterexample.** Three pre-paper constructions give exact tests for the proposed mechanisms. The Plancherel edge motivates the first search, but it does not predict the sign of the coefficient difference.

1. **Diagonal edge band: RSK, the hook-length formula, and Gessel’s determinant.** Let \(f^\lambda\) count standard Young tableaux of shape \(\lambda\). Write \(s=k+r\) and remove the first row \(k\), leaving \(\mu\vdash r\). For \(\mu_1\le k\), the Frame–Robinson–Thrall hook-length formula gives
   \[
   f^{(k,\mu)}=\binom{s}{r}f^\mu
   \prod_{i=1}^{\ell(\mu)}\frac{k+i-\mu_i}{k+i}.
   \]
   By RSK, \(P_{s,k}\) is the sum of the squares of these terms. Thus the remainder is **not** an ordinary Plancherel shape merely conditioned on \(\mu_1\le k\): its weight also contains the squared product, whose first factor is \(1/(k+1)^2\) at the cap \(\mu_1=k\). The Logan–Shepp/Vershik–Kerov edge and the Baik–Deift–Johansson fluctuation scale locate a plausible band, not a sign change. For an exact check independent of that heuristic, Gessel’s 1990 determinant gives the cumulative row:
   \[
   \sum_{\ell\le k}P_{s,\ell}
   =(s!)^2[z^s]\det\!\left[I_{i-j}(2\sqrt z)\right]_{i,j=1}^{k}.
   \]
   Difference adjacent widths **before** convolving.

2. **Asymmetric band: Jacobi–Trudi straightening identifies what the stable extension overcounts.** Write \(R_j(y)=y^jP_j(1/y)\). An independent construction of the extended row is
   \[
   \widehat R_j(y)=\sum_{\lambda\vdash j}(f^\lambda)^2
      \sum_{i\ge1}y^{\,j-\lambda_i+i-1},
   \]
   padding \(\lambda\) with zeros. To see the connection, straighten every prepended sequence \((j-r,\mu)\), \(\mu\vdash r\), instead of rejecting invalid first rows. In a nonzero straightening, if the prepended row lands at position \(i\), then \(\lambda_i=j-r+i-1\). Conversely, deleting row \(i\) and adding one cell to each preceding row recovers \(\mu\); squaring removes the straightening sign. **The \(i=1\) term is exactly \(R_j\); every extra term comes from a lower row.** Since \(\lambda_i\le\lfloor j/2\rfloor\) for \(i\ge2\), no extra term reaches deficit \(r\) when \(j\ge2r-1\). This checks the proposed long-side threshold and gives a short-side correction statistic valid even for \(r>j\). Its coefficients are nonnegative, but the *difference* of the two convolved corrections still needs an exact sign test.

3. **Even-cut band: unique decomposition into direct-sum indecomposable permutations.** With \(P(z,x)=1+\sum_{j\ge1}P_j(x)z^j\), LIS additivity makes the classical sequence construction applicable with the \(x\)-weight intact. The indecomposable series is \(I=1-1/P\). Keeping only its even-length terms and taking sequences gives the useful identity
   \[
   E(z,x)=\frac{2P(z,x)P(-z,x)}{P(z,x)+P(-z,x)}.
   \]
   Thus the all-even deficit can be computed directly from the same exact rows, without enumerating indecomposables. At an even cut \(m\), this sector contributes exactly \(-[x^d]([z^m]E)([z^n]E)\) to the proposed difference: it can have a cut at \(m\), but never at \(m-1\). That certifies the sector’s sign, **not** the full coefficient’s sign.

I know of no pre-paper result that settles the sign of the full difference in these bands. None of these sector or asymptotic observations, by itself, is evidence that the conjecture is false.
