I know of no pre-paper counterexample. One exact conclusion is available without a scan: **both proposed stable rays have positive margin for all sufficiently large \(t\)**. That leaves open a finite-\(t\) failure on those rays. For the plateau, classical asymptotics support looking near \(g=m/k\), but also identify a factor that matters when locating the crossover.

**1. Equal-width plateau: Regev’s fixed-strip asymptotics.** Let \(p(s,k)=P_{s,k}\) and \(U_k(s)=\sum_{j\le k}p(s,j)\). By Robinson–Schensted and conjugation of Young diagrams, \(U_k(s)\) is a sum of squared tableau dimensions over shapes with at most \(k\) rows. Regev’s *Asymptotic values for degrees associated with strips of Young diagrams* (1981) gives, for fixed \(k\),
\[
U_k(s)\sim C_k k^{2s}s^{-(k^2-1)/2}.
\]
The same equivalent holds for \(p(s,k)\), since \(U_{k-1}(s)\) is exponentially smaller. Thus, with \(n=m+g\), the proposed crossover ratio is asymptotic to
\[
\frac{p(m,k-1)p(n,k+1)}{p(m,k)p(n,k)}
\sim
\frac{C_{k-1}C_{k+1}}{C_k^2}
\frac{(m/n)^{k+1/2}}{m}
(1-k^{-2})^{2m}(1+k^{-1})^{2g}.
\]
The extra **\(1/m\)** means that balancing the two exponentials alone underestimates the asymptotic crossover gap, even at fixed \(k\). I would locate the first crossover by exact integer comparison, not use this estimate as a cutoff. Neither split determines the sign of the full convolution.

**2. Complete slab: Gessel’s determinant and Kronecker substitution.** Gessel’s *Symmetric functions and P-recursiveness* (1990) gives the exact normalization
\[
U_k(s)=(s!)^2[z^{2s}]\det\!\bigl(I_{i-j}(2z)\bigr)_{1\le i,j\le k}.
\]
Difference adjacent columns to obtain exact widths. An independent check that catches both normalization and width-index errors is \(U_2(s)=\binom{2s}{s}/(s+1)\). For the packed scan, the proposed guard is sound: each unsigned product coefficient is at most \((256!)^2\), so every guarded digit \(Q/2+A_d-B_d\) lies strictly between \(0\) and \(Q\). There is no inter-degree carry or borrow, and the guard bit clears **exactly** when \(A_d<B_d\).

**3. Stable deficits: Jacobi–Trudi gives a single sum, without enumerating partitions of 176.** For \(s\ge2a\), set \(b_a(s)=p(s,s-a)\). A deduction from classical symmetric-function identities is
\[
\boxed{\displaystyle
b_a(s)=\sum_{j=0}^{a}(-1)^{a-j}
  \binom{s}{j}^{\!2}j!\binom{2s-2j-1}{a-j}.}
\]
To see why, put \(E(z)=\sum_{i\ge0}e_i z^i\) and \(F_a=[z^a]E(-z)(1+zp_1)^s\). Jacobi–Trudi expansion along the first row gives \(\langle F_a,s_\mu\rangle=f^{(s-a,\mu)}\) for every \(\mu\vdash a\) in the stable range. Hence \(b_a(s)=\langle F_a,F_a\rangle\) by Robinson–Schensted. The Hall scalar-product Cauchy identity gives
\[
\sum_{a\ge0}\langle F_a,F_a\rangle h^a
=\sum_{j=0}^{s}\binom{s}{j}^{2}j!\,h^j(1-h)^{2s-2j-1},
\]
whose \(h^a\) coefficient is the displayed sum. This also supplies the high-width entries needed for the slab.

Only \(j=a\) contributes the leading term \(s^{2a}/a!\). Consequently the unshifted deficit convolution has top homogeneous part \((m^2+n^2)^r/r!\). On shifting \((8t,9t)\) to \((8t-1,9t+1)\), its contribution gives the **exact** leading coefficient
\[
[t^{2r-1}]D(t)=\frac{2\cdot145^{r-1}}{(r-1)!}>0;
\]
all lower homogeneous parts lose at least one degree on subtraction. This proves eventual positivity and gives an independent check on the highest forward difference. I have not evaluated the remaining differences or the slab and plateau minima, so I have no negative coefficient certificate and no basis to call the conjecture false.
