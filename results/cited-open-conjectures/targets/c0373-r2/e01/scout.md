I don’t know an exact counterexample to Conjecture 1.2. The strongest pre-paper lead I know is the **discrete Bessel kernel**: on much of the proposed right shoulder, its one-point formula gives the *exact* \(P_{n,k}\), not just an asymptotic locator.

**Right shoulder.** Borodin, Okounkov and Olshanski (2000) give the particle process \(\{\lambda_i-i\}\) for poissonized Plancherel measure. By Schensted’s correspondence, the LIS length is \(\lambda_1\). The useful observation is that if \(n<2(k+1)\), then site \(k-1\) is occupied **if and only if** \(\lambda_1=k\): occupancy by particle \(i\ge2\) would require \(\lambda_i=k+i-1\ge k+1\), hence at least \(2(k+1)\) boxes.

The kernel’s occupation probability at that site is \(\sum_{r\ge k}J_r(2\sqrt{s})^2\). Expanding the Bessel series and using Vandermonde’s identity gives its coefficient of \(s^m\) as \((-1)^{m-k}\binom{2m-1}{m-k}/(m!)^2\) for \(m\ge k\ge1\). Multiplying by \(e^s\) to remove poissonization therefore gives the exact integer formula
\[
\boxed{\displaystyle
P_{n,k}=\sum_{m=k}^n(-1)^{m-k}
  \binom nm^2(n-m)!\binom{2m-1}{m-k},
  \qquad 1\le k\le n<2(k+1).}
\]
This is a deduction from the kernel, not a formula I recall the authors stating. It supplies a whole depth-\(t\) input stencil when \(k-t\ge1\) and \(n<2(k-t+1)\). By contrast, the marked-subsequence proxy has generating polynomial \(n!L_n^{(0)}(-x)\), a classical Laguerre polynomial; its curvature is not a certificate for \(P_n\).

**Fixed defect.** Setting \(k=n-d\) and \(u=n-m\) in the box gives the polynomial directly, without interpolation:
\[
P_{n,n-d}=\sum_{u=0}^{d}(-1)^{d-u}u!\binom nu^2
                       \binom{2n-2u-1}{d-u}\qquad(n\ge\max(1,2d)).
\]
The term \(u=d\) alone has degree \(2d\), giving leading coefficient \(1/d!\). This supplies symbolic inputs for the proposed forward-difference test. Schensted’s correspondence and the Frame–Robinson–Thrall hook-length formula give an independent exact check by summing \((f^{(n-d,\mu)})^2\) over \(\mu\vdash d\).

**Tracy–Widom window.** Baik–Deift–Johansson (1999) identify the limiting **CDF** as \(F_2\), so the profile to screen for point counts is the **density** \(g=F_2'\). The Tracy–Widom Painlevé II representation (1994) lets one differentiate \(g\) and iterate \(g\mapsto(g')^2-gg''\) without numerically differencing a sampled CDF. That can rank candidate sites, but CDF convergence does not control the cancellations in a fifth discrete iterate. For a certificate there, I would use Gessel’s Bessel determinant (1990) to extract the exact input counts and apply integer \(L\). None of these asymptotic or polynomial observations alone establishes a negative iterate.
