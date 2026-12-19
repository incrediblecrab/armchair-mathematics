REPORT:

**No counterexample in the prescribed grid.** For \(\lambda=((2m)^a,m^c)\), with \(3\le m\le8\), \(a,c\in\{1,2,4\}\), and distinct \(k\in\{2,3,m,m+1\}\), I tested every dominated hook \(\mu=(n-b,1^b)\), namely \(n-2m\le b<n\). The 2,322 normalized polynomials had **zero negative coefficients**. Of 4,440,144 coefficients from degree zero through the respective top degrees, 2,573,019 were positive. Every polynomial had contiguous positive support and leading coefficient \(1\) at degree \(k\sum_i\binom{\lambda_i}{2}+\binom{b+1}{2}\).

**Extraction.** Applying the Hall–Littlewood creation operator \(B(z)g=\operatorname{Exp}[zX]g[X-(1-t)/z]\) to \(Q'_{(1^b)}=(t;t)_b e_b[X/(1-t)]\) and taking \([z^{n-b}]\) gives
\[
Q'_{(n-b,1^b)}
=(t;t)_b\sum_{s=0}^b(-1)^{b-s}h_{n-s}[X]e_s[X/(1-t)].
\]
Pairing with \(J_\lambda\) by Hall Cauchy therefore gives the proposed identity
\[
F_{\lambda,(n-b,1^b)}
=(t;t)_b(-1)^b[u^b]\frac{J_\lambda[1-u/(1-t);q,t]}{1-u},
\]
with ordinary division outside the plethysm. Branching off the letter \(1\) leaves interlacing \(\nu\); the top-degree term of the integral principal specialization in §2.6 gives \(J_\nu[-u/(1-t)]=(-u)^{|\nu|}q^{\sum_i\binom{\nu_i}{2}}\). I combined these signed terms and tested the **full normalized polynomials** using exact integer arithmetic, without a degree cutoff.

**Checks.** Through size 13, extraction agreed symbolically with Hall–Littlewood vertical Pieri on the entire elementary-product basis for every hook (3,959 equalities). Independent Macdonald Pieri inversion also matched all 3,959 hook coordinates \(F\) at each of \((q,t)=(2,3),(4,2)\). All 207 column controls matched \(C_k(\lambda,1^n)=t^{k\sum_i\binom{\lambda_i}{2}}[n]_t!\).

For an explicit interior value, \(\lambda=(6,3)\), \(\mu=(5,1^4)\), \(k=2\) gave support \([8,46]\), both endpoints \(1\), and \([t^{27}]C_2=13{,}073\). Thus the alternating sums do not produce a counterexample anywhere in this grid. The evidence favors Conjecture 1.5 but does not settle it outside the tested parameters.
