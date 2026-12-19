REPORT:

**No counterexample found.** The corrected lookup implication holds on 24 unbounded axial families in affine \(B_3\). The search also found an infinite family where **every cover misses positivity, but exactly two rise-three reflection neighbors detect it**. Thus a covers-only search would give a false counterexample at every parameter.

**Certified region.** Write \(t_p h\) for \(X\mapsto p+hX\), with \(p\in\mathbb Z^3\) of even coordinate sum and \(h\) a signed permutation. The 24 families are
\[
w=t_{nv}h,\qquad n\ge3,\qquad
v\in\{\pm2e_1,\pm2e_2,\pm2e_3\},\qquad h\in\{1,s_1,s_2,s_3\},
\]
where \(s_1,s_2\) swap consecutive coordinates, \(s_3\) negates the third, and \(s_0(X)=(1-X_2,1-X_1,X_3)\).

The subword automaton gave an exact interval formula. For each finite orientation \(g\) and nonzero \(r\in\{-1,0,1\}^3\), set
\[
c_g(r)=\max\{r\cdot p:t_pg\le t_{3v}h\}-6.
\]
Then \(t_pg\le t_{nv}h\) iff \(r\cdot p\le2n+c_g(r)\) for every such \(r\), on the even-sum lattice. This was checked by induction under translation-block appending, not extrapolated from sampled powers. Counting the integer mirror indices in each of the nine root directions gives \(d_w\).

For the 24 families, let \(D\) be the zeros with an upward positive neighbor and \(U\) the remaining zeros. The unrestricted integer query for an upward edge \(U\to D\) was empty. Since \(U\) has no edge up to a positive vertex either, no saturated chain from \(U\) can reach positivity. Turn 7 retains the compressed certificate for 13 representatives covering all 24 families by inversion; its uncompressed SHA-256 is `99e439fd39ba77e90a02504504e39e838af6356911f8e6e4c12a6a29a450fd3f`. The interval formula was verified for all 288 axial families, **not** the lookup exclusion for all 288.

**Explicit near-miss.** For every integer \(m\ge0\), take
\[
w=t_{(0,-6-2m,0)}(1,2,-3),\qquad
x=t_{(-3-2m,-1,-2)}(1,-3,2),
\]
using signed row notation, so \((1,-3,2)X=(X_1,-X_3,X_2)\). Here \(d_w(x)=\ell(w)=31+10m\) and \(\ell(x)=22+10m\). The table gives **all** upward neighbors \(y=t_{k\alpha^\vee}s_\alpha x\le w\); each listed \(k\) gives one neighbor.

| \(\alpha\) | Mirror indices \(k\) | \(\ell(y)-\ell(x)\) | \(q_w(y)\) |
|---|---|---:|---:|
| \(e_1-e_2\) | \(-2-2m,\ 1\) | 3 | 1 |
| \(e_1-e_3\) | \(-2-2m,\ 2\) | 5 | 0 |
| \(e_1-e_3\) | \(-1-2m,\ 1\) | 1 | 0 |
| \(e_2-e_3\) | \(-1\) | 3 | 0 |
| \(e_2-e_3\) | \(0,\ 1\) | 1 | 0 |

These nine distinct neighbors exhaust \(d_w(x)-\ell(x)=9\). The two positive rows’ **indices** on \(e_1-e_2\) are precisely why this is not a counterexample.

**Finite checks.** The overlap reproduced the logged 897 zero and 8,327 positive dominant pairs across 146 spherical parents. At \(a=8\), the 283 fresh axial tops contained 4,980,226 vertex incidences. Of their zero bases, 417,790 had no positivity above, 136,660 first detected positivity at rise one, and 7,060 first detected it at rise three. Fourteen additional length-61 tops in the \((8,4,2)\) double coset also gave no failure. The evidence favors the assertion; it does not settle it outside the certified regions.
