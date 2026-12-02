REPORT:

**No counterexample.** All 228 requested \((r,s,p,c)\) cases have only simple, strictly negative dual Chow zeros: eight at rank 9 and ten at rank 11. In fact, the same exact sign certificate excludes this spike construction at both ranks for **arbitrary leg sizes \(n_i\ge2\)** and arbitrary distinct gains on each leg. This rules out the hypothesis as a counterexample source at these ranks, not Conjecture 7.3 in general.

I counted balanced transversals \(C\) by cyclic convolution and Sturm-tested the gamma polynomial for each of the 102 distinct \((r,s,C)\) triples. The ranges below give the minimum and maximum over all translations \(c\).

| \(r\) | \(s\) | \(C\) range, \(p=7\) | \(C\) range, \(p=31\) | Distinct \(C\) across both fields | Negative gamma roots in every case |
|---:|---:|---:|---:|---:|---:|
| 9 | 1 | 111552–111660 | 18–75245 | 20 | 4 |
| 9 | 4 | 7090–7198 | 0–5846 | 18 | 4 |
| 9 | 8 | 130–238 | 0–238 | 11 | 4 |
| 11 | 1 | 2789996–2790348 | 5414–1694045 | 20 | 5 |
| 11 | 5 | 71246–71598 | 0–53082 | 20 | 5 |
| 11 | 10 | 562–914 | 0–912 | 13 | 5 |

**Polynomial computation.** Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). Eliminating the top \(F^*\) term from Propositions 4.6–4.7 gives
\[
H^*(x)=\sum_{F<\hat1}(-1)^{d+1}(1+x+\cdots+x^{d-1})F^*_{\hat0,F}(x),
\qquad d=r-\operatorname{rk}F.
\]
I grouped proper reference flats by their leg support and whether they contain the tip. A hyperplane has multiplier \(1\) in this sum, so replacing \(r\) Boolean hyperplanes by one \(U_{r-1,r}\) gives \(G=G_0+C\Delta_r\). In ascending powers, the exact corrections per balanced transversal were
\[
\Delta_9=(-1,-494,-11616,-34304,-7936),\qquad
\Delta_{11}=(-1,-2026,-136384,-1328336,-2265344,-353792).
\]

**Certificate beyond the sweep.** Fixing the gains on all but one leg leaves at most one balanced completion. Hence \(0\le C\le E/r\), where \(E=\sum_i\prod_{j\ne i}n_j\). I expanded both endpoint polynomials \(rG_0\) and \(rG_0+E\Delta_r\) in \(u_i=n_i-2\). They are multiaffine of total degree at most \(r-1\): a no-tip selection on support \(S\) has multiplicity \(\prod_{i\in S}n_i\), and a through-tip flat on \(S\) contributes its lower-interval polynomial once. By symmetry, only one coefficient polynomial per support size needs testing.

| Rank | Test points, from \(0\) toward \(-\infty\) | Minimum signed margins across both endpoints and all support sizes \(0,\ldots,r-1\) |
|---:|---|---|
| 9 | \(0,-1/15,-1/3,-1,-\infty\) | \(8,\ 472050,\ 43866,\ 12151,\ 4529\) |
| 11 | \(0,-1/40,-1/8,-1/2,-1,-\infty\) | \(10,\ 1264067211,\ 20229077,\ 1573021,\ 250414,\ 201939\) |

At finite point \(a/q\) in position \(i\) starting from zero, the margin is the evaluation multiplied by \((-1)^i q^{(r-1)/2}\); the last margin is the leading coefficient. All are positive. Thus the signs alternate at both endpoints for every \(u_i\ge0\), and affinity in \(C\) preserves those signs throughout the packing range. Each consecutive pair of test points isolates one negative gamma root, accounting for the full degree. Each such root \(t\) gives two distinct negative reciprocal Chow zeros since \(x+x^{-1}=t^{-1}-2<-2\).
