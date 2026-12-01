REPORT:

No counterexample: **all 20,395 parameter choices have \(r-1\) distinct negative dual Chow zeros**. The mixed finite difference of \(G(0)\) was exactly \(+1\) in all three two-sided families. The interaction is real, but it does not destroy real-rootedness anywhere in the tested rectangles. This excludes the proposed families, not a counterexample to Conjecture 7.3 elsewhere.

**Exact sign certificate.** Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\) and \(d=\deg G\). For the \(j\)-th listed separator \(u_j/v_j\), in lowest terms with \(v_j>0\), the signed value is \((-1)^{d-j}v_j^dG(u_j/v_j)\), indexing from \(j=1\). The last three columns give exact minima over the parameter corners; the separator column minimum also ranges over all listed separators.

| Ordered factors | Omission ranges | Common separators, in order | Min. leading coefficient | Min. signed separator value | Min. \(G(0)\) |
|---|---|---|---:|---:|---:|
| \((4,11)/(5,11)\) | \(0{:}30,\ 0{:}42\) | \(-4,-1/3,-1/15\) | 105,727,467 | 99,781,065 | 62,055 |
| \((5,11)/(6,13)\) | \(0{:}42,\ 0{:}132\) | \(-6,-1/2,-1/8,-1/42\) | 37,248,535,217 | 94,976,322,931 | 537,383 |
| \((5,13)/(6,13)\) | \(0{:}99,\ 0{:}132\) | \(-7,-1/2,-1/8,-1/41\) | 69,777,633,196 | 185,554,433,199 | 1,098,592 |
| \((6,11)/\mathrm{PG}(2,2)\) | \(0{:}42\) | \(-4,-1/3,-1/16\) | 33,845,031 | 85,966,125 | 16,075 |

I counted flags of free-product flats and computed \(G\) by Theorem 4.9. For each zero- or one-omission input used to obtain the finite differences, I independently checked the resulting \(H^*\) against the defining kernel inversion at \(x=0,\ldots,r-1\), enough to determine the polynomial exactly.

The corner test covers every omission count: a projected flag can meet changed sets from at most one exception per side. Those sets are the exceptional \(r_i\)-set and its \((r_i-1)\)-subsets, whereas distinct exceptions intersect in at most \(r_i-2\) elements. Relabeling makes each single-exception contribution identical on its side, and likewise for each left-right pair. Thus \(G\) is affine in each count separately, so every signed value in the table stays positive throughout its rectangle. The signs alternate from \(-\infty\) through the separators to \(0\), forcing \(d\) distinct negative roots of \(G\). Each lifts to two distinct negative reciprocal roots of \(H^*\); here \(2d=r-1\) in every family.
