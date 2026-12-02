REPORT:

**No counterexample occurs in this family at ambient dimensions \(r=9,11,13\).** At each dimension, the 65,536 ordered mask pairs form 1,056 simultaneous \(\mathrm{GL}(3,2)\)-orbits and give 1,042 distinct gamma polynomials. All 3,168 orbit-dimension cases passed the exact Sturm screen.

The computation used the actual column rank \(p\). Grouped flat inversion counted each column-spanned \(i\)-space through the \(2^{p-i}-1\) hyperplanes containing it in the column span, then applied Propositions 4.6–4.7 to recover \(H^*\). In every case the gamma polynomial \(G\) had degree **and squarefree degree** \(d=\lfloor(p-1)/2\rfloor\), with Sturm variations \((d,0,0)\) at \((-\infty,0,+\infty)\). Thus every gamma root was strictly negative. Under \(H^*(x)=(1+x)^{p-1}G(x/(1+x)^2)\), each lifts to two distinct negative reciprocal roots, with one additional root at \(-1\) when \(p\) is even. Hence **every tested \(H^*\) had \(p-1\) distinct negative roots**.

At each dimension, 63,936 ordered pairs had full rank. Among those pairs the number of gamma roots below \(-13/128\) varied as follows; no root equaled the cut.

| Ambient rank | 2 below | 3 below | 4 below | 5 below |
|---:|---:|---:|---:|---:|
| 9 | 184 | 61,147 | 2,605 | 0 |
| 11 | 0 | 184 | 63,752 | 0 |
| 13 | 0 | 0 | 835 | 63,101 |

For an explicit overlap-and-hole case, take \(r=9\), let \(\pi(k)\) be the low three bits of \(k\), and use \(B=\{1,2,4\}\), \(C=\{1,2,3\}\) in binary coordinates on \(Q\). Its exact gamma coefficients, in ascending order, are
\[
(619982856,\;17418886880,\;78157586183,\;69470442176,\;6186147744).
\]
Its Sturm variations are \((4,0,0)\), with three roots below the cut. Independent masks change which side of the cut roots occupy, but the proposed root collision does not occur at any of the three tested dimensions.
