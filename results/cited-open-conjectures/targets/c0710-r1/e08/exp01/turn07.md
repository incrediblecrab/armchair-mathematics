REPORT:

**The hypothesis holds: \(\max_{a,\,5\nmid q}Q(57;q,a)=12\).** Thus any counterexample at \(N=57\) must have \(5\mid q\). The bound is attained by \(1+24i\), at indices \(0,1,2,5,7,12,15,22,26,35,40,51\). This settles the tested branch, not the unrestricted conjecture.

For \(5\nmid q\), each nonzero square class modulo 5 contributes at most \(Q(12)=5\) hits. The remaining hits must be divisible by 25, so 13 hits force all three indices \(t,t+25,t+50\), with \(0\le t\le6\). Dividing those terms by 25 gives three squares with step \(q\); modulo 5 they must be \(4,0,1\) or the reverse. Hence exactly five hits are required in each index class \(t-1,t+1\bmod5\).

Exact survivor counts below are **per individual \(t\)**, not sums over the grouped columns:

| Sieve stage | \(t=0,6\) | \(t=1,2,4,5\) | \(t=3\) | Total |
|---|---:|---:|---:|---:|
| Raw joined 13-masks | 365,904 | 365,904 | 213,444 | 2,408,868 |
| Short windows within each compressed block | 200,736 | 200,736 | 107,584 | 1,312,000 |
| Short windows on joined mask | 37,165 | 56,221 | 19,364 | 318,578 |
| Affine sextet and five-block exclusions | 37,165 | 56,221 | 19,364 | 318,578 |
| Equal-index-sum exclusions | 26,787 | 32,948 | 7,624 | 192,990 |
| Rank-zero quartets within stride-5 blocks | 4,358 | 5,267 | 840 | 30,624 |
| Remaining quartets, testing slopes on the common progression | 0 | 0 | 0 | **0** |

The last stage tested all 22 positive finite-slope placements it encountered; none gave more than **8** squares in the original 57 terms.

An independent computation eliminated **all 2,408,868 raw masks** without the short-window or equal-sum sieves. It certified 213 coprime symmetric quartet shapes \(\{0,u,v,u+v\}\), \(0<u<v,\ u+v\le56\), by exact 2-isogeny descent and torsion bounds from good reduction. For each certified shape, the curve
\[
y^2=x\bigl(x-(v^2-u^2)\bigr)(x-v^2)
\]
has rank zero and largest rational abscissa \(v(v+u)\). But a quartet at stride \(h\) starting at a positive square \(s\), oriented with \(q>0\), would give the strictly larger rational abscissa \(x=v(v+u)(1+uhq/s)\). Just 34 of the certified shapes cover every raw mask. A window containing zero cannot evade the test: its positive-square offsets from zero are \(d k^2\), with \(d\) the squarefree part of \(|q|\), so it has at most \(1+\lfloor\sqrt{56}\rfloor=8\) squares including zero. No step-size cutoff is involved.
