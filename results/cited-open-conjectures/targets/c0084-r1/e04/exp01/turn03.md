REPORT:

**No counterexample was found.** I tested every top \(w=uw_0\) in \(B_8\) and \(D_8\) with \(\ell(u)\le 4\), then extended the exhaustive scan through \(\ell(u)=6\). Among **222,020** zero-defect starts with positive defect somewhere above, every one had a positive upward reflection neighbor retaining the full filter \(R=D_R(w)\). This supports the assertion for these tops, not in general.

| Type | \(\ell(u)\) | Tops | Comparable maximal pairs | Zero-defect starts | Zero with positivity above | Of those, no positive simple-left neighbor |
|---|---:|---:|---:|---:|---:|---:|
| \(B_8\) | 0–4 | 449 | 20,344,409 | 219,486 | 24,293 | 13,552 |
| \(D_8\) | 0–4 | 449 | 10,821,235 | 174,738 | 3,945 | 2,092 |
| \(B_8\) | 5–6 | 2,014 | 197,248,168 | 2,299,488 | 175,923 | 98,331 |
| \(D_8\) | 5–6 | 2,014 | 101,393,545 | 1,832,892 | 17,859 | 9,079 |

Degrees counted **all** left reflections landing in \(I_w\): 64 possible reflections in \(B_8\), 56 in \(D_8\). Maximality was imposed only when testing detectors: \(tx\) itself had to be maximal, not merely have a positive maximal lift. By the full-descent lifting argument, a failure for any eligible \(J\subseteq R\) at one of these tops would have produced a failure in this scan.

**The simple-left criterion fails.** Of the 123,054 eligible starts without a positive simple-left neighbor, **87,358 had exactly one maximal detector**, necessarily nonsimple. An independently checked example works in both types. In signed-window notation, take
\[
w=(-1,-2,-4,-3,-5,-6,-7,-8),\qquad
x=(-3,2,1,-4,-5,-6,-7,-8),\qquad R=S\setminus\{s_3\}.
\]
Here \(d_w(x)=\ell(w)=63\) in \(B_8\) and \(55\) in \(D_8\). In each type \(x\) has **20** positive upward neighbors before filtering. The complete upward \(R\)-maximal neighbor list, checked by reduced-word Bruhat comparisons in the full group, is:

| Left reflection | \(y=tx\) | \(d_w(y)\) in \(B_8\) | \(d_w(y)\) in \(D_8\) |
|---|---|---:|---:|
| Swap values \(2,3\) and their negatives | \((-2,3,1,-4,-5,-6,-7,-8)\) | 63 | 55 |
| Swap values \(2,4\) and their negatives | \((-3,4,1,-2,-5,-6,-7,-8)\) | 64 | 56 |

Thus the filter removes 19 of 20 positive neighbors. The sole survivor is a Bruhat cover labeled by a **nonsimple** reflection: it rules out a simple-left explanation, but it satisfies the paper’s assertion.
