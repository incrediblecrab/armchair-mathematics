REPORT:

**No counterexample exists in \(B_7\) for \(J=S\setminus\{s_2,s_3\}\).** Across all 840 maximal tops and 197,498 comparable pairs, 92,309 pairs had \(q_w(x)=0\). Exactly 322 of those had positive defect somewhere in \([x,w]\). **All 322 had a positive eligible cover**, even though all 322 also had a positive ineligible neighbor. Of the 322, 108 had only one eligible positive neighbor, and 12 had no positive simple-left ascent.

The deeper-top hypothesis is therefore ruled out: the 790 tops with \(7\le 49-\ell(w)\le32\) contributed 235 pairs requiring a witness, with zero failures. This verifies the assertion for this parabolic, not in general.

**Exact test.** Degrees counted all 49 left reflections using \(m(tu)\le w\); eligibility required the actual product \(tu=m(tu)>u\). Every projected membership test was checked against a full-group Bruhat comparison on the unprojected product. Positivity above \(x\) was tested independently of adjacency: since \(I_w\) is stable under right \(W_J\) and degree is constant on each right coset, any positive \(z\in[x,w]\) yields a positive \(m(z)\in[x,w]\).

**A deeper case with a unique nonsimple witness.** In signed windows, with \(s_7\) changing the last sign, take
\[
x=(5,4,-6,-1,-2,-3,-7),\qquad w=(-4,-5,-7,-1,-2,-3,-6).
\]
Here \(\ell(x)=29\) and \(d_w(x)=\ell(w)=39\). The complete eligible upward list, checked by direct full-group comparisons, is:

| Left reflection \(t\) | \(\ell(tx)-\ell(x)\) | \(d_w(tx)\) |
|---|---:|---:|
| Flip sign of value 5 | 5 | 39 |
| Swap values 5 and 6 | 1 | 39 |
| Swap values 5 and 6 with signs reversed | 1 | 39 |
| Swap values 5 and 7 | 1 | 40 |

Thus the unique positive endpoint is \(z=(7,4,-6,-1,-2,-3,-5)\). Its reflection is not simple, but \(x\lessdot z\le w\) and \(q_w(z)=1\).
