REPORT:

No counterexample was found. For every positive dimension split \(a=\dim A,\ b=\dim B\) of ranks \(7\)–\(9\), every deletion of zero, one, or two columns had **\(r-1\) distinct, strictly negative zeros**. The search covered 61,741 labelled choices, including opposite-side pairs, represented by 186 distinct polynomials.

| Rank | Deletion representatives | Distinct negative zeros each | Common sign separators for \(H^*(-s)\), in increasing \(s\) |
|---:|---:|---:|---|
| 7 | 47 | 6 | \(1/8,\ 1/2,\ 1,\ 2,\ 6\) |
| 8 | 62 | 7 | \(1/8,\ 1/4,\ 1/2,\ 2,\ 3,\ 8\) |
| 9 | 77 | 8 | \(1/16,\ 1/4,\ 1/2,\ 1,\ 2,\ 4,\ 12\) |

I computed the top column from \(BH^*=D\), with \(B_{st}=(-1)^d\sum_{j=0}^d x^j\) and \(D_{st}=(-x)^d\) at rank distance \(d\). Restricted flats were counted once by retaining the unique lift spanned by the surviving columns. Exact Sturm counts gave the table. The separators are a second certificate: starting positive at \(s=0\), every polynomial alternates sign at the listed rational points and changes sign once more before \(+\infty\). This accounts for its full degree.

For the requested starting split \((2,3)\), the undeleted polynomial has ascending coefficients
\[
(3276,\ 121105,\ 752016,\ 1331293,\ 752016,\ 121105,\ 3276).
\]
All **12,951** labelled deletions of up to four columns from that matroid also had six simple negative zeros.

**Deletions moved away from collision.** For each of the 15 splits, the undeleted configuration had a strictly smaller minimum ratio of consecutive ordered root magnitudes than every one- or two-column deletion. The closest case overall was the undeleted \((6,1)\) split; rational root isolation placed its minimum ratio strictly between \(1.825616\) and \(1.825617\). At \((6,1)\) and \((5,2)\), I also exhausted every deletion subset of the twelve projective columns in \(T+\langle e_{A,1},e_{A,2}\rangle\) together with all graphic columns: \(2^{15}\) and \(2^{19}\) labelled patterns, respectively. All retained only simple negative zeros, including when rank dropped.

The asymmetric-deletion hypothesis looks unpromising in this range. These results support Conjecture 7.3 for the tested restrictions, not for arbitrary matroids.
