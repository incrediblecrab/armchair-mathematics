REPORT:
**No counterexample.** The proposed transfer fails in \(B_n\) before reaching \(D_n\): in ranks \(6,7,8\), not one flat start had a positive eligible single-sign-flip neighbor. Every critical pair in both types had exactly one positive eligible neighbor, and it was a Bruhat cover.

Here a pair \(x\le w\) is **critical** if \(d_w(x)=\ell(w)\) but \(d_w(z)>\ell(w)\) for some \(x\le z\le w\). The counts are exhaustive for \(J=S\setminus\{s_3\}\).

| \(n\) | Triples | \(B_n\) comparable pairs | \(B_n\) critical | \(D_n\) comparable pairs | \(D_n\) critical |
|---:|---:|---:|---:|---:|---:|
| 6 | 160 | 9,144 | 26 | 8,838 | 12 |
| 7 | 280 | 26,579 | 48 | 25,968 | 26 |
| 8 | 448 | 65,464 | 80 | 64,359 | 48 |

Bruhat order was computed separately in each type by the subword criterion. Degrees counted all \(n^2\) or \(n(n-1)\) left reflections, using the reflected element’s coset for ideal membership but requiring **\(tx\) itself** to be maximal for eligibility. Searching maximal representatives for witnesses loses none: raising a witness to its coset maximum keeps it in \([x,w]\) and preserves its degree.

For an explicit \(D_6\) case, in signed one-line notation take \(x=(4,3,1,-2,-5,6)\) and \(w=(-3,-5,1,-2,-4,6)\). Here \(\ell(x)=11\) and \(d_w(x)=\ell(w)=19\). The **only** eligible upward endpoint is \(z=(5,3,1,-2,-4,6)\), obtained by the ordinary left swap of \(4\) and \(5\); it has length \(12\) and degree \(20\).

Thus none of the 154 critical \(B_n\) pairs supplies the detector the transfer needs, and all 86 critical \(D_n\) pairs are detected directly. This rules out the hypothesis in the requested ranks, not a counterexample elsewhere.
