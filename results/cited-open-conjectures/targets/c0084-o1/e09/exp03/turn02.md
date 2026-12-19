REPORT:

No counterexample occurred for \(n=3,5,8\). The cut satisfied a stronger property in the tested layers: **all 2,859 zero-defect starts had zero defect everywhere above them in \(I_w\)**. Positive defect did occur, at 882 other starts.

| \(n\) | \(\ell(H)\) | \(\ell(w)\) | Starts at coranks 0–7 in \(I_w\) | Zero defect | Positive defect | Zero with a positive point above |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 31 | 29 | 946 | 720 | 226 | 0 |
| 5 | 47 | 45 | 1,353 | 1,029 | 324 | 0 |
| 8 | 71 | 69 | 1,442 | 1,110 | 332 | 0 |

I generated coranks 0–9 below \(H=w_0t_{(n,n-1,1)}\) by covers, then restricted by cover reachability from \(w=s_1Hs_3\). All single-letter deletions, including noncovers, contributed to the upward stars; an independent affine-root reflection test agreed at every vertex. Defects were computed as \(q_w(x)=|U_w(x)|-(\ell(w)-\ell(x))\), and positive points above \(x\) were tracked by cover reachability.

**The proposed detector-loss mechanism did not occur.** At every tested \(x\) with \(q_w(x)=0\), there was no old positive upward neighbor in \(I_H\) to remove, regularize, or retain. Nor did any formerly regular upward neighbor become positive in \(I_w\). This rules out the hypothesis for these three tops through corank seven, not for deeper starts or the general lookup statement.
