REPORT:
No counterexample exists in the proposed high-radicand region for \(s\in\{7,9\}\) and \(2\le q\le4096\). In fact, **no candidate attained full \(q^s\) divisibility**, even before eligibility checks. The largest eligible \(R=M^2/P^3\) is therefore undefined, not zero.

For each degree, the search examined 5,100,019 unit residues, both defect signs with \(|d|<2q\), and every lift \(p=r+uq\) with \(1\le u<q\), including all branches when \(\gcd(s,q)>1\). Exact counts of \((q,p,d)\) satisfying \(q^e\mid p^s-d\) were:

| \(s\) | \(e=2\) | \(e=3\) | \(e=4\) | \(e=5\) | \(6\le e\le s\) |
|---:|---:|---:|---:|---:|---:|
| 7 | 20,382,564 | 9,835 | 14 | 0 | 0 |
| 9 | 20,375,835 | 9,909 | 20 | 2 | 0 |

The exclusion is exhaustive in the stated region: a win in either degree requires \(q<p<q^2\) and \(|d|^3p^3k<q^{2s-3}\). When \(8p^3k\ge q^{2s-6}\), the latter forces \(|d|^3<8q^3\), exactly the defect range searched. This rules out the hypothesis through \(q=4096\), but does not settle the unrestricted conjecture.
