REPORT:

No counterexample. At \(N=100\), the exact maximum is **16** over all primitive progressions with \(|q|=8m\), where \(m\) is odd and has at most eight distinct prime factors. There is no height cutoff. The benchmark \((q,a)=(24,1)\) attains 16 at indices \(0,1,2,5,7,12,15,22,26,35,40,51,57,70,77,92\).

The exclusion is exhaustive for 17 hits: partition the odd prime powers into two blocks of at most four each. Each block admits at most 16 root residue classes, so 17 positive roots force a repeated pair in **each** block. Labeling the earlier-starting pair first gives \(0\le f\le99-e\), including equal starts. The scan tested 34,962,625 polynomials and retained 1,379,427 rational solutions satisfying root positivity, including 29,463 from linear cases. After deduplication within each \(s\), it checked 23,317,338 window placements by exact square tests; neither pair was required to start the window.

Among reconstructed windows, the largest counts were **16, 9, 5, 4** in the respective \(|q|\) bands below \(10^3\), from \(10^3\) to below \(10^6\), from \(10^6\) to below \(10^9\), and at least \(10^9\). The largest reconstructed \(|q|\) was \(617{,}996{,}455{,}560\). This family is ruled out as a source of a counterexample at \(N=100\); the unrestricted conjecture remains open.
