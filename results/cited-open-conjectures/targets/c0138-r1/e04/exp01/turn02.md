REPORT:

No counterexample exists for \(k\ge5001\) in the requested ranges: \(2\le q\le100000\) for \(s=4\), and \(2\le q\le3000\) for \(s=5\). No reconstructed numerator even gave an integer \(k=(p^s-d)/q^s\ge5001\), before testing the gain or convergence.

| \(s\) | First \(q\) allowing a defect | Largest \(\lvert d\rvert\) allowed | Signed \((q,d)\) pairs | Unit roots mod \(q^2\) | Roots with \(q^s\mid p^s-d\) | Integer \(k\ge5001\) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1,725 | 14 | 1,696,456 | 4,372,554 | 98,276 | 0 |
| 5 | 31 | 460 | 1,181,938 | 732,226 | 5,029 | 0 |

The search used the strict integer cutoff \(\lvert d\rvert^{3s}5000^3 5001^s<q^{s(2s-6)}\), lifted all unit roots including singular lifts, and combined them by CRT. Since every witness requires \(0<p<q^2\), each root supplied at most one possible numerator. In degree four, every divisible case was the trivial \(p=d=1,\ k=0\). This exhausts the hypothesis in both ranges but does not settle the conjecture outside them.
