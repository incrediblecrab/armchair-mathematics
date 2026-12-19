REPORT:

**No counterexample on the second weight layer for \(m=2,4,8\).** All 2,392 nonzero \(c\)-slices had interval support and were unimodal. All 8,697 log-concavity inequalities with positive neighbors were strict, including those from slices where the two deficit patterns contributed nonproportional sequences.

| \(m\) | Nonzero slices | Both tables contribute | Nonproportional | Positive-neighbor tests | Minimum \(R\) | Minimum \(R\), nonproportional |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 152 | 34 | 22 | 99 | \(9/2\) | \(675/128\) |
| 4 | 492 | 116 | 92 | 903 | \(75/32\) | \(7225/2928\) |
| 8 | 1,748 | 424 | 376 | 7,695 | \(405/256\) | \(700569/436160\) |

In the ordered seed \((02,24,04,46,06,68)\), I expanded \(p_{17}^m p_{35}^{2m}p_{37}^{m+1}\) by Ptolemy, keeping one deficit-two choice separate from two deficit-one choices until adding their coefficients. After restoring the Laurent denominator, the tested layer is exactly \(\alpha_a+2\alpha_b+\alpha_f=-m-3\). This equation does not involve \(\alpha_c\), so each tested slice is a **full-product slice**, not a truncation in \(c\).

The closest nonproportional case was \(m=8\), at fixed \((\alpha_a,\alpha_b,\alpha_d,\alpha_e,\alpha_f)=(-7,6,-15,14,-16)\). At \(q=-24,-23,-22\), the two tables gave
\[
(38869459200,46378332000,34419756800)
+(29446560000,35777570400,27090835200)
=(68316019200,82155902400,61510592000).
\]
The summed triple gives \(R=700569/436160>1\). The minimum ratios decreased with \(m\), but the two tables shared a mode in 570 of 574 mixed slices; in the other four, all at \(m=8\), their nearest modes were adjacent. The collision is genuine but looks unpromising as a route to a counterexample. These tests do not settle the conjecture.
