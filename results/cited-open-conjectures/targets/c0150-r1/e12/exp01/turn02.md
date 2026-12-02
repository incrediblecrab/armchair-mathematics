REPORT:

**No counterexample: all 4,385 opposite-side attachment pairs have unequal stable principal specializations.** For every eligible core and every \(d=2,\ldots,6\), the two trees differed at \(q=3\) modulo \(998244353\). They also differed at \(q=9\) modulo the same prime. Neither evaluation had a single tie.

| Core order | Unlabeled trees | Balanced | Equal side degree multisets | Admitting a side swap | Eligible cores | Pairs tested |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | 551 | 168 | 47 | 20 | 27 | 135 |
| 14 | 3,159 | 895 | 186 | 48 | 138 | 690 |
| 16 | 19,320 | 5,097 | 827 | 115 | 712 | 3,560 |

The computation used the stable coloring sum, not a finite-color truncation. Conditional on a core vertex \(v\) having color \(i\), let \(B_v(q^i)\) be its rooted subtree’s contribution. With \(a_v=d\) on the attachment side and \(0\) elsewhere, the recurrence was
\[
B_v(z)=z\bigl((1-q)^{-1}-z\bigr)^{a_v}
\prod_{u\text{ child of }v}\bigl(L(B_u)-B_u(z)\bigr),
\qquad L(z^j)=(1-q^j)^{-1}.
\]
Each factor excludes the parent’s color; \(L(B_{\rm root})\) sums over all root colors. All denominators \(1-q^j\) for \(1\le j\le64\), the largest decorated order, were invertible at both evaluations. Thus a modular mismatch **proves inequality** of the stable specializations.

For the specified path \(1\!-\!\cdots\!-\!8\) with two extra leaves at each of \(2\) and \(3\), take \(d=2\). Attaching on the side containing \(1\) gives residue **113192911** at \(q=3\); attaching on the opposite side gives **225000612**.

The matching and single-star cancellations do not extend to equality for any tested pair. This rules out the hypothesis in the stated range; it does not settle Conjecture 2.11 in general.
