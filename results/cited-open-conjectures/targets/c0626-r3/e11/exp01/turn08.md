REPORT:

**The ten-cell hypothesis is ruled out.** In \(C_9^5\), eight copies of each of ten arbitrary labels, followed by any five further terms, always contain a 45-term zero sum. The labels need not even have the additive row-plus-column form. Thus this entire family has indexed count \(F(45,0)\ge 1\); it gives no counterexample to the conjecture.

The decisive result was a dichotomy: **if the 80-term core misses zero at length 45, then its 40-term sums cover every element of \(C_9^5\).** In particular, 40 core terms can cancel the sum of all five further terms.

Here is how the exact computation established that dichotomy. Write \(R=\mathbb Z/9\) and define
\[
\Phi:R^{10}\longrightarrow R\oplus C_9^5,\qquad
x\longmapsto\left(\sum_i x_i,\sum_i x_i g_i\right).
\]
Each coordinate has a unique representative in \(0,\ldots,8\), so its integer value is a legal usage count. By Smith normal form, \(\ker\Phi\) contains a free rank-four direct summand \(K\). Put \(W=K\bmod 3\). If a word of \(W\) has ternary digits summing to 15, three times that word gives a 45-term core zero sum. Enumerating systematic generators \([I_4\mid A]\) in the sum-zero hyperplane, sorting the six nonbasis columns and rejecting such words, left **45,858 presentations**.

- **Length 40:** For each ternary coset \(C\) of \(W\), compute its set of integer digit sums. Call \(h\) full if every coset with coordinate sum \(h\bmod 3\) realizes digit sum \(h\). In **all 45,858 presentations**, every low-digit coset of sum \(40\bmod 3\) realized some \(j\) for which \((40-j)/3\) was full. After choosing those low digits, adding \(3K\) lets the high digits run through a whole coset of \(W\). Hence every coset of \(K\) with length tag \(40\bmod 9\) realizes exact length 40.
- **Surjectivity:** Testing opposite low words \(u,-u\) for simultaneous avoidance of length 45 left only **38 presentations**. If \(\Phi\) were not onto, \(\ker\Phi/K\) would contain an order-three element, represented in systematic coordinates by \((0,3v)\) with \(v\ne0\). Across the 38 presentations, **759 presentation–line pairs** passed the torsion-only test. **Zero** survived the requirement that a lift at each opposite pair avoid length 45 simultaneously at shifts \(0,+3v,-3v\). Thus a core missing 45 forces \(\Phi\) onto.

Surjectivity makes every desired group sum available at tag \(40\bmod9\); the first check upgrades that tag to **exactly 40 terms**. This excludes the proposed family, not a counterexample elsewhere or a failure at another multiplier.
