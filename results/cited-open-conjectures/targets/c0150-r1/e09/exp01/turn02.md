REPORT:
**All 732 nonisomorphic lift pairs have different stable principal specializations.** In every pair, the first unequal contribution occurs with exactly one omitted gadget edge. Independently, the **full** specialization separates every pair at both \(q=3\) and \(q=243\) modulo \(998244353\). This rules out the proposed family as a source of counterexamples, not Conjecture 2.11 in general.

Up to reversing \(\beta\), there were 160 inputs in the requested order range. Enumerating all 103,936 backbone cut masks per side across those inputs confirmed identical block-sum multisets, so the zero-omission layers agree exactly. Of the 160 inputs, 61 had palindromic \(\beta\) and gave identical constructions. The other 99 yielded 732 distinct unordered tree pairs after identifying the two rooted gadget choices at size 2.

For the full specialization, the products of squared pairwise differences were **650696228** at \(q=3\) and **308135643** at \(q=243\), modulo \(998244353\). Every component denominator \(1-q^j\), \(1\le j\le54\), was invertible at both points. Either nonzero product alone certifies all 732 inequalities.

For the order-24 all-star seed, the zero-omission residues at \(q=3\) were both \(709415389\); the one-omission residues were \(435990733\) versus \(489073410\). There is also a direct integer witness for the full series: the first unequal coefficient is \([q^7]S_T\), **1** for \((3,5,3,8,5)\) and **2** for \((5,3,5,8,3)\).
