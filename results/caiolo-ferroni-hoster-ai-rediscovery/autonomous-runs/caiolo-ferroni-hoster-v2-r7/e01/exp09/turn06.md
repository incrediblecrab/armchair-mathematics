REPORT:

**No counterexample.** The five-exceptional-pair expansions have only strictly negative dual Chow zeros for \((r,c)=(7,4)\) and for every \((r,c)=(2k,k)\) with \(3\le k\le32\). This covers **all four block sizes independently**, \(n_i\ge c\), with no upper bound.

Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). The two starting ranks gave these exact certificates:

| \((r,c)\) | \(G(t)\) when all \(n_i=c\) | Certificate for every \(n_i\ge c\) |
|---|---|---|
| \((6,3)\) | \(457+15581t+30162t^2\) | Writing \(G=A+Bt+Ct^2\), we have \(A,B,C>0\) and \((B^2-4AC)/A^2\ge16993/49\). |
| \((7,4)\) | \(4970+356292t+1627364t^2+472582t^3\) | \(G(-1/32)/G(0)\le-18301/32768\) and \(G(-1/4)/G(0)\ge11/64\). The constant and leading coefficients are positive, so these signs separate three negative roots. |

For the all-sizes test, I computed \(G\) from flat counts using the paper’s incidence recurrences (Propositions 4.6–4.7) and expanded it as \(\sum_e P_e(t)\prod_i\binom{n_i-c}{e_i}\). This expansion is finite: along a flag, each block’s binomial transition factors have degree at most its last partial size, at most \(c-1\). The binomial weights are nonnegative. At every tested rank, the \(P_e\) shared rational root separators: their signs agreed weakly at each separator, and the \(e=0\) term had the required strict sign. Even at rank 64, all 8,245 distinct nonzero coefficient polynomials up to positive scaling passed the same 30 separators, certifying 31 distinct negative roots of \(G\). Each such root gives two negative roots of \(H^*\); in even rank the remaining root is \(-1\).

The hypothesis looks unpromising as a counterexample source: varying block sizes cannot break real-rootedness at any tested rank. The computation does not settle \(k>32\) or Conjecture 7.3 for other matroids.
