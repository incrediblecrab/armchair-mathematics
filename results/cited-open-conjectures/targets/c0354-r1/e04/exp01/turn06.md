REPORT:
**The 17,299 target is impossible.** At \((n,p,q)=(17,2,2)\), the unrestricted maximum is \(2^{17}w(17,2,2)=17,298\), exactly the best product size. The SAT run timed out; the exclusion comes from a separately checked counting certificate.

The certificate uses only the paper’s definitions and cardinality-preserving left shifts. Of the \(131,072\) subsets, **87,516** cannot belong to a shifted feasible family: for each such \(A\), the checker constructed a left shift \(C\) of \(A\) with \(|A\cap C|\le1\) (48,620 cases) or \(|A\cup C|\ge16\) (38,896 cases). It partitioned the remaining **43,556** subsets into **17,298 groups**. For every one of the 38,539 within-group pairs \(A,B\), the checker constructed a left shift \(C\) of \(B\) violating one of the same two inequalities with \(A\). Thus a shifted feasible family takes **at most one set per group**. The numbers of groups of sizes 1 through 6 were respectively \(959,8594,5751,1822,164,8\).

**An attaining family** consists of all \(A\) with \(|A\cap[8]|\ge5\) and \(|A\cap\{10,\ldots,17\}|\le3\), leaving coordinate 9 free. It takes exactly one set from every group. Its size is \(2(56+28+8+1)^2=17,298\); its exact minimum pair intersection is **2** and maximum pair union is **15**.

**To reproduce the packing**, write \(s_k(A)=|A\cap[k]|\). Mark \(A,B\) incompatible when
\[
\max_{2\le k\le15}\bigl(s_k(A)+s_k(B)-k\bigr)
<\max\{2,\ |A|+|B|-15\}.
\]
Discard self-incompatible masks. Order the rest by attaining-family members first, then increasing number of incompatible remaining masks (computed before grouping), then increasing profile ID, then increasing mask. With bit 0 denoting point 1, the profile ID is \(9((A\mathbin{\gg}2)\mathbin{\&}8191)+3s_2(A)+|A\cap\{16,17\}|\). Form each group by scanning unused masks in order and taking each mask incompatible with everything already in that group. The SHA-256 of the group sizes followed by the grouped masks, all little-endian `uint32`, is `2cb1b00e7ca8cd5dd9d7983b65cfe00bcce84decebb8dd716c5d6b4c542dd07f`.

This rules out a counterexample at \((17,2,2)\), not at all parameters.
