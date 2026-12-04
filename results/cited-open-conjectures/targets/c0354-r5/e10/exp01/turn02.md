REPORT:

**No counterexample: the triangle pattern has exact maximum \(5533\), which is \(187\) sets below the product benchmark \(5720\).** Of the \(2{,}699{,}004\) sorted triples \(512\ge a_1\ge a_2\ge a_3\ge261\), exactly \(555{,}166\) passed the pairwise compatibility tests. Only \((261,261,261)\) attained \(5533\); the next-best size was \(5468\).

To rebuild the maximizer, take every omitted core set \(C\subseteq[6]\) of size at most two. If \(C\) is \(\{1,2\},\{2,3\}\), or \(\{1,3\}\), use the first \(261\) tail sets in simplicial order on \(\{7,\ldots,16\}\); otherwise use the first \(250\). Each member is \(([6]\setminus C)\cup T\) for an allowed tail \(T\). Direct pair checks, including self-pairs, gave **minimum intersection \(2\)** and **maximum union \(13\)**. Relative to the product, the three exceptional fibres gain one set each, but the other nineteen lose ten each.

An independent upper bound explains why larger exceptional fibres cannot recover the loss. Every ordinary core omission is disjoint from some triangle edge, and exactly eleven are disjoint from the edge with largest fibre size \(a\). Since \(H_3(261)=250\), the total is at most \(3a+11H_3(a)+8\cdot250\). The exact neighborhood table gives maximum \(5533\) for this bound over \(261\le a\le512\), with equality only at \(a=261\). This rules out the proposed pattern, not the unrestricted conjecture.
