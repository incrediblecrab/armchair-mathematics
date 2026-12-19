REPORT: No counterexample exists at slack \(8\). For every positive \(p,q\), with \(n=p+q+8\), the unrestricted maximum cardinality is exactly the best product cardinality
\[
2^n w(n,p,q)=\max_{0\le i\le4}L(p+2i,i)L(q+8-2i,4-i).
\]
This rules out the proposed split-transition hypothesis at slack \(8\); it does not settle the general conjecture.

The exact self-pair test gave **699 types**. For each of the five anchors, its entire compatible neighborhood lies in the corresponding product. Deleting the anchors left 694 types; merging types with identical conflict neighborhoods gave 521 weighted vertices. For \(1\le p\le q\le8192\), monotone rectangle pruning certified all but 36 of the 33,558,528 parameter pairs: 3 rectangles by total weight and 152 by conflict-clique covers. Integer-weighted conflict-clique covers certified 35 more pairs. The LP only suggested multipliers; the upper bounds were checked with integer arithmetic.

Neither transition produced a win. On \(2q=3p\), the certified residual upper bound versus the best product was \(648\) versus \(650\) at \((2,3)\), and \(2013\) versus \(2093\) at \((4,6)\). On \(q=4p\), it was \(793\) versus \(794\) at \((1,4)\), \(2447\) versus \(2517\) at \((2,8)\), and \(5701\) versus \(6196\) at \((3,12)\). These are upper bounds, not claimed residual optima.

The sole remaining pair, \((1,1)\), has **exact residual optimum 256**. The upward and downward closures of any valid family each contain at most one set from each complementary pair, hence each has at most 512 members. By Harris–Kleitman for oppositely monotone families, their intersection has at most \(512^2/2^{10}=256\) members. All 256 residual types \((0,W,0)\) together attain this: they give exactly the sets containing coordinate 1 and omitting coordinate 10.

Finally, for \(p\le q\) the residual total is at most \(256L(2q,3)\). The forward differences of \(L(q+8,4)-256L(2q,3)\) at \(q=8193\), through degree four, are \((711328994560,23183652226,16850990,6154,1)\). Their positivity certifies strict domination by split \(0\) for every \(q\ge8193\). Complementation covers \(p>q\).
