REPORT:
**The \((4,20)\) hypothesis is ruled out.** Each block has 913 labelled interiors satisfying the degree constraints. All \(913^2=833{,}569\) block pairs have strong vertex connectivity exactly 2. None is strongly 4-connected, so the requested maximum number of jointly critical internal arcs is undefined.

One certificate works for every pair. Let \(U=\{A.x_0,\ldots,A.x_4\}\). Its exact out-neighborhood is \(\{A.y_0,A.y_1\}\): the only arcs leaving \(U\) are \(A.x_0\to A.y_0\) and \(A.x_1\to A.y_1\). Deleting those two heads leaves \(A.x_0\) and \(B.x_0\) alive but destroys every directed path from the former to the latter.

The exact reachability test gave the same result for every pair across all 1,351 deletion sets. The numbers yielding a non-strong digraph were **0/1, 0/20, 8/190, and 136/1,140** for deletion sizes \(0,1,2,3\), respectively. The eight failing pairs are obtained by choosing one endpoint from each of the two \(X\to Y\) arcs in either block. The 136 failing triples are exactly their three-vertex supersets. This family therefore supplies no counterexample to the \(k\ge3\) analogue.
