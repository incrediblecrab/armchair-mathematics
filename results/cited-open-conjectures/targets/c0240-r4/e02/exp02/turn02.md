REPORT:
No counterexample exists for either quadratic-residue complement, even without multiplier symmetry. The exact maximum densities are \(512/2^{19}=1/1024\) and \(2048/2^{23}=1/4096\), both equal to \(2^{-|B|}\). Every maximizing family consists of all sets containing one fixed translate of \(B\).

For each hole \(X=S^c\), I computed \(W(X)=\{t:X\subseteq D+t\}\). Two holes are compatible exactly when their witness sets intersect. The exact orbit search on holes with at least two witnesses gave:

| \(p\) | Multiplier | Eligible holes | Internally compatible orbits / total | Maximum clique weight |
|---:|---:|---:|---:|---:|
| 19 | 4 | 932 | 19 / 106 | 127 |
| 23 | 2 | 3,313 | 38 / 303 | 353 |

The **unrestricted certificate** splits on the smallest witness count. If some \(W(X)=\{a\}\), every hole must lie in \(D+a\). This gives at most \(2^{|D|}\) holes, attained by taking all subsets of \(D+a\), with shift \(a\) witnessing every pair. If the minimum is two, I counted all eligible \(Y\) with \(W(Y)\cap W(X)\ne\varnothing\) and maximized over two-witness anchors \(X\): the resulting upper bounds were **238** and **674**, respectively. If the minimum is at least three, only **248** and **783** holes, respectively, have that many witnesses in total.

Thus neither strict target, 513 or 2,049, is reachable. This rules out the proposed hypothesis, not a counterexample for another \(B\).
