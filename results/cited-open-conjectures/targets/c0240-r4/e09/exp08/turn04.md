REPORT:

**The proposed \(n=21,\ |B|=9\) hypothesis is ruled out.** For \(B=\{2,4,6,9,11,12,16,18,19\}\subset\mathbb Z/21\), the exact maximum is **4,096 words**, of density \(1/512=2^{-9}\). Only the 21 principal translate-intersecting families attain it. This settles the specified \(B\), not the general conjecture.

**Exact upper-bound certificate.** For a hole \(X=G\setminus S\), compute \(W(X)=\{t:X\cap(B+t)=\varnothing\}\). Two holes are compatible exactly when their witness sets meet. Enumerating all \(2^{21}\) holes gives 62,322 with nonempty \(W\). In any nonempty family, choose an anchor \(X\) minimizing \(m=|W(X)|\). Every family hole \(Y\) must satisfy both \(|W(Y)|\ge m\) and \(W(Y)\cap W(X)\ne\varnothing\). Counting such **distinct holes**, then maximizing over anchors with exactly \(m\) witnesses, gives:

| \(m\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 9 | 10 | 12 | 21 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum eligible holes | 4096 | 3720 | 2224 | 937 | 455 | 286 | 107 | 50 | 43 | 22 | 1 |

Thus equality requires \(m=1\). The anchor’s sole witness \(t\) then forces **every** member to contain \(B+t\). Conversely, all supersets of \(B\) give exactly \(2^{12}=4096\) members. Their only minimal member is \(B\), and shift \(0\) certifies its self-intersection.

The packet experiments agree with the bound: adding one disjoint eight-word packet and retaining every compatible principal word gave at most **1,544** words for a cube and **23** for a ball. Allowing arbitrary individual words from two principal families gave exactly **4,096** for each of the 20 nonzero relative shifts. More generally, compression toward 1 takes any translate-agreeing packing to a translate-intersecting family of the same size, so puncturing or mixing templates cannot reach 4,097.
