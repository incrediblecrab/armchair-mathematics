REPORT:
The specified fixed-point construction succeeds: **\(g(D(146,361))=g(D(145,361))=150\)**. This certifies the conjecture at both indices, not a counterexample.

For a reproducible certificate, encode \(a+br\) as \(a+19b\), with \(0\le a,b<19\) and \(r^2=5r-1\). With \(s=1/r\) encoded as 347, the 25 successive \(x_i\) were
```text
252 345 177 200 308 181 208 26 269 65 272 5 107 314 110 353 137 20 174 173 142 73 94 4 285
```
The next value was \(252=x_1\); no iterate was \(0,-1\), or \(\infty\). The exact transfer traces were \(X^{25}\) for the seed and \(X^{75}\) for the concatenated triples \(t=(-1-x_i,x_i,1)_{i=1}^{25}\).

To rebuild the circuit, set \(w_1=1\) and \(w_{j+1}=(t_jw_j)^{-1}\) for \(1\le j<75\). The wrap factor \(h=t_{75}w_{75}=1+14r\) has encoding 267. Use \(w_1,\ldots,w_{75}\) as the first 75 increments, then append \(w_j/h\) for odd \(j\) and \(hw_j\) for even \(j\), in forward order.

Starting at the zero edge and moving left first, all 150 increments were nonzero. After each move the endpoints satisfied (1) through coordinate 146; after move 150 **both endpoints were exactly zero**. There were 75 distinct vertices in each part, also after dropping coordinate 146. Thus each replay gives a simple 150-cycle, and the paper’s lower bound is 150 in both cases.
