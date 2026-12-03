REPORT:

**No counterexample exists among the 641,942 affine classes tested at \(n=29\), \(10\le c=29-|B|\le25\).** In every class the exact maximum is \(2^c\), attained by taking all holes \(H\subseteq C\), equivalently all sets \(S\supseteq B\). Together with the previously reported \(c\le9\) result and the known \(|B|\le3\) cases, this settles order 29. It does not settle the conjecture for all orders.

The two-witness discard is valid. A hole with two witnesses confines the family to two stars \(2^A,2^D\). Put \(d=|A\setminus D|\). Pair holes exclusive to opposite stars using complementary parts on \(A\cap D\) and exterior parts of sizes \(j,d-j\). For \(0<j<d\), a compatible pair’s union must equal an intermediate translate. Cauchy–Davenport bounds the number of such translates other than \(A,D\) by \(d-1\). Each forbids only one exterior pairing at that level, too few to hit all \(\binom dj\ge d\) edge-disjoint perfect matchings. Pair the full exterior parts together; their union is too large to fit. This matches the exclusive holes into incompatible pairs, giving the bound \(2^c\).

For minimum witness count \(r\ge3\), the levelwise screen left **2,677 classes**. Exact \(T_r\) counts reduced these to **248**. Of **122,708** minimum masks tested up to translation, **46,927** had eligible neighborhood weight above \(2^c\), in **222 classes**. None remained for \(c\le15\); 211 of the 222 had \(c\ge23\). In every residual class, a verified binary code colored the clique problem with \(2^c\) colors, ruling out a strict win without needing individual anchored clique optima.

One reproducible certificate is \(B=\{8,24,27,28\}\). Use these four-bit columns at positions \(0,\ldots,28\):
```text
12 8 2 1 9 7 8 7 1 15 3 5 13 11 10 1 3 5 13 2 10 6 12 5 2 9 10 4 8
```
Each of the 15 nonzero row combinations meets every one of the 29 translates of \(B\). Thus two distinct holes in the same row-code coset cannot both avoid any \(B+t\), so they are incompatible. There are exactly \(2^{25}=33,554,432\) cosets, matching the star size and giving density exactly \(1/16\), not a surplus. **The order-29 counterexample route is exhausted.**
