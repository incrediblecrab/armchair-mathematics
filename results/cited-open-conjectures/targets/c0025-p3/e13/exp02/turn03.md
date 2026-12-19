REPORT:

No counterexample exists in the proposed family. For every \(a\ge2\) and \(b\ge4\), the action of \(A_{ab}\) on unordered partitions into \(b\) blocks of size \(a\) satisfies
\[
\delta\ \ge\ \frac{62}{225}
=\frac{89}{325}+\frac1{585}.
\]
This rules out the entire family, not just the computed grid. It does not settle Question 2.24 for other actions.

**Finite computation.** Put \(u=\min(a,b)\), \(v=\max(a,b)\), and \(n=uv\). If a permutation fixes a partition, each letter-cycle length is a product \(ij\) with \(i\le u,\ j\le v\): the factors are a block-orbit length and a cycle length of the return permutation on one block. For \(n/2<k\le n-2\), the proportion of \(A_n\) containing a \(k\)-cycle is exactly \(1/k\), since the remaining letters allow both parities equally. These events are disjoint. The length \(n-1\) is always forbidden and contributes \(2/(n-1)\) for even \(n\), zero for odd \(n\).

Of all **7,998** parameter pairs with \(4\le v<128\) and \(2\le u\le v\), forbidden long cycles certified the bound above except at \((u,v)=(3,5)\), where they gave only \(24/143\). The admissible orientation is \((a,b)=(3,5)\). Pooling the cycle lengths from all block orbits and summing the sizes of the **47 missed even cycle types** gave
\[
\delta=\frac{411\,522\,332\,220}{653\,837\,184\,000}
=\frac{84\,675\,377}{134\,534\,400}.
\]
Among the 41 full cycle-type sums with \(ab\le37\), the smallest was \(181/315\) at \((2,4)\).

**Certificate for all \(v\ge128\).** The number of factor pairs producing a length above \(n/2\) is
\[
R=\sum_{u/2<i\le u}\left(v-\left\lfloor\frac{n}{2i}\right\rfloor\right).
\]
Without floors the sum is at most \(n/4\): each term is at most \(v/2\), and for odd \(u\) the first is only \(v/(u+1)\le v/4\). Restoring floors adds less than \(\lceil u/2\rceil\). Thus, even after discarding \(n-1\), the number \(d\) of forbidden long lengths is at least
\[
\lceil n/2\rceil-1-R\ \ge\ n/4-u\ \ge\ 31n/128.
\]
These \(d\) distinct lengths are at most \(n-2\), so their average is at most \(n-(d+3)/2\). Their reciprocal sum therefore gives the uniform certificate
\[
\delta\ \ge\ \frac{2d}{2n-3-d}\ \ge\ \frac{62}{225}.
\]
