REPORT: The proposed family is ruled out. For every dyadic \(q\ge8\), every allowed cap assignment, and **every** edge-height vector, the sequence contains a \(5q\)-term zero sum. This includes both the odd-total-height and five-copy-edge variants.

The exact computation needs only modulus \(4\). Write \(q=4u\) and set \(D_i=\lfloor\delta_i/u\rfloor\) for each of the 11 types. Then \(\sum_i D_i\le\lfloor(q-6)/u\rfloor\le3\). A count \(t_i\le3-D_i\) scales to a count within the original cap, since
\[
\left\lfloor\frac{q-1-\delta_i}{u}\right\rfloor=3-D_i.
\]

I enumerated all \(y\in\{0,1,2,3\}^6\) in lexicographic edge order. For each, I took \(x_i=(-\sum_{j\ne i}y_{ij})\bmod4\) in \(\{0,1,2,3\}\) and \(z=20-\sum_i x_i-\sum_{i<j}y_{ij}\). Exactly **1,236** count vectors had \(0\le z\le3\). For each reduced deficit vector \(D\) and height vector \(h\bmod4\), the test was whether at least one of these vectors satisfied \((z,x,y)\le3-D\) coordinatewise and \(h\cdot y\equiv0\pmod4\).

| \(\sum D_i\) | Deficit/height pairs, accounting for symmetry | Pairs with no witness |
|---:|---:|---:|
| 0 | 4,096 | 0 |
| 1 | 45,056 | 0 |
| 2 | 270,336 | 0 |
| 3 | 1,171,456 | 0 |

Multiplying a witness by \(u\) gives exactly \(20u=5q\) terms and makes all five coordinate sums divisible by \(4u=q\). The caps guarantee that these counts can be realized by indexed terms, so \(N_{5q}(S)>0\) in every case. This eliminates the hypothesis, not the possibility of a counterexample outside this family.
