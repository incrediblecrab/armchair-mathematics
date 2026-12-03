REPORT:

**No counterexample occurs in this family.** For every prime \(p=6h+1\), the minimum is \(p+2\) directions, attained only at \(\lambda=0\). Every nonzero shift increases the count. This rules out the proposed deformation, not counterexamples outside it.

I checked all **1,156** pairs \((p,\lambda)\) for the 16 eligible primes through \(151\). For each set, I enumerated all unordered point pairs and divided each difference by its first nonzero coordinate modulo \(p\). The exact counts were:

| Shift | Number of shifts | Distinct directions |
|---|---:|---:|
| \(\lambda=0\) | \(1\) | \(p+2\) |
| \(\lambda^{2h}=1\) | \(2h\) | \(11h+2\) |
| \(\lambda\ne0,\ \lambda^{2h}\ne1\) | \(4h\) | \(11h+4\) |

The count extends to every eligible prime. For \(\lambda\ne0\), there are four radial directions. The additional directions in \(y=0\) are \([1:0:1-r]\) for \(r\in K\), giving \(2h\). Those in \(y=z\) are \([\lambda:1-r:1-r]\) for \(r\in K\setminus H\), giving \(h\). These lists do not overlap since \(1\in H\).

Every remaining direction has a unique representative normalized by \(z-y=1\): \((x,-r,1-r)\), where \(r\in K\) and \(x\in\{0,1,-\lambda r,1-\lambda r\}\). Different \(r\) cannot collide. For fixed \(r\), exactly one value is repeated if \(\lambda r=\pm1\), and none otherwise. Since \(-1\in K\), this removes two directions precisely when \(\lambda\in K\), equivalently \(\lambda^{2h}=1\). At zero shift the count instead becomes \(3+2h+4h=p+2\).

All sets have \(1+3|K|=p\) points and contain the origin and the three vectors \((0,0,1),(1,0,1),(0,1,1)\). Their determinant is \(1\), certifying nonplanarity for every shift.
