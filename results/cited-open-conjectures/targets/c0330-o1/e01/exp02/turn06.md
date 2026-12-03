REPORT:

**No counterexample exists in the proposed family for \(k=4\), \(s\ge4\), and odd \(m=n-s\ge5\).** The smallest saturated host has **two edges more** than the conjectured value, measured as a gap at its own \((n,s)\). If the complement \(F\) has no isolated vertices, the minimum gap is **four**. This rules out the hypothesis, not the conjecture.

I computed \(R(F)\) by bag counts, set \(s=R(F)-3\), and required \(R(F-e)=s+4\) for every complement-edge type. By Theorem 2.1(ii), the host’s edge gap is exactly
\[
g=T(m)-|E(F)|,\qquad T(m)=\binom m2-\frac{m+3}{2}.
\]
The exhaustive search for \(g\le4\) visited 2,971 reduced prefixes. After pruning, 91 stopping tuples had \(g<0\) and 47 had \(g=0\); **none was saturated**.

The search covers unbounded bag sizes, path lengths, and matching sizes:

- An independent bag \(B\) of size at least four with an incident edge \(xy\) cannot work. Any augmenting set after deleting \(xy\) must contain both endpoints. If it selects \(i\) vertices in \(B\) and \(j\) in its neighborhood, it contains \(K_{i,j}-xy\), forcing \(i+j\le4\) for an allowed shape. Replacing those vertices by all of \(B\) gives an equally large or larger feasible set *before* deletion. A lone independent bag of size \(b\) with \(h\) matching edges is covered directly by \(R=b+h+\min(h,2)\).
- A clique bag contributes at most two selected vertices, or three after an internal deletion. Thus clique bags can be trimmed to size three, leaving one at four if needed for parity, without changing \(R\) or any deletion test. With no isolates in \(F\), saturation forces \(\Delta(F)\le m-2\): every added host edge lies in a \(K_{s+2}\), so a host vertex of degree \(s\) would have universal neighbors. Each trim therefore loses at most \(m-2\) complement edges while the polynomial \(T(m)\) drops by \(m-\tfrac32\); trimming cannot hide a counterexample.
- After trimming, \(\Delta(F)\le9\). Every allowed shape has vertex cover number at most two, so \(R(F)\le\alpha(F)+2\). Hence \(t=\tau(F)\le m-1\), and \(g\le4\) gives \(t^2-12\le2|E(F)|\le18t\), forcing \(t\le18\). This bounds both the bag path and the disjoint matching.

The two minimum-gap examples were also checked **directly in the host**, counting center sets and unoriented four-vertex paths. Both had zero copies before augmentation.

| Complement \(F\) | \((n,s,m)\) | Host edges vs. conjectured | Copies after adding one missing edge |
|---|---:|---:|---|
| \(K_1\cup4K_2\) | \((9,4,5)\) | \(32\) vs. \(30\) | 24 for each of the 4 edges |
| Independent bags of sizes \((1,1,2,1,1,1,2,1,1)\), with all edges between consecutive bags only | \((11,4,7)\) | \(43\) vs. \(39\) | 10 for 8 edges; 12 for the other 4 |
