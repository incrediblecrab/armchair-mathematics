REPORT:

**No reflection-symmetric independent blow-up of \(C_7^2\) is a counterexample.** For every positive integer tuple \((a,b,c,d)\), with \(t=\min(a,b,c,d)\), the exact certificate is
\[
4n^2-9s^+(G)\ \ge\ 2t(n-5t)>0.
\]
The clique number is \(3\): the forbidden bag pairs form a 7-cycle, whose independence number is \(3\). Thus (3) holds strictly throughout the proposed family. This does not settle the conjecture for other graphs.

**Proof of the certificate.** Delete a bag \(i\) of size \(t\), removing \(e_i\) edges, and call the remaining graph \(H\). The forbidden-pair cycle becomes a six-vertex path; its perfect matching pairs the six bags into three independent color classes. Writing \(s^-\) for the sum of squares of negative eigenvalues, interlacing and the Ando–Lin bound for \(H\) give
\[
s^-(G)\ge s^-(H)\ge \frac{2(m-e_i)}3,
\qquad 9s^+(G)=9(2m-s^-(G))\le 12m+6e_i.
\]

Now subtract \(t\) from *every* bag size. The residual \(Y=n-7t\) vertices induce a 3-colorable graph, since bag \(i\) is empty. Its edge count is at most \(Y^2/3\). The base graph has 14 edges and degree 4, so expanding the bag-size products gives
\[
m\le 14t^2+4tY+Y^2/3,\qquad e_i\le t(4t+Y).
\]
Substitution yields \(4n^2-12m-6e_i\ge 4t^2+2tY=2t(n-5t)\), proving the claim.

**Exact search.** All 306,863 primitive tuples in \([1,24]^4\) were excluded: 288,680 by the edge filter and 18,183 by positive-root isolation. Among the latter, \((1,1,13,24)\), with \(n=77\), had the largest certified lower ratio \(9s^+/(4n^2)\). Its complete positive-root certificate is below; every root listed is simple, and all interval endpoints are divided by \(10^6\).

| Block | Characteristic polynomial | Positive-root intervals, scaled by \(10^6\) |
|---|---|---|
| Even | \(x^4-25x^3-1289x^2+958x+1248\) | \((1399281,1399284)\), \((50258367,50258370)\) |
| Odd | \(x^3+25x^2-13x-312\) | \((3541824,3541827)\) |

The upper endpoints give \(9s^+/(4n^2)<4572731320681473/4743200000000000<1\). Equality can be approached but not crossed: for \((k,k,1,1)\), three consecutive bags induce \(K_{k,k,k}\), so \((3k/(3k+4))^2\le 9s^+/(4n^2)<1\).
