REPORT:
**No counterexample exists in this family.** For every \(2\le t<n\) for which the binary graph with edge weights \(\{1,t\}\) is distance-regular, distance \(d\) attains the maximum in (2). The only tie is at \((n,t)=(8,5)\), where \(d-1\) and \(d\) both attain it.

The exact screen through \(n=256\) tested 32,385 parameter pairs. All 254 cases with \(t=2\) survived, along with the four cases below. For these four, vertex-level BFS verified distance-regularity, character sums gave \(\theta_1\), and recurrence (7) gave \(R_i=i^2(1-u_1)/(1-u_i)\).

| \((n,t)\) | Intersection array | \(\theta_1\) | \((R_1,\ldots,R_d)\) |
|---|---|---:|---|
| \((4,3)\) | \(\{8,7;1,8\}\) | 0 | \(1,\ 7/2\) |
| \((5,3)\) | \(\{15,14,1;1,14,15\}\) | 1 | \(1,\ 7/2,\ 21/5\) |
| \((7,5)\) | \(\{28,27,16;1,12,28\}\) | 4 | \(1,\ 27/8,\ 243/35\) |
| \((8,5)\) | \(\{64,63,32,1;1,32,63,64\}\) | 8 | \(1,\ 7/2,\ 7,\ 7\) |

For **\(t=2\)**, appending a parity bit identifies the graph with the even-weight words of length \(n+1\), adjacent at Hamming distance two. Shell \(i\) consists of all words of weight \(2i\), so coordinate permutations are transitive on each shell. For the eigenvalue \(\lambda(a)\) of an original weight-\(a\) character, the exact gap is \(\lambda(1)-\lambda(a)=2(a-1)(n-a)\). Thus a weight-one character realizes \(\theta_1\). Its shell average is \(u_i=1-4i/(n+1)\), giving **\(R_i=i\)** for every \(1\le i\le d=\lfloor(n+1)/2\rfloor\).

**The screen is exhaustive beyond \(n=256\) as well.** Let \(W_h\) count two-step walks from zero to a fixed word of weight \(h\). Positive \(W_h\) at a nonzero, nonadjacent weight must equal the same intersection number \(c_2\). The following exact comparisons exclude all remaining parameters:

- For \(t\ge4,\ n=t+1\), weights \(2,n\) give \(W_2=4\ne 2n=W_n\). For \(t=4,\ n\ge6\), the two edge types have different common-neighbor counts: \(W_1=0<W_4=6\binom{n-4}{2}\).
- For \(t=3\) and \(t=5\), weights \(2,4\) are both at distance two. Their count differences \(W_2-W_4\) are respectively \((n-5)(n-4)\) and \((n-8)(n-7)(n-6)(n-5)/12\). After the \(n=t+1\) exclusion for \(t=5\), the only admissible zeros are the four tabulated pairs.
- For \(t\ge6,\ n\ge t+2\), \(W_2=2+2\binom{n-2}{t-1}\) and \(W_4=6\binom{n-4}{t-2}>0\). The ratio of the two binomial coefficients is \(\frac{(n-2)(n-3)}{(t-1)(n-t-1)}\ge\frac{4(n-3)}{n-2}>3\), so \(W_2>W_4\).

This rules out the proposed counterexample mechanism for every parameter, without settling the conjecture for other distance-regular graphs.
