REPORT:

No counterexample. All **175,560** tested coefficients were strictly positive. For every one of the 5,320 dominated pairs \((\lambda,\mu)\), the coefficient at degree \(D\) was 1, and none decreased as the offset \(j\) ran from 0 to 32. The long-tail hypothesis did not produce a negative upper-edge coefficient.

| Tail length \(s\) | Sources | Dominated pairs | Minimum at \(D-32\) | Maximum at \(D-32\) |
|---:|---:|---:|---:|---:|
| 4 | 24 | 1,727 | 435,360 | 1,475,641,793,165 |
| 8 | 24 | 1,796 | 209,650,560 | 111,421,573,980,576 |
| 16 | 24 | 1,797 | 13,286,622,974,662 | 116,972,331,540,629,522 |

I computed the reversed Kostka–Foulkes polynomials through degree 32 and used unitriangular inversion, retaining only intermediates with \(n(\eta)-n(\lambda)\le32\). Each result at offset \(j\) is exact for **every** \(k>n(\lambda)+j\). An independent finite-\(k\) vertical Pieri computation matched all 17,946 eligible coefficients across 8,886 triples in the size-\(\le16\), \(k=2,3,4\) census.

For a reproducible endpoint, take \(\lambda=(7,4,4,1^{16})\), \(\mu=(1^{31})\), and \(k=213=n(\lambda)+33\). Then \(D=7,494\) and \([t^{7462}]C=116,972,331,540,629,522\), also given by \([t^{32}]\prod_{i=1}^{31}(1+t+\cdots+t^{i-1})\) from single-column principal specialization. The evidence favors Conjecture 1.5 on this edge; it does not settle lower degrees or smaller \(k\).
