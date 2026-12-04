REPORT:

No counterexample exists among profiles with exactly six or seven occupied weights, or exactly six or seven cuts, for any of the 32 sizes \(8193\le n\le8224\). The search was exhaustive for these four classes; it does not settle the conjecture for other profiles.

| Class | Prefixes missing 2 nodes | Missing 1 | Missing 0 | Completions passing all four moment tests |
|---|---:|---:|---:|---:|
| 6 occupied weights | 1,342 | 2 | 4,945 | 0 |
| 7 occupied weights | 2 | 4,969 | 2 | 0 |
| 6 cuts | 1,225 | 1 | 1 | 0 |
| 7 cuts | 0 | 5,013 | 0 | 0 |

The Lucas sieve left **17,502 terminal prefixes**. Of the 2,569 missing two nodes, 674 gave a node sum in the allowed range, but none gave two distinct integer roots in the remaining interval. No one-node or fully specified prefix passed either. The completion sieve used the prime \(q=2^{31}-1>N^2\), so a genuine missing pair would have nonzero \(H=ab(u-v)^2\bmod q\), and its sum and product would be recovered without ambiguity. **No modular survivor remained** for full-integer certification.

For \(5\le N\le15\), independent brute force over 55,932 reflection-normalized cases reproduced all 76 terminal prefixes and both four-zero controls: the constant-one profiles at \(n=5,6\). The sparse-counterexample hypothesis is ruled out on the requested interval.
