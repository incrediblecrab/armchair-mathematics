REPORT:

**No counterexample in the specified search.** Of 107 monic divisors in the degree range, 104 gave distinct nonzero generators. BFS found 43 quotients with diameter \(d\ge5\); exactly five were distance-regular. For each, the neighbor counts into the preceding, current, and following layers were constant on every layer about zero. Translation gives the same check at every base vertex.

The table gives every qualifying divisor and every eligible score \(T_i=i^2w|L_i|/(nN_i)\), in increasing distance order. Bit \(j\) of each hexadecimal mask is the coefficient of \(x^j\) in \(g\). In all five cases, the constant-coefficient functional attained the minimum weight \(w\) among all nonzero functionals.

| \(n\) | \(g\) masks | \(d\) | \(w\) | \(\theta_1\) | Eligible scores | Unique winner |
|---:|---|---:|---:|---:|---|---|
| 15 | `0x421` | 5 | 2 | 11 | \(3,\ 4,\ 5\) | \(5=d\) |
| 21 | `0x985`, `0xa19` | 6 | 6 | 9 | \(96/11,\ 25/2,\ 108/7\) | \(6=d\) |
| 23 | `0x149f`, `0x1f25` | 7 | 7 | 9 | \(77/8,\ 1925/141,\ 63/4,\ 343/23\) | \(6=d-1\) |

No \(n=31\) quotient qualified. **The proposed jump does occur at \(n=23\):** the detected fraction rises from \(16/23\) in layer 6 to \(1/1\) in layer 7, so the score falls from \(63/4\) to \(343/23\). This rules out monotonicity of the scores, but not the endpoint conjecture: neither interior distance beats layer 6. The hypothesis is exhausted for these parameters; the general conjecture remains open.
