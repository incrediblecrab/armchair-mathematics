REPORT:

No counterexample occurs in the equal-root-sum quartet family. Its exact maximum matches the benchmark at both lengths, with zero counted as a square.

| \(N\) | Admissible quartet index triples \((i,j,k)\) | Anchored windows tested | Maximum hits | \(Q(N;24,1)\) |
|---:|---:|---:|---:|---:|
| 70 | 17,604 | 308,381 | 13 | 13 |
| 57 | 9,322 | 132,965 | 12 | 12 |

At \(N=70\), \(1+120n\) ties the benchmark: its exact square indices are \(0,1,3,7,8,14,20,29,31,42,52,66,69\). At \(N=57\), only translates and rational-square rescalings of the benchmark tied within the tested family; all other tested windows had at most 11 hits.

The exclusion has **no step cutoff**. After reversing a negative step, anchor the quartet at \(0,i,j,k\) and let \(T=x_0+x_k=x_i+x_j\) for its nonnegative roots. Then
\[
\frac{T^2}{q}=\frac{k^2-(j-i)^2}{2(k-i-j)}=\frac UV
\]
in lowest terms. Multiplying every term by \((2U/T)^2\) gives the tested anchor \((U-kV)^2\) and step \(4UV\). This preserves square indices in both directions: an integer that is a rational square is an integer square. Every shift \(k-N+1\le s\le0\) was tested by integer square root.

Thus this branch is exhausted: **any winning window at either length must have distinct sums for all unordered pairs of distinct nonnegative square roots.** The unrestricted conjecture remains open.
