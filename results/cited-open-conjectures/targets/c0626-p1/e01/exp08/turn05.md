REPORT: The two-fibre hypothesis is **ruled out for every even \(n\ge 8\)**. Every sequence in the proposed family has \(N_{3n}>0\), including when pair types are degenerate. At \(n=8\), the Davenport constant is \(23\), so the tested length \(46=24+D(G)-1\) is exactly the conjectured threshold. This rules out the construction, not a counterexample elsewhere.

Write \(A=L(n)\) and \(B=L(2n)\) for one fibre. The exact computations established two properties at the base exponents: **\(B\) meets every three-dimensional subspace of \(H\)**, and **\(0\in A\), with either \(0\in B\) or an entire three-dimensional subspace contained in \(A\)**. These force a zero sum: if either short layer contains a three-space, the opposite long layer meets it; otherwise both splits can use shared sum zero.

| \(n\) | Long-layer quotient cases | Repeated rank-two type: compressed short/long profile checks | Failures |
|---:|---:|---:|---:|
| 8 | 17,325 | 8,480 | 0 |
| 10 | 35,475 | 22,784 | 0 |
| 12 | 60,225 | 42,528 | 0 |

For the long-layer check, quotient by an arbitrary three-space. A \(2n\)-selection uses either six shared terms and all \(n-3\) private triples, or eight shared terms and all but one triple, taking two terms per used triple. Enumerating all projected shared multisets and pair types gave quotient sum zero in every case. For a repeated rank-two type with plane \(U\), using at least two copies fills \(U\). The short-layer calculation in \(H/U\) always reached zero; whenever the restricted long layer missed zero, the short layer also reached a nonzero coset. Those two full cosets form a three-space.

If no rank-two type repeats, at most two such triples occur. Use only zero pair sums from the degenerate triples. Every even shared selection of size \(2,4,6,8\) can then be padded to length \(n\). Its possible sums exhaust the shared direction space, including zero: the even index subsets have dimension seven and map into dimension five, so a nonempty one sums to zero. If the direction space has dimension at least three, this suffices. Otherwise every direction is already an exact two-term sum (all 165 eight-term multisets in \(\mathbb F_2^2\) checked). Either singleton triple can then be used or omitted while padding, so the short layer contains the entire reduced span. If that span has dimension at most two, choose a three-space disjoint from it: the long-layer quotient check, applied with degenerate pair sums restricted to zero, forces the long layer to contain zero.

The base checks cover **all larger even \(n\)**. For \(n\ge14\), each fibre has four copies of some type among its \(n-3\) triples. Remove four such triples per fibre and use the result for \(n-4\). Restore two pairs on the short side and four pairs on the long side, choosing the same pair sum each time within a fibre. This adds exactly four and eight terms respectively, with zero binary sum, preserving the witness.

One explicit \(n=8\) check shows why **both** splits matter. Use type \((u,v)=(1,2)\) in all five triples per fibre, with disjoint private bases, and shared lists \(0^8\) and \(0^5,4,8,16\). With bit \(x\) denoting shared sum \(x\), the \((L(8),L(16))\) masks are `(0x0000000f, 0x0000000f)` and `(0xffffffff, 0xfffffff0)`. Direct indexed counting gives **0** witnesses for the \((8,16)\) split but **6,407,775** for \((16,8)\).
