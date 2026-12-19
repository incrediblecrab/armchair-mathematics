REPORT:

The hypothesis is false: **no connected shifted skew shape of outer width 10 or 11 has a negative or zero linear coefficient** in \(P(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\).

| Exact outer width \(\lambda_1\) | Proper intervals tested | Connected: positive | Disconnected: zero | Minimum connected \([t]P\) |
|---:|---:|---:|---:|---:|
| 10 | 259,826 | 167,054 | 92,772 | \(128/230945\) |
| 11 | 998,338 | 623,688 | 374,650 | \(256/969969\) |

At each width \(w\), the minimum was attained **uniquely** by the full staircase \(\lambda=(w,w-1,\ldots,1)\), \(\mu=\varnothing\). The minimum decreased from width 10 to 11 but remained strictly positive. Independent linear-extension descent counts reproduced the full strict-chain vector and the exact coefficient for both minimizers.

The sign test used integer arithmetic. A filling using exactly \(k\) distinct entries determines a strict \(k\)-step chain from \(\mu\) to \(\lambda\), so \(P(t)=\sum_k c_k\binom tk\). The computation tested \([t]P=\sum_{k\ge1}(-1)^{k-1}c_k/k\) after clearing denominators, retaining disconnected intermediate intervals.

Combined with the width-\(\le9\) search, all **1,350,030 proper intervals** of outer width at most 11 have nonnegative linear coefficient. This also excludes negative coefficients in higher degrees there: for the containment matrix \(Z\), the linear coefficients are the entries of \(\log Z\), and \([t^r]Z^t=(\log Z)^r/r!\). Thus **any counterexample must have \(\lambda_1\ge12\)**. The computation supports the conjecture but does not settle it in general.
