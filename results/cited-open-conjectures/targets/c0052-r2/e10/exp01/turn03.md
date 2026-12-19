REPORT:

**Every nonzero defect-5 row has only real zeros.** The bounded-suffix separator hypothesis passed for both parities, with no unresolved suffixes. This excludes defect 5 as a source of counterexamples; it does not settle the conjecture for higher defects.

| \(N\) parity | Unresolved suffixes after each depth | Closed branches | Additional empty-prefix checks |
|---|---|---:|---:|
| Even | 5, 10, 10, 5, 1, 0 | 321 | 0 |
| Odd | 6, 17, 36, 43, 40, 34, 24, 20, 15, 6, 1, 0 | 2,674 | 27 |

For even \(N\), **\(c=19\) works for every profile**. For odd \(N\), at most the last 12 blocks suffice to choose \(c\). Every branch and direct check admits a witness from the exact menu
\[
c\in\tfrac1{64}\{414,480,517,529,605,640,644,655,667,668,683,689,712,718,722,727,768\}.
\]

The certificate covers unbounded block sizes, not just sampled profiles. With \(s=N\bmod2\) and \(K=5+s\), I pulled back the three terminal coordinates \((K,s+2j)\), \(0\le j\le2\). For each forward-difference triple \((A,B,C)\), the chosen witness satisfied \(cB-c^2A-C\ge0\) exactly. Blocks \(r<10+s\) were treated separately; larger blocks were treated on the two step-two parity grids. The difference orders \(K-k\) in prefix size and \(3K\) in \(r\) cover the polynomial degrees of the pullback. The Newton expansion therefore extends the inequalities to every point on each grid. No unbounded grid required further subdivision.

For a concrete boundary case, eleven singleton blocks at \(i=0\) give \((g_0,g_1,g_2)=(1,11064,132624)\). Here \(L(6)=-66276\), but \(L(12)=0\), and the actual row factors as
\[
(1+t)(t^2+14t+1)(t^2+11054t+1).
\]
Thus a failed choice of separator is not a failed row.

For every certified quadratic \(G\), the identity \(g_1^2-4g_0g_2=(g_1-2cg_0)^2+4g_0L(c)\) gives real zeros, which are nonpositive by coefficient nonnegativity. Each zero \(-w\) lifts through \(t+w(1+t)^2=0\) to real zeros; the remaining factors are powers of \(1+t\). Together with the supplied defect-\(\le4\) result, **the first unresolved defect is now 6**.
