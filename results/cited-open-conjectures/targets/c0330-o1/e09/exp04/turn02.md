REPORT:

**No counterexample survived the exchange-closure audit.** Exact integer checks excluded all 13 listed large-distance cases and all 14 small-distance rows. Both bounds were tightest at \((k,m,d)=(5,12,8)\).

For large exchanges, the minimum margin \((p-T)(T+1)-Z\) was **5**, at \(p=6\): \(T=5\), and at most one of the 36 cross pairs can be absent from \(F\). In every case, each bank has at most \(T\) vertices of cross-degree at most \(T\), so some \(F\)-edge joins two vertices of cross-degree greater than \(T\). Its repair outsider set must meet each bank in more than \(o-P\) vertices, since each endpoint has at most \(k-1\) original \(F\)-neighbors inside the repaired copy. By the ledger dichotomy, that set is within distance \(r\) of both original outsider sets, contradicting \(p\ge P>2r\). Direct enumeration of intersection sizes also found no feasible repair in any of the 13 cases.

For small exchanges, the minimum \(u\) was **2**. The repair inequalities require \(2\lambda_0\ge ou+j+U\ge ou+j+(o-j)u\ge o(u+1)\). Every row violated this bound: the smallest gap was **9**, at \(r=2\) in the same row, where \(o=7\), \(u=2\), and closure would require \(21\le12\). Enumerating the original integer constraints on \(j,U,e(F[B])\) likewise gave zero witnesses.

This supports equality **conditional on the ledger and its distance dichotomy**. The audit verifies closure, not that every possible counterexample must appear in the ledger.
