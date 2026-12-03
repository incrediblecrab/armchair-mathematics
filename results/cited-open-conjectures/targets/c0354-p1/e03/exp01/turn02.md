REPORT:

No counterexample exists on the tested line. For every integer \(t\ge6\), the **unrestricted** optimum is
\[
w(3t+4,t,2t)=\frac{2t^2+9t+11}{2^{3t+4}}.
\]
A product attains it: fix a \(t\)-set \(T\) and take all \(T\cup S\) with \(S\subseteq[3t+4]\setminus T\) and \(|S|\le2\). Every pair shares \(T\) and omits at least \((2t+4)-4=2t\) points. Its count is \(B=1+(2t+4)+\binom{2t+4}{2}\).

**Exact clique certificate.** For each maximal clique of weight \(W(t)\), put \(D(t)=B-W(t)\). The table gives the componentwise minimum of \((D(6),\Delta D(6),\Delta^2D(6))\). In every row, at least one clique attained all three minima simultaneously.

| Anchor surplus \(i\) | \((p,q)\) | Types | Maximal cliques | Minimum triple | Exact maximum weight |
|---:|---|---:|---:|---|---:|
| 1 | \((t,2t)\) | 204 | 3,220 | \((1,0,0)\) | \(B-1\) |
| 1 | \((2t,t)\) | 204 | 3,220 | \((2,0,0)\) | \(B-2\) |
| 2 | \((t,2t)\) | 138 | 7,301 | \((17,2,0)\) | \(B-(2t+5)\) |
| 2 | \((2t,t)\) | 138 | 7,301 | \((17,2,0)\) | \(B-(2t+5)\) |

These are integer sign certificates, not extrapolations: the self-pair test leaves at most two off-core deviations per type, so every weight is at most quadratic. For \(h=t-6\ge0\), the exact deficit is \(D(6)+h\Delta D(6)+\binom h2\Delta^2D(6)\). The closest miss, \(B-1\), is realized simply by deleting \(T\) from the product above.

**Why the search is unrestricted.** The lower and upper rank slacks, \(\min|F|-p\) and \(n-q-\max|F|\), sum to at most four. Complementing if necessary makes the lower slack the smaller one, \(i\le2\). If \(i=0\), every member contains the anchor, and the residual family is \(q\)-union, hence product-bounded. Otherwise, fix a minimum member \(X\) and put \(j=4-i\). Comparing each member \((X\setminus P)\cup Q\) with \(X\) gives \(r=|P|\le i,\ s=|Q|\le j\); the rank bounds give \(0\le s-r\le4-2i\).

Shift omissions and additions toward their respective cores until stable. For any two represented types, including a type paired with itself, their off-core deviations can then be moved to distinct core positions outside both original traces: the two members use at most \(2i\) omissions and \(2j\) additions in total. The resulting copies have exactly \(c=|E\cap E'|+|G\cap G'|\) common deviations. Their margins above the two quotas are \(i-r-r'+c\) and \(j-s-s'+c\), so both must be nonnegative. Conversely, arbitrary realizations of the original types have **at least** \(c\) common deviations, so passing these tests permits taking every realization. Thus the clique bound covers even families that initially use only part of a type.

This rules out the entire \(n=3t+4,\ (p,q)=(t,2t),\ t\ge6\) line as a source of counterexamples; it does not settle the conjecture elsewhere.
