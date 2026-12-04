REPORT:

**No counterexample. Four full horizontal parity fibres and a singleton in a fifth fibre are excluded for every even \(n=2m\ge4\).** This settles the proposed profile, not the full conjecture.

For every even \(4\le n\le32\), the exact subset-count computation covered all **1,681,484,960** sets of this profile across the 15 orders. None had \(N(A)=0\), and at each order the minimum was exactly \(\binom n2\). At \(n=18\), for example, the minimum over 16,964,640 sets was 153. The separate transfer computation checked 21,780,648 normalized four-colour cores at 37 orders through \(n=420\); exactly 2,492 fell in the residual \(h=n\) case.

**Why the exclusion holds at every order.** Project to \(Q=C_2\oplus C_{2m}\), and call \((r,y\bmod2)\) the colour of a fibre. A quotient-zero selection that takes \(0<j<m\) points from a full fibre always lifts to an actual zero sum: varying those \(j\) points gives every horizontal correction in \(2C_{2m}\), since \(\Sigma_j(C_m)=C_m\). Two full fibres of the same colour already give an actual zero sum. It remains to treat four different colours.

- **Odd \(m\):** Pair points within colours. At most three points remain unpaired, so there are at least \(2m-1\) pairs. Their quotient sums lie in \(2Q\cong C_m\); Erdős–Ginzburg–Ziv supplies \(m\) pairs summing to zero there. If no full fibre were partially selected, the selection would consist of two whole fibres. For odd \(m\), their quotient sum vanishes only if their colours agree, contrary to assumption.
- **Even \(m\):** Pair the singleton with one point of its same-colour full fibre \(F\). Leave one further point of \(F\) unpaired, and leave two unpaired in the fibre of the same horizontal parity and opposite height parity. Pair all remaining points within their fibres. This gives exactly \(2m-1\) pairs, so again \(m\) pairs cancel in \(Q\). A selection without a partial fibre would have to take the two untouched fibres whole. Their heights have opposite parity, giving height sum \(m\), not zero.

**Exact residual count.** With the two core rows normalized to heights \(0,1\) and the singleton at height \(2\le\eta<n\), a zero sum must use the singleton: without it, only a whole row cancels in height, and its horizontal sum is \(n/2\). The required row counts are then \(\eta-1\) and \(n-\eta\). Translating both row selections horizontally by one while fixing the singleton shifts the total by \(n-1\equiv-1\), so every horizontal sum occurs equally often. Thus
\[
N(A)=\frac{\binom n{\eta-1}\binom n\eta}{n}.
\]
Its minimum is \(\binom n2\), attained at \(\eta=2,n-1\). In particular, \((C_n\times\{0,1\})\cup\{(0,2)\}\) attains that count for every even \(n\), but never zero.
