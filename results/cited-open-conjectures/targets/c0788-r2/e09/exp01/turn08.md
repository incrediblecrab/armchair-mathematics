REPORT:

**No 29-point counterexample exists in \(C_{15}^2\).** The exhaustive computation gives \(g(C_{15}^2)=29\): every 29-point set contains a 15-point zero sum, while \(\{1,\ldots,14\}\times\{0,1\}\) is a 28-point set with none. This confirms the conjecture at \(n=15\), not for all \(n\).

The 24 direction scores sum to \(360N\), so a counterexample must have a nonpositive score in some direction. A full row already sums to zero. Among profiles without a full row, the residual block bound retained **2,172,116** sorted templates. Exact expansion and scoring, after symmetry normalization, gave **2,974,939 negative-score and 17 zero-score profiles**. All 17 equality cases were retained.

Restricted row-sumset minima modulo \(3,5,15\), computed over all \(2^{15}\) horizontal row masks, excluded **2,936,718** profiles by Kneser’s theorem. Of the **38,238** remaining, enumerating horizontal residues modulo 3 excluded **38,231**. Each of the final seven had just one orbit of admissible refinements. For six, an occupancy cancelling height and horizontal residue modulo 3 attained every horizontal residue modulo 5, forcing zero.

For the seventh, let \(R_r=\{x\in C_{15}:x\equiv r\pmod3\}\). Its five normalized completions have \(R_0\setminus\{u\}\) at height 3, \(R_0\) at height 4, \(R_1\) at heights 8 and 9, and \(R_2\) at heights 13 and 14, with \(u\in R_0\). Independent integer subset DP gave **\(N=1\) for each of the five**: the unique zero sum consists of the entire rows at heights \(4,9,14\). Thus the minimum zero-sum count among 29-point sets is exactly **one**, not zero.
