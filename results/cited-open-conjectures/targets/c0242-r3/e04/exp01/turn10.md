REPORT:
**No counterexample exists at \(n=8247,8252,8253\).** In each dimension, the only Boolean profiles with \(M_0=M_1=M_2=M_3=0\) were the two constants. By the paper’s degree–moment criterion, this proves \(\Delta(n)\le 3\) at all three dimensions, not for general \(n\).

| \(n\) | End layers fixed per side | Joined end/thirds assignments | Largest-index cases left after dominance | Search nodes |
|---:|---:|---:|---:|---:|
| 8247 | 1727 | 3 (ends only) | 50: \(3249\)–\(3298\) | 728 |
| 8252 | 1732 | 198 | 50: \(3249\)–\(3298\) | 734 |
| 8253 | 1733 | 390 | 48: \(3251\)–\(3298\) | 678 |

After normalizing \(F(0)=0\), the unfolded endpoint joins left exactly three end assignments in each dimension. For every assignment, the center sieve forced \(F\) to be constant on \([3299,n-3299]\). Thus if \(D(k)=F(k)-F(n-k)\) was nonzero, its largest nonzero index below \(n/2\) was at most \(3298\). Exact bounds from the two centered moments eliminated all but the ranges in the table; integer lattice tests and ternary branching exhausted every remaining case. **No branch was left pending.**

For \(D=0\), complementing made the central block zero. For every possible largest occupied index \(0\le t<3299\), one of the tests \(x^{n\bmod 2}((n-2t+2a)^2-x^2)\), with \(x=n-2k\) and \(a\in\{1,2\}\), made the term at \(t\) strictly outweigh all earlier terms that could cancel it. This excluded every nonconstant reflection-symmetric profile as well.

The **join-before-folding hypothesis worked**. The \(p=2749\) constraints were not decisive: including them left the final search-node counts unchanged. Together with the supplied earlier exclusions, the continuous verified interval now reaches \(8190\le n\le8255\).
