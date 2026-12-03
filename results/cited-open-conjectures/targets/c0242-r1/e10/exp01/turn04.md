REPORT:

**No counterexample exists on the three tested rows:** \(\Delta(8240),\Delta(8246),\Delta(8247)\le 3\). Every end assignment surviving modulo 8147 was included. No reflection or sparsity restriction was imposed.

| \(n\) | End assignments at 8147 | Matches at 4111 | Matches at 3137 | Closed by \(B<1\) | Still live after 3121 | Still live after 3119 |
|---:|---:|---:|---:|---:|---:|---:|
| 8240 | 2 | 4 | 300 | 4 | 4 | 0 |
| 8246 | 2 | 4 | 300 | 4 | 0 | — |
| 8247 | 3 | 6 | 294 | 6 | 0 | — |

Each end assignment had exactly two central extensions at 4111. The joins retained each extension with its originating ends and tested all four \(W_s\) residues. After 4099 and 4093, each step used the eligible prime exposing the fewest unassigned bits, breaking ties toward the larger prime. The four partial assignments still live at 3121 on row 8240 had **no** extension passing all four residues modulo 3119.

The exact closure used \(N=n\) for odd \(n\) and \(N=n-1\) for even \(n\). Each branch counted as closed forced a constant bit on \([3137,N-3137]\). Complement that bit to zero. If the prefix is nonzero, its innermost selected pair has depth \(t\le T=3136\). Reflecting only to orient that pair, the leading contribution to \((-1)^t((N-2t)M_0+M_1)/2\) is \((N-2t)\binom Nt\). The fraction that the remaining pairs can cancel is bounded by the stated \(B(N,T)\); the **largest** of the three exact bounds was
\[
B(8239,3136)=\frac{1115427883108}{1127537516025}<1.
\]
Thus the prefix cannot be nonzero with \(M_0=M_1=0\), as deficit four would require. On an even row, a constant prefix also forces the omitted endpoint: \(q_F\) agrees with a constant at \(n\) points and has degree at most \(n-4\).

The extension hypothesis is therefore **ruled out on all three rows**. This supports the conjecture there without deciding it for all \(n\).
