REPORT:

**The rigidity hypothesis holds at \(n=8205\).** With the established zeros at \(0\!:\!14\) and \(4099\!:\!4102\), the zero vector is the only ternary reflection difference satisfying \(T_0=T_2=0\). No counterexample survives at \(8205\) or \(8206\).

The search covered all **4,084** possible first nonzero indices \(t=15,\ldots,4098\), normalizing \(a_t=1\). At each descending eligible prime \(p\), it kept exactly the prefixes through \(8205-p\) satisfying both the signed binomial and shifted-row congruences. Lucas’s theorem makes later entries irrelevant to that join.

| First empty join | 1 | 2 | 3 | 4 | 5 | Required integer check |
|---|---:|---:|---:|---:|---:|---:|
| Number of indices \(t\) | 3,703 | 271 | 89 | 15 | 1 | 5 |

Only \(t=3346\) needed five joins: the survivor counts were \(979433,201915,2,1,0\), with the last prefix eliminated modulo \(4799\). For \(t=4079,4095,4096,4097,4098\), respectively, the search checked \(243,27,9,3,1\) completions over the integers. **None of the 283 had even \(T_0=0\).** The per-index record has SHA-256 `1117038dd65d026e7582818125e1e1e379bdf6fd3bc1a031f5c102c70b00f7c6` (4,103 little-endian `uint16` values in index order: first empty prime, \(0\) for seed, \(8209\) for integer check).

At \(8205\), a deficit-four interpolant would therefore be even about \(8205/2\), lowering its degree bound from \(8201\) to \(8200\). Removing the duplicated endpoint leaves a nonconstant profile, contradicting the supplied degree lower bound \(8201\) at \(8204\). At \(8206\), a deficit-four interpolant has degree at most \(8202\), so both overlapping \(8205\)-variable restrictions have vanishing moments through degree two and obey rigidity. Their reflections force \(F(k)=F(k+2)\); either nonconstant parity profile has \(M_0=\pm2^{8205}\ne0\). Thus \(\Delta(8205),\Delta(8206)\le3\), supporting but not proving the universal conjecture.
