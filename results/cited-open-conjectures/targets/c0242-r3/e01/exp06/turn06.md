REPORT:
**No counterexample was found.** The reflected-support hypothesis is ruled out for every tested template and offset, with **no upper bound on the dimension**. This supports Conjecture 1.1 but does not prove it.

By Lemma 3.1, deficit at least four requires four vanishing moments. Reflection cancels two centered moments identically; the other two vanish exactly when \(P_e(m)=P_{e+2}(m)=0\). A prime modulo which these polynomials have no common root therefore excludes every integer \(m\) for that template, offset, and parity.

| Search | Exact result |
|---|---|
| Binary kernels on 2–7 bits, aligned 3-flats on 3–7 bits, and eligible weighted kernels on 6–7 bits | **0 admissible roots** in 262,976 cases through 6 bits and 1,154,278 cases at 7 bits. Offsets were \(1,\ldots,96\) and \(2^j-1,2^j,2^j+1\) for \(7\le j\le13\). |
| Binary and flat supports of width at most 15 from the enumeration through 6 bits | **All positive offsets excluded** for all 126 distinct \((S,e)\): 64 by sign and 62 by an exact resultant with no positive integer offset root. |
| Aligned 3-flats on 3–7 bits | A modulo-\(2^{16}\) obstruction excluded **177,293 of 200,787 flats for all offsets**. The others were not ruled out by this test; a modular root is not a degree certificate. |
| All 35 eligible six-bit weighted kernels | **All 146,800,640 template-offset pairs** with \(1\le a\le2^{22}\) were excluded for every dimension. The sieve left 287 pairs after 12 primes and none after the 13th, \(p=1367\). Across all positive offsets, the 23-prime sieve bounds the upper natural density of offsets viable for even one kernel by \(7363/10^{18}\). |

The \(n=9215\) control shows why the fourth moment condition matters. Set \(F=1\) exactly on \(\{4559,4560,4655,4656\}\). Directly from the paper’s **uncentered** moment definition,
\[
\frac{(m_0(F),m_1(F),m_2(F),m_3(F))}{\binom{9215}{4560}}
=(0,0,0,9120).
\]
Thus \(\deg q_F=9212\) and \(\delta(F)=3\), not four. The narrow templates are exhausted, and the six-bit weighted branch looks unpromising even beyond the searched interval; wider supports and the remaining offsets are unresolved.
