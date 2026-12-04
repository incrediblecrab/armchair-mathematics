REPORT:
**The forced-zero search excludes a counterexample at \(n=8279\): \(\Delta(8279)\le 3\).** After normalizing \(F(0)=0\), the zero profile was the only one with \(M_0=M_1=M_2=M_3=0\). No reflection symmetry was assumed. This supports the conjecture at this dimension, not for all \(n\).

The thirteen roots forced \(B\equiv0\), clearing layers \(0\)–\(16\) and their reflections. The \(4133\) congruences then cleared \([4133,4146]\). At \(s=4129\), **only the all-zero assignment** to the 18 remaining bits in the three bands matched all four residues. Subsequent joins used the exact columns \(\bigl((-1)^{k-t}\binom{8276}{k-t}\bigr)_{t=0}^3\bmod s\), with out-of-range coefficients zero. Multiple matches were not grounds for discarding a branch: for example, \(3989\) admitted 76 labeled assignments, of which only the empty support extended through \(7963\). The joins ultimately confined every possible occupied layer to the **162 pairs** \(\{k,8279-k\}\), \(2657\le k\le2818\).

**All 486 nonempty branches closed.** For the largest occupied lower index \(t\), use the cubic
\[
P_t(k)=(8279-2k)\bigl((8279-2k)^2-(8279-2t+4)^2\bigr).
\]
Its alternating binomial pairing must vanish if the four moments vanish. But the two layers in each pair have identical signed weight \(w_k=(-1)^k\binom{8279}{k}P_t(k)\). For each of the 162 choices of \(t\) and each leading assignment \(10,01,11\), the exact maximum opposing contribution \(2\sum_{k<t:\,w_kw_t<0}|w_k|\) was smaller than the leading contribution. The worst ratio \(R\) occurred at \(t=2818\) with one leading layer occupied; \(\lfloor10^9R\rfloor=779298585\), so even there cancellation was impossible.
