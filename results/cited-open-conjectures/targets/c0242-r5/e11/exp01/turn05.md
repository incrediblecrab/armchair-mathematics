REPORT:
**The exact search confirms the hypothesis:** every Boolean profile on \(0,\ldots,8215\) of degree at most \(8212\) is palindromic. No counterexample was found.

Set \(a_k=F(k)-F(8215-k)\) for \(0\le k\le4107\). The degree bound forces two integer sums to vanish:
\[
\sum_k(-1)^k\binom{8215}{k}a_k=0,\qquad
\sum_{k\ge1}(-1)^k\binom{8213}{k-1}a_k=0.
\]
These are the folded moment tests for \(1\) and \(k(8215-k)\), with the second divided by \(8215\cdot8214\).

Modulo \(37\), the only admissible seven-bit progression words were `0000000` and `1111111`. Their endpoint constraint eliminated six of the seven candidate prefixes. From the zero prefix and forced zeros, the mod-\(4099\) search left 41 partial assignments; mod \(8191\) left only the all-zero assignment on the tested indices.

After the remaining seed constraints, there were **4,050** possible first nonzero indices, normalizing the sign to \(+1\). The numbers of branches first eliminated at successive prime tests were **3,687, 258, 87, 17, and 1**. The last branch, \(t=2577\), had exactly \(2\to118{,}562{,}709\to225{,}048\to42\to0\) assignments at primes \(5623,5591,5581,5573,5569\). Thus every nonzero folded vector was excluded.

**Consequences:** At \(8216\), degree at most \(8212\) makes both overlapping restrictions palindromic. Their reflections force period two, and \(F(0)=F(8215)\) equates the parity classes. At \(8215\), a counterexample would have degree at most \(8211\); palindromicity makes its interpolant even about \(8215/2\), lowering that bound to \(8210\). Dropping the duplicated endpoint would then contradict the previously reported \(\Delta(8214)\le3\). Accepting that prior result, the verified range extends through **8216**. This supports the conjecture but does not prove it for all \(n\).
