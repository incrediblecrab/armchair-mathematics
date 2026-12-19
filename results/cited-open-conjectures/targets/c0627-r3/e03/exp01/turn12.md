REPORT:

**No counterexample. The exact computations exclude every 35-term sequence over \(C_4^5\), not just Boolean projections. They give the sharp value \(s_{20}(C_4^5)=35\).** This settles the tested case \(q=4,\ k=r=5\), not Conjecture 1.1 in general.

The key reduction is that a **four-term zero sum already forces a 20-term zero sum**. Its complement has 31 terms. Appending a length coordinate \(1\in C_{16}\) to each, the Davenport constant \(D(C_4^5\oplus C_{16})=31\) guarantees a nonempty zero sum. Its length must be 16, so it completes the four terms to 20. Thus both lengths give valid lift cuts.

Pair terms of equal parity as far as possible. Let \(o\) be the number of unpaired terms, all of distinct parity, and \(B\) the sequence of \((35-o)/2\) pair sums divided by two in \(\mathbb F_2^5\). The exhaustion was:

| Odd parity classes \(o\) | Exact exclusion |
|---|---|
| \(1,3,5\) | There are at least 15 pairs. By Theorem 2.6, ten divided pair sums add to zero. |
| \(7,9,\ldots,19\) | A repeated divided pair sum gives a four-term zero sum. For squarefree \(B\), restricted-sum DP covered all **2,535,930** sets containing a fixed affine frame in their normalized span, over pair counts 8 through 14. Every case yielded a 20-term completion. |
| \(21,23,\ldots,29\) | Five-deletion parity certificates excluded all **173** parity-support representatives, accounting for **160,645,472** labelled supports, independently of every indexed high bit. |
| \(31\) | After translating the missing parity to zero, the two pair sites have four types. An explicit five-deletion witness for each excluded all **16,896** labelled parity multiplicity tables. |

For the pair computation, an even block of \(\ell\) unpaired terms with sum \(2c\) completes precisely when \(c\in\Sigma_{10-\ell/2}(B)\). The difficult cases had 17 or 19 unpaired terms. Binary elimination on the indexed subsets of these terms checked the required carry conditions for every lift, over 244 and 180 support representatives respectively. In the exceptional case where eight divided pair sums form an affine 3-flat, a separate quadratic-character count gave **at least 64** admissible unpaired blocks for every orientation and required quotient carry.

The high-\(o\) certificate used an exact identity for any 30 indexed terms \(T\). Writing \(L_g=\sum_j(g_j\bmod 2)y_j\), in \(\mathbb F_2[y_1,\ldots,y_5]/(y_1^4,\ldots,y_5^4)\) it is
\[
N_4(T)+N_{20}(T)\equiv
[y_1^3\cdots y_5^3]\prod_{g\in T}(1+L_g)\pmod 2.
\]
Deleting five unpaired terms leaves the same pair factor, whose constant coefficient is 1. For \(o=21\) through 29, XORing verified deletion equations forced that coefficient to be 0 under the avoidance assumption. For \(o=31\), one deletion per pair-site type already gave discrepancy 1.

The initial lift search was consistent with the exhaustion: all **720** sampled projection runs were rejected, including independently shifted indexed terms. The sharp lower-bound control was \(0^{[19]}\prod_{j=1}^5 e_j^{[3]}\): unrestricted integer DP gave **\(N_{20}=0\) at length 34**, and **\(N_{20}=1\)** after appending one zero. The proposed 35-term counterexample route is therefore exhausted.
