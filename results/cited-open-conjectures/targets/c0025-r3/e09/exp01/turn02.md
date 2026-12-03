REPORT:

No counterexample occurs in this family. For every \(a,b\ge2\) with \(n=ab\ge5\), the action of \(A_n\) on unordered partitions into \(a\) blocks of size \(b\) satisfies
\[
\delta\ \ge\ \frac{55317}{199000}
=\frac{89}{325}+\frac{10681}{2587000}.
\]
This excludes the entire family, not just the parameters searched. It does not settle Question 2.24 for other actions.

**Long-cycle certificate.** If a permutation preserves a partition, each point cycle traverses some \(d\le a\) blocks and visits the same number \(k\le b\) of points in each. Its length must therefore be \(dk\). For \(L>n/2\), the events of having an \(L\)-cycle are disjoint. Each has mass \(1/L\) in \(A_n\) for \(L\le n-2\), since the remaining points admit equally many permutations of either parity. For \(L=n-1\) the mass is \(2/(n-1)\) when \(n\) is even and zero otherwise.

Set \(s=\min(a,b)\), \(r=\max(a,b)\). For \(r<100\), exact summation over the nonproduct lengths ruled out **4,849 of 4,850** unordered parameter pairs in both orientations. The smallest passing subtotal was \(2373021/8171900\), at \((s,r)=(3,9)\). The sole inconclusive pair was \((3,5)\): at \(n=15\) only lengths 11 and 13 contribute, giving \(24/143\).

For that pair I computed the **full** derangement proportion in each orientation. A cycle of \(d\) blocks supports point-cycle lengths equal to \(d\) times the parts of a partition of \(b\). Combining these bundles over all cycle types on the \(a\) blocks gives exactly the point-cycle types that fix a partition. Each rejected even type with multiplicities \(m_i\) contributes \(15!/\prod_i i^{m_i}m_i!\) elements.

| Blocks × size | Rejected even types | Derangements out of \(\lvert A_{15}\rvert=653837184000\) | Exact \(\delta\) |
|---|---:|---:|---:|
| \(3\times5\) | 34 | 383054472800 | \(478818091/817296480\) |
| \(5\times3\) | 47 | 411522332220 | \(84675377/134534400\) |

**Infinite range.** For \(r\ge100\), summing \(1/(ij)\) over all representations of admissible lengths \(ij>n/2\) bounds their harmonic mass from above by
\[
\frac2r+\sum_{s/2<i\le s}\frac{\log(2i/s)}i.
\]
Indeed, for each \(i\) the inner harmonic sum over \(j>n/(2i)\) is at most \(\log(2i/s)+2i/n\). The displayed sum over \(i\) is below \(38/100\): check \(s=2,3,4\) directly; for \(s\ge5\), the increasing function \(\log(2x/s)/x\) bounds the sum by its integral plus its last term, at most \((\log 2)^2/2+(\log 2)/5<38/100\). The numerical inequalities were certified with rational series bounds. All lengths above \(n/2\) have harmonic mass at least \(\log 2-2/n\); \(n\) is already an admissible product, and parity costs at most \(1/(n-1)\). Using \(n\ge200\) and \(\log 2>693/1000\) gives the claimed floor.
