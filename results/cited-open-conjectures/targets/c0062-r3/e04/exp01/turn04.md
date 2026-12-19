REPORT:

No counterexample was found. For every screened pair and every **fixed nonintegral rational slope** \(x\ge 0\), \(A(k,kx)\) is either eventually positive or eventually zero as \(k\) runs through multiples of the denominator of \(x\). This rules out the proposed large-\(k\) mechanism for these pairs, but does not settle Conjecture 1.5.

| Sources screened | Dominance pairs | Eventually positive chambers | Eventually zero chambers |
|---|---:|---:|---:|
| All non-row \(\lambda\), size 10 | 776 | 9,313 | 3,662 |
| All non-row \(\lambda\), size 11 | 1,370 | 20,156 | 7,274 |
| All non-row \(\lambda\), size 12 | 2,541 | 44,540 | 15,237 |
| \((6,4,4,1)\to(5,4,3,2,1)\) | 1 | 25 | 2 |
| \((7,5,5,2)\to(5,4,4,3,3)\) | 1 | 38 | 4 |

The sign test covered whole open intervals, not just sampled slopes. I computed \(F=[P_\mu(t)]J_\lambda(q,t)\) by horizontal-strip Macdonald branching, integral hook multiplication, and triangular inversion of the Hall–Littlewood monomial matrix. Writing \(h_{aj}=[q^au^j]F(q,1-u)\), the layer \(j=n-1-p\) on \(i<x<i+1\) contributes leading coefficient
\[
\frac1{p!}\sum_{a\le i}h_{aj}(x-a)^p.
\]
If this polynomial vanishes identically, its derivatives show that the entire binomial layer vanishes. For the first nonvanishing layer in descending \(p\), **every Bernstein coefficient was nonnegative, with at least one positive**, in all 74,072 nonzero chambers. Thus there were no interior roots requiring a separate sign test. In the other 26,179 chambers every layer vanished. The exterior \(x>n(\lambda')\) is eventually zero and is not included in the counts.

For the size-15 pair, the eventual polynomial has degree 8 in \(k\) at every nonintegral \(2<x<27\); at \(x=29/2\), exact extraction gives \(A(256,3712)=166784847049909576380255\). For the size-19 pair, the degree is 12 at every nonintegral \(4<x<42\); at \(x=47/2\), \(A(256,6016)=28299231414970659172294636512521267\). These results favor the conjecture without ruling out finite-\(k\) failures or failures along slopes approaching an integer with \(k\).
