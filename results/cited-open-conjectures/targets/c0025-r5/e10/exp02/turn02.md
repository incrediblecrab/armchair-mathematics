REPORT:

**Neither family gives a counterexample.** The minimum for \(\mathrm{PSL}_3(q)\) on projective points is \(2/7\), attained exactly at \(q=2,4\). It exceeds \(89/325\) by \(27/2275\). For \(\mathrm{PSU}_3(q)\) on nonsingular lines, the proportion is strictly greater than \(1/3\) for every \(q\ge3\). This rules out the proposed actions, not a counterexample elsewhere.

The exact enumeration tested one determinant-one matrix per scalar coset. A line \(\langle v\rangle\) was counted as fixed precisely when \(gv\) was proportional to \(v\); in the unitary action only lines with \(h(v,v)\ne0\) counted as points. The two count columns partition the derangements.

| Group | Degree | \(\lvert G\rvert\) | No eigenline | Only singular eigenlines | \(\delta\) | \(325D-89\lvert G\rvert\) |
|---|---:|---:|---:|---:|---:|---:|
| \(\mathrm{PSL}_3(2)\) | 7 | 168 | 48 | — | \(2/7\) | 648 |
| \(\mathrm{PSL}_3(3)\) | 13 | 5,616 | 1,728 | — | \(4/13\) | 61,776 |
| \(\mathrm{PSL}_3(4)\) | 21 | 20,160 | 5,760 | — | \(2/7\) | 77,760 |
| \(\mathrm{PSL}_3(5)\) | 31 | 372,000 | 120,000 | — | \(10/31\) | 5,892,000 |
| \(\mathrm{PSU}_3(3)\) | 63 | 6,048 | 1,728 | 672 | \(25/63\) | 241,728 |
| \(\mathrm{PSU}_3(4)\) | 208 | 62,400 | 19,200 | 3,900 | \(77/208\) | 1,953,900 |
| \(\mathrm{PSU}_3(5)\) | 525 | 126,000 | 36,000 | 15,120 | \(71/175\) | 5,400,000 |

**All-\(q\) count.** In the determinant-one cover, let \(T=q^2+q+1,\ d=\gcd(3,q-1)\) in the linear case, and \(T=q^2-q+1,\ d=\gcd(3,q+1)\) in the unitary case. An irreducible element belongs to a unique cubic torus: its commuting linear maps are multiplications in the cubic extension field. The torus has order \(T\), its normalizer has order \(3T\) from the three field automorphisms, and exactly its \(d\) scalars are reducible. Thus the proportion with no eigenline is \((T-d)/(3T)\). Scalar quotients preserve the proportion. This is the entire linear count, and \(T\ge7d\), with equality exactly at \(q=2,4\).

For the unitary count, a derangement that has an eigenline has **exactly one**: two distinct singular eigenlines span a nondegenerate plane, whose orthogonal complement would be a fixed nonsingular line. The unique singular eigenline \(L\) gives an invariant flag \(L<L^\perp\), so the matrix is triangularizable. Having only one eigenline then forces a single size-three Jordan block. Conversely, such a block cannot preserve a nonsingular line, since it would split off an invariant summand.

The extra count can therefore be made directly. For each of the \(q^3+1\) singular lines, choose a Witt basis starting on that line. After removing the scalar, the blocks are precisely
\[
\begin{pmatrix}1&-\bar a&b\\0&1&a\\0&0&1\end{pmatrix},
\qquad a\ne0,\qquad b+\bar b=-a\bar a.
\]
There are \(q^2-1\) choices for \(a\), \(q\) for \(b\), and \(d\) scalar translates. The unique eigenline prevents double counting. Dividing by \(|\mathrm{SU}_3(q)|=q^3(q^3+1)(q^2-1)\) gives the extra proportion \(d/q^2\). Hence
\[
\delta_{\mathrm U}-\frac13
=\frac{d}{q^2}-\frac{d}{3T}
=\frac{d(2q^2-3q+3)}{3Tq^2}>0.
\]
Both proportions tend to \(1/3\), the linear one from below and the unitary one from above.
