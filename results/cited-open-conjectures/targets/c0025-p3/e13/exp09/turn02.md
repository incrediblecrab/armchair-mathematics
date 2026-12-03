REPORT:

**Neither line action gives a counterexample.** For every prime power \(q\ge5\) with \(q\equiv2\pmod3\), the irreducible torus certifies a derangement proportion of at least \(2/7\) in both actions of \(\mathrm{PSU}_3(q)\). This exceeds \(89/325\) by \(27/2275\).

At \(q=5\), enumerating all \(126{,}000\) projective group elements and testing their fixed lines gave:

| Fixed-point test | Elements passing | Proportion |
|---|---:|---:|
| Fixes none of the 126 isotropic lines | 50,000 | \(25/63\) |
| Fixes none of the 525 nonsingular lines | 51,120 | \(71/175\) |
| Fixes no line of either type | 36,000 | \(2/7\) |

For the uniform certificate, put \(K=\mathbb F_{q^2}\), \(E=\mathbb F_{q^6}\), and \(T=q^2-q+1\). On \(E\) with Hermitian form \(h(x,y)=\operatorname{Tr}_{E/K}(xy^{q^3})\), the determinant-one unitary multipliers form a cyclic torus \(S\) of order \(T\). Since \(\gcd(T,q^2-1)=3\), precisely three are scalars. Every other multiplier generates \(E\) over \(K\), so it fixes no \(K\)-line and its centralizer in \(\mathrm{SU}_3(q)\) is \(S\). Thus distinct conjugates of \(S\) have disjoint nonscalar parts. The normalizer has order \(3T\): modulo \(S\) it acts by the three \(K\)-automorphisms of \(E\), realized by powers of \(q^2\)-Frobenius.

The nonscalar elements in these conjugates therefore occupy exactly \((T-3)/(3T)=1/3-1/T\) of the group. Passing to \(\mathrm{PSU}_3(q)\) preserves this proportion because scalars act trivially on lines. The certificate is smallest at \(q=5\), where \(T=21\), and increases toward \(1/3\). This rules out the entire tested family, not a counterexample elsewhere.
