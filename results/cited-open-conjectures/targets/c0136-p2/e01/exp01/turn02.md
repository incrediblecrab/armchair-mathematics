REPORT:

**No counterexample in the proposed family.** At both first factorial jumps, every admissible pair \((a,b)\) gave \(p^{p+1}\langle\tau_b^p\tau_a\rangle_g\equiv0\pmod p\), including the starting profiles \((a,b)=(5,9)\) and \((9,15)\).

| \((g,p)\) | All tested profiles | Maximum denominator exponent among coefficients of \(F_g(1^p,x)\) |
|---|---|---:|
| \((21,7)\) | \(2\le b\le9,\quad a=68-7b\) | \(7\) |
| \((55,11)\) | \(2\le b\le15,\quad a=174-11b\) | \(11\) |

**Exact certificate.** For \(P(x)=T_{2g}F_g(1^p,x)\), the computation gave \(\min_a\nu_p([x^a]P)=1\) in both rows: every coefficient was divisible by \(p\), but not every coefficient was divisible by \(p^2\). This used Proposition 2.4 with the split containing \(x\) and \(j\) unit marks weighted by \(\binom pj\); the final divisions by \(49\) and \(121\) were performed exactly before reduction. At degree \(a=3g+p-2-pb\), the only exponent tuple fixed by cyclic rotation of the first \(p\) marks is \((b,\ldots,b)\). All other orbits contribute multiples of \(p\) after scaling by \(T_{2g}\). Since \(\nu_p(T_{2g})=p+1\), the zero residues rule out denominator exponent \(p+1\) for every listed integral.

The specialization reaches the **conjectured exponent \(p\)** in both cases. This gives \(\nu_p(D_g)\ge p\): each coefficient is a sum of descendants, and string and dilaton reduce insertions of degree zero or one to admissible descendants with integer coefficients. The proposed family therefore cannot produce an excess, and there is no shortfall at either pair. An excess from a different profile remains possible.
