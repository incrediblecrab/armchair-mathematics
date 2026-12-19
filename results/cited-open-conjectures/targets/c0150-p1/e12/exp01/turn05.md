REPORT:

**No counterexample exists on 29 vertices.** The exhaustive search enumerated all **5,469,566,585** nonisomorphic trees of that order. Across 3,345 centroid branch-size profiles and 1,295 nonempty \((\ell,b,c)\) batches, there were **zero within-batch ties** in \(F_T(2)\bmod (2^{61}-1)\), where \(F_T=\operatorname{ps}(X_T)\). All profiles contributing to a batch were compared together. The largest batch, \((14,3,2)\), contained 94,698,414 trees. The XOR of all residues was `1034719601509965856`.

The batch refinement is exact. Once the primitive-root evaluations of orders 28 and 27 fix \(\ell\) and \(b\), take \(\zeta\) primitive of order 26. In edge inclusion–exclusion, a surviving forest must contain a 26-vertex component. Its complement consists of three leaves, a pendant pair and a separate leaf, or one pendant triple. Thus, writing \(F_j\) for the specialization of the \(j\)-vertex path,
\[
\left[(1-q^{26})F_T(q)\right]_{q=\zeta}
=-\left[\binom{\ell}{3}F_1^3+b(\ell-1)F_1F_2+cF_3\right]_{q=\zeta}.
\]
The exact computation gave \((1-q)(1-q^2)(1-q^3)F_3=q+q^2+4q^3\), coprime to \(\Phi_{26}\). Hence equal specializations must also have equal \(c\).

Within each batch, unequal residues certify unequal rational functions: \(2\) has order 61 modulo \(2^{61}-1\), so every denominator \(1-2^j\) for \(1\le j\le29\) is invertible. No tie required an exact polynomial comparison. Together with the reported searches through order 28, this supports Conjecture 2.11 through order 29; it does not settle larger orders.
