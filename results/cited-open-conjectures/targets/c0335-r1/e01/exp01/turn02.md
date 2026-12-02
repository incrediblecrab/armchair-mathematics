REPORT:
**No counterexample in this family.** For every \(1\le k\le23\), consecutive filling minimizes the distance spectral radius, uniquely up to symmetry. Of the 1,769 rooted patterns in that range, 23 are complete comparators. All 1,746 alternatives had strictly larger radii; no comparison remained unresolved.

The certificate used \(x=D^{32}\mathbf1\) for each tree. With \(L=\min_i(Dx)_i/x_i\) and \(U=\max_i(Dx)_i/x_i\), exact integer cross-multiplication gave \(U(C)<L(T)\) for every alternative \(T\) and its same-\(k\) comparator \(C\). Since \(L\le\rho(D)\le U\), this compares the spectral radii themselves, not just mean distances. The symmetry-orbit multiplicities also summed to \(\binom{24}{k}\) at every \(k\).

The **closest alternative** occurred at \(k=22\), \(n=90\). Number the 24 depth-four leaves \(0,\ldots,23\) from left to right and attach two children to every leaf except **21 and 23** (mask `0x5fffff`). The complete tree instead skips the siblings **22 and 23** (mask `0x3fffff`). The certified gap was
\[
\frac{22329141}{10^8}\le \rho(T)-\rho(C)\le\frac{22329142}{10^8}.
\]
Thus even the closest spread pattern loses. This rules out the proposed mechanism throughout the specified family, not a counterexample elsewhere.
