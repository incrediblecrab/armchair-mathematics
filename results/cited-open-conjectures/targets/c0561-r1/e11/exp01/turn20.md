REPORT:

**No counterexample was found. The exact maximum of \(\Delta\) is \(0\) for \(\mathrm{AGL}(1,16)\)-invariant sections.** The maxima for multiplier orders \(5,3,1\) remain unresolved. The equality witnesses, valid in all four classes, have exact \((|G|,h_7,h_8)=(8008,0,0)\) for the full 6- and 10-layers and \((11440,11440,0)\) for the full 7- and 9-layers.

**Full-group certificate.** There are 304 subset orbits. A positive section needs at least 8,009 members. Up to complementation, exact weighted antichain widths left only eight possible pairs of minimum and maximum occupied ranks:
\[
(5,7),(5,8),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9).
\]
All eight were excluded. The largest two-rank census, on ranks 7 and 8, had 83,847 mixed maximal antichains above the size cutoff. Every one certified nonpositivity for **all** its VC-dimension-at-most-7 subfamilies; the largest certificate upper bound was \(-70\).

The certificate works on subfamilies rather than assuming they shatter what their containing family shatters. Downshift a containing family \(E\) along all 16 coordinates. Let \(l\) count shifted members of size at most six and \(c_O\) count shifted seven-sets in orbit \(O\). For any invariant \(G\subseteq E\) of VC-dimension at most seven,
\[
\Delta(G)\le 10(l-8008)+\sum_O\max(0,10c_O-3|O|).
\]
Indeed, shifted \(G\) preserves cardinality, lies inside shifted \(E\), and contains only sets shattered by \(G\). Each seven-set orbit is either wholly shattered by \(G\) or wholly unshattered. Thus the full affine symmetry class cannot furnish a 17-point violation when both sections have that symmetry.

**Smaller groups.** For multiplier orders 5 and 3, no positive section can consist of a subfamily of a main layer of rank 6, 7, or 8 plus at most two off-layer orbits. Complements give the corresponding rank-9 and rank-10 results. For translations alone, the same exclusions hold except for eight unresolved rank-8 two-pin cases: 169 of the 177 pairs surviving preliminary pruning were certified nonpositive. The largest remaining upper bound was **24**, for XOR-translation orbits represented by bitmasks `0x357` and `0x77b`. That is a bound on subfamilies, **not** an attained value. The final refinement did not run because `threadpoolctl` was unavailable.

The evidence supports the section inequality, but establishes it over the entire requested class only for multiplier order 15. No positive section was verified, so no partner search was triggered and no 19,449-member family is claimed.
