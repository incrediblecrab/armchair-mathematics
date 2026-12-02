REPORT:
**The exact maximum at \(n=13\) is \(16{,}796\).** No interval assignment reaches \(16{,}797\), so there is no counterexample at this size. The bound is attained by choosing the singleton pivot interval \(\{1\}\) in every 12-gon base: these are precisely the lifts containing the ear \((0,2)\).

The split construction produced all \(58{,}786\) triangulations exactly once. The upper-bound certificate partitions each of the following exhaustive cases into at most \(16{,}796\) bins of pairwise **chord-disjoint** lifts. An intersecting family can take at most one lift per bin.

- **The family contains a two-ear lift.** The \(3{,}328\) possible anchors form \(136\) dihedral orbits. For every representative \(t\), turn 6 constructed and verified a partition of the entire pool of lifts meeting \(t\) into \(16{,}796\) bins.
- **Every member has at least three ears.** Of the \(55{,}458\) eligible lifts, turn 5 covered all but \(1{,}391\) with \(16{,}796\) bins. If the family contains none of those exceptions, that suffices. The exceptions form \(107\) rotation orbits; for every representative \(t\), turn 5 verified a partition of **all** eligible lifts meeting \(t\) into \(16{,}796\) bins.

Turns 5 and 6 regenerate the certificates and check both coverage and disjointness against the actual interior chords; the upper bound does not rely on an LP objective or a digest. The split-pivot approach therefore settles \(n=13\), extending the reported fixed-ear trend through this size without deciding the general conjecture.
