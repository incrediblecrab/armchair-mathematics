REPORT:

**No unit-weight counterexample exists among subdivisions of the pentagonal bipyramid, for any \(k\ge2\).** Only two parity patterns up to symmetry survived the initial test. In both, the exact minimum excess is \(E=12\) for every \(k\ge2\), whereas a violation requires \(E\le2\). The best attained score in each is \(D=-4\), not positive.

I enumerated all \(2^{15}=32{,}768\) labeled edge-parity patterns. On each length-\(1,2\) template, I computed \(\alpha\) by enumerating the 128 subsets of branch vertices: reject subsets containing both ends of a length-one edge, then add one interior vertex for each length-two edge with neither end selected. Lengthening an edge by two increases \(\alpha\) by one, so \(d=n-2\alpha\) is invariant. I computed \(\tau\) as the minimum Hamming distance from the parity pattern to a cut. The complete census with \(d\ge2\) was
\[
(d,\tau):\quad (2,2):30,\qquad (2,3):330,\qquad (2,4):155,\qquad (3,5):1.
\]
For \(d<\tau\) in this list, \(2D=8-2\tau-E-(2k+1)(\tau-d)<0\) since \(E\ge0\). For \(d\le1\), a nonbipartite admissible graph has \(2D=(2k+1)d-n\le-2\); bipartite graphs cannot violate the bound.

Here is the exact certificate for the remaining 30 patterns. Label the rim \(0,1,2,3,4\) cyclically and the apices \(5,6\). Edge \(uv\) is written \(uv\); unlisted template edges have length one.

| Labeled patterns in orbit | Length-two edges | Edge-disjoint odd cycles | Edges meeting every odd cycle |
|---:|---|---|---|
| 20 | \(12,23,46\) | \(016,\ 345\) | \(01,45\) |
| 10 | \(01,23,46\) | \(126,\ 345\) | \(12,45\) |

In each row the two cycles cost at least \(2(2k+3)\) edges together, and the unused paths have total template length 12. Thus \(E\ge12\). For equality, add \(2k\) to the length of each of the two hitting edges. Checking all 151 simple core cycles confirms the hitting property, and each displayed triangle then has length exactly \(2k+3\). Both constructions give
\[
n=4k+10,\qquad \alpha=2k+4,\qquad
D=kn-(2k+1)\alpha=-4.
\]

Growing \(k\) therefore never closes the four-unit deficit in either surviving orbit. This rules out the proposed **unit-weight** witness on this core, not a nonuniform-weight witness or a counterexample to the conjecture elsewhere.
