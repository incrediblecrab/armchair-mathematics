REPORT:

**No counterexample.** Every tested four-face deletion had exact maximum overlap \(\beta=1\), and every admissible join tested had an actual \((7:3)\)-coloring. The proposed amplification is ruled out at every depth for these gadgets. Conjecture 1 remains unresolved.

**Substitution.** For each of the four face edges of the 17-vertex prism piece, the rational LP gave the exact terminal overlap interval \([0,1]\); both endpoints were also attained by \((7:3)\)-colorings. The upper bound has a short certificate: the remaining three-edge path has two adjacent internal vertices using six disjoint units of color mass, none of which can be shared by the terminals. The shortest odd and even terminal paths had lengths 3 and 8, respectively.

| Subdivision core | Minimal vectors with a four-face | Face-edge deletions tested | Non-\(C_7\) join pieces | Left pairs | Admissible right pairs |
|---|---:|---:|---:|---:|---:|
| Prism | 440 | 1,936 | 10 | 1,398 | 377 |
| Cube | 838 | 3,611 | 92 | 15,701 | 4,507 |
| Octahedron | 9,722 | 47,905 | 754 | 173,784 | 54,463 |

All **53,452 deletions** attained overlaps 0 and 1 integrally. This extends to nonminimal qualifying subdivisions: every path on a four-face already has its parity-minimum length, and lengthening other paths by two preserves the coloring by a backtrack. At every depth the ordinary three-edge replacement is colorable: keep each nested terminal pair at \(D=1\), give \(x_i\) the triple of \(v_i\), and choose two distinct successor triples from its four-color complement. The five-edge layer paths and seven-edge cap then extend. Each marked three-edge path presents overlap 0 or 1, so its gadget can be substituted by permuting colors.

**Single join.** All 50,059 ordered choices in the initial four-piece bank passed. In the 856-piece non-\(C_7\) bank, every cofacial pair attained both of its shortest-path bounds on \(D\) with verified triples. Every left pair allowed \(D_{ab}\ge1\), and every admissible right pair allowed \(D_{cd}=0\). Thus all **\(190{,}883\times59{,}347=11{,}328{,}333{,}401\)** ordered choices had exact join slack 1. To glue, give \(x\) the triple of \(b\), place the common triple of \(c,d\) outside it, and extend the five-edge \(a\)–\(x\) path. These counts are terminal choices, not distinct isomorphism classes.
