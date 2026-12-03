REPORT:
**The \(p=31\) hypothesis holds in the exact profile search.** All 395 budget assignments were rejected. In fact, each contains a single ray that is impossible for *every* normalized axis height set \(A\); incompatibility between different rays was not needed. No quotient supports or lifts survived, and there is no candidate counterexample.

| \(p\) | Raw profiles | Profiles passing budget bounds | Unordered cap assignments | Rejected by tight-ray axis intersections | Rejected next by marked-fiber chords | Rejected by remaining ray tests |
|---:|---:|---:|---:|---:|---:|---:|
| 29 | 4,605,120 | 56 | 61 | 10 | 51 | 0 |
| 31 | 13,403,194 | 334 | 395 | 75 | 302 | 18 |

The \(p=29\) control was regenerated rather than used as input. At both primes every profile passing the budget bounds had \(m=3\). On a tight ray with marked size \(b=2\) or \(3\), exact enumeration of \(B-A\) left only \(A=\{0,1,2\}\), \(B=\{0,\ldots,b-1\}\) up to normalization. For \(b=2\), **every** \(I_t\) was empty. For \(b=3\), the only nonempty intersection was \(I_{1/2}=\{1\}\). Thus a second off-axis fiber on a tight \(b=2\) ray, or more than one further point on a tight \(b=3\) ray, gives a rejection witness. These rules cover all 61 control assignments and 377 of the 395 at \(p=31\).

**Certificate for the last 18.** The table counts normalized triples \((A,B,C)\) across all six axis representatives \(A=\{0,1,z\}\), \(z\in\{2,3,4,5,6,12\}\), with \(B\) taken up to translation and \(C\supseteq B-A\) of the stated size. Each listed assignment contains a ray with at least the indicated fiber sizes and at most the indicated cap, so impossibility of that row rejects the assignment. IDs are zero-based in the sorted \((m,\text{rays},\text{caps},\text{outside bounds})\) list from turn 3.

| Off-axis fiber sizes | Cap | Triples tested | Placements fitting \(I_t\) | Placements passing all chords | Assignment IDs |
|---|---:|---:|---:|---:|---|
| \(3,3\) | 6 | 34 | 0 | 0 | 24, 69, 139, 140, 164, 165, 202, 312, 375 |
| \(3,3,2,2\) | 7 | 598 | 0 | 0 | 3, 141, 142 |
| \(3,3,3,3\) | 8 | 7,094 | 0 | 0 | 0, 4, 50, 137, 138 |
| \(3,3,3\) | 7 | 598 | 2 | 0 | 143 |

Both placements that passed the intersection test have a direct forbidden chord, in coordinates \((t,h)\) on the ray plane:

- \(A=B=\{0,1,2\}\), \(C=\{0,\pm1,\pm2,\pm15\}\). The two remaining triples are forced to \(t=2,30\), both with heights \(A\). The chord from \((2,0)\) to \((30,1)\) has slope \(1/28=10\notin C\).
- \(A=B=\{0,1,6\}\), \(C=\{0,\pm1,\pm5,\pm6\}\). The two remaining triples are forced to \(t=6,26\), both with heights \(A\). The chord from \((6,0)\) to \((26,1)\) has slope \(1/20=14\notin C\).

Thus, under the stated largest-line and profile reductions, the computation excludes a 31-point counterexample at \(p=31\). It does not settle the conjecture for larger primes.
