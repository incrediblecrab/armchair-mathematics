REPORT:

No counterexample was found. Explicit avoiders on 27 and 29 vertices rule out both proposed downward disproofs. The 27-vertex witness, together with the supplied upper bound, gives \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})=28\), as conjectured. For \(\mathrm{AP}_{13}\), the 29-vertex witness proves \(R_{\mathrm{ord}}\ge 30\); whether 30 itself admits an avoider remains unresolved.

**Witnesses.** Order the vertices by the digit word shown. Colour a pair red exactly when its unordered digit pair is one of `02 04 13 14 23`; colour all other pairs blue, including equal digits.

| \(N\) | \(\ell\) | Digit word | Red edges | Red triangles | Blue \(\mathrm{AP}_{\ell-1}\) | Blue \(\mathrm{AP}_\ell\) |
|---:|---:|---|---:|---:|---:|---:|
| 27 | 12 | `303030303040444441221122121` | 146 | 0 | 96 | 0 |
| 29 | 13 | `30303030304404444411221122121` | 169 | 0 | 95 | 0 |

The red digit pairs form the cycle \(0,2,3,1,4,0\), so neither word can contain a red triangle. To reproduce the blue counts, initialize \(L_2(i,j)=R_2(i,j)=1\) on blue pairs \(i<j\), with all entries on red pairs zero. On each blue pair compute
\[
L_s(i,j)=\sum_{i<h<j}R_{s-1}(h,j),\qquad
R_s(i,j)=\sum_{i<h<j}L_{s-1}(i,h).
\]
The reported count is \(\sum_{i<j}L_s(i,j)\), counting only the paper’s left-starting orientation.

**At \(N=30\):** For at most three distinct red neighbourhoods among remainder vertices, reconstruction left 270 weighted graphs up to isomorphism: one on a 5-class core, 69 on an 8-class core, and 200 on an 11-class core. Exhausting orders excluded the 5-class graph and 15 of the 8-class graphs; all 200 of the 11-class graphs have exactly the minimum 171 red edges. Reconstruction excluded all 79 four-class remainder instances, but finished only 124 of 383 instances with five to seven remainder classes. The upward search therefore remains open: no 30-vertex witness was verified, and the partial exclusions do not prove equality.
