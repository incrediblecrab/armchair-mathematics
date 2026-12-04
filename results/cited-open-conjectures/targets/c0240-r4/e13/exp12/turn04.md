REPORT:
No counterexample. **Neither restricted witness template can exceed \(2^{n-|B|}\), for any column count.** This rules out the proposed perturbations, not unrestricted translate-intersecting families.

| Template | Exact finite search | Ties | Strict wins |
|---|---:|---:|---:|
| Seven shifts \((i,\ell_i)\), \(\ell_i\in\{0,1\}\), all 30 Fano line labellings | 335,070,720 labelled cycle/lift tests, counted using symmetry | 68,444 | 0 |
| Ten shifts \(\{0,1\}\times\mathbb Z/5\), optimizing every complementary five-profile pair | 15,688 directed simple cycles | 13 | 0 |

**Why the finite search covers every length.** Split the balanced column-transition table into directed simple cycles. For a set \(S\), its global profile—the measured shifts \(t\) for which \(B+t\subseteq S\)—is the intersection of its cycle profiles. Both acceptance rules are upward closed, so global acceptance requires acceptance on every cycle under the *same* rule. The cycles use disjoint columns of \(S\); their family counts therefore give a product upper bound, while their benchmarks multiply exactly. Thus a strict global win would require a strict simple-cycle win.

For Fano, each line has two shifts at the same lift. Their union adds at least one point beyond \(|B|\) per nonempty, nonfull column. With three such columns the seven generators together contribute at most \(7/8\) of benchmark. The remaining cycles have length at most four and were tested by a union bound followed, where needed, by exact inclusion–exclusion. For ten shifts, every accepted profile contains one of 20 same-layer triples. Each triple adds at least \(\min(2,5-|C|)\) points per nonempty column \(C\). Total added-cost bound at least five gives at most \(20/32\) of benchmark; all remaining simple cycles were scored by exact superset Möbius inversion.

**Rebuildable nonprincipal tie.** In \(\mathbb Z/7\times\mathbb Z/3\), take \(B\) with columns \((\mathbb Z/7,\;(\mathbb Z/7)\setminus\{0,1,3\},\;\varnothing)\). Require the first column of \(S\) to be full and the second to contain at least six points; leave the third free. Two members together miss at most two points in the second column, and every such pair lies in a translate of \(\{0,1,3\}\). Their intersection therefore contains a horizontal translate of \(B\). The exact count is \(8\cdot128=1{,}024=2^{21-11}\). The ten-shift seed likewise ties: \(32\) strict-majority sets plus \(32{,}736\) selected middle-profile sets give \(32{,}768=2^{35-20}\).
