REPORT:

**No three-witness counterexample exists at \(n=31\).** For every \(D\subseteq\mathbb Z_{31}\), a translate-intersecting family whose smallest witness mask has size three has at most \(2^{|D|}\) members. This rules out the proposed route at \(n=31\), not the possibility of a counterexample with a larger smallest mask or at another length.

The search covered **2,311,468 affine representatives** of \(D\) with \(1\le d=|D|\le30\) and **124,363,724 realized anchor triples** \(T\), counted up to translation for each representative. Only **32,953** anchors had eligible multiplicity above \(2^d\), before enforcing conflicts.

| \(d\) | Anchors above \(2^d\) before conflicts | Exact result |
|---|---:|---|
| 1–16 | 0 | Eligible multiplicity alone ruled out excess. |
| 17–23 | 73 | Exact weighted optimization over singleton-trace conflicts ruled out all 73. |
| 24–27 | 31,837 | Rotation-orbit clique bounds ruled out all 31,837. |
| 28–30 | 1,043 | Verified binary XOR codes ruled out all 1,043. |

The first apparent excess illustrates why full-mask compatibility matters. At \(d=17\), the sole surviving anchor had \(D=325957321\) and \(T=\{0,3,17\}\), where bit \(i\) of \(D\) denotes residue \(i\). Its eligible holes numbered **147,454**, above the **131,072** threshold, but their exact compatible maximum was **65,539**. At \(d=27\), every realized triple survived the raw count, yet the largest certified upper bound was **113,599,358**, below **134,217,728**. That bound sums, over mask rotation orbits, the mask multiplicity times the smaller of the number of eligible rotations and the exact clique number of the graph of intersecting rotations. It certifies no excess without claiming an individual optimum for every anchor.

**Equality is attainable.** Take \(B=\{0\}\) and \(T=\{0,1,2\}\), so each set is its own witness mask. Start with all sets containing at least two points of \(T\), and replace each of the three two-element subsets of \(T\) by its complement in \(\mathbb Z_{31}\). The retained sets intersect on \(T\); each added set omits only two points and therefore meets every retained set, all of which now have size at least three. The added sets also meet one another. The family still contains \(T\) and has exactly \(4\cdot2^{28}=2^{30}\) members: a three-witness tie, not a counterexample.
