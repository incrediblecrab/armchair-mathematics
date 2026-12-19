REPORT:

**No counterexample occurs in the tested sector.** For \(G(3,5)\) with ordered residues \((0,0,0,1,2)\), the classical and formal-\(q\) standard-\(S_3\) multiplicities agree for **every** partition of 15 or 18 with three to five parts. Only five of the 207 projected blocks have a classical kernel, and every vector in those kernels lifts.

| Degree | Shape | Rows × columns | Exact classical rank | Classical and formal nullity | Lift-span dimension |
|---:|---|---:|---:|---:|---:|
| 15 | \((13,1,1)\) | \(187\times50\) | 45 | 5 | 22 |
| 15 | \((12,2,1)\) | \(498\times114\) | 110 | 4 | 25 |
| 15 | \((11,3,1)\) | \(875\times175\) | 174 | 1 | 11 |
| 18 | \((16,1,1)\) | \(501\times105\) | 102 | 3 | 24 |
| 18 | \((15,2,1)\) | \(1430\times256\) | 255 | 1 | 14 |

**Matrix construction.** In the six-column flag-minor tableau model, I applied \(6P\) to the residue-selected source. For each source column \(j\) of weight \(w_j\), I substituted \(\mathbf x_j+t\mathbf y\) for \(\mathbf x_j\), extracted \([t^d]\), multiplied by \(1+q(w_j-d)\), and summed over \(j\). The coefficient of \(\mathbf y^\alpha\) is exactly \(D_{q,\alpha}/\alpha!\) for \(|\alpha|=d\). Stacking all positive multiples of three gave a pencil \(A+qB\). Of the 202 blocks not in the table, eight had no source columns; the other 194 had full column rank at zero modulo 65537, which certifies full formal rank.

**Why the five rank ties are decisive here.** Screening at \(q=1,2\) modulo 65537 returned the classical rank in every case; those ties alone are inconclusive. Separately, over \(\mathbb Q\), I chose independent pivot rows \(I\) of \(A\) and defined \(Tx\) by \(A_I Tx=-B_Ix\) with free coordinates zero. Starting from \(\ker A\), I closed its span under \(T\) and verified \(ATx=-Bx\) on **every matrix row** for a basis of each resulting span. Thus each \(z\in\ker A\) has the rational lift \((I-qT)^{-1}z\), regular at zero and specializing to \(z\). This certifies the formal nullities rather than inferring them from the screen.

The proposed failure-to-lift mechanism is **ruled out in these blocks**: all surviving multiplicities have three-part shapes, and none decreases under deformation. This supports Conjecture 1.1 in the specified sector, not in general.
