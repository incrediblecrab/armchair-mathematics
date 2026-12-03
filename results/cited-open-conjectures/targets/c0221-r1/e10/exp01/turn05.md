REPORT:

**No counterexample: the fifth-column coupling does not increase formal rank.** For \(G(3,5)\), ordered residues \((0,0,1,2,1)\), multidegree \((8,8)\), and antisymmetry under \((12)\), the classical and formal harmonic dimensions are exactly **51 in each row-swap eigenspace**.

| Row-swap sign | Target dimension | Exact classical rank | Ranks at \(q=1,2,3\bmod 65537\) | Exact formal rank |
|---|---:|---:|---:|---:|
| \(+\) | 731 | 680 | 680, 680, 680 | 680 |
| \(-\) | 732 | 681 | 681, 681, 681 | 681 |

Each matrix had 768 order-three, 225 order-six, and 24 order-nine slots. Order twelve had no antisymmetric source: both first columns would be empty.

**What happened to the eight relations.** In each sign, their fifth-column contributions had rank eight modulo the image of the higher-level slots alone. But after including the other level-zero slots, all eight gap columns were dependent. For a basis of the full classical relation space—337 relations in \(+\), 336 in \(-\)—every \(Lk\) was nonzero, yet every \(Lk\) reduced to zero modulo the full classical image, where the slot matrix is \(C+qL\). Thus none gave a first-order obstruction.

**Exact formal certificate.** Split further by the sign of \((35)\) and by row-\(\mathrm{GL}_2\) type \((16-h,h)\), \(0\le h\le8\). For a source monomial \(B\), put \(u_j=(|B_j|-\rho_j)/3\) and scale by
\[
S(B)=\prod_j\prod_{a=0}^{u_j-1}(1+q(\rho_j+3a)),
\]
using inverse scaling on the target. Order-three slots then become constant. After quotienting by their image, an order-six column has the form \(\sum_t v_t/(1+tq)\), with \(t=3+|B_j|\). Higher formal slots follow by commutators; all feasible orders were retained for the exact classical rank.

For projected classical rank \(r\), clearing denominators gives each nonzero column degree at most \(\#\{t:v_t\ne0\}-1\). Summing the largest \(r+1\) such bounds gives a degree bound \(D\) for **every** \((r+1)\)-minor. Where dimensions alone did not suffice, exact rational elimination at \(q=1,\ldots,D+1\) gave rank \(r\) throughout. The evaluation counts, in increasing \(h\) with zero meaning no evaluations needed, were \((0,35,70,97,99,95,69,0,0)\) for \((35)=+\) and \((0,0,50,76,90,81,73,0,0)\) for \((35)=-\). Thus every oversized minor vanishes identically; specialization at zero supplies the matching lower bound.

This rules out the proposed sector for formal \(q\), not just for the three sampled values. It does not settle the general conjecture.
