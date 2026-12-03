REPORT:
**The proposed counterexample is ruled out in all three multidegrees.** For the \((2,2)\) four-mark summand of \(G(3,4)\) with ordered residues \((0,1,1,2)\), the classical and formal nullities agree exactly: \(4,1,0\) as \(B\) increases.

| Multidegree | Equation matrix | Rank over \(\mathbb Q\) at \(q=0\) | Rank at \(q=2\bmod 1009\) | Rank over \(\mathbb Q(q)\) |
|---|---:|---:|---:|---:|
| \((9,2,2)\) | \(1098\times168\) | 164 | 164 | 164 |
| \((12,2,2)\) | \(3030\times345\) | 344 | 344 | 344 |
| \((15,2,2)\) | \(6795\times616\) | 616 | 616 | 616 |

The formal ranks follow from **polynomial kernel certificates**, not from the modular ties. I expanded the semistandard bracket products and stacked every feasible positive deletion order divisible by three, keeping all mark contents in the same system. Using divided powers in \(x\) only, the coefficient for deletion \(e\) from column \(j\) is the bracket coefficient times \((y_j\text{-exponent})_{e_y}(z_j\text{-exponent})_{e_z}[1+q(c_j-|e|)]\), with falling factorials.

For the resulting pencil \(A+qC\), classical pivot minors had determinants \(74,111,1006\bmod 1009\), respectively, giving the formal rank lower bounds. For \(B=3\), four polynomial kernel vectors of degrees \(6,5,6,8\) specialized to the identity on zero-based free columns \(155,158,166,167\) in lexicographic \((b,i,j,k,l)\) order. For \(B=4\), a degree-seven vector specialized to \(1\) on free column \(335\). For each vector \(\sum_{s=0}^d g_s q^s\), I verified \(Ag_0=0\), \(Ag_s+Cg_{s-1}=0\) for every \(1\le s\le d\), and \(Cg_d=0\) against **every** equation over \(\mathbb Q\). These independent lifts give the matching upper bounds; for \(B=5\), the classical minor already has full column rank.

Thus every classical cancellation in these three blocks survives the deformation. This supports Conjecture 1.1 in the tested summands without settling it generally.
