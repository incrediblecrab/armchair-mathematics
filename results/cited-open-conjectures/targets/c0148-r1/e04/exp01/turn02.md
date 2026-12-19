REPORT:
No counterexample exists for \(1\le |\mu|\le12\) and \(k\in\{-1,-2,-3\}\). After excluding hooks, partitions with at most two columns, and the three shapes certified in the research log, the sweep covered **165 partitions and 495 specializations**. Every division by \((q-1)^{|\mu|}\) had zero remainder. The hypothesis of a negative coefficient below the leading shape is ruled out in this range; Wilson’s general conjecture remains open.

| \(m=-k\) | Vanishing leading Schur coefficients | Nonzero Schur polynomials | Positive scalar coefficients | Negative scalar coefficients |
|---:|---:|---:|---:|---:|
| 1 | 138 | 1,862 | 35,189 | 0 |
| 2 | 81 | 3,499 | 127,831 | 0 |
| 3 | 42 | 4,099 | 225,578 | 0 |

For an explicit resonance, take \(\mu=(5,4,2,1)\) and \(m=1\). The leading coefficient vanishes: the bottom-left cell has \(\operatorname{arm}=\operatorname{leg}+1=4\), so its factor in (1.1) is zero. The unique dominance-maximal surviving shape is \(\lambda=(4,3,2,2,1)\), with exact coefficient
\[
[s_\lambda]\frac{q^{23}J_{(5,4,2,1)}(x;q,q^{-1})}{(q-1)^{12}}
=q^{11}(1+q)^6.
\]

The signs were certified over the integers, not inferred from centered residues. For each size \(n\), I orthogonalized the Schur basis using (2.1) at generic finite-field points, multiplied by (1.1), and interpolated **before** specializing. Equation (2.5) gives the bidegree bounds \(D=\sum_c\operatorname{arm}(c)\) and \(B=\sum_c(\operatorname{leg}(c)+1)\). It also bounds each integer \([q^at^bs_\lambda]J_\mu\) in absolute value by \(2^n(n!)^2\): Vandermonde extraction in \(n\) variables has at most \(n!\) terms, each with at most \(n!\) unsigned fillings and \(2^n\) sign choices. I used CRT until the modulus exceeded twice that bound, then substituted \(t=q^{-m}\), shifted by \(q^{mB}\), and divided and scanned every Schur coefficient exactly.
