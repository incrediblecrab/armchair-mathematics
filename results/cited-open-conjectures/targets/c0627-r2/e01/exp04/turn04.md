REPORT:

**Neither tagged-rectangle family can give a counterexample.** For every dyadic \(q\ge4\), every rank-five candidate of length \(10q-5\) has a \(5q\)-term zero sum. In the kernel-rank-three family, every candidate with odd \(t\ge5\) has a \((t+2)q\)-term zero sum. This rules out the hypothesis, not counterexamples outside these families.

The exact computation used only the **big fibers**. Write \(h=q/2\), \(U=hu\), \(V=hv\), and identify the kernel’s two-torsion with \(\mathbb F_2^d\). For each big fiber, the following sets of kernel sums are guaranteed attainable:

| Fiber size | Deficit 0: take \(2q\) | Deficit 1: take \(q\) | Deficit 2: take none |
|---|---|---|---|
| \(3q-2\) | \(\{0\}\) | \(\{U,V,U+V\}\) | \(\{0\}\) |
| \(3q-1\) | \(\{0,U,V\}\) | \(\{U,V,U+V\}\) | \(\{0\}\) |

These inclusions hold for every allowed capacity tuple \((a,b,c,e)\), in corner order \(0,u,v,u+v\). At least three capacities are at least \(h\); taking \(h\) terms from each of two of those corners gives the deficit-one entries. For deficit zero, take \(q\) terms from each horizontal row. The \(v\)-coefficient is then \(q\), and the \(u\)-coefficient ranges over every integer in \([2q-a-c,b+e]\). This interval contains \(q\), and for size \(3q-1\) it contains \(q\) consecutive integers, hence also the residue \(h\). Exchanging rows and columns gives \(V\).

Starting with \(S_0=\{0\}\) and all other layers empty, the computation updated \(S'_j=\bigcup_{\ell=0}^j(S_{j-\ell}+R_\ell)\) using the table. It enumerated every ordered pair \(U,V\in\mathbb F_2^d\) independently for each big fiber:

| Kernel rank | Big fiber sizes | Assignments tested | Assignments attaining zero at **every** required deficit |
|---|---|---:|---:|
| 2 | \(3q-2,3q-1\) | 256 | 256 at deficits 0 and 1 |
| 3 | \(3q-2,3q-2,3q-1,3q-1\) | 16,777,216 | 16,777,216 at deficits 0, 1 and 2 |

The small fibers explain why this finite certificate suffices. Give any \(d\) remaining small fibers fresh independent tags in \(C_q^d\). Their \(d(2q-1)\) terms exceed \(D(C_q^{2d})-1=2d(q-1)\), so they contain a nonempty zero sum in the freshly tagged group. The tags force it to take **exactly \(q\)** terms from each participating fiber: a positive multiple of \(q\) cannot be larger in a fiber of size \(2q-1\). Keep those selected terms and remove the participating fibers from consideration. Repeat until only \(m\le d-1\) fibers remain, and skip those \(m\).

The small fibers now contribute zero at deficit \(m\). The computed big-fiber layer supplies zero at deficit \(d-1-m\), giving exactly the required total deficit: one in rank five, two in the larger family. Every original fiber contributes a multiple of \(q\) terms, so the original quotient tags also sum to zero.
