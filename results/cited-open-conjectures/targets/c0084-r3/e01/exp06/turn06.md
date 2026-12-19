REPORT:

**Neither proposed family contains a counterexample, for any allowed parameters.** The exact computation supports the §1.2 assertion on these families; it does not settle the assertion in general.

**Corank six.** For \(w=U^mV^nac\), every maximal representative \(x\le w\) of corank six either has \(q_w(x)>0\) or has \(q_w(y)=0\) for **every** \(y\in[x,w]\). I generated six downward cover layers, counted all upward reflection neighbors using the four mirror families, and computed \(q_w(z)=\#\{\text{upward neighbors of }z\}-(\ell(w)-\ell(z))\). Cover chains detected positive defect anywhere above \(x\). The calculation used affine-linear coordinates on 156 parameter classes, treating each exponent below 12 separately and each tail symbolically. Throughout \(m,n\ge12\), each top has 24 maximal corank-six vertices: 14 positive at \(x\), 10 regular throughout \([x,w]\).

**Translations.** For \(w=P^nQ^m\) and \(x=P^jQ^i\), every proper pair already has positive defect at \(x\). Counting mirror images in the exact subword interval gives \(q_w(x)=2(m-i)\) when \(n=0\), and \(q_w(x)\ge2\) when \(n>0\) and \(x\ne w\). These are uniform bounds: the interval’s two parity polygons were certified by block induction, and the mirror counts by integer inequalities on 28 unbounded parity cells.

**Explicit lost-edge check.** Take \(m=0,n=1\), so \(w=acbacbac\), \(\ell(w)=8\), and deleting positions 1–6 gives \(x=ac\). The full interval has 52 elements. The positive vertex \(xb=acb\) has degree 9; its maximal lift \(acbac\) also has degree 9 but is not a reflection neighbor of \(x\). Nevertheless, **\(d_w(x)=10\)**, and of its eight upward reflection neighbors exactly three belong to \(M_J\):

| Neighbor | Left mirror | Length | Degree |
|---|---|---:|---:|
| \(bac\) | \(u-v=0\) | 3 | 9 |
| \(ababc\) | \(v=1\) | 5 | 8 |
| \(cbcba\) | \(u=0\) | 5 | 8 |

Thus the missing edge is genuine, but it hides neither the defect at \(x\) nor the positive defect at the maximal neighbor \(bac\).
