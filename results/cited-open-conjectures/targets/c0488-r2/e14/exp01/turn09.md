REPORT:

**The hypothesis holds: a reduced 101-point set \(T\subset\mathbb P^4\) with finite quartic base and unique cubic \(LQ\) has \(H_T(4)\ge51\).** The 17th tuple in \(\Omega'(4,4)\) is \((1,2,1,0,0)\), giving \(H'_{17}=100\). A counterexample at \(r=20\) would need \(H_T(4)\le70-20=50\). The computation excludes this branch, not the full conjecture.

The point-partition test **alone did not suffice**. Even with zero points on \(V(L,Q)\), both factor orders admitted a numerical profile with \(|U|=20\), \(|B|=81\), \(H_T(4)=50\), and \(h_C=(1,4,7,9,9,6,3,1)\). This was a profile, not a point construction.

The decisive test used both factor orders in the **same Artinian reduction** \(A\). Write \(t=h_A=\Delta H_T\), and let \(s\) denote a degree shift. Since \(LQ=0\) in \(A\), the multiplication exact sequences require
\[
t=x+s y=z+s^2w,\qquad w\le x,\quad y\le z
\]
degreewise. Here \(x,z\) are the profiles of \(A/(L),A/(Q)\), and \(y,w\) those of \(A/\operatorname{ann}(L),A/\operatorname{ann}(Q)\). These inequalities do not assume the geometric components are disjoint or that \(Q\) is irreducible.

| Exact enumeration | \(H_T(4)=47\) | 48 | 49 | 50 |
|---|---:|---:|---:|---:|
| Length-101 target profiles \(t\) | 7 | 65 | 229 | 310 |
| Assignments \((t,x,y,w,z)\) passing both orders | 0 | 0 | 4 | 573 |
| Assignments after shortening the ternary links | 0 | 0 | 0 | 9 |
| Assignments after the forced-product test | 0 | 0 | 0 | 0 |

For reproducibility, the target enumeration starts with \(t=(1,4,10,19,\ldots)\); no rank below 47 survives. The complete-intersection degrees are \((3,4,4,4)\) for \(t\), \((4,4,4)\) for \(x,w\), and \((2,4,4,4)\) for \(y,z\). For each degree list \(\mathbf d\), form \(p_i=[s^i]\prod_{d\in\mathbf d}(1+\cdots+s^{d-1})\). Enumerate \(0\le h_i\le p_i\), requiring Macaulay growth for both \(h\) and the reversed sequence \(p-h\), strictly at positive entries from degree three onward by Corollary 2.12. For each ternary side with an equation of least degree \(e<4\), repeat with \((e,4,4)\).

**The final nine assignments have one common obstruction.** Their linear trace \(x\) is always \((1,3,6,10,7,7,5,j)\), with \(j=1\) twice and \(j=2\) seven times. Its ideal has an 8-dimensional space of ternary quartics. The corresponding \(\mathbb P^7\) meets the dimension-11 locus of products \(\ell G\) of a linear form and a cubic in \(\mathbb P^{14}\). Neither factor is itself in the ideal, since there is no equation below degree four.

For either \(j\), the \((4,4)\) and \((3,4,4)\) link tests give a **unique** linear trace/colon pair for \(\ell G\): \((1,2,3,4)\) and \((1,3,6,7,7,5,j)\), respectively. The colon already has value 7 in degree four, so the opposite cubic trace must have value 7 there too. Its cubic colon therefore has degree-one entry zero and profile \((1)\). This forces the cubic trace to be \((1,3,6,9,7,7,5,j)\). Its reflected \((3,4,4)\) residual starts \((1,3-j,1,2)\), violating Macaulay growth: \(2>1^{\langle2\rangle}=1\). Thus neither value of \(j\) is possible.
