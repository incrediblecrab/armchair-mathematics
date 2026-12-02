REPORT:

**No counterexample occurs at the selected fractional vertex.** Over its entire rank-six boundary cone, the exact minimum of \(F(1)=c^\nu_{\lambda,\mu}\) when that vertex is fractional is **5**, not 3. This rules out the hypothesis for this tight set, without a size cutoff. It does not rule out other tight sets.

The computation found exactly two minimal fractional generators, both attaining the minimum:

| Generator | \(\lambda\) | \(\mu\) | \(\nu\) | \(F(1)\) |
|---|---|---|---|---:|
| 0 | \((4,3,2,1,0,0)\) | \((3,2,0,0,0,0)\) | \((5,4,3,2,1,0)\) | 5 |
| 1 | \((5,4,3,2,1,0)\) | \((3,3,0,0,0,0)\) | \((6,5,4,3,2,1)\) | 5 |

The counts are independently checkable: each skew diagram has one cell in each occupied row and column. Its LR tableaux are precisely the ballot words of the indicated content, giving \(\binom52-\binom51=5\) and \(\binom63-\binom62=5\).

**Certificate that the generators exhaust the fractional cases.** Normalize \(\lambda_6=\mu_6=0\), and write \(L_i=\lambda_i-\lambda_{i+1}\). In row order, the selected vertex has LR letter multiplicities
\[
(p+q),\quad(r,p),\quad(0,q+r,g),\quad(w+z,0,0,h),\quad
(x,z,0,0,k),\quad(0,t,0,0,0,0).
\]
The nine zero off-diagonal entries and the tight ballot inequality comparing ones through row 2 with twos through row 3 give ten tight rhombi. Their interior-coordinate determinant has absolute value 2. Substitution into all hive and partition inequalities gives exactly
\[
p\ge g\ge h\ge k\ge0,\quad q,r,x,z,w\ge0,\quad 0\le t\le w+x,
\]
\[
L_1\ge r,\quad L_2\ge q,\quad L_3\ge w+z,\quad L_4\ge x,\quad L_5\ge\max(0,t-x).
\]

The boundary parameter map also has determinant of absolute value 2. Its fractional coset has \(p,q,r,x,z,w\in\mathbb Z+\tfrac12\), with all other parameters integral. For any feasible point in this coset, set \(b=1\) if \(t=w+x\), and \(b=0\) otherwise. Subtract the generator with all six half-integral parameters equal to \(\tfrac12\), \(g=h=k=0\), \(t=b\), and \(L=(1,1,1,1,b)\). The displayed inequalities show that the remainder is a **feasible integral hive**. Translating the five integer hives of generator \(b\) by this remainder gives five distinct integer hives at the original boundary.

Thus no fractional case in this cone qualifies for an \(F(2)\) test. The result is consistent with the conjecture, not a proof of it.
