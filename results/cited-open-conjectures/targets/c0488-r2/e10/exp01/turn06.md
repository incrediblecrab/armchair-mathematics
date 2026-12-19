REPORT:

**The hypothesis holds, sharply:** every length-27 scheme \(Y\) in a finite \((2,4,4,4)\) complete intersection satisfies \(H_Y(5)\ge26\), including nonreduced schemes. This rules out a 101-point counterexample on a quadric at \((d,m,r)=(4,4,20)\). It does not settle the conjecture off quadrics.

**Exact certificate.** Work after Artinian reduction. Write \(h(i)=\dim A_i\), \(H(k)=\sum_{i\le k}h(i)\), and \(g(k)=\sum_{i>k}h(i)\). Enumerating Macaulay growth with the paper’s strict quartic growth from degree 3 gave these necessary length bounds:

| Condition | Minimum length allowed by growth |
|---|---:|
| \(g(4)\ge1\) | 12 |
| \(g(4)\ge2\) | 15 |
| \(g(4)\ge2,\ h(1)=4\) | 17 |
| \(g(5)\ge1\) | 16 |

For example, \(g(4)\ge2\) forces \(h(5)\ge2,\ h(4)\ge3,\ h(3)\ge4,\ h(2)\ge3\), giving the middle two bounds. At length at most 27, \(g(5)\ge2\) forces \(H(3)\le18\); in embedding dimension four it also forces \(h(3)\le7\).

**Hyperplane traces.** First, any quotient in at most three variables with finite quartic base and length at most 27 has \(g(5)\le1\). Otherwise \(H(3)\le18<20\) gives a cubic equation in three variables. Link in a \((3,4,4)\) intersection. Its socle degree is 8, so the residual has length at least \(48-27=21\) and \(H(2)\le10-2=8\), hence at least two independent quadrics. If coprime, they give length at most \(2\cdot2\cdot4=16\). If they share a linear factor, the trace has length at most \(4^2=16\), and the colon has two independent linear equations, hence length at most 4. Both bounds contradict 21.

Now suppose \(A\) is a failing length-27 quotient in four variables; by the preceding argument its embedding dimension is four. For every nonzero linear form \(L\), put \(C=A/(L)\) and \(B=A/\operatorname{Ann}_A(L)\). The exact sequence gives
\[
27=\ell(C)+\ell(B),\qquad g_A(5)=g_C(5)+g_B(4).
\]
If \(g_C(5)=1\), the table forces total length at least \(16+12=28\). Thus **every** hyperplane trace has \(g_C(5)=0\), \(g_B(4)\ge2\), and \(\ell(C)\le12\).

**The two cubic-base cases both contradict failure.**

1. If \(A\) admits a \((2,3,3,4)\) link, its residual \(Z\) has length \(72-27=45\) and \(H_Z(2)\le14-2=12\), hence at least three independent quadrics. If all share a linear factor, the trace is bounded by the remaining \((3,3,4)\) equations and the colon by three independent linear equations: \(45\le36+4\), impossible. Otherwise choose a second quadric coprime to the linking quadric. Extend the pair to a \((2,2,3,4)\) link: the original quadric and two cubics already have height three, and the quartics have empty projective base. The new residual has length \(48-45=3\). But the third independent quadric gives it a nonzero layer in degree \(7-2=5\) by socle duality, requiring length at least 6.
2. Without such a link, the cubics have a common integral curve in \(\mathbb P^3\); otherwise two cubics could extend the given quadric to height three. The curve is planar: a nonplanar integral curve has cubic Hilbert value at least 10, whereas \(h_A(3)\le7\). Cut by a plane containing the curve. Then \(h_C(3)\ge4\), so \(h_C(2)\ge3\) and \(\ell(C)\ge1+3+3+4=11\). Thus \(\ell(B)\le16\). Since \(g_B(4)\ge2\), the table gives \(\ell(B)\ge15\) and \(h_B(1)<4\). Some nonzero linear form \(L'\) therefore kills \(B\), so \(A/(L')\) surjects onto \(B\). This forces a trace of length at least 15, contradicting the universal cap of 12. No reducedness assumption enters the cut.

**Sharpness and the paper’s bound.** Over \(\overline{\mathbb F}_{101}\), use the affine grid \(X=\{0,1\}\times\{0,1,2,3\}^3\), embedded as \([1:u:i:j:k]\). Take the points with \(k=0\) and either \(u=0\) or \(j\le2\), then remove \((1,3,2,0)\). The resulting 27 points have exact evaluation ranks \(1,4,9,16,22,26,27\) in degrees 0 through 6. Their 101-point complement has quartic rank **51**. More generally, linkage gives \(H_T(4)=52-g_Y(5)\ge51\) for any such 101-point set on a quadric with finite quartic base. That leaves at most \(70-51=19\) independent quartics, one short of the required 20. The paper’s 17th tuple is \((1,2,1,0,0)\), giving **100**, not 101.
