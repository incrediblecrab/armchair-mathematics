REPORT:
**No common-axis tuple at \(p=41\) fits the 40-direction nonaxial budget.** The last four budgets fail before any shear is chosen. Moreover, Lemmas 7.2–7.3 of the supplied paper imply a stronger general conclusion: **every nonplanar set of \(p\) points determines at least \(p+2\) directions.**

**Exact computation.** For \(k=3,\ldots,10\), the common-axis capacity screen through \(d=9\) (through \(10\) for \(k=9\)), followed by the Kneser layer screen, left respectively \(142,65,100,9,0,0,0,0\) budgets. Extending the capacity computation left only the four below, all on the axis \(A=\{0,1,-1\}\). The \(p=37\) control reproduced the full difference-direction set, both before and after the shear \((3,7)\): one axial direction, \(13+13\) occupied nonaxial directions, and \(12\) external directions, totaling **39**.

On the surviving axis, after marking one off-axis point as \((0,1)\), the **only** possible second point at \(d=3\) was \((0,-1)\). Both axis stabilizers, \(x\mapsto\pm x\), preserve this height pair. Put the largest section on the infinite quotient ray. A doubled small section at finite ray \(b\) then forces both mixed rays \(b\pm h/s\) for every height \(h\) of the large section, for some \(s\ne0\). Thus each doubled section requires a distinct center of at least four opposite pairs in the finite quotient support \(T\).

| Budget (\(3^j\) means \(j\) entries equal to 3) | Maximum \(\lvert T\rvert\) | Centers required | Maximum centers found |
|---|---:|---:|---:|
| \((3^8,14)\) | 10 | 7 | 2 |
| \((3^8,15)\) | 9 | 8 | 1 |
| \((3^7,4,14)\) | 9 | 6 | 1 |
| \((3^7,5,14)\) | 8 | 4 | 0 |

The center enumeration fixed one center at \(0\) and one pair at \(\pm1\). At size 9, all 969 normalized sets had just one center; at size 10, exactly 30,936 had one and 72 had two. Size 8 cannot contain a center and four opposite pairs. These are forced **nonempty** mixed-direction buckets, so no axial shear or overlap of slopes can rescue a tuple. No counterexample candidate survived.

**Why the paper’s lemmas give the general bound.** Translate a nonplanar \(p\)-point set \(S\) to contain \(0\), so it spans \(\mathbb F_p^3\). Let \(F=M_{S,r}\) be its first nonzero moment polynomial; Lemma 7.2 gives \(1\le r\le p-2\). Let \(G(X)=\prod_v(v\cdot X)\), taking one representative of each determined direction, and write \(d=\deg G\). Whenever \(G(u)\ne0\), the \(p\) projections \(s\cdot u\) are distinct and hence run through \(\mathbb F_p\). Thus \(F(u)=\sum_{t\in\mathbb F_p}t^r=0\). Consequently \(FG\) is a **nonzero polynomial vanishing at every rational projective point**.

By the projective vanishing ideal (7.17), \(r+d\ge p+1\) and
\[
FG=\det(X^{[p]},X,U),\qquad \deg U=r+d-p-1.
\]
If \(d\le p+1\), then \(\deg U\le r\). For every determined \(v\), restrict this identity to \(X=Ya+Zb\), where \(a,b\) form a rational basis of \(v^\perp\). Since \(v\cdot X\mid G\), the restriction gives
\[
0=(Y^pZ-Z^pY)\det(a,b,U(Ya+Zb)).
\]
The first factor is not the zero polynomial, so \(v\cdot X\mid v\cdot U\). This holds for every pair direction of \(S\), exactly the hypothesis of Lemma 7.3. That lemma gives \(U=qX\), making the determinant identically zero, contrary to \(FG\ne0\). Hence \(d\ge p+2\). The 39-direction example at \(p=37\) attains this stronger bound.
