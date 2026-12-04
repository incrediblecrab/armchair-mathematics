REPORT:

**Both residual-length contradictions hold: \(14>13\) and \(5+b>4\). Thus \(u_{19}(3,4)=H'_{16}(3,4)=21\).** There is no counterexample at this parameter; the general conjecture remains undecided by this computation.

Suppose 22 distinct points \(Z\) lie in the finite base locus of 19 independent cubics. Then \(H_Z(3)\le35-19=16\). Write \(h_Z=\Delta H_Z\). If \(h_Z(3)\le3\), Corollary 2.12 bounds the subsequent entries by \(2,1,0\), giving \(|Z|\le19\). Thus \(h_Z(3)\ge4\), \(H_Z(2)\le12\), and at least three independent quadrics vanish on \(Z\).

**The linkage calculation does not require a reduced residual.** In both complete intersections \(X\) below, the Artinian reduction has socle degree 6. For linked schemes \(T,Y\subset X\), its perfect pairing gives \(h_Y(i)=h_X(i)-h_T(6-i)\). Indeed, the reduced ideal of \(Y\) here means its image after Artinian reduction: it annihilates the image of the ideal of \(T\), and equals that annihilator by dimension, since local Gorenstein duality gives \(\deg Y+\deg T=\deg X\). Consequently
\[
H_Y(2)=H_X(2)-\deg T+H_T(3).
\]
Exact jet-evaluation ranks independently checked this identity on both CI types, including a length-14 residual with six double points.

1. **Two coprime quadrics.** Since the cubic base locus is finite, two kernel cubics complete the quadrics to a \((2,2,3,3)\) regular sequence. Linking \(T=Z\) gives \(\deg Y=36-22=14\) and \(H_Y(2)\le13-22+16=7\).
2. **No coprime pair.** Fix one nonzero quadric. Every quadric in the space is divisible by one of its irreducible factors. A vector space over an infinite field is not a finite union of proper subspaces, so one factor divides them all; independence forces it to be linear, say \(L\). The complementary linear forms cut out at most a line. Hence there are \(b\le3\) points off \(V(L)\): four would force every cubic to contain that line. Quadrics interpolate these \(b\) points independently, so cubics \(LQ\) supply all \(b\) evaluation coordinates while vanishing on \(T=Z\cap V(L)\). Thus \(H_T(3)=H_Z(3)-b\). Three restricted cubics cut out a \((3,3,3)\) CI in \(V(L)\), giving \(\deg Y=5+b\) and \(H_Y(2)\le10-(22-b)+(16-b)=4\).

The exact profile enumeration gave these **length upper bounds**, grouped by \(e=h_Y(1)\):

| CI type | \(H_Y(2)\) cap | \(e=0\) | \(e=1\) | \(e=2\) | \(e=3\) | \(e=4\) |
|---|---:|---:|---:|---:|---:|---:|
| \((2,2,3,3)\) | 7 | 1 | 3 | 9 | 13 | 8 |
| \((3,3,3)\) | 4 | 1 | 3 | 4 | 4 | — |

These bounds cover arbitrary residual schemes, not just sampled examples. After cutting by a hyperplane missing \(X\), the CI equations make the ideal through degree three Artinian. Its cubic part therefore contains a regular sequence of \(e\) cubics after eliminating linear relations. The enumeration used the CI coefficient bounds and strict Macaulay growth from degree two onward (Corollary 2.12). In the closest case, \(e=3\) and \(H_Y(2)\le7\) give \(h_Y(2)\le3\); the largest permitted tail is \(3,2,1\), one short of length 14.

For attainment, choose \(\lambda\notin\{0,1\}\), put \(P(t)=t(t-x_0)(t-\lambda x_0)\), and take
\[
W=x_1S(4)_2+\langle P(x_2),P(x_3),P(x_4),x_2(x_2-x_0)x_3\rangle .
\]
The four displayed cubics remain independent modulo \(x_1\), so \(\dim W=19\). There are no points at infinity. In the chart \(x_0=1\), the choices \(x_2=0,1\) give 18 points and \(x_2=\lambda\) forces \(x_3=0\), giving three more. The computed 16th allowed tuple is \((0,2,1,0,0)\), so the count is exactly \(2\cdot9+3=H'_{16}(3,4)\).
