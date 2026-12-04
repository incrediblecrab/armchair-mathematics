REPORT:
No counterexample. Two CHSH-tight pairs force two sign correlations, but in the tested configurations those correlations were compatible with all 140 ray constraints, including all 80 rays of type \(11112\). The hypothesis looks unpromising, though the unrestricted inequality remains open.

**An exact certificate.** Take \(W=\operatorname{diag}(4,3)/5\) and Alice rows
\[
e_1,\quad e_2,\quad (4,3)/5,\quad (4,-3)/5,\quad (5,12)/13.
\]
For signs with \(s_1=1\), in lexicographic tail order with \(-1\) first, use probabilities \(p_s\) given by these counts divided by \(200\):
\[
(3,1,31,1,3,3,32,26,1,2,3,3,1,27,1,62).
\]
Writing \(d_h=\sum_s p_s|s^\top h|\) and \(b_h=\|WU^\top h\|_2\), the exact check gives \(d_h=b_h\) on \(e_1\pm e_2,e_3\pm e_4\), and
\[
d_h^2-b_h^2\ \ge\ \frac{23949}{13844480}>0
\]
on every other ray. Thus the full LP optimum is exactly \(1\), not merely numerically indistinguishable from it. In the paper’s definitions, take those four pair rays as the columns of \(M\), in \(+,-,+,-\) order, and Bob rows \((4,3)/5,(4,-3)/5,e_1,e_2\). Then \(U^\top MV=\operatorname{diag}(16/5,12/5)\), so its squared Frobenius norm is \(16\); all 16 classical scores \(\|M^\top s\|_1\) equal \(4\). This is equality, not a violation.

**The fifth direction and perturbations.** For \(W=\operatorname{diag}(a,b)\), \(a,b>0\), \(a^2+b^2=1\), exact interpolation certificates gave optimum \(1\) for the first four rows \(e_1,e_2,(a,b),(a,-b)\), **every** unit fifth row, and the continuous tilt range \(256/16383\le b/a\le4/3\). In a separate exact sweep, all 540 perturbed and all 540 unrestricted five-angle samples had full LP optimum **strictly below** \(1\); in every case a single CHSH pair was exactly optimal.

One exclusion also covers the **Frobenius norm itself**, rather than a fixed projection \(W\): for planar unit Alice rows independently within Euclidean distance \(1/2048\) of the respective rows
\[
(65,0)/65,\quad(0,65)/65,\quad(52,39)/65,\quad(60,-25)/65,\quad(33,-56)/65,
\]
an exact cover of the entire trace-one disk \(WW^\top\succeq0\) verified Eq. (20) for every real \(5\times m\) matrix and all unit Bob vectors. These exclusions leave other five-row configurations untested.
