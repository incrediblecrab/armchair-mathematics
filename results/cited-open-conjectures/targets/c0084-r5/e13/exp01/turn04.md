REPORT:

**The §1.2 assertion is false in finite type \(F_4\).** Take \(J=\{s_2,s_3\}\), \(w=w_0s_1s_4\), and \(x=123432132432\), where a word \(i_1\cdots i_k\) denotes \(s_{i_1}\cdots s_{i_k}\). Then \(\ell(w)=22\), \(\ell(x)=12\), and \(D_R(x)=D_R(w)=J\), so both endpoints belong to \(M_J\). The base has \(q_w(x)=0\). There are exactly two positive-defect upward reflection neighbors of \(x\) below \(w\); one loses descent \(2\), the other loses descent \(3\). **All four neighbors that belong to \(M_J\) have defect zero.**

Use the simple roots
\[
(\alpha_1,\alpha_2,\alpha_3,\alpha_4)
=(e_2-e_3,\ e_3-e_4,\ e_4,\ (e_1-e_2-e_3-e_4)/2).
\]
A four-digit label gives a root’s coefficients in this basis. The table lists \(x\) and **every** actual product \(h=s_\lambda x\) with \(x<h\le w\). The last column lists every positive root \(\beta\) for which \(s_\beta h\not\le w\); thus \(d_w(h)\) is 24 minus the size of that column.

| \(\lambda\) | \(\ell(h)\) | \(D_R(h)\) | \(q_w(h)\) | Missing labels |
|---|---:|---|---:|---|
| base \(x\) | 12 | 2,3 | 0 | 1231, 1342 |
| 0010 | 13 | 2,3 | 0 | 1221, 1342 |
| 0100 | 13 | 2,3 | 0 | 1231, 1242 |
| 0110 | 15 | 2,3 | 0 | 1121, 1122 |
| 0111 | 13 | 3 | **1** | 1231 |
| 0120 | 15 | 2,3 | 0 | 1111, 1222 |
| 0121 | 15 | 3 | 0 | 1110, 1221 |
| 1120 | 13 | 2 | **1** | 1342 |
| 1220 | 15 | 2 | 0 | 0122, 1242 |
| 1221 | 13 | 2,4 | 0 | 0121, 1231 |
| 1242 | 13 | 1,3 | 0 | 1220, 1342 |

In particular, \(z=s_{1120}x=1232432132432\) is an explicit witness: \(x<z\le w\) and \(d_w(z)=23>22\). Even if the witness itself is required to lie in \(M_J\), \(zs_3\) has length 14, right descents \(\{2,3\}\), and degree 23.

**Reproduction of the interval test.** Here \(w_0=-1\). Since \(s_1,s_4\) commute, \(g\le w\) iff \(s_1s_4\le w_0g\), equivalently iff both \(1\) and \(4\) occur in the support of \(w_0g\). The two corresponding maximal parabolics stabilize \(e_1+e_2\) and \(e_1\), respectively. Thus the exact membership test used for each reflection product is
\[
g(e_1+e_2)\ne-(e_1+e_2)
\quad\text{and}\quad
g(e_1)\ne-e_1.
\]
Independently, subwords of the reduced word \(2132132343213234321323\) for \(w\) gave the same 1,064 interval elements.

**Exchange hypothesis:** strict root-height descent passed in both root-length orientations for all 438 purity-filtered \(B_3\) exchanges and all 22 in \(B_2\times A_1\). Degree preservation failed in exactly three \(B_3\) exchanges, with outside-plane differences \(-2,-1,-1\), all in \(B_2\) planes. The failure is visible in the counterexample itself: for the witness labeled \(1120=e_2+e_4\) losing descent \(3\), the same-intrinsic-length replacement is labeled \(0010=e_4\). The label decreases by the positive plane root \(e_2\), but the degree drops from 23 to 22.
