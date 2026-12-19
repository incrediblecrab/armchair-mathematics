REPORT:

**The hypothesis is certified.** For every finite \(K_4\)-free graph,
\[
\frac{9s^+(A)}{n^2}\ \le\ \operatorname{tr}f(3A/n)\ \le\ 4.
\]
Thus **(3) holds whenever \(\omega=3\)**. The constant is sharp: \(K_{a,a,a}\) has \(n=3a\) and \(s^+=4a^2\). There is no counterexample from this hypothesis. The certificate does not settle \(\omega\ge4\).

**Exact computational result.** I found three rational flag Gram matrices, of orders \(10,113,104\) and ranks \(5,3,5\). Of the **6,431** unlabeled \(K_4\)-free eight-slot graphs, exactly 10 had zero residual: the complete multipartite graphs with at most three parts. The other 6,421 had residual at least
\[
\boxed{\frac{3703103893}{281857228800}>0}.
\]
An independent verifier decoded the matrices, recomputed the cycle counts by a path recurrence, and checked every \(K_4\)-free extension of every seven-vertex atlas representative. This gave 69,312 rows before isomorphism reduction: 23 zero, 69,289 strictly positive, and the same exact minimum. An eight-slot graph attaining that minimum has edge mask \(211837157\) in the convention below.

### What the residual certifies

Write \(d_k(H)\) for the probability that a uniformly chosen ordered tuple of \(k\) **distinct slots** of \(H\) contains the cycle edges in tuple order. For \(k=2\), test just one edge. Expanding the given polynomial gives the coefficients of \(d_2,\ldots,d_8\):
\[
\alpha=(9,\ 30,\ -279/5,\ -135,\ 1296/5,\ 729/5,\ -1458/5).
\]

Use three flag blocks: \(U\) has no roots and four private slots; \(N,E\) have two ordered roots, respectively a nonedge or an edge, and three private slots. Define \(\Gamma_b(H)\) as follows:

- For \(U\), average \(Q_U[i,j]\) over all \(\binom84=70\) choices of the first private half, using the complementary half for the second flag.
- For \(N,E\), average over all \(8\cdot7\binom63=1120\) choices of the ordered roots and first private half. Use \(Q_b[i,j]\) when the roots have the required type and zero otherwise. **The denominator is 1120 for each block**, not the number of matching choices.

The exhaustive check was
\[
R(H)=4-\sum_{k=2}^8\alpha_k d_k(H)-\Gamma_U(H)-\Gamma_N(H)-\Gamma_E(H)\ \ge 0.
\]
A common denominator for all residuals was \(351111885948872294400\).

Now draw the eight **host vertices independently with replacement** and form the graph \(H\) on their eight slot indices. Then \(\mathbb E\,d_k(H)=\operatorname{tr}(A^k)/n^k\), including \(k=2\). Conditional on the host roots, the two private halves are independent with the same flag probability vector \(p\). Their expected Gram contribution is \(p^\mathsf TQ_bp\ge0\), multiplied by the root-type indicator. This remains true when two slots receive the same host vertex. Taking expectations of the residual proves the trace bound for every \(n\), not just \(n=8\).

For the scalar step, Wilf's bound and \(|\lambda_i|\le\rho(A)\) put \(y=3\lambda_i/n\) in \([-2,2]\). On the negative half, writing \(x=-y\) gives
\[
g(-x)=45+x(40+4x-7x^2-2x^3)\ge45+x(40-18x)\ge45.
\]
On \(0\le y\le2\), the exact identity
\[
45(f(y)-y^2)=y^3(2-y)
\left[(y-7/4)^2(2y^2+8y+63/8)+y/16+113/128\right]
\]
is nonnegative. Thus \(f(y)\ge\max(y,0)^2\), as required. For \(\omega=2\), the sharper required bound \(s^+\le n^2/4\) follows separately: triangle-freeness gives \(\sum_{\lambda<0}|\lambda|^3=\sum_{\lambda>0}\lambda^3\ge\rho^3\), so \(s^-\ge\rho^2\) and \(s^+\le2m-(2m/n)^2\le n^2/4\).

### Explicit rational certificate

The following specifies the ordered bases and all matrix entries without an SDP solver. For \(i<j\), edge \(ij\) has bit value \(2^{\binom j2+i}\). The name of a flag is its **least edge mask** under permutations of its private slots, fixing each root individually. The ordered basis is the increasing sequence of distinct names of all \(K_4\)-free flags of the specified type: four vertices for \(U\), five for \(N,E\), with roots \(0,1\) for the latter two. All indices below are zero-based.

The sparse vector \(v\) counts private color words on the balanced three-color template, fixing root colors to \((0,0)\) for \(N\) and \((0,1)\) for \(E\).

| Block | Nonzero `index:count` entries of \(v\) | Pivot | Order | Exact rank |
|---|---|---:|---:|---:|
| \(U\) | `0:3 4:24 8:18 9:36` | 9 | 10 | 5 |
| \(N\) | `0:1 49:2 63:6 96:6 99:6 109:6` | 63 | 113 | 3 |
| \(E\) | `19:1 34:1 46:1 73:3 74:3 83:3 85:3 90:3 91:3 103:6` | 103 | 104 | 5 |

For each block the matrix is
\[
Q=YY^\mathsf T+\sum_{(c,z)}c\,zz^\mathsf T.
\]
The following are the rows of the two-column factor \(Y\), in basis order. Divide a displayed pair at index \(i\) by \(1048576\) if \(v_i>0\), and by \(32\) otherwise. At the pivot `*`, set \(Y_p=-\sum_{i\ne p}v_iY_i/v_p\).

```text
U
-768999,-230098 -24,17 -14,1 20,-23 1154346,-1042642 -3,30 -1,10 32,-26 -1286448,1291336 *

N
619179,1689907 10,38 41,45 3,49 -25,40 16,-7 -84,-22 -3,-6 -10,12 -33,-6
30,31 -15,17 70,41 -10,20 -51,-28 3,39 -56,-27 123,68 49,9 -103,-86
-47,-37 0,54 -76,-61 40,-26 -26,-14 -74,-130 -30,2 -70,-33 -6,52 -14,-13
-33,-48 -11,-39 -126,-52 131,95 7,-1 -129,-133 24,-1 13,-8 -17,-83 40,30
8,-23 56,51 2,-21 -45,2 62,10 -51,-22 130,29 19,29 -6,-11 -2226270,-6810082
51,2 -87,-26 41,33 -32,-49 -74,-106 -14,10 -125,-86 66,-6 5,-17 -42,-31
61,38 -16,18 101,82 * -39,-3 -43,-7 13,41 -85,-4 4,30 -67,-32
98,53 -12,20 1,15 -79,-63 62,37 -31,-46 -17,-11 -104,-29 -21,-52 -122,-16
76,48 -7,12 172,55 5,36 12,-23 -72,-17 80,25 -76,-6 9,8 -68,-5
135,30 -46,12 14,14 -31,-26 116,29 46,32 664515,-1085030 -16,-28 163,19 204592,1534895
39,71 4,59 47,-14 15,7 50,31 36,44 50,16 21,-11 -39,-10 298282,1095015
115,65 128,56 30,67

E
38,8 38,5 58,53 -124,-6 16,-2 97,3 -91,-20 86,59 -82,-3 -212,-33
-9,-5 41,71 37,18 -65,-16 89,35 120,-7 -58,-72 72,8 -140,-39 511039,-985233
91,-8 -96,-35 148,89 -12,23 -81,-103 27,49 73,11 2,-14 -68,-40 73,33
141,15 6,-149 95,-45 -135,-23 1337011,3839989 -53,51 -51,-25 94,65 114,71 124,13
-34,5 143,28 153,13 -9,-79 105,2 -58,-60 -3213009,-2592293 -104,-17 -65,50 -147,-23
-329,-88 -14,31 -23,5 -178,-76 -50,-24 -259,-152 45,32 107,39 -41,-38 -37,-74
16,72 110,23 -3,-56 -15,-85 14,35 104,16 82,-56 4,-98 -118,27 -117,-9
-210,-81 23,1 75,-5 -336727,-1669675 -987303,-4585645 77,69 106,89 91,34 -6,46 -38,27
-37,49 -59,-9 46,55 1718808,413725 172,24 -749473,-3129227 -21,51 23,27 -18,29 -36,74
835297,3252207 -824605,-1847553 29,-14 71,100 0,47 -99,-2 84,88 72,42 -2,-13 56,15
-159,-49 60,123 138,148 *
```

The additional rank-one terms are `block  c  index:value...`; unlisted coordinates of \(z\) are zero.

```text
U  1898720983453/1899956092796928      0:12 4:3 9:-3
U  314323883053337/313492755311493120  0:12 9:-1
U  52432042147733/52248792551915520    4:3 8:2 9:-3
U  156622503643601/156746377655746560  0:12 8:2 9:-2
U  28509430587041/28499341391953920    4:3 9:-2
N  1624958080657/1632774767247360      0:6 49:3 63:-2
E  4331927362039/4354066045992960      19:6 74:2 103:-2
E  144988834583/145135534866432        74:2 85:2 103:-2
E  25762097909423/26124396275957760    73:2 83:2 103:-2
```

Every \(c\) is strictly positive, so these factorizations are exact PSD certificates. Each listed \(z\) satisfies \(v^\mathsf Tz=0\), and the pivot rule gives \(v^\mathsf TY=0\); hence \(Qv=0\) exactly in all three blocks. The common Gram-entry denominator is \(313492755311493120\). No floating-point eigenvalue or optimization tolerance enters the residual check.
