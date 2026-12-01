REPORT:

**The first-order separation problem is infeasible for all four pairs.** At \(n=3,\ \sigma=1\), every functional \(L\) nonnegative on the Schur semiring with \(L(F_k(1))=0\) satisfies \(L(F'_k(1))\ge 0\), for each \(k=4,5,6,7\). Thus the proposed derivative test produces no counterexample. It does not rule out higher-order escape or failure farther from \(\tau=1\).

I enumerated all degree-\((k+2)\) products of normalized Schurs and Schur cover differences. I computed \(F'_k(1)\) by eliminating the top two shapes from \(g_k g_2\) using \(g_{k+1}g_1\) and \(g_{k+2}\), applying the determinant shift for the lower partition, and differentiating **after normalization** at \(\mathbf1_3\).

The exact certificates have the form \(B_k=F'_k(1)+c_kF_k(1)\). Although the product count grows from 106 to 903, products of **at most two factors** suffice in every certificate.

| \(k\) | Products enumerated | \(c_k\) |
|---:|---:|---:|
| 4 | 106 | \(2447/3900\) |
| 5 | 214 | \(123/140\) |
| 6 | 452 | \(313/280\) |
| 7 | 903 | \(1121/840\) |

Write \([u]=s_u/s_u(\mathbf1_3)\) and \([u,v]=[u]-[v]\), with \(420=(4,2,0)\), for example. The following identities were verified in exact rational coordinates:
\[
\begin{aligned}
B_4={}&
 \tfrac{206}{2925}[300,210][111]
 +\tfrac{224}{8775}[210,111]^2
 +\tfrac{106}{585}[330,321],\\[2pt]
B_5={}&
 \tfrac4{175}[200,110][311,221]
 +\tfrac8{105}[210,111][220,211]
 +\tfrac2{35}[111][400,310]
 +\tfrac{12}{35}[430,421],\\[2pt]
B_6={}&
 \tfrac1{10}[100][430,421]
 +\tfrac{43}{1470}[200,110][411,321]
 +\tfrac{64}{3675}[200,110][321,222]\\
&+\tfrac16[210,111][320,311]
 +\tfrac{59}{1400}[111][500,410]
 +\tfrac{49}{120}[530,521],\\[2pt]
B_7={}&
 \tfrac{3753457}{7026120}[100][530,521]
 +\tfrac{156889}{12295710}[200,110][511,421]
 +\tfrac{3912247}{12295710}[200,110][430,421]\\
&+\tfrac{800776}{11066139}[300,210][411,321]
 +\tfrac{1870093}{8197140}[210,111][420,411]
 +\tfrac{773723}{442645560}[210,111][222]\\
&+\tfrac{3907651}{221322780}[111][600,510]
 +\tfrac{932884}{6147855}[630,621].
\end{aligned}
\]
Every coefficient is positive and every difference displayed is a dominance cover. Hence \(L(F'_k(1))=L(B_k)\ge0\), contradicting the required \(L(F'_k(1))\le-1\) independently of numerical LP tolerances.
