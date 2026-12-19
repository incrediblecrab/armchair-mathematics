REPORT:

No counterexample. For each \(k=3,5,7\), the smallest value of \(\min_{w\ge0,\;w(V)=1}\alpha_w(G)=1/\chi_f(G)\) was **\(11/28\) for \(A^k\)** and **\(5/13\) for \((AB)^k\)**. Thus the largest fractional chromatic number found was \(13/5<8/3\). The closest case still clears the required marginal by \(5/13-3/8=1/104\).

The census used 138 patches and 787 oriented layouts. For each \(k\), it covered 788 planar single-patch layout choices and 310,865 planar alternating choices, including the planar twisted matches and counting isomorphic repetitions. Closure did sometimes matter: one repeated patch gave \(13/33\) for three copies but \(2/5\) for five or seven. The hypothesis that closure can lower the marginal is supported; the hypothesis that it lowers it **below \(3/8\)** is ruled out for this census.

**Rebuildable minimum.** Let \(A\) be the cube on \(0,\ldots,7\) with edges at bitwise XOR \(1,2,4\). Delete \(0,1\); use left ports \((2,3)\) and right ports \((4,5)\). For \(B\), take edges \(O_iO_{i+1},O_iJ_i,J_iJ_{i+2}\) modulo 12. Delete \(O_0,J_0\); use left ports \((O_1,J_2)\) and right ports \((O_{11},J_{10})\). Alternate \(A,B\), matching each right pair in order to the next left pair, including the closing match.

Give weight one to the four cube ports and every vertex of \(B\), zero elsewhere. The total is \(26k\). For incoming and outgoing two-bit masks \(p,r\), the exact maximum weight through one \(AB\) motif was
\[
T_{p,r}=10+\mathbf1_{r=3}-\mathbf1_{p=3}.
\]
The two indicator terms telescope on every closed walk, so \(\alpha_w=10k\). Independent vertex-deletion enumeration also gave \(30,50,70\) for \(k=3,5,7\).

For the matching lower certificate, repeat these vertex masks on every motif. Within \(A\) use increasing surviving labels; within \(B\) use \(O_1,\ldots,O_{11},J_1,\ldots,J_{11}\).
```text
A: 31 992 1063 6344 7040 1047
B: 6928 227 7432 597 1418 6752 31 7488 690 333 7712
   1069 1812 722 6312 6181 1302 1984 681 6157 7186 466
```
Each mask has five set bits, and adjacent masks have bitwise AND zero, including across both interfaces. Choosing one of the 13 bit positions uniformly therefore gives an independent set with marginal exactly \(5/13\) at every vertex. Together the certificates prove \(\chi_f=13/5\) for this family for **every** \(k\ge1\). They do not prove the conjecture for all triangle-free subcubic planar graphs or settle its historical attribution.
