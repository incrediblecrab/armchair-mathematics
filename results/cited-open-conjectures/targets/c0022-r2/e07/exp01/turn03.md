REPORT: The hypothesis is false for all three specified parents. Exactly one distance-regular extension survives: it restores the punctured coordinate of the length-22 Golay parent. Its unique maximizing distance is \(6=D-1\). No two-coordinate extension is distance-regular.

For each parent I tested all 2,048 functionals and all 2,098,176 unordered pairs, including zero and repeated functionals. No pair was excluded because of its one-coordinate intermediate. The exact filter counted distinct positive weights \(w\) in \(C_f^\perp\): each gives a distinct adjacency eigenvalue \(n+t-2w\), so for a distance-regular extension their number must equal its diameter \(D\in[d,d+t]\).

| Parent | One-coordinate spectral survivors | Two-coordinate spectral survivors | Distance-regular survivors |
|---|---:|---:|---:|
| G23 | 0 | 0 | 0 |
| Punctured P22 | 1 | 0 | 1 |
| Replacement R22 | 232 | 18,964 | 0 |

For R22, the one-coordinate survivors formed parent-automorphism orbits of sizes \(231,1\); the two-coordinate survivors formed orbits of sizes \(462,22,18{,}480\), allowing appended-coordinate swaps. Every representative had distinct nonzero generators and diameter 7, but failed distance-regularity already in layer 3. In the respective orbit orders, the minimum and maximum numbers of outward neighbors in that layer were \((0,17),(0,16)\) and \((5,21),(5,21),(5,21)\).

**Exact check of the sole survivor.** On the P22 basis \(r_j=(\mathtt{0x149f}\ll j)\bmod 2^{22}\), \(0\le j\le10\), the functional is \(f(\sum_j a_jr_j)=a_{10}\). This restores bit 22. Exact neighbor counts give the array
\[
\{23,22,21,20,3,2,1;\;1,2,3,20,21,22,23\}.
\]
Its layer matrix gives \(\theta_1=9\). The cosine recurrence gives
\[
(S_4,S_5,S_6,S_7)=\left(\frac{128}{77},\frac{141}{77},\frac{16}{7},\frac{23}{7}\right),\qquad
(T_4,T_5,T_6,T_7)=\left(\frac{77}{8},\frac{1925}{141},\frac{63}{4},\frac{343}{23}\right).
\]
For \(i=4,5\), the requested pairs \((i^2S_6-36S_i,\ i^2S_7-49S_i)\) are respectively \((-256/11,-2224/77)\) and \((-676/77,-584/77)\). Both interior distances therefore lose strictly to **both** endpoints, while \(T_6-T_7=77/92>0\). This exhausts the proposed family, not the general conjecture.
