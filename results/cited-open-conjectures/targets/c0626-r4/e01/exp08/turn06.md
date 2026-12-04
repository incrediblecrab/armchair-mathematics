REPORT:

**Both \(K_6\) proposals are ruled out for every requested exponent.** Every admissible multiplicity matrix contains a \(6q\)-edge zero sum for \(q=5^a,\ a\ge1\), or a \(5q\)-edge zero sum for \(q=3^a,\ a\ge2\), respectively. Thus this construction gives no counterexample. It does not settle the conjecture for sequences outside the construction.

At \(q=5\), all **1,786,941 labelled matrices** (3,296 up to vertex relabelling) admit a 10-regular factor. That factor has exactly 30 edges and gives an indexed zero-sum subsequence. For larger exponents the result is not an extrapolation: the following integer certificate covers both families uniformly.

**Factor certificate.** Sort the vertices by nondecreasing degree. A profile \(d\) certifies success if there is a factor with degrees \(qd_i\): the displayed profiles sum to \(2k\), so the factor has exactly \(kq\) edges, and each retained coordinate is zero modulo \(q\). In a cut string, `1` means \(A\), `2` means \(B\), and `0` means neither.

| \(k\) | First profile | Possible rejecting cut of first profile | Profile guaranteed if that cut rejects |
|---|---|---|---|
| 6 | `222222` | `200000` | `122223` |
| 5 | `112222` | `111222` | `122122` |
| 5 | `112222` | `112122`, `112212`, `112220`, `112221` | `121222` |
| 5 | `112222` | `200000` | `022222` |

The exact check excluded **728 single cuts and 729 cut pairs** for \(k=6\), and **723 single cuts and 4,374 cut pairs** for \(k=5\). This exhausts all \(3^6=729\) first cuts and every backup cut where needed.

**How to reproduce the exclusions.** Put \(w=q-1\), with \(w_0=4\) for \(k=6\) and \(w_0=8\) for \(k=5\). Since \(\sum m_e=(k+5)w+k\) and \(m_e\le w\), at most \(9-k\) edges are missing. Thus for \(r=0,\ldots,6\) vertices outside \(A\cup B\), the component-count upper bounds \(H_r\) are respectively \((0,1,2,3,2,1,1)\) for \(k=6\) and \((0,1,2,3,2,2,1)\) for \(k=5\). When \(B\) is empty, further cap \(H_r\) by the number of odd \(d_i\) outside \(A\).

Let \(s=d(B)-d(A)\). For edge \(e\), let \(c_e\) count its endpoints in \(B\) whose opposite endpoint is not in \(A\). A rejecting Tutte cut necessarily satisfies
\[
c\cdot m-sw\le z,\qquad z=s+H_r-2.
\]
The subtraction is **two**, because Tutte’s left side and its odd-component count have the same parity.

For each unlisted first cut, use rows \((0,\text{first cut})\), where \(0\) is the all-zero row. For each listed first cut, pair its row with each of the 729 cuts of its backup profile. Write the two rows as \((c_j,s_j,z_j)\). Let \(D_i\) be the incidence row of vertex \(i\) minus that of vertex \(i+1\), so \(D_i m\le0\). For **every** row pair, at least one eight-digit vector \((L,y_1,\ldots,y_5,a,b)\) below satisfies
\[
\begin{aligned}
g&=-L\mathbf1+\sum_i y_iD_i+a c_1+b c_2,\\
u&=(k+5)L-a s_1-b s_2+\sum_e\min(g_e,0),\\
u&\ge0,\qquad w_0u>-kL+a z_1+b z_2.
\end{aligned}
\]
These are integer checks. If both rejection rows held, their weighted sum with the total and sorted-degree bounds would instead give \(wu\le-kL+a z_1+b z_2\), since \(0\le m_e\le w\). This is the contradiction for every \(w\ge w_0\).

```text
k=6:
00000001 10000001 10000011 10000102 10000111 10001002 10001011
10010002 10010011 10100002 10100011 11000002 20000001

k=5:
00000001 10000011 10000102 10001002 10001101 10010001 10010002
10100001 10100002 11000002 11100001 11110111 11112111 11122111
11210002 11211002 11211102 11221002 11221011 11221102 11221111
11222102 11222111 20000001 21111011 21210102 21212102 21232102
22000012 24864203 44442033
```
