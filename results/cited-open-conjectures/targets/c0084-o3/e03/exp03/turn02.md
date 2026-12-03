REPORT:

**No counterexample occurs in this family for any \(n\ge300\).** At each parameter, the three coatoms give 550 pairs \((w,x)\) at heights 5–7. Exactly 42 zero-defect bases had positive defect somewhere above them. All 42 had a positive upward reflection neighbor.

| Height \(\ell(w)-\ell(x)\) | Pairs | Zero-defect bases | Zero with positive above | Detected by a cover | Detected only by a longer edge |
|---:|---:|---:|---:|---:|---:|
| 5 | 131 | 90 | 10 | 10 | 0 |
| 6 | 181 | 100 | 14 | 14 | 0 |
| 7 | 238 | 106 | 18 | 16 | 2 |

One height-7 near miss is explicit. At \(n=300\), in fundamental coweight coordinates, take
\[
w=t_{(-300,0)}\begin{pmatrix}-1&-1\\0&1\end{pmatrix},
\qquad
x=t_{(299,-898)}\begin{pmatrix}-2&-1\\3&1\end{pmatrix}.
\]
There are exactly seven upward neighbors below \(w\), so \(q_w(x)=7-7=0\). All five covers have defect zero. The other two neighbors are the reflections of \(x\) in the mirrors \(\langle\alpha_2,\cdot\rangle=-898\) and \(1\). Both raise length by three and have defect one.

The computation determined positivity above each base by propagation down covers, independently of the degree count using **all** upward reflection edges. The result extends beyond \(n=300\): through eight cover steps, every candidate length has slope 10 and each root pairing in its length formula has constant term of magnitude at most 145. The linear equality tests for reflection incidence have integer slope and constant term of magnitude at most 288. Thus neither the cover decisions nor the longer edges change for \(n\ge300\). This rules out the proposed family, not a counterexample elsewhere.
