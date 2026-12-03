REPORT:

No counterexample was found. All 633 tested site-depth ratios were strictly greater than 1. At every tested depth, the ratio **strictly decreased with \(k\)** across the entire window, not just within each parity. Every site reached the protection threshold \(r=(3+\sqrt5)/2\) by depth 6 for \(n=4096\) and depth 7 for \(n=15625\). The proposed lattice oscillation did not produce a failure in either window; this does not certify either whole row or settle Conjecture 1.2.

Write \(A=L^hP_n\) and \(R_h(k)=A_k^2/(A_{k-1}A_{k+1})\). The column headers give the **unique exact minimizers** for each parity: \(k=152,151\) on \([120,152]\), and \(k=280,279\) on \([240,280]\). Each entry is the certified integer \(\lfloor10^{12}R_h(k)\rfloor\), not a rounded estimate.

| \(h\) | \(4096,\ k=152\) | \(4096,\ k=151\) | \(15625,\ k=280\) | \(15625,\ k=279\) |
|---:|---:|---:|---:|---:|
| 0 | 1023692666637 | 1024170872687 | 1015216507571 | 1015452910300 |
| 1 | 1047332817518 | 1048271884278 | 1030281450434 | 1030741773342 |
| 2 | 1096313849951 | 1098243529326 | 1061113566517 | 1062043737716 |
| 3 | 1201298089364 | 1205493810813 | 1125594111178 | 1127550506398 |
| 4 | 1442453556149 | 1452507918042 | 1266573388762 | 1270961611981 |
| 5 | 2079866626467 | 2108917438853 | 1603766158037 | 1614878084424 |
| 6 | 4324692864978 | 4446293485706 | 2571496651569 | 2607229960838 |
| 7 | 18701125912087 | 19767552405652 | 6611709169215 | 6796708464156 |
| 8 | — | — | 43713474555701 | 46193984320300 |

**Certificate.** For \(F_k(z)=D_k(\sqrt z)-D_{k-1}(\sqrt z)\), Gessel’s formula gives \(P_{n,k}/n!=n![z^n]F_k(z)\). I enclosed these masses on the full input halos \([112,160]\) and \([231,289]\) using the roots-of-unity sum on \(|z|=n\), with respectively \(q=1024,2048\) nodes. The nodes \(|j|\le82\) were evaluated by outward interval arithmetic. The omitted nodes contributed less than \(2^{-200}\) in absolute value, using \(|D_k(t)|\le e^{(\Re t)^2}\). The noncentral aliases were nonnegative and bounded in total by
\[
2\left(\frac{n!\,n^q}{(n+q)!}+\frac{n!}{(n-q)!\,n^q}\right).
\]
The resulting mass intervals had maximum widths \(992793120\cdot2^{-200}\) and \(38214\cdot2^{-200}\), respectively.

Starting from those dyadic intervals, each shrinking-stencil step used integer bounds \([b_L^2-a_Uc_U,\ b_U^2-a_Lc_L]\) for the updated middle entry. Every lower bound stayed positive. Adjacent ratio intervals were strictly separated by integer cross-multiplication, and both endpoints at each minimizer gave the same displayed floor. Normalizing the initial counts by \(n!\) does not change any ratio, by homogeneity of \(L\). No negative sign required CRT reconstruction.
