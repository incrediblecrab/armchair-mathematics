REPORT:

The triangle-root bound is false, but its failure does **not** refute (3). An explicit obstruction is \(G=K_{4,4,4,4}\) with one edge deleted. It has \(n=16\), \(\omega=4\), and \(\delta=95/128>9/16\). The proposed weighted average exceeds \(9/16\) by exactly **\(1659/747520\)**. No permutation-equivariant choice of vectors for the ambiguous masks repairs it.

More generally, delete one edge from \(K_{k,k,k,k}\). With the zero assignment, the exact weighted excess is
\[
E_k=\frac{(k-1)(104k^2-143k+14)}
{256k^2(k+1)(6k^2-6k+1)}>0\qquad(k\ge2).
\]
The computation squares the sum over common neighbors before summing over \(x,y\), retaining \(c=d\) and all other collisions. At \(k=4\), the unconditioned six-draw excess is \(1659/4194304\).

**Certificate against refitting.** Write \(u_j=e_j-\mathbf1/4\), and let \(v_i\) be the vector for seeing only root \(i\). Set \(B=4v_i\cdot u_i\), \(M=4v_i\cdot u_j\) for another root \(j\), and \(Q=4\|v_i\|^2\). No zero-seen mask occurs on this graph. With \(W=\sum_{\{a,b\}\in E}|N(a)\cap N(b)|^2=5840\), exact enumeration gives the refitted excess \(E\) as
\[
16n^2WE
=3072(B+M)^2
+17280\left(M-\frac{301}{180}\right)^2
+576\left(Q+\frac{11}{4}\right)^2
+\frac{6172}{15}.
\]
Thus \(E\ge1543/89702400>0\) even if \(B,M,Q\) are allowed to be arbitrary reals. A universal flag certificate for this kernel is ruled out.

**Actual spectral slack.** Separating the deleted edge’s endpoints into singleton bags gives the adjacency characteristic polynomial
\[
t^{10}(t+4)(t^2+3t-3)(t^3-7t^2-55t-36).
\]
If \(\rho\) is the cubic’s unique positive root, then the paper’s definition gives
\[
D=144-\rho^2-\left(\frac{\sqrt{21}-3}{2}\right)^2,
\qquad
\frac{2161404}{10^6}<D<\frac{2161405}{10^6}
\]
by rational root isolation. The graph therefore satisfies (3) strictly. All 233 density-eligible independently weighted \(KG(9,2)\) samples had negative witness excess; deleting just one edge from a balanced four-partite graph exposed the obstruction they missed.
