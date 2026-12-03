REPORT:

**The non-affine one-split family cannot give a counterexample at any admissible ternary power.** For every split cell and every \(d=3^m\) with \(m\ge1\), the computation certifies \(N_{4q}>0\) at \(q=3d\). This rules out the hypothesis, not counterexamples outside the family.

I used the nine columns \(u_{ij}=(v_i,v_j)+3e_{1+((i+2j)\bmod4)}\), with \((v_0,v_1,v_2)=(0,e_1,e_2)\), and tenth column \(u_{st}+3e_4\) for split cell \((s,t)\). For each split, I enumerated all \(y\in\{0,\ldots,8\}^{10}\) satisfying \(\sum y_i=36\) and \(Ay\equiv0\pmod9\), matching two five-column halves by length and residue. The profile counts, with rows \(s\) and columns \(t\), were
\[
\begin{pmatrix}
22712&22830&22692\\
22366&22708&22312\\
22849&22756&22849
\end{pmatrix}.
\]
The decisive check was **cap coverage**, not the profile counts: for each split, **zero** cap vectors \(c\in\{0,\ldots,8\}^{10}\) of total at least \(63\) lacked a profile \(y\le c\). By monotonicity it suffices to cover the \(\binom{26}{9}-10\binom{17}{9}=2{,}881{,}450\) vectors of total exactly \(63\).

To lift this certificate, write \(h=d/3\), so \(q=9h\). A candidate avoiding sequence has caps \(M_i\le q-1\) by the stated \(N_q=0\) reduction, and \(\sum M_i=8q-4\). Thus \(c_i=\lfloor M_i/h\rfloor\le8\) and
\[
\sum c_i\ge\left\lceil\frac{72h-4-10(h-1)}h\right\rceil\ge63.
\]
Take a covered profile and set \(x=hy\). Then \(x\le M\), \(\sum x_i=36h=4q\), and \(Ax=q(Ay/9)\) exactly. This single profile contributes \(\prod_i\binom{M_i}{x_i}\ge1\) indexed subsequences. The obstruction at scale \(d\) therefore does not survive at scale \(d/3\); no larger ternary power needs a separate search.
