REPORT:
**The total-81 hypothesis is true by exhaustive computation.** Among all \(1{,}117{,}209{,}240{,}001{,}204{,}725{,}900\) labelled \(5\times5\) matrices \(h\) with entries in \([0,7]\) and total 81, **zero** have \(N_{48}(h)=0\) on \(A\times A\) modulo 8. This rules out the proposed counterexample family, not a counterexample to Conjecture 1.1 elsewhere.

The search used all 595 admissible margins on each side. For a margin pair \(R,C\), integral max-flow gives an exact test: a profile \(Y\le h\) exists if and only if
\[
h(I,J)\ge R(I)+C(J)-48
\]
for every row set \(I\) and column set \(J\). The symbolic search required an avoiding matrix to violate at least one such cut for **every** pair. After the deletion bounds and symmetry reductions, all 42,778 row/column degree boxes were closed. The final 404 unresolved boxes fell to 17, then one, then zero; no timeout was counted as a closure.

Few feasible margin pairs did not imply few indexed witnesses. In the stated order of \(A\), the matrix
\[
\begin{pmatrix}
7&7&0&2&7\\
0&1&0&7&7\\
0&0&0&0&0\\
1&0&0&7&7\\
7&7&0&7&7
\end{pmatrix}
\]
has exactly four feasible margin pairs, but its full indexed coefficient is \(N_{48}=748{,}796{,}407{,}460{,}682{,}217\).

Consequently, every total-186 matrix \(M\) with entries in \([0,15]\) on this grid has a 96-term witness. At most 24 entries are odd, so \(\sum_{ij}\lfloor M_{ij}/2\rfloor\ge81\). Trim those half-capacities to total 81, take a certified profile \(Y\), and select \(2Y\) in \(M\). Its sum is zero modulo 16 and remains zero after arbitrary cellwise \(+8W_{ij}\) shifts, since every selected cell multiplicity is even.
