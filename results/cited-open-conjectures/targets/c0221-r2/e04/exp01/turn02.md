REPORT:
No counterexample occurs in the four tested blocks of \(G(3,4)\) with ordered residues \((0,0,1,2)\). The cutoff causes **no formal-\(q\) rank increase** in either eigenspace of the swap of the first two columns. The nullity in this residue sector drops from \(10\) at \((11,4)\) to \(4\) at \((14,4)\), identically for classical and formal \(q\).

| Bidegree | Swap | Columns | Classical rank | Order-3 kernel dimension mod \(65537\) | Order-6 rank on that kernel at \(q=1\) mod \(65537\) | Classical and formal nullity | Lift span dimension |
|---|---:|---:|---:|---:|---:|---:|---:|
| \((11,4)\) | \(+\) | 269 | 266 | 45 | 42 | 3 | 19 |
| \((11,4)\) | \(-\) | 225 | 218 | 43 | 36 | 7 | 39 |
| \((14,4)\) | \(+\) | 491 | 490 | 63 | 62 | 1 | 10 |
| \((14,4)\) | \(-\) | 424 | 421 | 63 | 60 | 3 | 23 |

**Exact certificate beyond the modular screen.** In divided powers, stack orders \(3,6,9,12\) as \(A+qB\). For order \(3s\), output \((a,u)\), and second-row derivative order \(h\), column \(j\) contributes \(1+q(r_j+3a_j)\) at input \((a+s e_j,u+h e_j)\). Identify swapped inputs with the indicated sign and omit fixed orbits in the minus block. Rational elimination on \(A\) gives the classical ranks in the table.

Define \(Tx\) by solving the independent pivot equations of \(A(Tx)=-Bx\) with free coordinates zero. Starting from \(\ker A\), close its span under \(T\). In each block, exact rational arithmetic verified \(ATx+Bx=0\) on **every row** for a basis of the resulting span. Thus each \(z\in\ker A\) lifts to \((I-qT)^{-1}z\), a formal-\(q\) solution specializing to \(z\). These lifts remain independent, while a nonzero classical pivot minor prevents the formal rank from dropping. Orders \(3,6\) suffice at formal \(q\) by the paper’s commutator relation.

This rules out the proposed counterexample in these blocks; it does not settle Conjecture 1.1 elsewhere.
