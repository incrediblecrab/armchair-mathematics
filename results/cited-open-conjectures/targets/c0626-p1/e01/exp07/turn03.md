REPORT:

**The square-fibre hypothesis is dead for every \(h\ge2\).** At \(h=4\), none of the 64,686 admissible tables had \(N_{24}=0\). In 3,516 tables exactly one triple of rows supplied an eight-from-each zero sum; in the other 61,170 all four triples did. The three densest rows always worked. The same test covered all 314,736,684 ordered tables at \(h=8\), again without a failure.

For an indexed-count check, the \(h=4\) table with rows \((5,3,3),(7,1,3),(7,3,1),(7,3,1)\), in vertex order \(00,10,01,11\), gave exactly \(N_8=0\) and \(N_{24}=57{,}697{,}824\).

**Why the three densest rows always work.** Put \(H=h-2\). The four row deficits from capacity sum to \(4H\). The three smallest deficits \(d_i\) therefore have sum \(S\le3H\) and maximum at most \(2H\). Each of these rows contains at least \(2h\) terms.

Select \(2h\) terms from each of the three rows. Writing \(m_{ij}\) for their entries, the attainable integer column totals are exactly the triples of sum \(6h\) satisfying
\[
L_j=\sum_i\max\!\left(0,\,2h-\sum_{k\ne j}m_{ik}\right)
\ \le C_j\le\
U_j=\sum_i m_{ij}.
\]
These are all the integral transportation cuts: with three columns, every nontrivial column subset is a singleton or its complement.

For the untagged column, \(L_0\le6+S\le3h\) and \(U_0\ge6h-3-S\ge3h\), so start with \(C_0=3h\). For either tagged column \(j\), write \(b_i=h-1-m_{ij}\). Then
\[
L_j=\sum_i(d_i-b_i-H)_+\le\sum_i(d_i-H)_+\le H.
\]
The last bound uses \(\max d_i\le2H\) if only one summand is positive, and \(S\le3H\) if at least two are positive. If \(L_j>0\), some \(d_i-b_i\ge H+1\), so \(\sum_i b_i\le2H-1\) and \(U_j\ge h+2\). Thus start each tagged total at \(h\) if \(L_j>0\), and at zero otherwise.

These starting totals sum to at most \(5h\). Since \(\sum_jU_j=3(4h-3)-S\ge9h-3\), rounding each upper bound down to a multiple of \(h\) leaves a sum of at least \(6h\). Increase the starting totals in steps of \(h\) until they sum to \(6h\). The cuts now give an integral selection. Its vertex coordinates vanish because each selected row contributes \(2h\) terms; its kernel coordinates vanish because the tag totals are multiples of \(h\) and the \(11\)-offset occurs either zero or \(2h\) times.

Hence **every admissible table has \(N_{6h}>0\)**. This rules out the proposed family, not a counterexample elsewhere.
