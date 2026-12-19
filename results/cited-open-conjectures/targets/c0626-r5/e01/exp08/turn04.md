REPORT:

**The grid hypothesis is ruled out for every dyadic \(q\ge16\).** Every capacity matrix on this support of total length \(6q-4\) has \(N_{3q}>0\). This excludes the proposed family, not a counterexample elsewhere.

The decisive exact computation was at \(q=8\): **34 is the maximum length avoiding both 8- and 24-term zero sums**. Exactly 1,944 labelled matrices attain 34; one has rows \((1,3,3),(7,3,3),(7,3,3),(1,0,0)\). To reproduce the enumeration, generate rows \(r\in\{0,\ldots,7\}^3\) with \(\sum_c\lfloor r_c/4\rfloor<2\); every excluded row already contains an 8-term zero sum. For each ordered row pair of fixed \(d\), use subset DP to store the attainable residues in \(C_8\oplus C_4^2\) of the last three coordinates at each length. Discard pairs attaining zero at length 8. Combine the two pairs by testing opposite residues at lengths \(8j\) and \(24-8j\), for \(j=0,1,2,3\). These are all possible splits: the first coordinate forces the number of \(d=2\) terms to be divisible by 8. At length 37, exactly 3,042,972 labelled matrices avoided 8, and **none** also avoided 24.

Two facts make this finite computation conclusive for all the requested exponents:

1. At length \(6q-4\), avoiding \(3q\) forces avoidance of \(q\). Indeed, \(D(G)=3q-3\) by the abelian \(2\)-group formula, so Lemma 2.1 supplies a zero sum of length \(q,2q\), or \(3q\) in any \(4q-4\) terms. If a first \(q\)-sum exists, apply the lemma outside it. A \(2q\)- or \(3q\)-sum finishes immediately; otherwise there is a second disjoint \(q\)-sum. Exactly \(4q-4\) terms remain, and any of the lemma’s three lengths now completes a \(3q\)-sum.
2. Write \(q=8m\) and round each capacity down to \(M'_{ic}=\lfloor M_{ic}/m\rfloor\). The resulting exponent-8 grid has length at least \(\left\lceil(48m-4-12(m-1))/m\right\rceil=36+\lceil8/m\rceil\ge37\). By enumeration it has an 8- or 24-term zero sum. Taking \(m\) copies per selected occurrence lifts it to a \(q\)- or \(3q\)-term zero sum in the original matrix.

The direct \(q=16\) test also shows why the preliminary \(q\)-term screen was misleading: **all 1,152,144** labelled length-92 matrices avoiding 16 had a 48-term zero sum using exactly 16 terms from each of three rows.
