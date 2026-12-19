REPORT:

**The mixed-order construction cannot give a counterexample.** Every admissible choice of \(r,s,h\), columns \(u_j\), and capacities \(B_j\) produces a zero-sum subsequence of length \(m=27k\). This rules out the hypothesis, not counterexamples outside this family.

The obstruction is that the four added columns already supply \(k-d=\sum_j\lfloor B_j/27\rfloor\) disjoint zero-sum blocks of length 27. Here \(27d=\sum_j(B_j\bmod 27)\le104\), so \(d\le3\). Exact enumeration gave \(1,4056,13026,2600\) capacity residue patterns for \(d=0,1,2,3\), respectively.

Reserve those blocks. Their unions realize every length \(27t\) for \(0\le t\le k-d\). If \(d=0\), this includes the target. Otherwise the unreserved sequence has length \(27(k+d)-1\). Choose exactly \(27(k+1)-1=D(G)+26\) of its terms. By Lemma 2.1, they contain a zero sum of length \(27j\) for some \(1\le j\le k\). If \(j\ge d\), a reserved union of length \(27(k-j)\) completes the target. If \(j<d\), reserve the new block: the old interval of multipliers and its translate by \(j\) cover every integer from \(0\) through \(k-d+j\), since \(j\le2\) and \(k-d\ge2\). This preserves the invariant with deficit \(d-j\). Thus at most three extractions suffice.

For the \((r,s,h)=(6,12,2)\) pilot with \(B=(26,26,34,49)\) and the columns from turn 1, **6,108 of 19,683** residue tuples were payable. Independent enumeration of all \(1,275,750\) added-multiplicity vectors found \(18,277\) feasible vectors and exactly \(N_{135}=384298124269946836475329437584098021985548969800345575257881949808\) indexed zero-sum subsequences of length 135.
