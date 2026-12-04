REPORT:

**No counterexample exists in the tested family.** For \(P e_i=e_{i+1\bmod 5}\), every dyadic \(q\ge2\), every integer \(t\), and every capacity table of mass \(5q\), the sequence of length \(10q-5\) has \(N_{5q}>0\). This rules out the cyclically transformed \(K_5\) construction, not a counterexample to Conjecture 1.1 elsewhere.

The exact test used edge counts \(x\le c\), their degree vector \(d\), and the forced basis counts \(b_i=[-(A_td)_i]_q\). A witness is precisely a profile with \(\sum x+\sum b=5q\). At \(q=2,4,8\), **zero capacity tables survived**. At \(q=16\), the computation established a stronger induction base: every table supported on at least two edges with mass at least \(71=5q-9\) contains a mixed witness. For capacities bounded by 62, excluding verified witnesses made the capacity system UNSAT for \(t=0,2,3,4,5,6,7,8\). These cover every residue: reversing the cycle and permuting output coordinates exchanges \(t\) and \(1-t\).

Two facts extend the computation to **all** larger dyadic exponents:

1. If a table has \(4q-1\) copies of one transformed edge \(g\) and one copy of another \(g'\), put \(b_i=[g_i-g'_i]_q\). The edges are distinct because \(A_t\bmod 2\) is either \(I\) or \(P\). Their coordinate sums agree, so \(\sum b_i=hq\) for \(1\le h\le4\). Taking \((5-h)q-1\) copies of \(g\), one \(g'\), and the indicated basis copies gives a \(5q\)-term zero sum. This also covers the capacities above 62 at \(q=16\).
2. At exponent \(2q\), take a table \(c\) supported on at least two edges with mass at least \(10q-9\). Then \(\sum_e\lfloor c_e/2\rfloor\ge5q-9\). If the halved table still has two edges, double its inductive witness, including its basis counts. Otherwise all but one capacity are at most one, so the largest is at least \(10q-18\ge 4(2q)-1\) for \(q\ge16\); fact 1 applies. A single-edge table of the requested full mass is itself a zero sum.

As an indexed-count check, at \(q=4,t=2\), the lexicographic edge capacities \((3,1,2,2,2,2,2,2,2,2)\) have nonzero total degree modulo 4. The exact counts by edge layer \(j=0,\ldots,5\) were \((0,0,266338,3361212,29586,0)\), giving **\(N_{20}=3{,}657{,}136\)** despite exclusion of the all-edge selection.
