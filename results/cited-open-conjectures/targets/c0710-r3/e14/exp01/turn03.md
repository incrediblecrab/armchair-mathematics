REPORT:

No counterexample at \(N=100\) with \(r=14\). The puncture test excludes every nonintegral denominator before any root search. Combined with the logged 13-coordinate lemma and integral-branch audit, this gives **maximum 16 for primitive progressions with \(r\le14\)**. A strict win now requires \(r\ge15\) after primitive reduction.

The decisive bound is on the product \(P\) of the 14 active blocks. Write \(K=396^5\). For \(b>1\), the rational-root divisibilities give \(q\mid 8bh|AC|\), so
\[
c^{14}\le P\le q\le 8Kb^6.
\]
Since \(b\mid c\) and \(8K<55^8\), the smallest block satisfies \(c\le54\). For **odd \(b\)** the upper bound improves to \(P\le Kb^6\): if \(h\) is odd, then \(A,C\) are odd, so \(16\nmid q\) and all 14 blocks divide the odd part \(bh|AC|\) collectively. If \(h=2k\), dividing the polynomial by four before the rational-root test gives the stronger \(q\le4\cdot198^5b^6=Kb^6/8\).

I checked all 24 prime powers \(2\le b\le54\). For each, the lower bound on \(P\) was the least possible punctured block times the 13 smallest eligible powers of distinct other primes. For even \(b\), the punctured block is at least \(8b\), since both root sums or differences are even. Only \(b=5,7,9,11,13,17\) survived the unrefined upper bound; **none survived parity**. The closest comparison was \(b=7\):
\[
P\ \ge\ 1{,}569{,}931{,}359{,}800{,}403{,}600
\ >\ 1{,}145{,}682{,}210{,}618{,}215{,}424
\ =396^5\,7^6\ \ge\ P.
\]

The benchmark \((q,a)=(24,1)\) attains 16 at indices \(0,1,2,5,7,12,15,22,26,35,40,51,57,70,77,92\). The \(r=14\) route to a counterexample is therefore closed; unrestricted \(Q(100)=16\) remains open.
