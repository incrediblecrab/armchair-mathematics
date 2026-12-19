REPORT:
No counterexample. The **maximum deficit was exactly 1** among the 7,969,176,650 nonconstant mask instances tested across 475 eligible triples \((p,c,a)\) and 84 distinct sizes \(8320\le n\le9047\).

Modulo \(1{,}000{,}000{,}007\), exactly 335,646,634 instances had \(M_0=0\), but **none had both \(M_0=M_1=0\)**. Thus every tested nonconstant profile has at least one nonzero integer moment among the first two. By Lemma 3.1 its deficit is at most 1; no four-moment candidate remained for integer recomputation.

Reflection explains all but four of the first-moment-test hits. For an explicit profile attaining deficit 1, take \(p=8353,\ c=2,\ n=8351,\ a=8352\), and select only the root \(1\): \(F(k)=1\) iff \((k-a)^{348}\equiv1\pmod p\). Since \(2a\equiv n\pmod p\) and 348 is even, \(F(n-k)=F(k)\). Odd \(n\) then gives \(M_0=0\) exactly by pairwise cancellation, while the independent-modulus test gives \(M_1\ne0\). The shifted-coset hypothesis is ruled out in the specified range, not the conjecture in general.
