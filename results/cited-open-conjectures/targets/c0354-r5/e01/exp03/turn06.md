REPORT:

**No counterexample was found.** Splicing can beat both constituent caps, but no tested splice beat the best product on the same ground set. The hypothesis looks unpromising as a route to disproving the conjecture; the computation does not prove the conjecture.

I compared cardinalities exactly. Writing \(L(a,b)=\sum_{j=0}^b\binom aj\) and \(m=s+r\), the paper’s product benchmark is
\[
2^nB_n=2\max_{0\le u\le m}L(p+2u,u)L(q+2(m-u),m-u).
\]
In the bipartite conflict graph, the maximum gain over the old cap is the total new-only profile weight minus the minimum weighted vertex-cover cost. Thus the cut tests **all** choices of added profiles, not just the full swap.

- Across **135,559 splices** at optimal and nonoptimal splits, none exceeded \(2^nB_n\). In the 1,428 cases solved for the exact local gain, 384 beat the old cap and **12 beat both caps**.
- At **424 optimal product splits**, strict weighted Hall inequalities ruled out every nonempty addition for all **98,286** nonvacuous overlap choices tested, reaching \(k=4094\).
- Binomial-basis cut bounds certified **86 of 97** fixed \((s,r,k)\) choices for **every integer \(p,q\ge2\)**. The other 11 whole-quadrant tests were inconclusive, not violations.

**A reproducible mixed improvement, but not a counterexample:** take \((p,q,s,r,k)=(2,2,16,0,3)\), so \(n=37\), \(|X|=34\), \(|Y|=2\), and \(|D|=5\). Within \(|X\setminus F|\le16\), retain the \(j=0\) sets satisfying \(e=1\) or \(i\ge3\), and add the \(j=1\) sets satisfying both conditions. The new-only weight is \(7,319,554,521\), and the minimum cut costs \(6,957,842,870\). The resulting best splice has **15,207,974,615** members, beating the old cap (\(14,846,262,964\)) and the new cap (\(15,193,804,503\)). But the balanced product has **\(2L(18,8)^2=22,796,249,288\)** members. It is the comparison with that product, not with either cap alone, that decides the test.
