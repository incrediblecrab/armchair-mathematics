REPORT:

**All three degree profiles are UNSAT.** No colouring on 28 ordered vertices avoids both a red triangle and a blue \(\mathrm{AP}_{12}\). Thus \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\le 28=T(3,12)\). The upward-counterexample hypothesis is ruled out; equality remains untested.

| Red degree profile | Red edges | Common neighbours required | Candidate second common neighbours refuted |
|---|---:|---:|---:|
| All 11 | 154 | 5 | 25/25 |
| One 9, all others 11 | 153 | 3 | 25/25 |
| Two 10, all others 11 | 153 | 3 | 25/25 |

**Why the profiles are exhaustive.** A red neighbourhood is a blue clique, so every red degree is at most 11. The alternating-path edge-deletion bound gives at most \(27+26+\cdots+18=225\) blue edges, hence at least \(153\) red edges. The total degree deficit from 11 is therefore even and at most two. The SAT encoding left the exceptional ordered positions free.

**Checked certificate.** Delete the \(r\le2\) vertices of degree below 11. The remainder is nonbipartite since it has more than 22 vertices and independence number at most 11. Its shortest odd cycle \(C\) satisfies \((11-r)|C|\le2(28-r)\): each vertex sees at most two cycle vertices, since three would yield a shorter odd cycle. Thus \(C\) is a pentagon. Its vertices have original degree sum 55, so exactly one vertex \(z\) sees just one pentagon vertex, labelled \(0\); every other vertex sees two.

Label the pentagon cyclically \(0,1,2,3,4\). The independent 11-sets \(N(2)\) and \(N(3)\) must each contain a neighbour of \(z\), respectively \(x\) and \(y\), or adjoining \(z\) gives a blue \(K_{12}\). Triangle-freeness forces \(x\) to see precisely \(\{2,4\}\) on the pentagon and \(y\) precisely \(\{1,3\}\). Any common neighbour can therefore see only \(0\) on the pentagon, so **\(z\) is their only common neighbour**. Yet \(N(z)\) is disjoint from \(N(x)\cup N(y)\), forcing \(|N(x)\cap N(y)|\ge d(x)+d(y)+d(z)-28\), which is at least 3 in every profile. Independent unit propagation refuted every candidate for a second common neighbour, with no timeouts.
