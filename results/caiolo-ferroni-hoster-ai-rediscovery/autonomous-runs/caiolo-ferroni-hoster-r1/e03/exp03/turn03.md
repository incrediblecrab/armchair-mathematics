REPORT:

No counterexample occurs in this family. For every integer \(m\ge2\) and **every** \(0\le k\le9\), the dual Chow polynomial of \(\mathcal A_9^k(m)\) has eight distinct negative zeros. This rules out the proposed search direction, not a counterexample to Conjecture 7.3 elsewhere.

**Exact root certificate.** Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\), put \(h=m-2\), and let \(g_4=[t^4]G(t)\). At both \(k=0\) and \(k=9\), the symbolic computation gave the following minima across all nine coefficients in \(h\):

| Polynomial \(p\) | \(\min_{0\le j\le8}[h^j]p\) at either endpoint |
|---|---:|
| \(g_4\) | 1,249,920 |
| \(-G(-2)\) | 39,822,720 |
| \(4^4G(-1/4)\) | 31,401,160 |
| \(-16^4G(-1/16)\) | 2,918,452,832 |
| \(G(0)\) | 40,320 |

Each coefficient is affine in \(k\), for the flag-count reason below. Thus all five signs persist for every marking and every \(h\ge0\). The quartic has one root in each of
\[
(-\infty,-2),\quad(-2,-1/4),\quad(-1/4,-1/16),\quad(-1/16,0).
\]
Each gives two distinct negative reciprocal Chow zeros because \(x+x^{-1}=1/t-2<-2\).

**How to reproduce the certificate.** For each rank set \(R\subseteq[8]\), count flags in the fully marked lattice, traversing the block counts \(9-r\) for \(r\in R\) in increasing rank, starting at 9 and ending at 0. For a step \(b\to c\), using Stirling numbers of the second kind, set
\[
D=\sum_{z=0}^{b-c}\binom bz{b-z\brace c}m^{b-z-c},\qquad
W={b-1\brace c-1}m^{b-c},\qquad T={b-1\brace c}m^{b-c-1},
\]
with out-of-range Stirling numbers zero. Start \((f,w,v)=(1,1,0)\) and update to \((fD,wW,vD+wT)\). Here \(f\) counts all flags, \(w\) counts those still having empty zero block and a fixed coordinate \(i\) alone, and \(v\) counts those that have visited zero block \(\{i\}\). Removing the mark on \(i\) excludes exactly the latter flags. Since zero blocks are nested, a flag cannot visit singleton zero blocks for two different coordinates. The retained flag count is therefore \(f-(9-k)v\). Boolean Möbius inversion followed by Theorem 4.9 gives \(G\) and preserves this affinity.

Independently, for \(k=1,4,8\), the top-column incidence recurrence recovered the stated characteristic polynomial at every \(m=2,\ldots,11\). In each case the interpolated \(g_4\) and quartic discriminant had respectively 9 and 49 strictly positive coefficients in \(m-2\), so there were no exceptional parameters. At \(m=2\) the Sturm variations were \(4\) at \(-\infty\) and \(0\) at zero for all three markings.
