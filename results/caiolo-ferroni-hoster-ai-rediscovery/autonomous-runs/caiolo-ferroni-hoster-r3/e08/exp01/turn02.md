REPORT: No counterexample in 60,828 labelled \((q,K,h)\) cases. Every tested dual Chow polynomial had **\(h+1\) distinct, strictly negative zeros**, its full degree. This rules out the hypothesis for every binary core at the tested heights. The ternary and quinary searches support the same conclusion but were not exhaustive.

| \(q\) | Cores enumerated | Spanning cores | Distinct \(H^*\) at \(h=7\) | Heights |
|---:|---:|---:|---:|---|
| 2 | 4,096 | 4,050 | 46 | \(5\)–\(16\) |
| 3 | 175 | 175 | 30 | \(5\)–\(16\) |
| 5 | 844 | 844 | 40 | \(5\)–\(16\) |

**Exact certificate.** At every height, the zero multiplicity was zero, the square-free degree was \(h+1\), and the Sturm variations at \((-\infty,0,+\infty)\) were \((h+1,0,0)\). Rank nine also had a common certificate across all three fields: writing \(H^*(x)=(1+x)^8G(x/(1+x)^2)\), every tested gamma quartic \(G\) had signs \((+,-,+,-,+)\) at
\[
-\infty,\quad -3,\quad -\tfrac12,\quad -\tfrac16,\quad 0.
\]
Thus each of the four intervals contains one simple negative gamma root. Each such root \(z\) gives two distinct negative reciprocal zeros of \(H^*\) via \(x^2+(2-1/z)x+1=0\).

**Cores tested.** In a basis \(e_1,\ldots,e_4\), write \(P_{ij}=\mathrm{PG}\langle e_i,e_j\rangle\), \(J=P_{12}\cup P_{13}\cup P_{24}\), \(C=\mathrm{PG}\langle e_1+e_3,e_2+e_4\rangle\), and \(p=[e_1+e_2+e_3+e_4]\). The binary search took all subsets of the 12 points outside \(P_{12}\), adjoined \(P_{12}\), and retained the spanning cores. For \(q=3,5\), the seeds were \(J,\ J\cup P_{34},\ J\cup C,\ J\cup P_{34}\cup C,\ J\cup P_{34}\cup\{p\}\), and all of \(\mathrm{PG}(3,q)\). Each seed was tested unchanged and with each single point outside \(J\) toggled, deduplicating the results.

**Polynomial computation.** I used \(H^*=A^{-1}T\), with \(A_j=(-1)^j(1+\cdots+x^j)\) and \(T_j=(-x)^j\). For an upper flat \((F,W)\), put \(d=\dim(W\cap D)\) and \(i=\dim W-d\). For each core subflat \(F'\le F\) with \(e=\dim(\operatorname{span}(F')\cap D)\), the multiplicity at lower excess dimension \(j\) was \({i\brack j}_q q^{(d-e)j}\). As a reproducible rank-nine value, \(q=2,\ h=7,\ K=J\cup P_{34}\cup\{p\}\) gave ascending gamma coefficients
\[
(20971520,\ 941574144,\ 5503379872,\ 5708933640,\ 559868760).
\]
The second joining line and the added point did not defeat real-rootedness. The common rank-nine separators make this perturbation look unpromising as a counterexample source, without settling Conjecture 7.3 in general.
