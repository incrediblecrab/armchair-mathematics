REPORT:

**The restricted maximum is exactly 16.** At \(N=100\), no primitive progression with \(\omega_{\rm odd}(|q|)+\mathbf 1_{16\mid q}\le 11\) has 17 squares. The benchmark \((q,a)=(24,1)\) attains 16, at indices \(0,1,2,5,7,12,15,22,26,35,40,51,57,70,77,92\). No counterexample was found; the unrestricted conjecture remains open.

**Exact scan.** Before any factor-count filter, the audit covered 485,199 ordered pair geometries and all \(1\le s\le396\): 192,138,804 polynomials, including 99 identities. The nonidentities gave:

| Case | Positive rational root occurrences | Feasible placements |
|---|---:|---:|
| Quadratic | 6,605,482 | 214,351,677 |
| Linear | 238,924 | 6,003,725 |
| Total | 6,844,406 | 220,355,402 |

A modular rejection discarded a root only if the **union** of its feasible windows contained fewer than 17 possible square indices. This left 18,163 root occurrences and 754,668 placements for exact square counting. The largest count was 16; none reached 17.

**Why the scan covers the family.** Reverse to \(q>0\). Encode 17 roots by their local signs, padding to eleven bits. If every pair had distance 5, 6, or 7, appending parity would give 17 sign vectors of length 12 at distances 6 or 8. Their Gram matrix would satisfy both \(\operatorname{tr}(G^2)\le192\cdot17=3264\) and, by rank at most 12, \(\operatorname{tr}(G^2)\ge(12\cdot17)^2/12=3468\).

Thus some pair differs on a set \(D\) of at most four or at least eight coordinates. In the first case take its root difference \(u\), and a difference \(w\) from a pair agreeing on \(D\). The pairs are distinct: the first cannot agree on nonempty \(D\), and for empty \(D\) any other pair works. In the second case take its root sum \(u\), and a difference \(w\) from a pair agreeing off \(D\). There are at most eight bins off \(D\), so one contains at least three roots and a distinct pair is available.

Every odd prime power dividing \(q\) then divides \(u\) or \(w\). For \(2^t\parallel q\) with \(t\ge4\), the sign coordinate modulo \(2^{t-1}\) gives \(2^{t-1}\mid u\) or \(2^{t-1}\mid w\); for \(1\le t\le3\), both quantities are even. Hence \(s=2uw/q\) is a positive integer. If \(x,y\) are the extreme roots, then \(uw\le2y(y-x)\le2(y^2-x^2)\le198q\), giving the scanned bound \(s\le396\).

Order the pairs by starting index, with gaps \(d,e\), start separation \(f\), and corresponding ratio \(R=u/w\). The scanned equation was
\[
(4e^2-s^2)R^2+4s(d-e-2f)R+s^2-4d^2=0.
\]
An identity requires \(d=e=s/2\) and \(f=0\), precisely the same endpoints, already excluded. For each positive rational root, writing \(sR/2=m/n\) in lowest terms reconstructs first starting square \((nd-m)^2\) and difference \(4mn\). This scales the original progression by the rational square \((2m/u)^2\), preserving square status at every index. Thus the zero winning placements exclude 17 hits without a height bound on \(a\) or \(q\).
