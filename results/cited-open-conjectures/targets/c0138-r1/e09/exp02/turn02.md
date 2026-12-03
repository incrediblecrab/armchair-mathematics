REPORT:
No counterexample exists for \(s\ge 11\) and \(c=\max(p^s,kq^s)\le 2^{143}\) under the requested test \(M^2>P^3\). The exact search enumerated 44,332,828 triples \((s,p,q)\), of which 26,955,283 had \(\gcd(p,q)=1\). After the radicand, coprimality and height checks, it tested 18,293,231 nearest-integer presentations, including 8,954,037 with \(k>5000\). There were **zero wins and zero equalities**.

| Radicand range | Maximizer \((s,p,q,k,d)\) among tested presentations | Exact \(M^2/P^3\) |
|---|---|---|
| \(2\le k\le5000\) | \((14,3,2,292,-1159)\) | \(847288609443/310090776983830016\) |
| \(k>5000\) | \((11,5,2,23842,-291)\) | \(19073486328125/2671757301182223893184\) |

The search is exhaustive for a violation in this window. For \(q=1\), \(M\le k\le P\). For \(q\ge2\), a win would imply \(D^3p^3k<q^{2s-3}\) from \(M\le kq^s\), hence \(D<q^s/2\). Thus \(k\) must be the unique nearest integer to \(p^s/q^s\), and \(k\ge2\) forces \(p>q\). Now \(3\le p\le8192\) and \(s\le90\), since \(8192^{11}=2^{143}<3^{91}\).

The moderate-height hypothesis is ruled out: allowing unrestricted \(k\) produced no win, and the best tested ratio above \(k=5000\) was smaller than the best below it. The unrestricted conjecture remains unresolved.
