REPORT:
**No mixed CRT candidate gave an integral \(k\).** For \(100001\le q\le125000\) and \(9\le u\le24\), there were 273,212 pairs with \(\gcd(u,q^2+1)=1\). Of 25,750,560 mixed CRT candidates, 25,750,469 lay in \(q<p<q^2\); none satisfied \(q^4-1\mid p^4-u^4\).

Of 819,636 global-root candidates in that numerator range, exactly 273,212 gave integral \(k\): one per pair, always \(p=uq,\ k=u^4\). These have \(d=0\) and \(\gcd(p,q)=q\). Thus **no candidate passed coprimality, and there is no best \(R\)**.

The numerator range misses no winner: \(p^4=k(q^4-1)+u^4\) gives \(p>q\) for \(k>5000\), while \(R>1\) requires \(|d|^3p^3k<q^5\), hence \(p<q^2\). This rules out the repeated-defect hypothesis in the specified window, not quartics with unrelated defects or the conjecture generally.
