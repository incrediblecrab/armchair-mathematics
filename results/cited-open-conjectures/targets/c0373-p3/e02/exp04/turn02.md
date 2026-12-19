REPORT:

The penultimate site \(k=n-1\) cannot be negative in the first failing iterate for any \(n\ge221\). In fact, the exact certificate works for every \(n\ge6\): after one application of \(L\), the ratio at this site is strictly greater than \(3\). This excludes the site as a source of counterexamples, not the rest of the row.

Write the last four entries as \((z,y,x,1)\). I computed them by summing squared hook-length dimensions over shapes with respectively \(3,2,1,0\) cells below the first row. The last three entries of \(L(P_n)\) are then \((B,C,1)=(y^2-xz,x^2-y,1)\). With \(t=n-6\), the exact polynomial coefficients in **ascending** powers of \(t\) are:

| Polynomial | Coefficients |
|---|---|
| \(2C\) | \(888,658,181,22,1\) |
| \(12B\) | \(278832,488804,368118,156112,40857,6764,692,40,1\) |
| \(2(C^2-3B)\) | \(254856,339902,193151,60578,11316,1258,77,2\) |

All coefficients are positive, so \(B,C>0\) and \(C^2/B>3\) for every \(n\ge6\). The initial ratio \(x^2/y\) tends to \(2\), whereas the one-step ratio \(C^2/B\) tends to \(3\) from above.

To see why this rules out **every later first failure** at the site, let a nonnegative iterate \(a\) end in \((u,v,1)\) with \(v^2\ge3u\). Its next penultimate entry is \(v'=v^2-u\ge2u\ge0\). Its left neighbor satisfies \(u'=u^2-a_{n-3}v\le u^2\), so \((v')^2\ge4u^2\ge3u'\); the endpoint remains \(1\). Thus the inequality persists as long as the intervening rows are nonnegative, and the penultimate entry stays nonnegative even on the first step where another site fails. No counterexample to Conjecture 1.2 follows.
