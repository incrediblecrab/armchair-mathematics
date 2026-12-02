REPORT:

**No counterexample.** All 12,760 parameter–rank tests gave \(r-1\) distinct, strictly negative zeros. This covers \(q\in\{2,3,4,8\}\), \(2\le c\le12\), every \(0\le e_1\le e_2\le e_3\le3\), and every feasible rank \(5\le r\le2c+\sum_i e_i\): 9,020 tests through rank 16 and 3,740 more through rank 33.

**Exact certificate.** I counted lower flats by their common trace intersection, the three pairwise-disjoint traces modulo that intersection, and their lifts into the arms. Using these multiplicities in \((Q^{-1}Z_{-x})_{\hat0\hat1}\), with the top assigned rank \(r\), I computed \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). In every test, with \(m=\lfloor(r-1)/2\rfloor\), both \(\Gamma\) and its square-free part had degree \(m\), \(\Gamma(0)>0\), and the Sturm variations at \((-\infty,0,+\infty)\) were exactly \((m,0,0)\). Each of the \(m\) negative roots gives two distinct negative reciprocal Chow roots; the remaining root is \(-1\) when \(r\) is even. For example, the untruncated binary \(2\times4\) tensor matroid gave
\[
\Gamma(t)=274432+10624016t+46455496t^2+26952558t^3,
\qquad (V_{-\infty},V_0,V_{+\infty})=(3,0,0).
\]

**Ranks 5–8 also pass for every prime-power \(q\).** For all 863 feasible \((c,e_1,e_2,e_3,r)\) in those ranks, every gamma coefficient and the discriminant of \(\Gamma\), expanded in the basis \(\binom{q-2}{j}\), had nonnegative coefficients and a strictly positive constant term. Thus the quadratic or cubic \(\Gamma\) has positive coefficients and positive discriminant at every integer \(q\ge2\), certifying distinct negative roots at every field order.

The smallest normalized adjacent-coefficient ratio in the finite sweep was approximately \(1.289042516\), at \(q=4,\ c=12,\ (e_1,e_2,e_3)=(2,3,3),\ r=32\), above Newton’s threshold of \(1\). Unequal arms did not produce a root-count deficit. This family looks unpromising as a source of counterexamples; the general conjecture remains open.
