REPORT:

**No counterexample.** Across 39 parameter choices, exactly 39 of 72 candidate supports reproduced the full autocorrelation: the original support in every case. No nontrivial reversal mate survived.

For the six positive exponents \(E=\{l,h,P,Q,P+h,Q+l\}\), I computed each positive-lag coefficient exactly as \(R(k)=2\mathbf1_E(k)+\#\{u,v\in E:v-u=k\}\), then tested every six-element subset of \(\{k:R(k)\ge2\}\). The six bounded cases with \(p=3,5\) accounted for 39 supports. The hardest was \((p^a,q^b)=(27,25)\): the eligible lags were \(\{2,5,7,9,25,27,32,34\}\), but only \(\{5,9,25,27,32,34\}\) matched all lags among the 28 subsets.

On each line \(q=p+2,\,2p-1,\,2p+1\), every prime \(7\le p\le41\) had only the original six eligible lags. The respective generic representatives \((59,61),(79,157),(53,107)\) did too. The comparison polynomials have integer coefficients bounded by 40, so no nonzero comparison polynomial changes sign or vanishes for \(p>41\).

**This prime-power family is excluded, not just the sampled parameters.** For odd primes \(p<q\) and \(a,b\ge2\), the four odd exponents are distinct prime powers. The two even exponents are unequal because \(q\mid Q-h\) but \(q\nmid P-l\). Thus the cleared polynomial already satisfies Theorem 1.1. The clearing factors are cyclotomic, and \(P-l\ne Q-h\) gives unequal totients, so Lemma 3.1 identifies the original sum’s non-reciprocal part with its non-cyclotomic part. That part is irreducible; the general conjecture remains unresolved.
