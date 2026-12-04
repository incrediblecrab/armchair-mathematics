REPORT: No explicit \(\kappa>0\) was proved. The strongest compiled `answer` remains \(\kappa=0\).

Two new lemmas compiled without `sorry`. `selberg_mangoldt_row_exact` proves, for every natural \(r\) and finite \(D\subseteq\mathbb N\),
\[
\sum_{k\in D}\Lambda(k)\frac{\mu(rk)}{\varphi(rk)}
=-\frac{\mu(r)}{\varphi(r)}
\sum_{\substack{p\in D\ {\rm prime}\\p\nmid r}}\frac{\log p}{p-1}.
\]
`selberg_prime_log_sum_upper` proves that for integers \(M,K\ge1\),
\[
\sum_{p\le M\ {\rm prime}}\frac{\log p}{p-1}
\le K+(1+1/K)^2\log((K+1)M).
\]

The next step is to take \(D=\{1,\ldots,\lfloor M/r\rfloor\}\) for \(1\le r\le M\) and sum these bounds in the logarithmic mollifier diagonal. Neither lemma controls the dual sum, cross term, or remainder in the mollified zeta second moment. A contour estimate converting that moment into a positive proportion of **simple** critical-line zeros at all sufficiently large heights also remains unproved.
