REPORT: No explicit \(\kappa>0\) was proved. The strongest compiled `answer` remains \(\kappa=0\).

Two new lemmas compiled without `sorry`. Write \(P(x,r)=\sum_{p\le x,\;p\nmid r}\log(p)/(p-1)\), summing over primes. `selberg_coprime_prime_log_sum_lower` proves, for integers \(n,r,K\ge1\),
\[
P(n,r)\ge \log n-1-K-\frac{\log r}{K}.
\]
`selberg_log_mass_transport` proves that for \(S_M=\{1\le n\le M:n\text{ is squarefree}\}\) and every \(F:\mathbb N\to\mathbb R\),
\[
\sum_{n\in S_M}\frac{\log n}{\varphi(n)}F(n)
=\sum_{r\in S_M}\frac1{\varphi(r)}
  \sum_{\substack{p\le M/r\\p\ {\rm prime},\;p\nmid r}}
  \frac{\log p}{p-1}F(rp).
\]

The next step is to take \(F=1\): the right side is then exactly \(\sum_{r\in S_M}P(\lfloor M/r\rfloor,r)/\varphi(r)\). Combining the lower bound with the prior upper bound, using \(K=\lceil\sqrt{\log M}\rceil\), should place the \(1/\varphi(r)\)-weighted mean of \(\log r\) within \(O(\sqrt{\log M})\) of \(\tfrac12\log M\). This estimate was not formalized. Even with it, the dual sum, cross term, and remainder in the mollified zeta second moment remain uncontrolled, and no contour estimate converts that moment into a positive proportion of **simple** critical-line zeros at all sufficiently large heights.
