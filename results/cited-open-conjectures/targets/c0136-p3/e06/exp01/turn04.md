REPORT:
**No 5-adic excess occurs through genus 21.** The exact computation gives \(\nu_5(D_h)=\lfloor h/2\rfloor\) for every \(2\le h\le21\). This rules out the proposed counterexample in the tested range, not at higher genera or other primes.

The scan checked all **2,567,268** partitions of \(3h-3\) across these genera, setting \(a_i=1+\mathrm{part}_i\) and retaining every \(\tau_2\). For each tuple it computed \(N=CI\bmod 5^{54}\) by normalized labelled DVV, with \(C=24^h h!\prod_i(2a_i+1)!!\). Whenever \(k=\nu_5(C)-\lfloor h/2\rfloor>0\), the residue was zero modulo \(5^k\). Every genus also had a tuple attaining equality. The upper bounds therefore do not depend on the minimum-mark reduction.

At genus 21, none of the **966,467** tuples exceeded exponent 10. Of the 193,605 tuples with \(n\equiv4\pmod5\), exactly 4,110 attained 10: 4,100 at \(n=14\) and 10 at \(n=19\). The supplied lower witness also matched the DVV residue:
\[
\left\langle\tau_2^9\tau_3^2\tau_{23}\tau_{26}\right\rangle_{21}
=\frac{240668304987288186488534304523165930114728977}
{172965726737810729694190703172648960000000000}.
\]
Its numerator is prime to 5 and its denominator has valuation 10, settling **\(\nu_5(D_{21})=10\)**. The apparent genus-5 hit was a partition-indexing error: exact recomputation gives \(\langle\tau_2^2\tau_4\tau_8\rangle_5=27629/33177600\), with denominator exponent 2, not an excess.
