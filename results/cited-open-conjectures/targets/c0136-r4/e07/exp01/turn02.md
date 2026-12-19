REPORT:
No counterexample at \((g,p)=(14,5)\). None of the 1,684 proposed partitions gave a denominator divisible by \(5^8\); their maximum exponent was **6**, attained by 94 partitions. The exhaustive computation gave **\(\nu_5(D_{14})=7=\lfloor 28/4\rfloor\)**, with 890 partitions attaining 7.

I used exact labeled DVV recursion and reduced each integral before taking the lcm. Top degree requires \(\sum_i(a_i-1)=39\), so the 31,185 unrestricted partitions of 39 exhaust the defining lcm up to permutation; off-degree integrals contribute denominator 1. The result, independent of either search reduction, was
\[
D_{14}=8651197594047234113875464905734225920000000.
\]

An explicit maximizer is \(\lambda=(1^7,32)\), giving
\[
\left\langle\tau_2^7\tau_{33}\right\rangle_{14}
=\frac{3899374900254139}{1952377773931584552960000000}
\quad\text{in lowest terms.}
\]
Its denominator is \(5^7\cdot24990435506324282277888\), with the second factor coprime to 5. This rules out the proposed counterexample family and confirms the conjecture at this pair, not in general.
