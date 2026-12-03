REPORT:

No counterexample exists in the specified 128-bit band family at \(n=8437\). The search exhausted all \(2^{129}\) profiles with left tail fixed to zero: 128 independent band bits and either right-tail value. Complementation covers the remaining profiles.

At each prime \(4283,4273,4271,4261,4259,4253,4243,4241,4231,4229,4219\), the survivor counts were **(1, 1)** for right tails 0 and 1, respectively. The number of exposed bits rose from 0 to 128; every matching assignment was retained.

The right-tail-0 survivor was constant zero. The only nonconstant survivor had tails \((0,1)\) and band bits \(0^{64}1^{64}\) in increasing weight order: \(F(k)=1\) exactly when \(k\ge4219\). Its four exact integer window sums were
\[
(S_0,S_1,S_2,S_3)=
\left(-\binom{8433}{4218},\ \binom{8433}{4217},\
      -\binom{8433}{4216},\ \binom{8433}{4215}\right).
\]
All four are nonzero. In fact, its zeroth full-row moment is \(-\binom{8436}{4218}\ne0\), so its degree is exactly \(8437\) and its deficit is zero. This rules out the band hypothesis, not a counterexample elsewhere.
