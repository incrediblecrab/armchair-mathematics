REPORT:

No counterexample. At \(Y=200\), the construction forces \(w=0,\ldots,28\) to fail, but **\(w=930\) gives an exact divisor sum of \(8\)**. This one value and its negative contribute \(64\) representations to \(r_f(2p)\), so Proposition 7.1 rules out omission for \(n=(p-1)/10\).

To reproduce the target, take
```text
A = 5963006512550718759164254884728104465982384642510986707859139761391
M = 14187784967830709134353003053873250674066548007363693446520024201160
```
The least prime \(p>e^{2000}\) in the class \(A\bmod M\) is
\[
p=A+M\left(25+\left\lfloor\frac{e^{2000}-A}{M}\right\rfloor\right).
\]
The 24 preceding progression members above the threshold were certified composite: 18 by small divisors and six by base-2 Fermat witnesses.

**Exact certificate.** Put \(R=(2p-25\cdot930^2)/(2\cdot89\cdot929)\). The residual factors as \(2\cdot89\cdot929\cdot R\), with \(89,929,R\) distinct primes congruent to \(1\bmod4\). Cyclotomic primality checks were run for both \(p\) and \(R\). Thus \(\sum_{d\mid 2p-25\cdot930^2}\chi_4(d)=2^3=8\).

The positive result can also be checked **without a primality prover**. Set \(s=2^{(R-1)/4}\bmod R\). Run the Euclidean algorithm from \(R,\min(s,R-s)\) to the first remainder \(a\) with \(a^2\le R\), and set \(b=\lfloor\sqrt{R-a^2}\rfloor\). Exact arithmetic gives \(a^2+b^2=R\). Since \(191^2+359^2=2\cdot89\cdot929\), this reconstructs the witness
\[
2p=(191a-359b)^2+(359a+191b)^2+25\cdot930^2.
\]

The forced prefix grew: for \(Y=200,400,800,1600\), its endpoint \(V\) was respectively \(28,48,104,225\). But at \(Y=200\), between **164,773 and 164,774 per million** positions in the full interval \(1\le w\le\lfloor\sqrt{2p}/5\rfloor\) survive every odd-valuation blocker \(q\equiv3\bmod4\) through 200. The least witness is bounded by \(33\le |w|_{\min}\le930\); 60 smaller positive positions remain undecided. The construction works for delaying a witness, but the tested target is represented, not omitted.
