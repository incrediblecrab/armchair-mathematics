REPORT:

**No counterexample exists at \(n=8198\).** The exhaustive search found exactly two Boolean profiles of degree at most \(8194\): the two constants. Thus \(\Delta(8198)\le 3\), without assuming reflection symmetry. This confirms the hypothesis at this size, not the conjecture for all \(n\).

After normalizing \(F(0)=0\), the order-\(8198\) and order-\(8197\) stride constraints left 4096 assignments to the two eight-bit tails. The four order-\(8195\) differences modulo \(8191\) reduced these to 16; modulo 2, only the all-zero tails survived.

For \(H(k)=F(k)+F(8198-k)\), the sieve used all 463 primes from \(8191\) down to \(4111\). At each prime \(p\), with \(d=8198-p\), it enumerated ternary prefix extensions satisfying
\[
\sum_{k=0}^{d}(-1)^k\binom dk(d-2k)^rH(k)\equiv0\pmod p,\qquad r=0,2,
\]
retaining the palindrome and order-\(8196\) stride constraints. The modular prefix count went from \(118{,}560{,}413\) at \(p=5591\) to \(223{,}767\), then \(52\), then \(1\) at \(p=5569\). At the final prime, only \(H(0)=\cdots=H(4087)=0\) survived.

The three order-\(8196\) stride equations then each isolated one of \(F(4098),F(4099),F(4100)\), with coefficient \(\binom{12}{6}\equiv241\not\equiv0\pmod{683}\), forcing all three to zero. That left exactly \(3^{10}=59{,}049\) assignments to \(H(4088),\ldots,H(4097)\). **Only the all-zero assignment** satisfied the exact integer equation
\[
M_0=\sum_{k=4088}^{4097}(-1)^k\binom{8198}{k}H(k)=0.
\]
Thus no singleton pair required orientation. The unique normalized survivor had exact moments \((M_0,M_1,M_2,M_3)=(0,0,0,0)\); complementation restores only the other constant.
