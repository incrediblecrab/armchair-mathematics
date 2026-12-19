REPORT:

No counterexample exists at \(n=8194\): the unrestricted search gives **\(\Delta(8194)\le 3\)**. This supports the conjecture at that size, not for all \(n\).

With \(F(0)=0\) fixed by complementation, the prime-power joins retained every outer assignment consistent with the four necessary window congruences. The 32-bit-per-side extension at \(h=5591\) produced 38,177 matches; the next shell at \(h=5581\) reduced them to two. At the final shell, \(h=4099\), exactly two outer assignments remained. On the blocks \([0,4095]\) and \([4099,8194]\), either both blocks were zero (\(t=0\)), or both were \(0,1,0,1,\ldots\) in increasing index order (\(t=1\)). Only weights \(4096,4097,4098\) remained free.

The four **exact integer** window sums vanished simultaneously for just one of the 16 completions: the zero profile. There is also a short independent check. Write \(b_i=F(4096+i)\) for \(i=0,1,2\). The top Newton coefficient of every completion satisfies
\[
\sum_{k=0}^{8194}(-1)^{8194-k}\binom{8194}{k}F(k)
\equiv 19t-b_0-5b_1-b_2 \pmod{31}.
\]
For \(t=1\) the right side lies in \([12,19]\); for \(t=0\) it vanishes only when all three bits are zero. Thus every **nonzero terminal completion** actually has full degree \(8194\).

The pruning method looks promising, but a small survivor count is not an exclusion. At \(n=8195\), one outer assignment remained through \(h=8147\); at \(n=8240,8241,8246,\ldots,8251\), two or three remained there. Those searches stopped before the 24-bit-per-side join at \(h=8123\), so none of those sizes is excluded.
