REPORT:

**The parity-split simplex cannot give a counterexample.** The exact interval test found none, and a counting argument rules out the entire proposed family, including untested ranks and exponents.

Each of the \(r-1\) buckets of size \(2q-1\) contains only two types of terms, so it contains \(q\) identical terms. Remove one such block from each bucket. Each block has sum zero, and the remaining sequence \(R\) has length
\[
|R|=(2rq-r)-(r-1)q=(r+1)(q-1)+1=D(C_q^{r+1}).
\]
Tag each remaining term \(g\) as \((g,1)\in C_q^{r+1}\). By the Davenport constant, some nonempty tagged subsequence sums to zero. Its original terms therefore sum to zero and have length \(jq\), with \(1\le j\le r\) since \(|R|<(r+1)q\). Adjoin \(r-j\) of the removed blocks. This gives an indexed zero-sum subsequence of length exactly \(rq\), so **\(N_{rq}(S)>0\) for every split**, regardless of the signs or direction \(u\).

The exhaustive \(q=4,\ r=5\) computation agrees: among **33,554,432** parameter tuples, the numbers admitting exactly \(0,1,2,3\) successful nonzero shifts were respectively **\(0,\ 71{,}680,\ 1{,}074{,}688,\ 32{,}408{,}064\)**. In 256 sampled tuples each at \((q,r)=(8,5)\) and \((16,7)\), the minimum numbers of successful shifts were 1 and 4. Thus the parity obstruction can eliminate all but one shift, but it cannot eliminate the last. This rules out the hypothesis, not Conjecture 1.1.
