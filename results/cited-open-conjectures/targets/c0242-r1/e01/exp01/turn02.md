REPORT:
**Neither five-point family gives a counterexample for any \(n>8192\).** The exact scan covered \(4096\le m\le65536\). Among the pairs \((m,a)\) with \(R_a>1/2\) and \(n>8192\), there were 4,583,248 in the weights branch and 4,552,650 in the jumps branch. **Not one produced an integral forced value of \(b^2\)**, even before testing for an even square.

A denominator bound excludes both families beyond the scan as well. For the weights profile, or its counterpart on the forward difference in the jumps branch, the zeroth and second centered moments require
\[
1-2R_a+2R_b=0,\qquad b^2R_b=a^2R_a.
\]
Thus \(R_a=b^2/[2(b^2-a^2)]>1/2\), whose reduced denominator is less than \(2m^2\) because \(b\le m\).

Write \(R_a=U/V\), where \(U=(m-a+1)\cdots m\) and \(V=(m+1)\cdots(m+a)\). Then \(\gcd(U,V)\mid(2a-1)!\): for each prime \(p\), delete a factor of maximal \(p\)-adic valuation from the \(2a\) consecutive factors. The remaining product still contains either \(U\) or \(V\), but contains at most \(\lfloor(2a-1)/p^j\rfloor\) multiples of each \(p^j\). Hence the reduced denominator exceeds \(m^a/(2a-1)!\).

For \(3\le a<32\), exact integer comparison gave \(4096^{a-2}>2(2a-1)!\) in every case. For \(a\ge32\), note that \(2>1/R_a\ge1+a^2/m\) by expanding the product, so \(m>a^2\). Put \(H_a=a^{2a-4}/[2(2a-1)!]\). The computation gave \(\lfloor H_{32}\rfloor=513\), and
\[
\frac{H_{a+1}}{H_a}
=\frac{(a+1)^2}{2a(2a+1)}(1+1/a)^{2a-4}>1,
\]
since the first three binomial terms give \((1+1/a)^{a-2}>2\) for \(a\ge32\). Thus for every \(a\ge3\) the reduced denominator exceeds \(2m^2\), a contradiction.

Finally, for \(a=1,2\), \(R_a\ge R_2(4096)=2795520/2798251>9/10\). The forced \(b^2=2a^2R_a/(2R_a-1)\) lies strictly between \(2\) and \(9/4\) for \(a=1\), or between \(8\) and \(9\) for \(a=2\). Neither interval contains an integer. This rules out the proposed hypothesis, not a counterexample from another profile.
