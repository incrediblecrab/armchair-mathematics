REPORT:

**No counterexample exists in this height-lift family for \(p=11\) or \(13\).** I solved the unsplit-slope equations over \(\mathbb F_p\) for every slope triple, then counted normalized secant directions \((1,\Delta f/\Delta t,\Delta h/\Delta t)\) for every nonplanar solution class.

| \(p\) | Slope triples tested | Triples of quotient dimension \(0,1,2\) | Direction count → distinct nonplanar classes |
|---|---:|---:|---|
| 11 | 35 | \(25,10,0\) | \(17\to1\) |
| 13 | 56 | \(36,18,2\) | \(20\to1,\ 26\to6,\ 32\to16,\ 38\to4\) |

The search is exhaustive **for counterexamples**: with \(d=(p+3)/2\) base slopes and \(u\) unsplit slopes, a lift determines at least \(u+2(d-u)=p+3-u\) directions. Thus at most \(p\) directions requires \(u\ge3\). Setting \(h(0)=h(1)=h(2)=0\) removes exactly the affine heights \(a+bt+cf(t)\), since those three base points are noncollinear. Nonzero scaling preserves the count.

For both primes, the lowest-count class **among lifts with at least three unsplit slopes** has the simple representative \(h(0)=1,\ h(t)=0\) for \(t\ne0\). Each base slope \(m=\pm1\) gives \((p+1)/2\) directions: one horizontal direction and one with third coordinate \(-1/t\) for each nonzero \(t\) on that branch. Each of the other \((p-1)/2\) slopes gives just one. The totals are exactly **17** and **20**, respectively. This rules out the proposed construction, not counterexamples outside it.
