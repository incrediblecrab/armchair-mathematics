REPORT:
**No counterexample. Two equal Katona cores sharing one coordinate are strictly smaller than a disjoint product for every admissible \(a>t\).** Exact computation found 16,256 strict losses, no ties, and no wins over all \(3\le a\le256\), \(1\le t<a\), \(a\equiv t\pmod 2\). Maximizing over every disjoint split confirmed that core sizes \(a,a-2\), with one free coordinate, attained the product benchmark in every case.

**Exact certificate.** On \(n=2a-1\) coordinates, require at least \(h=(a+t)/2\) ones on \([1,a]\) and at least \(h\) zeros on \([a,2a-1]\). Any two members have at least \(2h-a=t\) common ones on the first core and \(t\) common zeros on the second. Write \(H(d,j)=\sum_{i=j}^d\binom di\), \(S=H(a,h)\), and \(K=\binom{a-1}{h-1}\). Conditioning on the shared bit gives candidate cardinality \(C=2H(a-1,h)H(a-1,h-1)\). The disjoint product has cardinality \(P=2S H(a-2,h-1)\). Their exact gap satisfies
\[
2(a-1)(P-C)=K\big((a-1)K-(t-1)S\big).
\]
The sign needs no numerical extrapolation: telescoping gives \(aK=\sum_{i=h}^a(2i-a)\binom ai\ge tS\). Thus the bracket is at least \((a-t)S/a>0\). This single feasible product rules out the candidate at every parameter, even without proving the split optimal.

At **\((n,p,q)=(19,2,2)\)**, the candidate has \(2\cdot130\cdot256=66{,}560\) sets versus the product maximum \(2\cdot386\cdot93=71{,}796\): a deficit of **5,236 sets**. At fixed \(s=t/a\), the relative deficit shrank as predicted: for \(s=1/4,1/2,3/4\) at \(a=8192\), the exact values of \(\lfloor10^6a(1-C/P)\rfloor\) were \(998067,999512,999783\), respectively, consistent with a leading deficit of \(1/a\). The construction approaches the benchmark from below; it does not resolve the general conjecture.
