REPORT:

**No counterexample.** For every tested 25-term core \(B\) in \(C_5^4\), **every unrestricted nine-term extension already contains a zero-sum twenty**. A counterexample at the conjectured threshold \(36\) needs eleven avoiding additions. This rules out the tested families, not the conjecture.

Of the twelve proposed twists, eleven had a full deletion layer. For the exception \((d,a)=(3,1)\), the exact counts of avoiding extension multisets at lengths \(0,\ldots,5\) were \((1,175,1107,71,3,0)\). Of the 100 proposed normalized split-fibre seeds, 96 had a full layer and four had a kernel certificate.

The exclusion persisted when the height multisets varied over **all** choices preserving total sum zero and absence of a zero five:

| Boolean-prefix fibre sizes, in prefix order \(0,\ldots,7\) | Normalized assignments covered |
|---|---:|
| Exceptional profile \((7,4,4,0,4,0,5,1)\) | 2,195,200 |
| Split profile \((0,3,3,4,3,4,4,4)\) | 329,417,200 |
| Exactly one size-five fibre, all others at most four; six prefix representatives | 2,101,904,000 |

The decisive identity was \(N_{20}(BT)=\sum_{j,v}N_{5+j}^{v}(B)N_j^{v}(T)\), by complementation in \(B\). A full \((5+j)\)-layer forces a witness after \(j\le7\) additions. If \(\Sigma_{10}(B)\) contains a functional kernel, any nine additions have a five-term sum in that kernel by EGZ in \(C_5\). Only four normalized assignments needed unrestricted search instead of either certificate; each had avoiding multiset counts \((1,188,1690,171,15,1,0)\) at lengths \(0,\ldots,6\).

**Reproducible near miss.** Encode \((x,y,z,h)\) by \(125x+25y+5z+h\). The length-30 sequence
\[
1^{[4]}2^{[3]}5^{[4]}9\,25^{[4]}30\,34^{[4]}125^{[8]}159
\]
has indexed \(N_{20}=0\), but the minimum after appending any one of the 625 group elements is already \(1,624\). Appending \(25,125,5,25,125,530\) gives length 36 with **\(N_{20}=858,234\)**. The independent sum over all 156 projected zero counts was \(226,651,314,660=31\binom{36}{20}+125(858,234)\).
