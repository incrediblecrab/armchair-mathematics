REPORT:

No counterexample exists in the tested rank‑17 width‑three family. At \(q=4,\ k=r=17\), **all \(5{,}189{,}902{,}721{,}473{,}470=\binom{59}{38}\) high supports admit a 68-term zero sum using none of the five low terms.** From any fixed 64-term zero sum, at most 48 removals suffice. For splits that keep each tripled type together and have singleton masks \(0,1,2,3,4\), the sharp worst case is **five** removals.

The family takes three copies of 38 distinct masks from \(\{(4+t)2^i:0\le i<15,\ 0\le t<4\}\setminus\{4\}\), interpreting bits as coordinates in \(C_4^{17}\). The exact DP divided the 15 positions into three consecutive blocks of five. For every local support and length, it minimized the number of types used three times in a zero sum, then combined block lengths totaling 68. The worst support required exactly 16 fully used types under this block restriction. Thus every support has a witness with at least \((68-3\cdot16)/2=10\) types used once or twice, giving **\(N_{68}\ge 3^{10}=59{,}049\)** indexed choices regardless of the five additional terms. For the exchange bound, if \(a_i,w_i\) are the anchor and witness multiplicities on high type \(i\), identical copies can be aligned. Summing \(\min(a_i,w_i)\ge 2a_i/3-\max(2-w_i,0)\), with \(\sum a_i\ge59\), guarantees at least 16 shared indices.

The cutoff-five search exhausted **11,639,478,131,450,400** splits keeping triples together. A sharp example has singleton masks \(1,2,3,4\) in \(A\), singleton \(0\) in \(B\), and three copies of each listed mask:
```text
A: 5 6 7 8 12 16 20 24 40 48 64 96 160 192 256 320 512 640 768 896
B: 1024 2048 3072 4096 5120 6144 7168 8192 10240 12288 14336 16384 20480 24576 28672 32768 40960 49152
```
Remove \(1,4,5,5,5\); add \(0\) and two copies each of \(1024,3072,4096,6144\). Both sums are zero. No shorter exchange works: the coordinate spans are disjoint, \(A\) has no zero sum of lengths 1–4, and \(B\) has none of length 4. Unrestricted indexed DP on all 119 terms gives **\(N_{68}=4{,}869{,}187{,}261{,}627{,}755{,}968{,}412{,}954\)**.

This family is ruled out as a source of counterexamples to Conjecture 1.1. Whether five removals always suffice when triples are split remains unresolved.
