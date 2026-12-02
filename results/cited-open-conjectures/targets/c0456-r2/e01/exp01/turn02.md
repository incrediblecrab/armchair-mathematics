REPORT:

**Proposition 1.4 is true.** Conjecture 1.1 states exactly that \(16\alpha(G)\ge 5|V(G)|\) for every \(C_4\)-free planar graph \(G\). The computation certifies the 16-vertex equality graph needed to prove the equivalence; it does not settle the conjecture itself.

**Exact certificate.** The vertices of \(H\) are \(0,\ldots,15\). Each row lists the neighbors larger than its label, so each edge appears once:
```text
0: 1 4 10       1: 2 10       2: 3 11       3: 4 11
4: 9 14         5: 6 9 12     6: 7 12       7: 8 13
8: 9 13         9: 14        10: 15        11: 15
12: 15         13: 15        14: 15        15: -
```
A planar embedding is given by these oriented facial cycles. They use every directed edge once, with \(16-26+12=2\):
```text
(0 1 10)           (0 10 15 12 5 9 4)   (0 4 3 2 1)
(1 2 11 15 10)     (2 3 11)             (3 4 14 15 11)
(4 9 14)           (5 12 6)             (5 6 7 8 9)
(6 12 15 13 7)     (7 13 8)             (8 13 15 14 9)
```
Of the 120 unordered vertex pairs, 59 have zero common neighbors and 61 have one. None has two, ruling out every four-cycle, induced or not. The set \(\{10,11,12,13,14\}\) is independent. Exhaustive enumeration of the 8,008 six-vertex subsets gave the following counts:

| Induced edges | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Six-vertex subsets | 0 | 456 | 1,744 | 2,596 | 2,026 | 948 | 216 | 22 |

Thus \(\alpha(H)=5\) exactly.

**Why this proves the equivalence for every \(t\ge2\).** Write \(t-1=5q+r\), \(0\le r<5\). The disjoint union of \(q\) copies of \(H\) and \(r\) triangles is \(C_4\)-free and planar, has independence number \(5q+r=t-1\), and has order \(M=16q+3r=\lfloor16(t-1)/5\rfloor\). By heredity this gives \(\mathrm{PR}(C_4,K_t)\ge M+1\). Under Conjecture 1.1, every graph in the class of order \(M+1\) has independence number at least \(5(M+1)/16>t-1\), giving equality. Also \(M+1=3t+\lfloor(t-1)/5\rfloor-2\).

Conversely, assume the Ramsey identities and take any nonempty graph \(G\) in the class. Put \(a=\alpha(G)\). If \(|V(G)|>\lfloor16a/5\rfloor\), an induced subgraph of order \(\lfloor16a/5\rfloor+1=\mathrm{PR}(C_4,K_{a+1})\) would contain an independent \((a+1)\)-set in \(G\), a contradiction. Hence \(16a\ge5|V(G)|\); the empty graph satisfies equality.
