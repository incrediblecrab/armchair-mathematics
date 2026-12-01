REPORT:

**No counterexample among the 52 matroids.** For every one of the 26 bridge masks over both \(\mathbb F_2\) and \(\mathbb Q\), the gamma polynomial \(G\) had degree five, its square-free part had degree five, and its Sturm variations at \((-\infty,0)\) were \((5,0)\). Thus every \(H^*\) had ten simple negative zeros in reciprocal pairs. Every nonempty mask had one additional simple zero at \(-1\).

The field change had the intended effect: after contraction, each projective-plane restriction had rank six over \(\mathbb F_2\) and seven over \(\mathbb Q\), while the full ranks agreed. In all 26 matched pairs, the binary field gave a smaller minimum adjacent gamma-root magnitude ratio. But the closest pair was still separated by a factor between **3.97679 and 3.97680** over \(\mathbb F_2\), versus **3.98246 and 3.98247** over \(\mathbb Q\), by rational root isolation. Both minima occurred in the triple-mask class represented by \(\{1,2,3\}\). Neither field approached the proposed \(1.1\) threshold.

**Exact polynomials.** Each entry gives \((g_0,\ldots,g_5)\), specifying \(G(t)=\sum_i g_it^i\) and \(H^*(x)=\sum_i g_i x^i(1+x)^{r-1-2i}\). The empty mask has \(r=11\); all others have \(r=12\). Edges and diagonals refer to the pentagon \(1,4,3,2,5,1\); complements are in \(\{1,2,3,4,5\}\).

| Bridge mask | \(\mathbb F_2\) | \(\mathbb Q\) |
|---|---|---|
| Empty | `34, 52071, 2865818, 23908463, 35870892, 5016303` | `43, 67745, 3734672, 30989722, 46146198, 6399875` |
| Singleton | `34, 104661, 9318442, 126449249, 353876284, 162554473` | `43, 136119, 12122536, 163514986, 454183499, 207012990` |
| Edge | `98, 266237, 22357178, 290831907, 786442424, 350769524` | `123, 341383, 28685880, 371254623, 997099218, 441468864` |
| Diagonal | `130, 356597, 29509982, 379179140, 1014955593, 448784948` | `163, 455231, 37650412, 481061548, 1278554241, 561129226` |
| Complement of edge | `248, 603320, 47925181, 599723681, 1572894151, 683775471` | `309, 762910, 60597088, 754489518, 1965680114, 848409246` |
| Complement of diagonal | `298, 721641, 56702992, 704025243, 1835240732, 793843763` | `371, 909815, 71442692, 882413304, 2284823268, 981242826` |

The flat recursion of Propositions 4.6–4.7 and an independent Möbius computation from Theorem 4.1 gave the same polynomials. There is also a short certificate checkable directly from the table: **every** \(G\) has signs \(+,-,+,-,+,-\) at \(0,-1/1000,-1/32,-1/4,-1,-8\), respectively. These cuts isolate all five roots for both fields at once. The tested overlaps therefore support Conjecture 7.3 and give no near-collision signal for escalating to larger masks; they do not settle the general conjecture.
