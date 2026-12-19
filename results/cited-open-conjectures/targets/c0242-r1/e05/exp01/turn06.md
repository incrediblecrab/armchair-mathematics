REPORT: **No counterexample exists at \(n=8195\): \(\Delta(8195)\le 3\).** After normalizing \(F(0)=0\), the zero profile was the only full survivor. This confirms the propagation hypothesis at this size, not the conjecture for every \(n\).

A deficit of at least four forces all four shifted differences of order \(8192\) to vanish. Reducing them modulo \(4\) and then modulo \(4093,4091,4079\) forced \(F=0\) on \([4079,4116]\). At \(h=8123\), joining all \(2^{24}\) assignments on each end strip retained exactly one pair, both zero. Later joins did produce nonzero partial assignments: the \(p=3989\) bridge retained 93, of which only one survived \(h=7963\). The final modular checkpoint had exactly one joint assignment: zero on \([0,2214]\), \([3121,5074]\), and \([5981,8195]\).

An exact integer test closed the two remaining gaps. If a selected weight remained, let \(t\) be the largest \(\min(k,8195-k)\) among selected weights, reflecting so that \(F(t)=1\). Then \(2215\le t\le3120\). Put \(u=8195-2t\). The test \(8195-t-k\) must pair to zero because twice its pairing is \(uM_0+M_1\). But after multiplying by \((-1)^t\), the weight at \(t\) contributes \(u\binom{8195}{t}\), its reflection contributes zero, and only odd \(j\) can cancel it. The pair at folded weight \(t-j\) can cancel at most \((u+2j)\binom{8195}{t-j}\). With \(q=3120/5076=260/423\) and \(u\ge1955\), the fraction of the main term that can cancel is at most
\[
\sum_{j\ge1,\ j\ \mathrm{odd}}\left(1+\frac{2j}{1955}\right)q^j
=\frac{4798235000988}{4846111180231}<1.
\]
Direct integer binomial sums also verified strict dominance for all 906 possible \(t\). Thus only the two constant profiles survive before normalization. Both have exact moment vector \((M_0,M_1,M_2,M_3)=(0,0,0,0)\), and neither is admissible in the definition of \(\Delta\).
