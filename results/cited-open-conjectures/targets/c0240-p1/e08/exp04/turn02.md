REPORT:
No counterexample. In every tested parity-coset construction, the exact maximum was \(2^{|D|}\) words: the conjectured density was attained, never exceeded.

| Group and parameters | Cases | Admissible cosets, including \(U\) | Maximum compatible cosets | Maximum words |
|---|---:|---|---:|---:|
| \(\mathbb Z/42\), every nonempty \(J\subseteq W\) | 255 | 14 in 252 cases; 17 in one; 21 in two | 8 | \(8\cdot128=1024\) |
| \(\mathbb Z/31\), four nonzero orbits | 210 | 16 in every case | 16 | \(16\cdot256=4096\) |
| \(\mathbb Z/31\), the zero orbit and three nonzero orbits | 120 | 16 in every case | 16 | \(16\cdot64=1024\) |

The test allowed different words of a difference coset to fit different translates of \(D\). XOR-shifting one chosen coset to \(U\) preserves all differences, so fixing \(U\) loses no candidate. In \(\mathbb Z/42\), exact clique search excluded nine compatible cosets even in the two cases with 21 admissible cosets. In \(\mathbb Z/31\), including the initial orbits of \(1,2,3,4\), the 16 cosets making up \(2^D\) were the only admissible ones.

The matching lower bound follows directly from the definition: take all holes \(H\subseteq D\). Every pairwise union, including a self-pair, lies in \(D\), so the corresponding complements intersect in a set containing \(B\). **The tested construction is exhausted; the conjecture for unrestricted families remains unresolved.**
