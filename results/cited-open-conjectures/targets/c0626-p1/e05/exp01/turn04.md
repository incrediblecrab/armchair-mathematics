REPORT:

Every length-29 sequence in \(C_3^7\) with exactly three odd multiplicities has a 15-term zero sum. The exact minimum is **\(N_{15}=1\)**. This rules out the proposed counterexample family at \(k=5=\lceil D(C_3^7)/3\rceil\).

The systematic-code search recovered **30** depth-six tagged forms and **none** at depth seven. The 30 forms reduce to 22 representatives under prefix-column and tagged-row permutations. For those representatives, the indexed subset-count computation tested **105,081,020** ordered distinct singleton cases, with **zero** cases having \(N_{15}=0\) and **2,910** attaining \(N_{15}=1\). These counts exclude \(t=0\), where \(U\cdot a\cdot b\) is already a 15-term zero sum.

A sharp example is \(U=0^{[7]}\cdot e_1\cdots e_6\), with \(a=0\), \(b=-\sum_{i=1}^7e_i\), and \(c=-e_7\). Its unique witness consists of all 15 indexed zeros: the seventh coordinate prevents taking either \(b\) or \(c\), and each remaining \(e_i\) occurs only twice.

Together with the one-odd-multiplicity exclusion, this shows that any counterexample in \(C_3^7\) at \(k=5\) must have **at least five odd multiplicities**. The unrestricted case and the general conjecture remain undecided here.
