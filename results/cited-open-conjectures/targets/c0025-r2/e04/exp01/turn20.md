REPORT:

**No strict counterexample was found.** The smallest exact sporadic proportion computed here was \(\delta(\mathrm{Co}_3/(\mathrm{McL}:2))=47621/149040\), above \(89/325\). The cyclic-subgroup sieve also excluded actions for which stabilizer-order divisibility alone was inconclusive. The evidence supports the proposed bound, but the sporadic search is incomplete.

**Exact certificate for the degree-276 action.** Take \(\mathrm{Co}_3\) as the stabilizer of a norm-6 Leech lattice vector \(v\), acting on the 276 unordered decompositions \(v=w+w'\) into norm-4 vectors. Counting fixed points on representatives gave the following complete list of missed classes, grouped by element order and centralizer order. Each ordinary class has size \(495766656000/|C_G(g)|\).

| Element order | 3 | 6 | 6 | 9 | 15 | 18 | 21 | 23 | 24 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(\lvert C_G(g)\rvert\) | 4536 | 72 | 1296 | 162 | 15 | 18 | 21 | 23 | 24 |
| Ordinary classes missed | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 2 | 1 |

The rational-class counts sum to \(|G|\); in particular, only **one** of the two order-24 classes was missed. Summing the missed sizes gives \(D=158406494400\) and \(325D-89|G|=7358878296000>0\).

**Where the sieve mattered.** For either degree-176 embedding \(H=\mathrm{PSU}_3(5):2<\mathrm{HS}\), orders 11 and 15 alone give only \(2/11+1/15\). But \(H\) has two cyclic-subgroup classes of order 8 against three in \(G\), forcing another \(1/16\). At order 4 the ambient centralizers have orders \(64,256,3840\); one of the two subgroup classes has centralizer order \(240\), compatible only with \(3840\). Thus at least another \(1/256\) is missed. Together these give the embedding-independent certificate
\[
\delta(G/H)\ \ge\ \frac2{11}+\frac1{15}+\frac1{16}+\frac1{256}
=\frac{13301}{42240}>\frac{89}{325}.
\]

A tighter **lower bound, not an exact proportion**, came from \(\mathrm{Co}_1/((A_4\times G_2(4)):2)\). Orders \(9,11,18,22,23,33,35,36\) are absent from the stabilizer. In particular, a Sylow 3-subgroup of \(G_2(4)\) has exponent 3, and an order-35 element would require at least eight dimensions in its six-dimensional symplectic representation. The certified masses of these eight orders sum to
\[
\frac1{243}+\frac1{66}+\frac1{27}+\frac1{22}+\frac2{23}+\frac1{33}+\frac1{35}+\frac1{36}
=\frac{2370101}{8607060}>\frac{89}{325}.
\]
For \(\mathrm{Suz}/(3.\mathrm{U}_4(3).2)\), just orders \(11,13,20\) suffice: their missed mass is \(1/11+2/13+1/20=843/2860\).

**Unresolved:** there is no complete maximal-embedding inventory from this computation. In particular, the untested embeddings in \(J_3,J_4,\mathrm{He},\mathrm{Ru},\mathrm{O'N},\mathrm{HN},\mathrm{Ly},\mathrm{Th}\), the Baby Monster and the Monster, and the remaining Fischer-group embeddings are not exclusions. No sieve survivor was certified to violate the inequality; the supplied Tits-group example remains an equality, not a counterexample.
