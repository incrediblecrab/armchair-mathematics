REPORT:

**No counterexample was found. The four-hive domination hypothesis holds for all 3,240 remaining rank-seven patterns, with no bound on partition size.** Every Horn-strict integral boundary in these patterns has Littlewood–Richardson coefficient at least four, so none can violate the stretching conjecture. Combined with the exclusions in the supplied research log, this rules out counterexamples through rank seven. The conjecture remains open in higher rank.

| Hive-fiber dimension | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Patterns certified, up to symmetry | 1,159 | 873 | 610 | 345 | 172 | 63 | 18 |

**Why the computation covers arbitrarily large gaps:** I triangulated each pattern’s boundary cone using rays primitive in the integral trace lattice. A half-open decomposition writes every strict integral boundary as \(b=w+\sum_i n_i v_i\), where \(w\) is a strict integral point in a fundamental parallelepiped, the \(v_i\) are feasible integral rays, and \(n_i\ge0\) are integers. Across 28,961,473 simplicial cones there were **29,211,887** representatives \(w\). Of these, 28,733,172 dominated a binary-gap four-hive seed; 201,777 were verified directly to have at least four LR tableaux; and the remaining 276,938 dominated one of those directly verified seeds. Thus every \(b\) dominates a verified seed \(s\). Saturation supplies an integral hive for \(b-s\); adding it to four distinct hives for \(s\) preserves their distinctness.

**Explicit check of the non-strict seed mechanism:** Take \(s=((2,2,1,1),(3,2,1,1,1),(4,3,2,2,1,1,1))\). Its coefficient is exactly four: its LR reading words, read right-to-left in each row from top to bottom, are `11212345`, `11213245`, `11223145`, and `11234125`. Put \(r=((1),(1^4),(1^5))\), padding all partitions to length seven. The minimum genuine Horn slacks of \(s,r,s+r\) are respectively \(0,0,1\). Hence \(s+Nr\) is Horn-strict for every integer \(N\ge1\), has fiber dimension seven, and inherits four distinct hives from the non-strict seed \(s\).
