REPORT:

**No counterexample in the prescribed family.** Across all 1,581 minimal tails \(u\) of lengths 1–10, there were 8,267 lower covers of \(01201u\) outside \(Hu\). Of these, 7,573 had zero defect. **Every zero source had exactly two positive upward reflection neighbors among ten**; none had zero or one.

| Tail length | Tails | Outside lower covers | Zero covers with exactly two detectors |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 3 | 3 |
| 3 | 4 | 9 | 7 |
| 4 | 9 | 22 | 18 |
| 5 | 19 | 59 | 50 |
| 6 | 41 | 146 | 128 |
| 7 | 87 | 359 | 321 |
| 8 | 185 | 859 | 778 |
| 9 | 394 | 2,033 | 1,860 |
| 10 | 839 | 4,776 | 4,407 |

I enumerated each ambient \(I_{vu}\) by subwords and counted reflection edges by deleting each letter of a reduced word for every upper endpoint, retaining nonreduced deletion products so jump edges were included. For every tail, all 134 elements \(h\le v\) satisfied \(q_{vu}(hu)=q_v(h)\). In particular, the protected \(z=01201212u\) had defect one and lay four ranks above each tested source: it was positive above \(x\), but was not itself a detector.

The shortest case shows why the construction misses. For \(u=d\), \(w=21201201201212d\), and \(x=01201\), one has \(|I_w|=268\) and \(d_w(x)=\ell(w)=15\). The two detectors are `10210212` and `21210210`, both of degree 16; the other eight upward neighbors have degree 15. Thus moving one cover outside the coset separates \(x\) from the protected positive without eliminating detection. This route is exhausted through tail length 10, not excluded for arbitrary tails.
