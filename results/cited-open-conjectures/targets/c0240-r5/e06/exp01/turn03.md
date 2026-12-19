REPORT:
**No counterexample survived.** The exact computation rules out a strict excess over the star for every \(B\) with \(L_6\le 1/2\) at \(n=25,27,29\), without restricting which translates witness the intersections. Combined with the research log’s prior binary-basis certificates for \(L_6>1/2\), this gives maximum density **exactly \(2^{-|B|}\)** for every \(B\) at these three moduli. The prior certificates were not rerun here.

After the mean filter, I tested the exact witness-count tails for \(B\) and its complement separately. Only **113** oriented affine classes survived. Every one had \(|B|=5\), and the only possible minimum witness count for a strict gain was \(r=3\).

| \(n\) | Surviving classes | Realizable minimum triples \(R\), up to translation across classes | \(R\) needing a second-triple split | Largest bound after splitting / star size |
|---:|---:|---:|---:|---:|
| 25 | 23 | 2,116 | 220 | 844,026 / 1,048,576 |
| 27 | 43 | 4,687 | 3,068 | 3,534,416 / 4,194,304 |
| 29 | 47 | 5,922 | 5,886 | 14,746,795 / 16,777,216 |

The decisive step was to distinguish a large pool of possible members from a pairwise compatible family. For example, at \(n=29\), \(B=\{0,1,5,10,12\}\) and minimum signature \(R=\{0,8,16\}\) leave **19,040,387** sets with at least three witnesses meeting \(R\), more than the star’s **16,777,216**. But either \(R\) is the family’s only three-witness signature, or there is a second one \(Q\). In the first case I counted the exact pool of sets with signature \(R\) or with at least four witnesses meeting \(R\). In the second, every member must contain a witness in \(R\cap Q\), or one witness from each of \(R\setminus Q\) and \(Q\setminus R\). Exact single- and double-witness counts bounded every such branch below the star.

Thus the proposed search is exhausted at these moduli. The evidence supports the conjecture; it does not settle other \(n\).
