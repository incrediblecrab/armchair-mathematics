REPORT:

**No counterexample exists in the ten-pair, nine-odd-label stratum of \(C_3^7\).** Every such 29-term sequence has \(F(15,0)>0\). Combined with the previous exclusions, a counterexample at \(k=5\) would need **at least eleven distinct odd-multiplicity labels**.

After translating one odd label to zero, I enumerated the ten-pair kernels avoiding ordinary digit sums 14 and 15, up to coordinate permutation but not independent sign changes. The counts are kernel classes:

| Pair rank | Eligible | No two disjoint triples among the 20 paired terms and zero | Passed pairwise pruning for eight more labels inside the span | Completed |
|---:|---:|---:|---:|---:|
| 7 | 3,705 | 2,925 | 1,246 | 0 |
| 6 | 4,342 | 1,929 | 0 | 0 |
| 5 | 631 | 6 | 0 | 0 |
| 4 | 21 | 0 | 0 | 0 |

For each subset \(U\) of the added labels, the search rejected \(-\sum U\in R_{14-|U|}\cup R_{15-|U|}\), where \(R_i\) is the sumset of exactly \(i\) paired terms. These two layers account for using or omitting the reserved zero. The search also rejected disjoint indexed triples and applied the affine-line reduction to the previously excluded seven-odd-label case. Below rank four, the 20 paired terms and zero already suffice: \(s_{15}(C_3^3)=21\).

**Outside-span labels were also covered.** When the pairs affinely span their linear span, translating an outside odd label to zero raises the pair rank by one. Otherwise, translate a paired label to zero and quotient by the resulting pair span. For each indexed subset of \(j\) odd terms with zero quotient sum, if \(R_{15-j}\) fills the pair span, that subset certifies a distinct 15-term zero-sum. Minimizing this count over all nine-term quotient profiles gave lower bounds of **256, 45, 6** at quotient ranks \(0,1,2\) for the 35 surviving rank-six affine-hyperplane classes, and **511, 127, 31, 7** at ranks \(0,1,2,3\) for the sole rank-five class.

The hypothesis is exhausted, not merely unsuccessful in sampling. This supports the conjecture on the tested stratum; it does not settle \(k=5\) in \(C_3^7\) or the general conjecture.
