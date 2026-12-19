REPORT:

**No counterexample exists among three- or four-block invariant families in the tested range.** For all 195 triples with \(14\le n\le26\) and \(2\le p\le q\le6\), the exact search exhausted all 6,705 three-block and 13,530 four-block instances, up to relabeling blocks. **Zero timeouts and zero unattempted cases remain.** The last 24 cases to resolve all had \(p=q=2\).

For each triple, I computed the best product cardinality \(M\) over every legal split using Katona’s one-factor formula. For each block partition, I discarded self-incompatible profiles and searched for a compatible clique of weight at least \(M+1\), assigning each profile \(x\) its exact weight \(\prod_i\binom{d_i}{x_i}\). No such clique existed. This rules out arbitrary combinations of profiles, not just profiles drawn from competing products.

One tight case was \((n,p,q)=(24,2,2)\) with blocks \((6,6,6,6)\). Take exactly the profiles satisfying \(x_1+x_2\ge7\) and \(x_3+x_4\le5\). This product has \(1586^2=2{,}515{,}396=M\) sets. Both pairwise minima are exactly 2: the thresholds guarantee them, and pairing profile \((4,3,3,2)\) with itself attains both. The search over all 1,890 self-compatible profiles ruled out weight \(2{,}515{,}397\).

The hypothesis is therefore ruled out in this range. The result supports product optimality but does not settle the conjecture for families without these block symmetries.
