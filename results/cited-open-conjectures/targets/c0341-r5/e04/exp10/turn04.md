REPORT:

**The proposed icosahedral family contains no counterexample.** Every qualifying subdivision admits a \((7:3)\)-coloring, so \(\chi_f\le 7/3\). This exclusion is exhaustive for the hypothesis, not just for the 1,536 sampled minimal length vectors. Conjecture 1 remains unresolved in general.

The key reduction is that there are only **six odd faces**. Suppose a plane graph of odd girth at least nine with at most six odd faces fails to admit a \((7:3)\)-coloring, and choose one with the fewest vertices. It is 2-connected: block colorings glue by permuting the seven colors at cutvertices, and passing to a block cannot increase the number of odd faces. By the Klostermeyer–Zhang odd-girth folding lemma [16], at odd girth nine a face of length other than nine admits a fold preserving odd girth. At odd girth greater than nine, any facial distance-two fold is safe for the threshold nine: a new odd cycle of length at most seven would lift to an odd closed walk of length at most nine. A fold cuts off a digon and shortens the face by two, so it does not increase the odd-face count; a coloring after the fold pulls back. Thus **every face of a smallest obstruction has length nine**.

There must then be two, four, or six faces. The two-face case is the colorable 9-cycle. For four or six faces, suppressing degree-two vertices and splitting higher-degree vertices into trivalent trees with length-zero edges gives a bridgeless cubic plane core. Euler’s formula gives four or eight core vertices, respectively. Enumerating these cores, their sphere embeddings, and all nonnegative edge lengths with perimeter nine on every face gave:

| Faces | Core maps tested | Length assignments | Passing every odd-cycle test | Verified \((7:3)\)-colorings |
|---:|---:|---:|---:|---:|
| 4 | 2 | 65 | 65 | 65 |
| 6 | 14 | 34,112 | 20,050 | 20,050 |

For **each** passing assignment, the computation found a triple from \([7]\) at every branch vertex and checked every path using integer arithmetic. For endpoint overlap \(h\), a path of length \(2s\) requires \(3-h\le s\); one of length \(2s+1\) requires \(h\le s\). These relations were independently checked by enumerating exact-length walks among all 35 triples, with disjointness as adjacency. Length zero forces equal triples, so the certificates descend through the split vertices. The seven colors give seven unit branch masses with marginal three, exactly as required.

In the direct icosahedral sample, 1,179 of 1,536 minimal vectors needed a nonfacial tight cycle to witness minimality. The best uniform-weight margin was \(3(46)-7(22)=-16\). The exhaustive coloring result is decisive where that margin alone is not: **no reweighting can yield \(3W>7A\)** on any subdivision in the proposed family.
