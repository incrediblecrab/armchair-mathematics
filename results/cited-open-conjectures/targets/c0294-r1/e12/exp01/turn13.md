REPORT:

**The charge hypothesis holds.** For \(t=0,\ldots,8\), take
\[
w(t)=\frac1{75}(0,0,3,6,14,22,30,38,75)_t.
\]
The exact minimum of \(\sum_v w(|d^+(v)-8|)\) over non-Hamiltonian orientations with four vertices in each of five classes is **1**. For \(B\sim\mathrm{Bin}(16,\tfrac12)\),
\[
20\,\mathbb E[w(|B-8|)]=\frac{18463}{24576}<1.
\]
By convex averaging, at least \(6113/24576\) of all four-per-class selections in every regular five-partite tournament with \(r\ge4\) are Hamiltonian. This proves the \(c=5,\ k=4\) case for every \(r\), not just \(r=11\). **No counterexample to the conjecture was found.**

The local minimum was certified in two cases, using integer costs \(75w\):

- **No cycle factor.** All 920 Hall-deficiency templates had cost at least 75. The bound is attained: start with five classes of size four, orient class \(i\) toward classes \(i+1,i+2\) modulo five, then reverse all eight outgoing arcs of one vertex. It becomes a sink; eight vertices have outdegree 9 and the other eleven have outdegree 8. This certifies sharpness, not a counterexample: the resulting orientation is not regular.
- **A cycle factor exists.** For a factor with the fewest cycles, the pair and triple checks certified an ordering in which every backward arc \(y\to x\) satisfies \(\operatorname{class}(\operatorname{succ}(y))=\operatorname{class}(\operatorname{pred}(x))\). The checks covered 50 pair and 57 triple length types, with 161 additional Hamilton-cycle blockers and 885,120 verified reverse-unit-propagation additions including terminal contradictions. With at least three cycles, the two end cycles forced integer cost at least 84. With two cycles, cost below 75 left only three possible shorter-cycle color words: `012`, `0102`, and `0123`. Their respective 32, 1, and 4 candidate backward-arc incidence multisets all failed the necessary successor constraints.

At the original target \(r=11\), exact averaging over all 69 sorted root profiles gives the stronger bound **at least 2,053,249,770,000 Hamiltonian selections out of 3,913,539,300,000**. The worst profile was \((5,5,6,6)\).

The structural CNFs, cycle blockers, and replayed proofs were archived as `k4-structural-exf9oceu.zip`, SHA-256 `4f80aea9344a2eb9a37893ae1c305415a30577f77aef16736d94058756731c20`.
