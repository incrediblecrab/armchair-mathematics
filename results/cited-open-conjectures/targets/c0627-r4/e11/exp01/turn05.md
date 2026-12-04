REPORT:

**The thirteen-triple hypothesis holds by exhaustive computation.** Every length-68 sequence in \(C_9^4\) with thirteen disjoint triples whose sums vanish modulo \(3\) has a 36-term zero sum. No counterexample to Conjecture 1.1 was found; any witness at \((q,r,k)=(9,4,4)\) must have at most twelve such disjoint triples.

The weight-13 census tested **101,750** token profiles, counting labeled choices of doubled points on one representative per affine cap orbit. Of these, **87,543** missed a twelve-token zero sum. The five-list filter initially left **354** profiles, but none survived either list beginning with three mass-2 blocks:

| Reserve block masses | Rejected by a full sumset | Remaining assignments proved infeasible | Survivors |
|---|---:|---:|---:|
| \((2,2,2,2)\) | 86,646 | 897 | 0 |
| \((2,2,2,3)\) | 86,648 | 895 | 0 |

**The reserves force one of those two lists.** If the 29 reserves contain no residue-zero triple, their support is a cap of size \(t=15,\ldots,20\), with exactly \(29-t\) doubled residues. For \(t\le17\), choose 15 support points including 12 doubles; for \(t\ge18\), choose 18 including 9 doubles. All **798,980** marked cases of the first type and **972,400** of the second admitted three index-disjoint residue-zero sixes. The remaining eleven indices supply a residue-zero block of length six or nine by \(D(C_3^5)=11\), appending coordinate \(1\). If the reserves instead contain a triple, it is the fourteenth disjoint triple; an independent recheck of all 19 mass lists for that branch also left zero survivors.

Thus every lift gives a nine- or 36-term zero sum, without specializing to fifteen carriers. A nine-term zero sum also forces a 36-term one here: while at most 27 terms have been set aside, \(D(C_9^5)=41\) supplies another disjoint block of 9, 18, 27, or 36 terms. Starting with a nine, when the accumulated length first reaches 36, some blocks total exactly 36. This excludes the entire tested class, not the unrestricted conjecture.
