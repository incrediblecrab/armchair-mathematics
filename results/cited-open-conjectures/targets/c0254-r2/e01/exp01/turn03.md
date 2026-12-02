REPORT:
**No counterexample.** Every hub graph in the two-round search admits a 2-quasi-bisection. Every tested triple of pairwise nonisomorphic rooted branches even admits an exact 2-bisection. The proposed obstruction can also be ruled out at every recursion depth for these bases.

I enumerated all 105 edge orbits of the 26 connected simple bridgeless cubic graphs on at most 10 vertices. For each subdivision, I computed the attainable imbalances \(D=|B|-|W|\) by port color and number of same-colored port neighbors, rejecting any coloring with monochromatic degree greater than one. Joining branches with these full tables gave the following cumulative counts:

| Maximum branch depth | Distinct full tables | Unordered table triples | Min \(\lvert D\rvert=0\) | Min \(\lvert D\rvert=2\) | Min \(\lvert D\rvert\ge4\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 9 | 165 | 164 | 1 | 0 |
| 1 | 15 | 680 | 678 | 2 | 0 |
| 2 | 30 | 4,960 | 4,957 | 3 | 0 |

**The three near misses are reproducible.** Let \(A\) be \(K_{3,3}\) with one edge subdivided at its port. Form \(B\) by attaching two copies of \(A\) to a new port, and \(C\) likewise from two copies of \(B\). Their exact black-port rows, ordered by loads 0 and 1, are \(A=(\varnothing,\{1\})\), \(B=(\{-1\},\varnothing)\), and \(C=(\{3\},\{1\})\). The hub triple \(AAA\) has full spectrum \(\{-2,2\}\); \(BBB\) and \(AAC\) both have spectrum \(\{-4,-2,2,4\}\). The latter two describe the same graph with different designated hubs. None fails quasi-bisection.

**Why deeper branches cannot help:** Every computed base table admits a black port with \(D=1\) (state \(M\)). Also allow a black port with \(D=-1\) and load zero (state \(F\)). At a new black port, \(MM\) gives \(F\) and \(MF\) gives \(M\) by making both children white; \(FF\) gives \(M\) by making one child black and one white. Thus every branch retains at least one state. At a black hub, choose a state for each branch. If \(k\le2\) chosen states are \(F\), making all ports white gives \(D=2k-2\). If all three are \(F\), making one port black is legal and gives \(D=2\). This rules out the bridge-family hypothesis, not counterexamples to Conjecture 1.2 in general.
