REPORT:

**All three tested pairs are excluded:** for \(k=3\), \(n=12\), and \(|X|=|Y|=6\) with \(X\cap Y=\varnothing\), no minimally strongly 3-connected digraph has \((|F|,|H|)=(3,10),(4,11)\), or \((3,11)\). The search allowed every surplus placement, not just those obtainable by replacing an arc in a \((3,9)\) skeleton.

| \((|F|,|H|)\) | Tail surplus | Head surplus | Placements tested | Passed individual cut bounds for every heavy arc | Passed joint cut bounds |
|---|---|---|---:|---:|---:|
| \((3,10)\) | 1 | 1 | 16,848 | 3,047 | 0 |
| \((4,11)\) | 1 | 1 | 45,504 | 19,116 | 0 |
| \((3,11)\) | 2 | 2 | 11,376 | 197 | 0 |
| \((3,11)\) | 2 | \(1+1\) | 28,440 | 958 | 0 |
| \((3,11)\) | \(1+1\) | 2 | 28,440 | 958 | 0 |
| \((3,11)\) | \(1+1\) | \(1+1\) | 71,100 | 4,417 | 0 |

The enumeration used all **468** side-preserving heavy-forest classes with 10 edges and all **316** with 11 edges. Counts are placements on class representatives, not counts of nonisomorphic digraphs. For \(|F|=4\), the count includes all four combinations of light-degree profiles: four distinct endpoints or multiplicities \(2,1,1\), independently on each side.

**The decisive obstruction was simultaneous criticality.** For a heavy arc \(e\), a private cut \((L,S,R)\) must have \(|S|=2\). Writing \(I=L\cap Y\) and \(J=R\cap X\), the search retained only choices with \(H[I,J]=\{e\}\) and light-shore sizes summing to \(10-|I|-|J|\) that satisfied the degree and internal-block margin bounds. It then combined choices along each heavy tree using Lemma 2.1: arcs with a common tail need disjoint head shores, so their \(J\)'s must be disjoint and their \(Y\)-shore sizes cannot sum to more than the tail's available \(Y\) non-neighbors other than itself. The reverse constraints hold at a common head. **None of the 28,693 placements that passed the individual bounds passed these joint necessary conditions.**

These three families are therefore dead as counterexample sources. The other balanced pairs \((4,10)\) and \((5,11)\) were not tested here; the general higher-\(k\) question remains unresolved.
