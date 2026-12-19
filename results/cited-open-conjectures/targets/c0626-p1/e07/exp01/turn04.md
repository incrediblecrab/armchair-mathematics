REPORT:

**No counterexample exists in the eleven-pair, seven-singleton family.** The exhaustive computation gives the sharp minimum \(N_{15}(U^2W)=1\) in \(C_3^7\), allowing pair values to repeat or overlap \(W\). Thus this family cannot refute the conjecture at \(k=5\), where \(D(C_3^7)=15\) and the critical length is \(29\).

I normalized each pair core \(U\) by choosing an affine basis, then extended it one point at a time, identifying equivalent prefixes by their affine-dependence spaces up to index permutation. I discarded cores whose doubled sequence already contained a 15-zero or two disjoint zero triples. The latter exclusion is sufficient: the triples realize lengths \(0,3,6\); whenever the disjoint blocks so far realize \(0,3,\ldots,3c\) with \(2\le c<5\), at least 17 terms remain. Lifting 17 of them to \((g,1)\in C_3^8\) gives another zero block of length \(3j\le15\), since \(D(C_3^8)=17\). It either completes 15 or extends the interval.

| Affine dimension of \(U\) | Core orbits after these exclusions | Seven-singleton extension test |
|---|---:|---|
| 0–4 | 0 | None remain |
| 5 | 1 | All 6,435 quotient multiplicity profiles excluded |
| 6 | 37 | All \(37\cdot36=1,332\) core–profile cases excluded |
| 7 | 151 | 145 excluded by layer sizes; the remaining six admit no extension |

The decisive test was whether the core layers \(R_{15-j}\) had enough missing sums for distinct \(j\)-subsets of \(W\): fixing \(j-1\) terms and adding one, or fixing \(j+1\) and omitting one, gives distinct sums. In lower dimension I applied this to subsets summing to zero in the quotient by the core span. For the six full-dimensional cores, there were **903** core–total choices with \(h\notin R_{14}\). Applying both exclusions \(-b\notin R_{15-j}\) and \(h-b\notin R_{14-j}\) for \(j=1,2,3\) ruled out 894 by cardinality alone. In each of the remaining nine, every allowed singleton had at most five *later* compatible neighbors in numerical order. The least member of a valid seven-set would need six. I independently recomputed the decisive layers from all \(3^{11}\) pair occupancies, weighting each by \(2^{\#\text{pairs used once}}\).

**Sharp control:** take \(U=0^{[7]}e_1e_2e_3e_4\) and \(W=\{0,e_5,e_1+e_5,e_6,e_1+e_6,e_7,e_1+e_7\}\). Coordinates 5–7 forbid all six nonzero singletons in a zero sum; each remaining nonzero basis vector occurs only twice. The unique indexed witness is therefore all 15 zeros, agreeing with the computed coefficient \(N_{15}=1\).

Together with the reported one-, three-, and five-odd exclusions, this leaves **at least nine odd multiplicities** necessary for a length-29 counterexample in \(C_3^7\). It does not settle the unrestricted conjecture.
