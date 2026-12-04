REPORT:

**The cap hypothesis is exhaustively excluded.** Every total-zero multiset on \(\mathbb F_3^4\) of length 20 or 23, supported on a cap with multiplicities at most two, has an eight-term zero sum. Its complement gives an indexed 12- or 15-term zero sum, respectively. No counterexample survived.

Every candidate contains a 10-point cap. The enumeration found **267 affine orbits** of such caps, covering 318,294,370,368 labelled supports. For each orbit representative, exact group-ring DP identified the eight-term sums missing from the seed. The search tested every such target, since an affine change of coordinates shifts the total and every eight-term sum by the same amount at both lengths.

| Length | Seed/target cases missing an eight-term sum | Ruled out by one-extra-term constraints | Ruled out by two-extra-term constraints | Remaining SAT cases |
|---:|---:|---:|---:|---:|
| 20 | 11,857 | 891 | 10,957 | 9, all UNSAT |
| 23 | 598 | 571 | 27 | 0 |

At length 23, 254 of the 267 seed orbits already contained a six-term zero sum. Discarding them loses no counterexample: the remaining 17 terms contain a nine-term zero sum, giving 15 in total. The nine-term guarantee follows by lifting \(g\mapsto(g,1)\) into \(C_3^4\oplus C_9\), whose Davenport constant is 17. A nonempty zero sum among 17 lifted terms must have length nine.

**Consequently, \(s_{12}(C_3^4)=20\) and \(s_{15}(C_3^4)=23\), even without the cap restriction.** If a length-20 sequence contains a zero-sum triple, deleting it leaves 17 terms and hence a disjoint nine-term zero sum. At length 23, deleting a triple leaves the now-settled length 20. Without a triple, the cap and multiplicity restrictions are automatic, and translation normalizes the total to zero. The standard lower bound makes both thresholds sharp. Removing nine-term zero sums then gives \(s_{3k}(C_3^4)=3k+8\) for every \(k\ge4\) by induction. This settles the tested group, not the general conjecture.
