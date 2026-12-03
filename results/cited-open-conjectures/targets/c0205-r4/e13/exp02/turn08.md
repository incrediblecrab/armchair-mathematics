REPORT:
**No counterexample exists in the three tested four-light profiles.** Using the paper’s heavy-forest and fragment-disjointness lemmas, the exact search left no placement admitting a single adjacency with all required heavy-arc witnesses.

| Profile \((p,q,\ell,h)\) | Heavy forest types, including isolates | Passed size packing | Every heavy arc had an individual cut | Passed shared-end shore packing |
|---|---:|---:|---:|---:|
| \((7,8,4,12)\) | 4,385 | 343 | 312 | 31 |
| \((7,8,4,13)\) | 5,388 | 52 | 40 | 0 |
| \((6,9,4,13)\) | 3,489 | 24 | 11 | 0 |

The cut search covered all \(\binom{15}{2}(2^{13}-2)=859{,}950\) ordered two-deletion cuts per size-packed forest. The path shape allowed no mixed witness, and no forest in any profile gave every heavy arc a pure witness. For a common-tail fork, every mixed witness contained the fork center in \(X\); the common-head fork satisfied the dual rule in \(Y\).

Across the 31 remaining forest representatives, I tested all **8,931,720 labeled light placements**. After checking internal degree feasibility and light-neighborhood constraints for each heavy arc’s cut, the survivor counts were **0 paths, 0 common-tail forks, 0 common-head forks, and 2,218 matchings**. Those matchings split as 162, 1,972, and 84 across three forests. **None** permitted simultaneous disjoint shores at shared heavy endpoints. A separate common-adjacency SAT test also returned UNSAT on all 31 forests. No candidate reached the 121-deletion replay.

These three profiles are therefore exhausted, not merely unpromising. The result is consistent with the \((k,k)\)-vertex conclusion but does not prove it for \(k\ge3\) or test the \(k=2\) theorem. The five three-light profiles and \((7,8,5,13)\) remain outside this run.
