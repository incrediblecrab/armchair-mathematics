REPORT:
**No counterexample on the eight tested cores.** Of 11,712 inclusion-minimal attachment pairs, none eliminated every \((4,4)\) vertex. The best replacements reduced the seed’s count from 10 to 8, attained by 1,965 pairs. No pair reached the core-arc criticality test, so the minimum number of removable core arcs among qualifying pairs is **undefined**, not zero.

The 32 seeds used Python’s `random.Random(i).shuffle` for \(i=0,\ldots,31\) on lexicographically ordered arcs. Of 512 punctures, 300 were discarded for containing a \((3,3)\) vertex. Ranking by seed \((4,4)\) count, then seed number and deleted vertex, selected eight nonisomorphic cores, all from seed 8, deleting \(z=0,1,2,3,5,7,9,10\).

For each core, the search enumerated all \(2^{15}\) masks on each attachment side against the source and sink components from all 576 deletions of at most three core vertices. Restricting to inclusion-minimal hitting sets loses no counterexample: otherwise an apex arc is removable. The one-vertex replacement hypothesis is therefore ruled out **for these eight cores**; the result does not settle the \(k=4\) analogue.
