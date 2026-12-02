REPORT:

**The unrestricted maximum for the 11-gon is exactly 1,430.** No 1,431-member counterexample exists at this parameter. The bundle hypothesis succeeded with an **integral partition**: 125 pairs of rotation orbits and 192 single orbits suffice. No rotational symmetry was assumed of the intersecting family.

| Bundle type | Exact local maximum (number of bundles) | Sum of maxima |
|---|---|---:|
| Single orbit | 2 (24), 3 (110), 4 (45), 5 (13) | 623 |
| Two orbits | 5 (8), 6 (72), 7 (25), 8 (20) | 807 |

Every intersecting family restricts to an intersecting family in each bundle, so its size is at most \(623+807=1,430\). The star of \(v_{10}v_1\) attains **every local maximum simultaneously**: an orbit whose representative has \(e\) ears contains exactly \(e\) rotations with that fixed ear.

**Certificate reconstruction.** Number the 44 chords lexicographically by endpoint pair, starting at bit 0. Enumerate all noncrossing eight-chord masks and order the 442 rotation orbits by their least integer mask. Call a bundle *tight* if it has no clique of size \(1+\sum_{i\in B}e_i\) in the graph joining distinct masks with nonzero bitwise AND. Starting with all orbits unused, choose the least-index unused orbit whose singleton is not tight. Pair it with the first unused tight partner, trying non-tight singletons first, then sorting by increasing ear count and orbit index. Remove both and repeat; leave the remaining orbits as singletons. This terminates after 125 pairs with no non-tight singleton remaining.

Of the 97,461 orbit pairs, 53,749 were tight; the fan orbit had exactly 14 tight partners, precisely the five-ear orbits. A second enumeration checked each final bundle directly on its 11 or 22 masks by branching on the least selected clique vertex, without rotation reduction. This verifies Kalai’s bound for \(n=11\), not for general \(n\).
