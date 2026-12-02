REPORT:

**The matching hypothesis is verified for all five apex triples.** Every survivor pool contained exactly 1,727 triangulations. Greedy matching found at least 638 endpoint-disjoint pairs in every pool, more than twice the required 297.

| Fan apices | Verified chord-disjoint pairs | Upper bound on intersecting family size |
|---|---:|---:|
| {0,2,4} | 638 | 1,089 |
| {0,2,5} | 717 | 1,010 |
| {0,2,6} | 698 | 1,029 |
| {0,3,6} | 710 | 1,017 |
| {0,3,7} | 735 | 992 |

An intersecting family must omit at least one endpoint of each pair. Since no endpoint repeats, each bound is 1,727 minus the matching size. The five triples exhaust the nonadjacent apex triples up to dihedral symmetry, so **any intersecting 11-gon family containing at least three fans has size at most 1,089**.

Together with the research log’s certified fan-free bound of 1,428, this gives an **exact unrestricted maximum of 1,430 for the 11-gon**: a family with at most two fans has at most \(1428+2\) members, and the star of ear \((0,2)\) attains 1,430. There is no 11-gon counterexample; this does not settle other polygon sizes.

To rebuild the matchings, encode chords as bits starting at bit 0 in lexicographic \((a,b)\) order, with \(0\le a<b<11\) and \(1<b-a<10\). Enumerate all 4,862 triangulations and retain masks with a chord incident to each selected apex. Scan in increasing mask order, pairing each unused mask with the least later unused mask having bitwise AND zero, if one exists. Independent replay checked survivor membership, chord-disjointness, and endpoint uniqueness for every reported pair.

Certificate: `/tmp/kalai11-fan-triples-0u7f65uc.json`  
SHA-256: `974e7f160614508f890f56b041e3e106e956fcf7744257ad8aab14e5dfb447b1`
