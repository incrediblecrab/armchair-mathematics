REPORT:

**No counterexample exists in the tested deletion census.** All \(303{,}492^{10}\) labelled Petersen replacement layouts are \((1,1,2,3)\)-packing colourable. The census covered all 4,681 connected simple cubic bases through order 16. Of their vertex deletions, 50,582 left a connected fragment with three pairwise nonadjacent ports; each allowed six port permutations. The layout count includes isomorphic repetitions.

The certificate uses the Petersen graph’s two pentagons and five spokes. Call the independent colours \(A,B\) and the high colours \(C,D\). Exact fragment tables gave the following minima over all oriented five-fragment pentagons. A *closing pair* is an ordered pair of boundary contracts at the two cuts splitting a pentagon into paths of two and three fragments, realizable on both paths.

| Pentagon requirement at the five spoke ports | Minimum closing pairs |
|---|---:|
| Every prescribed \(A/B\) word; each port at distance at least 1 from \(D\) | 43 |
| Some \(A/B\) word; each port at distance at least 2 from \(D\) | 56 |

Both minima are positive. Colour the inner pentagon using the second row, then prescribe the opposite low colour at each matched outer port using the first row. Across each spoke, two \(C\)'s are then at distance at least \(1+1+1=3\), and two \(D\)'s at least \(1+1+2=4\). No shorter conflict can cross two joins: the intervening ports are distinct and nonadjacent.

As an independent check, a full-distance colouring CNF on the 96-vertex layout pairing the two minimizers admitted **all 32** outer sign words. A checked colouring attained minimum same-colour distances \((2,2,3,4)\).

The hypothesis is **ruled out for this census**. The result supports colourability but does not settle the general question or exclude larger fragments.
