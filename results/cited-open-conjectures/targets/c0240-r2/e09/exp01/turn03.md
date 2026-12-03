REPORT:

No Hall obstruction exists at \(n=35\) for any \(B\) with \(4\le |B|\le25\). In this range, the exact maximum for families whose holes are all contained in one or the other of two fixed translates of \(C=\mathbb Z_{35}\setminus B\) is \(2^{35-|B|}\). Thus the two-translate hypothesis is ruled out; the computation does not establish the unrestricted conjecture.

For \(|B|=4\), all **1,292** anchor pairs across all 76 affine classes passed the level screen, including the 27 unflagged classes. For \(B=\{0,2,15,21\}\), none of the 17 anchor pairs had even one intermediate translate. For \(5\le |B|\le25\), the search screened **42,636** anchor pairs across all **2,508** affine classes having a shift of distance 1 or 2. No level reached its threshold \(\binom dk\), so no full matching test was needed.

The remaining classes are excluded exactly. Write \(\delta(s)=|C\setminus(C+s)|\). Without a shift of distance 1 or 2, an intermediate translate at level \(k\) requires \(k,d-k\ge3\). There are at most 33 intermediate translates, so the only threshold within reach is \(\binom63=20\). Reaching it would give at least 20 shifts of distance 3. Since \(20>35/2\), every shift is a sum of two such shifts and has distance at most 6. This contradicts
\[
|B|(35-|B|)=\sum_s\delta(s)\le20\cdot3+14\cdot6=144,
\]
because the left side is at least 150.

At each complementary pair of levels, fewer than \(\binom dk\) forbidden edges leave a perfect matching: the complete bipartite graph decomposes into \(\binom dk\) edge-disjoint perfect matchings. Pairing matched exteriors with complementary subsets of the common core gives incompatible hole pairs and hence the star bound. **Any surplus in the tested range must therefore have, for every pair of translates of \(C\), a hole contained in neither translate.**
