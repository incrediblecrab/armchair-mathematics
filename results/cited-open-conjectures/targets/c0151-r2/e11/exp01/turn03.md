REPORT:

**The two-screen hypothesis is false, but the graph that defeats it is not a counterexample to (3).** Both screens fail strictly on a saturated template among the 51, yet its exact spectral deficit satisfies
\[
16179<\frac{9n^2}{16}-s^+<16180.
\]

**Object.** On vertices \(0,\ldots,10\), use adjacency mask `0x7e51ddb5f779f6`, with bit 0 first in lexicographic order of unordered pairs. Replace the vertices by independent bags of sizes
\[
(100,45,100,55,55,209,209,1,1,1,1),
\]
joining bags completely on template edges. This gives \(n=777\), \(m=219455\), and \(\omega=4\). Exact enumeration of the \(2^{11}\) template subsets found zero \(1+3\) and zero \(2+2\) budget partitions. All adjacency rows are distinct, and the common neighborhood of every nonedge contains a triangle, certifying saturation.

**The density screen fails for every feasible \(k\), not just for a suboptimal choice.** A symmetric integer dual witness \(X\) has diagonal \((11,11,11,10,11,11,11,10,12,11,11)\). Its strict upper triangle, one digit per entry and one string per row, is
```text
0660375830  066640366  06666304  0370750  843038  80004  0400  767  84  7
```
Its leading principal minors are \(11,121,935,1934,5434,20787,20852,41512,65770,70117,33950\), all positive. Since \(X\) vanishes on nonedges, every feasible \(Q\) satisfies \(\langle X,Q\rangle=\operatorname{tr}X=120\). Thus \(Q-J/k\succeq0\) forces \(k\ge\langle X,J\rangle/120=269/60\), giving
\[
(1-1/k)\frac{2m}{n^2}-\frac9{16}
\ \ge\ \frac{6087131}{2598449616}>0.
\]
A rational feasible primal was also verified at \(k=24/5\): take \(Q=(B/15+J)/k\), with \(B\) symmetric, diagonal \(57\), edge entries \(-15\), and lexicographically ordered nonedge entries \(23,8,17,16,16,16,23,11,8,9,25,11,25,8,9,17,20\). All eleven leading principal minors of \(B\) are positive.

**The labeling screen fails even if bags may be split.** The cycle \((0,2,4,1,3)\) together with \(5,6\) induces \(C_5\vee K_2\), which needs five colors. Under any four-labeling, choose one representative independently and uniformly from each of these seven bags. Every sample has a monochromatic core edge. The least product of adjacent core bag sizes is \(45\cdot55=2475\); weighting each sampled monochromatic edge by its bag-size product and taking expectations therefore gives \(f\ge2475\). Since \(m-f+h\) counts cross-label pairs,
\[
h-5f\le \frac{3n^2}{8}-m-4f\le-\frac{23653}{8}<0.
\]

**Spectral check.** For the template adjacency matrix \(A\) and displayed bag vector \(w\), \(\det(xI-A\operatorname{diag}w)\) has four coefficient sign changes. It changes sign on each interval \((a,a+1)/10^6\) for
\[
a=2756565,\quad41864258,\quad42569529,\quad565548872.
\]
These isolate all four positive eigenvalues, each simple; the bag expansion adds only zeros. Squaring the endpoints gives the deficit bracket above. The search found 885 grid points escaping both whole-bag screens on the limiting seven-type core. The explicit positive-bag lift shows why an empty-region certificate for all 51 templates is impossible, without giving evidence against (3) itself.
