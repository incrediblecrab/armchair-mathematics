REPORT:

**All six order-14 profiles with \(k=3,\ t=0,\ q=3\) are excluded.** No heavy forest admits a witness assignment that both halves can realize. This rules out every choice of the two internal adjacency matrices and all six matching bijections before a join is needed.

| \((|A|,|B|,c)\) | Labeled heavy forests | Injective witness assignments | After minimal tight-set test | After whole-half test |
|---|---:|---:|---:|---:|
| \((5,9,2)\) | 4,157,578,125 | 75,918,515,625 | 0 | 0 |
| \((6,8,2)\) | 12,230,590,464 | 239,260,925,952 | 0 | 0 |
| \((6,8,3)\) | 8,169,652,224 | 205,053,493,248 | 0 | 0 |
| \((7,7,2)\) | 17,230,990,189 | 346,032,180,025 | 0 | 0 |
| \((7,7,3)\) | 10,930,062,696 | 284,735,050,992 | 0 | 0 |
| \((7,7,4)\) | 4,674,900,664 | 142,932,475,994 | 61,014,653,784 | 0 |

The decisive bound is **one certified arc per endpoint**, not two. At \(q=3\), every heavy arc needs a pure witness: if its tail shore \(U\) meets \(A\) and its head shore \(W\) meets \(B\), expansion of \(A\cap U\) outward and \(B\cap W\) inward requires at least \(3-|A\cap S|\) and \(3-|B\cap S|\) low \(A\to B\) arcs, respectively. These arc sets are disjoint because no low arc crosses \(U\to W\). Their sizes sum to at least four.

Now work in \(B\), or in \(A\) with all arcs reversed. Intersect the tight shores certifying arcs at one endpoint \(v\). By submodularity and the lower bound \(f(X)\ge3\) on nonempty pure sets, the intersection \(C\) is tight. It is not a singleton because \(v\) has outdegree at least four in this orientation. If \(v\) uniquely supplies \(r\) certified boundary heads, removing \(v\) loses those heads and adds at most \(v\) to the boundary. Hence
\[
3\le f(C\setminus\{v\})\le 3-r+1.
\]
Thus \(r\le1\), and removing an owner of one arc leaves a nonempty tight set.

Assigning each forest edge to a certifying endpoint therefore leaves exactly one unused vertex per tree. The computation counted these assignments by choosing a root in each component and independently checked each total against the rooted-forest determinant. On each side, an inclusion-minimal nonempty tight set has at least two vertices and contains no owner: intersecting it with an owner’s witness would preserve the entire minimal set, after which removing the owner would give a smaller tight set. Both sides have owners, so at least four unused vertices are required. This eliminates \(c=2,3\).

For \(c=4\), each side has exactly two unused vertices. That pair is its only possible minimal tight set, so every certifying shore contains it. The union of those shores is tight and covers the whole side. But the whole side’s boundary contains all **five** owners on the opposite side, since each is incident with a heavy arc. A tight boundary has size **three**. This eliminates the last 61,014,653,784 assignments.

The pure-shore hypothesis succeeds as an exclusion, not as a counterexample construction. The three listed \(q=4\) profiles were not tested here; the general \(k\ge3\) question remains unresolved.
