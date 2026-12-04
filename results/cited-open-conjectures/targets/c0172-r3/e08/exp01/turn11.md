REPORT: No counterexample. The exact tests and reductions give \(D^*(G)=0\) for every near-triangulation through **18 vertices**. The flip-cover hypothesis has a sharp split: **every irreducible triangular core of order at least six has a minimum-size cover avoiding any marked face, at every order**; disks need not have a cover at all.

**Disk computation.** I generated irreducible sphere triangulations by vertex splitting from the octahedron, canonicalized them, and deleted every possible pole. This enumerates chordless disks of boundary length at least four with no separating triangle: coning the boundary reverses the deletion. Counts below are raw pole markings, not isomorphism classes of disks.

| Disk order | Flip cover found | No cover, unrestricted \(D^*=0\) | Face-insertion masks certified |
|---:|---:|---:|---|
| 16 | 2,000,868 | 692,408 | All masks on every base |
| 17 | 11,296,596 | 3,764,886 | All masks on every base |
| 18 | 64,705,902 | 20,881,631 | All masks on covered bases; empty mask on every other base |

For the no-cover bases alone, the order-16 and order-17 fallback certified **10,589,452,500,992** and **225,300,648,296,448** base/mask pairs. It checked the paper’s open neighborhoods, not properness. A base assignment certifies a mask when every selected face is rainbow and every deficient vertex touches one: giving each center the missing fourth color then makes the deficit exactly zero.

**Explicit obstruction to the method, not the conjecture.** Take the cycle \(0,1,\ldots,14,0\) and join hub \(15\) to every rim vertex. Each rim vertex has only one eligible interior edge, its spoke. A cover would therefore select both spokes of every bounded face. Yet `0120120120120123`, in vertex order, has deficit **zero**. Exact counting gave **131,064** successful maps, only **24** proper. Thus even a forced conflict on *every* bounded face is not evidence of positive deficit.

**Why marked cores work at every order.** On all 30,926 irreducible order-16 cores, every one of the 865,928 face markings admitted a boundary-avoiding perfect matching; the number per marking ranged from **13 to 377**. All 4,752,840 order-17 markings admitted a nine-edge cover. There is a general explanation:

Let \(G\) be a 4-connected plane triangulation, \(T\) its marked facial triangle, and \(H=G-E(T)\). Then \(H\) is **1-tough**. To see this, suppose deleting \(k\ge2\) vertices leaves \(c>k\) components. Each component has at least four vertices outside it, hence at least four outside neighbors in \(G\) by 4-connectivity. Form the planar bipartite incidence graph between the components and the deleted vertices using edges of \(H\); add one vertex in face \(T\) adjacent to the surviving components that meet \(T\). A component missing neighbors because of the removed triangle edges loses at most two and gains the new neighbor. Thus every component node has degree at least four, except at most three of degree at least three. The planar bipartite edge bound gives
\[
4c-3\le 2(k+c+1)-4,
\]
contradicting \(c>k\). For \(k\le1\), every surviving component contains a noncorner since each corner has at least two noncorner neighbors. If disconnected, a component would be separated from another component’s noncorner in \(G\) by the deleted vertex, if any, and at most two other corners—again impossible.

In even order, toughness and Tutte’s theorem give a perfect matching of \(H\). In odd order, parity in the same criterion gives a matching exposing any chosen noncorner \(v\). Add an edge at \(v\) if it causes no face conflict. If all such edges are blocked, the matching pairs consecutive vertices all around the induced link cycle of \(v\). Choose consecutive \(x,y,z,w\) with \(xy,zw\) matched and \(yz\notin E(T)\): the between-pair edges are disjoint, so at most one is forbidden by \(T\). Replace \(xy\) by \(vx,yz\). The link is induced, so \(yw\) is absent and \(yz\) does not conflict with \(zw\). This gives the claimed \(\lceil |V(G)|/2\rceil\)-edge cover. The exceptional core \(K_4\) needs no cover: `0123` already certifies every insertion mask.

Consequently **every nonempty triangular filling is strong**, without an order limit. For each marked core, discard flips touching the faces to be filled. Those faces and the marked boundary stay rainbow; untouched vertices keep their covering flips. Recursively attach the child fillings after permuting their rainbow boundary colors.

**Why the order-18 bound includes chorded disks.** After removing triangular fillings, split the root along its boundary chords. For every chordless piece through order 16, the exact test passed for every insertion mask and every set of edges to be glued: it required the triangle at each such edge to be rainbow and allowed help from that seam only at its endpoints. When gluing, match the edge colors and make the two opposite corners different; each endpoint then sees three colors. Bare triangle pieces use the same rule. At total order 18, a piece of order 17 can have only one extra vertex: a face insertion, already tested, or an ear. All **80,327,904** raw ear markings passed with the ear’s two neighbors distinct. A piece of order 18 must stand alone and is covered by the bare-disk test. The block-gluing reduction then handles nonsimple outer boundaries.

The universal disk-cover claim is therefore false, but **Conjecture 1.4 survives**. A counterexample would require a block on at least **19 vertices**; none of the failed covers produced a positive unrestricted deficit.
