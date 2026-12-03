REPORT:

Neither `answer_P` nor `answer_notP` was proved. The strongest result is a **mesh-independent exclusion** on the regular tetrahedron: in the slice coordinates below, no selection of diagonal footprints with velocities \((t,t)\) satisfying
\[
|t|\le \tfrac13 \quad\text{or}\quad |t|\ge 2
\]
can beat the two-edge baseline. The two bands can be mixed in one cover. The result holds for arbitrary footprint shapes and placements, not just grid squares. Separately, exact rational cut certificates excluded every selection from five finite menus, the largest containing 900 footprints.

**Mesh-independent cut bound.** Write the tetrahedron as
\[
|x|\le k+z,\qquad |y|\le k-z,
\]
with physical height \(\sqrt2\,z\), and divide physical areas by \(\sqrt2\). The completing edge bases \(X,Y\) then cost their coordinate areas in \((z,x),(z,y)\). A horizontal footprint \(T_i\) moving with velocity \((p_i,q_i)\) costs \(|T_i|/\sqrt{2+p_i^2+q_i^2}\): orthogonal projection of the horizontal plane onto the axis-normal plane multiplies area by \(\sqrt2/\sqrt{2+p_i^2+q_i^2}\).

For \(|h|\le2\), place a matching on the line \(y=hz-x\) in each slice, with weight \(dx\). It matches the entire shorter interval into the longer: their half-lengths differ by \(2|z|\), at least the center displacement \(|hz|\). Its integrated mass is therefore
\[
S=\int_{-k}^k 2(k-|z|)\,dz=2k^2.
\]
Both edge-coordinate maps preserve the sheet's \(dz\,dx\) area. The footprint-coordinate map on the sheet is
\[
(z,x)\longmapsto (x-p_i z,\,(h-q_i)z-x),
\]
of determinant \(p_i+q_i-h\). Thus every pointwise cover, whenever these determinants are nonzero, satisfies
\[
S\le |X|+|Y|+\sum_i\frac{|T_i|}{|p_i+q_i-h|}.
\]
In particular, \(h=0\) alone excludes **every menu with \(p_iq_i\ge1\)**, since then \((p_i+q_i)^2\ge 2+p_i^2+q_i^2\).

For the mixed-band result, average the bounds for \(h=7/4\) and \(-h\). Put \(s=|t|\). For \(s\le1/3\), the average coefficient is \(h/(h^2-4s^2)\). It is at most \(1/\sqrt{2+2s^2}\): the positive denominator decreases and the square root increases with \(s\), and at \(s=1/3\),
\[
(377/144)^2-h^2(20/9)=1009/20736>0.
\]
For \(s\ge2\), the coefficient is \(2s/(4s^2-h^2)\). With \(u=s^2-4\ge0\),
\[
(4s^2-h^2)^2-4s^2(2+2s^2)
=8u^2+\tfrac{63}{2}u+\tfrac{1889}{256}>0.
\]
Again the denominator is positive, so this coefficient is at most the footprint price. Summing proves the exclusion. It is a lower bound on ordinary covers, not a rounding claim about fractional covers.

**Exact finite cuts.** For a fixed selection, split both slice intervals at the moving footprint endpoints. Join two open atoms when their product is uncovered by the selected footprints. At least one endpoint atom of each edge must be paid in full: otherwise one unpaid point from each gives an uncovered point of the tetrahedron. Conversely, a vertex cover pays for every such product. Atom endpoints can be added to the edge bases along finitely many graphs, and whole exceptional slices at the finitely many crossing heights, at zero area cost.

Between consecutive crossing heights the graph is fixed. Each vertex-cover weight is affine in height, so the optimum is their concave lower envelope. Turn 1 integrated it exactly by intersecting the optimal affine costs from the two ends of a slab and testing optimality at the intersection. For the staircase selections in that turn, \(n\in\{2,4,8\}\), \(v\in\{1,5/4,3/2\}\), and \(k=n/2\), the exact edge costs were \(S(1-1/v)\) for gap zero and \(S\) for gap one, where \(S=n^2/2\). None gave a deficit.

Turn 2 obtained stronger bounds **simultaneously for all selections**. At each crossing height it packed nonnegative rational weights into atom products, respecting both interval-length marginals and saturating the shorter side, with the trapezoid weight included. Deleting the products hit by a selection loses at most the sum of its individual footprint loads. The remaining packing lower-bounds the endpoint cut. Concavity makes the endpoint trapezoid a lower bound on the slab integral; the empty-selection trapezoids sum exactly to \(S\), since zero is among the crossing heights. Thus, writing \(E\) for optimal edge completion and \(C\) for selected footprint cost, the certificates give \(S-E\le\kappa C\):

| Middle grid width \(n\) | Allowed slopes in each coordinate | Halo in grid cells | Menu size | Exact upper bound \(\kappa\) |
|---:|---|---:|---:|---:|
| 2 | \(\{-2,-1,1,2\}\) | 0 | 64 | \(9030679/10000000\) |
| 4 | \(\{-2,-1,1,2\}\) | 0 | 256 | \(575589/625000\) |
| 6 | \(\{-2,-1,1,2\}\) | 0 | 576 | \(2347947/2500000\) |
| 2 | \(\{-2,-1,0,1,2\}\) | 1 | 400 | \(8858887/10000000\) |
| 4 | \(\{-2,-1,0,1,2\}\) | 1 | 900 | \(2303581/2500000\) |

All five bounds are strictly below one. The LP only suggested the weights; the marginal inequalities, exact mass and squared price comparisons were checked in rational arithmetic. The \(n=6\) five-slope run timed out and supplied no bound.

**Lean status and limitation.** `cutSheet_budget` compiled in turn 6. The `cutSheet_volume` proof also elaborated without errors in turns 8 and 9. Their complete replayable Lean text, including dependencies, is the contiguous prefix of turn 9 from `abbrev CutPlane` up to but **not including** `private theorem cutSheet_average`. The subsequent averaging and price-test code did not compile: the former used the wrong orientation of addition monotonicity, and the latter had a parser error at `|*`. The mixed-band consequence above is therefore an exact mathematical deduction, not a claimed compiled Lean theorem.

The cut method looks useful for excluding menus, but the two-sheet price criterion has a concrete limit. For \(t=1\) and \(0<|h|<2\), its coefficient is \(2/(4-h^2)>1/2\), above the price; at \(|h|=2\) one determinant vanishes. Taking \(h=0\) fixes \(t=1\) but makes the determinant vanish for \(t=0\). Thus tuning \(h\) cannot certify even those two speeds together by this symmetric criterion. The finite cut bounds have no established uniform extension to unrestricted velocities and mesh sizes, and no tested selection produced a one-fold counterexample.
