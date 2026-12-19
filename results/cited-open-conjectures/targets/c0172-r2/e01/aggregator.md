[
  {
    "idea": "Search the stellated-wheel collars first: hexagonal sectors, heptagonal sectors, and marked heptagons spanning two rim edges.",
    "why": "These have the cheapest cyclic test. Fix the hub to color 4. The core admits exactly the proper cyclic rim words on {1,2,3}: each core guard forces a rainbow triangle, and giving it the missing fourth color satisfies its three corners. This removes the hub from the search without losing any feasible rim word.",
    "compute": "Use 96 seam states (a,b,S): a is the ternary rim color, b is the outer junction color, and S is the preceding sector's neighbor-color set at that junction. S contains a because of the radial edge. Enumerate each tile's private colors, check their actual neighborhood thresholds, and test the junction using the union of its two sector masks. For a word w repeated k times, take the Boolean trace of M(w)^k.",
    "progress_signal": "Rank words by how many seam states can return to themselves, not by how many individual rim precolorings they reject. A zero trace for explicit w,k certifies failure; the coloring itself is not required to repeat with w."
  },
  {
    "idea": "Search guarded parity ladders, starting with two rings and adding the proposed third ring only if needed.",
    "why": "A guarded path of arbitrary length reduces exactly to one parity bit. Both endpoints must avoid both pole colors. If the poles differ, the endpoints agree exactly for even length; if the poles agree, either endpoint relation is possible for every length at least two. Bare boundary junctions add rainbow triples without imposing properness elsewhere.",
    "compute": "Try short cyclic words containing a guard and a bare degree-three junction. Use consecutive rung-color pairs as states: 256 states before the hub mask in the two-ring case. Apply the endpoint relation, test each retiring vertex not already satisfied by a guard, and retain the attainable hub masks separately. In the three-ring version the guarded hub triangles already satisfy the hub. Close the word power on its diagonal.",
    "progress_signal": "A certificate must eliminate equal-pole assignments too. The separate odd B_i/D_i ring is a useful negative control, not a search target: set H=D_i=4, properly 3-color the odd P-cycle, give Q_i the third ternary color on P_{i-1}P_i, and set B_i=P_i. Color the A-cycle properly from {4,Q_i}; these two-color lists are not all identical, so this is possible. This satisfies the ring, and either cap diagonal has rainbow triangles, so every chosen guard extends."
  },
  {
    "idea": "Test open strips with incompatible end conditions: meridian-deleted square tubes first, then four-row monotone slices with asymmetric guarded caps.",
    "why": "Open strips need only propagate states from one end, not close a cyclic transfer. The three-row tube has rainbow end rows forced by its surviving apices. The four-row caps have just one common pattern up to renaming, ABCB, but the strip may transform one end pattern into another; testing only identical end patterns would miss colorings.",
    "compute": "Store the current row colors and each vertex's processed neighbor-color mask, saturating masks at three. A marked triangle must be rainbow; giving its guard the missing color then saturates its corners. Test each retiring row after adding all cross edges. Enumerate the actual apex colors for the tubes, or use the two exact cap relations for the strips. Evaluate the Boolean scalar L T(w)^r R.",
    "progress_signal": "Track the surviving pairs of left and right cap patterns. An empty relation for specified slices and repetition count is decisive. Skip guard patterns covering every original vertex: a proper four-coloring of the planar base then extends immediately."
  },
  {
    "idea": "Use one edge-signature search for trees of square wheels and chord sums of slit bipyramids.",
    "why": "A bare square wheel forces a monochromatic rim edge, whereas a triangular tip forbids equality on its base. This gives a concrete compatibility test across a two-vertex separator. Plain triangulated polygons, including the fan tripods and the polygon bases of apex-punctured stacks, need no search: coloring each new corner with the color missing from its parent triangle satisfies every diagonal endpoint, and any facial guards extend.",
    "compute": "At each ordered attachment edge retain both endpoint colors and, at each end, the mask and capped count of neighbors other than the opposite endpoint. Join children by matching colors, adding their contributions to the actual tile neighborhoods, and testing forgotten vertices. Start with square wheels, tips, and the optional octahedron. For a slit bipyramid, fix the pole colors and scan its rim with the last two colors and the accumulated pole masks before exporting the same signature.",
    "progress_signal": "Memoize identical signatures with one generating tree or dissection. An empty root acceptance table yields an explicit assembly; closure with every root accepting rules out the corresponding grammar at every depth."
  },
  {
    "idea": "Merge the widened, punctured, partially contracted, and periodically triangulated two-ring wheels into one short-word sector search.",
    "why": "These proposals vary the same local ingredients: radial identifications, a diagonal or four-corner hub, facial guards, exterior ears, and occasional octahedral fillings. Their useful distinctions are which boundary neighborhoods become rainbow triples and which ears force inequalities, not how the annulus was obtained.",
    "compute": "Generate the specified variants, quotient contracted spokes first, and deduplicate identical sectors with the same ports. Fix the central hub color. Enumerate private colors with the exact degree threshold, including two at an exterior ear. Match rung colors, union the two incident masks separately at each rung vertex, and carry the hub's attained mask along each path. Accept a closed path only if its hub mask has size at least three.",
    "progress_signal": "Prioritize words for which many seam colorings close locally but none supplies the hub's third color. Never union hub masks from alternative paths: their union need not be attainable by any one coloring."
  },
  {
    "idea": "Combine the layered pentagonal disks and marked pentagonal sleeves in a width-five transfer.",
    "why": "The narrow outer fans constrain a pair of boundary colors, while the marked collars and guarded cap constrain the inner palette. This tests whether a restriction survives several layers, at higher cost than the strip searches.",
    "compute": "Use the specified B, P_s, and rotated sleeve adjacencies with their respective caps. Keep two consecutive pentagon colorings modulo simultaneous color permutation: 43,947 states before filtering. Require marked triangles to be rainbow, saturate their corners, and test each remaining retiring vertex from its neighbors in the three adjacent rings. Enumerate the actual cap: an unguarded center must see at least three colors; the fully guarded cap requires a proper ternary rim.",
    "progress_signal": "Merge words reaching identical frontier sets with the same pending collar type. An empty intersection with the appropriate end-cap relation certifies a particular word; losing one complementary boundary pair does not."
  },
  {
    "idea": "Test corridor-opened stacked triangulations by recursion on depth rather than by expanding the graph.",
    "why": "This probes a different mechanism: a dual corridor removes spokes at several scales next to untouched rainbow-forcing triangles. Repeated subproblems make exponentially large explicit families accessible.",
    "compute": "For the corridor word (S^p L^q)^r, tabulate the three corner colors and their interior-neighbor masks and capped counts. Join the three child tables on shared colors, count only surviving spokes, and test the inserted vertex when it becomes internal. Keep one traversed and one untouched table per level up to corner relabeling. Add the intact root triangle edges before the final test.",
    "progress_signal": "An empty root table for explicit p,q,r is a certificate. A repeated pair of tables at the same word phase permits exact cycle skipping; repetition of table sizes alone does not."
  },
  {
    "idea": "Reserve diamond-patch rings and slit-octahedron fan collars for a richer two-port sector search.",
    "why": "These patches can transmit relations between nonadjacent corners, but cost more to enumerate than ordinary annular sectors. A blocked Kempe interchange is not evidence that all four-color maps fail.",
    "compute": "Enumerate all local maps directly, without Kempe restrictions, or eliminate degree-three guards by their exact rainbow relation. Export the two port colors, their neighbor-color masks, and the colors seen by the central hub. Compose around (A^r B^s)^k for diamonds or the specified repeated fan word, checking each seam once and retaining alternative hub masks separately.",
    "progress_signal": "Cache the distinct port relations before searching words. A closed product with no attainable hub mask of size at least three certifies failure; a patch relation that blocks only one prescribed corner pattern does not."
  },
  {
    "idea": "Search the three-ring contraction necklaces last, concentrating on adjacent 1-to-0 contractions.",
    "why": "Here two contractions can put multiple boundary constraints on one surviving middle-ring vertex. This is distinct from contracting radial spokes, but it needs a wider seam and the demonstrated local restriction is not itself a contradiction.",
    "compute": "For each bit, enumerate the eight nonhub vertices of its contracted two-column tile. Test its private vertices, match the three even-column seam colors, and union the incident masks at each surviving seam vertex. Carry the colors of the even inner vertices to test the hub after cyclic closure.",
    "progress_signal": "Require an explicit word and exponent with no accepting diagonal. For this or any other zero result, an independent certificate on the expanded graph is an UNSAT proof using one color per vertex and, for every vertex v and every palette subset S of size min(deg(v),3)-1, a clause requiring some neighbor color outside S. None of the proposals supplies such a zero instance."
  }
]
