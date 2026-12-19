[
  {
    "idea": "Replace matched pairs of marked faces in the known nonproper-only disk. Start with graph6 parent H = Q|eKKE@_M?gBTD[?b_OKC?kcB_G, delete vertex 7, and use the 21 bounded faces disjoint from U = {6,8,17}, in original zero-based labels.",
    "why": "This starts from the strongest explicit false lead and changes its constraints without changing any neighborhood in U. A hub with all four incident triangles stellated realizes the same 60 rim tuples as the larger sharp disk, so the two replacements need not be searched separately.",
    "compute": "For each matching of adjacent marked faces, delete each shared diagonal, insert the stellated hub, and stellate each unmatched face once. Count maps on the 17 old vertices: unmatched faces must be rainbow; each replacement rim must have unequal consecutive colors and at least one equal opposite pair; every vertex in U must pass its open-neighborhood test. These conditions suffice because each hub can take an absent rim color and each center its triangle's missing color. Enumerate all maps, not just the old witnesses: removing a diagonal can admit new ones.",
    "progress_signal": "Recover 67,968 labeled extendible core maps for the empty matching. No zero is known; a specified matching with exact count zero would certify the expanded disk."
  },
  {
    "idea": "Open the paper's three-copy graph B by deleting ab. Test first with a fresh degree-three vertex x attached to a–z1–b, then without it.",
    "why": "The tip forces a, z1, b to be rainbow without restoring ab. This targets the paper's proper-coloring obstruction while leaving nonproper maps in the search. The 14-vertex quadrilateral pieces exceed the certified path-join seed range but are small enough to enumerate separately.",
    "compute": "Protect v3, v5, v9 in each copy and stellate every bounded face avoiding the protected vertices; leave the two tip faces unmarked. Then vary the protected rim subsets by piece. Require rainbow marked faces and test untouched nonrim vertices locally. Tabulate multiplicities jointly by rim colors and open-neighbor color sets. Match both seams with one common choice of a,b, union the sets, include x's contribution, and test every globally untouched seam or rim vertex at its final degree. Only in the tipped case pin (a,z1,b) to (0,1,2).",
    "progress_signal": "A zero joined count for a recorded protection pattern and tip choice is decisive. Zero proper witnesses, or zero joins of independently satisfied pieces, is not."
  },
  {
    "idea": "Attach a 60-tuple pocket along four consecutive rim vertices a,b,c,d of a deletion from H. Try every deletion of degree at least six and every legal three-edge rim path.",
    "why": "Unlike a replacement inside the disk, this constrains four existing boundary colors without removing a core diagonal. The pocket also satisfies all four attachment vertices without outside help.",
    "compute": "Use the stellated hub on rim abcd, adding da only when the gluing is simple. For each protected core subset S, stellate the old bounded faces disjoint from S. Count core maps requiring rainbow marked faces, unequal consecutive colors on abcd including da, and at most three colors on abcd. Test the original open neighborhoods of all untouched vertices outside the four ports; impose no other inequalities.",
    "progress_signal": "For each deletion and path, record which of the 60 tuples occur after the other core tests. An empty set for an explicit S certifies zero; merely losing all four-distinct tuples does not."
  },
  {
    "idea": "Search cyclic wheel strips with mixed short and tall columns, transferring around the circumference rather than adding quadrilateral annuli.",
    "why": "This is a low-cost test of a new closure condition: locally compatible column assignments must return to the same starting colors. Its transfer size does not grow with the circumference.",
    "compute": "At wheel position i keep x_i as the outer tip or add a tip y_i adjacent to x_i. Join consecutive tips, triangulate each tall–tall quadrilateral by either diagonal, and choose bounded faces to stellate. Pin the hub to 0. Transfer between overlapping pairs of column assignments, requiring marked sector triangles to be rainbow and each untouched middle-column vertex to pass its neighborhood test. Take the cyclic trace, carrying the union of colors on the x_i; require at least three in that union exactly when the hub touches no mark.",
    "progress_signal": "The all-short unmarked 10-wheel must give 900 pinned maps. A mixed sector word and repetition count with zero accepted trace specify a counterexample."
  },
  {
    "idea": "Split the five boundary edges of an icosahedral vertex deletion into unmarked triangle fans. Start with subdivision lengths (1,2,1,2,1).",
    "why": "A single subdivision forces the two old endpoints and the opposite corner to be rainbow but removes the endpoint edge. Unlike a stellation, it does not automatically satisfy either endpoint. The first parameter needs only 2^17 binary labelings.",
    "compute": "Join every new path vertex to the opposite corner of its old boundary triangle. First stellate all surviving old faces disjoint from the pentagon, then vary the marking and lengths. Form hyperedges from marked corner triples and the actual open neighborhoods of every untouched vertex. Pin one vertex to 00. Let B be the bit labelings pinned to 0 and nonconstant on every hyperedge. Count ordered p,q in B with p XOR q in B: the three nonzero binary projections all vary exactly when a hyperedge sees at least three colors.",
    "progress_signal": "Report the exact pinned extendible-core count for the initial 18-vertex core. An empty XOR-triple set for specified lengths and marks is a zero certificate."
  },
  {
    "idea": "Restore only three consecutive neighbors of vertex 4 in the low-density parent L = QhfBKWFAWD`B?bA@b?GCFK_Nw??.",
    "why": "This 18-vertex core tests a forced rainbow triple on the low-density deletion at modest cost. Restoring vertex 4 can also repair its neighbors' deficiencies, so the deletion's standalone count cannot decide it.",
    "compute": "For each rim triple, restore vertex 4 adjacent exactly to that triple. Enumerate protected sets U containing 4 and stellate every bounded face disjoint from U, retaining each distinct marking and computing its actual untouched vertices without the unproved U-filter. Use marked triples and untouched open neighborhoods for the binary test, pinning vertex 17 to 00. For indicator f of the admissible 17-bit labelings, the exact pinned count is the sum of the cubes of its unnormalized Walsh coefficients divided by 2^17.",
    "progress_signal": "Record the least count with its rim triple and marking. For a claimed zero, the indicator bitset permits an independent direct check that no XOR triple exists."
  },
  {
    "idea": "Cut L open instead of deleting a vertex. Start with face strips, then induced three-edge sphere slits; extend to longer slits or one-sided markings on a slit in L minus vertex 4.",
    "why": "A slit separates neighbor sets that previously needed to pass only in union. A face strip can instead expose a degree-two vertex, creating an exact inequality that the three-projection test alone would mishandle.",
    "compute": "For strips, erase internal edges of a dual path of faces whose union is a disk without interior vertices, and make it outer. For sphere slits duplicate internal path vertices on the two lips; for a rim-to-interior disk slit duplicate the rim start as well, but not the tip. Test maximal markings for protected sets, or subsets of faces incident only to the chosen lip among split copies. Use marked triples and untouched neighborhoods of degree at least three as hyperedges. For the distinct neighbor pairs of untouched degree-two vertices, use inclusion-exclusion: for each subset J identify its pairs as color variables, project the original hyperedges, and add the pinned XOR-triple count with sign (-1)^|J|. Do not recompute neighborhoods on the quotient.",
    "progress_signal": "A three-edge induced sphere slit gives a 20-vertex core and a 2^19-entry pinned indicator. Record the strip or path, marks, and exact count; split copies must not be forced to share a color."
  },
  {
    "idea": "Close deletion disks into a cyclic ring of sectors around a common hub. Start with five or seven sectors and test reflections.",
    "why": "This merges the proposed spoke cycles into one search. Quadrilateral sectors share one-edge spokes; pentagonal or wider sectors share two-edge spokes. Neither cyclic compatibility test follows from the certified tree of path joins.",
    "compute": "For one-edge spokes use orientations of the marked H deletion or the small fan disks. For two-edge spokes use an icosahedral degree-five deletion or L minus vertex 4, with disjoint left and right spokes except at the hub. Pin the hub to 0. For each sector enumerate joint colors and seen-color sets at its spoke vertices, testing only vertices private to the sector. Multiply and sum multiplicities around the cycle, matching spoke colors, testing each nonhub shared vertex on the union of both sets, and testing the hub on the union from every sector.",
    "progress_signal": "Four times the accepted sum is the labeled coloring count. A zero needs the cyclic sector order, orientations and markings, not just an incompatible pair of records."
  },
  {
    "idea": "Join two copies of L minus vertex 4 across a wider interface: first along three-edge rim paths, then along the full rim with one seam edge deleted.",
    "why": "The path case has four shared colors rather than three. The full-rim case tests all seam vertices together; deleting an edge and making the merged face outer avoids merely testing a sphere triangulation.",
    "compute": "Try each legal path identification or dihedral rim alignment and deleted seam edge. Test the unmarked core, then bounded faces marked maximally for protected sets. Enumerate each half with the final edge and face lists. Require rainbow marked faces, test private untouched vertices, and retain joint seam colors and neighbor-color sets with multiplicities. Match colors and test each globally untouched seam vertex only after unioning its two sets. For a promising case, independently count on the joined core using the pinned XOR test.",
    "progress_signal": "The half-table sum and whole-core count should agree under the same pinning. Zero with the identification, deleted edge if applicable, and protected set specifies the disk."
  },
  {
    "idea": "Test pentagonal annulus chains capped by two degree-three tips, starting with one layer before increasing depth.",
    "why": "The outer tips force two overlapping rainbow triples, leaving just 144 of 1,024 labeled pentagonal tuples. This supplies a concrete end test beyond the closed quadrilateral basis, though five-port tables make it a costlier search.",
    "compute": "Start from a degree-five deletion in a certified 5-connected parent. Make each layer by deleting two degree-five vertices at distance at least three from such a parent. Record parents, alignments, and marks chosen by avoiding protected outgoing-rim subsets. Transfer joint rim colors and five open-neighbor color sets, checking retiring vertices only after matching colors and unioning sets. On the final rim attach tips to 0–1–2 and 2–3–4. For each triple-compatible tuple try all 16 tip-color pairs and test the updated old rim neighborhoods.",
    "progress_signal": "Count final tuples that survive both the tip triples and the updated neighborhood tests. An empty final table for a recorded chain certifies zero; a profile outside the quadrilateral basis does not."
  }
]
