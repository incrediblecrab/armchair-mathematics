[
  {
    "idea": "Search for a frame that rejects a guarded quadrilateral path. Only lengths 2 and 3 need testing.",
    "why": "This gives the cheapest exact parity test. In a hole with cyclic corners a,x,b,y, join both poles a,b to an m-edge path from x to y and insert a degree-three vertex in every resulting triangle. Each inserted vertex forces its corners to be rainbow. Conversely, giving it the missing fourth color satisfies all three corners, so no corner-neighborhood masks are needed.",
    "compute": "Enumerate the proposed frames on at most 12 vertices and delete each eligible interior edge. Tabulate corner colorings that satisfy every noncorner vertex. Require x and y to avoid both pole colors. If a=b in color, every allowed endpoint pair extends for m≥2. Otherwise the path alternates between two colors, so x=y in color exactly when m is even. Reuse this relation for filled grid squares, annular tiles and doubly guarded fan sectors; do not apply it to singly guarded sectors.",
    "progress_signal": "A frame with no accepted tuple for m=2 or m=3 gives an explicit graph and a certificate checkable in at most 4^12 frame assignments. An accepted equal-pole tuple rules out that frame for every length."
  },
  {
    "idea": "Propagate pentagonal cap colorings toward the terminal collar that already rejects 48 of 120 cap words.",
    "why": "This family has a quantified extension obstruction, not just a plausible local conflict. The fully marked pentagonal wheel cap admits 120 labeled rim words. At zero intermediate collars, exactly 72 extend: the terminal collar rejects precisely the words whose singleton color occurs at position 0 or 2.",
    "compute": "For the terminal collar, the inner neighbors of q0 through q4 have index sets 0234, 0, 0, 012, 2. Its exact filter on an incoming pentagon p is: consecutive p colors differ, and distinct colors can be chosen for q0 and q3 outside p[0234] and p[012], respectively. Necessity follows from the marked faces and N(q4); sufficiency follows by setting q1=q0 and q2=q3 and giving each marked-face vertex its missing fourth color. Sweep the rotated, face-marked intermediate collars with five rim colors and neighbor masks saturated at three. The same sweep handles the repeated OOOIIOIIOI belts with their specified outer mask and plain hub cap.",
    "progress_signal": "First recover 72/120. A counterexample requires a specified collar mask, rotation and depth whose entire reachable support misses the terminal filter. Repetition of the reachable support settles all later depths for that fixed collar."
  },
  {
    "idea": "Test the slit cycle between staggered three-hub caps with 24 small cyclic transfers.",
    "why": "Guarded runs between distinct-colored hubs transmit parity, whereas an internal slit vertex constrains its two rim neighbors and its sole surviving hub. This tests competing requirements at low cost, without assuming that any two hubs on opposite sides have different colors.",
    "compute": "Use the six paths P0,…,P5, with U_i covering P_{2i},P_{2i+1} and V_i covering P_{2i+1},P_{2i+2} cyclically. Slit P0 on the V side, guard both cap triangles, and guard both faces of each marked run on the other paths. Fix the U colors to 1,2,3 and try all 24 ordered rainbow V triples. Transfer on 16 consecutive rim-color pairs. Check marked triangles for rainbow corners; at every untouched rim vertex test its actual open neighborhood. Power identical run-interior matrices, testing endpoints separately.",
    "progress_signal": "For explicit slit, run and gap lengths, all 24 cyclic products must have zero diagonal. Failure for just one hub palette or one endpoint parity is not enough."
  },
  {
    "idea": "Search marked wheel-cap annuli by H/V step words, including the long-fan ring with one short sector.",
    "why": "There is a useful exact test case: on (H1 H1 V0 V0)^6, the inner coloring 123123… forces every even outer vertex to color 4, so each odd outer vertex sees at most two colors. The short-sector variant tests a different obstruction: properness would equate the endpoints of every three-edge fan path but separate those of the sole two-edge path.",
    "compute": "For the fully marked wheel cap fix h=4 and use 192 states: the current inner color in {1,2,3}, outer color in {1,2,3,4}, and outer neighbor-color mask. Advance the inner endpoint on H and the outer endpoint on V; enforce rainbow corners at marks, include inserted-vertex contributions, and check the departing outer vertex on V. For selectively marked hub faces, retain the inner endpoint's mask as well. Multiply the long-sector word power by the single short-sector transfer before closing.",
    "progress_signal": "Recover the rejected 123123… branch first. Only a zero Boolean trace over all starting states certifies a counterexample; a positive trace may come from a coloring that does not repeat with the tile word."
  },
  {
    "idea": "Screen flipped and punctured sector necklaces by their exact interface relations before trying long words.",
    "why": "The octahedral tile with flips LR→xt and yz→hx forces h,L,R,x to use four distinct colors through three degree-three neighborhoods. Other flips instead constrain the tips across a join. The flipped heptagons and both punctured G14 constructions use the same search once their sector edge lists are fixed.",
    "compute": "Start with the seven-vertex tiles: fix the hub and enumerate 4^6 local assignments per tile, or 4^7 for a heptagonal sector. Check private vertices and retain seam colors, local neighbor-color masks at each seam vertex, and the hub mask. Deduplicate identical relations. Compose by matching seam colors and testing the union of masks; close the full seam state and require at least three actually accumulated hub colors. For G14, build the relations after the specified cut and deletion, preserving orientation.",
    "progress_signal": "A pair of tiles whose composition removes attainable seam states is more promising than a flip that merely changes the edge list. A specified cyclic word and exponent with no accepting closure is the exact certificate."
  },
  {
    "idea": "Test capped three-row strips for incompatibility between two rainbow end columns.",
    "why": "Both caps force a rainbow column without fixing its palette. Replacing an outer edge uv by u-s-v with fan apex p forces u,p,v to be rainbow; replacing it by u-s-t-v instead forces u,p,t and s,p,v to be rainbow and permits u=v. These are distinct boundary constraints on the same small interface.",
    "compute": "Enumerate each column-pair tile directly, including both diagonal choices, zero to two path inserts per outer edge, and optional triangle guards. Store the three column colors and their incoming neighbor-color masks. Test a departing column after adding vertical neighbors and the new tile's contributions. At each end try every cap color and require the end column to be rainbow. Compose the resulting Boolean relations for the repeated word.",
    "progress_signal": "An empty intersection of forward support from the left cap and backward support from the right cap gives a compact certificate at a specified word and repetition count. Rejection of one chosen rainbow end coloring does not."
  },
  {
    "idea": "Merge the two opened-stack searches into one bandwidth-three sweep over dual-path cuts of the stacked triangulation.",
    "why": "Both constructions start with edges ij for 1≤|i−j|≤3 and open a path of faces by deleting crossed edges. The sweep is cheap and independent of which path convention is used. The four-rim wheel base case is a useful safeguard: it has exactly 96 valid labeled maps despite having no valid proper one.",
    "compute": "Generate the surviving edge list for each proposed {2,3}-step cut. Append colors in vertex order, retaining the last six labels. On appending the color at j+3, every surviving neighbor of j is known; check its color-set size against min(deg(j),3). Handle both ends directly and power only the repeated interior transfer.",
    "progress_signal": "Recover 96 in counting mode on the wheel. An empty final support together with the cut word, end convention and repetition count certifies failure; rejection of the inherited K4 coloring does not."
  },
  {
    "idea": "Search punctured graft trees of tetrahedra and pentagonal bipyramids by increasing height.",
    "why": "A guarded odd bipyramid can transmit equality between nonadjacent poles, while deleting the root rim vertex can leave a degree-three neighborhood forcing the root poles to differ. This is a stronger mechanism than a single failed precoloring, but searching over whole subtree relations is more expensive than a strip sweep.",
    "compute": "On each surviving triangular interface record its corner colors and, for each corner, the color mask and capped count of strictly interior neighbors. Join child tables on matching colors, add atom edges once, omit the deleted vertex throughout, and test vertices when they leave the interface. Deduplicate whole subtree tables by height, retaining a labeled witness tree for each.",
    "progress_signal": "Distinct trees inducing the same table need no separate expansion. A rejecting root table plus its witness tree and child tables is replayable; inconsistent assignments on one selected chain of separators are not a certificate."
  },
  {
    "idea": "Use one lower-priority sector sweep for interrupted wheel collars, diagonal or centered belts with ears, pentagonal belts, and subdivided-spoke wheels.",
    "why": "These share a hub and a seam of at most two vertices. They offer many cheap sector choices, but weaker evidence of incompatibility. Skip bare wheels and, specifically for the diagonal-or-centered quadrilateral belt with optional ears, circumferences divisible by four: a_i=i mod 4, b_i=(i+2) mod 4 and all other colors 0 already satisfy it.",
    "compute": "Keep each construction's legal cyclic words, including the no-duplicate-spoke restriction. Fix the hub color. Tabulate private-vertex tests, seam colors and local neighbor-color masks from each sector's actual edges, allowing absent collar vertices. Join masks at each seam and use min(final degree,3), particularly at interrupted-panel endpoints. Accumulate the hub mask from empty and close the complete seam state after powering the word relation.",
    "progress_signal": "Prioritize words whose junctions remove seam assignments in both orientations. A specified legal word and exponent with no closed state attaining three hub colors is a certificate; sparse local tables alone are not."
  }
]
