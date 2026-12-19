[
  {
    "idea": "Search edge-glued trees of triangles, guarded square wheels, and facial octahedra. Use one search for both the rooted patch trees and the two-tree seam construction.",
    "why": "The interface is only an ordered edge. A bare square wheel has exactly 96 valid labeled colorings, each with one monochromatic rim edge; a triangle leaf forbids a monochromatic base. The question is whether gluing eliminates every choice, after accounting for the new neighbors it supplies.",
    "compute": "For each rooted patch retain exactly the attainable endpoint colors, neighbor-color sets, and degrees capped at three, with every other vertex passing. Glue on matching colors, union the sets, and add degrees with one subtraction per shared edge before capping. Close under tile attachments, retaining one generating tree per distinct table; also test pairs of tables across a final seam.",
    "progress_signal": "An empty root acceptance test reconstructs an explicit tree and certificate. Stabilization without rejection excludes the entire tile grammar, not just the heights searched."
  },
  {
    "idea": "Search periodic two-ring wheel collars, starting with the fully hub-guarded, 192-state case. Combine diagonal choices, face guards, square centers, octahedron-minus-edge tiles, ears, notches, and subdivided outer fan edges in one sector transfer.",
    "why": "These proposals vary the local tile, not the closure problem. A guarded triangle must be rainbow; conversely, its guard can take the missing fourth color and thereby satisfy all three corners. This removes private variables without assuming that unguarded edges are proper.",
    "compute": "With all hub triangles guarded, fix the hub to 0 and use states (inner color, outer color, preceding outer-neighbor mask), at most 3·4·16. Enumerate each tile's admissible assignments, check private vertices, union the masks at the retiring outer vertex, and export the next mask. For partially guarded cores also retain the inner-neighbor mask and track colors actually seen by the hub. Long fan edges can be swept one path vertex at a time.",
    "progress_signal": "For an explicit word w and repeat count k, a zero Boolean diagonal throughout the kth power of the period product excludes all colorings, including ones whose colors do not repeat with w."
  },
  {
    "idea": "Search four-terminal disks grown by guarded and unguarded rim replacements, beginning with both parities of the guarded path prefix.",
    "why": "Distinct pole colors leave exactly two colors for the prefix path, fixing whether its ends agree. An unguarded final replacement instead tests whether its three old neighbors are rainbow. Both effects are visible on just four terminals.",
    "compute": "Retain the four rim colors and each terminal's seen-color set, collapsed to a satisfied flag at size three. Enumerate the seed and each replacement, checking the retired vertex and all new guards. Keep equal-pole assignments. With seed vector s, guarded-prefix move F, word transfer T, and final acceptance vector f, test s F^(m−1) T^k f over the Boolean semiring.",
    "progress_signal": "A word must eliminate both the parity-constrained distinct-pole states and the equal-pole states. A zero final bit with the two rim-state computations is an exact certificate."
  },
  {
    "idea": "Search one- and two-layer annuli containing guarded two-pole path tiles, including the five-sector lock belts.",
    "why": "Arbitrarily long locks reduce exactly to two cases. Each path color avoids both pole colors. For distinct poles the endpoints agree exactly at even path length; for equal poles either endpoint relation extends at every length at least two.",
    "compute": "Replace each lock by that endpoint test: consecutive path vertices must differ, and every guarded triangle can then take its missing-color guard, satisfying its corners. For the two-layer guarded-cap annulus there are only 48 radial-line colorings. Transfer on consecutive line pairs, testing ordinary vertices from three lines. For the unguarded-hub belt also accumulate the inner-rim palette. Close cyclically.",
    "progress_signal": "Search one representative of each lock parity, not a range of lengths. An explicit word and repetition with no accepting closed walk certifies failure; rejecting only distinct-pole walks does not."
  },
  {
    "idea": "Search short three- and four-row strips for incompatible end conditions. Include seam-opened stacked bands, staircase panels with octahedral caps, and marked panels with asymmetric caps.",
    "why": "This tests a boundary relation directly: both ends can admit colorings individually while no coloring connects them. In the four-row family the marked middle squares already satisfy both inner rows, so only two rail vertices need masks.",
    "compute": "Enumerate each cap's realizable end states. Sweep panels, storing frontier colors and seen-color masks; test each retiring vertex against its actual degree quota. Normalize guards to missing fourth colors. The marked four-row case has at most 6400 states. For a repeated panel word test the Boolean product between the left and right cap vectors, not its trace.",
    "progress_signal": "A nonempty forward state set disjoint from the right-cap acceptance set gives a reproducible certificate for the specified caps, panel word, and repeat count."
  },
  {
    "idea": "Search nested pentagonal sleeves with the OOOIIIOIOI annulus walk, rotating the inner rim and varying which inner-edge triangles are guarded.",
    "why": "Two exposed degree-three vertices force rainbow neighbor triples. Three consecutive guarded inner-edge triangles can simultaneously require one outer vertex to avoid four specified inner vertices' colors. Unlike the rotated double-fan bands, this family has no rim-extension certificate supplied here.",
    "compute": "Initialize the five-terminal table from the guarded wheel cap. For each sleeve enumerate new rim colors, require guarded triangles to be rainbow, and test all retiring vertices using their old masks and new neighbors. Export the new rim colors and masks, collapsing masks of size three or more to success. Iterate reachable tables for a fixed period until rejection or repetition.",
    "progress_signal": "An explicit sleeve word and depth with no fully satisfied final rim certifies failure. Repetition of the reachable table decides all later depths for that word."
  },
  {
    "idea": "Reuse one separating-triangle table for octahedral towers, testing the six-face quadrilateral seed before the larger exposed-wheel tube necklaces.",
    "why": "The six-vertex seed already needs an improper repair: its poles must differ, yet a proper coloring would leave only two path colors visible to them. Towers can restrict that repair, but their new neighbors can also supply exactly the missing color.",
    "compute": "Index a tower table by three ordered corner colors and three neighbor-color masks. Start with the bare or guarded terminal triangle. Enumerate one masked octahedral shell, test its private vertices and retiring inner corners, and export the outer masks. Power this shell relation for the specified height. Join six tables on the seed, or sweep the tube tables around the wheel, unioning masks at shared vertices.",
    "progress_signal": "Cache distinct tower tables rather than retesting equivalent heights. An empty final join, with the six tower parameters or the wheel parameters and their tables, certifies failure."
  },
  {
    "idea": "Search stacked strips opened by successive deletions of a marked outer edge.",
    "why": "A single opening already rules out a proper solution without ruling out an improper one. Later openings and optional guards act on the vertices used by that repair, with only three active vertices required.",
    "compute": "Store the active triple's colors, neighbor-color masks, and capped degrees. Defer the marked edge so a subsequently deleted edge never contributes a spurious color. Sweep the stack, testing each forgotten vertex; process the optional guard and defer the next marked edge. Power the repeated stack and word transfers, then restore only the final marked edge and test the frontier.",
    "progress_signal": "A zero final bit for explicit stack heights, turns, guard bits, and repetition is decisive. Failure of the one-step proper coloring is not."
  },
  {
    "idea": "Search rings of arc-sharing wheels W(n,p,q) by compressing each of the two paths in a sector.",
    "why": "There are only three integer parameters. The exact interaction to retain is the palette at each sector hub, the colors supplied to each shared junction, and the palette accumulated at the central hub.",
    "compute": "Fix the central color. For each path record endpoint colors, first and last neighbor colors, and its palette. When advancing from (a,b) to (b,d), test b using the colors of a, d, and its adjacent hubs. Pair the two path tables, test the sector hub, then compose sectors on matching junction colors and masks. Union the inner-path palettes along each closed walk.",
    "progress_signal": "For explicit n,p,q, no diagonal walk of length n attaining a central palette of size at least three is an exact certificate. Path and sector powers permit large parameters without expanding the graph."
  },
  {
    "idea": "Prune three families with explicit affirmative certificates: triangulated polygons, rotated double-fan pentagonal bands, and single-defect double-fan collars.",
    "why": "None can yield a counterexample. In particular, the single-defect contradiction applies only to proper colorings; one local improper repair works for every width and circumference.",
    "compute": "For polygons, color the root triangle 1,2,3 and each child's new vertex with the color missing from its parent triangle. For rotated double-fan bands, start with a properly colored cap rim and missing-color guards. If a0,a1 have colors A,B and the other colors are C,D, use new rim (C,D,B,C,D) and missing-color guards. The three unguarded new vertices each see three colors, and the new rim is proper, so every rotation extends. For single-defect collars, alternate even/odd color pairs (0,1) and (2,3) on successive rings starting at the outermost; give the hub a color absent from its ring (2 for a one-ring disk). Change only u0 from 0 to 3. Every guarded core triangle remains rainbow. Give its guard the missing color and every exterior pole t_i color 1. Use path colors (3,2,0) in sector 0, (0,0,2,3) in the closing sector, and (0,2,3,0) elsewhere.",
    "progress_signal": "The deficit is exactly zero for every parameter in all three families: polygon diagonals witness three neighbor colors, the pentagonal extension preserves a valid rim, and each listed exterior path satisfies both its pole and its internal vertices."
  }
]
