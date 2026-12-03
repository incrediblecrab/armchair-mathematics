[
  {
    "idea": "Exhaust the five three-light profiles at (k,n)=(3,15) by joining independently certified halves. Start with (p,q,ℓ,h)=(6,9,3,13), whose two heavy components split Q as 4+5.",
    "why": "Every heavy witness has X⊆Q or Y⊆P, and neither kind depends on how the three light tails are paired with the three light heads. This gives the broadest exact search without enumerating full digraphs first. The log contains no counterexample.",
    "compute": "For q∈{8,9}, p=15−q and q+3≤h≤13, enumerate packed Q→P forests H and three ports on each side. Enumerate internal graphs with P-outdegrees and Q-indegrees 2 at ports and 3 elsewhere, enforcing the opposite semidegrees ≥4 after adding H. For T⊆Q, mark u→v if u is the unique sender to v in T and |N⁺_{D[Q]}(T)|+|N⁺_H(T)|=3. Mark dually on P. Join only pairs whose marks cover H, then try all six port bijections.",
    "progress_signal": "Count forests admitting a covering pair of mark sets. A positive certificate is one labeled adjacency passing all 121 deletion tests: each mark gives its two-vertex separator, and every other arc is critical by its degree-3 tail or head. A negative closes a profile only with checked enumeration coverage."
  },
  {
    "idea": "Search all three four-light profiles at (3,15): (7,8,4,12), (7,8,4,13) and (6,9,4,13). Merge the fork, switch and path proposals by enumerating the light graph first.",
    "why": "Matching number ≥3 leaves just four shapes: a matching, either orientation of a two-edge fork plus two isolated edges, or a three-edge path plus one isolated edge. For a mixed witness, W=X∩P and Z=Y∩Q satisfy 6≤|N⁺(W)|+|N⁻(Z)|≤2+4. Equality forces each light component wholly to leave W with distinct heads or wholly to enter Z with distinct tails. The path therefore permits only pure witnesses.",
    "compute": "Start with the path and reuse the pure-shore join. For a common-tail fork every mixed X contains its center, so shared-head disjointness permits at most one mixed witness per heavy head; apply the dual rule to a common-head fork. Enumerate all relative placements of packed heavy forests, including isolates. Filter the 859,950 ordered two-deletion cuts and require one common internal adjacency satisfying connectivity and a sole-crossing cut for every heavy arc.",
    "progress_signal": "Track surviving forest placements by profile and light shape. Replay any survivor on all 121 deletions and save its heavy cuts. Closing these three profiles and the five above would leave (7,8,5,13), not exhaust n=15."
  },
  {
    "idea": "Run the 31,465-signing slice of the repaired (3,24) lift before attempting unrestricted signs.",
    "why": "This is a small, reproducible search. The edited base preserves unequal semidegrees and replaces the heavy cycles with two paths, so the forest obstruction does not discard every lift in advance.",
    "compute": "Use outgoing masks (1416,2060,35,579,1346,148,2200,608,1556,2180,2337,546), bit j denoting head j. Lift u→v by (u,i)→(v,i XOR s_uv). Fix zero signs on the ten heavy arcs and 0→3, an undirected spanning tree; choose four negative signs among the other 31. Reject a signing if three internally disjoint bypasses of a heavy arc all have its sign parity. Test survivors on all 301 deletion sets and find an endpoint-separating cut for each of the 20 heavy copies.",
    "progress_signal": "Count common signings surviving the bypass filter, then those with all 20 cuts. Exhausting weight four excludes only that slice; the same gauge-fixed search can then expand to other weights."
  },
  {
    "idea": "Repair the unresolved (4,28) lift-cache decisions before searching the separate opposite-sheet two-switch family.",
    "why": "The 91,884 unresolved pairings are not exclusions. Correcting a known residual-network error has a clearer payoff than starting another large lift search; asymmetric switches then change the neighborhoods relevant to heavy criticality without changing degrees.",
    "compute": "For cached pairings, test saturation with `!(a[i] & B(i+14))`, not `!a[i]`, and require one common signing. For the extension use masks (356,712,1283,534,108,89,51,12803,9733,3210,6420,13352,10448,6560). Sign the 13 arcs from Q={7,…,13} to P={0,…,6}, lift other arcs within sheets, and make one legal head swap inside P on sheet 0 and one inside Q on sheet 1. On each fixed graph add the identity to its adjacency matrix. For each heavy rc remove rows adjacent to c and columns adjacent to r; a perfect matching in the 22×22 residual rules out criticality.",
    "progress_signal": "Report verified joint decisions separately for cached pairings and new switches. A survivor needs 26 Hall witnesses on one adjacency: 23 independent residual vertices plus r,c give each sole-entry rectangle. Replay all 3,683 deletion sets."
  },
  {
    "idea": "At (3,16), search two independent 8×8 transition matrices between layers, pruning each against the other.",
    "why": "A 3×3 matching test can reject a matrix pair before global separator search. The reverse matrix is free, unlike a bidirected or reversal-symmetric host.",
    "compute": "In each layer give vertices 0–3 degree pair (out,in)=(3,4) and 4–7 pair (4,3). In each direction fix 0→4 and 1→5 as the only low-out to low-in arcs; allow no within-layer arcs. For each of the six heavy arcs u→v in each direction, take the other three out-neighbors of u and other three in-neighbors of v. Forbid a perfect matching between them in the reverse matrix: it would give three internally disjoint bypasses.",
    "progress_signal": "Count matrix pairs passing all twelve local tests. Absence of short bypasses is not criticality: require all 137 connectivity tests and an explicit separator after deletion of each heavy arc."
  },
  {
    "idea": "Plant two heavy witnesses at (4,16), the first order not excluded by the k=4 sieve.",
    "why": "This tests the smallest open k=4 order while fixing only two witnesses. Sheet symmetry reduces adjacency choices without requiring any further separator to be symmetric.",
    "compute": "Use two fixed vertices c,d and shores A={a1,…,a4}×{0,1}, B={b1,…,b3}×{0,1}. Allow only eᵢ=(a1,i)→(b1,i) from A to B; choose all other loopless arcs in sheet-swap orbits. Require both eᵢ heavy, semidegrees ≥4 and no (4,4) vertex. Deleting c,d,(a1,1−i) makes eᵢ the sole crossing. Solve for a sole-crossing cut for one representative of every other heavy orbit on the same adjacency.",
    "progress_signal": "A completion becomes a candidate only when every heavy orbit has a witness. Transport representative cuts by sheet swap and replay all 697 deletion sets; a negative applies only to this planted family."
  },
  {
    "idea": "Search the (3,16) cyclic-interval matrices with a delayed diagonal matching.",
    "why": "Two doubled and two omitted starts break circulant symmetry while leaving a finite family that can be reduced by column rotation. Tight expansion sets certify entries before vertex identities are chosen.",
    "compute": "On columns modulo 16 use each interval start once except for two omissions and two doubles. Give seven rows length 4 and nine length 5; retain column degrees eight 4s, seven 5s and one 6. Require |N(T)|≥|T|+3 for 1≤|T|≤13. Mark rc when equality holds, r∈T and only r meets c in T. Find a perfect matching M containing every unmarked entry and no degree-4 to degree-4 entry.",
    "progress_signal": "Only one high-to-high entry can be absorbed by M. For a passing matching contract its pairs; each nonmatching rc has X=T and separator M⁻¹(N(T)−{c})−T. Save these cuts and replay all 137 deletion sets."
  },
  {
    "idea": "Use the delayed-diagonal seed splice as a targeted construction for the ninth (3,15) profile, (7,8,5,13).",
    "why": "This avoids duplicating the eight full-profile searches above. The splice plants one tight six-row set but does not fix vertex identities or force a reverse cut. Its free 9×9 block makes it a construction search, not an exhaustion of the profile.",
    "compute": "Add the identity to the nine-row mask matrix (164,305,168,338,329,196,148,38,11). Delete three rows from one copy to obtain U and three columns from another to obtain V. Form [[U,0],[C,V]] with binary C. Require seven degree-4 rows, eight degree-4 columns, five low-low entries and thirteen high-high entries, with all other degrees above four. Apply the tight-set marking test for 1≤|T|≤12 and require one mixed perfect matching containing all unmarked entries.",
    "progress_signal": "Track row/column deletion choices admitting a degree-feasible block, then those admitting a common matching. A positive requires the contracted adjacency, its marking cuts and all 121 connectivity checks."
  },
  {
    "idea": "At (3,18), let the diagonal matching open two prescribed heavy cycles rather than fixing the heavy forest first.",
    "why": "A diagonal can absorb one dispensable high-high entry on each cycle. This gives a precise rejection condition before contraction and tests a different family from the reported two-twist repairs.",
    "compute": "Use eight degree-4 and ten degree-5 rows and columns. On the high vertices plant two disjoint 10-cycles; put two disjoint edges in the low-low block and fill the mixed blocks to degree. For every high-high rc remove the rows adjacent to c and columns adjacent to r. A perfect matching in the 13×13 residual forces rc onto the diagonal. Require expansion |N(T)|≥|T|+3 for 1≤|T|≤15 and one perfect matching containing every forced entry, one edge per cycle and no low-low edge.",
    "progress_signal": "Reject a completion as soon as either cycle has two forced entries. For a survivor extract 14 independent residual vertices per nonmatching heavy entry, reconstruct all 18 sole-crossing cuts and replay all 172 deletion sets."
  },
  {
    "idea": "At k=5, impose simultaneous Hall deficiencies in the noncyclic path-block matrices, trying n=20 before n=24.",
    "why": "This turns the obstruction that defeated the cyclic matrices into an exact construction constraint. It ranks below the smaller searches because every heavy entry needs a deficiency in the same free-block completion.",
    "compute": "On each side use n/2 degree-7 high vertices and n/2 degree-6 low vertices. At n=20 make the high-high block four disjoint five-vertex paths, two with row endpoints and two with column endpoints; make the low-low block a six-edge matching. At n=24 use six disjoint four-vertex high-high paths and leave the other blocks free. Require one mixed perfect matching M. For every heavy rc require no perfect matching after removing rows adjacent to c and columns adjacent to r. The residual has side t=n−7; t+1 independent residual vertices together with r,c give a sole-entry rectangle leaving four separator vertices after contraction.",
    "progress_signal": "Require 16 simultaneous Hall witnesses at n=20 or 18 at n=24. Emit M, the contracted adjacency and rectangles only for a graph passing all 6,196 or 12,951 deletion tests, respectively; the remaining arcs are degree-critical."
  }
]
