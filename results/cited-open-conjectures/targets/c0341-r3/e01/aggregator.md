[
  {
    "idea": "Start with two identical square caps glued a quarter-turn apart. Test k=2 and one annulus first; vary the four straight-path, diagonal-path, and pole-path lengths independently.",
    "why": "One scalar decides whether the caps glue: the difference D between the two opposite-pair overlaps on the boundary square. The supplied seed p=(2,2,2,2), q=(3,3,3,3), t=(2,3,3,3) is already (5:2)-colorable: alternate {1,2} and {3,4} on both squares and give the pole {1,3}. Search asymmetric variants rather than retesting it.",
    "compute": "Filter by exact odd girth on the glued graph: in the parity double cover, a length-L path costs L and flips parity iff L is odd; minimize dist((v,0),(v,1)). For coloring, use palette mass 2k+1 and vertex mass k. Endpoint overlap z must satisfy k-z≤s on a path of length 2s, or z≤s on one of length 2s+1. These bounds are exact because two steps can replace one unit of color mass. Minimize and maximize D using 49 pattern masses per annulus and 14 at the pole, matching full square marginals.",
    "progress_signal": "A nonempty cap LP with min D>0 or max D<0 certifies a gluing obstruction: the quarter-turn negates D, while D=0 makes the entire square profile invariant. An exact dual bound of either sign and eligible lengths certify a counterexample. If the interval contains zero, discard the pair at every fold denominator."
  },
  {
    "idea": "Test period-six subdivisions of the stacked tetrahedron chain with a single six-bag LP before choosing the chain length m.",
    "why": "This tests arbitrarily long chains at fixed cost. Three shared terminals retain joint color information that a single shared edge cannot. Start at k=2 with L1=(3,1,1,1,3,2), L2=(2,2,2,2,2,2), L3=(3,1,3,3,1,3), then vary the template while retaining the separating square.",
    "compute": "Use 16 palette masses per consecutive four-vertex bag, the exact path-overlap bounds, and all eight trace masses on each shared triple. At palette 2k+1 let P be the feasible pairs (a,b) of initial and final triple profiles for six bags. Test a=b. If P is nonempty but misses the diagonal, compute rational c with c·(b-a)≥1 throughout P.",
    "progress_signal": "A diagonal point colors every repetition. Otherwise the drift inequality telescopes: any feasible m satisfies m≤(2k+1)(max c−min c). Test the first integer beyond that bound for odd girth; if eligible, the template, m, and rational drift certificate suffice. If P is empty, test m=1 directly."
  },
  {
    "idea": "Enumerate nonuniform subdivisions of the K4 tiles in P_m[K2], composing tiles along their shared two-vertex fibres.",
    "why": "This is the cheapest broad length search: a fibre profile has only one free overlap, and each tile has 16 palette variables. At k=2 only lengths 1 through 5 are needed, not an arbitrary cutoff.",
    "compute": "Project each tile LP at palette 2k+1 and demand k onto its incoming and outgoing fibre overlaps, then compose compatible relations. For this simple core, cap even lengths at 2k and odd lengths at 2k+1: beyond those lengths the overlap bound is vacuous, and an alternative return path has at least two edges, so truncation creates no forbidden odd cycle. Check odd girth on the assembled chain.",
    "progress_signal": "Look for a prefix whose attainable overlap interval is disjoint from that required by a suffix with the same shared fibre length. Rational interval endpoints with a strict gap certify infeasibility for every denominator; mere failure to glue two particular colorings does not."
  },
  {
    "idea": "Search square-ring antiprism chains with paired odd and even paths on each link; include the central-cube tube as a variant.",
    "why": "Each lens restricts endpoint overlap to an interval only one unit wide. On a unit-edge square the two opposite-pair deficits sum to at most one, so two neighboring bands can compete for a genuinely limited quantity.",
    "compute": "For lens lengths 2p+1 and 2(k+1−p), with 0≤p≤k, impose p−1≤z≤p at palette 2k+1 and demand k. Use 49 pattern masses per pair of unit squares, matching square traces. For the tube variant use unrestricted subset patterns on each ring-pair bag where ring edges themselves are replaced, and impose zero overlap on the unchanged cube edges. Run the parity-distance filter with both lens arms present.",
    "progress_signal": "Start with two bands and project each onto the two overlaps of their common square. Disjoint feasible regions give a small rational separating certificate. Report the arm parameters and odd girth as well: the fact that every lens has length 2k+3 does not rule out a shorter odd cycle elsewhere."
  },
  {
    "idea": "Enumerate short nonconstant words of capped-antiprism sectors at k=2, with each of the six sector-edge lengths in {1,2,3}.",
    "why": "Two global hubs couple all sectors, yet only four transfer states are needed once the hub choices are fixed. The supplied constant word (2,2,2,3,1,1) has a (5:2)-coloring and is a control, not a hit.",
    "compute": "Filter period-p words and repetition counts m for odd girth at least seven. Average nonnegative dual weights over period rotations. For each hub mask, transfer over the four selection masks of (x_i,y_i), optimizing the six private path interiors with endpoints fixed. The largest diagonal of the mth max-plus power closes the ring; add selected hub weights once and maximize over hub masks.",
    "progress_signal": "For integer weights of total W and exact maximum independent weight A, require 2W>5A. This certifies the strict fractional violation because every (a:b)-coloring gives bW≤aA. The weight search itself is a rational LP with O(p+log m) fixed-size transfer stages."
  },
  {
    "idea": "Sweep the ladder-expanded prisms first on the tight diagonal: take odd s≥1, m=3s, t=(9s−1)/2, k=t−1, and repeat spoke lengths t−3,t−3,t−2.",
    "why": "This is a low-cost search beyond k=2 with no length-word optimization. On the diagonal the circumferential cycle and the local odd cycles both have length 2t+1. The first instance is (s,t,k)=(1,4,3).",
    "compute": "Check odd girth exactly. Average weights over three-sector rotations. Transfer over 16 masks recording selection of the two outgoing ladder ends in each layer. With spoke endpoints fixed, each ladder has three rung states and its optimum takes O(t) operations. Close the three-sector transfer by its sth max-plus power and optimize the weights by rational LP.",
    "progress_signal": "Return s,t and integer weights only if (t−1)W>(2t−1)A, with A recomputed by the transfer. Equality is not a violation. Off-diagonal instances with 9s≥2t+1 remain available after the tight sweep."
  },
  {
    "idea": "Merge the icosahedron proposals into one search over its 30 independent edge lengths; do not restrict ordinary girth to six.",
    "why": "The fixed 12-vertex core allows dense, non-chain interactions with no LP growth as k or path lengths increase. The antipodal-edge and asymmetric pole/pentagon constructions are starting profiles on the same core.",
    "compute": "Use 4096 masses indexed by subsets of the core, with total 2k+1, each vertex marginal k, and the even/odd path bounds on each edge overlap. Enumerate length profiles up to core symmetry and the simple-core parity caps 2k and 2k+1. Within a parity pattern, prioritize coordinatewise minimal odd-girth-eligible profiles: adding two to a length can only relax its coloring constraint.",
    "progress_signal": "An explicit 30-length vector, its minimum odd cycle sum, and rational Farkas multipliers for threshold infeasibility are sufficient. Feasibility is also conclusive for that vector: clear denominators and extend each path independently."
  },
  {
    "idea": "Test phase-shifted wheel caps at k=2, starting with period p=4 and shift d=1 and varying the hub and boundary attachments.",
    "why": "The seed's three-edge excursion forbids identical endpoint color sets at every fold denominator. Unlike an isolated precoloring obstruction, two shifted copies impose their restrictions on the same boundary choices. The transfer still needs only eight states.",
    "compute": "Fix the two hub-selection bits and transfer across cut triples (upper ring vertex, shared boundary vertex, lower ring vertex). Optimize path interiors conditionally, charge each vertex once, and close m repetitions by max-plus powering. Use period-invariant dual weights and verify odd girth on the chosen finite graph.",
    "progress_signal": "Compare the shifted and unshifted motifs, but accept only explicit p,d,m, path data, and weights with 2W>5A for the shifted graph. The transfer must optimize both caps with the same boundary bits; optimizing the caps separately misses the proposed obstruction."
  },
  {
    "idea": "Search single subdivided bipyramid pages, then escalate to periodically patched bipyramids with heptagonal disks. Omit edge-glued books.",
    "why": "Gluing along a unit edge cannot raise chi_f above the worst page: its two disjoint endpoint sets can always be matched by relabeling. Patching a heptagon is different because the two disks must agree on all six vertices of a rim path.",
    "compute": "For a plain page use bags {x,y,v0,vi,v(i+1)} with at most 32 masses each and exact path constraints. For patched pages at k=2, fix the two pole bits and use a two-state sector transfer on the rim endpoints. Enumerate the six rim bits once for both disks, then optimize their interiors separately. Check odd girth and close the periodic transfer exactly.",
    "progress_signal": "A plain page needs an eligible length vector and threshold-LP infeasibility certificate. For patches, require the decoration word, repeat count, and weights with 2W>5A. A disk that merely rejects one rim assignment is useful for pruning, not a counterexample."
  },
  {
    "idea": "Sweep four-row triangular cylinders with length-three diagonals and periodic horizontal and vertical lengths in {1,2,3}.",
    "why": "Four rows permit interacting facial constraints at modest transfer cost. Start near the period-three profile with unit horizontals and length-two verticals except for one length-three middle vertical; it provides an eligible density control.",
    "compute": "At k=2, filter each template and circumference for odd girth at least seven. Use a 16-state column transfer on the four core vertices, optimizing vertical and rightward path interiors conditionally and charging each once. Optimize period-averaged weights with the exact cyclic maximum-independent-weight recurrence.",
    "progress_signal": "A template and repetition count survive only with rational weights satisfying 2W>5A. At fixed parity, discard lengthenings of a template already certified colorable for the same circumference."
  },
  {
    "idea": "Merge the staggered and rotated hub-grid searches into one cylindrical block transfer, starting with two block rows and short shift periods.",
    "why": "Both replace the interior of a 5-by-5 vertex block by a hub on five boundary terminals. Keep both proposed terminal masks: they have different cyclic gap patterns. Arbitrary circumference is cheap relative to increasing the height.",
    "compute": "For each period, use exact independent masks on the vertical seams and maximize the local weight subject to the two seam choices, including the hub only when all its terminals are absent. Count each seam once. Average weights by period rotations and use the largest diagonal of the max-plus period power for A. Verify odd girth for the explicit cylinder.",
    "progress_signal": "Increase the height only after the two-row motif sweep. A positive result is a terminal-mask array, repeat count, and integer weights with 2W>5A; neither high average degree nor a low unweighted independence ratio is a substitute for that comparison."
  },
  {
    "idea": "Reserve twisted C14 precoloring-patch chains for the higher-cost search; begin with two blocks and the inequivalent interface twists.",
    "why": "The seven-terminal cap already forbids a concrete profile at every scale: a common 2s-set would need at least 7s incidences on its C7 rim but can supply at most 6s. The cost is carrying a full C14 boundary law rather than one or two overlaps.",
    "compute": "For each block and end cap, use distributions on independent sets with every vertex marginal at least 2/5. Match probabilities of every exact independent boundary trace, including the empty trace, after each twist. This is exact because matching laws can be coupled conditionally on the shared trace.",
    "progress_signal": "A disjoint pair of attainable port-profile regions gives a rational separation target. For a finite chain, report its length, twist, verified odd girth, and either threshold-LP infeasibility multipliers or integer weights with 2W>5A. Rejecting the common-set profile alone does not suffice."
  }
]
