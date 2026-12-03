[
  {
    "idea": "Close the residual ten-point case by splitting each antipodal pair into a parity bit and a representative bit.",
    "why": "This gives a sharp upper bound without enumerating quotient patterns. It also shows that a counterexample of least modulus must have odd modulus.",
    "compute": "Let M(D) be the maximum number of holes whose pairwise unions fit in translates of D. In Z/(2q), let C and A be the occupied and double fibers of D modulo q. The parity supports of two compatible holes have union in one translate of C, so at most M(C) parity vectors occur. At fixed parity, differing representative bits force both points of each differing fiber into the common translate. Thus the representative words have pairwise XOR supported in translates of A. Russell's agreement/intersection theorem bounds their number by M(A). Consequently M(D) ≤ M(C)M(A), with |C|+|A|=|D|.",
    "progress_signal": "In the residual case the reported quotient bounds give 64·16=1024, attained by all subsets of D. Conditional on the earlier exclusions, this closes d=10. No counterexample follows, and the general conjecture remains open here."
  },
  {
    "idea": "Close the 243 eleven-point Fano fiber blocks with one parity-slice argument.",
    "why": "For D in Z/7 × Z/3 with fiber 0 full, fibers 1 and 3 double, and the rest singleton, the proposed 17-word slice can be ruled out independently of all singleton heights.",
    "compute": "Within a fixed parity slice, subtract one word by XOR and identify the four even words per fiber with F₄. Every pair differs only on a Fano line. If a pair differs on three sites, the entire slice is fixed off that line: otherwise the difference lines from a third word to the pair cover at most two of the three sites. On the line, align the labels x,y at its two double sites so that differences nonzero at both satisfy Δx=Δy, as required by their common height shift. The full-site value together with x+ωy, for ω in F₄ outside {0,1}, separates the words, giving at most 16. Otherwise the diameter is at most two. Normalize a distance-two pair to 00,ab on its differing sites. A word changing any exterior site has one exterior entry and local pattern a0 or 0b. If both patterns occur externally, their exterior entries must coincide and there are at most four words. If neither occurs, there are at most 16. If just one occurs, all words lie in a radius-one ball about that midpoint. In such a ball each edge {t+1,t+3} permits at most three single-site changes in total: if both ends are used, their change labels must match under the prescribed bijection. These edges form a seven-cycle, so three disjoint edges and the remaining site give at most 1+3·3+3=13 words. Diameter at most one gives at most four.",
    "progress_signal": "At most 128·16=2048 holes, attained by a star. Neither a 17-clique search on the 232 even words nor a full clique search is needed for these blocks."
  },
  {
    "idea": "Search asymmetric lifts of two Singer lines, starting with the 21-point group.",
    "why": "These odd-order blocks test a different eleven-point profile: two full fibers, two double fibers and one singleton. The smaller sweep has only 54 raw inputs and places no restriction on the family.",
    "compute": "Use (v,L)=(7,{0,1,3}), then (13,{0,1,3,9}), in Z/v × Z/3. For each nonzero a, put a singleton of height zero at L∩(L+a), full fibers on the rest of L, and independently phased double fibers on the rest of L+a. Enumerate H⊆D+t for every shift, deduplicate H, and weight each exact placement mask P(H) by its number of holes. Maximize the weight of pairwise-intersecting masks, using anchor bounds before branching.",
    "progress_signal": "A height tuple and intersecting masks of recomputed weight at least 2049 for v=7 or 65537 for v=13 certify excess. The represented holes, complemented, specify the family exactly."
  },
  {
    "idea": "Test the nine thirteen-point blocks on Z/7 × Z/3 directly; skip their 129-word parity screen.",
    "why": "The screen always passes. All 4⁴=256 even words on fibers {0,1,2,3} already form an XOR clique: only fiber 2 is double, so its required pair can always be placed by choosing the vertical shift. This does not produce 8193 compatible holes.",
    "compute": "Take full fibers at 0,1,3, heights {0,1} at 2, and singleton heights a,b at 4,5. For each of the nine choices enumerate the 21·8192 shift/subset incidences and search the exact weighted placement-mask graph. This avoids extending large numbers of parity cliques that certify nothing about other slices.",
    "progress_signal": "Intersecting masks totaling 8193 certify a counterexample; an exact upper bound of 8192 excludes that parameter."
  },
  {
    "idea": "Search unrestricted phase trades on Z/31, using the three-coordinate construction as a cheap first test.",
    "why": "There are only 210 choices of four nonzero cosets of {1,5,25}. The earlier orbit-restricted search does not exclude taking individual phases or sharing the same star loss across several outsiders.",
    "compute": "Start with D={1,2,3,4,5,7,10,13,15,19,20,25} and X={15,20,21}. For K disjoint from X form P_e(K)=P(K∪e) for the three pairs e⊂X. Discard empty masks; seek 1025 distinct K whose masks intersect pairwise for each e. For the unrestricted test, enumerate exact weighted masks of all holes. Select pairwise-intersecting outsider masks T not containing shift zero. Subtract from their weight the weight of each star mask disjoint from at least one member of T, counting each loss once.",
    "progress_signal": "The restricted certificate has 4·1025 holes by adjoining zero or one point of X to each K. In the unrestricted test, net gain at least one gives at least 4097 holes; retain T and all surviving star masks."
  },
  {
    "idea": "Test small Fano witness systems on Z/7 × Z/3 by exact generator counts and star trades.",
    "why": "Pair-dependent witnesses can be tested without an unrestricted clique search. One version costs at most 511 inclusion-exclusion terms per block and witness assignment.",
    "compute": "Use lines i−{0,1,3}. Give at most two sites the height set {0,1} and the rest {0}. On line i allow one chosen height at i and require every assigned height at its other sites. The resulting at most nine shift masks intersect pairwise. For 11≤|D|≤17 count the union of the power sets of their common block intersections by inclusion-exclusion. For the nested variant take rows (Z/7) minus {u}, L, and (−L)∪{v}, with L={0,1,3} and v outside −L. Replace point zero on each incident outer line by any inner line on a second shift panel. The 25 resulting masks generate a compatible pool K. Against a star S, match K minus S to S minus K on incompatible pairs.",
    "progress_signal": "The direct count must exceed 2^|D|. For the nested variant the exact pool optimum is |K∪S| minus the maximum matching size; at least 8193 wins, and deleting a minimum vertex cover recovers the holes."
  },
  {
    "idea": "Test whole agreement cosets for eleven-point blocks with two full, two double and one singleton fiber.",
    "why": "This trades completeness for a smaller exact search on larger moduli. Common-direction cosets and packets with different free directions are distinct tests.",
    "compute": "In Z/(3q), q=9,15, sweep the fiber positions and heights. Let K be the words supported in some D+t and V the 16 even words on the two full fibers. Retain cosets wholly in K; seek 129 cosets including V whose pairwise XOR cosets are wholly in K. For q=7,11 in Z/q × Z/3, instead place full fibers at 0,1, doubletons {0,1} and {1,2} at 2,4, and a singleton at 3, also permuting these positions. In each vertical translate take the 256-word subspace even separately at each height. Test its cosets in that block, optionally offset by one exterior bit. Seek nine disjoint packets with every pairwise XOR in K.",
    "progress_signal": "The targets give 2064 or 2304 agreement words against 2048. Coordinate-down-compress a successful collection, then verify every union of compressed holes, including self-pairs, against all translates. Failure excludes only the packet ansatz."
  },
  {
    "idea": "Search backward for 17 words on eight active coordinates with |B|=4, solving for the odd modulus rather than imposing a cutoff.",
    "why": "This searches by small |B| rather than small complement. The realization step is exact; the main cost is enumerating witness assignments up to relabeling.",
    "compute": "Enumerate 17-member upsets on eight labels. Choose a four-point witness inside every intersection of minimal members, including self-pairs. Use at most eight distinct witnesses, since a fixed point of B must translate to a distinct active label for each distinct shift. Order each witness e and impose x[e_j]=b_j+t_e. Compute Smith normal form. Test maps of the torsion subgroup to the cyclic group of its odd exponent part that separate all label differences with zero free part. Separate the other differences by a linear functional modulo a sufficiently large coprime prime, then combine the two cyclic images.",
    "progress_signal": "Output the modulus, eight distinct residues, B, the 17 words and the witness shifts. Checking the minimal intersections certifies 17·2^(n−8) members, strictly above the star's 16·2^(n−8)."
  },
  {
    "idea": "Reserve larger Fano majority trades for mask-weighted min-cut, starting at modulus 35.",
    "why": "Strict majorities at a shared Fano point guarantee a common actual shift even when different pairs use different heights. A cut measures the gain after star losses; outsider counts alone do not.",
    "compute": "In Z/7 × Z/5 use full rows 0,1, row 2 equal to L={0,1,3}, row 4 equal to −L+δ, and row 3 empty. For h_i in {0,1}, give site i either {(i,h_i)} or {(i,h_i),(i+1,h_i),(i,h_i+1)} as its witness set. Admit outsiders whose placement mask contains a strict majority at every site of some Fano line. Group outsiders and star holes by exact mask; join disjoint masks and compute a minimum-weight vertex cover by integer min-cut. At modulus 63 apply the same test to still-unexcluded blocks with three full rows {0,1,3} or {0,3,6} and opposite Fano rows at two other heights, using witness heights c_i+{0,3,6} at site i.",
    "progress_signal": "If outsider weight is W and cover weight is τ, the exact optimum on the pool is 2^|D|+W−τ. Only W>τ wins; masks outside the cover certify the family. The star sizes are 2^20 and 2^27 respectively."
  }
]
