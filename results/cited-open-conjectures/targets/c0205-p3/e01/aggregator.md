[
  {
    "idea": "Greedily minimize a three-chamber ring. Start with k=3, eight vertices per complete bidirected chamber, and three matched exits to the next chamber.",
    "why": "Minimality is guaranteed by the deletion process; the search only has to drive the number of (3,3) vertices to zero. Each seam arc is already critical: delete the other two exit tails and it is the only arc leaving its chamber.",
    "compute": "Try internal arc orders on one chamber. After a tentative deletion, require a k-fan from every vertex to distinct outputs, a k-fan from distinct inputs to every vertex, and k vertex-disjoint input-to-output paths. Allow a zero-length path at a port. These vertex-split flow tests are exact: paths between different chambers concatenate across matched seams, and same-chamber reachability after fewer than k faults can route through a surviving exterior vertex.",
    "progress_signal": "Rank orders by the number of joint-degree vertices in the finished chamber, counting seam arcs in the degrees. Zero gives an explicit order and a counterexample on three chambers. For the final certificate, save in- and out-trees after each allowed vertex deletion and a blocking set for each arc type. No supplied order attains zero."
  },
  {
    "idea": "Enumerate paired two-bank circulants, starting with two fibers, k=3, and m=2, then increasing m.",
    "why": "Every parameter passes the degree test, and translation by two and fiber permutations leave only three heavy arc types. This is a cheap deterministic search before trying large permutation spaces.",
    "compute": "Enumerate the two banks' shifts s_X,s_Y outside {0,1} and r_X,r_Y modulo 2m. For each heavy arc u→v, remove it and compute the minimum internal u-to-v vertex cut. Reject immediately if any value is at least k. For survivors, check k disjoint paths for every intact ordered-pair orbit, counting a direct arc only once. For larger fiber counts, a minimum cut can be chosen invariant under permutations of the nonterminal fibers, so their split capacities can be aggregated.",
    "progress_signal": "A passing shift tuple has intact connectivity at least k and three explicit deleted-arc separators of size k−1. Every other arc is critical by degree. A packing of k bypasses rules out a tuple after just one heavy-arc test."
  },
  {
    "idea": "Search deletion orders on one shared-hub petal, initially k=3 and r=s=4.",
    "why": "This also guarantees minimality, but plants critical arcs inside each petal rather than between chambers. One eleven-vertex calculation determines the joint-degree count for every multiplicity m≥4.",
    "compute": "Keep the hub clique intact while scanning the non-hub arcs of one petal. Delete xy exactly when k internally disjoint x-to-y paths remain without it. Excursions through other petals can be replaced by hub-clique arcs, so these decisions are exact globally. After replication, remove the hub arcs: distinct petals supply internally disjoint replacements. Each hub retains an in- and out-neighbor in every petal.",
    "progress_signal": "If b non-hub vertices finish with both degrees k, the final count is exactly mb. An order with b=0 suffices at m=k+1; save the order and the separator for every rejected deletion."
  },
  {
    "idea": "Exhaust the four-lane lifts of the eight-vertex template over all admissible four-arc sets P.",
    "why": "Every lift has zero (3,3) vertices and only seven heavy arc types. Unlike an arbitrary strip search, this one has a small exact computation even for unbounded lift length.",
    "compute": "Use the 16 subsets of P as boundary states. Test whether incoming and outgoing lane selections can be joined in one layer with used indegree and outdegree equal and at most one at nonterminals. An ordinary layer preserves lane count, so its largest Boolean matrix block has only six states. Insert source and sink layers with imbalance three and take cyclic products. Test every intact terminal-pair type and disable exactly one occurrence for each heavy endpoint test. Eventual periodicity of the ordinary matrix powers handles long lifts.",
    "progress_signal": "Record P and a length for which every intact pair admits three paths but none of the seven deleted arcs admits three bypasses. Extract a separator of at most two vertices for each failure. Exhausting the periodic cases can instead exclude this whole template."
  },
  {
    "idea": "Use one matched-seam search for the three-gate heavy-path cells, superposed ear cells, chorded cycles, and rooted arborescence splices.",
    "why": "These are different chamber generators with the same interface test. Prioritize the heavy-path and superposed-ear templates: their joint-degree count is already zero. For chorded cycles and rooted templates, discard positive degree counts before computing flows.",
    "compute": "For rings of at least three chambers, apply the single-chamber fan and linkage tests to the intact template, then to the template with one internal heavy arc removed. Failure of any local condition after that deletion is necessary and sufficient for criticality. Seam arcs have the other k−1 exit tails as witnesses. Test two-chamber variants directly rather than assuming the three-chamber argument applies.",
    "progress_signal": "On an intact passing template, count internal heavy arcs whose deletion preserves all local conditions. Zero, together with zero joint-degree vertices, suffices; instantiate three chambers and extract endpoint separators. A positive count identifies exactly which internal arcs need redesign."
  },
  {
    "idea": "Test parallel permutation-routing modules on k shared ports, starting with k=3 and r=4.",
    "why": "The switches force complementary degree pairs in every module, while port degrees are (m,m). Only the a→b arcs need nontrivial criticality tests, and multiplicity does not require an unbounded search.",
    "compute": "For each routing tuple, test m=k+1 and m=k+2. Use vertex-split flows, keeping terminal-containing modules separate and aggregating identical remaining modules with summed capacities. This preserves flow values by averaging and lifting. Once m≥k+2, an aggregate capacity involving the unmarked copies is at least k, so it cannot participate in a cut below k.",
    "progress_signal": "Retain a tuple only if every intact pair type has flow at least k and each deleted heavy arc has endpoint flow k−1. Expand the small passing multiplicity to recover ordinary vertex separators."
  },
  {
    "idea": "Merge the comb and asymmetric-port chain proposals; start with width eight and k=3.",
    "why": "Matched interfaces make every interbag arc critical. Unlike the degree-forced lifts, these chains allow different cap and interior masks, with an exact degree count and length cutoff.",
    "compute": "Compute the joint-degree count as b_left + n·b_middle + b_right for n middle bags. Discard positive counts. Test at most eleven middle bags, thirteen bags total, for connectivity after up to two vertex deletions and for endpoint separators after each internal arc deletion. On either side of a marked arc bag, damaged bags and the nonempty intact runs between them compress to at most 2k−1 positions without changing reachability.",
    "progress_signal": "Record the masks, ports, and number of internal arcs still admitting three bypasses. Zero on a strongly 3-connected, zero-count chain certifies the parameter. The cutoff applies to fixed masks and ports, not to all chains of that width."
  },
  {
    "idea": "Search periodic matching deletions from the third power of the directed ear ring.",
    "why": "The undeleted power has both degrees four. Endpoint-disjoint deletions lower at most one semidegree at any vertex, guaranteeing zero (3,3) vertices. Four vertices per cell make this the cheapest general cut-labeling strip.",
    "compute": "Enumerate periodic deletion matchings F. Use the 81 cell labelings by L,S,R, requiring both L and R somewhere, at most two S vertices in total, and no surviving L→R arc. Close the transfer product around the ring. Reject an intact graph admitting such a labeling; then suppress one heavy arc occurrence at a time and pin its tail in L and head in R.",
    "progress_signal": "A passing (period, repeat count, F) has no intact cut labeling and a recoverable labeling for every heavy arc orbit. The S labels are the exact deletion witnesses; a low count of unwitnessed orbits is not itself a counterexample."
  },
  {
    "idea": "Combine the periodically rewired two-rail searches: forward cycle powers with a matching first, then tree switches and counter-rotating chord permutations.",
    "why": "All three preserve degrees under head exchanges and use a one-way matching to separate the tight indegrees from the tight outdegrees. Only cross-arcs from a surplus-outdegree tail to a surplus-indegree head need witnesses. The simpler forward switches have fewer parameters.",
    "compute": "Start at k=3 and short periods. Reject loops, repeated arcs, and parameters with fewer than k cross-arcs in either direction. For each remaining template, scan L,S,R labelings with a window covering the maximum arc span. Check arcs in both directions when their later column arrives, close the cyclic window, and track whether both sides occur. Test the intact graph and one deleted occurrence per heavy orbit, not an entire deleted orbit.",
    "progress_signal": "An explicit parameter passes when no intact cut costs less than k and every heavy representative has a deleted-arc cut costing at most k−1. Backtrack the cuts; periodicity then certifies the other occurrences."
  },
  {
    "idea": "Group the offset-template strips: six-row lifts first, paired hexagons second, and two-spine matchings last.",
    "why": "All force zero (3,3) vertices. The six-row template has only five heavy representatives; the other two have nine. The hexagons can plant a three-arc exit cut, while the two-spine construction has the largest matching search.",
    "compute": "For small lengths, enumerate deletion sets of size at most two directly. For longer strips, use cyclic cut labelings with one marked heavy arc deletion. Six rows need 3^6 raw column states; in a hexagon cell each surviving bidirected component must be monochromatic, leaving at most 580 states under the two-deletion budget. For the two-spine template, the marked-block compression bounds the direct test at 33 blocks.",
    "progress_signal": "Track intact connectivity and the number of heavy types with endpoint separators separately. The planted hexagon example witnesses only the three ab types; it must still pass intact connectivity and all six ad and cd tests."
  },
  {
    "idea": "Use fully bidirected and k-regular families as exclusion filters, not search targets.",
    "why": "Every vertex of a k-regular digraph already has both degrees k. A minimally strongly k-connected bidirected digraph has a minimally k-connected underlying graph: a removable undirected edge would make either corresponding arc removable. Halin's degree-k theorem then forces a joint-degree vertex.",
    "compute": "Use directed cycle powers and bidirected K_{k,n} as exact controls. The former have n joint-degree vertices; the latter have n for n>k and 2k for n=k. In the cycle power, deleting the other k−1 successors witnesses arc criticality. In K_{k,n}, deleting the other k−1 vertices of the size-k part isolates the affected direction at the opposite endpoint.",
    "progress_signal": "These are rigorous exclusions, not evidence that the general higher-k analogue is true. None of the proposed asymmetric families comes with a passing parameter, and none challenges the stated k=2 theorem."
  }
]
