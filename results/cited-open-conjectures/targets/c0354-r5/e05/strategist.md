[
  {
    "idea": "At slack 9, several additions could share enough deletions to improve the anchor-free product at (n,p,q)=(13,2,2) or (14,2,3).",
    "why": "The best products have sizes 968 and 1300. Removing their two top-degree anchor types costs only 2 and 4 sets, respectively. Thus a joint trade from the remaining product needs a net gain of only 3 or 5. Separate Hall tests charge shared deletions more than once.",
    "compute": "Let C be the product minus its anchors. For every positive-weight, self-compatible nonanchor type t outside C, compute its conflict neighborhood N(t) in C by the log's prefix test. For each compatible pair a,b with overlapping neighborhoods, form D=N(a)∪N(b). Test the 32 distinct D with smallest seed deficit w(D)−w(a)−w(b), retaining the best seed per D. Keep C outside D and find a maximum-weight compatible subset of outsiders with N(t)⊆D. If a pool exceeds 22 types, test its seed plus the 20 heaviest others; this keeps each restricted test exactly enumerable.",
    "progress_signal": "A selected pool of weight at least w(D)+3 or w(D)+5, respectively, wins. Save the selected and deleted type lists so both compatibility and the integer gain can be replayed. A miss excludes only the pools tested."
  },
  {
    "idea": "Near a tie between splits, four consecutive total ranks could profit by using different prefix lengths, rather than choosing between the two tied products.",
    "why": "For sets of ranks k and l, both constraints reduce exactly to |A∩B|≥max(p,k+l−n+q). Which term controls the pair changes near the middle ranks. Changing several ranks together can therefore admit a layer that conflicts with an unchanged neighbor in every single-layer test.",
    "compute": "Use (n,p,q)=(17,3,3) and (19,4,4). Fix all but the four ranks nearest n/2 to one tied product, trying each product in turn. At each movable rank k allow the empty layer or all k-sets with |A∩[m]|≥b, independently for 5≤m≤12 and every feasible b. For each pair of candidate layers, partition at their two prefix endpoints. Minimize Σ max(0,a_j+a'_j−t_j) over their allowed occupancy vectors on the resulting blocks of sizes t_j. Check self-pairs and fixed layers, then enumerate compatible four-layer choices with exact binomial weights.",
    "progress_signal": "The winning thresholds are 7541 and 13025 sets, respectively. The four (k,m,b) choices and the fixed split specify the entire family; the pairwise minima certify it. Beating one splice but not the full product benchmark is not a win."
  },
  {
    "idea": "At (n,p,q)=(24,2,2), use four triples whose internal occupancies can certify both constraints even when total rank certifies neither.",
    "why": "On 12 coordinates grouped into four triples, take two points from each of three triples and leave the fourth empty. Any two such traces occupy at least two common triples, contributing at least two common points. Since both traces have rank six, they also omit at least two common points. Treating the 12 coordinates as one rank block gives zero for both minima.",
    "compute": "Use the other 12 coordinates as an ordinary block Y. A type is a sorted list a of four triple occupancies in {0,1,2,3} and b=|F∩Y|: only 455 types before filtering. For two types, pair a with a' in reverse order. The exact minimum intersection I is Σ max(0,a_i+a'_(5−i)−3)+max(0,b+b'−12); reverse order minimizes this convex sum. Minimum common omission is 24−Σa−b−Σa'−b'+I. Filter self-pairs, then seek a weighted clique containing a (0,2,2,2) type. Its type weights are C(12,b)·4!·∏C(3,j)^(h_j)/h_j!, with h_j the multiplicity of j and the factorial divisor taken for each j.",
    "progress_signal": "The search space contains the balanced product of size 1586²=2515396. A clique of weight at least 2515397 gives an explicit orbit list and an exact certificate. An upper bound at or below 2515396 with the specified type forced rules out this particular triple construction."
  }
]
