[
  {
    "idea": "Problem 4.6: search spiders S(a,b,c,1) with a≥b≥c≥2 and 22≤n=a+b+c+2≤43, including even orders.",
    "why": "This loses no counterexample orders. At a degree-4 vertex of a counterexample, Theorem 4.5 forces exactly one leaf neighbor. Replace each of the four branches by a path of the same size. Every previously realized partition type survives: lay the blocks not containing the hub consecutively from each arm tip, leaving the unused vertices for the hub block.",
    "compute": "For each partition, put a largest part h at the hub: if a smaller hub part worked, swapping it with h only frees arm capacity. Pack the remaining parts into bins of capacities a,b,c,1 by exact subset DP. Test two-distinct-size partitions first for fast rejection, then all remaining types. For a survivor, save the packing of every type; each packing specifies the cuts.",
    "progress_signal": "One survivor refutes 4.6, regardless of its e-coefficient. Conversely, an exhausted order with no survivor excludes every structural counterexample at that order, not just spiders."
  },
  {
    "idea": "Problem 4.9: start at n=23 with a path extending 8 edges left and 11 right of v. Attach two leaves at v and one at its immediate right neighbor. The target coefficient is +5; CPET is the remaining test.",
    "why": "More generally, put the extra leaf j edges right of v, with a edges on the left and b edges beyond the extra leaf's parent. For positive even a,b and odd j, Theorem 4.1 gives 3+2(b−a−j). This targets a sign change while retaining the two leaves predicted by 4.6.",
    "compute": "For types without ones, the two attached leaves at v and the extra leaf must stay with their parents. Thus a type is realized exactly when its parts can be ordered with no proper prefix sum in {a+1,a+2,a+j+3}; the seed forbids {9,10,12}. Use multiset DP: a submultiset M is reachable if its sum is allowed and some M minus one part is reachable, starting at the empty multiset. Save predecessors. Types with ones follow by absorbing the ones into another part and then peeling leaves from that block; the all-ones type is trivial.",
    "progress_signal": "A successful predecessor chain for every no-one partition of 23 certifies the seed. If it fails, retain the first missing type and sweep j=1,3,5 and odd n≤41 with 3+2(b−a−j)≥0."
  },
  {
    "idea": "Problem 4.9 beyond caterpillars: give v two leaves and two neighbors u,w. Attach paths of lengths L,r at u and t,s at w. Start with (L,r,t,s)=(20,3,2,7): n=37 and the target coefficient is +23.",
    "why": "For positive even L,t and odd r,s, the coefficient is 2(L+t−r−s)−1. Both sign formulas can be checked directly from Theorem 4.1: root at each vertex x, let E_x count edges with an even descendant subtree, and let I_x indicate that every branch at x is even. Marking a vertex of the unique odd block, summing over subsets of those edges, and excluding a singleton odd block gives the coefficient as (−1)^((n−3)/2) times the sum over x of (−1)^E_x(1−2^deg(x) I_x).",
    "compute": "Remove the L new path vertices and enumerate cuts only in the remaining core: just 2^16 masks for the seed. Record each profile (d,μ), where d is the size of the component containing u and μ lists the other sizes. A type λ works exactly when μ is a submultiset of λ and some remaining part q satisfies d≤q≤d+L. Extend the root component by q−d path vertices; the rest of the path takes all remaining parts in order. Reuse the core table for every even L with n≤45.",
    "progress_signal": "One core mask and one q per partition certify CPET without enumerating cuts of the 37-vertex tree. If a type is missing, vary r in {3,5}, s in {5,7,9}, and t in {2,4}, retaining only nonnegative-coefficient cases."
  }
]
