[
  {
    "idea": "Keep the degree sequence and all level sizes fixed, but split the last level across root branches instead of filling it consecutively.",
    "why": "This isolates the packing rule. Moving a pair of sibling leaves can increase the mean distance while reducing distance sums at peripheral vertices. The mean alone does not determine the largest eigenvalue.",
    "compute": "Start with the full degree-3 tree of height h=4,5,6. Each root branch has m=2^(h−1) leaves. In branch i, give two children to each of its first a_i leaves in left-to-right order. Enumerate m≥a_1≥a_2≥a_3≥0, grouping triples by k=sum(a_i). At fixed k the complete comparator C fills one branch before the next; for h=5,k=17 its triple is (16,1,0). For each distance matrix D use x=D^j·1 and the exact bounds L=min_i (Dx)_i/x_i and U=max_i (Dx)_i/x_i. Each product takes two passes over the tree.",
    "progress_signal": "A triple with U(T)<L(C) is a counterexample: save the triple, iteration counts and rational bounds. If L(T)>U(C) for every nonpacked triple, these shell redistributions are ruled out for the tested heights."
  },
  {
    "idea": "Test whether two partially filled central hubs can beat a complete tree having at most one partially filled vertex.",
    "why": "This changes the degree sequence, not just the leaf placement. When the two hubs carry equal loads, every leaf has the same distance sum. The test asks whether that symmetry compensates for unused branching capacity at the center.",
    "compute": "Join hubs u and v. Give them q and r off-edge children respectively; on each side every subsequent internal vertex has b=Δ−1 children and all leaves are h edges from their hub. Test Δ=4,…,8, h=2,…,4 and 1≤r≤q≤b−1 with q+r≥Δ. The order is n=2+(q+r)(b^h−1)/(b−1)>Δ²+1, and the maximum degree is exactly Δ. Start with (Δ,h,q,r)=(4,2,2,2), giving n=18. Compute integer distance sums from a representative of each (side,depth) cell to every cell. Apply the rational bounds above to this quotient and to the breadth-first complete comparator of order n.",
    "progress_signal": "Save a parameter tuple and a rational separator U(T)<L(C). Quotient bounds certify the full tree because a positive cell vector lifts to a positive vertex vector with the same coordinate ratios."
  },
  {
    "idea": "Look for a ranking reversal when identical deep binary trees are grafted onto every leaf of an irregular seed.",
    "why": "Grafting makes distances between descendants of the original leaves dominate the matrix. A seed that loses to the complete tree at its original order need not lose after this change in which vertex pairs carry most of the weight.",
    "compute": "Enumerate unlabelled seeds with 8–12 leaves, all degrees 1 or 3, for which no root puts all leaves on two consecutive levels. At each of the s leaves graft a full binary tree of height t=1,2,4,8,16, retaining the leaf as its root. The new order is n=s·2^(t+1)−2. Grafting identically onto the complete seed of order 2s−2 gives the correct complete comparator: each expansion fills the old last level and extends its occupied prefix consecutively. For both trees use singleton internal seed vertices and one cell per graft per depth. Compute quotient entries by counting shortest-path distances; even at t=16 there are at most 214 cells.",
    "progress_signal": "Record the seed edge list and t if the candidate quotient's certified upper bound falls below the comparator's certified lower bound. If the opposite strict separation holds throughout, that supports the conjecture for these grafted families, not for arbitrary trees."
  }
]
