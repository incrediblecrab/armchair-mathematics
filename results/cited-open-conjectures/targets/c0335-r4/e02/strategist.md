[
  {
    "idea": "Split the last level between two nonsibling partial parents while keeping exactly as many leaves as the complete tree C.",
    "why": "If the two partial loads sum to more than Δ−1, C uses one full parent and one partial parent for those same children. The competitor changes neither the leaf count nor the level sizes. It tests whether shortening distances from leaves in a sparsely occupied branch can outweigh the cost of splitting the load.",
    "compute": "For Δ=4,5, put b=Δ−1 and fill depths 1 and 2. Give root branch i a load t_i=bq_i+r_i of depth-three leaves: q_i parents get b children and, if r_i>0, one gets r_i. Enumerate sorted loads 0≤t_i≤b² with exactly two nonzero remainders whose sum exceeds b. There are 60 load multisets at Δ=4 and 910 at Δ=5. Compare each with C at n=1+Δ²+Σt_i.",
    "progress_signal": "For each tree use x=D^j1 and take L,U as the minimum and maximum of (Dx)_i/x_i. A load tuple and rational bounds U(T)<L(C) certify a counterexample. If U(C)<L(T) throughout, all 970 cases favor C."
  },
  {
    "idea": "Test two or three fewer leaves without introducing any degree-two vertices.",
    "why": "Replacing a degree pair (Δ,1) by (Δ−2,3) preserves order and degree sum but creates another branching site. Unlike subdividing an edge, this can put several peripheral leaves closer together. The question is whether that saving compensates for the loss of branching capacity elsewhere.",
    "compute": "Take Δ=5,7 and k in {Δ+2,2Δ+1,Δ²,Δ²+1,Δ²+2}. At n=2+(Δ−1)k, C has k vertices of degree Δ and all others are leaves. Replace q disjoint pairs as above for q=2,3. Realize the new degree list breadth-first in decreasing order; also move one intermediate-degree entry to each earlier rank, leaving the rest sorted. The root gets its listed degree in children and every later vertex gets one fewer.",
    "progress_signal": "First discard T if its exact mean row sum 2Σ_e s_e(n−s_e)/n is at least U(C), where s_e is one side of the edge cut. For survivors, compute rational power bounds. A winning certificate consists of Δ,k,q, the breadth-first degree list, and U(T)<L(C)."
  },
  {
    "idea": "Join two independently unfinished binary trees across a central edge, with every nonleaf still of degree three.",
    "why": "Each endpoint of the central edge sees leaves at three depths. At fixed order, balancing the two halves may shorten distances from the deepest leaves on the lighter side, even though it increases the number of pairs crossing the edge. This tests central-edge balance without changing the degree sequence.",
    "compute": "Let B_h(t) be the perfect rooted binary tree through depth h with two children added to each of its first t leaves in left-to-right order. Join the roots of B_h(s) and B_h(t). For h=3,4,5 enumerate 1≤s≤t<2^h with at least one of s,t odd. Oddness guarantees a leaf with no leaf sibling, excluding uniform binary amplification. Compare with C at Δ=3 and n=2^(h+2)−2+2(s+t), skipping unrooted isomorphs.",
    "progress_signal": "At fixed h and s+t, a certified advantage for a more balanced split over a less balanced one supports the proposed mechanism, but does not refute the conjecture. Only an explicit (h,s,t) with U(T)<L(C) does; the existing evidence still favors C."
  }
]
