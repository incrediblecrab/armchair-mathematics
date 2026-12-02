[
  {
    "idea": "Problem 4.9 has a 23-vertex counterexample: take the path 0–1–…–19, attach leaves 20 and 21 to vertex 8, and attach leaf 22 to vertex 9.",
    "why": "The adjacent branching vertices preserve partition coverage: when there are no singleton blocks, the tree reduces to a path with vertex weights 3 and 2 at those vertices. Only prefix sums 9, 10, and 12 are forbidden. Despite the forced triple at vertex 8, the target coefficient is positive.",
    "compute": "Enumerate all 2^22 edge-cut sets. For each, insert the sorted tuple s of component sizes into H. If s has exactly one odd part d and d≥3, add d·x^(len(s)−1) to A(x). Theorem 4.1 with k=10 gives the requested coefficient as A(−2).",
    "progress_signal": "Exact certificate: |H|=1255=p(23), so the tree is CPET. A(x)=(1+x)^7(23+46x+22x²+3x³), giving [e_(3,2^10)]X_T=5. This refutes 4.9 but not 4.6: vertex 8 has two leaf neighbors."
  },
  {
    "idea": "For a simultaneous counterexample, test one-leaf spiders S(2d+1,2b,2a,1) with 1≤a≤b and d≥a+b, starting with S(15,12,2,1) on 31 vertices.",
    "why": "The unique degree-4 vertex has exactly one leaf neighbor. Moreover, the signed cut sum of Theorem 4.1 on these four paths simplifies to 7+4(d−a−b), so the sign is already positive throughout the search. Only CPET remains to be certified.",
    "compute": "Search orders up to 37. For each integer partition, reserve one largest part for the hub and pack the remaining parts into bins of capacities 2d+1, 2b, 2a, and 1. This test is exact: lay packed parts consecutively from each tip; conversely, swapping a larger arm block with a smaller hub block only frees bin capacity. Save one packing per type.",
    "progress_signal": "For S(15,12,2,1), the target coefficient is 7. Successful packings for all 6842 partitions of 31 would refute both problems; one unpackable partition rejects this parameter exactly."
  },
  {
    "idea": "For Problem 4.6 alone, search even-order trees with two degree-4 hubs joined by a path of length 2d+1. Give each hub one leaf and two even-length arms, of lengths 2a,2b at one hub and 2c,2e at the other.",
    "why": "Neither hub has two leaf neighbors. The tree has a forced perfect matching: match each hub to its leaf and pair the remaining path vertices. Contracting that matching gives a cheap exact test for all partition types having only even parts.",
    "compute": "Enumerate positive a,b,c,e and d≥0 at orders 22 through 32, modulo arm and hub swaps. Reject a tree if its matching quotient is not CPET: a matching edge has odd-sized sides, so no all-even partition can cut it, and quotient block sizes lift by doubling. For survivors, compute all types by rooted tree DP, storing the open component size and sorted closed sizes and trying both cut and join at each child edge.",
    "progress_signal": "A root table with p(n) distinct completed types certifies an even-order counterexample to 4.6. In contrast, a missing quotient type λ immediately supplies the explicit missing type 2λ upstairs."
  }
]
