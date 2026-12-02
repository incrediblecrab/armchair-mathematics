{
  "action": "deepen",
  "reason": "Move to corank 5, where three nested cyclic-flat inequalities can be violated simultaneously. A five-block transversal family realizes this interaction while allowing one exact computation to cover thousands of matroids.",
  "hypothesis": {
    "idea": "Test the duals of pentagon transversal matroids. Block B_i consists of n_i elements, each matchable to either slot i or slot i+1 modulo 5. Vary all five multiplicities independently.",
    "why": "For n_i≥3, the first block, the first two blocks, and the first three blocks form nested cyclic flats of ranks 2, 3, and 4. The size-5 occupancy (3,1,1,0,0) violates all three bounds: 3>2, 4>3, and 5>4. Thus the point-and-line star correction from corank 3 does not suffice here.",
    "compute": "For occupancy a, compute its primal rank by matching: r(a)=min_T (|T|+Σ_{i:{i,i+1}⊄T} a_i), over subsets T of the five slots. An occupancy c is cyclic exactly when r(c−e_i)=r(c) for every occupied block. Apply the cyclic-restriction recursion from the log, weighting c≤a by ∏_i binom(a_i,c_i); cache by occupancy so every multiplicity vector reuses its restrictions. Test all 3≤n_i≤8 up to dihedral symmetry, then extend the two slices (u,v,3,3,3) and (u,3,v,3,3) to compare adjacent and disjoint heavy blocks. Count negative Γ-roots exactly with multiplicities. For any deficit, retain the vector and independently recompute H* by twisted-kernel inversion with an exact Sturm certificate."
  }
}
