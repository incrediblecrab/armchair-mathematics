[
  {
    "idea": "Test circuit-hyperplane relaxations of the binary spike represented by the columns e_i and e_i+u over F₂, where u is the all-ones vector, for 6 ≤ r ≤ 12.",
    "why": "Choosing e_i+u on an odd subset of the legs and e_i elsewhere gives a circuit-hyperplane. Any k of these 2^(r−1) hyperplanes can be relaxed. The four-element circuits formed by pairs of legs survive, so the paving result does not cover this family.",
    "compute": "Compute the unrelaxed Γ₀ by Theorem 4.9, grouping flats by the numbers of legs containing neither column, only e_i, only e_i+u, or both. One relaxation replaces a coatom by its r subsets of size r−1. Boolean inversion of the changed flag counts gives exactly Γ_k = Γ₀ + kΓ(U_{r,r}). Thus one flat computation per rank suffices to test every integer k by Sturm.",
    "progress_signal": "A negative-root count below deg(P) for P = Γ_k/gcd(Γ_k,Γ_k′) identifies an explicit candidate: relax the first k odd masks in lexicographic order and verify H* by kernel inversion. Conversely, a certified common interlacer for the two endpoint polynomials clears every k at that rank; real-rooted endpoints alone do not."
  },
  {
    "idea": "Test rank-seven transversal matroids with four classes of interchangeable elements whose allowed slots are A={1,2}, B={2,3,4}, C={4,5,6}, D={1,6,7}. Vary their integer multiplicities independently.",
    "why": "A and B together have rank four, as do A and D, but B and D together have rank six. Increasing the multiplicity of A therefore changes flags through two overlapping rank-four flats, rather than changing just one hyperplane or one marked orbit.",
    "compute": "For multiplicities m_i ≥ 4, a flat takes either the whole class i or fewer than |N_i| elements, where N_i is its slot set. This leaves at most 192 count vectors. Compute ranks by maximum matching, retain flats by the one-element rank test, and count flags with binomial inclusion weights. For each (m_A,m_B,m_C) in {4,8,32}³, compute Γ at m_D=4,5,6. These three values give exact interpolation: before a flag takes all of D it selects at most two individual D-elements, so each coefficient has degree at most two in m_D.",
    "progress_signal": "Isolate the negative-sign intervals of the cubic discriminant as a polynomial in m_D. An interval counts as a hit only if it contains an integer m_D ≥ 4; verify that instance by kernel inversion on the count-vector lattice with inclusion multiplicities. Checking degree drops separately makes a no-hit result valid for every m_D ≥ 4 on each of the 27 slices."
  },
  {
    "idea": "Test the cographic matroids of K_{3,m} with the first j edges of the triangle ab, bc, ca added among the three hubs, for 4 ≤ m ≤ 7 and 0 ≤ j ≤ 3.",
    "why": "In the cographic matroid each leaf cut is a three-element circuit. Adding a hub edge preserves all those circuits but changes which unions of paths support cycles. This tests flats defined by bridgeless complements, not the connected partitions used in the graphic complete-graph search.",
    "compute": "An edge set F is a flat exactly when its complement B has no bridges, and rk(F)=|F|+1−c(B), counting isolated vertices. In B each leaf has neighborhood ∅, ab, ac, bc, or abc. Store the histogram of these five types and the retained hub-edge mask; test bridgelessness on one representative. Count inclusions by multinomial weights for changing leaf types. Apply Propositions 4.6–4.7 to these weighted inclusions to obtain H* without enumerating flags.",
    "progress_signal": "For each of the 16 graphs, compare the negative Sturm count with the degree of the square-free part of Γ. For any deficit, publish (m,j), H*, and the exact Sturm variations, independently rebuilding H* from the orbit-weighted zeta matrix by characteristic-kernel reversal, sign twist, and reduced-kernel inversion."
  }
]
