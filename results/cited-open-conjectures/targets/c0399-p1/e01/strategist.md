[
  {
    "idea": "Test the diagonal fold of D6 × A5 that simultaneously swaps the two D6 fork tips and reverses the A5 path.",
    "why": "The fold has 17 vertices: four fixed vertices and 13 pairs. Chen's theorem gives exactly 300 red mutations upstairs, but it counts each paired orbit twice. If F is the red total at the four fixed vertices, the folded count is (300 + F)/2. Chin's prediction of 170 is therefore equivalent to the sharper, testable claim F = 40.",
    "compute": "Assign one integer label per orbit and copy it to both members of each pair. Scan all 16 sign patterns of large labels on the four fixed vertices, varying smaller integer offsets on all 17 orbits. Run (2.2) upstairs for 16 black-then-white rounds, the full Coxeter period. Reject any tie; count F at the four fixed vertices over the entire period.",
    "progress_signal": "A single F != 40 suffices. Save the 17 orbit labels, the four individual red counts, the minimum absolute comparison gap, and the final state. The formula above then gives the exact folded discrepancy without relying on a choice of valued-matrix convention."
  },
  {
    "idea": "Test a simply-laced non-product with different red components: a red path a1-a2-a3-a4-a5 and a red D4 with center c and leaves u,v,w. Take the blue components to be the paths a1-u-a5, a2-c-a4, and v-a3-w.",
    "why": "The two adjacency matrices commute, so this is a periodic admissible ADE bigraph. It is not a Cartesian product: its red components are A5 and D4, both of Coxeter number 6 but of different shapes. The three blue A3 components have Coxeter number 4. The prediction is 54 reds in 90 mutations, with no folding or multiplicity issue.",
    "compute": "Mutate black vertices {a1,a3,a5,c} first. From several nonsymmetric integer base labelings b, sweep the lines b+s(e_a1-e_a5) and b+s(e_c-e_a3) for 10 full rounds. Propagate affine labels in s, splitting intervals at exact rational zeros of each comparison. Discard tied endpoints and any interval with an identically zero comparison; evaluate a rational interior point in every surviving interval.",
    "progress_signal": "An open interval with a red total other than 54 gives a generic witness: clear the midpoint's denominators and replay its ten per-round counts and state return. If every interval gives 54, that rules out the tested slices, not the whole fan."
  },
  {
    "idea": "Search connected, non-Cartesian valued pairs of ranks 5 through 8 whose common symmetrizer has at least three distinct entries.",
    "why": "This targets a failure neither preceding test can see: red counts can move among three root-length classes while weighted totals stay unchanged. For example, at symmetrizer levels 1, 2, 4, deviations proportional to (2,-5,2) cancel under both direct and reciprocal weighting but not under ordinary counting.",
    "compute": "Enumerate each color as a finite Dynkin forest with a common Coxeter number across its components. Fix the red forest up to isomorphism and permute the blue one; retain disjoint supports, connected bipartite union, commuting unsigned matrices, and a common positive symmetrizer with at least three levels. Exclude Cartesian products and certify periodicity from Chin's classification before testing labels. For each survivor, replay bounded integer labelings over its certified full period using the column sums in (2.2), rejecting every tie.",
    "progress_signal": "Record, by symmetrizer level, the sum of R_i - h_Gamma, where R_i counts reds at vertex i. A nonzero unweighted sum is the hit, whether or not either weighted sum vanishes. Preserve both matrices, the integer labeling, the signed comparison gaps, and the state return as the certificate."
  }
]
