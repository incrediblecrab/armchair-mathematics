[
  {
    "idea": "At (n,d)=(11,4), look for a rank-4/rank-6 family obtained by deleting at most four sets from a family defined by forbidden triples.",
    "why": "For a collection H of triples, take all 4-sets containing a triple of H and all 6-sets containing none. This is automatically Sperner. The seed H={123,345,156}, where 123 denotes {1,2,3}, gives exactly 24+311=335 members against a bound of 330. It shatters {7,8,9,10,11}, so the question is whether a nearby construction can eliminate shattering while retaining 331 members.",
    "compute": "Enumerate H with at most four triples up to relabeling, retaining hosts of size 331 through 335. For each host, find a shattered 5-set S. Branch on deleting an entire trace class {A : A∩S=T}, one branch per T⊆S whose class fits the remaining deletion budget |F|−331. This is exhaustive: every successful deletion must empty one such class.",
    "progress_signal": "A surviving branch gives explicit members and a missing trace on each of the 462 five-sets. A host whose branches all fail is ruled out together with every subfamily of size at least 331, not just the undeleted seed."
  },
  {
    "idea": "At (12,5), search for a mixed-rank family on the 12 vertices of an icosahedron, invariant under its rotations.",
    "why": "Icosahedral symmetry distinguishes a triangle from three separated vertices without marking a coordinate or partitioning the vertices into blocks. Different configurations of six vertices can therefore omit different traces. There are only 96 subset orbits under rotations, or 82 under the full symmetry group.",
    "compute": "Start with the full group, then use rotations only. Give each subset orbit a Boolean selector weighted by its size. Forbid pairs of orbits containing comparable members and require total weight at least 793. For one representative S of each 6-set orbit, require some T⊆S for which every orbit realizing T is unselected. Compute realization from all members of each orbit, not just its representative.",
    "progress_signal": "Selected orbit representatives specify the entire family; expand them and record one missing trace for each of the 924 six-sets. A certified infeasibility result for the 96-orbit model rules out all rotation-invariant families at this parameter, without rank restrictions."
  },
  {
    "idea": "At (10,4), look for a counterexample with a seven-coordinate restriction supported on ranks 3 and 4 that has a sufficiently negative ballot deficit.",
    "why": "For any fixed seven coordinates, equation (1), averaged over their orderings, forces the eight restriction deficits to sum to at most −1 if |F|≥211. Thus some restriction A has 105δ₇(A)≤−14. The deficit threshold is necessary; the middle-rank support is the hypothesis to test.",
    "compute": "Use 70 membership bits for the triples and four-sets of [7]. Enforce incomparability and compute h_j, the number of shattered j-sets, from the trace tables. Require 105h₀+90h₁+70h₂+42h₃−105|A|≤−14. A negative deficit requires a missing triple trace: otherwise every set of size at most three is shattered and |A|≤35. By relabeling and complementation, two solver runs suffice, pinning the missing trace on {1,2,3} to either ∅ or {1}.",
    "progress_signal": "If both runs certify infeasibility, no counterexample can obtain the required deficit from a middle-rank-only restriction. If a restriction survives, pin it in a ten-coordinate search, trying each outside weight 0 through 3. Only an extension with at least 211 incomparable members and a missing trace on all 252 five-sets counts."
  }
]
