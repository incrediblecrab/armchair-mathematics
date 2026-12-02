{
  "action": "deepen",
  "reason": "Test elongations of partition matroids. A single parameter changes flats at several ranks, and unequal block sizes let those changes occur in different orders. Unlike another lift sweep, this search has explicit thresholds at which to look for a loss of real-rootedness.",
  "hypothesis": {
    "idea": "Take disjoint blocks of sizes n_i with capacities a_i, and form the union of their partition matroid with a rank-k uniform matroid on the same ground set. For occupancies s_i, its rank is min(sum_i s_i, k + sum_i min(s_i,a_i)). Use 1 <= a_i < n_i and 0 < k < sum_i(n_i-a_i).",
    "why": "Write e(s)=sum_i max(0,s_i-a_i). Testing the rank increase from adding one element shows that s describes a flat exactly when e(s)<k or every block with s_i>=a_i is full. Thus when k crosses a subset sum of the block slacks n_i-a_i, whole types of flats change. Several such types can occur on one flag.",
    "compute": "Search ranks k+sum_i a_i from 9 to 17 with three to six unequal blocks. For each size profile, test k immediately below, at, and above its nontrivial slack subset sums. Group flats by occupancy: for s<=t coordinatewise the exact extension count is the product of binom(n_i-s_i,t_i-s_i). Use the logged top-column recurrence with these counts. Certify any failure by giving the block parameters, exact H*, and square-free factorization with Sturm counts showing fewer real zeros, counted with multiplicity, than its degree. A missed separator alone is not a failure."
  }
}
