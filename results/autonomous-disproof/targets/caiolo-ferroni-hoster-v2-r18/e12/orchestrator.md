{
  "action": "deepen",
  "reason": "A projective cone gives a new exact test: a nonreal zero of a single inverse-incidence entry for a representable matroid would force a counterexample over sufficiently large extension fields. This avoids trying to realize the formal mixture.",
  "hypothesis": {
    "idea": "For a rank-r matroid N represented by vectors v_e over F_q, test the cone C_Q(N) consisting of the apex [0:1] and all points [v_e:a] for a in F_Q, where Q=q^k. Start with the rank-six pencil and spike examples and the higher-rank duals already computed.",
    "why": "H* of the cone is polynomial in Q, and its Q^r coefficient is J_N=(T_N^{-1})_{0,1}. Indeed, each of the Q^r hyperplanes avoiding the apex is a copy of N. Chains through such a hyperplane contribute J_N times the final-cover factor Z(-x)_1−T_1=1. All other chains have at most Q^(r−1) lifts. Thus a nonreal zero of J_N persists for all sufficiently large Q.",
    "compute": "Screen J_N by exact square-free Sturm counts. Also test finite Q even when J_N passes: use two flat types over each base flat F, namely graphs of linear forms on span(F) and flats containing the apex. For F⊆G, a fixed graph over F lies in Q^(rk G−rk F) graphs over G and one apex flat over G; an apex flat lies only in the latter. These multiplicities give the full T and Z inversion without enumerating cone points. For any failure, specify the base representation and a finite Q, then independently verify the polynomial by flag counts and certify the root deficit by Sturm."
  }
}
