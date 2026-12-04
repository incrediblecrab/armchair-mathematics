{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search for a counterexample among centered Gaussian polynomials whose law is permutation-invariant but whose draws need not be symmetric. The expected sensitivity is exactly computable from one correlation per Hamming layer. An unbounded expected ratio yields deterministic witnesses without having to predict their sign patterns.",
  "hypothesis": {
    "idea": "Use a positive semidefinite covariance matrix on the Walsh monomials of degree at most d. Allow correlations between monomials so that the evaluation variance changes with Hamming weight. Test whether this can make adjacent evaluations point in substantially different directions across many central layers.",
    "why": "Constant evaluation variance cannot work: after normalizing the evaluation vectors to unit length, Gaussian sign disagreement is at most half their Euclidean distance, and the degree-d Fourier energy bound gives expected sensitivity at most √(nd). Layer-dependent normalization is the specific mechanism left to test.",
    "compute": "Write v_s>0 for evaluation variance at weight s and b_s for covariance across an edge from weight s to s+1. The exact expected sensitivity is 2^(1−n) Σ_{s<n} binom(n,s)(n−s) arccos(b_s/√(v_s v_{s+1}))/π. For fixed variance profiles, candidate upper bounds on the central b_s are linear constraints on the permutation-invariant PSD matrix. Search with n/d² growing; pursue a certificate only if it gives an explicit covariance family whose ratio to d√n diverges, not merely a better finite constant."
  }
}
