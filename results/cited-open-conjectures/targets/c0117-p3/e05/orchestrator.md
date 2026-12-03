{
  "action": "deepen",
  "reason": "Reduce the search to finitely many cases for each fixed m. Unlike extending the top-deficit scan, this can settle entire rows for every n and every degree, starting with m=3.",
  "hypothesis": {
    "idea": "Inserting the maximum gives a uniform high-degree certificate. The remaining degrees admit explicit cutoffs in n from a single hook-length lower bound.",
    "why": "For a permutation with LIS j, inserting the maximum in any of the first j positions preserves j; inserting it last raises j by one. Thus P_{n+1} ≥_x xP'_n+xP_n. Set b_i=P_{m−1,i} and L_i=P_{m,i}−P_{m−1,i−1}. The degree-d difference D is at least Σ_{i+j=d}(j b_i−L_i)P_{n,j}. Only 1≤i≤m−1 matter because L_m=0. Hence D≥0 whenever d≥m−1+ceil(max_i L_i/b_i).",
    "compute": "Exhaust m=3 through 8 first. For each remaining d≥3 put J=d−1: the i=1 term in the lower bound is (J−1)P_{n,J}, and every negative term has j<J. For n≥J, bound P_{n,J} below by (f^λ)^2 using the transpose of the balanced J-row partition of n, and bound P_{n,j} above by j^(2n) via RSK tableau row encodings. Compute an exact cutoff beyond which the positive term dominates; certify persistence in each residue class modulo J using the hook-length ratio from n to n+J. Check uncovered n below the cutoff by exact convolution, reusing the scan through 300. A negative lower bound alone is not a failure: report a counterexample only if the exact D is negative."
  }
}
