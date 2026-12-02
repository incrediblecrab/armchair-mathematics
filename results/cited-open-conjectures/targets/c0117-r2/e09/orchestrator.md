{
  "action": "synth",
  "reason": "Combine the column log-convexity certificate with the insertion-rate pairing. Together they could settle degree 13 for every length pair, then settle one more degree per additional certified column.",
  "hypothesis": {
    "idea": "For each width k, certify all three ordering inequalities beyond a finite cutoff T, then check only the prefix exactly. Start with widths through k=12, which suffice for d=13.",
    "why": "Write R_s(k)=p(s+1,k)/p(s,k). Once a column is log-convex, R_s(k) is nondecreasing and bounded above by k² because p(s,k)≤k^(2s). If both adjacent columns are log-convex from T and h_T(k)>(k−1)², then R_s(k)≥R_T(k)>(k−1)²≥R_s(k−1) for all s≥T. This proves the odds inequality and makes p(s,k−1)/p(s,k) nonincreasing. Hence h_s(k)=R_s(k)−p(s,k−1)/p(s,k) is nondecreasing in size, and h_s(k)≥h_T(k)>(k−1)²≥h_s(k−1) proves width monotonicity.",
    "compute": "Reuse the known moment bases through k=11 and find the H,C propagation base for k=12. For each adjacent pair choose T beyond both bases and check h_T(k)>(k−1)² by integer cross-multiplication. Check odds and both h orderings below their cutoffs, including support boundaries. Apply the pairing identity to certify d=13, then repeat through k=16 for d≤17. If a prefix ordering reverses, test the affected full coefficients; only an exact A<B is a counterexample."
  }
}
