{
  "action": "team",
  "reason": "The evidence favors no sharing. The main gap is reproducibility: the n=4 and n=6 box counts are not positivity certificates, and the 1,771 cells for n=10 through 98 can be checked independently. These audits can run in parallel.",
  "hypothesis": {
    "idea": "The reported even-size bounds survive exact replay, including the near-copying regime at n=4 and n=6.",
    "why": "The small-size endpoint proof matters. Write h=n−ℓ. For 0<h<1, the right derivative at τ=h of the relaxed slack β²(D+V)−DL² is 2βp_n(βh−D). At h=1/2 this is negative for both n=4 and n=6. That is a failure of the relaxation, not a physical counterexample; the separate endpoint-shell estimate must supply the missing bound.",
    "compute": "Assign one audit each to n=4 and n=6. Reconstruct the endpoint-shell inequality and the interior box polynomials, giving exact domains, sign witnesses, and a check that their union covers every admissible parameter, including q=1. The third audit should regenerate P for every even n from 10 to 98, split at τ=z_j, and verify its minimum on each closed cell by exact signs at both endpoints and every interior root of P′. If a check fails, return the exact parameter and identify which inequality fails."
  }
}
