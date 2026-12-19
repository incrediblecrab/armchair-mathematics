{
  "action": "deepen",
  "reason": "Buryak’s Gaussian formula offers a way to rule out excess denominators for every genus and mark count at once. If it works, only deficits can falsify the conjecture.",
  "hypothesis": {
    "idea": "Every coefficient of the genus-g descendant polynomial has valuation at least −floor(2g/(p−1)) for p≥5.",
    "why": "In Buryak’s formula, the degree-2d term of ζ(z)/z has denominator 2^(2d)(2d+1)!. Legendre’s formula gives (p−1)ν_p((2d+1)!)≤2d. The Gaussian moments are integers, and the degree-c term of exp((Σx_i)^3/24) costs at most c/(p−1) in valuation. The key grading to verify is g=c+Σd_i.",
    "compute": "Check the grading and polynomiality in Buryak’s exact formula. Before taking Gaussian moments, clear the determinant denominators in each homogeneous part of the permutation sum: their product is primitive modulo p, so cancellation cannot cost p-adic precision. Apply the same argument to the final division by Σx_i, and handle n=1 from ⟨τ_(3g−2)⟩=1/(24^g g!). If the bound holds, test (g,p)=(22,5),(22,7) for deficits: one admissible nonzero residue of p^floor(2g/(p−1)) times an integral proves equality; only exhaustive vanishing certifies a counterexample."
  }
}
