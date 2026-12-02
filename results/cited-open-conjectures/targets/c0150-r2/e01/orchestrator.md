{
  "action": "team",
  "reason": "Test three ways a collision could arise: among small trees, within structured families at larger orders, or through a branch exchange that preserves the specialization. All three admit the same exact certificate.",
  "hypothesis": {
    "idea": "Search unrestricted unlabeled trees by increasing order; separately search caterpillars and lobsters by spine and branch sizes; in parallel, test exchanges of pendant subtrees between inequivalent attachment vertices.",
    "why": "The stable specialization sends each power sum p_j to 1/(1-q^j). Distinct edge-cut profiles can therefore yield the same rational function. Structured searches can reach orders beyond exhaustive enumeration.",
    "compute": "For fast filtering, let M_R(z) be the total weight of colorings of a rooted tree with root color i, where z=q^i. Define L(z^j)=1/(1-q^j) for j>=1. Then M_R(z)=z times the product over child subtrees C of (L(M_C)-M_C(z)), and ps(X_R)=L(M_R). Evaluate modulo a prime at q of multiplicative order greater than the tree order. For every equal-order hash match, check nonisomorphism by canonical tree encodings and independently compare the exact polynomials (product_{j=1}^n(1-q^j)) times sum_{A subseteq E} (-1)^|A| product_{K component of (V,A)} 1/(1-q^|K|). Report a counterexample only if those polynomials agree."
  }
}
