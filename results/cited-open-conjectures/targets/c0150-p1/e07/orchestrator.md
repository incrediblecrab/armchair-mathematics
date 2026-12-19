{
  "action": "extremes",
  "reason": "The earlier leaf search moved one bundle and capped its size at 30. Moving several bundles allows cancellation between sites. Low-weight coefficients can test this family for every bundle size, not just up to a larger cutoff.",
  "hypothesis": {
    "idea": "Two inequivalent placements of two or three equal bundles of pendant leaves on the same core may have identical stable specializations at a particular positive bundle size m.",
    "why": "Fix a weight cutoff K. For m>K, every site bearing a bundle must have positive color in any coloring of weight at most K: color 0 would force its leaves to contribute at least m. At a site of color c>0 bearing a bundles, the leaf factor is (1/(1-q)-q^c)^(am). Its base has constant term 1, so each coefficient through degree K is a polynomial in m. A single nonzero coefficient difference therefore reduces the entire unbounded tail to finitely many candidate integers.",
    "compute": "For each core on 8–12 vertices and each bundle count 2 or 3, enumerate vertex multisets modulo core automorphisms, allowing repeated sites. Start at K=16. Compute the coefficient polynomials through K by truncated tree coloring DP and compare placements on the same core. Test m≤K directly; for m>K retain only positive integer roots common to all nonzero coefficient differences. If all differences vanish, raise K and test the newly crossed sizes directly. For every surviving modular tie, require distinct unrooted canonical codes and equality of the exact cleared polynomials (∏_{j=1}^n(1-q^j)) ps(X_T) before reporting a counterexample."
  }
}
