{
  "action": "team",
  "reason": "If L is the maximum order of an induced path in G, then k₀ = max(5, L+1) is the smallest eligible k. A graph violates the conjecture for some k exactly when k₀−3 cops lose, so each graph needs only one cop threshold tested.",
  "hypothesis": {
    "idea": "Test three sources in parallel: small connected graphs from exhaustive catalogs; strongly regular graphs with large domination number; and graphs obtained by adding edges to the Petersen or Robertson graph.",
    "why": "The catalog gives an unbiased baseline, symmetry makes larger game states tractable, and edge additions test whether induced paths can be shortened before the extra edges let fewer cops win. Do not assume either statistic is monotone under edge addition.",
    "compute": "Compute L by exhaustive induced-path extension and set q = k₀−3. Discard any graph with a dominating set of size at most q: those cops capture on their first turn. For survivors, solve the q-cop game by exact retrograde analysis with passes. For any hit, retain the adjacency list, the induced-path exhaustion counts, and a robber safety region giving a safe start against every cop placement and a safe reply to every cop move."
  }
}
