{
  "action": "extremes",
  "reason": "The evidence favors the conjecture. Two reusable bitsets make it practical to search both branches through n=100,000,000 without relying on the squarefree reduction or prime filters. This tests the least possible counterexample directly.",
  "hypothesis": {
    "idea": "Every n from 2 through 100,000,000 has a witness with small |w| in 20n+2=u²+v²+25w². Rank the hardest cases by their least |w|.",
    "why": "Let A mark indices n for which 20n+2 is a sum of two squares, and B mark those for which 20n−23 is. For w=2j the represented indices are exactly A shifted by 5j²; for w=2j+1 they are exactly B shifted by 5j(j+1). Thus two pair enumerations suffice for the whole window.",
    "compute": "Build A and B by enumerating 0≤u≤v with u²+v²≤2,000,000,002, restricting both coordinates to ±1 mod 5. Apply the shifts in increasing w through 128, recording the last newly covered indices. For each remaining n≥2, test every w through floor(sqrt(20n+2)/5). Report an omission only with a blocking prime congruent to 3 mod 4 of odd valuation for every residual; use n=1 as the excluded control."
  }
}
