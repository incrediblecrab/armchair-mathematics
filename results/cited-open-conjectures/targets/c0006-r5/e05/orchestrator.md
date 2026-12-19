{
  "action": "deepen",
  "reason": "The triangle-free Ramsey–Turán bound at n=28 and independence number at most 11 gives at most 152 red edges. Blue AP_12 avoidance needs at least 153, so (3,12) cannot give a 28-vertex counterexample. At (3,14), an explicit triangle-free family clears the corresponding bound for the first time, by two edges.",
  "hypothesis": {
    "idea": "For some m≥6, order a word with one copy each of 0,3,6 and m copies each of 1,2,4,5,7. Colour a pair red exactly when its letters differ by 3, 4, or 5 modulo 8. Seek an order avoiding blue AP_(2m+2).",
    "why": "The word has 5m+3 vertices, exactly the conjectured value for k=3 and ℓ=2m+2. Its red graph is triangle-free. It has 5m²+5m+2 red edges against a necessary minimum of binom(3m+3,2): at m=6 this is 212 versus 210, and the slack grows with m.",
    "compute": "Start with m=6. For every blue clique Q of size 2m+1 and each vertex x outside Q, impose a cheap necessary ordering constraint: in the sorted set Q∪{x}, at least one prescribed AP edge incident to x must be red, since every edge not incident to x is already blue. Search all interleavings subject to these constraints, adding a constraint for each further blue path found by the exact inward DP. Try m=7,8 if needed. Certify a hit with the literal word and its exact maximum left-starting blue AP length; an exclusion applies only to the tested family and parameter."
  }
}
