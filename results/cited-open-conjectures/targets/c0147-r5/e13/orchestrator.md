{
  "action": "deepen",
  "reason": "The evidence favors positivity, but the 288 targets for μ=(6,5,4,3,2,1) have only passed the outer bands. Use the remaining round to test every middle band rather than just the next one.",
  "hypothesis": {
    "idea": "Test whether any middle-band cancellation gives a negative coefficient for the six-row staircase.",
    "why": "Reciprocity reduces the search to d≤28k+7. For k≥8 this requires only bands h≤28, and in band 28 only residues r≤7 can matter.",
    "compute": "Reuse the Gram solve from (2.1) with normalization (1.1) to recover [t^j]Nλ through j=28 and q-degree 35. Reflect to recover the remaining layers and check k=1,…,7 directly. For k≥8, apply the existing Newton-difference certificate to bands 3,…,28. If a difference is negative, test actual coefficient values; report a witness only after independently recomputing [q^d sλ] at the specified k from the specialized Gram equations."
  }
}
