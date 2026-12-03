{
  "action": "deepen",
  "reason": "For μ=(5,3,2,1), the certified slope k=15 already determines every signed layer for all 32 Schur targets. Testing the remaining slopes can either expose a negative coefficient missed at k=15 or settle this shape for every k.",
  "hypothesis": {
    "idea": "Look for a negative coefficient where adjacent signed layers overlap, testing small slopes before analyzing the separated bands.",
    "why": "The q-degree bound 14 makes the encoding i+15h injective. For k≥15, reciprocity with D=21k+3 reduces the search to degrees d=jk+r with 0≤j≤10 and 0≤r<k.",
    "compute": "Decode b_ih=[q^i t^h sλ]Jμ from (1−q)^11 Fλ at k=15. For k=2,…,14, compute each coefficient through ⌊D/2⌋ as the sum of b_ih binom(d−i−kh+10,10) over i+kh≤d. For k≥15, apply the forward-difference test to that sum in k−15 for each fixed r≤14, and in (r−15,k−r−1) for r≥15. If the test is inconclusive, use the chamber-bound fallback; a negative difference alone is not a counterexample. Verify any negative coefficient independently with the specialized Schur Gram equations and report (μ,λ,k,d) and its exact value."
  }
}
