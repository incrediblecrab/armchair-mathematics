{
  "action": "deepen",
  "reason": "At N=57, the existing pair test can be extended from D²≥G to 6D²≥G without a prime-size cutoff. One finite replay would test every ten-odd-prime step with v₂(G)=3 or 4, v₃(G)=1, or v₅(G)=1, and every eleven-odd-prime step with v₂(G)=3 and v₃(G)=1.",
  "hypothesis": {
    "idea": "No 13-hit window survives when the product of the sign-column weights outside the ten largest is at most 6. Applying the existing collision lemma to those ten columns gives two disjoint pairs with a common divisor D satisfying G/D²≤6.",
    "why": "Write the two pair sums or differences divisible by D as hD and kD. The extreme roots satisfy y_max²−y_min²≤56G. If both expressions are sums or both are differences, then |h²−k²|≤224G/D²≤1344. In the mixed case, hk≤2y_max(y_max−y_min)/D²≤672. These bounds persist after reducing h:k, so the ratio search is finite, including the equal case 1:1.",
    "compute": "Enumerate those coprime ratios and disjoint anchor pairs i<j and s<t in [0,56]. Absorb the removed gcd into D′ and set λ=G/D′². Solve (k−λ(t−s)/k)²−(h−λ(j−i)/h)²=4λ(s−i) for positive rational λ. For each solution count exactly the n in [0,56] for which (h−λ(j−i)/h)²/4+λ(n−i) is a rational square. A count of 13 gives an integer certificate by clearing denominators with a common square; otherwise report the covered tiers as exclusions, not as proof of the conjecture."
  }
}
