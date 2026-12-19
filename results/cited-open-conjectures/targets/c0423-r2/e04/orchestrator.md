{
  "action": "extremes",
  "reason": "The evidence favors the conjecture. The previous search ranked targets by class number, but the exact distance from omission is the fraction of three-square representations with a coordinate divisible by 5. A complete window can identify the worst cases without guessing which factorizations matter.",
  "hypothesis": {
    "idea": "Among surviving squarefree targets, the smallest qualifying fraction may concentrate in an arithmetic family that the prime-only search missed.",
    "why": "For t=20n+2, a three-square triple has either exactly one coordinate divisible by 5 or all three coordinates congruent to ±2 modulo 5. Thus the qualifying fraction is exactly 3r_L(t)/(3r_L(t)+B(t)), where B counts the latter triples. A counterexample requires fraction zero, not merely a small denominator.",
    "compute": "Rank every surviving squarefree target with 10^6<n≤4·10^6 by this fraction, using exact integer cross-products. Compute r_L by residue-class theta convolution. Compute B independently as 24 times the coefficient of q^(n−1) in (Σ_k q^(5k²+2k))(Σ_k q^(5k²−3k))², with k over Z: there are three choices for the even coordinate and eight sign choices. Compare minima in the two successive doubling intervals; test any recurring factorization or congruence pattern in the fresh interval 4·10^6<n≤8·10^6. For any zero, certify omission by exhibiting a prime 3 mod 4 of odd valuation in every residual t−25w²."
  }
}
