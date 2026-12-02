{
  "action": "deepen",
  "reason": "Residue classes give shorter progressions to which the proven values of Q apply. This settles the odd-q branch at N=70 without testing quartets: odd squares occupy one index class modulo 8 and even squares one modulo 4, giving at most Q(9)+Q(18)=5+7=12 hits. At N=57 the same idea gives a sharp rigidity test modulo 5.",
  "hypothesis": {
    "idea": "Exclude a 13-hit progression at N=57 when 5 does not divide q by testing two forced five-hit blocks simultaneously.",
    "why": "The two nonzero square residues modulo 5 each allow at most Q(12)=5 hits. Squares divisible by 5 are divisible by 25, so they allow at most three hits. Equality forces all three at t,t+25,t+50 with 0≤t≤6. Dividing those terms by 25 gives three squares in progression with step q. Modulo 5 they must be 4,0,1 or its reverse, so q≡±1 mod 5. The other ten hits therefore split exactly five apiece between indices t−1 and t+1 modulo 5.",
    "compute": "For each t=0,…,6, enumerate the two five-subsets in those residue classes and adjoin the forced triple. Sieve each five-subset after compressing its indices by stride 5, then sieve the joined 13-mask using the established short-window, affine-pattern and equal-index-sum obstructions. Report exact survivor counts. For survivors, test extensions of the compressed five-hit shapes with their common step 5q; an empty list would prove 5|q is necessary at N=57."
  }
}
