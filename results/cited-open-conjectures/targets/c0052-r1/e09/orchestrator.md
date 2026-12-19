{
  "action": "deepen",
  "reason": "The evidence favors the conjecture. Test whether the old row itself is the common interlacer after double insertion. Two of the three contributions already have the required signs if adjacent old rows interlace, leaving one specific inequality to explain.",
  "hypothesis": {
    "idea": "For a reachable prefix of size N, let P_j=[q^j]H(q,t,1). At each simple negative root ρ of P_i, every nonzero predecessor contribution C to the new row i under B₂ satisfies C(ρ)/P_i′(ρ) ≤ 0. Thus the separators can be chosen before the insertion, rather than found separately for each output.",
    "why": "Set a=2i+((N+1) mod 2). For the contribution from row i, the residue C(ρ)/P_i′(ρ) is exactly 2(a+1)ρ(1−ρ)<0. The contribution from row i+1 is binom(a+2,2)tP_{i+1}, so its sign follows if P_{i+1} interlaces P_i. Only the contribution from row i−1 needs a new bound.",
    "compute": "Test adjacent-row interlacing and the remaining residue sign exactly on all prefixes through size 17, then on the large prefixes from epoch 8. For the remaining term set b=N mod 2, d=floor(N/2)−i+1, and g=(yz)^b z^(2d)P_{i−1}(y²/z²). Its contribution is obtained by applying ((z∂y+y∂z)²+y∂y+z∂z)/2 to g, dividing by (yz)^b, and setting y²=t,z=1. Use signed remainders for the residue test, handling common roots and degree drops explicitly. If a sign fails, Sturm-count the actual summed row: failure of the proposed separator alone is not a counterexample."
  }
}
