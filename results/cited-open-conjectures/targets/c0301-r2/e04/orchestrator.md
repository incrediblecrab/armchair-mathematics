{
  "action": "extremes",
  "reason": "At level 3, three separated unit charges create a regime absent from the level-2 scan: one frequency can have three successive upper bounds as its part size increases. This gives an exact check on the array enumeration before comparing coefficients.",
  "hypothesis": {
    "idea": "Test boundaries with k_a=k_b=k_c=1 for interior indices a<b<c with unequal gaps, all other charges zero. Use (n,a,b,c)=(8,1,3,6) and (10,2,5,9).",
    "why": "For an array supported only at the odd size d in row 2b, a path through that vertex misses the middle charge. It can collect the left charge exactly when d+1≤2(b−a), and the right charge exactly when d+1≤2(c−b). The two path segments join independently. Thus the exact frequency cap is 3 minus the number of these inequalities that hold: the caps are 1, 2, 3 at sizes 3, 5, 7 in the first case and 5, 7, 9 in the second.",
    "compute": "Check those caps, then count full arrays by maximum-path transfer through degree 32 for both boundaries. This includes three copies at the first size with cap 3 and crosses the first product period in both cases. Expand the theta product independently with residue multiplicities intact. If a coefficient differs, recount all arrays of exactly the first differing weight to certify both integers."
  }
}
