{
  "action": "extremes",
  "reason": "The finite-variable alternant gives an exact signed count. No negative term is possible for n ≤ 3, and for each larger n the search can be made finite without losing any counterexample.",
  "hypothesis": {
    "idea": "Search first where adjacent gaps are 2, then vary the gaps independently. A mixed-gap pattern may retain a negative contribution that cancels when every gap is 2.",
    "why": "In the numerator product ∏_{i<j}(x_i+t x_j), each variable gains between 0 and n−1 in its exponent. Thus a gap of at least n forces every exponent on its left to exceed every exponent on its right. Reducing such a gap to n shifts the left block uniformly and preserves all sorting signs, ties, and collisions. A common shift of λ likewise only adds a determinant factor. Hence λ_n=0 and gaps in {2,…,n} suffice. For n≤3 the exponents are already weakly decreasing, and ties contribute zero.",
    "compute": "Starting at n=4, expand the numerator by subset size k, choosing t x_j on exactly k pairs and x_i on the rest. Add the resulting exponent vector to λ, discard ties, and sort decreasingly to b. Accumulate the sorting sign at (μ,k), where μ=b−(n−1,…,0). This is exactly [t^k s_μ]P_λ(x;−t) in n variables. For a negative entry, independently enumerate just the subsets yielding that b and report λ, μ, k and the even and odd counts as the certificate."
  }
}
