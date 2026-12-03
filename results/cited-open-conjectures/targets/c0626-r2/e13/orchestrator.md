{
  "action": "deepen",
  "reason": "Test the first open tagged cube, q=64. Unlike a quotient miss, a surviving cube gives an explicit sequence in the original group. Exact pruning at smaller dyadic scales avoids enumerating all 383-term profiles.",
  "hypothesis": {
    "idea": "In G=C₆₄³⊕C₂², test 383 terms on the eight Boolean vertices, with one constant tag per vertex. Here D=192 and K=3, so N₁₉₂=0 is a counterexample.",
    "why": "It suffices to test capacities cᵥ≤63. A capacity of 64 supplies a 64-sum. Lifting the remaining 319 terms to G⊕C₁₂₈ with last coordinate one forces a 128- or 256-sum, since D(G⊕C₁₂₈)=319. A 128-sum joins the reserve. Inside a 256-sum, lifting 255 terms to G⊕C₆₄ forces a 64-, 128-, or 192-sum; use its complement, the reserve, or the sum itself, respectively.",
    "compute": "For d=2,4,8,16,32,64 enumerate prefixes aᵥ=⌊dcᵥ/64⌋, extending each entry by a′ᵥ=2aᵥ+εᵥ. With h=64/d retain only prefixes satisfying hΣaᵥ≤383≤hΣaᵥ+8(h−1). At d<64 discard a prefix if its untagged cube has a projected 3d-sum: multiplying that selection by the even factor h gives a 192-sum for every descendant and every tag assignment. At d=64 collect the parity vectors of feasible projected 192-sums. They lie in the four-dimensional binary kernel of the columns (1,v). Test its 35 two-dimensional subspaces: a tag assignment avoids precisely when its restricted kernel misses every realized parity, and it suffices to test dimension two. For a surviving subspace, extend it to an explicit tag map and independently compute [z¹⁹²X⁰]∏ᵥ(1+zX^(v,tagᵥ))^cᵥ. Report capacities, tags, and that exact coefficient; if none survive, report only the q=64 family exclusion."
  }
}
